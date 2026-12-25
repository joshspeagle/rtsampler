import RTS.Dynamics.GaussianEnergy.MartsEnergyError
import RTS.Dynamics.GaussianEnergy.KdkGeneralStatement

/-!
# The energy error of KDK steps on the Gaussian (paper: `rem:beskos-kdk`)

A trajectory of `K + 1` KDK steps is a half kick and a half drift, `K` DKD steps, and a half drift
and a half kick. The DKD part is covered by `Trajectory.orbit`. The two ends are expanded in the
rapidity. At leading order the energy error is `-1/2` times the DKD one.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeKdk

open Sampler GaussianStart RadialStep Trajectory MartsLimit

/-! ### Splitting a KDK trajectory -/

section split

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem two_axis {v : E} (hv : v ≠ 0) :
    ‖v + v‖ = ‖v‖ + ‖v‖ ∧ ‖v + v‖⁻¹ • (v + v) = ‖v‖⁻¹ • v := by
  have h : ‖v + v‖ = ‖v‖ + ‖v‖ := by rw [← two_smul ℝ v, norm_smul]; norm_num; ring
  have p := norm_pos_iff.mpr hv
  refine ⟨h, ?_⟩
  rw [h, ← two_smul ℝ v, smul_smul]; congr 1; field_simp; ring

/-- Two kicks by the same field vector are one kick of twice the arc. -/
theorem KK_two (v : E) (u : Dir E) : KK v (KK v u) = KK (v + v) u := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [KK_zero]
  ext
  obtain ⟨a, b⟩ := two_axis hv
  change kick ‖v‖ (‖v‖⁻¹ • v) (kick ‖v‖ (‖v‖⁻¹ • v) (u : E)) = kick ‖v + v‖ (‖v + v‖⁻¹ • (v + v)) (u : E)
  rw [kick_kick _ _ (polar hv).1 (norm_dir u), b, a]

theorem ZK_two (v : E) (u : Dir E) : ZK (v + v) u = ZK v (KK v u) * ZK v u := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ZK, Z]
  obtain ⟨a, b⟩ := two_axis hv
  rw [ZK, b, a, Z_add _ _ (polar hv).1 (norm_dir u)]; rfl

/-- A half kick and a half drift, and the same sub-moves in reverse order. -/
noncomputable def pre (h : ℝ) : List (Sub × Unit) := [(.kick (h / 2), ()), (.drift (h / 2), ())]
noncomputable def post (h : ℝ) : List (Sub × Unit) := [(.drift (h / 2), ()), (.kick (h / 2), ())]

theorem post_reverse (h : ℝ) : (post h).reverse = pre h := rfl

variable (g : Unit → E → E)

theorem half (h : ℝ) (w : E) : (h / 2) • w + (h / 2) • w = h • w := by rw [← add_smul]; congr 1; ring

/-- `KDK` is `pre` followed by `post`, and `DKD` is `post` followed by `pre`. -/
theorem split_kdk (h : ℝ) (z : Phase E) :
    run g ((KDK h).map fun m => (m, ())) z = run g (post h) (run g (pre h) z) ∧
    tot g ((KDK h).map fun m => (m, ())) z = tot g (pre h) z + tot g (post h) (run g (pre h) z) := by
  have e : ∀ (x : E) (u : E), x + h • u = x + (h / 2) • u + (h / 2) • u := fun x u => by
    rw [add_assoc, half]
  constructor
  · simp only [KDK, List.map, run, act, pre, post, e]
  · simp only [KDK, List.map, tot, lz, run, act, pre, post, e]; ring

theorem split_dkd (h : ℝ) (z : Phase E) :
    run g ((DKD h).map fun m => (m, ())) z = run g (pre h) (run g (post h) z) ∧
    tot g ((DKD h).map fun m => (m, ())) z = tot g (post h) z + tot g (pre h) (run g (post h) z) := by
  constructor
  · simp only [DKD, List.map, run, act, pre, post, KK_two, half]
  · simp only [DKD, List.map, tot, lz, run, act, pre, post]
    rw [← half h (g () _), ZK_two, log_mul (ZK_pos _ _).ne' (ZK_pos _ _).ne']; ring

theorem moves_succ (T : List Sub) (K : ℕ) : moves T (fun _ : Fin (K + 1) => ()) =
    (T.map fun m => (m, ())) ++ moves T fun _ : Fin K => () := by simp [moves, List.ofFn_succ]

theorem moves_zero (T : List Sub) : moves T (fun _ : Fin 0 => ()) = [] := by simp [moves]

/-- `K + 1` KDK steps are `pre`, `K` DKD steps and `post`. -/
theorem split_run (h : ℝ) (K : ℕ) (z : Phase E) :
    run g (moves (KDK h) fun _ : Fin (K + 1) => ()) z =
        run g (post h) (run g (moves (DKD h) fun _ : Fin K => ()) (run g (pre h) z)) ∧
      tot g (moves (KDK h) fun _ : Fin (K + 1) => ()) z =
        tot g (pre h) z + tot g (moves (DKD h) fun _ : Fin K => ()) (run g (pre h) z) +
          tot g (post h) (run g (moves (DKD h) fun _ : Fin K => ()) (run g (pre h) z)) := by
  induction K generalizing z with
  | zero =>
    obtain ⟨a, b⟩ := split_kdk g h z
    simp only [moves_succ, moves_zero, List.append_nil]
    exact ⟨a, by rw [b]; simp [tot, run]⟩
  | succ K ih =>
    obtain ⟨a, b⟩ := split_kdk g h z
    obtain ⟨c, d⟩ := split_dkd g h (run g (pre h) z)
    obtain ⟨i, j⟩ := ih (run g ((KDK h).map fun m => (m, ())) z)
    rw [moves_succ (KDK h) (K + 1), run_append, tot_append, i, j, moves_succ (DKD h) K, run_append,
      tot_append, a, b, c, d]
    exact ⟨rfl, by ring⟩

end split

section energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem energy_split (h : ℝ) (K : ℕ) (z : Phase E) :
    energy L0 field (moves (KDK h) fun _ : Fin (K + 1) => ()) z =
      energy L0 field (pre h) z +
        energy L0 field (moves (DKD h) fun _ : Fin K => ()) (run field (pre h) z) +
        energy L0 field (post h) (run field (moves (DKD h) fun _ : Fin K => ()) (run field (pre h) z)) := by
  obtain ⟨a, b⟩ := split_run (field (E := E)) h K z
  simp only [energy, a, b]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The first end is the last end run backwards. -/
theorem energy_pre (h : ℝ) (z : Phase E) :
    energy L0 field (pre h) z = -energy L0 field (post h) (Sampler.flip (run field (pre h) z)) := by
  have r := run_reverse (field (E := E)) (pre h) z
  have t := tot_reverse (field (E := E)) (pre h) z
  have e : (pre h).reverse = post h := rfl
  rw [e] at r t
  rw [energy, energy, r, t]
  simp only [Sampler.flip]; ring

/-! ### The two ends in the scalar variables -/

/-- The energy error of a half drift and a half kick, from `V = (m̃ + κ) + i q`. -/
noncomputable def endE (ℓ t : ℝ) (V : ℂ) : ℝ :=
  nn t * (del ℓ t (V.re - kap ℓ) V.im / 2 *
      tanh (bet ℓ t (V.re - kap ℓ) V.im + del ℓ t (V.re - kap ℓ) V.im / 2) -
    (log (cosh (bet ℓ t (V.re - kap ℓ) V.im + del ℓ t (V.re - kap ℓ) V.im / 2)) -
      log (cosh (bet ℓ t (V.re - kap ℓ) V.im)))) - hh ℓ t ^ 2 / 8

theorem log_cosh_sub (σ a : ℝ) :
    log (cosh a - tanh σ * sinh a) = log (cosh (σ - a)) - log (cosh σ) := by
  have c := cosh_pos σ
  rw [← log_div (cosh_pos _).ne' c.ne', cosh_sub, tanh_eq_sinh_div_cosh]
  congr 1; field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem post_energy {ℓ t : ℝ} (hℓ : 0 < ℓ) (t0 : 0 < t) (hn : nn t = cod E) (h0 : 0 < cod E)
    {z : Phase E} (hz : 0 < mm z) :
    energy L0 field (post (hh ℓ t)) z = endE ℓ t (VV ℓ t z) := by
  obtain ⟨x, u⟩ := z
  have n0 : (0 : ℝ) < nn t := by rw [hn]; exact_mod_cast h0
  have h1 : 0 < hh ℓ t := by unfold hh; positivity
  set h := hh ℓ t with hh_def
  set y := x + (h / 2) • (u : E) with hy
  set q := ⟪x, (u : E)⟫ with hq
  set m := ‖x‖ ^ 2 - q ^ 2 with hm
  have hz : 0 < m := hz
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have yu : ⟪y, (u : E)⟫ = q + h / 2 := by
    rw [hy, inner_add_left, inner_smul_left, uu]; simp [hq]
  have xy : ‖y‖ ^ 2 = ‖x‖ ^ 2 + h * q + h ^ 2 / 4 := by
    rw [hy, norm_add_sq_real, inner_smul_right, norm_smul, Sampler.norm_dir, mul_one, norm_eq_abs,
      sq_abs]
    ring
  have yy : ‖y‖ ^ 2 = m + (q + h / 2) ^ 2 := by rw [xy, hm]; ring
  have y0 : y ≠ 0 := by
    intro e; rw [e] at yy; simp at yy; nlinarith [sq_nonneg (q + h / 2)]
  have ny := norm_pos_iff.mpr y0
  set μ := (m - nn t) / √(2 * nn t) with hμ
  have s0 : √(2 * nn t) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have eP : PP ℓ t μ q = ‖y‖ ^ 2 := by
    rw [PP, hμ, mul_div_cancel₀ _ s0, yy, ← hh_def]; ring
  have sP : √(PP ℓ t μ q) = ‖y‖ := by rw [eP, sqrt_sq ny.le]
  have eδ : del ℓ t μ q = h * (1 / nn t) * ‖y‖ := by rw [del, sP]
  have eβ : bet ℓ t μ q + del ℓ t μ q / 2 = artanh ((q + h / 2) / ‖y‖) := by
    rw [bet, sP, ← hh_def]; ring
  have rng : (q + h / 2) / ‖y‖ ∈ Ioo (-1 : ℝ) 1 := by
    have : |q + h / 2| < ‖y‖ := abs_lt_of_sq_lt_sq (by rw [yy]; linarith) ny.le
    rw [abs_lt] at this
    exact ⟨by rw [lt_div_iff₀ ny]; linarith, by rw [div_lt_one ny]; exact this.2⟩
  have eT : tanh (bet ℓ t μ q + del ℓ t μ q / 2) = (q + h / 2) / ‖y‖ := by rw [eβ, tanh_artanh rng]
  have ha : 0 < h / 2 * (1 / nn t) := by positivity
  have ew : (h / 2) • field () y = -((h / 2 * (1 / nn t)) • y) := by
    rw [field, smul_neg, smul_smul, hn]
  obtain ⟨k1, -⟩ := inward y0 ha u
  have ea : h / 2 * (1 / nn t) * ‖y‖ = del ℓ t μ q / 2 := by rw [eδ]; ring
  rw [yu, ea, ← eT] at k1
  have eV : (VV ℓ t (x, u)).re - kap ℓ = μ := by simp only [VV]; rw [add_sub_cancel_right]; rfl
  have eI : (VV ℓ t (x, u)).im = q := rfl
  have ez : (run field (post h) (x, u)).1 = y := rfl
  have et : tot field (post h) (x, u) = log (ZK (-((h / 2 * (1 / nn t)) • y)) u) := by
    simp only [post, tot, lz, act, ← hy, ew]; ring
  have lc := log_cosh_sub (bet ℓ t μ q + del ℓ t μ q / 2) (del ℓ t μ q / 2)
  rw [add_sub_cancel_right] at lc
  rw [endE, eV, eI, energy, ez, et, k1, lc, L0, L0, xy, ← hn, eT, eδ, ← hh_def]
  field_simp
  ring

/-- The state after a half kick and a half drift. -/
noncomputable def P0 (t μ q : ℝ) : ℝ := nn t + √(2 * nn t) * μ + q ^ 2
noncomputable def T0 (ℓ t μ q : ℝ) : ℝ := tanh (hh ℓ t / 2 * (1 / nn t) * √(P0 t μ q))
noncomputable def qh (ℓ t μ q : ℝ) : ℝ :=
  (q - √(P0 t μ q) * T0 ℓ t μ q) / (1 - q / √(P0 t μ q) * T0 ℓ t μ q)
noncomputable def Pre (ℓ t : ℝ) (V : ℂ) : ℂ :=
  ⟨(P0 t (V.re - kap ℓ) V.im - qh ℓ t (V.re - kap ℓ) V.im ^ 2 - nn t) / √(2 * nn t) + kap ℓ,
    qh ℓ t (V.re - kap ℓ) V.im + hh ℓ t / 2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pre_step {ℓ t : ℝ} (hℓ : 0 < ℓ) (t0 : 0 < t) (hn : nn t = cod E) (h0 : 0 < cod E)
    {z : Phase E} (hz : 0 < mm z) :
    VV ℓ t (run field (pre (hh ℓ t)) z) = Pre ℓ t (VV ℓ t z) ∧
      0 < mm (run field (pre (hh ℓ t)) z) := by
  obtain ⟨x, u⟩ := z
  have n0 : (0 : ℝ) < nn t := by rw [hn]; exact_mod_cast h0
  have h1 : 0 < hh ℓ t := by unfold hh; positivity
  set h := hh ℓ t with hh_def
  set q := ⟪x, (u : E)⟫ with hq
  set m := ‖x‖ ^ 2 - q ^ 2 with hm
  have hz : 0 < m := hz
  have x0 : x ≠ 0 := by
    intro e; rw [hm, e] at hz; simp at hz; nlinarith [sq_nonneg q]
  have nx := norm_pos_iff.mpr x0
  set μ := (m - nn t) / √(2 * nn t) with hμ
  have s0 : √(2 * nn t) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have eP : P0 t μ q = ‖x‖ ^ 2 := by rw [P0, hμ, mul_div_cancel₀ _ s0, hm]; ring
  have sP : √(P0 t μ q) = ‖x‖ := by rw [eP, sqrt_sq nx.le]
  have ha : 0 < h / 2 * (1 / nn t) := by positivity
  have ew : (h / 2) • field () x = -((h / 2 * (1 / nn t)) • x) := by
    rw [field, smul_neg, smul_smul, hn]
  obtain ⟨-, k2⟩ := inward x0 ha u
  set u' := KK (-((h / 2 * (1 / nn t)) • x)) u with hu'
  have uu' : ⟪(u' : E), (u' : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have ez : run field (pre h) (x, u) = (x + (h / 2) • (u' : E), u') := by
    simp only [pre, run, act, ew, ← hu']
  have c0 := cosh_pos (h / 2 * (1 / nn t) * ‖x‖)
  have k3 : ⟪x, (u' : E)⟫ = qh ℓ t μ q := by
    rw [k2, qh, T0, sP, ← hh_def, tanh_eq_sinh_div_cosh, ← hq]
    generalize h / 2 * (1 / nn t) * ‖x‖ = a at c0 ⊢
    have e1 : cosh a - q / ‖x‖ * sinh a = cosh a * (1 - q / ‖x‖ * (sinh a / cosh a)) := by field_simp
    have e2 : ‖x‖ * (q / ‖x‖ * cosh a - sinh a) = cosh a * (q - ‖x‖ * (sinh a / cosh a)) := by
      field_simp
    rw [← mul_div_assoc, e2, e1, mul_div_mul_left _ _ c0.ne']
  have eV : (VV ℓ t (x, u)).re - kap ℓ = μ := by simp only [VV]; rw [add_sub_cancel_right]; rfl
  have eI : (VV ℓ t (x, u)).im = q := rfl
  have q' : qq (x + (h / 2) • (u' : E), u') = qh ℓ t μ q + h / 2 := by
    simp only [qq]
    rw [inner_add_left, inner_smul_left, uu', k3]; simp
  have m' : mm (x + (h / 2) • (u' : E), u') = ‖x‖ ^ 2 - qh ℓ t μ q ^ 2 := by
    have xx' : ‖x + (h / 2) • (u' : E)‖ ^ 2 = ‖x‖ ^ 2 + h * qh ℓ t μ q + h ^ 2 / 4 := by
      rw [norm_add_sq_real, inner_smul_right, k3, norm_smul, Sampler.norm_dir, mul_one, norm_eq_abs,
        sq_abs]
      ring
    rw [mm, q', xx']; ring
  constructor
  · rw [ez, Pre, eV, eI, VV, q', m', eP]
  · rw [ez, m', ← k3, k2]
    have rng : q / ‖x‖ ∈ Ioo (-1 : ℝ) 1 := by
      have : |q| < ‖x‖ := abs_lt_of_sq_lt_sq (by linarith) nx.le
      rw [abs_lt] at this
      exact ⟨by rw [lt_div_iff₀ nx]; linarith, by rw [div_lt_one nx]; exact this.2⟩
    have k := rapidity_kick (h / 2 * (1 / nn t) * ‖x‖)
      (artanh (q / ‖x‖) - h / 2 * (1 / nn t) * ‖x‖ / 2)
    rw [sub_add_cancel, tanh_artanh rng] at k
    rw [← hq, k, mul_pow]
    have := tanh_sq_lt_one (artanh (q / ‖x‖) - h / 2 * (1 / nn t) * ‖x‖ / 2 -
      h / 2 * (1 / nn t) * ‖x‖ / 2)
    nlinarith [pow_pos nx 2]

end energy

/-! ### Expansion of the ends -/

theorem bound_int {g g' : ℝ → ℝ} (h0 : g 0 = 0) (hg : ∀ s, HasDerivAt g (g' s) s) {B a : ℝ}
    (hb : ∀ s ∈ Icc 0 a, |g' s| ≤ B) : ∀ s ∈ Icc 0 a, |g s| ≤ B * a := by
  intro s hs
  have a0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, hs.1.trans hs.2⟩
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hb 0 a0)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 a) (C := B)
    (fun x _ => (hg x).hasDerivWithinAt) hb (convex_Icc _ _) a0 hs
  rw [h0, sub_zero, sub_zero, norm_eq_abs, norm_eq_abs, abs_of_nonneg hs.1] at this
  exact this.trans (mul_le_mul_of_nonneg_left hs.2 B0)

theorem abs_tanh_le (x : ℝ) : |tanh x| ≤ |x| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := 1) (f := tanh)
    (fun x _ => (EnergyIdentity.hasDerivAt_tanh x).hasDerivWithinAt) (fun x _ => by
      rw [EnergyIdentity.p1, norm_eq_abs, abs_le]
      constructor <;> nlinarith [tanh_sq_lt_one x, sq_nonneg (tanh x)])
    convex_univ (mem_univ 0) (mem_univ x)
  simpa using this

/-- The energy of one end, up to fifth order in the rapidity `a`. -/
theorem taylor (β : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    |a * tanh (β + a) - (log (cosh (β + a)) - log (cosh β)) -
        (a ^ 2 / 2 * (1 - tanh (β + a) ^ 2) + a ^ 4 / 4)| ≤
      a ^ 3 * (|β| + 2 * (|β| + a) ^ 3) + 8 * (|β| + a) ^ 2 * a ^ 4 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = β + a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = |β| + a := ⟨_, rfl⟩
  have b0 := abs_nonneg β
  have hf : ∀ x, HasDerivAt (fun x => log (cosh x)) (tanh x) x := fun x => by
    rw [tanh_eq_sinh_div_cosh]; exact (hasDerivAt_cosh x).log (cosh_pos x).ne'
  have sh : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) → ∀ s,
      HasDerivAt (fun s => f (σ - s)) (-f' (σ - s)) s := fun h s =>
    (EnergyIdentity.shift h σ s).2
  have mem : ∀ s ∈ Icc 0 a, |tanh (σ - s)| ≤ r := fun s hs => by
    refine (abs_tanh_le _).trans ?_
    rw [hσ, hr]
    have := abs_add_le β (a - s)
    rw [abs_of_nonneg (by linarith [hs.2] : 0 ≤ a - s)] at this
    rw [show β + a - s = β + (a - s) by ring]
    linarith [hs.1]
  have pw : ∀ (n : ℕ) (s : ℝ), HasDerivAt (fun s : ℝ => s ^ (n + 1)) ((n + 1) * s ^ n) s := fun n s => by
    simpa using hasDerivAt_pow (n + 1) s
  -- four derivatives in `s`
  have h4 : ∀ s ∈ Icc 0 a, |EnergyIdentity.p3 (tanh (σ - s)) + 2| ≤ 8 * r ^ 2 := fun s hs => by
    have m := mem s hs
    have t1 := tanh_sq_lt_one (σ - s)
    have m2 : tanh (σ - s) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) m 2
    rw [EnergyIdentity.p3, abs_le]
    constructor <;> nlinarith [sq_nonneg (tanh (σ - s))]
  have h3 := bound_int (g := fun s => -EnergyIdentity.p2 (tanh (σ - s)) + EnergyIdentity.p2 (tanh σ) + 2 * s)
    (g' := fun s => EnergyIdentity.p3 (tanh (σ - s)) + 2) (by simp)
    (fun s => ((((sh EnergyIdentity.d2 s).fun_neg).add_const _).fun_add
      ((hasDerivAt_id' s).const_mul 2)).congr_deriv (by ring)) h4
  have h2 := bound_int (g := fun s => EnergyIdentity.p1 (tanh (σ - s)) - EnergyIdentity.p1 (tanh σ) +
      s * EnergyIdentity.p2 (tanh σ) + s ^ 2)
    (g' := fun s => -EnergyIdentity.p2 (tanh (σ - s)) + EnergyIdentity.p2 (tanh σ) + 2 * s) (by simp)
    (fun s => ((((sh EnergyIdentity.d1 s).sub_const _).fun_add
      ((hasDerivAt_id' s).mul_const _)).fun_add (pw 1 s)).congr_deriv (by push_cast; ring)) h3
  have h1 := bound_int (g := fun s => tanh σ - tanh (σ - s) - s * EnergyIdentity.p1 (tanh σ) +
      s ^ 2 / 2 * EnergyIdentity.p2 (tanh σ) + s ^ 3 / 3)
    (g' := fun s => EnergyIdentity.p1 (tanh (σ - s)) - EnergyIdentity.p1 (tanh σ) +
      s * EnergyIdentity.p2 (tanh σ) + s ^ 2) (by simp)
    (fun s => (((((sh EnergyIdentity.hasDerivAt_tanh s).const_sub _).fun_sub
      ((hasDerivAt_id' s).mul_const _)).fun_add (((pw 1 s).div_const 2).mul_const _)).fun_add
      ((pw 2 s).div_const 3)).congr_deriv (by push_cast; ring)) h2
  have h0 := bound_int (g := fun s => s * tanh σ - (log (cosh σ) - log (cosh (σ - s))) -
      s ^ 2 / 2 * EnergyIdentity.p1 (tanh σ) + s ^ 3 / 6 * EnergyIdentity.p2 (tanh σ) + s ^ 4 / 12)
    (g' := fun s => tanh σ - tanh (σ - s) - s * EnergyIdentity.p1 (tanh σ) +
      s ^ 2 / 2 * EnergyIdentity.p2 (tanh σ) + s ^ 3 / 3) (by simp)
    (fun s => ((((((hasDerivAt_id' s).mul_const _).fun_sub ((sh hf s).const_sub _)).fun_sub
      (((pw 1 s).div_const 2).mul_const _)).fun_add (((pw 2 s).div_const 6).mul_const _)).fun_add
      ((pw 3 s).div_const 12)).congr_deriv (by push_cast; ring)) h1
  have k := h0 a ⟨ha, le_rfl⟩
  have e0 : σ - a = β := by rw [hσ]; ring
  rw [e0] at k
  rw [← hσ, ← hr]
  -- the cubic term
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have sr : |σ| ≤ r := by
    rw [hσ, hr]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg ha]
  have y1 := abs_tanh_sub_le σ
  have y2 : |tanh σ| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ((abs_tanh_le σ).trans sr) 3
  have y3 : |σ| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (abs_nonneg _) sr 3
  have cub : |tanh σ * (1 - tanh σ ^ 2) - a| ≤ |β| + 2 * r ^ 3 := by
    have e : tanh σ * (1 - tanh σ ^ 2) - a = (tanh σ - σ) + β - tanh σ ^ 3 := by rw [hσ]; ring
    rw [e]
    have a1 := abs_sub ((tanh σ - σ) + β) (tanh σ ^ 3)
    have a2 := abs_add_le (tanh σ - σ) β
    rw [abs_pow] at a1
    have := pow_nonneg r0 3
    linarith
  have e : a * tanh σ - (log (cosh σ) - log (cosh β)) - (a ^ 2 / 2 * (1 - tanh σ ^ 2) + a ^ 4 / 4) =
      (a * tanh σ - (log (cosh σ) - log (cosh β)) - a ^ 2 / 2 * EnergyIdentity.p1 (tanh σ) +
        a ^ 3 / 6 * EnergyIdentity.p2 (tanh σ) + a ^ 4 / 12) +
      a ^ 3 / 3 * (tanh σ * (1 - tanh σ ^ 2) - a) := by
    simp only [EnergyIdentity.p1, EnergyIdentity.p2]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (a ^ 3 / 3), abs_of_nonneg (by positivity : 0 ≤ a ^ 3 / 3)]
  have p3 : 0 ≤ a ^ 3 := by positivity
  have c1 := mul_le_mul_of_nonneg_left cub (by positivity : 0 ≤ a ^ 3 / 3)
  have c2 : 0 ≤ a ^ 3 * (|β| + 2 * r ^ 3) := by positivity
  have c3 : 8 * r ^ 2 * a * a * a * a = 8 * r ^ 2 * a ^ 4 := by ring
  linarith

/-- The value of one end on the scale of the energy error: `(3/2) κ m̃` and a constant. -/
theorem end_bound {ℓ C t₀ : ℝ} (hloc : LocalStep ℓ C t₀) (hℓ : 0 < ℓ) (hC : 0 < C) :
    ∃ C', 0 < C' ∧ ∀ (t M : ℝ) (V : ℂ), 0 < t → t ≤ t₀ → t ^ 8 ≤ 1 / 2 → 1 ≤ M → M * t ≤ 1 → ‖V‖ ≤ M →
      |endE ℓ t V - (3 / 2 * (kap ℓ * kk t) * (V.re - kap ℓ) + hh ℓ t ^ 4 / (64 * nn t))| ≤
        C' * (M * t ^ 2) := by
  refine ⟨ℓ ^ 3 * (C + 2 * (C + ℓ) ^ 3) + 8 * (C + ℓ) ^ 2 * ℓ ^ 4 + ℓ ^ 4 * C, by positivity,
    fun t M V t0 t1 t8 M1 Mt hV => ?_⟩
  have M0 : 0 < M := by linarith
  have t2 : t ≤ 1 := by nlinarith
  have t8' : t ^ 8 < 1 := by linarith
  obtain ⟨⟨p1, p2⟩, ⟨d0, d1, d2, b1, b2⟩, -, hp, hP⟩ := hloc t M V t0 t1 M1 Mt hV
  have n0 := nn_pos t0 t8'
  have n1 : nn t ≤ 1 / t ^ 8 := by unfold nn; linarith
  have n2 : 1 / (2 * t ^ 8) ≤ nn t := by
    unfold nn
    have : 1 / t ^ 8 = 1 / (2 * t ^ 8) + 1 / (2 * t ^ 8) := by field_simp; ring
    have h : 1 ≤ 1 / (2 * t ^ 8) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  set μ := V.re - kap ℓ
  set q := V.im
  set P := PP ℓ t μ q with hPd
  set δ := del ℓ t μ q with hδ
  set β := bet ℓ t μ q with hβ
  have T := taylor β (a := δ / 2) (by linarith)
  set a := δ / 2 with ha
  have a0 : 0 ≤ a := by rw [ha]; linarith
  have a1 : a ≤ ℓ * t ^ 2 := by rw [ha]; linarith
  have ha2 : a ^ 2 = hh ℓ t ^ 2 * P / (4 * nn t ^ 2) := by
    rw [ha, hδ, del, ← hPd, div_pow, mul_pow, mul_pow, sq_sqrt hP.le]; field_simp; ring
  have sm : ‖√P * tanh (β + a)‖ = ‖q + hh ℓ t / 2‖ := by rw [hp]
  have eq2 : P * tanh (β + a) ^ 2 = (q + hh ℓ t / 2) ^ 2 := by rw [← hp, mul_pow, sq_sqrt hP.le]
  have sn := sqrt_nn t0 t8'
  have k0 := kk_pos t8'
  have main : nn t * (a ^ 2 / 2 * (1 - tanh (β + a) ^ 2)) - hh ℓ t ^ 2 / 8 =
      3 / 2 * (kap ℓ * kk t) * μ := by
    have e : nn t * (a ^ 2 / 2 * (1 - tanh (β + a) ^ 2)) =
        hh ℓ t ^ 2 / (8 * nn t) * (P - P * tanh (β + a) ^ 2) := by rw [ha2]; field_simp; ring
    have e2 : P - (q + hh ℓ t / 2) ^ 2 = nn t + √(2 * nn t) * μ := by rw [hPd, PP]; ring
    rw [e, eq2, e2, sn, nn_eq t0 t8', hh, kap]
    field_simp; ring
  have four : nn t * (a ^ 4 / 4) = hh ℓ t ^ 4 / (64 * nn t) * (P / nn t) ^ 2 := by
    have : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rw [this, ha2]; field_simp; ring
  have h4 : hh ℓ t ^ 4 / (64 * nn t) ≤ ℓ ^ 4 / 32 := by
    have e : hh ℓ t ^ 4 = ℓ ^ 4 / t ^ 8 := by rw [hh, div_pow, ← pow_mul]
    rw [div_le_iff₀ (by positivity), e]
    have : ℓ ^ 4 * (1 / (2 * t ^ 8)) ≤ ℓ ^ 4 * nn t := mul_le_mul_of_nonneg_left n2 (by positivity)
    have e3 : ℓ ^ 4 / t ^ 8 = 2 * (ℓ ^ 4 * (1 / (2 * t ^ 8))) := by field_simp
    rw [e3]; linarith
  have h40 : 0 ≤ hh ℓ t ^ 4 / (64 * nn t) := by positivity
  have hsq : |(P / nn t) ^ 2 - 1| ≤ 5 / 2 * (C * (M * t ^ 4)) := by
    have e : (P / nn t) ^ 2 - 1 = (P / nn t - 1) * (P / nn t - 1 + 2) := by ring
    rw [e, abs_mul]
    have : |P / nn t - 1 + 2| ≤ 5 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_two]; linarith
    rw [mul_comm]
    exact mul_le_mul this p1 (abs_nonneg _) (by norm_num)
  -- the remainder of the Taylor expansion
  have r1 : |β| ≤ C * t ^ 2 := b1.trans (mul_le_mul_of_nonneg_left (by
    calc M * t ^ 4 = (M * t) * t * t ^ 2 := by ring
      _ ≤ 1 * 1 * t ^ 2 := by gcongr
      _ = t ^ 2 := by ring) hC.le)
  have r2 : |β| + a ≤ (C + ℓ) * t ^ 2 := by linarith
  have ra0 : 0 ≤ |β| + a := by positivity
  have R1 : nn t * (a ^ 3 * (|β| + 2 * (|β| + a) ^ 3)) ≤ ℓ ^ 3 * (C + 2 * (C + ℓ) ^ 3) * (M * t ^ 2) := by
    have s1 : |β| + 2 * (|β| + a) ^ 3 ≤ (C + 2 * (C + ℓ) ^ 3) * (M * t ^ 4) := by
      have : (|β| + a) ^ 3 ≤ (C + ℓ) ^ 3 * (M * t ^ 4) := by
        calc (|β| + a) ^ 3 ≤ ((C + ℓ) * t ^ 2) ^ 3 := pow_le_pow_left₀ ra0 r2 3
          _ = (C + ℓ) ^ 3 * (1 * t ^ 4 * t ^ 2) := by ring
          _ ≤ (C + ℓ) ^ 3 * (M * t ^ 4 * 1) := by gcongr; exact pow_le_one₀ t0.le t2
          _ = _ := by ring
      nlinarith
    calc nn t * (a ^ 3 * (|β| + 2 * (|β| + a) ^ 3)) ≤
          1 / t ^ 8 * ((ℓ * t ^ 2) ^ 3 * ((C + 2 * (C + ℓ) ^ 3) * (M * t ^ 4))) := by gcongr
      _ = _ := by field_simp
  have R2 : nn t * (8 * (|β| + a) ^ 2 * a ^ 4) ≤ 8 * (C + ℓ) ^ 2 * ℓ ^ 4 * (M * t ^ 2) := by
    calc nn t * (8 * (|β| + a) ^ 2 * a ^ 4) ≤
          1 / t ^ 8 * (8 * ((C + ℓ) * t ^ 2) ^ 2 * (ℓ * t ^ 2) ^ 4) := by gcongr
      _ = 8 * (C + ℓ) ^ 2 * ℓ ^ 4 * (1 * (t ^ 2 * t ^ 2)) := by field_simp
      _ ≤ 8 * (C + ℓ) ^ 2 * ℓ ^ 4 * (M * (1 * t ^ 2)) := by gcongr; exact pow_le_one₀ t0.le t2
      _ = _ := by ring
  have R3 : hh ℓ t ^ 4 / (64 * nn t) * |(P / nn t) ^ 2 - 1| ≤ ℓ ^ 4 * C * (M * t ^ 2) := by
    calc hh ℓ t ^ 4 / (64 * nn t) * |(P / nn t) ^ 2 - 1| ≤ ℓ ^ 4 / 32 * (5 / 2 * (C * (M * t ^ 4))) := by
          gcongr
      _ = 5 / 64 * (ℓ ^ 4 * C * (M * (t ^ 2 * t ^ 2))) := by ring
      _ ≤ 1 * (ℓ ^ 4 * C * (M * (1 * t ^ 2))) := by
          gcongr
          · norm_num
          · exact pow_le_one₀ t0.le t2
      _ = _ := by ring
  have T2 := mul_le_mul_of_nonneg_left T n0.le
  rw [← abs_of_pos n0, ← abs_mul, abs_of_pos n0] at T2
  have e : endE ℓ t V - (3 / 2 * (kap ℓ * kk t) * μ + hh ℓ t ^ 4 / (64 * nn t)) =
      nn t * (a * tanh (β + a) - (log (cosh (β + a)) - log (cosh β)) -
        (a ^ 2 / 2 * (1 - tanh (β + a) ^ 2) + a ^ 4 / 4)) +
      hh ℓ t ^ 4 / (64 * nn t) * ((P / nn t) ^ 2 - 1) := by
    rw [← main, endE]
    change nn t * (a * tanh (β + a) - (log (cosh (β + a)) - log (cosh β))) - hh ℓ t ^ 2 / 8 - _ = _
    linear_combination four
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (hh ℓ t ^ 4 / (64 * nn t)), abs_of_nonneg h40]
  have : nn t * (a ^ 3 * (|β| + 2 * (|β| + a) ^ 3) + 8 * (|β| + a) ^ 2 * a ^ 4) =
      nn t * (a ^ 3 * (|β| + 2 * (|β| + a) ^ 3)) + nn t * (8 * (|β| + a) ^ 2 * a ^ 4) := by ring
  rw [this] at T2
  linarith

theorem P0_eq (t μ q : ℝ) : P0 t μ q = PP 0 t μ q := by simp [P0, PP, hh]

section orders

variable {ι : Type*} {l : Filter ι} {t M q μ : ι → ℝ} {ℓ : ℝ}

attribute [local irreducible] nn hh kap PP P0 T0 qh kk ep ww Om in
/-- The half kick at the start moves `q` by `-h/2` and `m̃` by `-(3/2) κ`, up to `O(M D^{-1/4})`. -/
theorem pre_orders (hℓ : 0 < ℓ) (R : Regime l t M) (hq : Om l t M 1 0 q) (hμ : Om l t M 1 0 μ) :
    Om l t M 1 2 (fun i => qh ℓ (t i) (μ i) (q i) + hh ℓ (t i) / 2 - q i) ∧
    Om l t M 1 2 (fun i => (P0 (t i) (μ i) (q i) - qh ℓ (t i) (μ i) (q i) ^ 2 - nn (t i)) /
      √(2 * nn (t i)) - μ i + 3 / 2 * kap ℓ) := by
  have oe := om_ep (ℓ := 0) R hq hμ
  obtain ⟨ow, w2⟩ := om_ww (ℓ := 0) R hq hμ
  have ok := om_kk R
  have ok0 := om_kk0 R
  have ow0 : Om l t M 0 0 fun i => ww 0 (t i) (μ i) (q i) :=
    ((R.weaken ow (by norm_num)).add (Om.const 1)).congr (.of_forall fun i => by ring)
  have oiw : Om l t M 0 0 fun i => (ww 0 (t i) (μ i) (q i))⁻¹ :=
    (Om.const 2).of_le 1 (w2.mono fun i h => by
      rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
  have oik : Om l t M 0 0 fun i => (kk (t i))⁻¹ := by
    refine (Om.const 2).of_le 1 ?_
    filter_upwards [R.eventually_le ok (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)] with i h
    have := (abs_le.mp h).1
    rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have t8 : ∀ᶠ i in l, 0 < t i ∧ t i ^ 8 < 1 := by
    filter_upwards [R.pos, R.eventually_le (Regime.pow 8) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]
      with i h0 h1
    exact ⟨h0, by linarith [(abs_le.mp h1).2]⟩
  -- the rapidity and its `tanh`
  obtain ⟨d, hd⟩ : ∃ d : ι → ℝ, d = fun i => ℓ / 2 * t i ^ 2 * kk (t i) * ww 0 (t i) (μ i) (q i) := ⟨_, rfl⟩
  have od : Om l t M 0 2 d := by
    rw [hd]
    exact (((Regime.pow 2).mul (ok0.mul ow0)).smul (ℓ / 2)).congr (.of_forall fun i => by ring)
  obtain ⟨e3, he3⟩ : ∃ e3 : ι → ℝ, e3 = fun i => tanh (d i) - d i := ⟨_, rfl⟩
  have o3 : Om l t M 0 6 e3 := Om.of_le ((od.mul od).mul od) 1 (.of_forall fun i => by
    simp only [he3]
    refine (abs_tanh_sub_le (d i)).trans ?_
    rw [abs_mul, abs_mul]
    have := pow_nonneg (abs_nonneg (d i)) 3
    nlinarith)
  -- `√P₀ tanh d - h/2`
  obtain ⟨X, hX⟩ : ∃ X : ι → ℝ, X = fun i => ww 0 (t i) (μ i) (q i) * ((kk (t i))⁻¹ * (e3 i / t i ^ 4)) +
      ℓ / 2 * (ep 0 (t i) (μ i) (q i) / t i ^ 2) := ⟨_, rfl⟩
  have oX : Om l t M 1 2 X := by
    rw [hX]
    exact (R.weaken (ow0.mul (oik.mul (R.div (b := 2) 4 o3))) (by norm_num)).add
      ((R.div (b := 2) 2 oe).smul (ℓ / 2))
  have small := R.eventually_le oe (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  have eX : ∀ᶠ i in l, √(P0 (t i) (μ i) (q i)) * T0 ℓ (t i) (μ i) (q i) = hh ℓ (t i) / 2 + X i := by
    filter_upwards [t8, w2, small] with i h hw he
    have t0 := h.1
    have k0 := kk_pos h.2
    have w2 : ww 0 (t i) (μ i) (q i) ^ 2 = 1 + ep 0 (t i) (μ i) (q i) := ww_sq he
    have eT : T0 ℓ (t i) (μ i) (q i) = tanh (d i) := by
      rw [T0, P0_eq, sqrt_PP h.1 h.2, nn_eq h.1 h.2, hd, hh]; congr 1; field_simp
    have ed : tanh (d i) = e3 i + d i := by simp only [he3]; ring
    rw [eT, ed, P0_eq, sqrt_PP h.1 h.2]
    simp only [hX, hd, hh]
    have e8 : ep 0 (t i) (μ i) (q i) = ww 0 (t i) (μ i) (q i) ^ 2 - 1 := by linarith
    rw [e8]; field_simp; ring
  -- the denominator
  obtain ⟨Y, hY⟩ : ∃ Y : ι → ℝ, Y = fun i => q i * (kk (t i) * kk (t i) * ((ww 0 (t i) (μ i) (q i))⁻¹ *
      (ww 0 (t i) (μ i) (q i))⁻¹) * (t i ^ 8 * X i + ℓ / 2 * t i ^ 6)) := ⟨_, rfl⟩
  have oY : Om l t M 1 6 Y := by
    rw [hY]
    have a : Om l t M 0 6 _ := (R.weaken ((Regime.pow 8).mul oX) (by norm_num)).add
      ((Regime.pow 6).smul (ℓ / 2))
    exact hq.mul (((ok0.mul ok0).mul (oiw.mul oiw)).mul a)
  have eY : ∀ᶠ i in l, q i / √(P0 (t i) (μ i) (q i)) * T0 ℓ (t i) (μ i) (q i) = Y i := by
    filter_upwards [t8, w2, eX] with i h hw hx
    have t0 := h.1
    have k0 := kk_pos h.2
    have w0 : 0 < ww 0 (t i) (μ i) (q i) := by linarith
    have s0 : 0 < √(P0 (t i) (μ i) (q i)) := by rw [P0_eq, sqrt_PP h.1 h.2]; positivity
    have e : q i / √(P0 (t i) (μ i) (q i)) * T0 ℓ (t i) (μ i) (q i) =
        q i * (√(P0 (t i) (μ i) (q i)) * T0 ℓ (t i) (μ i) (q i)) / √(P0 (t i) (μ i) (q i)) ^ 2 := by
      field_simp
    rw [e, hx, P0_eq, sqrt_PP h.1 h.2]
    simp only [hY, hh]; field_simp; ring
  have Y1 := R.eventually_le oY (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  have oD : Om l t M 0 0 fun i => (1 - Y i)⁻¹ := (Om.const 2).of_le 1 (Y1.mono fun i h => by
    have := (abs_le.mp h).2
    rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
  obtain ⟨r, hr⟩ : ∃ r : ι → ℝ, r = fun i => qh ℓ (t i) (μ i) (q i) + hh ℓ (t i) / 2 - q i := ⟨_, rfl⟩
  have or : Om l t M 1 2 r := by
    have a : Om l t M 1 2 _ := ((oX.smul (-1)).add (R.weaken (hq.mul oY) (by norm_num))).sub
      (R.weaken ((R.div (b := 4) 2 oY).smul (ℓ / 2)) (by norm_num))
    refine Om.congr (a.mul oD) ?_
    filter_upwards [t8, Y1, eX, eY] with i h hy hx hy'
    have t0 := h.1
    have : 1 - Y i ≠ 0 := by linarith [(abs_le.mp hy).2]
    simp only [hr]
    rw [qh, hx, hy', hh]; field_simp; ring
  refine ⟨hr ▸ or, ?_⟩
  have oqr : Om l t M 1 0 fun i => q i + r i := hq.add (R.weaken or (by norm_num))
  have b1 : Om l t M 1 2 _ := R.weaken ((ok0.mul ((Regime.pow 4).mul (hq.mul hq))).smul (1 / √2)) (by norm_num)
  have b2 : Om l t M 1 2 _ := R.weaken ((ok0.mul ((Regime.pow 4).mul (oqr.mul oqr))).smul (1 / √2)) (by norm_num)
  have b3 : Om l t M 1 2 _ := R.weaken ((ok0.mul ((Regime.pow 2).mul oqr)).smul (ℓ / √2)) (by norm_num)
  have b4 : Om l t M 1 2 _ := R.weaken (ok.smul (√2 / 8 * ℓ ^ 2)) (by norm_num)
  refine (((b1.sub b2).add b3).sub b4).congr ?_
  filter_upwards [t8] with i h
  have t0 := h.1
  have k0 := kk_pos h.2
  have eq : qh ℓ (t i) (μ i) (q i) = q i + r i - hh ℓ (t i) / 2 := by simp only [hr]; ring
  have r2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have sn := sqrt_nn h.1 h.2
  have sn0 : 0 < √(2 * nn (t i)) := by rw [sn]; positivity
  have e1 : P0 (t i) (μ i) (q i) - qh ℓ (t i) (μ i) (q i) ^ 2 - nn (t i) =
      √(2 * nn (t i)) * μ i + (q i ^ 2 - (q i + r i - hh ℓ (t i) / 2) ^ 2) := by rw [P0, eq]; ring
  rw [e1, add_div, mul_div_cancel_left₀ _ sn0.ne', sn, kap, hh]
  field_simp
  linear_combination (48 * ℓ ^ 2 * kk (t i)) * r2

end orders

/-- `pre_orders` as a bound with one constant, for all small `t = D^{-1/8}` and `|V| ≤ M ≤ 1/t`. -/
theorem pre_bound {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ C, 0 < C ∧ ∃ t₀, 0 < t₀ ∧ ∀ (t M : ℝ) (V : ℂ), 0 < t → t ≤ t₀ →
    1 ≤ M → M * t ≤ 1 → ‖V‖ ≤ M → ‖Pre ℓ t V - ⟨V.re - 3 / 2 * kap ℓ, V.im⟩‖ ≤ C * (M * t ^ 2) := by
  obtain ⟨l, hl⟩ : ∃ l : Filter (ℝ × ℝ × ℂ), l = comap Prod.fst (𝓝[>] 0) ⊓
    𝓟 {x | 1 ≤ x.2.1 ∧ x.2.1 * x.1 ≤ 1 ∧ ‖x.2.2‖ ≤ x.2.1} := ⟨_, rfl⟩
  have hS : ∀ᶠ x : ℝ × ℝ × ℂ in l, 1 ≤ x.2.1 ∧ x.2.1 * x.1 ≤ 1 ∧ ‖x.2.2‖ ≤ x.2.1 := by
    rw [hl]; exact mem_inf_of_right (mem_principal_self _)
  have hT : Tendsto (Prod.fst : ℝ × ℝ × ℂ → ℝ) l (𝓝[>] 0) := by
    rw [hl]; exact tendsto_comap.mono_left inf_le_left
  have R : Regime l (fun x => x.1) (fun x => x.2.1) :=
    ⟨hT.mono_right nhdsWithin_le_nhds, hT.eventually self_mem_nhdsWithin,
      hS.mono fun x h => h.1, hS.mono fun x h => h.2.1⟩
  have hV := hS.mono fun x h => h.2.2
  have hq : Om l (fun x => x.1) (fun x => x.2.1) 1 0 fun x => x.2.2.im :=
    om_of_norm hV fun i => Complex.abs_im_le_norm _
  have hr : Om l (fun x => x.1) (fun x => x.2.1) 1 0 fun x => x.2.2.re :=
    om_of_norm hV fun i => Complex.abs_re_le_norm _
  have hμ : Om l (fun x => x.1) (fun x => x.2.1) 1 0 fun x => x.2.2.re - kap ℓ :=
    hr.sub (R.weaken (Om.const (kap ℓ)) (by norm_num))
  obtain ⟨o1, o2⟩ := pre_orders hℓ R hq hμ
  obtain ⟨C1, p1, h1⟩ := o1.bound R
  obtain ⟨C2, p2, h2⟩ := o2.bound R
  have key := h1.and h2
  rw [hl, eventually_inf_principal, eventually_comap] at key
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp key
  have hu : 0 < u := hu
  refine ⟨C1 + C2 + 1, by linarith, u / 2, by linarith, fun t M V t0 t1 M1 Mt hV => ?_⟩
  obtain ⟨g1, g2⟩ := hsub ⟨t0, by linarith⟩ (t, M, V) rfl ⟨M1, Mt, hV⟩
  simp only [pow_one] at g1 g2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (Pre ℓ t V - ⟨V.re - 3 / 2 * kap ℓ, V.im⟩ : ℂ).re =
      (P0 t (V.re - kap ℓ) V.im - qh ℓ t (V.re - kap ℓ) V.im ^ 2 - nn t) / √(2 * nn t) -
        (V.re - kap ℓ) + 3 / 2 * kap ℓ := by simp only [Pre, Complex.sub_re]; ring
  have e2 : (Pre ℓ t V - ⟨V.re - 3 / 2 * kap ℓ, V.im⟩ : ℂ).im =
      qh ℓ t (V.re - kap ℓ) V.im + hh ℓ t / 2 - V.im := by simp only [Pre, Complex.sub_im]
  rw [e1, e2]
  have : 0 ≤ M * t ^ 2 := by positivity
  linarith

/-! ### The energy error of a trajectory -/

/-- The energy error of `K + 1` KDK steps from `V = (m̃₀ + κ) + i q₀`. -/
noncomputable def WK (ℓ t : ℝ) (K : ℕ) (V : ℂ) : ℝ :=
  -endE ℓ t ⟨(Pre ℓ t V).re, -(Pre ℓ t V).im⟩ + EnergyLaw.WW ℓ t K (Pre ℓ t V) +
    endE ℓ t ((Phi ℓ t)^[K] (Pre ℓ t V))

section exact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem dkd_run {ℓ t : ℝ} (hℓ : 0 < ℓ) (t0 : 0 < t) (hn : nn t = cod E) (h0 : 0 < cod E) (K : ℕ)
    {z : Phase E} (hz : 0 < mm z) :
    VV ℓ t (run field (moves (DKD (hh ℓ t)) fun _ : Fin K => ()) z) = (Phi ℓ t)^[K] (VV ℓ t z) ∧
      0 < mm (run field (moves (DKD (hh ℓ t)) fun _ : Fin K => ()) z) := by
  induction K generalizing z with
  | zero => simpa [moves, run] using hz
  | succ K ih =>
    obtain ⟨a, b, -⟩ := dkd_step hℓ t0 hn h0 hz
    rw [moves_succ, run_append, Function.iterate_succ_apply, ← a]
    exact ih b

theorem energy_eq_kdk {ℓ t : ℝ} (hℓ : 0 < ℓ) (t0 : 0 < t) (hn : nn t = cod E) (h0 : 0 < cod E) (K : ℕ)
    {z : Phase E} (hz : 0 < mm z) :
    energy L0 field (moves (KDK (hh ℓ t)) fun _ : Fin (K + 1) => ()) z = WK ℓ t K (VV ℓ t z) := by
  obtain ⟨a, b⟩ := pre_step hℓ t0 hn h0 hz
  obtain ⟨c, d⟩ := dkd_run hℓ t0 hn h0 K b
  have f : 0 < mm (Sampler.flip (run field (pre (hh ℓ t)) z)) := by
    have : mm (Sampler.flip (run field (pre (hh ℓ t)) z)) = mm (run field (pre (hh ℓ t)) z) := by
      simp [mm, qq, Sampler.flip]
    rwa [this]
  have e : VV ℓ t (Sampler.flip (run field (pre (hh ℓ t)) z)) =
      ⟨(Pre ℓ t (VV ℓ t z)).re, -(Pre ℓ t (VV ℓ t z)).im⟩ := by
    rw [← a]; simp [VV, mm, qq, Sampler.flip]
  rw [energy_split, energy_pre, post_energy hℓ t0 hn h0 f, post_energy hℓ t0 hn h0 d,
    energy_eq hℓ t0 hn h0 K b, a, c, a, e, WK]

end exact

/-- The limit `(κ/2) ((m̃₀ - κ/2)(cos θ - 1) + q₀ sin θ)`, `θ = √2 ϑ`, from `V₀ = (m̃₀ + κ, q₀)`. -/
noncomputable def FK (ℓ ϑ : ℝ) (V : ℂ) : ℝ :=
  kap ℓ / 2 * ((V.re - 3 / 2 * kap ℓ) * (cos (√2 * ϑ) - 1) + V.im * sin (√2 * ϑ))

set_option maxHeartbeats 1000000 in
/-- `rem:beskos-kdk`: uniformly over `|V₀| ≤ r D^{1/8}`, the energy error of `K + 1` KDK steps with
`|K h_⊥ - ϑ| ≤ 2 h_⊥` is within `C (1 + |V₀|) D^{-1/4}` of its limit. -/
theorem uniform_kdk {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∃ C, 0 < C ∧ ∃ r, 0 < r ∧ ∃ t₀, 0 < t₀ ∧
    ∀ (t : ℝ) (K : ℕ) (V : ℂ), 0 < t → t ≤ t₀ → ‖V‖ ≤ r / t →
      |K * (ℓ * t ^ 2) - ϑ| ≤ 2 * (ℓ * t ^ 2) →
      |WK ℓ t K V - FK ℓ ϑ V| ≤ C * (1 + ‖V‖) * t ^ 2 := by
  obtain ⟨C, hC, t₀, ht₀, hloc⟩ := local_step hℓ
  obtain ⟨C₁, hC₁, t₁, ht₁, hpre⟩ := pre_bound hℓ
  obtain ⟨C₂, hC₂, hend⟩ := end_bound hloc hℓ hC
  have hκ : 0 < kap ℓ := by unfold kap; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 3 / 2 * kap ℓ + C₁ := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by rw [hc]; linarith
  have c0 : 0 < c := by linarith
  refine ⟨(3 * C₂ + 3 * ℓ ^ 4 * ϑ * C + 3 * kap ℓ +
      kap ℓ * (4 * C * ϑ / ℓ + 4 * ℓ + 2 * C₁)) * c, by positivity, 1 / (4 * c), by positivity,
    min (min t₀ t₁) (min (1 / (4 * c)) (min (ϑ / (2 * ℓ)) (ℓ / (4 * C * ϑ)))), by positivity,
    fun t K V t0 ht hV0 hK => ?_⟩
  obtain ⟨⟨ht1, ht1'⟩, ht2, ht3, ht4⟩ :
      (t ≤ t₀ ∧ t ≤ t₁) ∧ t ≤ 1 / (4 * c) ∧ t ≤ ϑ / (2 * ℓ) ∧ t ≤ ℓ / (4 * C * ϑ) := by
    simpa [le_min_iff] using ht
  have q1 : 1 / (4 * c) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have tl1 : t ≤ 1 := by linarith
  have tt : t ^ 2 ≤ t := by nlinarith
  have tt1 : t ^ 2 ≤ 1 := by linarith
  have p2 : 0 < ℓ * t ^ 2 := by positivity
  have nV := norm_nonneg V
  obtain ⟨M, hM⟩ : ∃ M, M = c * (1 + ‖V‖) := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM]; nlinarith
  have M0 : 0 < M := by linarith
  have ct : 4 * c * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht2; linarith
  have cV : 4 * c * (‖V‖ * t) ≤ 1 := by
    have : ‖V‖ * t ≤ 1 / (4 * c) := by
      calc ‖V‖ * t ≤ 1 / (4 * c) / t * t := mul_le_mul_of_nonneg_right hV0 t0.le
        _ = 1 / (4 * c) := by field_simp
    calc 4 * c * (‖V‖ * t) ≤ 4 * c * (1 / (4 * c)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by field_simp
  have M2 : 2 * M * t ≤ 1 := by rw [hM]; nlinarith
  have hs : 4 * C * ϑ / ℓ * t ^ 2 ≤ 1 := by
    have a : t ^ 2 ≤ ℓ / (4 * C * ϑ) := tt.trans ht4
    calc 4 * C * ϑ / ℓ * t ^ 2 ≤ 4 * C * ϑ / ℓ * (ℓ / (4 * C * ϑ)) :=
          mul_le_mul_of_nonneg_left a (by positivity)
      _ = 1 := by field_simp
  have hK2 : (K : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ := by
    have a : 2 * (ℓ * t ^ 2) ≤ ϑ := by
      have := mul_le_mul_of_nonneg_left (tt.trans ht3) (by positivity : 0 ≤ 2 * ℓ)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    linarith [(abs_le.mp hK).2]
  have t8 : t ^ 8 ≤ 1 / 2 := by
    have := pow_le_of_le_one t0.le tl1 (n := 8) (by norm_num); linarith
  -- the state after the first half kick and half drift
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : ℂ, V₁ = Pre ℓ t V := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ V₂ : ℂ, V₂ = ⟨V.re - 3 / 2 * kap ℓ, V.im⟩ := ⟨_, rfl⟩
  have d1 : ‖V₁ - V₂‖ ≤ C₁ * ((1 + ‖V‖) * t ^ 2) := by
    rw [hV₁, hV₂]
    exact hpre t (1 + ‖V‖) V t0 ht1' (by linarith) (by nlinarith) (by linarith)
  have d2 : ‖V₁ - V₂‖ ≤ C₁ * (M * t ^ 2) := by
    refine d1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hC₁.le)
    rw [hM]; nlinarith
  have d3 : ‖V₂‖ ≤ ‖V‖ + 3 / 2 * kap ℓ := by
    have e : V₂ = V - ((3 / 2 * kap ℓ : ℝ) : ℂ) := by
      rw [hV₂]; apply Complex.ext <;> simp
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have MV : ‖V₁‖ ≤ M := by
    have a := norm_add_le (V₁ - V₂) V₂
    rw [sub_add_cancel] at a
    have b : C₁ * ((1 + ‖V‖) * t ^ 2) ≤ C₁ * (1 + ‖V‖) := by
      have : (1 + ‖V‖) * t ^ 2 ≤ (1 + ‖V‖) * 1 := mul_le_mul_of_nonneg_left tt1 (by positivity)
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_left this hC₁.le
    rw [hM, hc]; nlinarith
  -- the DKD steps
  have hit : ∀ k, (Phi ℓ t)^[k + 1] V₁ = Phi ℓ t ((Phi ℓ t)^[k] V₁) := fun k =>
    Function.iterate_succ_apply' _ _ _
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℂ, U = fun k => (Phi ℓ t)^[k] V₁ := ⟨_, rfl⟩
  have U0 : U 0 = V₁ := by rw [hU]; rfl
  have US : ∀ k, U (k + 1) = Phi ℓ t (U k) := fun k => by rw [hU]; exact hit k
  have orb := fun k hk => orbit hloc hℓ hC t0 ht1 M1 M2 hs US (U0 ▸ MV) k hk
  have each : ∀ k ∈ Finset.range K, |nn t * EnergyIdentity.Gam (del ℓ t ((U k).re - kap ℓ) (U k).im)
      (bet ℓ t ((U k).re - kap ℓ) (U k).im) - -(kap ℓ * kk t) * ((U (k + 1)).re - (U k).re)| ≤
        ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6) := fun k hk => by
    have hkK : (k : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) p2.le).trans hK2
    rw [US k]
    exact step_remainder hloc hℓ hC t0 ht1 M1 M2 t8 (orb k hkK).2.2
  have S2 := (Finset.abs_sum_le_sum_abs (fun k => nn t * EnergyIdentity.Gam
    (del ℓ t ((U k).re - kap ℓ) (U k).im) (bet ℓ t ((U k).re - kap ℓ) (U k).im) -
      -(kap ℓ * kk t) * ((U (k + 1)).re - (U k).re)) (Finset.range K)).trans (Finset.sum_le_sum each)
  have tel : ∑ k ∈ Finset.range K, -(kap ℓ * kk t) * ((U (k + 1)).re - (U k).re) =
      -(kap ℓ * kk t) * ((U K).re - (U 0).re) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => (U k).re)]
  rw [Finset.sum_sub_distrib, tel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at S2
  have eW : ∑ k ∈ Finset.range K, nn t * EnergyIdentity.Gam (del ℓ t ((U k).re - kap ℓ) (U k).im)
      (bet ℓ t ((U k).re - kap ℓ) (U k).im) = EnergyLaw.WW ℓ t K V₁ := by rw [hU]; rfl
  rw [eW, U0] at S2
  have S3 : (K : ℝ) * (ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6)) ≤ 3 * ℓ ^ 4 * ϑ * C * (M * t ^ 2) := by
    have e : (K : ℝ) * (ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6)) =
        ℓ ^ 4 * (3 / 2 * C) * (M * t ^ 2) * (t ^ 2 * (K * (ℓ * t ^ 2))) := by ring
    have a : t ^ 2 * (K * (ℓ * t ^ 2)) ≤ 2 * ϑ := by
      have : 0 ≤ (K : ℝ) * (ℓ * t ^ 2) := by positivity
      nlinarith
    rw [e]
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by ring)
  have S4 := S2.trans S3
  -- the two ends
  obtain ⟨o1, o2, o3⟩ := orb K hK2
  have E1 := hend t M ⟨V₁.re, -V₁.im⟩ t0 ht1 t8 M1 (by linarith) (by
    have : ‖(⟨V₁.re, -V₁.im⟩ : ℂ)‖ = ‖V₁‖ := by
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]; congr 1; ring
    rw [this]; exact MV)
  have E2 := hend t (2 * M) (U K) t0 ht1 t8 (by linarith) M2 o3
  -- the endpoint of the rotation
  have r2 : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have a1 : ‖U K - rot (K * (√2 * (ℓ * t ^ 2))) V₁‖ ≤ 4 * C * ϑ / ℓ * (M * t ^ 2) := by
    rw [← U0]; exact o1.trans o2
  have a2 : ‖rot (K * (√2 * (ℓ * t ^ 2))) V₁ - rot (√2 * ϑ) V₁‖ ≤ 4 * ℓ * (M * t ^ 2) := by
    refine (norm_rot_sub_le _ _ V₁).trans ?_
    have c : |(K : ℝ) * (√2 * (ℓ * t ^ 2)) - √2 * ϑ| ≤ 4 * (ℓ * t ^ 2) := by
      rw [show (K : ℝ) * (√2 * (ℓ * t ^ 2)) - √2 * ϑ = √2 * (K * (ℓ * t ^ 2) - ϑ) by ring, abs_mul,
        abs_of_nonneg (sqrt_nonneg 2)]
      nlinarith [mul_le_mul r2 hK (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul c MV (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have a3 : ‖rot (√2 * ϑ) V₁ - rot (√2 * ϑ) V₂‖ ≤ C₁ * (M * t ^ 2) := by
    rw [← rot_sub, norm_rot]; exact d2
  have a4 : |((U K).re - V₁.re) - ((rot (√2 * ϑ) V₂).re - V₂.re)| ≤
      (4 * C * ϑ / ℓ + 4 * ℓ + 2 * C₁) * (M * t ^ 2) := by
    have b1 := (Complex.abs_re_le_norm _).trans a1
    have b2 := (Complex.abs_re_le_norm _).trans a2
    have b3 := (Complex.abs_re_le_norm _).trans a3
    have b4 := (Complex.abs_re_le_norm _).trans d2
    rw [Complex.sub_re] at b1 b2 b3 b4
    rw [abs_le] at b1 b2 b3 b4 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  have a5 : |(kk t - 1) * ((U K).re - V₁.re)| ≤ 6 * (M * t ^ 2) := by
    have a : |(U K).re - V₁.re| ≤ 3 * M := by
      have := abs_sub (U K).re V₁.re
      linarith [Complex.abs_re_le_norm (U K), Complex.abs_re_le_norm V₁]
    have b : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one t0.le tl1 (by norm_num)
    rw [abs_mul]
    calc _ ≤ 2 * t ^ 8 * (3 * M) := mul_le_mul (kk_sub t0 t8) a (abs_nonneg _) (by positivity)
      _ ≤ 2 * t ^ 2 * (3 * M) := by gcongr
      _ = _ := by ring
  have eF : FK ℓ ϑ V = kap ℓ / 2 * ((rot (√2 * ϑ) V₂).re - V₂.re) := by
    simp only [FK, rot, hV₂]; ring
  have a6 := mul_le_mul_of_nonneg_left a4 hκ.le
  have a7 := mul_le_mul_of_nonneg_left a5 hκ.le
  rw [← abs_of_pos hκ, ← abs_mul, abs_of_pos hκ] at a6 a7
  have eWK : WK ℓ t K V = -endE ℓ t ⟨V₁.re, -V₁.im⟩ + EnergyLaw.WW ℓ t K V₁ + endE ℓ t (U K) := by
    rw [hU, WK, hV₁]
  have X0 : 0 ≤ M * t ^ 2 := by positivity
  have fin : |WK ℓ t K V - FK ℓ ϑ V| ≤ (3 * C₂ + 3 * ℓ ^ 4 * ϑ * C + 3 * kap ℓ +
      kap ℓ * (4 * C * ϑ / ℓ + 4 * ℓ + 2 * C₁)) * (M * t ^ 2) := by
    rw [eWK, eF]
    simp only at E1
    have g : 0 ≤ kap ℓ * ((4 * C * ϑ / ℓ + 4 * ℓ + 2 * C₁) * (M * t ^ 2)) := by positivity
    rw [abs_le] at E1 E2 S4 a6 a7 ⊢
    constructor <;> linarith [E1.1, E1.2, E2.1, E2.2, S4.1, S4.2, a6.1, a6.2, a7.1, a7.2]
  refine fin.trans_eq ?_
  rw [hM]; ring

/-! ### The limit in law -/

theorem measurable_mk {a b : ℂ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun V => (⟨a V, b V⟩ : ℂ) := by
  have : (fun V => (⟨a V, b V⟩ : ℂ)) = fun V => ((a V : ℝ) : ℂ) + ((b V : ℝ) : ℂ) * Complex.I := by
    funext V; exact Complex.mk_eq_add_mul_I _ _
  rw [this]; fun_prop

theorem measurable_Pre (ℓ t : ℝ) : Measurable (Pre ℓ t) := by
  have h := EnergyLaw.measurable_tanh
  have a : Measurable fun V : ℂ => P0 t (V.re - kap ℓ) V.im := by unfold P0; fun_prop
  have b : Measurable fun V : ℂ => T0 ℓ t (V.re - kap ℓ) V.im := by unfold T0; fun_prop
  have c : Measurable fun V : ℂ => qh ℓ t (V.re - kap ℓ) V.im := by unfold qh; fun_prop
  exact measurable_mk (by fun_prop) (by fun_prop)

theorem measurable_endE (ℓ t : ℝ) : Measurable (endE ℓ t) := by
  obtain ⟨-, b, c⟩ := EnergyLaw.measurable_parts ℓ t
  have h := EnergyLaw.measurable_tanh
  unfold endE; fun_prop

theorem measurable_WK (ℓ t : ℝ) (K : ℕ) : Measurable (WK ℓ t K) := by
  have a := measurable_Pre ℓ t
  have b := measurable_endE ℓ t
  have c := EnergyLaw.measurable_WW ℓ t K
  have d := (EnergyLaw.measurable_Phi ℓ t).iterate K
  have e : Measurable fun V : ℂ => endE ℓ t ⟨(Pre ℓ t V).re, -(Pre ℓ t V).im⟩ :=
    b.comp (measurable_mk (by fun_prop) (by fun_prop))
  exact (e.neg.add (c.comp a)).add (b.comp (d.comp a))

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- The energy error of `steps ℓ ϑ (tt n)` KDK steps in dimension `D = n + 1`, in the scalar variables. -/
noncomputable def WX (ℓ ϑ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  WK ℓ (EnergyLaw.tt n) (EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n) - 1) (EnergyLaw.V0 ℓ X n ω)

variable (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
include hX

theorem aemeasurable_WX (ℓ ϑ : ℝ) (n : ℕ) : AEMeasurable (WX ℓ ϑ X n) P := by
  have a := EnergyLaw.aemeasurable_mt hX n
  have b := (hX 0).aemeasurable
  have e : EnergyLaw.V0 ℓ X n =
      fun ω => ((EnergyLaw.mt X n ω + kap ℓ : ℝ) : ℂ) + ((X 0 ω : ℝ) : ℂ) * Complex.I := by
    funext ω; exact Complex.mk_eq_add_mul_I _ _
  have c : AEMeasurable (EnergyLaw.V0 ℓ X n) P := by rw [e]; fun_prop
  exact (measurable_WK _ _ _).comp_aemeasurable c

variable (hi : iIndepFun X P)
include hi

theorem error_tendsto {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    TendstoInMeasure P ((fun n => WX ℓ ϑ X n) - fun n ω => FK ℓ ϑ (EnergyLaw.V0 ℓ X n ω)) atTop 0 := by
  obtain ⟨C, hC, r, hr, t₀, ht₀, h⟩ := uniform_kdk hℓ hϑ
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have lim : Tendsto (fun n => (3 + 2 * kap ℓ ^ 2) / r ^ 2 * EnergyLaw.tt n ^ 2) atTop (𝓝 0) := by
    simpa using (EnergyLaw.tt_tendsto.pow 2).const_mul ((3 + 2 * kap ℓ ^ 2) / r ^ 2)
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ lim
  have s1 := EnergyLaw.tt_tendsto.eventually (gt_mem_nhds (lt_min ht₀ (lt_min one_pos (lt_min
    (by positivity : 0 < ε / (C * (1 + r))) (by positivity : 0 < ϑ / ℓ)))))
  filter_upwards [s1] with n hn
  obtain ⟨n1, n2, n3, n4⟩ : EnergyLaw.tt n < t₀ ∧ EnergyLaw.tt n < 1 ∧
    EnergyLaw.tt n < ε / (C * (1 + r)) ∧ EnergyLaw.tt n < ϑ / ℓ := by simpa [lt_min_iff] using hn
  have t0 := EnergyLaw.tt_pos n
  have T := EnergyLaw.tail hX hi ℓ n (r := r / EnergyLaw.tt n) (by positivity)
  have eT : (3 + 2 * kap ℓ ^ 2) / (r / EnergyLaw.tt n) ^ 2 =
      (3 + 2 * kap ℓ ^ 2) / r ^ 2 * EnergyLaw.tt n ^ 2 := by field_simp
  rw [eT] at T
  refine le_trans (measureReal_mono fun ω hω => ?_) T
  have hω : ε ≤ ‖WX ℓ ϑ X n ω - FK ℓ ϑ (EnergyLaw.V0 ℓ X n ω) - 0‖ := hω
  by_contra hc
  have hc : ‖EnergyLaw.V0 ℓ X n ω‖ < r / EnergyLaw.tt n := not_le.mp hc
  have p2 : 0 < ℓ * EnergyLaw.tt n ^ 2 := by positivity
  have hK := floor_steps p2 hϑ
  have hone : 1 ≤ EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n) := by
    have h1 : ℓ * EnergyLaw.tt n ^ 2 ≤ ϑ := by
      have : EnergyLaw.tt n ^ 2 ≤ EnergyLaw.tt n := by nlinarith
      rw [lt_div_iff₀ hℓ] at n4
      nlinarith
    rw [EnergyLaw.steps, Nat.one_le_floor_iff]
    have : 1 ≤ ϑ / (ℓ * EnergyLaw.tt n ^ 2) := by rwa [le_div_iff₀ p2, one_mul]
    linarith
  have hK' : |((EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n) - 1 : ℕ) : ℝ) * (ℓ * EnergyLaw.tt n ^ 2) - ϑ| ≤
      2 * (ℓ * EnergyLaw.tt n ^ 2) := by
    rw [Nat.cast_sub hone, Nat.cast_one]
    have hK : |(EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n) : ℝ) * (ℓ * EnergyLaw.tt n ^ 2) - ϑ| ≤
      ℓ * EnergyLaw.tt n ^ 2 / 2 := hK
    rw [abs_le] at hK ⊢
    constructor <;> linarith [hK.1, hK.2]
  have b := h (EnergyLaw.tt n) _ (EnergyLaw.V0 ℓ X n ω) t0 n1.le hc.le hK'
  have b : |WX ℓ ϑ X n ω - FK ℓ ϑ (EnergyLaw.V0 ℓ X n ω)| ≤
    C * (1 + ‖EnergyLaw.V0 ℓ X n ω‖) * EnergyLaw.tt n ^ 2 := b
  rw [sub_zero, norm_eq_abs] at hω
  have c1 : (1 + ‖EnergyLaw.V0 ℓ X n ω‖) * EnergyLaw.tt n ^ 2 ≤ (1 + r) * EnergyLaw.tt n := by
    have : ‖EnergyLaw.V0 ℓ X n ω‖ * EnergyLaw.tt n ^ 2 ≤ r / EnergyLaw.tt n * EnergyLaw.tt n ^ 2 :=
      mul_le_mul_of_nonneg_right hc.le (by positivity)
    have e : r / EnergyLaw.tt n * EnergyLaw.tt n ^ 2 = r * EnergyLaw.tt n := by field_simp
    nlinarith
  have c2 : C * (1 + r) * EnergyLaw.tt n < ε := by
    rw [lt_div_iff₀ (by positivity)] at n3; linarith
  nlinarith [mul_le_mul_of_nonneg_left c1 hC.le]

/-- The limit law for KDK, with `σ_W² = ℓ⁴ sin²(ϑ/√2)/18` the variance of the DKD limit. -/
theorem limit_WX {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) {σ : NNReal}
    (hσ : (σ : ℝ) ^ 2 = ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) :
    TendstoInDistribution (WX ℓ ϑ X) atTop (id : ℝ → ℝ) (fun _ => P)
        (gaussianReal ((σ : ℝ) ^ 2 / 8) ((σ / 2) ^ 2)) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min 1 (exp (-WX ℓ ϑ X n ω))) ∂P) atTop
        (𝓝 (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 4)))) := by
  have hv : (((σ / 2) ^ 2 : NNReal) : ℝ) = 2 * (kap ℓ / 2) ^ 2 * (1 - cos (√2 * ϑ)) := by
    have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have : √2 * ϑ / 2 = ϑ / √2 := by
      rw [div_eq_div_iff two_ne_zero (by positivity)]; linear_combination ϑ * h2
    have p := EnergyLimit.variance_profile ℓ (√2 * ϑ)
    rw [this, ← hσ] at p
    push_cast
    rw [kap]
    linear_combination -(1 / 4) * p
  have L := EnergyLimit.law_Finf (kap ℓ / 2) (√2 * ϑ) hv
  let G : ℝ × ℝ → ℝ := fun g => EnergyLimit.Finf (kap ℓ / 2) (√2 * ϑ) (-g.1, -g.2)
  have cG : Continuous G := by simp only [G, EnergyLimit.Finf]; fun_prop
  have F : TendstoInDistribution (fun n ω => FK ℓ ϑ (EnergyLaw.V0 ℓ X n ω)) atTop G (fun _ => P)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have := (EnergyLaw.start_tendsto hX hi).continuous_comp (g := G) cG
    have e : (fun n ω => FK ℓ ϑ (EnergyLaw.V0 ℓ X n ω)) =
        fun n => G ∘ fun ω => (EnergyLaw.mt X n ω, X 0 ω) := by
      funext n ω
      simp only [FK, EnergyLaw.V0, G, EnergyLimit.Finf, Function.comp]; ring
    rw [e]; exact this
  have mW := aemeasurable_WX hX ℓ ϑ
  have T := tendstoInDistribution_of_tendstoInMeasure_sub (WX ℓ ϑ X) _ F
    (error_tendsto hX hi hℓ hϑ) mW
  have LG : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map G =
      gaussianReal ((((σ / 2) ^ 2 : NNReal) : ℝ) / 2) ((σ / 2) ^ 2) := by
    have e : G = EnergyLimit.Finf (kap ℓ / 2) (√2 * ϑ) ∘ Prod.map (fun x => -x) fun x => -x := rfl
    have c : Continuous (EnergyLimit.Finf (kap ℓ / 2) (√2 * ϑ)) := by
      unfold EnergyLimit.Finf; fun_prop
    have n : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg]; simp
    rw [e, ← Measure.map_map c.measurable (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
      (by fun_prop), n, L]
  have D : TendstoInDistribution (WX ℓ ϑ X) atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal (((σ / 2 : NNReal) : ℝ) ^ 2 / 2) ((σ / 2) ^ 2)) := by
    refine ⟨mW, aemeasurable_id, ?_⟩
    convert T.tendsto using 3
    rw [Measure.map_id, LG]; push_cast; rfl
  have A := EnergyLaw.acceptance_tendsto D
  have e1 : ((σ / 2 : NNReal) : ℝ) ^ 2 / 2 = (σ : ℝ) ^ 2 / 8 := by push_cast; ring
  have e2 : -((σ / 2 : NNReal) : ℝ) / 2 = -(σ : ℝ) / 4 := by push_cast; ring
  rw [e1] at D
  rw [e2] at A
  exact ⟨D, A⟩

end

/-- The energy error of a trajectory of KDK steps on `N(0, I_D)`, `D = n + 1`, with the exact score, the
step `h = ℓ D^{1/4}`, that is `h_⊥ = ℓ D^{-1/4}`, and `K = ⌊ϑ/h_⊥ + 1/2⌋` steps. -/
noncomputable def W (ℓ ϑ : ℝ) (n : ℕ) : Phase (Sp n) → ℝ :=
  energy L0 field (moves (KDK (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)))
    fun _ : Fin ⌊ϑ / (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) + 1 / 2⌋₊ => ())

theorem measurable_W (ℓ ϑ : ℝ) (n : ℕ) : Measurable (W ℓ ϑ n) := by
  obtain ⟨a, b⟩ := measurable_run' (measurable_field (E := Sp n))
    (moves (KDK (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)))
      fun _ : Fin ⌊ϑ / (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) + 1 / 2⌋₊ => ())
  have := measurable_L0 (E := Sp n)
  unfold W energy; fun_prop

theorem law_W {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (h0 : 0 < n)
    (h1 : 1 ≤ EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hi : iIndepFun X P) :
    (rho (L0 : Sp n → ℝ)).map (W ℓ ϑ n) = P.map (WX ℓ ϑ X n) := by
  have t0 := EnergyLaw.tt_pos n
  have e2 : EnergyLaw.tt n ^ 2 = ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
    rw [EnergyLaw.tt, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have eh : ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) = hh ℓ (EnergyLaw.tt n) := by
    rw [hh, e2, rpow_neg (by positivity), div_inv_eq_mul]
  have hn : nn (EnergyLaw.tt n) = cod (Sp n) := by rw [EnergyLaw.nn_tt, cod_Sp]
  let φ : ℝ × ℝ → ℝ := fun p => WK ℓ (EnergyLaw.tt n) (EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n) - 1)
    ⟨(p.2 - n) / √(2 * n) + kap ℓ, p.1⟩
  have mφ : Measurable φ := by
    refine (measurable_WK _ _ _).comp ?_
    have : (fun p : ℝ × ℝ => (⟨(p.2 - n) / √(2 * n) + kap ℓ, p.1⟩ : ℂ)) =
        fun p => (((p.2 - n) / √(2 * n) + kap ℓ : ℝ) : ℂ) + ((p.1 : ℝ) : ℂ) * Complex.I := by
      funext p; exact Complex.mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have e1 : W ℓ ϑ n =ᵐ[rho L0] φ ∘ fun z => (qq z, mm z) := by
    filter_upwards [mm_pos (E := Sp n) (n := n) (by simp) h0] with z hz
    have hs : ⌊ϑ / (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) + 1 / 2⌋₊ =
        EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n) - 1 + 1 := by
      rw [Nat.sub_add_cancel h1, EnergyLaw.steps, e2]
    rw [W, eh, hs]
    refine (energy_eq_kdk hℓ t0 hn (by rw [cod_Sp]; exact h0) _ hz).trans ?_
    simp only [φ, Function.comp_apply, VV, EnergyLaw.nn_tt]
  have e3 : WX ℓ ϑ X n =
      φ ∘ fun ω => (X 0 ω, ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2) := rfl
  have aX : AEMeasurable (fun ω => (X 0 ω, ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2)) P := by
    have := fun i => (hX i).aemeasurable
    fun_prop
  rw [Measure.map_congr e1, ← Measure.map_map mφ measurable_qm,
    law_qm (E := Sp n) (n := n) (by simp) hX hi, e3,
    AEMeasurable.map_map_of_aemeasurable mφ.aemeasurable aX]

theorem steps_pos {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n) := by
  filter_upwards [EnergyLaw.tt_tendsto.eventually (gt_mem_nhds (lt_min one_pos
    (by positivity : 0 < ϑ / ℓ)))] with n hn
  obtain ⟨n2, n4⟩ := lt_min_iff.mp hn
  have t0 := EnergyLaw.tt_pos n
  have p2 : 0 < ℓ * EnergyLaw.tt n ^ 2 := by positivity
  have h1 : ℓ * EnergyLaw.tt n ^ 2 ≤ ϑ := by
    have : EnergyLaw.tt n ^ 2 ≤ EnergyLaw.tt n := by nlinarith
    rw [lt_div_iff₀ hℓ] at n4
    nlinarith
  rw [EnergyLaw.steps, Nat.one_le_floor_iff]
  have : 1 ≤ ϑ / (ℓ * EnergyLaw.tt n ^ 2) := by rwa [le_div_iff₀ p2, one_mul]
  linarith

/-- `rem:beskos-kdk` for the sampler itself: with `z₀ ~ ρ₀ = N(0, I_D) ⊗ Unif(S)`, `h_⊥ = ℓ D^{-1/4}`,
`K = ⌊ϑ/h_⊥ + 1/2⌋` KDK steps and `σ_W² = ℓ⁴ sin²(ϑ/√2)/18`, the energy error converges in law to
`N(σ_W²/8, σ_W²/4)` and the acceptance rate converges to `2 Φ(-σ_W/4)`. -/
theorem kdk_limit {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) {σ : NNReal}
    (hσ : (σ : ℝ) ^ 2 = ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) :
    TendstoInDistribution (W ℓ ϑ) atTop (id : ℝ → ℝ) (fun n => rho (L0 : Sp n → ℝ))
        (gaussianReal ((σ : ℝ) ^ 2 / 8) ((σ / 2) ^ 2)) ∧
      Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (min 1 (exp (-W ℓ ϑ n z))) ∂rho (L0 : Sp n → ℝ)) atTop
        (𝓝 (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 4)))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
  have hi : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    change P.map id = _
    rw [Measure.map_id]
    change Measure.infinitePi (fun _ => gaussianReal 0 1) = _
    congr 1; funext i; exact (hX i).map_eq.symm
  obtain ⟨A, B⟩ := limit_WX hX hi hℓ hϑ hσ
  have ev := (eventually_gt_atTop 0).and (steps_pos hℓ hϑ)
  constructor
  · refine ⟨fun n => (measurable_W ℓ ϑ n).aemeasurable, aemeasurable_id, ?_⟩
    refine A.tendsto.congr' ?_
    filter_upwards [ev] with n hn
    exact Subtype.ext (law_W hℓ hn.1 hn.2 hX hi).symm
  · refine B.congr' ?_
    filter_upwards [ev] with n hn
    have mf : Measurable fun w : ℝ => ENNReal.ofReal (min 1 (exp (-w))) := by fun_prop
    rw [← lintegral_map' (f := fun w : ℝ => ENNReal.ofReal (min 1 (exp (-w)))) mf.aemeasurable
      (aemeasurable_WX hX ℓ ϑ n), ← law_W hℓ hn.1 hn.2 hX hi,
      lintegral_map mf (measurable_W ℓ ϑ n)]

/-- `rem:beskos-kdk`: with the step `√2 ℓ` in place of `ℓ`, KDK has the limits that `MartsLimit.marts_limit`
gives for DKD at `ℓ`. -/
theorem kdk_longer {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) {σ : NNReal}
    (hσ : (σ : ℝ) ^ 2 = ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) :
    TendstoInDistribution (W (√2 * ℓ) ϑ) atTop (id : ℝ → ℝ) (fun n => rho (L0 : Sp n → ℝ))
        (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) ∧
      Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (min 1 (exp (-W (√2 * ℓ) ϑ n z))) ∂rho (L0 : Sp n → ℝ))
        atTop (𝓝 (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 2)))) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h := kdk_limit (ℓ := √2 * ℓ) (ϑ := ϑ) (by positivity) hϑ (σ := 2 * σ) (by
    push_cast
    rw [mul_pow, mul_pow, hσ, show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, h2]; ring)
  have e1 : ((2 * σ : NNReal) : ℝ) ^ 2 / 8 = (σ : ℝ) ^ 2 / 2 := by push_cast; ring
  have e2 : (2 * σ / 2 : NNReal) = σ := by
    rw [mul_div_assoc, mul_div_cancel₀ _ (two_ne_zero)]
  have e3 : -((2 * σ : NNReal) : ℝ) / 4 = -(σ : ℝ) / 2 := by push_cast; ring
  rw [e1, e2, e3] at h
  exact h

/-- On the Gaussian, `φ^KDK + φ^DKD/2` is the constant `1/16`. -/
theorem phi_gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) (x : E) (u : Dir E) :
    KdkGeneral.phiK (fun _ => ContinuousLinearMap.id ℝ E) (fun x => -x) c x u +
      1 / 2 * KdkGeneral.phiD (fun _ => ContinuousLinearMap.id ℝ E) (fun x => -x) c x u = 1 / 16 := by
  rw [KdkGeneral.combination]
  change 1 / 16 * ⟪(u : E), (u : E)⟫ = _
  rw [real_inner_self_eq_norm_sq, Sampler.norm_dir]; ring

end RTS.LargeKdk
