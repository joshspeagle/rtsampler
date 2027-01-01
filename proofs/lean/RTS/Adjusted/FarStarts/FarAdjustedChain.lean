import RTS.Adjusted.FarStarts.FarAcceptanceRates

/-!
# The adjusted chain far from the mode (paper: `prop:f-far`)

`posK` is one iteration of the adjusted ray tracer with a full refresh, seen in the position. It is the position part of the
chain of `thm:exactness` (`adjusted`). `Far.of_grad` covers every potential with a Lipschitz gradient, with `τ = M h²/4`, and
`Far.gauss` the standard normal target, with `τ = 0`. `not_geometric`: if the trajectories begin with a DKD step, no rate
`ρ < 1` holds for almost every start.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FarChain

open Sampler FarStep FarWord FarRun FarRate

section potentials

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : E → ℝ} {s : E → E} {M h : ℝ}

/-- The first-order expansion of a function with a Lipschitz gradient. -/
theorem taylor (gr : ∀ x, HasFDerivAt L (-(innerSL ℝ (s x))) x) (hl : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (x v : E) :
    |L (x + v) - L x + ⟪s x, v⟫| ≤ M * ‖v‖ ^ 2 / 2 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L (x + t • v) - L x + t * ⟪s x, v⟫) (-⟪s (x + t • v), v⟫ + ⟪s x, v⟫) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 := (gr (x + t • v)).comp_hasDerivAt t h1
    have h3 := (h2.sub_const (L x)).add ((hasDerivAt_id t).mul_const ⟪s x, v⟫)
    refine h3.congr_deriv ?_
    simp
  have b : ∀ t ∈ Ico (0 : ℝ) 1, ‖-⟪s (x + t • v), v⟫ + ⟪s x, v⟫‖ ≤ M * ‖v‖ ^ 2 * t := fun t ht => by
    have e : -⟪s (x + t • v), v⟫ + ⟪s x, v⟫ = ⟪s x - s (x + t • v), v⟫ := by rw [inner_sub_left]; ring
    rw [e]
    calc ‖⟪s x - s (x + t • v), v⟫‖ ≤ ‖s x - s (x + t • v)‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ (M * ‖x - (x + t • v)‖) * ‖v‖ := by gcongr; exact hl _ _
      _ = M * ‖v‖ ^ 2 * t := by
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]; ring
  have B : ∀ t : ℝ, HasDerivAt (fun t : ℝ => M * ‖v‖ ^ 2 / 2 * t ^ 2) (M * ‖v‖ ^ 2 * t) t := fun t => by
    refine ((hasDerivAt_pow 2 t).const_mul _).congr_deriv ?_
    push_cast; ring
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt) (by simp) B b
    (right_mem_Icc.mpr zero_le_one)
  simpa using this

/-- Every potential with an `M`-Lipschitz gradient, with `τ = M h²/4`. -/
theorem Far.of_grad (gr : ∀ x, HasFDerivAt L (-(innerSL ℝ (s x))) x) (hl : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (M0 : 0 ≤ M)
    (h0 : 0 < h) : Far L s M h (M * h ^ 2 / 4) where
  h0 := h0
  M0 := M0
  lip := hl
  trap x u := by
    have nu : ∀ v : Dir E, ‖(h / 2) • (v : E)‖ = h / 2 := fun v => by
      rw [norm_smul, dir_norm, Real.norm_of_nonneg (by positivity), mul_one]
    have a := taylor gr hl x ((h / 2) • (u : E))
    have b := taylor gr hl (x + h • (u : E)) (-((h / 2) • (u : E)))
    have e : x + h • (u : E) + -((h / 2) • (u : E)) = x + (h / 2) • (u : E) := by module
    rw [e, norm_neg, nu, inner_neg_right, inner_smul_right] at b
    rw [nu, inner_smul_right] at a
    rw [inner_add_right, real_inner_comm (s x) (u : E), real_inner_comm (s (x + h • (u : E))) (u : E)]
    rw [abs_le] at a b ⊢
    constructor <;> nlinarith [a.1, a.2, b.1, b.2]
  mid x u u' := by
    have nu : ∀ v : Dir E, ‖(h / 2) • (v : E)‖ = h / 2 := fun v => by
      rw [norm_smul, dir_norm, Real.norm_of_nonneg (by positivity), mul_one]
    obtain ⟨y, hy⟩ : ∃ y, y = x + (h / 2) • (u : E) := ⟨_, rfl⟩
    have a := taylor gr hl y ((h / 2) • (u' : E))
    have b := taylor gr hl y (-((h / 2) • (u : E)))
    have e : y + -((h / 2) • (u : E)) = x := by rw [hy]; module
    rw [e, norm_neg, nu, inner_neg_right, inner_smul_right] at b
    rw [nu, inner_smul_right] at a
    rw [← hy, inner_add_left, real_inner_comm (s y) (u : E), real_inner_comm (s y) (u' : E)]
    rw [abs_le] at a b ⊢
    constructor <;> nlinarith [a.1, a.2, b.1, b.2]

/-- The standard normal target. Both quadrature rules are exact. -/
theorem Far.gauss (h0 : 0 < h) : Far (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) 1 h 0 where
  h0 := h0
  M0 := zero_le_one
  lip x y := by rw [one_mul, ← neg_sub', norm_neg]
  trap x u := by
    have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, dir_norm]; norm_num
    refine le_of_eq (abs_eq_zero.mpr ?_)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_neg_right, inner_smul_left, inner_smul_right, uu, RCLike.conj_to_real,
      real_inner_comm (u : E) x]
    ring
  mid x u u' := by
    have uu : ∀ v : Dir E, ⟪(v : E), (v : E)⟫ = 1 := fun v => by rw [real_inner_self_eq_norm_sq, dir_norm]; norm_num
    refine le_of_eq (abs_eq_zero.mpr ?_)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_neg_right, inner_smul_left, inner_smul_right, uu, RCLike.conj_to_real,
      real_inner_comm (u : E) x, real_inner_comm (u' : E) x, real_inner_comm (u' : E) (u : E)]
    ring

end potentials

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {s : E → E} {M h τ : ℝ}

theorem meas_fd (ms : Measurable s) : Measurable fun p : E × Unit => fd s p.2 p.1 := by
  unfold fd; exact (ms.comp measurable_fst).const_smul _

theorem meas_ac (ms : Measurable s) (mL : Measurable L) (l : List Bool) : Measurable (ac L s h l) := by
  obtain ⟨a, b⟩ := measurable_run' (meas_fd ms) (wd h l)
  unfold ac energy; fun_prop

theorem meas_en (ms : Measurable s) (l : List Bool) : Measurable fun p : Phase E => (Sampler.run (fd s) (wd h l) p).1 :=
  measurable_fst.comp (measurable_run' (meas_fd ms) (wd h l)).1

/-- One iteration of the adjusted ray tracer with a full refresh, seen in the position. -/
noncomputable def posK (ms : Measurable s) (mL : Measurable L) (h : ℝ) (l : List Bool) : Kernel E E :=
  ExactChain.draw (unif E) (ac L s h l) (fun p => (Sampler.run (fd s) (wd h l) p).1) Prod.fst (meas_ac ms mL l) (meas_en ms l) measurable_fst

variable (ms : Measurable s) (mL : Measurable L)

/-- A rejected trajectory leaves the position where it is. -/
theorem stay (hD : 2 ≤ Module.finrank ℝ E) (l : List Bool) (x : E) : 1 - rate L s h l x ≤ posK ms mL h l x {x} := by
  haveI := nontriv hD
  have ma : Measurable fun u : Dir E => ac L s h l (x, u) := (meas_ac ms mL l).comp measurable_prodMk_left
  have fin : ∫⁻ u, ac L s h l (x, u) ∂unif E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (rate_le hD l x)
  have e : 1 - rate L s h l x = ∫⁻ u, (1 - ac L s h l (x, u)) ∂unif E := by
    rw [lintegral_sub ma fin (.of_forall fun u => ac_le l _), lintegral_one, measure_univ]; rfl
  rw [e, ← lintegral_indicator_one (measurableSet_singleton x), posK,
    ExactChain.lintegral_draw _ _ _ (measurable_one.indicator (measurableSet_singleton x))]
  refine lintegral_mono fun u => ?_
  simp only [indicator_of_mem (mem_singleton x), Pi.one_apply, mul_one]
  exact le_add_self

theorem stay_pow (hD : 2 ≤ Module.finrank ℝ E) (l : List Bool) (x : E) (n : ℕ) :
    (1 - rate L s h l x) ^ n ≤ (posK ms mL h l ^ n) x {x} := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change (1 : ℝ≥0∞) ≤ (Kernel.id : Kernel E E) x {x}
    rw [Kernel.id_apply, dirac_apply' _ (measurableSet_singleton x)]; simp
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton x), pow_succ, mul_comm]
    calc (1 - rate L s h l x) * (1 - rate L s h l x) ^ n ≤ posK ms mL h l x {x} * (posK ms mL h l ^ n) x {x} := by
          gcongr; exact stay ms mL hD l x
      _ = ∫⁻ y in {x}, posK ms mL h l y {x} ∂(posK ms mL h l ^ n) x :=
          (lintegral_singleton (μ := (posK ms mL h l ^ n) x) (fun y => posK ms mL h l y {x}) x).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _

theorem markov_pow (hD : 2 ≤ Module.finrank ℝ E) (l : List Bool) (n : ℕ) : IsMarkovKernel (posK ms mL h l ^ n) := by
  haveI := nontriv hD
  haveI : IsMarkovKernel (posK ms mL h l) := ExactChain.markov_draw _ _ _ (ac_le l)
  induction n with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel E E))
  | succ n ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((posK ms mL h l ^ n) ∘ₖ posK ms mL h l))

/-- **The text after `prop:f-far`**: far from the mode a chain with a first DKD step stays for `n` iterations with probability
at least `ρ^n`, for every `ρ < 1`. -/
theorem far_stay (hF : Far L s M h τ) (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E)
    (l : List Bool) {ρ : ℝ} (ρ1 : ρ < 1) :
    ∀ᶠ x in cocompact E, ∀ n : ℕ, ENNReal.ofReal ρ ^ n ≤ (posK ms mL h (true :: l) ^ n) x {x} := by
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (far_dkd hF hs hD l) _ (ENNReal.ofReal_pos.mpr (sub_pos.mpr ρ1))] with x hx n
  refine le_trans (pow_le_pow_left' ?_ n) (stay_pow ms mL hD (true :: l) x n)
  refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx) ?_
  rcases le_or_gt 0 ρ with h0 | h0
  · calc rate L s h (true :: l) x + ENNReal.ofReal ρ ≤ ENNReal.ofReal (1 - ρ) + ENNReal.ofReal ρ := by gcongr
      _ = 1 := by rw [← ENNReal.ofReal_add (by linarith) h0]; simp
  · rw [ENNReal.ofReal_of_nonpos h0.le, add_zero]; exact rate_le hD _ x

/-- **The adjusted chain with a first DKD step is not geometrically ergodic.** -/
theorem not_geometric (hF : Far L s M h τ) (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E)
    (l : List Bool) {μ : Measure E} (hμ : (volume : Measure E) ≪ μ) (hμ' : ∀ x, μ {x} = 0) :
    ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂μ, ∀ (n : ℕ) (A : Set E), MeasurableSet A →
      |((posK ms mL h (true :: l) ^ n) x).real A - μ.real A| ≤ C x * ρ ^ n := by
  haveI := nontriv hD
  rintro ⟨ρ, ρ0, ρ1, C, hC⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (ρ + 1) / 2 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; linarith
  have r1 : r < 1 := by rw [hr]; linarith
  have ρr : ρ < r := by rw [hr]; linarith
  have ev := far_stay ms mL hF hs hD l r1
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp ev
  have pos : (volume : Measure E) Kᶜ ≠ 0 := by
    refine (hK.isClosed.isOpen_compl.measure_pos volume ?_).ne'
    by_contra hne
    have : K = univ := by rw [← compl_empty_iff]; exact not_nonempty_iff_eq_empty.mp hne
    exact NoncompactSpace.noncompact_univ (X := E) (this ▸ hK)
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Kᶜ, ∀ (n : ℕ) (A : Set E), MeasurableSet A →
      |((posK ms mL h (true :: l) ^ n) x).real A - μ.real A| ≤ C x * ρ ^ n := by
    by_contra hne
    push Not at hne
    refine pos (measure_mono_null (fun y hy => ?_) (hμ (ae_iff.mp hC)))
    obtain ⟨n, A, h1, h2⟩ := hne y hy
    exact fun hy' => absurd (hy' n A h1) (not_le.mpr h2)
  have hn : ∀ n : ℕ, r ^ n ≤ C x * ρ ^ n := fun n => by
    have a := hKs hx n
    have b := hx' n {x} (measurableSet_singleton x)
    have z : μ.real {x} = 0 := by rw [measureReal_def, hμ' x]; rfl
    rw [z, sub_zero, abs_of_nonneg measureReal_nonneg] at b
    refine le_trans ?_ b
    haveI := markov_pow ms mL hD (h := h) (true :: l) n
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ENNReal.ofReal_pow r0.le]
    exact a
  have lim : Tendsto (fun n : ℕ => C x * (ρ / r) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one r0).mpr ρr)).const_mul (C x)
  obtain ⟨n, hn'⟩ := (lim.eventually (gt_mem_nhds one_pos)).exists
  have := hn n
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at hn'
  linarith

/-! ### The link to the adjusted chain of `thm:exactness` -/

theorem wd_rev {l : List Bool} (hl : l.reverse = l) : (wd h l).reverse = wd h l := by
  have : (fun b => (sb h b).reverse) = sb h := by
    funext b; cases b <;> simp [sb, DKD, KDK]
  rw [wd, List.reverse_flatMap, hl]
  exact congrArg (fun f => l.flatMap f) this

/-- `posK` is the position part of a full refresh followed by the adjusted chain, for palindromic lists of steps. -/
theorem adjusted {l : List Bool} (hl : l.reverse = l) : ∃ (m : ℕ) (t : Fin m → Sub) (_ : ∀ i, t (Fin.rev i) = t i)
    (_ : MeasurePreserving (fun ω : Fin m → Unit => ω ∘ Fin.rev) (dirac fun _ => ()) (dirac fun _ => ())),
    (List.ofFn fun i => (t i, ())) = wd h l ∧ ∃ H : Paired (rho L) (dirac fun _ : Fin m => ())
      (fun ω => Sampler.run (fd s) (List.ofFn fun i => (t i, ω i))) Sampler.flip (fun ω => ω ∘ Fin.rev)
      (fun ω => energy L (fd s) (List.ofFn fun i => (t i, ω i))), ∀ (hD : Nontrivial E) (z : Phase E),
      ((ExactChain.adjusted H ∘ₖ LargeRadialChain.refr (unif E)) z).map Prod.fst = posK ms mL h l z.1 := by
  obtain ⟨w, hw⟩ : ∃ w, w = wd h l := ⟨_, rfl⟩
  have rv : w.reverse = w := by rw [hw, wd_rev hl]
  let t : Fin w.length → Sub := fun i => (w.get i).1
  have ht : ∀ i, t (Fin.rev i) = t i := fun i => by
    have a : (Fin.rev i).1 = w.length - 1 - i.1 := by rw [Fin.val_rev]; omega
    have h1 : i.1 < w.reverse.length := by rw [List.length_reverse]; exact i.2
    have b : w.reverse[i.1] = w[(Fin.rev i).1] := by rw [List.getElem_reverse]; simp only [a]
    have c : w.reverse[i.1] = w[i.1] := by simp only [rv]
    simp only [t, List.get_eq_getElem]
    rw [← b, c]
  have mr : Measurable fun ω : Fin w.length → Unit => ω ∘ Fin.rev :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.rev i)
  have hω : MeasurePreserving (fun ω : Fin w.length → Unit => ω ∘ Fin.rev) (dirac fun _ => ()) (dirac fun _ => ()) :=
    ⟨mr, Measure.map_dirac' mr _⟩
  have e0 : (List.ofFn fun i => (t i, ())) = w := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [t]
  have H : Paired (rho L) (dirac fun _ : Fin w.length => ())
      (fun ω => Sampler.run (fd s) (List.ofFn fun i => (t i, ω i))) Sampler.flip (fun ω => ω ∘ Fin.rev)
      (fun ω => energy L (fd s) (List.ofFn fun i => (t i, ω i))) := ray_paired (meas_fd ms) mL ht hω
  have e1 : ∀ p : Phase E, ac L s h l p =
      ENNReal.ofReal (min 1 (exp (-energy L (fd s) (List.ofFn fun i => (t i, ())) p))) := fun p => by
    rw [e0, hw]; rfl
  have e2 : ∀ p : Phase E, (Sampler.run (fd s) (wd h l) p).1 = (Sampler.run (fd s) (List.ofFn fun i => (t i, ())) p).1 := fun p => by
    rw [e0, hw]
  refine ⟨w.length, t, ht, hω, e0.trans hw, H, fun hD z => ?_⟩
  exact LargeRadialChain.position_law H (fun z => rfl) (meas_ac ms mL l) (meas_en ms l) e1 e2 z

end RTS.FarChain
