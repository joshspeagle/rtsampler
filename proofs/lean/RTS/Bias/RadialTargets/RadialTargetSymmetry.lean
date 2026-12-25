import RTS.Bias.RadialTargets.DoeblinRadial
import RTS.Bias.RadialTargets.NoisyTrajectoryBounds

/-!
# Radial targets (paper: `lem:gc-reduction`, `prop:gc-ergodic`)

For a target whose energy does not change under rotations, the discrete trajectories with noise commute with rotations (`equi_nF`), the trajectories
without noise satisfy `Shoot` (`shoot_nF`), and the trajectories with noise satisfy `Near` for all large `K` (`near_nF`). The constants do not depend
on the number `K` of steps, on the multiplier `a ∈ [1/2, 2]` and on the noise level. The exact flow satisfies `Shoot` as well (`shoot_flow`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.BiasRadial

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasRun BiasDrift BiasPath BiasEqui BiasShoot BiasDoeblin

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A field that commutes with rotations. -/
def Rot (s : E → E) : Prop := ∀ (g : E ≃ₗᵢ[ℝ] E) (x : E), s (g x) = g (s x)

theorem scr_rot [FiniteDimensional ℝ E] {L : E → ℝ} (dL : Differentiable ℝ L) (h : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) : Rot (scr L) := fun g x => by
  have key : ∀ y v : E, ⟪gradient L y, v⟫ = fderiv ℝ L y v := fun y v => by unfold gradient; exact InnerProductSpace.toDual_symm_apply
  have hg : HasFDerivAt (fun x => L (g x)) ((fderiv ℝ L (g x)).comp (g.toContinuousLinearEquiv : E →L[ℝ] E)) x :=
    (dL (g x)).hasFDerivAt.comp x (g.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt
  have e : (fun x => L (g x)) = L := funext fun x => h g x
  rw [e] at hg
  have eq := hg.fderiv
  have : gradient L (g x) = g (gradient L x) := by
    refine ext_inner_right ℝ fun v => ?_
    obtain ⟨w, rfl⟩ := g.surjective v
    rw [g.inner_map_map, key, key, eq]; rfl
  simp only [scr, this, map_neg]

/-- A field that commutes with rotations is parallel to the position. -/
theorem Rot.par {s : E → E} (h : Rot s) (c : ℝ) (u : Dir E) : s (c • (u : E)) = ⟪(u : E), s (c • (u : E))⟫ • (u : E) := by
  obtain ⟨y, hy⟩ : ∃ y, y = s (c • (u : E)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y - ⟪(u : E), y⟫ • (u : E) := ⟨_, rfl⟩
  have uv : ⟪v, (u : E)⟫ = 0 := by
    rw [hv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir, real_inner_comm]; ring
  have gu : (ℝ ∙ v)ᗮ.reflection (u : E) = u := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr uv)
  have gv : (ℝ ∙ v)ᗮ.reflection v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have gy : (ℝ ∙ v)ᗮ.reflection y = y := by
    have := h (ℝ ∙ v)ᗮ.reflection (c • (u : E))
    rw [map_smul, gu, ← hy] at this; exact this.symm
  have e1 : ⟪y, v⟫ = 0 := by
    have := (ℝ ∙ v)ᗮ.reflection.inner_map_map y v
    rw [gy, gv, inner_neg_right] at this; linarith
  have e2 : ⟪v, v⟫ = 0 := by
    have : ⟪v, v⟫ = ⟪y, v⟫ - ⟪(u : E), y⟫ * ⟪v, (u : E)⟫ := by
      conv_lhs => rw [hv, inner_sub_left, real_inner_smul_left, ← hv]
      rw [real_inner_comm v (u : E)]
    rw [this, e1, uv]; ring
  have v0 : v = 0 := inner_self_eq_zero.mp e2
  rw [← hy]
  rw [v0] at hv
  exact (sub_eq_zero.mp hv.symm)

/-- A kick along the velocity does nothing. -/
theorem KK_par (t : ℝ) (u : Dir E) : KK (t • (u : E)) u = u := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul, KK_zero]
  have a0 : 0 < |t| := abs_pos.mpr ht
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
  have n : ‖t • (u : E)‖ = |t| := by rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
  obtain ⟨r, hr⟩ : ∃ r, r = |t|⁻¹ * t := ⟨_, rfl⟩
  have r2 : r * r = 1 := by
    rw [hr]
    have : t * t = |t| * |t| := (abs_mul_abs_self t).symm
    field_simp; rw [sq, sq]; exact this
  have e1 : ‖t • (u : E)‖⁻¹ • t • (u : E) = r • (u : E) := by rw [n, smul_smul, hr]
  have ne : ‖r • (u : E)‖ = 1 := by
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
    exact (abs_eq_abs.mpr (mul_self_eq_one_iff.mp r2)).trans abs_one
  have Zp := Z_pos |t| ne (norm_dir u)
  refine Subtype.ext ?_
  change kick ‖t • (u : E)‖ (‖t • (u : E)‖⁻¹ • t • (u : E)) (u : E) = u
  rw [e1, n]
  have eZ : Z |t| (r • (u : E)) u = cosh |t| + r * sinh |t| := by unfold Z; rw [inner_smul_right, uu]; ring
  have num : (u : E) + (sinh |t| + (cosh |t| - 1) * ⟪(u : E), r • (u : E)⟫) • r • (u : E) = Z |t| (r • (u : E)) u • (u : E) := by
    rw [eZ, inner_smul_right, uu, smul_smul]
    have : (sinh |t| + (cosh |t| - 1) * (r * 1)) * r = r * sinh |t| + (cosh |t| - 1) * (r * r) := by ring
    rw [this, r2]; module
  unfold kick
  rw [num, smul_smul, inv_mul_cancel₀ Zp.ne', one_smul]

section word

/-- Without noise a trajectory through the origin is straight. -/
theorem st_ray {G : E → E} (hG : ∀ (c : ℝ) (u : Dir E), ∃ k : ℝ, G (c • (u : E)) = k • (u : E)) (T : List Sub) (c : ℝ) (u : Dir E) :
    st G T (c • (u : E), u) = ((c + dsum T) • (u : E), u) := by
  induction T generalizing c with
  | nil => simp [st, run, dsum]
  | cons m T ih =>
    have step : st G (m :: T) (c • (u : E), u) = st G T (act (fun _ : Unit => G) (m, ()) (c • (u : E), u)) := rfl
    rw [step]
    cases m with
    | drift a =>
      have : act (fun _ : Unit => G) (Sub.drift a, ()) (c • (u : E), u) = ((c + a) • (u : E), u) := by
        change (c • (u : E) + a • (u : E), u) = _; rw [add_smul]
      rw [this, ih, dsum]; congr 2; ring
    | kick a =>
      obtain ⟨k, hk⟩ := hG c u
      have : act (fun _ : Unit => G) (Sub.kick a, ()) (c • (u : E), u) = (c • (u : E), u) := by
        change (c • (u : E), KK (a • G (c • (u : E))) u) = _
        rw [hk, smul_smul, KK_par]
      rw [this, ih, dsum]

theorem iter_ray {G : E → E} (hG : ∀ (c : ℝ) (u : Dir E), ∃ k : ℝ, G (c • (u : E)) = k • (u : E)) (T : List Sub) (K : ℕ) (c : ℝ) (u : Dir E) :
    (st G T)^[K] (c • (u : E), u) = ((c + K * dsum T) • (u : E), u) := by
  induction K generalizing c with
  | zero => simp
  | succ K ih => rw [Function.iterate_succ_apply, st_ray hG, ih]; congr 2; push_cast; ring

/-- A word commutes with rotations. -/
theorem st_rot {G G' : E → E} (g : E ≃ₗᵢ[ℝ] E) (hG : ∀ x, G' (g x) = g (G x)) (T : List Sub) (z : Phase E) :
    st G' T (rotS g z) = rotS g (st G T z) := by
  induction T generalizing z with
  | nil => rfl
  | cons m T ih =>
    have e1 : ∀ (F : E → E) (z : Phase E), st F (m :: T) z = st F T (act (fun _ : Unit => F) (m, ()) z) := fun _ _ => rfl
    rw [e1, e1, ← ih]
    congr 1
    cases m with
    | drift a =>
      change (g z.1 + a • g (z.2 : E), rotD g z.2) = (g (z.1 + a • (z.2 : E)), rotD g z.2)
      rw [map_add, map_smul]
    | kick a =>
      change (g z.1, KK (a • G' (g z.1)) (rotD g z.2)) = (g z.1, rotD g (KK (a • G z.1) z.2))
      rw [hG, ← map_smul, KK_rot]

end word

section chain

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gn_rot {s : E → E} (hs : Rot s) {sg : E → ℝ} (hg : ∀ (g : E ≃ₗᵢ[ℝ] E) x, sg (g x) = sg x) (a : ℝ) (g : E ≃ₗᵢ[ℝ] E) (ζ x : E) :
    gn s sg a (g ζ) (g x) = g (gn s sg a ζ x) := by
  unfold gn; rw [hs, hg, map_smul, map_add, map_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem run_rot {s : E → E} (hs : Rot s) {sg : E → ℝ} (hg : ∀ (g : E ≃ₗᵢ[ℝ] E) x, sg (g x) = sg x) (a : ℝ) (g : E ≃ₗᵢ[ℝ] E) (T : List Sub) (K : ℕ)
    (ω : Fin K → E) (z : Phase E) :
    run (gn s sg a) (moves T fun i => g (ω i)) (rotS g z) = rotS g (run (gn s sg a) (moves T ω) z) := by
  induction K generalizing z with
  | zero => rw [moves_zero, moves_zero]; rfl
  | succ K ih =>
    rw [(run_succ (g := gn s sg a) T (fun i => g (ω i)) (rotS g z)).1, (run_succ (g := gn s sg a) T ω z).1,
      st_rot g (fun x => gn_rot hs hg a g (ω 0) x) T z]
    exact ih (fun i => ω i.succ) _

/-- The kernel of the discrete trajectories commutes with rotations. -/
theorem equi_nF [Nontrivial E] {s : E → E} (ms : Measurable s) (hs : Rot s) {sg : E → ℝ} (mg : Measurable sg) (hg : ∀ (g : E ≃ₗᵢ[ℝ] E) x, sg (g x) = sg x)
    (a : ℝ) (l : List Sub) (S : ℝ) (K : ℕ) : Equi (ker ((unif E).prod (noise E K)) (nF s sg a l S K)) := fun g x => by
  have mF : Measurable (nF s sg a l S K) := by
    have := (measurable_moves (meas_gn ms mg a) (l.map (scale (S / K))) K).1
    exact (this.comp (f := fun p : E × (Dir E × (Fin K → E)) => ((p.1, p.2.1), p.2.2)) (by fun_prop)).fst
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mn : MeasurePreserving (fun ω : Fin K → E => fun i => g (ω i)) (noise E K) (noise E K) :=
    measurePreserving_pi (fun _ => stdGaussian E) (fun _ => stdGaussian E) fun _ => ⟨g.continuous.measurable, stdGaussian_map g⟩
  have mp : MeasurePreserving (Prod.map (rotD g : Dir E → Dir E) fun ω : Fin K → E => fun i => g (ω i)) ((unif E).prod (noise E K))
    ((unif E).prod (noise E K)) := (⟨mr, LargeSquare.unif_rot g⟩ : MeasurePreserving (rotD g) (unif E) (unif E)).prod mn
  have mx : ∀ x : E, Measurable fun θ : Dir E × (Fin K → E) => nF s sg a l S K (x, θ) := fun x => mF.comp measurable_prodMk_left
  rw [ker_apply mF, ker_apply mF, Measure.map_map g.continuous.measurable (mx x)]
  conv_rhs => rw [← mp.map_eq]
  rw [Measure.map_map (mx (g x)) mp.measurable]
  congr 1
  funext θ
  change g (run (gn s sg a) (moves (l.map (scale (S / K))) θ.2) (x, θ.1)).1 =
    (run (gn s sg a) (moves (l.map (scale (S / K))) fun i => g (θ.2 i)) (rotS g (x, θ.1))).1
  rw [run_rot hs hg]; rfl

end chain

section uniform

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The ends of the discrete trajectories with noise. -/
noncomputable def Xn (s : E → E) (sg : E → ℝ) (a : ℝ) (l : List Sub) (S : ℝ) (K : ℕ) : E → Dir E × (Fin K → E) → E := fun x θ => nF s sg a l S K (x, θ)

/-- The ends of the discrete trajectories without noise. -/
noncomputable def Yn (s : E → E) (sg : E → ℝ) (a : ℝ) (l : List Sub) (S : ℝ) (K : ℕ) : E → Dir E → E := fun x u => nF s sg a l S K (x, (u, fun _ => 0))

theorem meas_nF {s : E → E} (ms : Measurable s) {sg : E → ℝ} (mg : Measurable sg) (a : ℝ) (l : List Sub) (S : ℝ) (K : ℕ) : Measurable (nF s sg a l S K) := by
  have := (measurable_moves (meas_gn ms mg a) (l.map (scale (S / K))) K).1
  exact (this.comp (f := fun p : E × (Dir E × (Fin K → E)) => ((p.1, p.2.1), p.2.2)) (by fun_prop)).fst

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kr_Xn [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : E → E) (sg : E → ℝ) (a : ℝ) (l : List Sub) (S : ℝ) (K : ℕ) :
    kr (Xn s sg a l S K) (noise E K) = ker ((unif E).prod (noise E K)) (nF s sg a l S K) := rfl

variable [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The discrete trajectories are Lipschitz, uniformly in `K`, and those with noise stay close to those without noise. -/
theorem near_nF (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) {S sb Ls B : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (B0 : 0 ≤ B) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ ϵ : ℝ, 0 < ϵ → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev sg sb Ls → ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
      (∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ B → ‖x'‖ ≤ B → ‖Yn (scr L) sg a l S K x u - Yn (scr L) sg a l S K x' u'‖ ≤ Λ * (‖x - x'‖ + ‖(u : E) - u'‖)) ∧
      Near (Xn (scr L) sg a l S K) (Yn (scr L) sg a l S K) (noise E K) ϵ Λ B := by
  obtain ⟨C, C0, hC⟩ := run_lip h hD l (R := B) (S := S) (sb := sb) (Ls := Ls) B0 S0.le sb0 Ls0
  obtain ⟨C', C0', hC'⟩ := near_end h hD l (R := B) (S := S) (sb := sb) (Ls := Ls) B0 S0.le sb0 Ls0
  obtain ⟨N, N0, hN⟩ := noise_small (E := E) (u := 0) (v := 1) S0 (η := 1 / 4) (by norm_num)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = exp (C * (1 + (S + N) / 2)) := ⟨_, rfl⟩
  refine ⟨Λ, by rw [hΛ]; exact one_le_exp (by positivity), fun ϵ ϵ0 => ?_⟩
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (max S (8 * C' * S / ϵ ^ 2))
  refine ⟨K₁ + 1, by omega, fun K hK sg hs a a0 a1 => ?_⟩
  have K0 : 0 < K := by omega
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KK₁ : (K₁ : ℝ) ≤ K := by exact_mod_cast (show K₁ ≤ K by omega)
  have SK : S ≤ K := (le_max_left _ _).trans (hK₁.trans KK₁)
  have KC : 8 * C' * S / ϵ ^ 2 ≤ K := (le_max_right _ _).trans (hK₁.trans KK₁)
  have t0 : 0 ≤ S / K := by positivity
  have ms := h.contScr.continuous.measurable
  have mF := meas_nF ms hs.meas a l S K
  -- the Lipschitz bound for noise with a bounded sum
  have lip : ∀ (ω : Fin K → E), S / K * ∑ k, ‖ω k‖ ≤ (S + N) / 2 → ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ B → ‖x'‖ ≤ B →
      ‖Xn (scr L) sg a l S K x (u, ω) - Xn (scr L) sg a l S K x' (u', ω)‖ ≤ Λ * (‖x - x'‖ + ‖(u : E) - u'‖) := fun ω hω x x' u u' hx hx' => by
    have H := hC K K0 sg hs a a0 a1 ω (x, u) (x', u') hx hx'
    refine (le_trans (le_add_of_nonneg_right (norm_nonneg _)) H).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hΛ]; exact exp_le_exp.mpr (by gcongr)
  refine ⟨fun x x' u u' hx hx' => lip (fun _ => 0) (by simp; positivity) x x' u u' hx hx', mF, fun x u hx => ?_, ?_⟩
  · have H := hC' K K0 SK sg hs a a0 a1 (x, u) hx K le_rfl
    have mr := (measurable_moves (meas_gn ms hs.meas a) (l.map (scale (S / K))) K).1
    have mN : Measurable fun ω : Fin K → E => ENNReal.ofReal (N2 (run (gn (scr L) sg a) (moves (l.map (scale (S / K))) ω) (x, u))
        (run (gn (scr L) sg a) (moves (l.map (scale (S / K))) fun _ : Fin K => 0) (x, u))) :=
      (meas_N2 (mr.comp (f := fun ω : Fin K → E => ((x, u), ω)) measurable_prodMk_left) measurable_const).ennreal_ofReal
    have mk := mul_meas_ge_le_lintegral₀ (μ := noise E K) mN.aemeasurable (ENNReal.ofReal (ϵ ^ 2))
    have sub : {ω : Fin K → E | ϵ < ‖Xn (scr L) sg a l S K x (u, ω) - Yn (scr L) sg a l S K x u‖} ⊆
        {ω | ENNReal.ofReal (ϵ ^ 2) ≤ ENNReal.ofReal (N2 (run (gn (scr L) sg a) (moves (l.map (scale (S / K))) ω) (x, u))
          (run (gn (scr L) sg a) (moves (l.map (scale (S / K))) fun _ : Fin K => 0) (x, u)))} := fun ω hω => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ϵ ^ 2 ≤ ‖Xn (scr L) sg a l S K x (u, ω) - Yn (scr L) sg a l S K x u‖ ^ 2 := pow_le_pow_left₀ ϵ0.le (le_of_lt hω) 2
      refine h1.trans ?_
      unfold N2
      exact le_add_of_nonneg_right (sq_nonneg _)
    have e0 : ENNReal.ofReal (ϵ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have p1 : ENNReal.ofReal (ϵ ^ 2) * noise E K {ω : Fin K → E | ϵ < ‖Xn (scr L) sg a l S K x (u, ω) - Yn (scr L) sg a l S K x u‖} ≤
        ENNReal.ofReal (ϵ ^ 2) * ENNReal.ofReal (1 / 8) := by
      refine (mul_le_mul' le_rfl (measure_mono sub)).trans (mk.trans (H.trans ?_))
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)] at KC
      rw [mul_div_assoc', div_le_iff₀ K0']; linarith
    exact (ENNReal.mul_le_mul_iff_right e0 ENNReal.ofReal_ne_top).mp p1
  · refine ⟨{ω | N < S / K * ∑ k, (0 + 1 * ‖ω k‖) ^ 2}ᶜ, by rw [compl_compl]; exact hN K K0, fun ω hω x u u' hx => ?_⟩
    have h1 : S / K * ∑ k, (0 + 1 * ‖ω k‖) ^ 2 ≤ N := not_lt.mp hω
    have h2 : S / K * ∑ k, ‖ω k‖ ≤ (S + N) / 2 := by
      have h3 : ∑ k, ‖ω k‖ ≤ ∑ k : Fin K, (1 / 2 + 1 / 2 * (0 + 1 * ‖ω k‖) ^ 2) := Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖ω k‖ - 1)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h3
      calc S / K * ∑ k, ‖ω k‖ ≤ S / K * (K * (1 / 2) + 1 / 2 * ∑ k : Fin K, (0 + 1 * ‖ω k‖) ^ 2) := by gcongr
        _ = S / 2 + 1 / 2 * (S / K * ∑ k : Fin K, (0 + 1 * ‖ω k‖) ^ 2) := by field_simp
        _ ≤ _ := by linarith
    have := lip ω h2 x x u u' hx hx
    rwa [sub_self, norm_zero, zero_add] at this

end uniform

section radial

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dsum_scale (r : ℝ) (l : List Sub) : dsum (l.map (scale r)) = r * dsum l := by
  induction l with
  | nil => simp [dsum]
  | cons m l ih => cases m <;> simp only [List.map_cons, scale, dsum, ih] <;> ring

/-- The trajectories without noise are straight through the origin and reversible. -/
theorem shoot_nF {s : E → E} (hs : Rot s) (sg : E → ℝ) (a : ℝ) {l : List Sub} (hl : Pos l) (hr : l.reverse = l) (hd : dsum l = 1) {S Λ B : ℝ} (S0 : 0 < S)
    {K : ℕ} (K0 : 0 < K) (lip : ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ B → ‖x'‖ ≤ B → ‖Yn s sg a l S K x u - Yn s sg a l S K x' u'‖ ≤ Λ * (‖x - x'‖ + ‖(u : E) - u'‖)) :
    Shoot (Yn s sg a l S K) S Λ B where
  lip := lip
  ray c u := by
    have K0' : (K : ℝ) ≠ 0 := by exact_mod_cast K0.ne'
    have hG : ∀ (c : ℝ) (u : Dir E), ∃ k : ℝ, gn s sg a 0 (c • (u : E)) = k • (u : E) := fun c u =>
      ⟨(a * (cod E : ℝ)⁻¹) * ⟪(u : E), s (c • (u : E))⟫, by
        have e : gn s sg a 0 (c • (u : E)) = (a * (cod E : ℝ)⁻¹) • s (c • (u : E)) := by unfold gn; rw [smul_zero, add_zero]
        rw [e]
        conv_lhs => rw [hs.par c u]
        rw [smul_smul]⟩
    change (run (gn s sg a) (moves (l.map (scale (S / K))) fun _ : Fin K => 0) (c • (u : E), u)).1 = _
    rw [run_rep, iter_ray hG, dsum_scale, hd]
    change (c + K * (S / K * 1)) • (u : E) = _
    congr 1; field_simp
  path x u := by
    have := nF_path (s := s) (sg := sg) (a := a) l S0.le K (x, (u, fun _ => 0))
    rwa [hl.dsum, hd, mul_one] at this
  rev x u := by
    have h0 : (moves (l.map (scale (S / K))) fun _ : Fin K => (0 : E)).reverse = moves (l.map (scale (S / K))) fun _ : Fin K => (0 : E) := by
      rw [← moves_rev (scale_rev hr _) (fun _ : Fin K => (0 : E))]; rfl
    have := run_reverse (g := gn s sg a) (moves (l.map (scale (S / K))) fun _ : Fin K => (0 : E)) (x, u)
    rw [h0] at this
    exact ⟨-(run (gn s sg a) (moves (l.map (scale (S / K))) fun _ : Fin K => (0 : E)) (x, u)).2, congrArg Prod.fst this⟩

/-- The exact flow of a field that commutes with rotations. -/
theorem shoot_flow {G : E → E} (lG : LocallyLipschitz G) (hG : ∀ (c : ℝ) (u : Dir E), ∃ k : ℝ, G (c • (u : E)) = k • (u : E)) {S B : ℝ} (S0 : 0 < S) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ ≥ Λ₀, Shoot (fun x u => (flow G S (x, u)).1) S Λ B := by
  obtain ⟨N, hN⟩ := lipschitz_flow lG B S
  refine ⟨exp (N * |S|), one_le_exp (by positivity), fun Λ hΛ => ⟨fun x x' u u' hx hx' => ?_, fun c u => ?_, fun x u => ?_, fun x u => ?_⟩⟩
  · have H := hN S (abs_of_pos S0).le (x, u) (x', u') hx hx'
    have h1 : ‖(flow G S (x, u)).1 - (flow G S (x', u')).1‖ ≤ dist (flow G S (x, u)) (flow G S (x', u')) := by
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have h2 : dist ((x, u) : Phase E) (x', u') ≤ ‖x - x'‖ + ‖(u : E) - u'‖ := by
      rw [Prod.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    calc ‖(flow G S (x, u)).1 - (flow G S (x', u')).1‖ ≤ exp (N * |S|) * dist ((x, u) : Phase E) (x', u') := h1.trans H
      _ ≤ Λ * (‖x - x'‖ + ‖(u : E) - u'‖) := mul_le_mul hΛ h2 dist_nonneg ((exp_pos _).le.trans hΛ)
  · have ray : IsRay G fun t => (((c + t) • (u : E), u) : Phase E) := fun t => by
      obtain ⟨k, hk⟩ := hG (c + t) u
      refine ⟨?_, ?_⟩
      · have := ((hasDerivAt_id t).const_add c).smul_const (u : E)
        simpa using this
      · have e : tang (G ((c + t) • (u : E))) u = 0 := by
          rw [hk, tang, inner_smul_right, real_inner_self_eq_norm_sq, norm_dir]; module
        change HasDerivAt (fun _ => (u : E)) (tang (G ((c + t) • (u : E))) u) t
        rw [e]; exact hasDerivAt_const t _
    have := ray.eq_flow lG S
    simp only [add_zero] at this
    change (flow G S (c • (u : E), u)).1 = _
    rw [← this]
  · have := disp_flow lG S (x, u)
    rwa [abs_of_pos S0] at this
  · exact ⟨-(flow G S (x, u)).2, congrArg Prod.fst (flow_flip_flow lG S (x, u))⟩

end radial

end RTS.BiasRadial
