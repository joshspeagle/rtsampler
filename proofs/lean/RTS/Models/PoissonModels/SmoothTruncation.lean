import RTS.Models.PoissonModels.ModelDefs

/-!
# Growth relative to a potential, and a smooth truncation (first module of the family `MdlCut*`)

The modules `MdlCut*` prove the Poisson equation for every `MdlDefs.Model L F` (paper: `thm:minibatch` for potentials whose derivatives
need not be bounded). They build on each other in this order.
* `MdlCutTrunc`: functions that grow more slowly than every exponential of a potential, with constants that hold for a whole family,
  and the truncation `trn M`, the identity up to `M` and constant from `2 M` on. Its derivatives have bounds that do not depend on `M`.
* `MdlCutPot`: the truncated potentials.
* `MdlCutDrift`: the energy after one step.
* `MdlCutMem`: a family of potentials with common growth is a family in the sense of `MdlDefs.Mem`.
* `MdlCutLaw`: integrals under the target.
* `MdlCut`: the theorem, with the statement `MdlDefs.Limit E` as a hypothesis. `MdlCutEx`: an example.
* `MdlCutAll`: the theorem without this hypothesis.
-/

open MeasureTheory Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlCutTrunc

open DerivNorm

section growth
variable {ι κ : Type*} {W : ι → ℝ}

/-- `f` grows more slowly than `exp (θ W)` for every `θ > 0`. The index may contain the parameter of a family. Then the constants do not
depend on this parameter. -/
def Sub (W f : ι → ℝ) : Prop := ∀ θ : ℝ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ i, |f i| ≤ A * exp (θ * W i)

theorem le_exp {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : t ≤ 1 / θ * exp (θ * t) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ, one_mul]; linarith [add_one_le_exp (θ * t)]

theorem Sub.mono {f g : ι → ℝ} (hg : Sub W g) (h : ∀ i, |f i| ≤ |g i|) : Sub W f := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hg θ hθ
  exact ⟨A, A0, fun i => (h i).trans (hA i)⟩

theorem Sub.const (hW : ∀ i, 0 ≤ W i) (c : ℝ) : Sub W fun _ => c := fun θ hθ =>
  ⟨|c|, abs_nonneg c, fun i => le_mul_of_one_le_right (abs_nonneg c) (one_le_exp (mul_nonneg hθ.le (hW i)))⟩

theorem Sub.add {f g : ι → ℝ} (hf : Sub W f) (hg : Sub W g) : Sub W fun i => f i + g i := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  obtain ⟨B, B0, hB⟩ := hg θ hθ
  exact ⟨A + B, by positivity, fun i => (abs_add_le _ _).trans (by linarith [hA i, hB i])⟩

theorem Sub.mul {f g : ι → ℝ} (hf : Sub W f) (hg : Sub W g) : Sub W fun i => f i * g i := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf (θ / 2) (by linarith)
  obtain ⟨B, B0, hB⟩ := hg (θ / 2) (by linarith)
  refine ⟨A * B, by positivity, fun i => ?_⟩
  rw [abs_mul]
  calc _ ≤ A * exp (θ / 2 * W i) * (B * exp (θ / 2 * W i)) := by
        gcongr
        · exact hA i
        · exact hB i
    _ = A * B * (exp (θ / 2 * W i) * exp (θ / 2 * W i)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

theorem Sub.pow (hW : ∀ i, 0 ≤ W i) {f : ι → ℝ} (hf : Sub W f) (k : ℕ) : Sub W fun i => f i ^ k := by
  induction k with
  | zero => simpa using Sub.const hW 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

/-- **Two regions.** Where the weight `N` is at most a multiple of `W`, `f` is bounded by a function that is slow relative to `N`.
Elsewhere it is bounded by a multiple of `1 + W`. -/
theorem Sub.regions {N g : κ → ℝ} (hg : Sub N g) (p : ι → κ) {f : ι → ℝ} {C : ℝ} (hC : 0 < C) (hW : ∀ i, 0 ≤ W i)
    (h : ∀ i, (N (p i) ≤ C * W i ∧ |f i| ≤ |g (p i)|) ∨ |f i| ≤ C * (1 + W i)) : Sub W f := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hg (θ / C) (by positivity)
  refine ⟨A + C * (1 + 1 / θ), by positivity, fun i => ?_⟩
  have e0 := exp_pos (θ * W i)
  have e1 : 1 ≤ exp (θ * W i) := one_le_exp (mul_nonneg hθ.le (hW i))
  have e2 := le_exp hθ (W i)
  rw [add_mul]
  rcases h i with ⟨a, b⟩ | b
  · have c : exp (θ / C * N (p i)) ≤ exp (θ * W i) := by
      refine exp_le_exp.mpr ?_
      calc _ ≤ θ / C * (C * W i) := by gcongr
        _ = _ := by field_simp
    have : 0 ≤ C * (1 + 1 / θ) * exp (θ * W i) := by positivity
    linarith [b.trans ((hA _).trans (mul_le_mul_of_nonneg_left c A0))]
  · have : C * (1 + W i) ≤ C * (1 + 1 / θ) * exp (θ * W i) := by
      rw [mul_assoc, add_mul, one_mul]; gcongr
    linarith [mul_nonneg A0 e0.le]

theorem Sub.lin {f : ι → ℝ} {C : ℝ} (hC : 0 < C) (hW : ∀ i, 0 ≤ W i) (h : ∀ i, |f i| ≤ C * (1 + W i)) : Sub W f :=
  (Sub.const (W := fun _ : Unit => (0 : ℝ)) (fun _ => le_rfl) 0).regions (fun _ => ()) hC hW fun i => .inr (h i)

/-- Another weight. -/
theorem Sub.swap {N g : κ → ℝ} (hg : Sub N g) (p : ι → κ) {C : ℝ} (hC : 0 < C) (hW : ∀ i, 0 ≤ W i)
    (h : ∀ i, N (p i) ≤ C * W i) : Sub W fun i => g (p i) := hg.regions p hC hW fun i => .inl ⟨h i, le_rfl⟩

end growth

section cutoff

/-- A smooth function with values in `[0, 1]` that is one up to `1` and zero from `2` on. -/
noncomputable def chi (t : ℝ) : ℝ := smoothTransition (2 - t)

theorem chi_smooth : ContDiff ℝ ∞ chi := smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem chi_one {t : ℝ} (h : t ≤ 1) : chi t = 1 := smoothTransition.one_of_one_le (by linarith)

theorem chi_zero {t : ℝ} (h : 2 ≤ t) : chi t = 0 := smoothTransition.zero_of_nonpos (by linarith)

theorem chi_nonneg (t : ℝ) : 0 ≤ chi t := smoothTransition.nonneg _

theorem chi_le (t : ℝ) : chi t ≤ 1 := smoothTransition.le_one _

/-- The integral of `chi`. -/
noncomputable def cap (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, chi u

theorem chi_int (a b : ℝ) : IntervalIntegrable chi volume a b := chi_smooth.continuous.intervalIntegrable a b

theorem cap_deriv (t : ℝ) : HasDerivAt cap (chi t) t :=
  intervalIntegral.integral_hasDerivAt_right (chi_int _ _) (chi_smooth.continuous.stronglyMeasurableAtFilter _ _)
    chi_smooth.continuous.continuousAt

theorem cap_smooth : ContDiff ℝ ∞ cap := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (cap_deriv t).differentiableAt, ?_⟩
  rw [show deriv cap = chi from funext fun t => (cap_deriv t).deriv]
  exact chi_smooth

theorem cap_mono : Monotone cap :=
  monotone_of_deriv_nonneg (fun t => (cap_deriv t).differentiableAt) fun t => by rw [(cap_deriv t).deriv]; exact chi_nonneg t

theorem cap_id {t : ℝ} (h : t ≤ 1) : cap t = t := by
  have : cap t = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := intervalIntegral.integral_congr fun u hu =>
    chi_one (hu.2.trans (max_le zero_le_one h))
  rw [this]; simp

theorem cap_const {t : ℝ} (h : 2 ≤ t) : cap t = cap 2 := by
  have a := intervalIntegral.integral_add_adjacent_intervals (chi_int 0 2) (chi_int 2 t)
  have b : ∫ u in (2 : ℝ)..t, chi u = ∫ _ in (2 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_congr fun u hu =>
    chi_zero (by rw [Set.uIcc_of_le h] at hu; exact hu.1)
  rw [b, intervalIntegral.integral_zero, add_zero] at a
  exact a.symm

theorem cap_le {t : ℝ} (h : 0 ≤ t) : cap t ≤ t := by
  have := intervalIntegral.integral_mono_on h (chi_int 0 t) intervalIntegrable_const fun u _ => chi_le u
  rw [cap]; simpa using this

/-- **The truncation** at the level `M`: the identity up to `M`, constant from `2 M` on. -/
noncomputable def trn (M t : ℝ) : ℝ := M * cap (t / M)

variable {M t : ℝ}

theorem trn_deriv (hM : 0 < M) (t : ℝ) : HasDerivAt (trn M) (chi (t / M)) t := by
  have := ((cap_deriv (t / M)).comp t ((hasDerivAt_id t).div_const M)).const_mul M
  refine this.congr_deriv ?_
  field_simp

theorem trn_smooth (M : ℝ) : ContDiff ℝ ∞ (trn M) := contDiff_const.mul (cap_smooth.comp (contDiff_id.div_const M))

theorem trn_id (hM : 0 < M) (h : t ≤ M) : trn M t = t := by
  rw [trn, cap_id ((div_le_one hM).mpr h)]; field_simp

theorem trn_const (hM : 0 < M) (h : 2 * M ≤ t) : trn M t = M * cap 2 := by
  rw [trn, cap_const ((le_div_iff₀ hM).mpr h)]

theorem trn_le (hM : 0 < M) (h : 0 ≤ t) : trn M t ≤ t := by
  have := mul_le_mul_of_nonneg_left (cap_le (div_nonneg h hM.le)) hM.le
  rwa [mul_div_cancel₀ _ hM.ne'] at this

theorem le_trn (hM : 0 < M) (h : M ≤ t) : M ≤ trn M t := by
  have := mul_le_mul_of_nonneg_left (cap_mono ((one_le_div hM).mpr h)) hM.le
  rwa [cap_id le_rfl, mul_one] at this

theorem half_le (hM : 0 < M) (h0 : 0 ≤ t) (h : t ≤ 2 * M) : t / 2 ≤ trn M t := by
  rcases le_total t M with a | a
  · rw [trn_id hM a]; linarith
  · linarith [le_trn hM a]

end cutoff

section derivatives
variable {Z G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem dn_congr {f g : Z → G} {w : Z} (h : f =ᶠ[𝓝 w] g) (k : ℕ) : dn k f w = dn k g w :=
  sum_congr rfl fun i _ => by rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]

theorem dn_cst (k : ℕ) (c : G) (w : Z) : dn k (fun _ : Z => c) w = ‖c‖ := by
  rw [dn, sum_range_succ', sum_eq_zero fun j _ => by rw [iteratedFDeriv_succ_const]; simp, zero_add, norm_iteratedFDeriv_zero]

/-- **Composition with a fixed function** whose argument stays in `[0, 2]`: the bound does not depend on the scale `M ≥ 1`. -/
theorem dn_comp {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : Z → ℝ, ContDiff ℝ ∞ f → ∀ M : ℝ, 1 ≤ M →
    ∀ w, 0 ≤ f w → f w ≤ 2 * M → dn k (fun y => η (f y / M)) w ≤ C * (1 + dn k f w) ^ k := by
  have cη : Continuous (dn k η) :=
    continuous_finsetSum _ fun i _ => (hη.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn cη.continuousOn
  refine ⟨(k + 1) * (k.factorial * |C|), by positivity, fun f hf M hM w h0 h1 => ?_⟩
  have M0 : 0 < M := by linarith
  have t : f w / M ∈ Set.Icc (0 : ℝ) 2 := ⟨by positivity, by rw [div_le_iff₀ M0]; exact h1⟩
  have D0 := dn_nonneg k f w
  have D1 : 1 ≤ 1 + dn k f w := by linarith
  have e : (fun y => f y / M) = fun y => M⁻¹ • f y := funext fun y => by rw [smul_eq_mul, div_eq_inv_mul]
  rw [mul_assoc]
  refine dn_le fun i hi => ?_
  have := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := η) (f := fun y => f y / M) (n := i) (N := ∞) hη (hf.div_const M)
    (by exact_mod_cast le_top) w (C := |C|) (D := 1 + dn k f w)
    (fun j hj => (le_dn (hj.trans hi) η _).trans ((le_abs_self _).trans ((hC _ t).trans (le_abs_self C))))
    (fun j hj hj' => by
      rw [e, iteratedFDeriv_const_smul_apply' (ca hf j w), norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have a : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
      calc _ ≤ 1 * dn k f w := by gcongr; exact le_dn (hj'.trans hi) f w
        _ ≤ 1 + dn k f w := by linarith
        _ ≤ _ := le_self_pow₀ D1 (by omega))
  refine this.trans ?_
  rw [mul_assoc, mul_assoc]
  gcongr

/-- **Derivatives of a truncated function** below twice the level. -/
theorem dn_trn (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : Z → ℝ, ContDiff ℝ ∞ f → ∀ M : ℝ, 1 ≤ M → ∀ w, 0 ≤ f w → f w ≤ 2 * M →
    dn k (fun y => trn M (f y)) w ≤ C * (1 + dn k f w) ^ (k + 1) := by
  obtain ⟨C, C0, hC⟩ := dn_comp (Z := Z) cap_smooth k
  refine ⟨1 + C, by positivity, fun f hf M hM w h0 h1 => ?_⟩
  have M0 : 0 < M := by linarith
  have D0 := dn_nonneg k f w
  have D1 : 1 ≤ 1 + dn k f w := by linarith
  have p : 0 ≤ (1 + dn k f w) ^ (k + 1) := by positivity
  rcases lt_or_ge (f w) M with a | a
  · have e : (fun y => trn M (f y)) =ᶠ[𝓝 w] f := by
      filter_upwards [hf.continuous.continuousAt.eventually_lt continuousAt_const a] with y hy
      exact trn_id M0 hy.le
    rw [dn_congr e]
    calc _ ≤ 1 + dn k f w := by linarith
      _ ≤ (1 + dn k f w) ^ (k + 1) := le_self_pow₀ D1 (by omega)
      _ ≤ _ := by nlinarith
  · have e : (fun y => trn M (f y)) = fun y => M • cap (f y / M) := rfl
    have b : M ≤ 1 + dn k f w := by linarith [(le_abs_self (f w)).trans (norm_le_dn k f w)]
    rw [e, dn_smul (f := fun y => cap (f y / M)) (cap_smooth.comp (hf.div_const M)), abs_of_pos M0]
    calc _ ≤ (1 + dn k f w) * (C * (1 + dn k f w) ^ k) :=
          mul_le_mul b (hC f hf M hM w h0 h1) (dn_nonneg _ _ _) (by positivity)
      _ = C * (1 + dn k f w) ^ (k + 1) := by ring
      _ ≤ _ := by nlinarith

/-- Beyond twice the level the truncated function is locally constant. -/
theorem dn_trn_far {f : Z → ℝ} (cf : Continuous f) {M : ℝ} (hM : 0 < M) {w : Z} (h : 2 * M < f w) (k : ℕ) :
    dn k (fun y => trn M (f y)) w = trn M (f w) := by
  have e : (fun y => trn M (f y)) =ᶠ[𝓝 w] fun _ => M * cap 2 := by
    filter_upwards [continuousAt_const.eventually_lt cf.continuousAt h] with y hy
    exact trn_const hM hy.le
  have p : 0 ≤ trn M (f w) := by linarith [le_trn hM (by linarith : M ≤ f w)]
  rw [dn_congr e, dn_cst, trn_const hM h.le, Real.norm_eq_abs, abs_of_nonneg]
  rwa [trn_const hM h.le] at p

theorem dn_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) (x : E) :
    dn k (fun y : E => ‖y‖ ^ 2) x ≤ (k + 1) * 2 ^ k * (1 + ‖x‖) ^ 2 := by
  have i : dn k (fun y : E => y) x ≤ 1 + ‖x‖ := by
    refine (dn_linear (ContinuousLinearMap.id ℝ E) k x).trans ?_
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
    nlinarith [norm_nonneg x]
  have e : (fun y : E => ‖y‖ ^ 2) = fun y => innerSL ℝ y y := funext fun y => by simp
  rw [e]
  refine (dn_bilinear (innerSL ℝ) (norm_innerSL_le ℝ) contDiff_id contDiff_id k x).trans ?_
  rw [sq]
  have := dn_nonneg k (fun y : E => y) x
  exact mul_le_mul_of_nonneg_left (mul_le_mul i i this (by positivity)) (by positivity)

end derivatives

end RTS.MdlCutTrunc
