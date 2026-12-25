import RTS.Directional.PoissonEquation.KineticDecay

/-!
# Derivatives of the chain's expectations at all times (paper: `lem:poisson`)

* `dn_keep`: up to `n` steps of size `1/n`, derivatives of `Ex f m` are bounded through those of `f`.
* `dn_merge`: after `n` steps, all derivatives of `Ex f n` are bounded through the size of `f` alone.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.ChainDeriv

open ShiftedNoise KineticChain ChainBounds ChainSmooth Schedules ChainDecay DerivNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Moving the point does not change the derivatives. -/
theorem dn_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → G) (k : ℕ) (z w : F) :
    dn k (fun w => f (z + w)) w = dn k f (z + w) := by
  simp only [dn, iteratedFDeriv_comp_add_left]

theorem contDiffAt_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {z : F}
    (h : ContDiffAt ℝ ∞ (fun w => f (z + w)) 0) : ContDiffAt ℝ ∞ f z := by
  have h' : ContDiffAt ℝ ∞ (fun w => f (z + w)) (z - z) := by rwa [sub_self]
  have q : ContDiffAt ℝ ∞ (fun x => f (z + (x - z))) z :=
    ContDiffAt.comp (g := fun w => f (z + w)) z h' (contDiffAt_id.sub contDiffAt_const)
  simpa using q

/-- Derivatives after a linear map of norm at most `R`. -/
theorem dn_comp_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    (hf : ContDiff ℝ ∞ f) (L : F →L[ℝ] F) {R : ℝ} (hR : 1 ≤ R) (hL : ‖L‖ ≤ R) (z : F) (k : ℕ) (w : F) :
    dn k (fun w => f (z + L w)) w ≤ R ^ k * dn k f (z + L w) := by
  have hg : ContDiff ℝ ∞ fun y => f (z + y) := hf.comp (contDiff_const.add contDiff_id)
  rw [dn, dn, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have q : iteratedFDeriv ℝ i (fun w => f (z + L w)) w =
      (iteratedFDeriv ℝ i (fun y => f (z + y)) (L w)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right (f := fun y => f (z + y)) hg w (by exact_mod_cast le_top)
  rw [q, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, mul_comm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg L) hL i).trans
    (pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp (mem_range.mp hi)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : E → E} {S : ℕ → ℝ} {γ : ℝ}
  {V : E × E → ℝ} {κ K θ₀ Cv : ℝ} {n₀ : ℕ}

theorem Good.mono {n m : ℕ} {h M : ℝ} {a c : ℕ → (E × E) →L[ℝ] E} (hG : Good n h M a c) (hm : m ≤ n) :
    Good m h M a c :=
  ⟨hG.sched, fun j hj => hG.ha j (hj.trans hm), fun j hj => hG.hc j (hj.trans hm),
    fun j hj => hG.hd j (hj.trans_le hm)⟩

theorem lint_exp_sq (hs : Continuous s) (L : Lyap s γ V κ K θ₀ Cv n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E × E)
    (m : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : 2 * η ≤ θ₀) :
    ∫⁻ o, ENNReal.ofReal (exp (η * V (pth s γ (1 / n) z m o)) ^ 2) ∂PN E ≤
      ENNReal.ofReal ((exp (θ₀ * (K / κ)) * exp (η * V z)) ^ 2) := by
  have := moment' hs L hn z m (θ := 2 * η) (by linarith) h1
  have e : ∀ z', exp (η * V z') ^ 2 = exp (2 * η * V z') := fun z' => by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  simp only [e]
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_pow, e]
  have : 1 ≤ exp (θ₀ * (K / κ)) := one_le_exp (mul_nonneg L.θ0.le (div_nonneg L.K0 L.κ0.le))
  gcongr
  nlinarith

variable (E) in
theorem dn_merge (hs : Force s S) (hγ : 0 < γ) (L : Lyap s γ V κ K θ₀ Cv n₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ n₀, ∀ θ, 0 ≤ θ → 2 * θ ≤ θ₀ → ∀ (A : ℝ) (f : E × E → ℝ), Gr V θ A f →
      ContDiff ℝ ∞ (Ex s γ n f n) ∧ ∀ z, dn k (Ex s γ n f n) z ≤ C * (A * exp (θ * V z)) := by
  obtain ⟨C, C0, hC⟩ := main_estimate E hs hγ (by norm_num : (0 : ℝ) ≤ 14) k
  have cs := hs.smooth.continuous
  obtain ⟨B, hB⟩ : ∃ B, B = exp (θ₀ * (K / κ)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact exp_pos _
  refine ⟨(k + 1) * C * B, by positivity, ?_⟩
  intro n hn θ h0 h1 A f hf
  have n2 : 2 ≤ n := L.n2.trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hh : 0 < 1 / (n : ℝ) := by positivity
  have hG := merge_good (E := E) n2
  have A0 := hf.nonneg
  have mV := L.cont.measurable
  have key : ∀ (A' : ℝ), 0 < A' → A ≤ A' → ∀ z, ContDiffAt ℝ ∞ (Ex s γ n f n) z ∧
      dn k (Ex s γ n f n) z ≤ C * (A' * (B * exp (θ * V z))) := by
    intro A' A1 AA z
    have e : (fun w => Ex s γ n f n (z + w)) = fun w => ∫ o, exp (Lam s γ (1 / n) (ma n) (mc n) z w n o) *
        (fun z' (_ : E × E) => f z') (pth s γ (1 / n) z n o) w ∂PN E := by
      funext w
      have me := merge_end n2 w
      have z0 : ((0 : E), (0 : E)) = 0 := rfl
      rw [Ex, integral_moved (s := s) hh hγ cs hG.sched z w n hf.1]
      simp only [me.1, me.2, z0, add_zero]
    have dc : ∀ i (r : ℝ) w, dn i (fun _ : E × E => r) w = |r| := fun i r w => by
      rw [dn, sum_range_succ']
      have : ∀ j, ‖iteratedFDeriv ℝ (j + 1) (fun _ : E × E => r) w‖ = 0 := fun j => by
        rw [iteratedFDeriv_succ_const]; simp
      simp [this]
    have W1 : ∀ z', |f z'| ≤ A' * exp (θ * V z') := fun z' => (hf.2 z').trans (by gcongr)
    have mW : Measurable fun z' : E × E => A' * exp (θ * V z') := by fun_prop
    have bd : ∫⁻ o, ENNReal.ofReal ((A' * exp (θ * V (pth s γ (1 / n) z n o))) ^ 2) ∂PN E ≤
        ENNReal.ofReal ((A' * (B * exp (θ * V z))) ^ 2) := by
      simp only [mul_pow A', ENNReal.ofReal_mul (sq_nonneg A')]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB]
      gcongr
      exact lint_exp_sq cs L hn z n h0 h1
    obtain ⟨c1, c2⟩ := hC n (1 / n) (ma n) (mc n) z hh (by rw [div_le_one n0]; exact n1)
      (by rw [mul_one_div_cancel n0.ne']) hG (fun z' _ => f z') (fun z' => A' * exp (θ * V z'))
      (fun z' => A' * exp (θ * V z')) (A' * (B * exp (θ * V z))) (fun _ => hf.1)
      (fun _ => contDiff_const) mW mW (fun z' => by rw [dc]; exact W1 z')
      (fun i => ⟨1, zero_le_one, fun z' w _ => by rw [dc, one_mul]; exact W1 z'⟩)
      (bd.trans_lt ENNReal.ofReal_lt_top) (by positivity) bd
    rw [← e] at c1 c2
    refine ⟨contDiffAt_shift c1, ?_⟩
    have := dn_shift (Ex s γ n f n) k z 0
    rw [add_zero] at this
    rwa [← this]
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => (key (A + 1) (by linarith) (by linarith) z).1, fun z => ?_⟩
  have lim : dn k (Ex s γ n f n) z ≤ C * (A * (B * exp (θ * V z))) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have p : 0 < C * (B * exp (θ * V z)) + 1 := by positivity
    have := (key (A + ε / (C * (B * exp (θ * V z)) + 1)) (by positivity)
      (le_add_of_nonneg_right (by positivity)) z).2
    refine this.trans ?_
    have q : ε / (C * (B * exp (θ * V z)) + 1) * (C * (B * exp (θ * V z))) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ p]; nlinarith
    linarith
  refine lim.trans ?_
  have : 0 ≤ (k : ℝ) * (C * (A * (B * exp (θ * V z)))) := by positivity
  linarith

variable (E) in
theorem dn_keep (hs : Force s S) (hγ : 0 < γ) (L : Lyap s γ V κ K θ₀ Cv n₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ n₀, ∀ m ≤ n, ∀ θ, 0 ≤ θ → 4 * θ ≤ θ₀ → ∀ (A : ℕ → ℝ) (f : E × E → ℝ),
      ContDiff ℝ ∞ f → (∀ i z, dn i f z ≤ A i * exp (θ * V z)) →
      ContDiff ℝ ∞ (Ex s γ n f m) ∧ ∀ z, dn k (Ex s γ n f m) z ≤ C * ((A k + 1) * exp (θ * V z)) := by
  obtain ⟨C, C0, hC⟩ := main_estimate E hs hγ (by norm_num : (0 : ℝ) ≤ 14) k
  have cs := hs.smooth.continuous
  obtain ⟨B, hB⟩ : ∃ B, B = exp (θ₀ * (K / κ)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact exp_pos _
  refine ⟨C * (2 ^ k * B), by positivity, ?_⟩
  intro n hn m hm θ h0 h1 A f cf hf
  have n2 : 2 ≤ n := L.n2.trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hh : 0 < 1 / (n : ℝ) := by positivity
  have hG : Good (E := E) m (1 / n) 14 (ka (1 / n)) kc :=
    Good.mono (keep_good hh (by rw [mul_one_div_cancel n0.ne'])) hm
  have A0 : ∀ i, 0 ≤ A i := fun i =>
    nonneg_of_mul_nonneg_left ((dn_nonneg i f 0).trans (hf i 0)) (exp_pos _)
  have mV := L.cont.measurable
  let T : (E × E) →L[ℝ] (E × E) := (ka (1 / n) m).prod (kc m)
  have hmn : (m : ℝ) * (1 / n) ≤ 1 := by
    rw [mul_one_div, div_le_one n0]; exact_mod_cast hm
  have hT : ‖T‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    have w1 := norm_fst_le w
    have w2 := norm_snd_le w
    have m0 : 0 ≤ (m : ℝ) * (1 / n) := by positivity
    refine max_le ?_ ?_
    · change ‖w.1 + ((m : ℝ) * (1 / n)) • w.2‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg m0]
      nlinarith [norm_nonneg w.2, norm_nonneg w]
    · change ‖w.2‖ ≤ _
      linarith [norm_nonneg w]
  have key : ∀ z, ContDiffAt ℝ ∞ (Ex s γ n f m) z ∧
      dn k (Ex s γ n f m) z ≤ C * (2 ^ k * (A k + 1) * (B * exp (θ * V z))) := by
    intro z
    have e : (fun w => Ex s γ n f m (z + w)) = fun w =>
        ∫ o, exp (Lam s γ (1 / n) (ka (1 / n)) kc z w m o) *
          (fun z' w => f (z' + T w)) (pth s γ (1 / n) z m o) w ∂PN E := by
      funext w
      rw [Ex, integral_moved (s := s) hh hγ cs hG.sched z w m cf.continuous.measurable]
      rfl
    have Ak := A0 k
    have mW : ∀ a η : ℝ, Measurable fun z' : E × E => a * exp (η * V z') := fun a η => by fun_prop
    have bd : ∫⁻ o, ENNReal.ofReal ((2 ^ k * (A k + 1) * exp (θ * V (pth s γ (1 / n) z m o))) ^ 2) ∂PN E ≤
        ENNReal.ofReal ((2 ^ k * (A k + 1) * (B * exp (θ * V z))) ^ 2) := by
      simp only [mul_pow (2 ^ k * (A k + 1)), ENNReal.ofReal_mul (sq_nonneg (2 ^ k * (A k + 1)))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB]
      gcongr
      exact lint_exp_sq cs L hn z m h0 (by linarith)
    have bd2 := lint_exp_sq cs L hn z m (η := 2 * θ) (by linarith) (by linarith)
    obtain ⟨c1, c2⟩ := hC m (1 / n) (ka (1 / n)) kc z hh (by rw [div_le_one n0]; exact n1) hmn hG
      (fun z' w => f (z' + T w)) (fun z' => 2 ^ k * (A k + 1) * exp (θ * V z'))
      (fun z' => exp (2 * θ * V z')) (2 ^ k * (A k + 1) * (B * exp (θ * V z)))
      (fun w => cf.continuous.measurable.comp (measurable_id.add_const _))
      (fun z' => cf.comp (contDiff_const.add T.contDiff)) (mW _ _) (by fun_prop)
      (fun z' => by
        refine (dn_comp_linear cf T one_le_two hT z' k 0).trans ?_
        rw [map_zero, add_zero, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((hf k z').trans ?_) (by positivity)
        gcongr; linarith)
      (fun i => ⟨2 ^ i * (A i * exp (θ * (Cv * 5))), by have := A0 i; positivity, fun z' w hw => by
        refine (dn_comp_linear cf T one_le_two hT z' i w).trans ?_
        rw [mul_assoc, mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left ((hf i _).trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (A0 i)
        have w1 := (mem_ball_zero_iff.mp hw).le
        have t1 : ‖T w‖ ≤ 2 := (T.le_opNorm w).trans (by nlinarith [norm_nonneg w, norm_nonneg T])
        have t2 : Cv * (1 + ‖T w‖ ^ 2) ≤ Cv * 5 :=
          mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (T w)]) L.Cv0
        have := mul_le_mul_of_nonneg_left ((L.slow z' (T w)).trans (add_le_add le_rfl t2)) h0
        linarith⟩)
      (bd2.trans_lt ENNReal.ofReal_lt_top) (by positivity) bd
    rw [← e] at c1 c2
    refine ⟨contDiffAt_shift c1, ?_⟩
    have := dn_shift (Ex s γ n f m) k z 0
    rw [add_zero] at this
    rwa [← this]
  exact ⟨contDiff_iff_contDiffAt.mpr fun z => (key z).1, fun z => (key z).2.trans (le_of_eq (by ring))⟩

end RTS.ChainDeriv
