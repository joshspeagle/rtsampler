import RTS.Bias.Overdamped.OverdampedDecay

/-!
# Derivatives of the chain's expectations at all times (paper: `prop:langevin-poisson`)

* `Cx`: smooth functions with derivatives of at most exponential growth.
* `crude`: every exponential moment of the chain is finite.
* `dn_keep`: up to `n` steps of size `1/n`, derivatives of `Ex f m` are bounded through those of `f`.
* `dn_merge`: after `n` steps, all derivatives of `Ex f n` are bounded through the size of `f` alone.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.OverDeriv

open ShiftedNoise OverChain OverBounds OverSmooth OverDrift OverDecay DerivNorm
open ChainBounds (Force)
open ChainDeriv (dn_shift contDiffAt_shift)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth functions with derivatives of at most exponential growth. -/
def Cx (f : E → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ i, ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z, dn i f z ≤ A * exp (B * V z)

theorem dn_cst {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (k : ℕ) (r : ℝ) (w : Z) : dn k (fun _ : Z => r) w = |r| := by
  rw [dn, sum_range_succ']
  have : ∀ j, ‖iteratedFDeriv ℝ (j + 1) (fun _ : Z => r) w‖ = 0 := fun j => by
    rw [iteratedFDeriv_succ_const]; simp
  simp [this]

variable {s : E → E} {S : ℕ → ℝ}

theorem growth (hs : Force s S) (x : E) : ‖s x‖ ≤ ‖s 0‖ + S 1 * ‖x‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := s) (C := S 1)
    (fun y _ => hs.smooth.differentiable (by simp) y) (fun y _ => by
      rw [← norm_iteratedFDeriv_one]; exact hs.bound 1 le_rfl y) (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero] at this
  linarith [norm_sub_norm_le (s x) (s 0)]

theorem growthV (hs : Force s S) (x : E) : ‖s x‖ ≤ (‖s 0‖ + S 1) * V x := by
  have a := growth hs x
  have b := norm_le_V x
  have c := V_one x
  have d : 0 ≤ S 1 := (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  have e := norm_nonneg (s 0)
  nlinarith [mul_le_mul_of_nonneg_left b d, mul_le_mul_of_nonneg_left c e]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {κ K θ₀ : ℝ} {n₀ : ℕ}

theorem crude (hs : Force s S) {n : ℕ} (hn : 1 ≤ n) (z : E) (m : ℕ) (B : ℝ) (B0 : 0 ≤ B) :
    ∫⁻ o, ENNReal.ofReal (exp (B * V (pth s (1 / n) z m o))) ∂PN E < ⊤ := by
  have cs := hs.smooth.continuous
  have mV := (V_cont (E := E)).measurable
  have d : 0 ≤ S 1 := (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have h0 : (0 : ℝ) < 1 / n := by positivity
  have h1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact n1
  obtain ⟨c, hc⟩ : ∃ c, c = ‖s 0‖ + S 1 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have r2 : √(2 * (1 / (n : ℝ))) ≤ 2 := by
    rw [sqrt_le_left (by norm_num)]; linarith
  induction m generalizing B with
  | zero => simp [pth]
  | succ m ih =>
    have mm := (measurable_pth (h := 1 / n) cs z m).mono (past_le m) le_rfl
    obtain ⟨Q, Q0, hQ⟩ := ChainSmooth.lintegral_exp_norm (E := E) (2 * B)
    have key := lintegral_next (measurable_pth (h := 1 / n) cs z m) (f := fun p : E × E =>
      ENNReal.ofReal (exp (B * (1 + c) * V p.1)) * ENNReal.ofReal (exp (2 * B * ‖p.2‖))) (by fun_prop)
    simp only at key
    have fin := ih (B * (1 + c)) (by positivity)
    calc _ ≤ ∫⁻ o, ENNReal.ofReal (exp (B * (1 + c) * V (pth s (1 / n) z m o))) * ENNReal.ofReal (exp (2 * B * ‖o m‖)) ∂PN E := by
          refine lintegral_mono fun o => ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, show pth s (1 / n) z (m + 1) o = stp s (1 / n) (pth s (1 / n) z m o) (o m) from rfl]
          refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
          generalize pth s (1 / n) z m o = x at *
          have a := growthV hs x
          rw [← hc] at a
          have v := V_nonneg x
          have x1 : V (stp s (1 / n) x (o m)) ≤ (1 + c) * V x + 2 * ‖o m‖ := by
            unfold stp
            have t1 := V_add (x + (1 / (n : ℝ)) • s x) (√(2 * (1 / (n : ℝ))) • o m)
            have t2 := V_add x ((1 / (n : ℝ)) • s x)
            have t3 : ‖(1 / (n : ℝ)) • s x‖ ≤ c * V x := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
              calc _ ≤ 1 * (c * V x) := by gcongr
                _ = _ := one_mul _
            have t4 : ‖√(2 * (1 / (n : ℝ))) • o m‖ ≤ 2 * ‖o m‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]; gcongr
            linarith
          calc _ ≤ B * ((1 + c) * V x + 2 * ‖o m‖) := by gcongr
            _ = _ := by ring
      _ = _ := key
      _ ≤ ∫⁻ o, ENNReal.ofReal (exp (B * (1 + c) * V (pth s (1 / n) z m o))) * ENNReal.ofReal Q ∂PN E := by
          refine lintegral_mono fun o => ?_
          rw [lintegral_const_mul _ (by fun_prop)]
          gcongr
      _ < ⊤ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top fin ENNReal.ofReal_lt_top

theorem lint_exp_sq (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E)
    (m : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : 2 * η ≤ θ₀) :
    ∫⁻ o, ENNReal.ofReal (exp (η * V (pth s (1 / n) z m o)) ^ 2) ∂PN E ≤
      ENNReal.ofReal ((exp (θ₀ * (K / κ)) * exp (η * V z)) ^ 2) := by
  have := moment' hs L hn z m (θ := 2 * η) (by linarith) h1
  have e : ∀ z' : E, exp (η * V z') ^ 2 = exp (2 * η * V z') := fun z' => by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  simp only [e]
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_pow, e]
  have : 1 ≤ exp (θ₀ * (K / κ)) := one_le_exp (mul_nonneg L.θ0.le (div_nonneg L.K0 L.κ0.le))
  gcongr
  nlinarith

variable (E) in
theorem dn_merge (hs : Force s S) (L : Dr s κ K θ₀ n₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ n₀, ∀ θ, 0 ≤ θ → 2 * θ ≤ θ₀ → ∀ (A : ℝ) (f : E → ℝ), Gr θ A f →
      ContDiff ℝ ∞ (Ex s n f n) ∧ ∀ z, dn k (Ex s n f n) z ≤ C * (A * exp (θ * V z)) := by
  obtain ⟨C, C0, hC⟩ := main_estimate E hs k
  have cs := hs.smooth.continuous
  obtain ⟨B, hB⟩ : ∃ B, B = exp (θ₀ * (K / κ)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact exp_pos _
  refine ⟨(k + 1) * C * B, by positivity, ?_⟩
  intro n hn θ h0 h1 A f hf
  have n2 : 2 ≤ n := L.n2.trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hh : 0 < 1 / (n : ℝ) := by positivity
  have hG := mg_good n2
  have A0 := hf.nonneg
  have mV := (V_cont (E := E)).measurable
  have key : ∀ (A' : ℝ), 0 < A' → A ≤ A' → ∀ z, ContDiffAt ℝ ∞ (Ex s n f n) z ∧
      dn k (Ex s n f n) z ≤ C * (A' * (B * exp (θ * V z))) := by
    intro A' A1 AA z
    have e : (fun w => Ex s n f n (z + w)) = fun w => ∫ o, exp (Lam s (1 / n) (mg n) z w n o) *
        (fun z' (_ : E) => f z') (pth s (1 / n) z n o) w ∂PN E := by
      funext w
      rw [Ex, integral_moved (s := s) hh cs hG.a0 z w n hf.1]
      simp only [mg_end n2, zero_smul, add_zero]
    have W1 : ∀ z', |f z'| ≤ A' * exp (θ * V z') := fun z' => (hf.2 z').trans (by gcongr)
    have mW : Measurable fun z' : E => A' * exp (θ * V z') := by fun_prop
    have bd : ∫⁻ o, ENNReal.ofReal ((A' * exp (θ * V (pth s (1 / n) z n o))) ^ 2) ∂PN E ≤
        ENNReal.ofReal ((A' * (B * exp (θ * V z))) ^ 2) := by
      simp only [mul_pow A', ENNReal.ofReal_mul (sq_nonneg A')]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB]
      gcongr
      exact lint_exp_sq cs L hn z n h0 h1
    obtain ⟨c1, c2⟩ := hC n (1 / n) (mg n) z hh (by rw [div_le_one n0]; exact n1)
      (by rw [mul_one_div_cancel n0.ne']) hG (fun z' _ => f z') (fun z' => A' * exp (θ * V z'))
      (fun _ z' => A' * exp (θ * V z')) (A' * (B * exp (θ * V z))) (fun _ => hf.1)
      (fun _ => contDiff_const) mW (fun _ => mW) (fun z' => by rw [dn_cst]; exact W1 z')
      (fun i z' w _ => by rw [dn_cst]; exact W1 z')
      (fun _ => bd.trans_lt ENNReal.ofReal_lt_top) (by positivity) bd
    rw [← e] at c1 c2
    refine ⟨contDiffAt_shift c1, ?_⟩
    have := dn_shift (Ex s n f n) k z 0
    rw [add_zero] at this
    rwa [← this]
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => (key (A + 1) (by linarith) (by linarith) z).1, fun z => ?_⟩
  have lim : dn k (Ex s n f n) z ≤ C * (A * (B * exp (θ * V z))) := by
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
theorem dn_keep (hs : Force s S) (L : Dr s κ K θ₀ n₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ n₀, ∀ m ≤ n, ∀ θ, 0 ≤ θ → 2 * θ ≤ θ₀ → ∀ (A : ℝ) (f : E → ℝ),
      Cx f → (∀ z, dn k f z ≤ A * exp (θ * V z)) →
      ContDiff ℝ ∞ (Ex s n f m) ∧ ∀ z, dn k (Ex s n f m) z ≤ C * ((A + 1) * exp (θ * V z)) := by
  obtain ⟨C, C0, hC⟩ := main_estimate E hs k
  have cs := hs.smooth.continuous
  obtain ⟨B, hB⟩ : ∃ B, B = exp (θ₀ * (K / κ)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact exp_pos _
  refine ⟨C * B, by positivity, ?_⟩
  intro n hn m hm θ h0 h1 A f cf hf
  have n2 : 2 ≤ n := L.n2.trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hh : 0 < 1 / (n : ℝ) := by positivity
  have hG : Good m (1 / n) kp := kp_good hh
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((dn_nonneg k f 0).trans (hf 0)) (exp_pos _)
  have mV := (V_cont (E := E)).measurable
  choose a b a0 b0 hab using cf.2
  have hmn : (m : ℝ) * (1 / n) ≤ 1 := by
    rw [mul_one_div, div_le_one n0]; exact_mod_cast hm
  have key : ∀ z, ContDiffAt ℝ ∞ (Ex s n f m) z ∧
      dn k (Ex s n f m) z ≤ C * ((A + 1) * (B * exp (θ * V z))) := by
    intro z
    have e : (fun w => Ex s n f m (z + w)) = fun w =>
        ∫ o, exp (Lam s (1 / n) kp z w m o) * (fun z' w => f (z' + w)) (pth s (1 / n) z m o) w ∂PN E := by
      funext w
      rw [Ex, integral_moved (s := s) hh cs hG.a0 z w m cf.1.continuous.measurable]
      simp only [kp, one_smul]
    have mW : ∀ a η : ℝ, Measurable fun z' : E => a * exp (η * V z') := fun a η => by fun_prop
    have bd : ∫⁻ o, ENNReal.ofReal (((A + 1) * exp (θ * V (pth s (1 / n) z m o))) ^ 2) ∂PN E ≤
        ENNReal.ofReal (((A + 1) * (B * exp (θ * V z))) ^ 2) := by
      simp only [mul_pow (A + 1), ENNReal.ofReal_mul (sq_nonneg (A + 1))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB]
      gcongr
      exact lint_exp_sq cs L hn z m h0 h1
    have fin : ∀ i, ∫⁻ o, ENNReal.ofReal ((a i * exp (b i) * exp (b i * V (pth s (1 / n) z m o))) ^ 2) ∂PN E < ⊤ := fun i => by
      have e2 : ∀ z' : E, (a i * exp (b i) * exp (b i * V z')) ^ 2 = (a i * exp (b i)) ^ 2 * exp (2 * b i * V z') := fun z' => by
        rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
      simp only [e2, ENNReal.ofReal_mul (sq_nonneg (a i * exp (b i)))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (crude hs (by omega) z m (2 * b i) (by have := b0 i; positivity))
    obtain ⟨c1, c2⟩ := hC m (1 / n) kp z hh (by rw [div_le_one n0]; exact n1) hmn hG
      (fun z' w => f (z' + w)) (fun z' => (A + 1) * exp (θ * V z')) (fun i z' => a i * exp (b i) * exp (b i * V z'))
      ((A + 1) * (B * exp (θ * V z)))
      (fun w => cf.1.continuous.measurable.comp (measurable_id.add_const _))
      (fun z' => cf.1.comp (contDiff_const.add contDiff_id)) (mW _ _) (fun i => mW _ _)
      (fun z' => by
        have := dn_shift f k z' 0
        rw [add_zero] at this
        rw [this]
        refine (hf z').trans ?_
        gcongr; linarith)
      (fun i z' w hw => by
        rw [dn_shift f i z' w]
        refine (hab i _).trans ?_
        rw [mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (a0 i)
        have w1 := (mem_ball_zero_iff.mp hw).le
        have := mul_le_mul_of_nonneg_left ((V_add z' w).trans (add_le_add le_rfl w1)) (b0 i)
        linarith) fin (by positivity) bd
    rw [← e] at c1 c2
    refine ⟨contDiffAt_shift c1, ?_⟩
    have := dn_shift (Ex s n f m) k z 0
    rw [add_zero] at this
    rwa [← this]
  exact ⟨contDiff_iff_contDiffAt.mpr fun z => (key z).1, fun z => (key z).2.trans (le_of_eq (by ring))⟩

end RTS.OverDeriv
