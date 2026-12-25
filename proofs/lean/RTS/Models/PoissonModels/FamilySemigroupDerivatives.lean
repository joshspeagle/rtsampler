import RTS.Models.PoissonModels.FamilyMovedStart

/-!
# Derivatives of the semigroup, uniformly over a family of kinetic chains (paper: `lem:poisson`)

The theorems `merge : MdlDefs.Merge E` and `keep : MdlDefs.Keep E`. `Ex s γ n f m` is the expectation of `f` after `m` steps of size
`1/n`. After unit time all its derivatives are bounded through the size of `f` (`merge`), and up to unit time they are bounded through
the derivatives of `f` of the same order (`keep`). The constants depend on the family `Con`, the friction, the order `k` and the exponent
`θ`, and not on the bounds of the derivatives of the single force.

The proof moves the start by `w`, absorbs the move into the noise and differentiates at `w = 0`:

1. `MdlDrvMoment`: exponential moments of the energy along the path, and even moments of martingale sums.
2. `MdlDrvEta`: the shift of the noise and the log-density at `w = 0`, in terms of the derivatives of the force on the path.
3. `MdlDrvLam`: moments of the derivatives of the log-density at `w = 0`.
4. `MdlDrvDiff`: differentiation under the expectation, and the main estimate.
5. This module: `unit_time` puts the growth of the force and the moments together, with the exponent `θ / (2k + 2)` for the force.

`MdlDrvMem` shows that the hypotheses can hold, and applies both theorems to the standard normal distribution.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.MdlDrv

open ShiftedNoise KineticChain ChainBounds Schedules DerivNorm ChainDeriv MdlDefs MdlDrvMoment MdlDrvDiff

/-- The square of an exponential. -/
theorem exp_sq (θ v : ℝ) : exp (θ * v) ^ 2 = exp (2 * θ * v) := by
  rw [← exp_natCast_mul]; congr 1; push_cast; ring

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Up to unit time**, for any schedule with the bound `14` and a test function `φ z' w` that may depend on the shift `w` of the start.
Only the exponent `2 θ` has to be admissible for the family. -/
theorem unit_time (c : Con) (hc : c.Ok) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : 2 * θ ≤ c.θ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ m ≤ n,
      ∀ (a b : ℕ → (E × E) →L[ℝ] E), Good m (1 / n) 14 a b →
      ∀ (φ : E × E → E × E → ℝ) (W : E × E → ℝ) (A : ℝ), (∀ w, Measurable fun z' => φ z' w) →
        (∀ z', ContDiff ℝ ∞ (φ z')) → Measurable W → 0 ≤ A →
        (∀ i, ∃ B, 0 ≤ B ∧ ∀ z', ∀ w ∈ Metric.ball (0 : E × E) 1, dn i (φ z') w ≤ B * W z') →
        (∀ z', dn k (φ z') 0 ≤ A * exp (θ * V z')) →
        ∀ z, ∫⁻ o, ENNReal.ofReal (W (pth s γ (1 / n) z m o) ^ 2) ∂PN E < ⊤ →
        ContDiffAt ℝ ∞ (fun w => ∫ o, exp (Lam s γ (1 / n) a b z w m o) * φ (pth s γ (1 / n) z m o) w ∂PN E) 0 ∧
          dn k (fun w => ∫ o, exp (Lam s γ (1 / n) a b z w m o) * φ (pth s γ (1 / n) z m o) w ∂PN E) 0 ≤
            C * A * exp (2 * θ * V z) := by
  obtain ⟨C, C0, hC⟩ := estimate E hγ (by norm_num : (0 : ℝ) ≤ 14) k
  have t0 : 0 < 2 * θ := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + c.K (2 * θ) / c.κ (2 * θ) := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by
    rw [hB]; linarith [div_nonneg (hc.K0 _ t0 h1) (hc.κ0 _ t0 h1).1.le]
  -- the derivatives of the force are at most `D exp (η V)`, and `2 (2k + 2) η = 2 θ`
  obtain ⟨η, hη⟩ : ∃ η, η = θ / (2 * k + 2) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + ∑ i ∈ range (k + 1), |c.S i η| := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by
    rw [hD]; linarith [sum_nonneg fun i (_ : i ∈ range (k + 1)) => abs_nonneg (c.S i η)]
  have D2 : 1 ≤ D ^ (2 * (2 * k + 2)) := one_le_pow₀ D1
  have D0 : 0 ≤ D ^ (2 * (2 * k + 2)) := by linarith
  refine ⟨C * (D ^ (2 * (2 * k + 2)) * B), by positivity, fun s V hM => ?_⟩
  obtain ⟨n₀, hn₀⟩ := moment_mul hc hM t0 h1
  obtain ⟨S, hS⟩ := hM.force
  have mV := hM.cont.measurable
  refine ⟨max n₀ 1, fun n hn m hm a b hG φ W A mφ cφ mW A0 hW hφ z hW2 => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by linarith
  have hmn : (m : ℝ) * (1 / n) ≤ 1 := by rw [mul_one_div, div_le_one n0]; exact_mod_cast hm
  have mom := hn₀ n ((le_max_left _ _).trans hn) z
  rw [← hB] at mom
  have e0 : 1 ≤ exp (2 * θ * V z) := one_le_exp (mul_nonneg t0.le (hM.nonneg z))
  have g1 : ∀ z', 1 ≤ D * exp (η * V z') := fun z' =>
    one_le_mul_of_one_le_of_one_le D1 (one_le_exp (mul_nonneg η0.le (hM.nonneg z')))
  have hg : ∀ i, 1 ≤ i → i ≤ k → ∀ z' : E × E, ‖iteratedFDeriv ℝ i s z'.1‖ ≤ D * exp (η * V z') := fun i _ hi z' => by
    refine (hM.slow i η η0 z').trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    have := single_le_sum (f := fun i => |c.S i η|) (fun i _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [hD]; exact (le_abs_self _).trans (this.trans (by linarith))
  have Y1 : 1 ≤ D ^ (2 * (2 * k + 2)) * (B * exp (2 * θ * V z)) :=
    one_le_mul_of_one_le_of_one_le D2 (one_le_mul_of_one_le_of_one_le B1 e0)
  have hY : ∀ j < m, ∫⁻ o, ENNReal.ofReal ((D * exp (η * V (pth s γ (1 / n) z j o))) ^ (2 * (2 * k + 2))) ∂PN E ≤
      ENNReal.ofReal (D ^ (2 * (2 * k + 2)) * (B * exp (2 * θ * V z))) := fun j _ => by
    have e : ∀ z', (D * exp (η * V z')) ^ (2 * (2 * k + 2)) = D ^ (2 * (2 * k + 2)) * exp (2 * θ * V z') := fun z' => by
      rw [mul_pow, ← exp_natCast_mul]
      congr 2
      rw [hη]; push_cast; field_simp
    simp only [e, ENNReal.ofReal_mul D0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact mom j
  have hU : ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o)) ^ 2) ∂PN E ≤
      ENNReal.ofReal (D ^ (2 * (2 * k + 2)) * (B * exp (2 * θ * V z))) := by
    simp only [exp_sq]
    exact (mom m).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) D2))
  obtain ⟨c1, c2⟩ := hC s S hS m (1 / n) a b z (by positivity) (by rw [div_le_one n0]; exact n1) hmn hG
    (fun z' => D * exp (η * V z')) _ (by fun_prop) g1 hg Y1 hY φ W (fun z' => exp (θ * V z')) A mφ cφ mW (by fun_prop)
    A0 hW hW2 hφ hU
  exact ⟨c1, c2.trans (le_of_eq (by ring))⟩

/-- **Derivatives after unit time.** For a measurable function `f` of size `A exp (θ V)`, the expectation after `n` steps of size `1/n`
is smooth in the start, and its derivatives of order at most `k` are at most `C A exp (2 θ V)`. The constant `C` depends on the family,
the friction, `k` and `θ` only. -/
theorem merge : Merge E := by
  intro c hc γ hγ k θ h0 h4
  obtain ⟨C, C0, hC⟩ := unit_time E c hc hγ k h0 (by linarith)
  refine ⟨C, C0, fun s V hM => ?_⟩
  obtain ⟨n₁, hn₁⟩ := hC s V hM
  obtain ⟨n₂, hn₂⟩ := moment hc hM (θ := 2 * θ) (by linarith) (by linarith)
  obtain ⟨S, hS⟩ := hM.force
  have cs := hS.smooth.continuous
  have mV := hM.cont.measurable
  refine ⟨max (max n₁ n₂) 2, fun n hn A f hf => ?_⟩
  have n2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn' := (le_max_left _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh : 0 < 1 / (n : ℝ) := by positivity
  have hG := merge_good (E := E) n2
  have dc : ∀ i (r : ℝ) w, dn i (fun _ : E × E => r) w = |r| := fun i r w => by
    rw [dn, sum_range_succ']
    have : ∀ j, ‖iteratedFDeriv ℝ (j + 1) (fun _ : E × E => r) w‖ = 0 := fun j => by
      rw [iteratedFDeriv_succ_const]; simp
    simp [this]
  have key : ∀ z, ContDiffAt ℝ ∞ (Ex s γ n f n) z ∧ dn k (Ex s γ n f n) z ≤ C * A * exp (2 * θ * V z) := by
    intro z
    have e : (fun w => Ex s γ n f n (z + w)) = fun w => ∫ o, exp (Lam s γ (1 / n) (ma n) (mc n) z w n o) *
        (fun z' (_ : E × E) => f z') (pth s γ (1 / n) z n o) w ∂PN E := by
      funext w
      have me := merge_end n2 w
      have z0 : ((0 : E), (0 : E)) = 0 := rfl
      rw [Ex, integral_moved (s := s) hh hγ cs hG.sched z w n hf.1]
      simp only [me.1, me.2, z0, add_zero]
    have fin : ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z n o)) ^ 2) ∂PN E < ⊤ := by
      simp only [exp_sq]
      exact (hn₂ n ((le_max_right _ _).trans hn') z n).trans_lt ENNReal.ofReal_lt_top
    obtain ⟨c1, c2⟩ := hn₁ n ((le_max_left _ _).trans hn') n le_rfl (ma n) (mc n) hG (fun z' _ => f z')
      (fun z' => exp (θ * V z')) A (fun _ => hf.1) (fun _ => contDiff_const) (by fun_prop) hf.nonneg
      (fun i => ⟨A, hf.nonneg, fun z' w _ => by rw [dc]; exact hf.2 z'⟩) (fun z' => by rw [dc]; exact hf.2 z') z fin
    rw [← e] at c1 c2
    refine ⟨contDiffAt_shift c1, ?_⟩
    have := dn_shift (Ex s γ n f n) k z 0
    rw [add_zero] at this
    rwa [← this]
  exact ⟨contDiff_iff_contDiffAt.mpr fun z => (key z).1, fun z => (key z).2⟩

/-- **Derivatives up to unit time.** For a smooth function `f` whose derivatives of order at most `k` are at most `A exp (θ V)`, the
expectation after `m ≤ n` steps of size `1/n` is smooth in the start, and its derivatives of order at most `k` are at most
`C A exp (2 θ V)`. The bounds of the higher derivatives of `f` do not enter `C`. -/
theorem keep : Keep E := by
  intro c hc γ hγ k θ h0 h4
  obtain ⟨C, C0, hC⟩ := unit_time E c hc hγ k h0 (by linarith)
  refine ⟨C * 2 ^ k, by positivity, fun s V hM => ?_⟩
  obtain ⟨n₁, hn₁⟩ := hC s V hM
  obtain ⟨n₂, hn₂⟩ := moment hc hM (θ := 2 * (2 * θ)) (by linarith) (by linarith)
  obtain ⟨S, hS⟩ := hM.force
  obtain ⟨Cv, hCv⟩ := hM.shift
  have cs := hS.smooth.continuous
  have mV := hM.cont.measurable
  refine ⟨max (max n₁ n₂) 1, fun n hn m hm A f cf hB hf => ?_⟩
  have hn' := (le_max_left _ _).trans hn
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have hh : 0 < 1 / (n : ℝ) := by positivity
  have hG : Good (E := E) m (1 / n) 14 (ka (1 / n)) kc :=
    Good.mono (keep_good hh (by rw [mul_one_div_cancel n0.ne'])) hm
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((dn_nonneg k f 0).trans (hf 0)) (exp_pos _)
  choose B hB using hB
  have B0 : ∀ i, 0 ≤ B i := fun i => nonneg_of_mul_nonneg_left ((dn_nonneg i f 0).trans (hB i 0)) (exp_pos _)
  let T : (E × E) →L[ℝ] (E × E) := (ka (1 / n) m).prod (kc m)
  have hT : ‖T‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    have w1 := norm_fst_le w
    have w2 := norm_snd_le w
    have m0 : 0 ≤ (m : ℝ) * (1 / n) := by positivity
    have hmn : (m : ℝ) * (1 / n) ≤ 1 := by rw [mul_one_div, div_le_one n0]; exact_mod_cast hm
    refine max_le ?_ ?_
    · change ‖w.1 + ((m : ℝ) * (1 / n)) • w.2‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg m0]
      nlinarith [norm_nonneg w.2, norm_nonneg w]
    · change ‖w.2‖ ≤ _
      linarith [norm_nonneg w]
  have dom : ∀ i, ∃ B', 0 ≤ B' ∧ ∀ z', ∀ w ∈ Metric.ball (0 : E × E) 1,
      dn i (fun w => f (z' + T w)) w ≤ B' * exp (2 * θ * V z') := fun i => by
    have Bi := B0 i
    refine ⟨2 ^ i * (B i * exp (θ * (|Cv| * 5))), by positivity, fun z' w hw => ?_⟩
    refine (dn_comp_linear cf T one_le_two hT z' i w).trans ?_
    rw [mul_assoc, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left ((hB i _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) Bi)) (by positivity)
    have w1 := (mem_ball_zero_iff.mp hw).le
    have t1 : ‖T w‖ ≤ 2 := (T.le_opNorm w).trans (by nlinarith [norm_nonneg w, norm_nonneg T])
    have t2 : Cv * (1 + ‖T w‖ ^ 2) ≤ |Cv| * 5 :=
      mul_le_mul (le_abs_self Cv) (by nlinarith [norm_nonneg (T w)]) (by positivity) (abs_nonneg Cv)
    have := mul_le_mul_of_nonneg_left ((hCv z' (T w)).trans (add_le_add le_rfl t2)) h0.le
    linarith
  have at0 : ∀ z', dn k (fun w => f (z' + T w)) 0 ≤ 2 ^ k * A * exp (θ * V z') := fun z' => by
    refine (dn_comp_linear cf T one_le_two hT z' k 0).trans ?_
    rw [map_zero, add_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf z') (by positivity)
  have key : ∀ z, ContDiffAt ℝ ∞ (Ex s γ n f m) z ∧ dn k (Ex s γ n f m) z ≤ C * (2 ^ k * A) * exp (2 * θ * V z) := by
    intro z
    have e : (fun w => Ex s γ n f m (z + w)) = fun w => ∫ o, exp (Lam s γ (1 / n) (ka (1 / n)) kc z w m o) *
        (fun z' w => f (z' + T w)) (pth s γ (1 / n) z m o) w ∂PN E := by
      funext w
      rw [Ex, integral_moved (s := s) hh hγ cs hG.sched z w m cf.continuous.measurable]
      rfl
    have fin : ∫⁻ o, ENNReal.ofReal (exp (2 * θ * V (pth s γ (1 / n) z m o)) ^ 2) ∂PN E < ⊤ := by
      simp only [exp_sq]
      exact (hn₂ n ((le_max_right _ _).trans hn') z m).trans_lt ENNReal.ofReal_lt_top
    obtain ⟨c1, c2⟩ := hn₁ n ((le_max_left _ _).trans hn') m hm (ka (1 / n)) kc hG (fun z' w => f (z' + T w))
      (fun z' => exp (2 * θ * V z')) (2 ^ k * A) (fun w => cf.continuous.measurable.comp (measurable_id.add_const _))
      (fun z' => cf.comp (contDiff_const.add T.contDiff)) (by fun_prop) (by positivity) dom at0 z fin
    rw [← e] at c1 c2
    refine ⟨contDiffAt_shift c1, ?_⟩
    have := dn_shift (Ex s γ n f m) k z 0
    rw [add_zero] at this
    rwa [← this]
  exact ⟨contDiff_iff_contDiffAt.mpr fun z => (key z).1, fun z => (key z).2.trans (le_of_eq (by ring))⟩

end RTS.MdlDrv
