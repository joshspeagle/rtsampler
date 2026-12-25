import RTS.Optimality.FrictionMatrix.FrictionPoissonDiscounted

/-!
# The Poisson equation for a friction matrix, part 4: the discounted sum against its size (paper: `thm:friction-matrix`)

`Mn V θ₀ f` is the size of `f` relative to `exp (θ₀ V)`. For the normalized discounted sum `ps n` it is finite for every `n`, but it is not
clear at first that it stays bounded as `n → ∞`. This module bounds everything else by it:
* `size`: `|ps n| ≤ C (Mn + 1) exp (θ V)` for every `θ > 0`. The exponent `θ₀` decreases to `θ` along the chain in a bounded time.
* `der`: the same for the derivatives of every order, from `Merge` at a fixed time and `absorb`.
-/

open Real Finset Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripSize

open DerivNorm StepExpansion FricDefs FripOp FripUnif FripSum
open Schedules (Gr)

section sup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {θ : ℝ} {f : E × E → ℝ}

/-- The size of `f` relative to `exp (θ V)`. -/
noncomputable def Mn (V : E × E → ℝ) (θ : ℝ) (f : E × E → ℝ) : ℝ := ⨆ z, |f z| * exp (-(θ * V z))

theorem Mn_bdd (hf : SC V f) (θ0 : 0 < θ) : BddAbove (Set.range fun z => |f z| * exp (-(θ * V z))) := by
  obtain ⟨A, -, hA⟩ := hf.slow' θ θ0
  refine ⟨A, ?_⟩
  rintro _ ⟨z, rfl⟩
  change |f z| * exp (-(θ * V z)) ≤ A
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact hA z

theorem Mn_le (hf : SC V f) (θ0 : 0 < θ) (z : E × E) : |f z| ≤ Mn V θ f * exp (θ * V z) := by
  have := le_ciSup (Mn_bdd hf θ0) z
  change |f z| * exp (-(θ * V z)) ≤ Mn V θ f at this
  rwa [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at this

theorem Mn_nonneg (V : E × E → ℝ) (θ : ℝ) (f : E × E → ℝ) : 0 ≤ Mn V θ f :=
  Real.iSup_nonneg fun _ => mul_nonneg (abs_nonneg _) (exp_pos _).le

/-- The size is almost attained. -/
theorem Mn_near (V : E × E → ℝ) (θ : ℝ) (f : E × E → ℝ) : ∃ z, (Mn V θ f - 1) * exp (θ * V z) ≤ |f z| := by
  obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup (show Mn V θ f - 1 < ⨆ z, |f z| * exp (-(θ * V z)) from by
    change Mn V θ f - 1 < Mn V θ f; linarith)
  refine ⟨z, ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)] at hz
  exact hz.le

end sup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {s : E → E} {Q : E → F →L[ℝ] E} {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ} {g : E × E → ℝ}

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
/-- After a bounded time the exponent is as small as we like. -/
theorem time (κ0 : 0 < κ) (a0 : 0 < θ₀) {θ : ℝ} (θ0 : 0 < θ) : ∃ t : ℕ, ∀ n : ℕ, 0 < n → 0 ≤ 1 - κ * (1 / n) →
    θ₀ * (1 - κ * (1 / n)) ^ (t * n) ≤ θ := by
  obtain ⟨t, ht⟩ := exists_nat_gt (θ₀ / (κ * θ))
  refine ⟨t, fun n n0 q0 => ?_⟩
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have a : 1 - κ * (1 / (n : ℝ)) ≤ exp (-(κ * (1 / n))) := by linarith [add_one_le_exp (-(κ * (1 / (n : ℝ))))]
  have b : (1 - κ * (1 / (n : ℝ))) ^ (t * n) ≤ exp (-(κ * t)) := by
    refine (pow_le_pow_left₀ q0 a _).trans (le_of_eq ?_)
    rw [← exp_nat_mul]; congr 1; push_cast; field_simp
  have d : κ * t * exp (-(κ * t)) ≤ 1 := by
    have := add_one_le_exp (κ * t)
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith
  rw [div_lt_iff₀ (by positivity)] at ht
  have e0 := exp_pos (-(κ * t))
  calc _ ≤ θ₀ * exp (-(κ * t)) := by gcongr
    _ ≤ (t * (κ * θ)) * exp (-(κ * t)) := by gcongr
    _ = θ * (κ * t * exp (-(κ * t))) := by ring
    _ ≤ θ * 1 := by gcongr
    _ = θ := mul_one θ

variable [MeasurableSpace E] [BorelSpace E]

/-- **The size for every exponent.** -/
theorem size (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) (hM : Merge s Q V) (hK : Keep s Q V)
    (hg : SC V g) {θ : ℝ} (θ0 : 0 < θ) : ∃ C, 0 ≤ C ∧ ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, ∀ z,
      |ps s Q g n z| ≤ C * (Mn V θ₀ (ps s Q g n) + 1) * exp (θ * V z) := by
  obtain ⟨t, ht⟩ := time (κ := κ) H.κ0 H.θ0 θ0
  obtain ⟨C, C0, n₁, n10, h₁⟩ := rs_bound H cs cQ hM hK hg 0 θ0
  obtain ⟨n₂, n20, h₂⟩ := small H
  obtain ⟨n₃, n30, h₃⟩ := ph_smooth hK hg H.nonneg
  refine ⟨exp (θ₀ * (K / κ)) + t * C, by positivity, max n₁ (max n₂ n₃), by omega, fun n hn z => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨m1, m2, m3⟩ := hn
  obtain ⟨b0, b1⟩ := h₂ n m2
  have n0 : 0 < n := by omega
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨q0, q1⟩ := qn_mem n0
  have sc := h₃ n m3
  obtain ⟨M, hM'⟩ : ∃ M, M = Mn V θ₀ (ps s Q g n) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM']; exact Mn_nonneg _ _ _
  have gr : Gr V θ₀ M (ps s Q g n) := ⟨sc.1.continuous.measurable, fun z => by rw [hM']; exact Mn_le sc H.θ0 z⟩
  have a1 := (it_gr H cs cQ H.θ0.le le_rfl b0 b1 gr (t * n)).2 z
  have a2 := ht n n0 (fac H b0 b1).1
  have a3 : |(Op s Q (1 / n))^[t * n] (ps s Q g n) z| ≤ M * exp (θ₀ * (K / κ)) * exp (θ * V z) := by
    refine a1.trans ?_
    have := H.nonneg z
    gcongr
  have a4 : |rs s Q g n (t * n) z| ≤ t * C * exp (θ * V z) := by
    refine (norm_le_dn 0 _ z).trans (((h₁ n m1).2 (t * n)).2 z |>.trans (le_of_eq ?_))
    push_cast; field_simp
  rw [← hM', split H cs cQ hg b0 b1 (t * n) z]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg q0 _)]
  have a5 := pow_le_one₀ q0 q1 (n := t * n)
  have e0 := exp_pos (θ * V z)
  have a6 : 0 ≤ exp (θ₀ * (K / κ)) * exp (θ * V z) := by positivity
  have a7 : 0 ≤ t * C * M * exp (θ * V z) := by positivity
  calc _ ≤ 1 * (M * exp (θ₀ * (K / κ)) * exp (θ * V z)) + t * C * exp (θ * V z) := by gcongr
    _ ≤ _ := by nlinarith

/-- **The derivatives for every exponent.** -/
theorem der (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) (hM : Merge s Q V) (hK : Keep s Q V)
    (hg : SC V g) (k : ℕ) {θ : ℝ} (θ0 : 0 < θ) : ∃ C, 0 ≤ C ∧ ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, SC V (ps s Q g n) ∧ ∀ z,
      dn k (ps s Q g n) z ≤ C * (Mn V θ₀ (ps s Q g n) + 1) * exp (θ * V z) := by
  obtain ⟨θ₁, a0, hM'⟩ := hM k
  obtain ⟨t, ht⟩ : ∃ t, t = min θ θ₁ := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact lt_min θ0 a0
  obtain ⟨C₁, C10, n₁, n10, h₁⟩ := hM' t t0 (by rw [ht]; exact min_le_right _ _)
  obtain ⟨C₂, C20, n₂, n20, h₂⟩ := size H cs cQ hM hK hg t0
  obtain ⟨C₃, C30, n₃, n30, h₃⟩ := rs_bound H cs cQ hM hK hg k t0
  obtain ⟨n₄, n40, h₄⟩ := small H
  obtain ⟨n₅, n50, h₅⟩ := ph_smooth hK hg H.nonneg
  obtain ⟨n₆, n60, h₆⟩ := half C10
  obtain ⟨n₇, n70, h₇⟩ := sc_it hK
  refine ⟨2 * (C₁ * C₂ + k * C₃), by positivity, max (max n₁ (max n₂ n₃)) (max (max n₄ n₅) (max n₆ n₇)), by omega, fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨m1, m2, m3⟩, ⟨m4, m5⟩, m6, m7⟩ := hn
  obtain ⟨b0, b1⟩ := h₄ n m4
  have n0 : 0 < n := by omega
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨q0, q1⟩ := qn_mem n0
  have sc := h₅ n m5
  refine ⟨sc, fun z => ?_⟩
  obtain ⟨M, eM⟩ : ∃ M, M = Mn V θ₀ (ps s Q g n) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [eM]; exact Mn_nonneg _ _ _
  have s2 := h₂ n m2
  rw [← eM] at s2 ⊢
  obtain ⟨cr, br⟩ := (h₃ n m3).2 (k * n)
  have ex : ∃ A, ∀ z, dn k (ps s Q g n) z ≤ A * exp (t * V z) := by
    obtain ⟨A, -, hA⟩ := sc_dn sc k t0; exact ⟨A, hA⟩
  have ab := absorb (B := C₁ * (C₂ * (M + 1)) + k * C₃) ex (fun A hA z => by
    have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((dn_nonneg k _ z).trans (hA z)) (exp_pos _)
    have m := h₁ n m1 _ sc (C₂ * (M + 1)) A s2 hA z
    have ci : ContDiff ℝ ∞ ((Op s Q (1 / n))^[k * n] (ps s Q g n)) := (h₇ n m7 _ sc _).1
    have e : ps s Q g n = fun z => qn n ^ (k * n) • (Op s Q (1 / n))^[k * n] (ps s Q g n) z + rs s Q g n (k * n) z :=
      funext fun z => split H cs cQ hg b0 b1 (k * n) z
    have b := br z
    have e0 := exp_pos (t * V z)
    calc dn k (ps s Q g n) z ≤ dn k (fun z => qn n ^ (k * n) • (Op s Q (1 / n))^[k * n] (ps s Q g n) z) z +
          dn k (rs s Q g n (k * n)) z := by
          conv_lhs => rw [e]
          exact dn_add (ci.const_smul _) cr k z
      _ ≤ 1 * (C₁ * (C₂ * (M + 1) + A / √n) * exp (t * V z)) + k * C₃ * exp (t * V z) := by
          refine add_le_add ?_ (b.trans (le_of_eq (by push_cast; field_simp)))
          rw [dn_smul ci, abs_of_nonneg (pow_nonneg q0 _)]
          have := pow_le_one₀ q0 q1 (n := k * n)
          have := dn_nonneg k ((Op s Q (1 / n))^[k * n] (ps s Q g n)) z
          gcongr
      _ = (C₁ * (C₂ * (M + 1)) + k * C₃ + A * (C₁ / √n)) * exp (t * V z) := by ring
      _ ≤ (C₁ * (C₂ * (M + 1)) + k * C₃ + A * (1 / 2)) * exp (t * V z) := by
          have := h₆ n m6
          gcongr
      _ = _ := by ring) z
  refine ab.trans ?_
  have v0 := H.nonneg z
  have t1 : t ≤ θ := by rw [ht]; exact min_le_left _ _
  have k0 : 0 ≤ k * C₃ * M := by positivity
  calc _ ≤ 2 * (C₁ * C₂ + k * C₃) * (M + 1) * exp (t * V z) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        nlinarith
    _ ≤ _ := by gcongr

end RTS.FripSize
