import RTS.Optimality.FrictionMatrix.FrictionMatrixUnitTime
import RTS.Optimality.FrictionMatrix.FrictionMatrixEnergy

/-!
# Derivatives of the expectations of the chain, uniform in the step (paper: `lem:friction-matrix`)

The modules, in the order of the proof:
* `FricEnergy`: the energy `V` of the chain.
* `FricLight`, `FricCoef`: integrals over the noise, and the class `Sm` of the small coefficients in the derivative of one step.
* `FricChain`, `FricJet`: the chain rule for one step, and families of functions with small coefficients. The family of the derivatives of a family
  follows the same rule.
* `FricOne`, `FricLam`, `FricBern`: one step for the sum of the squares, and one step for the function of the method of Bernstein.
* `FricTime`: a bounded time, and one unit of time.
* This module: for every `k` the family `jt k g` of all derivatives of `g` up to the order `k`, and the main theorems.

Main theorems: `keep` (derivatives grow at most by a constant factor in a bounded time), `merge` (after `k` units of time the derivatives up to the
order `k` are bounded by the size of the function), and `derivs` (all statements together).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricMain

open FricDefs FricLight FricCoef FricChain FricJet FricTime StepExpansion CurveTaylor DerivNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The index of a derivative of order at most `k` in the coordinates. Repetitions do no harm. -/
def Ix (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℕ → Type
  | 0 => Unit
  | k + 1 => Ix E k ⊕ Ix E k × Cd E

noncomputable instance ixF : ∀ k, Fintype (Ix E k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => haveI := ixF k; inferInstanceAs (Fintype (Ix E k ⊕ Ix E k × Cd E))

noncomputable instance ixD (k : ℕ) : DecidableEq (Ix E k) := Classical.decEq _

variable [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ₀ : ℝ} {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ}

/-- The family of the derivatives of `g` up to the order `k` in the coordinates. -/
noncomputable def jt : (k : ℕ) → (E × E → ℝ) → Ix E k → E × E → ℝ
  | 0, g => fun _ => g
  | k + 1, g => jet bs (jt k g)

/-- The small coefficients for this family. -/
noncomputable def Nm (s : E → E) (Q : E → F →L[ℝ] E) : (k : ℕ) → Ix E k → Ix E k → ℝ → E × E → F → ℝ
  | 0 => fun _ _ _ _ _ => 0
  | k + 1 => dN (Sk s Q) (Nm s Q k)

theorem Nm_sm (D : Data U s Q R S α ζ₀) : ∀ k (i j : Ix E k), Sm (Nm s Q k i j)
  | 0 => fun _ _ => Sm.zero
  | k + 1 => dN_sm (Sk_sm D) (Nm_sm D k)

theorem jt_sm {g : E × E → ℝ} (hg : ContDiff ℝ ∞ g) : ∀ k i, ContDiff ℝ ∞ (jt k g i)
  | 0 => fun _ => hg
  | k + 1 => fun p => by
    rcases p with i | p
    · exact jt_sm hg k i
    · exact contDiff_dir _ (jt_sm hg k p.1)

/-- The family is bounded by the norms of the derivatives. -/
theorem jt_dn {g : E × E → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) : ∀ l i z, dn l (jt k g i) z ≤ dn (k + l) g z := by
  induction k with
  | zero => intro l i z; rw [zero_add]; exact le_rfl
  | succ k ih =>
    intro l p z
    rcases p with i | p
    · exact (ih l i z).trans (dn_mono (by omega) _ _)
    · have a := (dir_le (jt_sm hg k p.1) l p.2 z).trans (ih (l + 1) p.1 z)
      rwa [show k + (l + 1) = k + 1 + l by ring] at a

/-- The norms of the derivatives are bounded by the family. -/
theorem dn_jt {g : E × E → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) : ∀ l z, dn (k + l) g z ≤ ∑ i, dn l (jt k g i) z := by
  induction k with
  | zero =>
    intro l z
    rw [zero_add]
    exact single_le_sum (f := fun i : Ix E 0 => dn l (jt 0 g i) z) (fun _ _ => dn_nonneg _ _ _) (mem_univ (() : Unit))
  | succ k ih =>
    intro l z
    have e : ∑ p, dn l (jt (k + 1) g p) z = ∑ i, dn l (jt k g i) z + ∑ i, ∑ κ, dn l (dir (bs κ) (jt k g i)) z := by
      rw [← Fintype.sum_prod_type (f := fun p : Ix E k × Cd E => dn l (dir (bs p.2) (jt k g p.1)) z)]
      exact Fintype.sum_sum_type (f := fun p : Ix E k ⊕ Ix E k × Cd E => dn l (jet bs (jt k g) p) z)
    rw [e, ← sum_add_distrib, show k + 1 + l = k + (l + 1) by ring]
    refine (ih (l + 1) z).trans (sum_le_sum fun i _ => (dn_succ (jt_sm hg k i) l z).trans ?_)
    gcongr
    rw [← Real.norm_eq_abs]
    exact norm_le_dn _ _ _

theorem abs_jt {g : E × E → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (i : Ix E k) (z : E × E) : |jt k g i z| ≤ dn k g z := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_dn _ _ _).trans (jt_dn hg k 0 i z)

theorem dn_abs {g : E × E → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (z : E × E) : dn k g z ≤ ∑ i, |jt k g i z| := by
  refine (dn_jt hg k 0 z).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  simp [dn]

variable [MeasurableSpace F] [BorelSpace F]

theorem jt_sc (H : Energy s Q V κ K c θ₀ h₀) {g : E × E → ℝ} (hg : SC V g) : ∀ k i, SC V (jt k g i)
  | 0 => fun _ => hg
  | k + 1 => jet_sc H bs (jt_sc H hg k)

/-- **The family of the derivatives after one step.** -/
theorem jt_Op (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) {g : E × E → ℝ} (hg : SC V g) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∀ k, jt k (Op s Q h g) = Tn s Q (Nm s Q k) h (jt k g)
  | 0 => by
    funext i z
    simp [jt, Op, Tn, Ig, Nm]
  | k + 1 => by
    change jet bs (jt k (Op s Q h g)) = Tn s Q (dN (Sk s Q) (Nm s Q k)) h (jet bs (jt k g))
    rw [jt_Op D H hg h0 h1 k, jet_Tn D H (ch_co D h) (Nm_sm D k) (jt_sc H hg k) h0 h1]

theorem Op_sc (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) {g : E × E → ℝ} (hg : SC V g) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    SC V (Op s Q h g) := by
  have a := Tn_sc D H h0 h1 (Nm_sm D 0) (jt_sc H hg 0) ()
  rwa [← jt_Op D H hg h0 h1 0] at a

/-- The family of the derivatives after `m` steps. -/
theorem jt_iter (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) {g : E × E → ℝ} (hg : SC V g) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (k m : ℕ) : SC V ((Op s Q h)^[m] g) ∧ jt k ((Op s Q h)^[m] g) = (Tn s Q (Nm s Q k) h)^[m] (jt k g) := by
  induction m with
  | zero => exact ⟨hg, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨Op_sc D H ih.1 h0 h1, by rw [jt_Op D H ih.1 h0 h1 k, ih.2]⟩

theorem small (H : Energy s Q V κ K c θ₀ h₀) : ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, 0 < n ∧ 0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ h₀ := by
  have h0 := H.h0
  obtain ⟨n₁, hn⟩ := exists_nat_gt (1 / h₀)
  have p : (0 : ℝ) < n₁ := (by positivity : 0 < 1 / h₀).trans hn
  refine ⟨n₁, by exact_mod_cast p, fun n h => ?_⟩
  have q : (n₁ : ℝ) ≤ n := by exact_mod_cast h
  have r : (0 : ℝ) < n := p.trans_le q
  refine ⟨by exact_mod_cast r, by positivity, ?_⟩
  rw [div_le_iff₀ r]
  rw [div_lt_iff₀ h0] at hn
  nlinarith

/-- **Bounded times.** Up to a time `N` the derivatives of the expectations up to the order `k` grow at most by a factor that does not depend on the
step `1 / n`. -/
theorem keep (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) : Keep s Q V := by
  intro k
  refine ⟨θ₀ / 2, by linarith [H.θ0], fun θ t0 t1 L => ?_⟩
  obtain ⟨C, C0, hC⟩ := keep_fam D H (Nm_sm D k) t0 (by linarith) L
  obtain ⟨n₁, n0, hn₁⟩ := small H
  refine ⟨Fintype.card (Ix E k) * C, by positivity, n₁, n0, fun n hn m hm g hg A hA => ?_⟩
  obtain ⟨n0, h0, hh⟩ := hn₁ n hn
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((dn_nonneg k g 0).trans (hA 0)) (exp_pos _)
  obtain ⟨sc, e⟩ := jt_iter D H hg h0.le (hh.trans H.h1) k m
  refine ⟨sc, fun z => (dn_abs sc.1 k z).trans ?_⟩
  have mt : (m : ℝ) * (1 / n) ≤ L := by
    have : (m : ℝ) ≤ L * n := by exact_mod_cast hm
    rw [mul_one_div, div_le_iff₀ (by exact_mod_cast n0)]; exact this
  have b := hC _ h0 hh m mt (jt k g) (jt_sc H hg k) A A0 fun i z => (abs_jt hg.1 k i z).trans (hA z)
  rw [e]
  refine (sum_le_sum fun i _ => b i z).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **Smoothing.** After `k` units of time the derivatives of the expectations up to the order `k` are bounded by the size `A₀` of the function, up to
the multiple `1 / √n` of the size `A` of its derivatives. The constants do not depend on the step `1 / n`. -/
theorem merge (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) : Merge s Q V := by
  obtain ⟨n₁, n0, hn₁⟩ := small H
  intro k
  refine ⟨θ₀ / 2, by linarith [H.θ0], fun θ t0 t1 => ?_⟩
  suffices h : ∃ C, 0 ≤ C ∧ ∀ n ≥ n₁, ∀ g, SC V g → ∀ A₀ A : ℝ, (∀ z, |g z| ≤ A₀ * exp (θ * V z)) → (∀ z, dn k g z ≤ A * exp (θ * V z)) →
      ∀ z, dn k ((Op s Q (1 / n))^[k * n] g) z ≤ C * (A₀ + A / √n) * exp (θ * V z) by
    obtain ⟨C, C0, hC⟩ := h
    exact ⟨C, C0, n₁, n0, hC⟩
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun n _ g _ A₀ A hA₀ hA z => ?_⟩
    have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((dn_nonneg 0 g 0).trans (hA 0)) (exp_pos _)
    have e : dn 0 ((Op s Q (1 / n))^[0 * n] g) z = |g z| := by simp [dn]
    rw [e, one_mul]
    refine (hA₀ z).trans ?_
    gcongr
    linarith [div_nonneg A0 (sqrt_nonneg n)]
  | succ k ih =>
    obtain ⟨C₁, C₁0, h₁⟩ := ih
    obtain ⟨C₂, C₂0, h₂⟩ := keep_fam D H (Nm_sm D (k + 1)) t0 (by linarith) k
    obtain ⟨C₃, C₃0, h₃⟩ := bern_fam D H (Nm_sm D k) t0 (by linarith)
    refine ⟨Fintype.card (Ix E (k + 1)) * (C₃ * (C₁ + C₂)), by positivity, fun n hn g hg A₀ A hA₀ hA z => ?_⟩
    obtain ⟨n0, h0, hh⟩ := hn₁ n hn
    have h1 := hh.trans H.h1
    have n0' : (0 : ℝ) < n := by exact_mod_cast n0
    have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((dn_nonneg (k + 1) g 0).trans (hA 0)) (exp_pos _)
    have A₀0 : 0 ≤ A₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA₀ 0)) (exp_pos _)
    -- the function after `k` units of time
    obtain ⟨u, hu⟩ : ∃ u, u = (Op s Q (1 / n))^[k * n] g := ⟨_, rfl⟩
    obtain ⟨sc, eu⟩ := jt_iter D H hg h0.le h1 (k + 1) (k * n)
    have u1 : ∀ z, dn k u z ≤ C₁ * (A₀ + A / √n) * exp (θ * V z) := by
      rw [hu]; exact h₁ n hn g hg A₀ A hA₀ fun z => (dn_mono (by omega) _ _).trans (hA z)
    have u2 : ∀ p z, |jt (k + 1) u p z| ≤ C₂ * A * exp (θ * V z) := by
      rw [hu, eu]
      refine h₂ _ h0 hh (k * n) (le_of_eq ?_) _ (jt_sc H hg (k + 1)) A A0 fun i z => (abs_jt hg.1 (k + 1) i z).trans (hA z)
      push_cast; field_simp
    rw [← hu] at sc
    -- one more unit of time
    obtain ⟨sc', eu'⟩ := jt_iter D H sc h0.le h1 k n
    have a := h₃ n n0 hh (jt k u) (jt_sc H sc k) (C₁ * (A₀ + A / √n)) (C₂ * A) (by positivity) (by positivity)
      (fun i z => (abs_jt sc.1 k i z).trans (u1 z)) (fun i κ z => u2 (.inr (i, κ)) z)
    rw [← eu'] at a
    have e : (Op s Q (1 / n))^[(k + 1) * n] g = (Op s Q (1 / n))^[n] u := by
      rw [hu, ← Function.iterate_add_apply]; congr 2; ring
    rw [e]
    have a' : ∀ p : Ix E (k + 1), |jt (k + 1) ((Op s Q (1 / n))^[n] u) p z| ≤ C₃ * (C₁ * (A₀ + A / √n) + C₂ * A / √n) * exp (θ * V z) :=
      fun p => a p z
    refine (dn_abs sc'.1 (k + 1) z).trans ((sum_le_sum fun p _ => a' p).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    have q : 0 ≤ A / √n := by positivity
    have b : C₁ * (A₀ + A / √n) + C₂ * A / √n ≤ (C₁ + C₂) * (A₀ + A / √n) := by
      have : 0 ≤ C₂ * A₀ := by positivity
      rw [mul_div_assoc]; linarith
    calc _ ≤ (Fintype.card (Ix E (k + 1)) : ℝ) * (C₃ * ((C₁ + C₂) * (A₀ + A / √n)) * exp (θ * V z)) := by gcongr
      _ = _ := by ring

/-- **The bounds for the derivatives of the expectations.** Under the conditions `Data` the chain has an energy `V`, and with this energy the
derivatives of the expectations satisfy `Merge` and `Keep`. -/
theorem derivs (D : Data U s Q R S α ζ₀) : ∃ (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ), Energy s Q V κ K c θ₀ h₀ ∧ Merge s Q V ∧ Keep s Q V := by
  obtain ⟨V, κ, K, c, θ₀, h₀, H⟩ := FricEnergy.energy D
  exact ⟨V, κ, K, c, θ₀, h₀, H, merge D H, keep D H⟩

end RTS.FricMain
