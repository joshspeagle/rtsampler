import RTS.LargeData.CostLargeData.CostOverRuns
import RTS.LargeData.GaussianRates.GaussianCoupling
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# The cost of the average of finitely many positions (paper: `cor:ld-cost`)

`thm:cost-law` says that the cost of the average of `k` positions has a limit. Here the distance to the limit is bounded by a constant over `k`. The constant is explicit in the rate of `prop:gauss-rate`,
in the bound of the covariance of the stationary law and in the energy of the start, and it does not depend on the direction.

* `near_core`: two copies of the chain on a Gaussian target come together in the sense of `BigCostPath.Near`.
* `sums_core`: the second moment of the sum of `k` positions.
* `cost_rate`: the statement above for the algorithm.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostRate

open DampCov DampLimit NoiseLimit RandomStep RateTransport RateStationary GsrForm GsrPair GsrLaw GsrCore GsrStep BigCostSum BigCostPath BigCostLaw
open GrowRuns (run)
open CostSequential (draws)
open CutSharp (pp nv half_batch)
open BatchVar (pr av)
open CostHalves (Limit)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A larger constant is allowed. -/
theorem near_mono {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {F : Z → W → Z} {f : Z → ℝ} {c c' r : ℝ} {Q : Measure (Z × Z)}
    (h : c ^ 2 ≤ c' ^ 2) (r1 : r ≤ 1) (n : Near ρ F f c r Q) : Near ρ F f c' r Q := fun j =>
  (n j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith) j)))

section general

variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H I V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q α l : ℝ} {ν : Measure B} [IsProbabilityMeasure ν]

/-- **Two copies come together.** The first copy starts from the stationary law `μs` and the second one from `X`. The numbers `a` and `N` bound the second moments of the two starts. -/
theorem near_core (D : Dat p K A H I V h c s q α l) (hν : ∀ b, ν.real {b} = p b) (hn : ∑ b, p b • n b = 0) {a : ℝ} (a0 : 0 ≤ a) {μs : Measure (E × E)}
    (f2 : Fin2 m μs) (inv : Pc ν K H n m h c s ∘ₘ μs = μs) (top : ∀ z, ∫ w, lin m z w ^ 2 ∂μs ≤ a * Gs I V z) {X : Measure (E × E)} (fX : Fin2 m X) {N : ℝ}
    (N0 : 0 ≤ N) (hX : ∀ z, ∫ w, lin m z w ^ 2 ∂X ≤ N * Gt A I V h c z) (u : E) :
    Near (ν.prod (stdGaussian E)) (fun z o => Gm K H n m h c s (z, o)) (fun z => ⟪u, z.1 - m⟫) √(kap h c α l * ⟪u, I u⟫ * (5 / 3 * a + N)) (rg h c α l) (μs.prod X) := by
  intro j
  have K0 : 0 ≤ kap h c α l := by unfold kap; linarith [D.Qh0]
  have U0 := D.U0 u
  have k := pos_le (n := n) (m := m) D hν (P := μs.prod X) (N := 5 / 3 * a + N) (by positivity) (fun z =>
    (dd_prod D hν hn a0 f2 inv top fX z).trans (ENNReal.ofReal_le_ofReal (by rw [add_mul]; linarith [hX z]))) j u
  have e : ∀ q : (E × E) × (E × E), ⟪u, q.1.1 - m⟫ - ⟪u, q.2.1 - m⟫ = ⟪u, q.1.1 - q.2.1⟫ := fun q => by rw [← inner_sub_right]; congr 1; abel
  simp only [e]
  refine k.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [sq_sqrt (by positivity)]; ring

/-- **The second moment of the sum of `k` positions.** The number `R u` does not depend on the start, and the bound of the error does not depend on `k`. All positions are square integrable. -/
theorem sums_core (D : Dat p K A H I V h c s q α l) (hν : ∀ b, ν.real {b} = p b) (hn : ∑ b, p b • n b = 0) {a : ℝ} (a0 : 0 ≤ a) {Γ : E × E → ℝ}
    (b1 : ∀ z, Γ z ≤ a * Gs I V z) (lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z,
      |∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k - Γ z| ≤ C * γ ^ k * Gs I V z) :
    ∃ R : E → ℝ, ∀ (X : Measure (E × E)) (N : ℝ), Fin2 m X → 0 ≤ N → ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X ≤ ENNReal.ofReal N → ∀ u : E,
      (∀ i : ℕ, MemLp (fun o : (E × E) × (ℕ → B × E) => ⟪u, (run (fun z o => Gm K H n m h c s (z, o)) o.1 o.2 i).1 - m⟫) 2 (X.prod (draws (ν.prod (stdGaussian E))))) ∧ ∀ k : ℕ,
      |∫ o : (E × E) × (ℕ → B × E), (∑ j ∈ range k, ⟪u, (run (fun z o => Gm K H n m h c s (z, o)) o.1 o.2 (j + 1)).1 - m⟫) ^ 2 ∂X.prod (draws (ν.prod (stdGaussian E))) - k * R u| ≤
        48 * (kap h c α l * ⟪u, I u⟫ * (10 / 3 * a + N)) / rg h c α l ^ 2 := by
  obtain ⟨μs, pμ, inv, f2, uni⟩ := law_exists (n := n) (m := m) D hν
  have mom := stat_moments hν lim f2 inv
  have top : ∀ z, ∫ w, lin m z w ^ 2 ∂μs ≤ a * Gs I V z := fun z => by rw [mom]; exact b1 z
  obtain ⟨r0, r1⟩ := D.rg_mem
  have K0 : 0 ≤ kap h c α l := by unfold kap; linarith [D.Qh0]
  have mG : Measurable fun q : (E × E) × (B × E) => Gm K H n m h c s (q.1, q.2) := Gm_meas
  refine ⟨fun u => rate (Pk (ν.prod (stdGaussian E)) fun z o => Gm K H n m h c s (z, o)) μs fun z => ⟪u, z.1 - m⟫, fun X N fX N0 hX u => ?_⟩
  have pX := fX.1
  have U0 := D.U0 u
  have lx : (fun o : E × E => ⟪u, o.1 - m⟫) = lin m (u, 0) := funext fun o => by simp [lin]
  have mf : Measurable fun o : E × E => ⟪u, o.1 - m⟫ := (by fun_prop : Continuous fun o : E × E => ⟪u, o.1 - m⟫).measurable
  have L2 : MemLp (fun o : E × E => ⟪u, o.1 - m⟫) 2 μs := by rw [lx]; exact f2.2 (u, 0)
  have m0 : ∫ o, ⟪u, o.1 - m⟫ ∂μs = 0 := by
    have := stat_mean D hν hn a0 f2 inv top (u, 0)
    rwa [← lx] at this
  have n1 := near_mono (c' := √(kap h c α l * ⟪u, I u⟫ * (10 / 3 * a + N))) (by
      rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg K0 U0)) r1.le
    (near_core D hν hn a0 f2 inv top f2 (N := 5 / 3 * a) (by positivity) (fun z => (top z).trans (Gs_le D a0 z)) u)
  have n2 := near_mono (c' := √(kap h c α l * ⟪u, I u⟫ * (10 / 3 * a + N))) (by
      rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg K0 U0)) r1.le
    (near_core D hν hn a0 f2 inv top fX N0 (start_le D fX N0 hX) u)
  obtain ⟨s1, s2⟩ := run_sum (F := fun z o => Gm K H n m h c s (z, o)) (f := fun z => ⟪u, z.1 - m⟫) mG mf inv L2 m0 (sqrt_nonneg _) r0 r1.le n1 n2
  rw [sq_sqrt (by positivity)] at s2
  exact ⟨s1, s2⟩

end general

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {A H I V : E →L[ℝ] E} {m : E} {h γ q α l : ℝ}
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The cost of the average of the first `k` positions.** The number `κ false u` is the limit of the cost from `thm:cost-law`. The distance to it is at most a constant over `k`, for every start and for every direction. All positions are
square integrable. -/
theorem cost_rate (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0)
    (D : Dat (pp (pr w)) (Kg J ξ h) A H I V h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) q α l) {a : ℝ} (a0 : 0 ≤ a) {Γ : E × E → ℝ} (b1 : ∀ z, Γ z ≤ a * Gs I V z)
    (lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k z,
      |∫ y, lin m z y ^ 2 ∂law (pp (pr w)) (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ z| ≤ C * ρ ^ k * Gs I V z)
    {κ : Bool → E → ℝ} (hκ : Limit J w ξ H I m h γ κ) (X : Measure (E × E)) {N : ℝ} (fX : Fin2 m X) (N0 : 0 ≤ N)
    (hX : ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X ≤ ENNReal.ofReal N) {u : E} (hu : u ≠ 0) :
    (∀ i : ℕ, MemLp (fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => ⟪u, (run (Fg ξ H m h γ) o.1 o.2 i).1 - m⟫) 2 (X.prod (draws (ν.prod (stdGaussian E))))) ∧ ∀ k : ℕ, 0 < k →
    |CostHalves.cost false J w ξ (3 / 2) H I m h γ (X.prod (dirac 0)) u k - κ false u| ≤
      2 * Fintype.card J * (48 * (kap h (exp (-γ * h)) α l * (10 / 3 * a + N)) / rg h (exp (-γ * h)) α l ^ 2) / k := by
  have hn := (half_batch (J := J) (h := h) w0 w1 hξ hN).noise_mean
  have pX := fX.1
  have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have iu : 0 < ⟪u, I u⟫ := by
    have n0 : I u ≠ 0 := fun k0 => hu (by rw [← D.st.HJ u, k0, map_zero])
    have := D.st.posH _ n0; rwa [D.st.HJ] at this
  obtain ⟨U, hU⟩ : ∃ U, U = ⟪u, I u⟫ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := sums_core (n := nv (av ξ)) (m := m) D hν hn a0 b1 lim
  have hF : (fun (z : E × E) (o : ((J → ι) × (J → ι)) × E) => Gm (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) (z, o)) = Fg ξ H m h γ := by
    funext z o; exact (congrFun (Fg_eq (ξ := ξ) (H := H) (m := m) (h := h) (γ := γ) hN) (z, o)).symm
  obtain ⟨S1, S⟩ := hR X N fX N0 hX u
  rw [hF] at S1 S
  refine ⟨S1, fun k k0 => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, M = fun k => ∫ o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E), (∑ j ∈ range k, ⟪u, (run (Fg ξ H m h γ) o.1 o.2 (j + 1)).1 - m⟫) ^ 2
    ∂X.prod (draws (ν.prod (stdGaussian E))) := ⟨_, rfl⟩
  have cp : ∀ k : ℕ, 0 < k → CostHalves.cost false J w ξ (3 / 2) H I m h γ (X.prod (dirac 0)) u k = 2 * Fintype.card J * (M k / k) / U := fun k k0 => by
    rw [cost_path hN hν X u k0, hM, hU]
  have S' : ∀ k : ℕ, |M k - k * R u| ≤ 48 * (kap h (exp (-γ * h)) α l * ⟪u, I u⟫ * (10 / 3 * a + N)) / rg h (exp (-γ * h)) α l ^ 2 := fun k => by rw [hM]; exact S k
  rw [← hU] at iu S'
  -- the rate is the limit of the cost
  obtain ⟨C, C0, hC⟩ := hκ false _ (CostRule.start fX) u hu
  have eR : R u = κ false u * U / (2 * Fintype.card J) := rate_unique (V := M) (C' := C * U / (2 * Fintype.card J)) S' fun k k0 => by
    have b := (hC k k0).2
    rw [cp k k0] at b
    have e : M k / k - κ false u * U / (2 * Fintype.card J) = (2 * Fintype.card J * (M k / k) / U - κ false u) * (U / (2 * Fintype.card J)) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < U / (2 * Fintype.card J))]
    calc _ ≤ C / √k * (U / (2 * Fintype.card J)) := by gcongr
      _ = _ := by ring
  have k1 : (0 : ℝ) < k := by exact_mod_cast k0
  have e : 2 * Fintype.card J * (M k / k) / U - κ false u = (M k - k * R u) * (2 * Fintype.card J / (U * k)) := by rw [eR]; field_simp
  rw [cp k k0, e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Fintype.card J / (U * k))]
  calc _ ≤ 48 * (kap h (exp (-γ * h)) α l * U * (10 / 3 * a + N)) / rg h (exp (-γ * h)) α l ^ 2 * (2 * Fintype.card J / (U * k)) := by gcongr; exact S' k
    _ = _ := by field_simp

end RTS.BigCostRate
