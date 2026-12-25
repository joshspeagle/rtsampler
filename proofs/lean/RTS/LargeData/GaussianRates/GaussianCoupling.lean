import RTS.LargeData.GaussianRates.GaussianStationaryLaw
import RTS.LargeData.GaussianRates.LaggedAutocorrelation

/-!
# Coupling and autocorrelations of the chain on a Gaussian target (paper: `prop:gauss-rate`)

The theorems hold for every chain that satisfies `GsrForm.Dat`. `stat_mean`: the stationary law has the mean of the target. `couple`: the chain from a
start with finite second moments and the stationary law can be coupled so that every linear function of the difference decreases like `(1 - rg) ^ k` in mean
square. `ess_core`: the sum of the autocorrelations of a function of the position.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrCore

open DampCov DampLimit NoiseLimit RandomStep RateTransport RateStationary RateEss GsrForm GsrPair GsrLaw GsrEss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H I V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q α l : ℝ} {ν : Measure B} [IsProbabilityMeasure ν]

/-- The factor in front of the rate. -/
noncomputable def kap (h c α l : ℝ) : ℝ := 1.1 + 0.4 * Qh h c α l

/-- The kernel of the chain. -/
noncomputable abbrev Pc (ν : Measure B) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (n : B → E) (m : E) (h c s : ℝ) : Kernel (E × E) (E × E) :=
  rk (ν.prod (stdGaussian E)) (Gm K H n m h c s)

/-- The kernel of two copies with the same batches and the same refresh vectors. -/
noncomputable abbrev P2 (ν : Measure B) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (n : B → E) (m : E) (h c s : ℝ) :
    Kernel ((E × E) × (E × E)) ((E × E) × (E × E)) := rk (ν.prod (stdGaussian E)) (twin (Gm K H n m h c s))

/-- **Two copies in one direction of the position.** -/
theorem pos_le (D : Dat p K A H I V h c s q α l) (hν : ∀ b, ν.real {b} = p b) {P : Measure ((E × E) × (E × E))} {N : ℝ} (N0 : 0 ≤ N)
    (h0 : ∀ z, dd P z ≤ ENNReal.ofReal (N * Gt A I V h c z)) (k : ℕ) (u : E) :
    ∫⁻ o, ENNReal.ofReal (⟪u, o.1.1 - o.2.1⟫ ^ 2) ∂((P2 ν K H n m h c s ^ k : Kernel _ _) ∘ₘ P) ≤
      ENNReal.ofReal (kap h c α l * (1 - rg h c α l) ^ k * ⟪u, I u⟫ * N) := by
  have r1 : 0 ≤ 1 - rg h c α l := by linarith [D.rg_mem.2]
  have a := pair_pow (n := n) (m := m) D hν N0 h0 k (u, 0)
  have e : ∀ o : (E × E) × (E × E), lin 0 (u, 0) (o.1 - o.2) = ⟪u, o.1.1 - o.2.1⟫ := fun o => by simp [lin]
  simp only [dd, e] at a
  refine a.trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ N * (1 - rg h c α l) ^ k * ((1.1 + 0.4 * Qh h c α l) * ⟪u, I u⟫) :=
        mul_le_mul_of_nonneg_left (D.start u) (mul_nonneg N0 (pow_nonneg r1 k))
    _ = _ := by unfold kap; ring

section stationary

variable {μs : Measure (E × E)} {a : ℝ}

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Gs_le (D : Dat p K A H I V h c s q α l) (a0 : 0 ≤ a) (z : E × E) : a * Gs I V z ≤ 5 / 3 * a * Gt A I V h c z := by
  have k1 := D.lower z
  have k2 := D.U0 z.1
  have : Gs I V z ≤ 5 / 3 * Gt A I V h c z := by simp only [Gs]; linarith
  calc _ ≤ a * (5 / 3 * Gt A I V h c z) := mul_le_mul_of_nonneg_left this a0
    _ = _ := by ring

/-- **The mean of the stationary law is the mean of the target.** -/
theorem stat_mean (D : Dat p K A H I V h c s q α l) (hν : ∀ b, ν.real {b} = p b) (hn : ∑ b, p b • n b = 0) (a0 : 0 ≤ a) (f2 : Fin2 m μs)
    (inv : Pc ν K H n m h c s ∘ₘ μs = μs) (top : ∀ z, ∫ w, lin m z w ^ 2 ∂μs ≤ a * Gs I V z) (z : E × E) : ∫ w, lin m z w ∂μs = 0 := by
  have pμ := f2.1
  obtain ⟨r0, r1⟩ := D.rg_mem
  have step : ∀ z, ∫ w, lin m z w ∂μs = ∑ b, p b * ∫ w, lin m (T H h c (K b) z) w ∂μs := fun z => by
    have := (moments D.st hn f2).2.1 z
    rwa [nxt_eq hν, inv] at this
  have k : ∀ k : ℕ, ∀ z, (∫ w, lin m z w ∂μs) ^ 2 ≤ 5 / 3 * a * (1 - rg h c α l) ^ k * Gt A I V h c z := fun k => by
    induction k with
    | zero => intro z; rw [pow_zero, mul_one]; exact ((mean_sq_le f2 z).trans (top z)).trans (Gs_le D a0 z)
    | succ k ih =>
      intro z
      have j := RatePair.norm_mean_le D.st.p0 D.st.p1 fun b => ∫ w, lin m (T H h c (K b) z) w ∂μs
      simp only [norm_eq_abs, sq_abs, smul_eq_mul] at j
      rw [step]
      refine j.trans ((D.st.Op_mono ih z).trans ?_)
      rw [Op_mul, pow_succ]
      calc _ ≤ 5 / 3 * a * (1 - rg h c α l) ^ k * ((1 - rg h c α l) * Gt A I V h c z) :=
            mul_le_mul_of_nonneg_left (D.contract z) (mul_nonneg (by positivity) (pow_nonneg (by linarith) k))
        _ = _ := by ring
  have t : Tendsto (fun k : ℕ => 5 / 3 * a * (1 - rg h c α l) ^ k * Gt A I V h c z) atTop (𝓝 (5 / 3 * a * 0 * Gt A I V h c z)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_mul _).mul_const _
  rw [mul_zero, zero_mul] at t
  have := ge_of_tendsto' t fun j => k j z
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))

/-- The second moments of the difference of two independent states, one of them stationary. -/
theorem dd_prod (D : Dat p K A H I V h c s q α l) (hν : ∀ b, ν.real {b} = p b) (hn : ∑ b, p b • n b = 0) (a0 : 0 ≤ a) (f2 : Fin2 m μs)
    (inv : Pc ν K H n m h c s ∘ₘ μs = μs) (top : ∀ z, ∫ w, lin m z w ^ 2 ∂μs ≤ a * Gs I V z) {X : Measure (E × E)} (fX : Fin2 m X) (z : E × E) :
    dd (μs.prod X) z ≤ ENNReal.ofReal (5 / 3 * a * Gt A I V h c z + ∫ w, lin m z w ^ 2 ∂X) := by
  have pμ := f2.1
  have pX := fX.1
  have M1 : MemLp (fun o : (E × E) × (E × E) => lin m z o.1) 2 (μs.prod X) := (f2.2 z).comp_fst _
  have M2 : MemLp (fun o : (E × E) × (E × E) => lin m z o.2) 2 (μs.prod X) := (fX.2 z).comp_snd _
  have e : ∀ o : (E × E) × (E × E), lin 0 z (o.1 - o.2) ^ 2 = lin m z o.1 ^ 2 + lin m z o.2 ^ 2 + -2 * (lin m z o.1 * lin m z o.2) := fun o => by
    rw [lin_sub (m := m)]; ring
  have i3 : Integrable (fun o : (E × E) × (E × E) => lin m z o.1 * lin m z o.2) (μs.prod X) := M1.integrable_mul M2
  have I0 : Integrable (fun o : (E × E) × (E × E) => lin 0 z (o.1 - o.2) ^ 2) (μs.prod X) := by
    simp only [e]; exact (M1.integrable_sq.add M2.integrable_sq).add (i3.const_mul _)
  have k1 : ∫ o : (E × E) × (E × E), lin m z o.1 ^ 2 ∂(μs.prod X) = ∫ x, lin m z x ^ 2 ∂μs := by
    rw [integral_fun_fst (μ := μs) (ν := X) fun x => lin m z x ^ 2]; simp
  have k2 : ∫ o : (E × E) × (E × E), lin m z o.2 ^ 2 ∂(μs.prod X) = ∫ x, lin m z x ^ 2 ∂X := by
    rw [integral_fun_snd (μ := μs) (ν := X) fun x => lin m z x ^ 2]; simp
  have k3 : ∫ o : (E × E) × (E × E), lin m z o.1 * lin m z o.2 ∂(μs.prod X) = 0 := by
    rw [integral_prod_mul (lin m z) (lin m z), stat_mean D hν hn a0 f2 inv top z, zero_mul]
  rw [dd, ← ofReal_integral_eq_lintegral_ofReal I0 (.of_forall fun o => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [e]
  rw [int3 M1.integrable_sq M2.integrable_sq (i3.const_mul _), integral_const_mul, k1, k2, k3]
  linarith [(top z).trans (Gs_le D a0 z)]

/-- The energy of a start bounds its second moments. -/
theorem start_le (D : Dat p K A H I V h c s q α l) {X : Measure (E × E)} (fX : Fin2 m X) {N : ℝ} (N0 : 0 ≤ N)
    (hN : ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X ≤ ENNReal.ofReal N) (z : E × E) :
    ∫ w, lin m z w ^ 2 ∂X ≤ N * Gt A I V h c z := by
  have g0 := D.Gt_nonneg z
  have m1 : Measurable fun o : E × E => ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) :=
    (by fun_prop : Continuous fun o : E × E => ⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2).measurable.ennreal_ofReal
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg N0 g0), ofReal_integral_eq_lintegral_ofReal (fX.2 z).integrable_sq (.of_forall fun o => sq_nonneg _)]
  calc _ ≤ ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) * ENNReal.ofReal (Gt A I V h c z) ∂X := lintegral_mono fun o => by
        rw [← ENNReal.ofReal_mul' g0]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa only [lin] using D.probe z (o.1 - m) o.2
    _ = (∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X) * ENNReal.ofReal (Gt A I V h c z) := lintegral_mul_const _ m1
    _ ≤ ENNReal.ofReal N * ENNReal.ofReal (Gt A I V h c z) := by gcongr
    _ = _ := (ENNReal.ofReal_mul N0).symm

/-- **Approach to the stationary law.** -/
theorem couple (D : Dat p K A H I V h c s q α l) (hν : ∀ b, ν.real {b} = p b) (hn : ∑ b, p b • n b = 0) (a0 : 0 ≤ a) (f2 : Fin2 m μs)
    (inv : Pc ν K H n m h c s ∘ₘ μs = μs) (top : ∀ z, ∫ w, lin m z w ^ 2 ∂μs ≤ a * Gs I V z) {X : Measure (E × E)} (fX : Fin2 m X) {N : ℝ}
    (N0 : 0 ≤ N) (hN : ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X ≤ ENNReal.ofReal N) (k : ℕ) :
    ∃ Q ∈ Cpl μs ((Pc ν K H n m h c s ^ k : Kernel _ _) ∘ₘ X), ∀ u : E, ∫⁻ o, ENNReal.ofReal (⟪u, o.1.1 - o.2.1⟫ ^ 2) ∂Q ≤
      ENNReal.ofReal (kap h c α l * (1 - rg h c α l) ^ k * ⟪u, I u⟫ * (5 / 3 * a + N)) := by
  have pμ := f2.1
  have pX := fX.1
  have c0 : μs.prod X ∈ Cpl μs X := ⟨by simp, by simp⟩
  have cp := cpl_pow (μ := ν.prod (stdGaussian E)) (Gm_meas (K := K) (H := H) (n := n) (m := m) (h := h) (c := c) (s := s)) c0 k
  rw [inv_pow inv] at cp
  refine ⟨_, cp, fun u => pos_le D hν (by positivity) (fun z => (dd_prod D hν hn a0 f2 inv top fX z).trans (ENNReal.ofReal_le_ofReal ?_)) k u⟩
  rw [add_mul]
  linarith [start_le (A := A) D fX N0 hN z]

/-- **The autocorrelations.** The observable `f` depends on the position, and its increments are bounded by linear functions with the coefficients `g i`.
For `f x = ⟪u, x⟫` one coefficient is enough. For a function with Lipschitz constant one the `g i` are an orthonormal basis. -/
theorem ess_core (D : Dat p K A H I V h c s q α l) (hν : ∀ b, ν.real {b} = p b) (hn : ∑ b, p b • n b = 0) (a0 : 0 ≤ a) (f2 : Fin2 m μs)
    (inv : Pc ν K H n m h c s ∘ₘ μs = μs) (top : ∀ z, ∫ w, lin m z w ^ 2 ∂μs ≤ a * Gs I V z) {ι : Type*} [Fintype ι] (g : ι → E) {f : E → ℝ}
    (mf : Measurable f) (hf : ∀ x y, (f x - f y) ^ 2 ≤ ∑ i, ⟪g i, x - y⟫ ^ 2) {v : ℝ} (hv : v = ∫ z, (f z.1 - ∫ w, f w.1 ∂μs) ^ 2 ∂μs) (v0 : 0 < v)
    (k : ℕ) : 1 + 2 * ∑ j ∈ range k, |acov (Pc ν K H n m h c s) μs (fun o => f o.1) (j + 1)| / v ≤
      3 + 4 / rg h c α l + 2 / rg h c α l * max 0 (log (5 / 3 * a * kap h c α l * (∑ i, ⟪g i, I (g i)⟫) / v)) := by
  have pμ := f2.1
  obtain ⟨r0, r1⟩ := D.rg_mem
  have K0 : 0 ≤ kap h c α l := by unfold kap; linarith [D.Qh0]
  have t0 : 0 ≤ ∑ i, ⟪g i, I (g i)⟫ := sum_nonneg fun i _ => D.U0 _
  have mF : Measurable fun o : E × E => f o.1 := mf.comp measurable_fst
  -- the observable is square integrable
  have L2 : MemLp (fun o : E × E => f o.1) 2 μs := by
    have b : MemLp (fun o : E × E => ∑ i, |⟪g i, o.1 - m⟫|) 2 μs := memLp_finsetSum _ fun i _ => by
      have := (f2.2 (g i, 0)).norm
      refine this.ae_eq (.of_forall fun o => ?_)
      simp [lin]
    have : MemLp (fun o : E × E => f o.1 - f m) 2 μs := by
      refine b.mono (mF.sub_const _).aestronglyMeasurable (.of_forall fun o => ?_)
      rw [norm_eq_abs, norm_eq_abs]
      refine (abs_le_of_sq_le_sq ((hf o.1 m).trans ?_) (sum_nonneg fun i _ => abs_nonneg _)).trans (le_abs_self _)
      simp only [← sq_abs ⟪_, _⟫]
      exact sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    have := this.add (memLp_const (f m))
    exact this.ae_eq (.of_forall fun o => by simp)
  refine ess_pow Gm_meas inv mF L2 hv v0 (div_nonneg (mul_nonneg (mul_nonneg (by positivity) K0) t0) v0.le) r0 r1 (fun j => ?_) k
  -- the difference after `j` steps
  have st : ∀ z, dd (μs.prod μs) z ≤ ENNReal.ofReal (2 * (5 / 3 * a) * Gt A I V h c z) := fun z =>
    (dd_prod D hν hn a0 f2 inv top f2 z).trans (ENNReal.ofReal_le_ofReal (by linarith [(top z).trans (Gs_le D a0 z)]))
  have mi : ∀ i, Measurable fun o : (E × E) × (E × E) => ENNReal.ofReal (⟪g i, o.1.1 - o.2.1⟫ ^ 2) := fun i =>
    (by fun_prop : Continuous fun o : (E × E) × (E × E) => ⟪g i, o.1.1 - o.2.1⟫ ^ 2).measurable.ennreal_ofReal
  have p1 : 0 ≤ (1 - rg h c α l) ^ j := pow_nonneg (by linarith) j
  calc _ ≤ ∫⁻ o, ∑ i, ENNReal.ofReal (⟪g i, o.1.1 - o.2.1⟫ ^ 2) ∂((P2 ν K H n m h c s ^ j : Kernel _ _) ∘ₘ (μs.prod μs)) := lintegral_mono fun o => by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
        exact ENNReal.ofReal_le_ofReal (hf _ _)
    _ = ∑ i, ∫⁻ o, ENNReal.ofReal (⟪g i, o.1.1 - o.2.1⟫ ^ 2) ∂((P2 ν K H n m h c s ^ j : Kernel _ _) ∘ₘ (μs.prod μs)) :=
        lintegral_finsetSum _ fun i _ => mi i
    _ ≤ ∑ i, ENNReal.ofReal (kap h c α l * (1 - rg h c α l) ^ j * ⟪g i, I (g i)⟫ * (2 * (5 / 3 * a))) :=
        sum_le_sum fun i _ => pos_le D hν (by positivity) st j (g i)
    _ = ENNReal.ofReal (∑ i, kap h c α l * (1 - rg h c α l) ^ j * ⟪g i, I (g i)⟫ * (2 * (5 / 3 * a))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (mul_nonneg (mul_nonneg K0 p1) (D.U0 _)) (by positivity)).symm
    _ = _ := by
        congr 1
        rw [← sum_mul, ← mul_sum]; field_simp

end stationary

end RTS.GsrCore
