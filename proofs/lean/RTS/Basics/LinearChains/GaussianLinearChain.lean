import RTS.Basics.LinearChains.LinearChainLaw

/-!
# A linear chain with Gaussian noise (paper: `e:limitchain`, `thm:limit`)

`z_{k+1} = A z_k + b w_k` with independent standard normal `w`. If `S = A S Aᵀ + b bᵀ` and the start is `N(0, S)`, the chain
is a stationary Gaussian process with covariance `A^(p - min p q) S (A^(q - min p q))ᵀ` between the times `p` and `q`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset

set_option linter.unusedSectionVars false

namespace RTS.LinChain

variable {d m : ℕ} {Ω : Type*}

/-- The chain `z_{k+1} = A z_k + b w_k`. -/
noncomputable def run (A : Matrix (Fin d) (Fin d) ℝ) (b : Matrix (Fin d) (Fin m) ℝ) (w : ℕ × Fin m → Ω → ℝ) (z : Fin d → ℝ) (ω : Ω) :
    ℕ → Fin d → ℝ
  | 0 => z
  | k + 1 => A *ᵥ run A b w z ω k + b *ᵥ fun a => w (k, a) ω

variable (A : Matrix (Fin d) (Fin d) ℝ) (b : Matrix (Fin d) (Fin m) ℝ) (w : ℕ × Fin m → Ω → ℝ)

theorem run_eq (z : Fin d → ℝ) (ω : Ω) (k : ℕ) :
    run A b w z ω k = (A ^ k) *ᵥ z + ∑ j ∈ range k, (A ^ (k - 1 - j) * b) *ᵥ fun a => w (j, a) ω := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', sum_range_succ, Matrix.mulVec_sum, add_assoc]
    congr 2
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      congr 3; omega
    · simp

/-- Covariance between the times `p` and `q` of the stationary chain. -/
noncomputable def K (S : Matrix (Fin d) (Fin d) ℝ) (p q : ℕ) : Matrix (Fin d) (Fin d) ℝ := A ^ (p - min p q) * S * (A ^ (q - min p q))ᵀ

/-- The noise that has entered both times. -/
theorem telescope {S : Matrix (Fin d) (Fin d) ℝ} (hS : A * S * Aᵀ + b * bᵀ = S) (p q : ℕ) :
    ∑ j ∈ range (min p q), (A ^ (p - 1 - j) * b) * (A ^ (q - 1 - j) * b)ᵀ = K A S p q - A ^ p * S * (A ^ q)ᵀ := by
  have hb : b * bᵀ = S - A * S * Aᵀ := eq_sub_of_add_eq' hS
  have key : ∀ p' q' n : ℕ, ∑ i ∈ range n, (A ^ (p' + i) * b) * (A ^ (q' + i) * b)ᵀ =
      A ^ p' * S * (A ^ q')ᵀ - A ^ (p' + n) * S * (A ^ (q' + n))ᵀ := fun p' q' n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      have : (A ^ (p' + n) * b) * (A ^ (q' + n) * b)ᵀ = A ^ (p' + n) * (b * bᵀ) * (A ^ (q' + n))ᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [this, hb, ← add_assoc, ← add_assoc, pow_succ, pow_succ, Matrix.transpose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
  have h := key (p - min p q) (q - min p q) (min p q)
  rw [Nat.sub_add_cancel (min_le_left p q), Nat.sub_add_cancel (min_le_right p q)] at h
  rw [K, ← h, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have h1 := min_le_left p q
  have h2 := min_le_right p q
  congr 3 <;> congr 1 <;> omega

theorem bil (u v : Fin d → ℝ) (M N : Matrix (Fin d) (Fin m) ℝ) :
    ∑ a, (∑ i, u i * M i a) * (∑ j, v j * N j a) = ∑ i, ∑ j, u i * v j * (M * Nᵀ) i j := by
  rw [sum_congr rfl fun a _ => sum_mul_sum _ _ (fun i => u i * M i a) fun j => v j * N j a, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun a _ => by rw [Matrix.transpose_apply]; ring

theorem bil_sum (u v : Fin d → ℝ) (s : Finset ℕ) (X : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ j, u i * v j * (∑ r ∈ s, X r) i j = ∑ r ∈ s, ∑ i, ∑ j, u i * v j * X r i j := by
  simp only [Matrix.sum_apply, mul_sum]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]

/-! ### Laws -/

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independent standard normal noise. -/
structure Noise (w : ℕ × Fin m → Ω → ℝ) (P : Measure Ω) : Prop where
  law : ∀ p, HasLaw (w p) (gaussianReal 0 1) P
  ind : iIndepFun w P

variable {w}

theorem lin_cf (hw : Noise w P) (s : Finset (ℕ × Fin m)) (c : ℕ × Fin m → ℝ) :
    ∫ ω, Complex.exp (((∑ p ∈ s, c p * w p ω : ℝ) : ℂ) * Complex.I) ∂P = Complex.exp ((-(∑ p ∈ s, c p ^ 2) / 2 : ℝ)) := by
  have mX : ∀ p, AEMeasurable (fun ω => c p * w p ω) P := fun p => (hw.law p).aemeasurable.const_mul _
  have ind2 : iIndepFun (fun p ω => c p * w p ω) P := hw.ind.comp (fun p x => c p * x) fun p => by fun_prop
  have h := congrFun (iIndepFun.charFun_map_finsetSum_eq_prod (s := s) (fun p _ => mX p) (ind2.restrict _)) 1
  have ms : AEMeasurable (∑ p ∈ s, fun ω => c p * w p ω) P := Finset.aemeasurable_sum _ fun p _ => mX p
  rw [charFun_apply, integral_map ms (by fun_prop)] at h
  have e1 : ∀ ω, (inner ℝ ((∑ p ∈ s, fun ω => c p * w p ω) ω) (1 : ℝ) : ℝ) = ∑ p ∈ s, c p * w p ω := fun ω => by
    simp [Finset.sum_apply]
  simp only [e1] at h
  rw [h, Finset.prod_apply]
  have e2 : ∀ p, charFun (P.map fun ω => c p * w p ω) 1 = Complex.exp ((-(c p ^ 2) / 2 : ℝ)) := fun p => by
    rw [(gaussianReal_const_mul (hw.law p) (c p)).map_eq, charFun_gaussianReal]
    congr 1; push_cast; simp; ring
  simp only [e2]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_sum]
  congr 1
  rw [← sum_div, ← sum_neg_distrib]

theorem measurable_run (hw : Noise w P) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (k : ℕ) :
    AEMeasurable (fun p : (Fin d → ℝ) × Ω => run A b w p.1 p.2 k) (μ.prod P) := by
  refine aemeasurable_pi_iff.mpr fun i => ?_
  have h1 : AEMeasurable (fun p : (Fin d → ℝ) × Ω => ∑ j, (A ^ k) i j * p.1 j) (μ.prod P) :=
    Finset.aemeasurable_fun_sum _ fun j _ => (((measurable_pi_apply j).comp measurable_fst).const_mul _).aemeasurable
  have h2 : AEMeasurable (fun p : (Fin d → ℝ) × Ω => ∑ j ∈ range k, ∑ a, (A ^ (k - 1 - j) * b) i a * w (j, a) p.2) (μ.prod P) :=
    Finset.aemeasurable_fun_sum _ fun j _ => Finset.aemeasurable_fun_sum _ fun a _ =>
      ((hw.law (j, a)).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).const_mul _
  refine (h1.add h2).congr (.of_forall fun p => ?_)
  simp only [run_eq, Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]

/-- Characteristic function of the chain at finitely many times, from any start. -/
theorem fdd (hw : Noise w P) {S : Matrix (Fin d) (Fin d) ℝ} (hS : A * S * Aᵀ + b * bᵀ = S) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (l : ι → Fin d → ℝ) :
    ∫ p, Complex.exp (((∑ k, ∑ i, l k i * run A b w p.1 p.2 (n k) i : ℝ) : ℂ) * Complex.I) ∂(μ.prod P) =
      (∫ z, Complex.exp (((∑ k, ∑ i, l k i * ((A ^ n k) *ᵥ z) i : ℝ) : ℂ) * Complex.I) ∂μ) *
      Complex.exp ((-(∑ k, ∑ q, ∑ i, ∑ j, l k i * l q j * (K A S (n k) (n q) - A ^ n k * S * (A ^ n q)ᵀ) i j) / 2 : ℝ)) := by
  classical
  let N : ℕ := ∑ k, n k
  have hN : ∀ k, n k ≤ N := fun k => single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ k)
  let g : ι → ℕ → Fin m → ℝ := fun k j a => if j < n k then ∑ i, l k i * (A ^ (n k - 1 - j) * b) i a else 0
  let c : ℕ × Fin m → ℝ := fun p => ∑ k, g k p.1 p.2
  have e1 : ∀ ω, ∑ k, ∑ i, l k i * (∑ j ∈ range (n k), (A ^ (n k - 1 - j) * b) *ᵥ fun a => w (j, a) ω) i =
      ∑ p ∈ range N ×ˢ univ, c p * w p ω := fun ω => by
    rw [sum_product]
    simp only [c, sum_mul]
    have : ∀ k, ∑ i, l k i * (∑ j ∈ range (n k), (A ^ (n k - 1 - j) * b) *ᵥ fun a => w (j, a) ω) i =
        ∑ j ∈ range N, ∑ a, g k j a * w (j, a) ω := fun k => by
      have h1 : ∑ j ∈ range N, ∑ a, g k j a * w (j, a) ω = ∑ j ∈ range (n k), ∑ a, g k j a * w (j, a) ω := by
        refine (sum_subset (range_mono (hN k)) fun j _ hj => ?_).symm
        rw [mem_range, not_lt] at hj
        exact sum_eq_zero fun a _ => by simp only [g, if_neg (not_lt.mpr hj), zero_mul]
      rw [h1]
      simp only [Finset.sum_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [g, if_pos hj, Matrix.mulVec, dotProduct, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
  have e2 : ∑ p ∈ range N ×ˢ (univ : Finset (Fin m)), c p ^ 2 =
      ∑ k, ∑ q, ∑ i, ∑ j, l k i * l q j * (K A S (n k) (n q) - A ^ n k * S * (A ^ n q)ᵀ) i j := by
    have h2 : ∀ k q, ∑ i, ∑ j, l k i * l q j * (K A S (n k) (n q) - A ^ n k * S * (A ^ n q)ᵀ) i j =
        ∑ r ∈ range N, ∑ a, g k r a * g q r a := fun k q => by
      rw [← telescope A b hS, bil_sum]
      have h1 : ∑ r ∈ range N, ∑ a, g k r a * g q r a = ∑ r ∈ range (min (n k) (n q)), ∑ a, g k r a * g q r a := by
        refine (sum_subset (range_mono ((min_le_left _ _).trans (hN k))) fun r _ hr => ?_).symm
        rw [mem_range, not_lt, min_le_iff] at hr
        refine sum_eq_zero fun a _ => ?_
        rcases hr with h | h
        · simp only [g, if_neg (not_lt.mpr h), zero_mul]
        · simp only [g, if_neg (not_lt.mpr h), mul_zero]
      rw [h1]
      refine sum_congr rfl fun r hr => ?_
      rw [mem_range, lt_min_iff] at hr
      simp only [g, if_pos hr.1, if_pos hr.2]
      rw [bil]
    simp only [h2]
    rw [sum_product]
    simp only [c, sq, sum_mul_sum]
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  rw [← e2, ← lin_cf hw, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [run_eq]
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← e1, ← sum_add_distrib]
  congr 4
  funext k
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]

/-- The normal law with covariance `c cᵀ`. -/
theorem gauss_cf {r : ℕ} (c : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ) :
    ∫ z, Complex.exp (((∑ i, v i * z i : ℝ) : ℂ) * Complex.I) ∂LinearLaw.block ℝ c =
      Complex.exp ((-(∑ i, ∑ j, v i * v j * (c * cᵀ) i j) / 2 : ℝ)) := by
  let L : StrongDual ℝ (Fin d → ℝ) := ∑ i, v i • ContinuousLinearMap.proj i
  have hL : ∀ z, L z = ∑ i, v i * z i := fun z => by simp [L]
  have hr : ∀ i, LinearLaw.rep L i = v i := fun i => by
    have h1 : L (Pi.single i 1) = LinearLaw.rep L i := by
      rw [LinearLaw.rep_apply]; simp [Pi.single_apply]
    rw [← h1, hL]; simp [Pi.single_apply]
  have h := LinearLaw.charFunDual_block (E := ℝ) c L
  rw [charFunDual_apply] at h
  simp only [hL, hr] at h
  rw [h]
  congr 3
  rw [neg_inj]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [RCLike.inner_apply, conj_trivial]; ring

/-- **The stationary chain is Gaussian with covariance `K`.** -/
theorem stationary_fdd (hw : Noise w P) {r : ℕ} (c : Matrix (Fin d) (Fin r) ℝ) (hS : A * (c * cᵀ) * Aᵀ + b * bᵀ = c * cᵀ)
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (l : ι → Fin d → ℝ) :
    ∫ p, Complex.exp (((∑ k, ∑ i, l k i * run A b w p.1 p.2 (n k) i : ℝ) : ℂ) * Complex.I) ∂((LinearLaw.block ℝ c).prod P) =
      Complex.exp ((-(∑ k, ∑ q, ∑ i, ∑ j, l k i * l q j * K A (c * cᵀ) (n k) (n q) i j) / 2 : ℝ)) := by
  rw [fdd A b hw hS]
  let v : Fin d → ℝ := fun j => ∑ k, ∑ i, l k i * (A ^ n k) i j
  have e : ∀ z : Fin d → ℝ, ∑ k, ∑ i, l k i * ((A ^ n k) *ᵥ z) i = ∑ j, v j * z j := fun z => by
    simp only [v, Matrix.mulVec, dotProduct, sum_mul, mul_sum]
    rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [gauss_cf, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_add]
  congr 1
  have h1 : ∑ i, ∑ j, v i * v j * (c * cᵀ) i j = ∑ k, ∑ q, ∑ i, ∑ j, l k i * l q j * (A ^ n k * (c * cᵀ) * (A ^ n q)ᵀ) i j := by
    have h2 : ∀ k q, ∑ i, ∑ j, l k i * l q j * (A ^ n k * (c * cᵀ) * (A ^ n q)ᵀ) i j =
        ∑ a, (∑ i, l k i * (A ^ n k * c) i a) * (∑ j, l q j * (A ^ n q * c) j a) := fun k q => by
      rw [bil]
      congr! 5
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have h3 : ∀ a, ∑ i, v i * c i a = ∑ k, ∑ i, l k i * (A ^ n k * c) i a := fun a => by
      simp only [v, sum_mul, Matrix.mul_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [← bil]
    simp only [h2, h3, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
  rw [h1, ← add_div, ← neg_add]
  congr 2
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [Matrix.sub_apply]; ring

end RTS.LinChain
