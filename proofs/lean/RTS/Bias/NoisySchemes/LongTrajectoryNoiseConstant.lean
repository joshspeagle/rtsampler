import RTS.Bias.NoisySchemes.NoiseShiftSplittings
import RTS.Bias.AveragedStep.SchemeNoiseConstants

/-!
# The noise constant of a long trajectory (paper: `prop:noisy-scheme`(iii))

`kb_eq`: the noise constant per step is the mean, over two successive choices, of the sum of the cubes of the kick arcs,
where the two end kicks that meet count as one kick with the sum of their arcs. The values are `1` for DKD, `1/4` for KDK
with independent half-kicks, `1` for KDK with one evaluation per position, and `13/16` for the fair coin between DKD and KDK
with merged kicks.
-/

open MeasureTheory Measure Real Set
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixConst

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord BiasKernel BiasMain BiasTame BiasSource BiasRun
    BiasDrift MixtWord BiasPot
open BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixMerge NmixLocal NmixSum
open AvgSource (kap)
open AvgSchemes (kap_append sub_append dsum_append ksum_append)

/-- The sum of the cubes of the kick arcs. -/
def cub : List Sub → ℝ
  | [] => 0
  | .drift _ :: l => cub l
  | .kick a :: l => a ^ 3 + cub l

theorem cub_append (l l' : List Sub) : cub (l ++ l') = cub l + cub l' := by
  induction l with
  | nil => simp [cub]
  | cons s l ih => cases s <;> simp only [List.cons_append, cub, ih]; ring

theorem sums_rev (l : List Sub) : dsum l.reverse = dsum l ∧ ksum l.reverse = ksum l := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.reverse_cons, dsum_append, ksum_append, ih.1, ih.2]
    cases s <;> simp only [dsum, ksum] <;> constructor <;> ring

/-- The noise constants of a word and of the reversed word add up to twice the sum of the cubes. -/
theorem kap_rev (l : List Sub) (Δ : ℝ) : kap Δ (rat l) + kap (ksum l - dsum l - Δ) (rat l.reverse) = 2 * cub l := by
  induction l generalizing Δ with
  | nil => simp [rat, kap, cub]
  | cons s l ih =>
    obtain ⟨d, k⟩ := sums_rev l
    rw [List.reverse_cons, rat_append, kap_append, sub_rat, d, k]
    cases s with
    | drift a =>
      have := ih (Δ + a)
      have e : ksum (Sub.drift a :: l) - dsum (Sub.drift a :: l) - Δ = ksum l - dsum l - (Δ + a) := by
        simp only [dsum, ksum]; ring
      have e1 : kap Δ (rat (Sub.drift a :: l)) = kap (Δ + a) (rat l) := rfl
      have e2 : ∀ x, kap x (rat [Sub.drift a]) = 0 := fun x => rfl
      rw [e, e1, e2, add_zero, this]; rfl
    | kick a =>
      have := ih (Δ - a)
      have e : ksum (Sub.kick a :: l) - dsum (Sub.kick a :: l) - Δ = ksum l - dsum l - (Δ - a) := by
        simp only [dsum, ksum]; ring
      have e1 : kap Δ (rat (Sub.kick a :: l)) = 12 * ((a * 1) ^ 2 * (a / 3 - Δ / 2)) + kap (Δ - a) (rat l) := rfl
      have e2 : ∀ x, kap x (rat [Sub.kick a]) = 12 * ((a * 1) ^ 2 * (a / 3 - x / 2)) := fun x => by simp [rat, kap]
      have e3 : cub (Sub.kick a :: l) = a ^ 3 + cub l := rfl
      rw [e, e1, e2, e3]; linear_combination this

/-- For a palindromic word with equal sums of the drift arcs and the kick arcs the noise constant is the sum of the cubes of
the kick arcs. -/
theorem kap_cub {l : List Sub} (hp : l.reverse = l) (hs : dsum l = ksum l) : kap 0 (rat l) = cub l := by
  have := kap_rev l 0
  rw [hp, show ksum l - dsum l - 0 = 0 by linarith] at this
  linarith

section

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
    {α : J → ℝ}
  {T : J → List Sub}

/-- **The noise constant per step.** The end kicks of the steps `i` and `j` form one kick of arc `α i + α j`. -/
theorem kb_eq (hT : ∀ j, Stp (α j) (T j)) :
    kb α T P = ∑ i, ∑ j, P.real {i} * P.real {j} * ((α i + α j) ^ 3 + cub (T j)) := by
  have e : ∀ j, kap 0 (rat (fw (α j) (T j))) = 2 * α j ^ 3 + cub (T j) := fun j => by
    obtain ⟨-, -, pal, ds, ks⟩ := hT j
    rw [kap_cub (by simp [fw, pal]) (by simp only [fw, dsum, ksum, dsum_append, ksum_append]; linarith)]
    simp only [fw, cub, cub_append]; ring
  have s1 := sum_p P
  obtain ⟨A1, h1⟩ : ∃ A1, A1 = ∑ j, P.real {j} * α j := ⟨_, rfl⟩
  obtain ⟨A2, h2⟩ : ∃ A2, A2 = ∑ j, P.real {j} * α j ^ 2 := ⟨_, rfl⟩
  obtain ⟨A3, h3⟩ : ∃ A3, A3 = ∑ j, P.real {j} * α j ^ 3 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, P.real {j} * cub (T j) := ⟨_, rfl⟩
  have l1 : kb α T P = 2 * A3 + C + 6 * A2 * A1 := by
    have : ∀ j, P.real {j} * kap 0 (rat (fw (α j) (T j))) = 2 * (P.real {j} * α j ^ 3) + P.real {j} * cub (T j) := fun j => by
      rw [e]; ring
    simp only [kb, this, Finset.sum_add_distrib, ← Finset.mul_sum, ← h1, ← h2, ← h3, ← hC]
  have l2 : ∀ i, ∑ j, P.real {i} * P.real {j} * ((α i + α j) ^ 3 + cub (T j)) =
      P.real {i} * α i ^ 3 + 3 * A1 * (P.real {i} * α i ^ 2) + 3 * A2 * (P.real {i} * α i) + (A3 + C) * P.real {i} :=
          fun i => by
    have : ∀ j, P.real {i} * P.real {j} * ((α i + α j) ^ 3 + cub (T j)) = (P.real {i} * α i ^ 3) * P.real {j} +
        3 * (P.real {i} * α i ^ 2) * (P.real {j} * α j) + 3 * (P.real {i} * α i) * (P.real {j} * α j ^ 2) + P.real
            {i} * (P.real {j} * α j ^ 3) +
        P.real {i} * (P.real {j} * cub (T j)) := fun j => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, s1, ← h1, ← h2, ← h3, ← hC]
    ring
  simp only [l1, l2, Finset.sum_add_distrib, ← Finset.mul_sum, s1, ← h1, ← h2, ← h3]
  ring

/-- With independent noise in every kick the constant is the mean of the sums of the cubes. -/
theorem kb_indep (hT : ∀ j, Stp 0 (T j)) : kb (fun _ => 0) T P = ∑ j, P.real {j} * cub (T j) := by
  rw [kb_eq P hT]
  have : ∀ i, ∑ j, P.real {i} * P.real {j} * (((0 : ℝ) + 0) ^ 3 + cub (T j)) = P.real {i} * ∑ j, P.real {j} * cub (T j) :=
      fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [this]
  rw [← Finset.sum_mul, sum_p, one_mul]

end

/-! ### The four cases -/

theorem stp_dkd : Stp 0 (DKD 1) := ⟨le_rfl, pos_DKD, rfl, DKD_sums.1, by rw [DKD_sums.2]; ring⟩

/-- KDK with independent noise in its two half-kicks. -/
theorem stp_kdk : Stp 0 (KDK 1) := ⟨le_rfl, pos_KDK, rfl, KDK_sums.1, by rw [KDK_sums.2]; ring⟩

/-- KDK with one evaluation per position: the half-kicks at the ends are merged. -/
theorem stp_cached : Stp (1 / 2) [.drift 1] :=
  ⟨by norm_num, by simp [Pos], rfl, by simp [dsum], by simp [ksum]⟩

/-- The end kicks of RDKD: a DKD step (`true`) has none, a KDK step (`false`) has two half-kicks. -/
noncomputable def ra (c : Bool) : ℝ := if c then 0 else 1 / 2

/-- The inner words of RDKD. -/
noncomputable def rT (c : Bool) : List Sub := if c then DKD 1 else [.drift 1]

theorem stp_rdkd (c : Bool) : Stp (ra c) (rT c) := by
  cases c
  · exact stp_cached
  · exact stp_dkd

theorem cub_dkd : cub (DKD 1) = 1 := by simp [DKD, cub]

theorem cub_kdk : cub (KDK 1) = 1 / 4 := by simp [KDK, cub]; norm_num

section one

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]

/-- DKD: the constant is `1`. -/
theorem kb_dkd : kb (fun _ => 0) (fun _ => DKD 1) P = 1 := by
  rw [kb_indep P fun _ => stp_dkd, cub_dkd, ← Finset.sum_mul, sum_p, one_mul]

/-- KDK with independent half-kicks: the constant is `1/4`. -/
theorem kb_kdk : kb (fun _ => 0) (fun _ => KDK 1) P = 1 / 4 := by
  rw [kb_indep P fun _ => stp_kdk, cub_kdk, ← Finset.sum_mul, sum_p, one_mul]

/-- KDK with one evaluation per position: the constant is `1`. -/
theorem kb_cached : kb (fun _ => 1 / 2) (fun _ => [.drift 1]) P = 1 := by
  rw [kb_eq P fun _ => stp_cached]
  have : ∀ i, ∑ j, P.real {i} * P.real {j} * (((1 : ℝ) / 2 + 1 / 2) ^ 3 + cub [.drift 1]) = P.real {i} := fun i => by
    have : ∀ j, P.real {i} * P.real {j} * (((1 : ℝ) / 2 + 1 / 2) ^ 3 + cub [.drift 1]) = P.real {i} * P.real {j} := fun j => by
      simp only [cub]; ring
    simp only [this]
    rw [← Finset.mul_sum, sum_p, mul_one]
  simp only [this]; exact sum_p P

end one

/-- **RDKD**: the constant is `13/16`. -/
theorem kb_rdkd : haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num); kb ra rT (coin (1 / 2)) = 13 / 16 := by
  haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  have h1 := (coin_true (p := 1 / 2) (by norm_num)).1
  have h2 := (coin_true (p := 1 / 2) (by norm_num)).2 (by norm_num)
  rw [kb_eq _ stp_rdkd]
  simp only [Fintype.sum_bool, h1, h2, ra, rT, if_true, Bool.false_eq_true, if_false, cub_dkd, cub]
  norm_num

/-! ### The modifiers of the steps -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- End kicks of arc zero do not change the constants of a step. -/
theorem path_zero (l : List Sub) : path (fw 0 l) = path l := by
  have e : fw 0 l = .kick 0 :: (l ++ [.kick 0]) := rfl
  have e2 : ∀ s : ShadowWord.Path, s.add (.kick 0) = s := fun s => by simp [ShadowWord.Path.add]
  rw [path, path, e, List.foldl_cons, List.foldl_append, e2, List.foldl_cons, List.foldl_nil, e2]

theorem src_zero (L : E → ℝ) (l : List Sub) (S : ℝ) (x : E) : src L (fw 0 l) S x = src L l S x := by
  have e : ph L (fw 0 l) = ph L l := by rw [ph, ph, alpha, beta, alpha, beta, path_zero]
  rw [src, src, e]

theorem fw_cached : fw (1 / 2) [.drift 1] = KDK 1 := rfl

/-- The source of RDKD is the mean of those of DKD and KDK. -/
theorem src_rdkd (L : E → ℝ) (c : Bool) (S : ℝ) (x : E) : src L (fw (ra c) (rT c)) S x = src L (dk c) S x := by
  cases c
  · rfl
  · exact src_zero L (DKD 1) S x

end RTS.NmixConst
