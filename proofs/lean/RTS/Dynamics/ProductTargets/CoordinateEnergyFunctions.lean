import RTS.Dynamics.ProductTargets.LeapfrogEnergyError

/-!
# The two functions of one coordinate in the energy error (paper: `thm:product`)

`chi`: the work of the score at the midpoint, `s(y) (v + η s(y)/2)`. `ths`: the energy error of one leapfrog
step divided by `η³`. Both are of controlled growth, uniformly in `0 ≤ η ≤ 1`.
-/

open Real

namespace RTS.StepFun

open ScoreMoments LeapMap LeapFun

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-- Step sizes. -/
abbrev Eta := {η : ℝ // 0 ≤ η ∧ η ≤ 1}

/-- Work of the score at the midpoint. -/
noncomputable def chi (s : ℝ → ℝ) (η : ℝ) (z : Z) : ℝ := s (mid η z) * (z.2 + η / 2 * s (mid η z))

/-- Energy error of one leapfrog step, over `η³`. -/
noncomputable def ths (s s1 s2 : ℝ → ℝ) (η : ℝ) (z : Z) : ℝ :=
  -(1 / 8) * (s1 (mid η z) * (2 * (z.2 * s (mid η z)) + η * (s (mid η z) * s (mid η z)))) +
    1 / 8 * (nv s η z ^ 3 * Rm s2 (mid η z, η / 2 * nv s η z) + z.2 ^ 3 * Rm s2 (mid η z, -(η / 2) * z.2))

/-- The energy error of the drift parts, `L (x⁺) - L (x) + s(y) η (v + v⁺)/2`. -/
theorem energy_leap (P : Pot L s s1 s2 s3 M) (η : ℝ) (z : Z) :
    L (S s η z).1 - L z.1 + s (mid η z) * (η / 2 * (z.2 + nv s η z)) = η ^ 3 * ths s s1 s2 η z := by
  have a := taylor3 P (mid η z) (η / 2 * nv s η z)
  have b := taylor3 P (mid η z) (-(η / 2) * z.2)
  have e : mid η z + -(η / 2) * z.2 = z.1 := by unfold mid; ring
  rw [e] at b
  have c : L (S s η z).1 - L z.1 + s (mid η z) * (η / 2 * (z.2 + nv s η z)) =
      (L (mid η z + η / 2 * nv s η z) - L (mid η z) + s (mid η z) * (η / 2 * nv s η z)) -
      (L z.1 - L (mid η z) + s (mid η z) * (-(η / 2) * z.2)) := by simp only [S]; ring
  rw [c, a, b, ths]
  simp only [nv]
  ring

theorem ub_v : UB s fun (_ : Eta) (z : Z) => z.2 := ⟨1, 1, fun _ => of_lb1 snd_lb fun z => by
  unfold w; have := abs_nonneg (s z.1); linarith⟩

theorem ub_s (P : Pot L s s1 s2 s3 M) : UB s fun (η : Eta) (z : Z) => s (mid η.1 z) :=
  ⟨1, 6 * M, fun η => of_lb1 (smid_lb P η.2.1 η.2.2) fun z =>
    (abs_smid P η.2.1 η.2.2 z).trans (by have := w0 s z; have := P.M0; gcongr; linarith)⟩

theorem ub_s1 (P : Pot L s s1 s2 s3 M) : UB s fun (η : Eta) (z : Z) => s1 (mid η.1 z) := by
  have M0 := P.M0
  exact ⟨0, _, fun η => of_lb ((mid_lb η.2.1 η.2.2).scalar P.d2 M0.le P.b2 P.lip2) fun z =>
    (P.b1 _).trans (by nlinarith)⟩

theorem abs_eta (η : Eta) : |η.1| ≤ 1 := by rw [abs_of_nonneg η.2.1]; exact η.2.2
theorem abs_eta2 (η : Eta) : |η.1 / 2| ≤ 1 := by rw [abs_of_nonneg (by have := η.2.1; positivity)]; linarith [η.2.2, η.2.1]

theorem ub_nv (P : Pot L s s1 s2 s3 M) : UB s fun (η : Eta) (z : Z) => nv s η.1 z :=
  ub_v.add ((ub_s P).const_mul (c := fun η => η.1) abs_eta)

theorem nv_lb (P : Pot L s s1 s2 s3 M) (η : Eta) : LB (1 + 6 * M) (nv s η.1) := by
  have := snd_lb.add ((smid_lb P η.2.1 η.2.2).smul η.1)
  refine LB.mono this ?_
  have := P.M0
  rw [abs_of_nonneg η.2.1]
  nlinarith [η.2.2]

theorem ub_chi (P : Pot L s s1 s2 s3 M) : UB s fun (η : Eta) (z : Z) => chi s η.1 z :=
  (ub_s P).mul (ub_v.add ((ub_s P).const_mul (c := fun η => η.1 / 2) abs_eta2)) P

theorem ub_Rm (P : Pot L s s1 s2 s3 M) {T : Eta → Z → ℝ} {C : ℝ} (hT : ∀ η, LB C (T η)) :
    UB s fun (η : Eta) (z : Z) => Rm s2 (mid η.1 z, T η z) := by
  have M0 := P.M0
  have m3 : Continuous s3 := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / M, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc _ ≤ M * |y - x| := P.l3 y x
      _ < M * (ε / M) := by gcongr
      _ = ε := by field_simp
  obtain ⟨h, b⟩ := rem_lb P m3
  obtain ⟨E, hE⟩ : ∃ E, E = max 2 C := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; exact zero_le_two.trans (le_max_left _ _)
  refine ⟨0, 4 * M * E + 4 * M * E * E + 4 * M, fun η => of_lb ((LB_comp h
    (((mid_lb η.2.1 η.2.2).mono (hE ▸ le_max_left _ _)).prod ((hT η).mono (hE ▸ le_max_right _ _)))).mono
      (by linarith)) fun z => (b _).trans ?_⟩
  have : 0 ≤ 4 * M * E := by positivity
  have : 0 ≤ 4 * M * E * E := by positivity
  linarith

theorem ub_ths (P : Pot L s s1 s2 s3 M) : UB s fun (η : Eta) (z : Z) => ths s s1 s2 η.1 z := by
  have M0 := P.M0
  have v := ub_v (s := s)
  have g := ub_s P
  have n := ub_nv P
  have a := ((ub_s1 P).mul (((v.mul g P).const_mul (c := fun _ => 2) (K := 2) (by simp)).add
    ((g.mul g P).const_mul (c := fun η => η.1) abs_eta)) P).const_mul (c := fun _ => -(1 / 8)) (K := 1)
      (by intro; norm_num [abs_le])
  have r1 := ub_Rm P (T := fun η z => η.1 / 2 * nv s η.1 z) (C := 1 + 6 * M) fun η =>
    ((nv_lb P η).smul (η.1 / 2)).mono (mul_le_of_le_one_left (by positivity) (abs_eta2 η))
  have r2 := ub_Rm P (T := fun η z => -(η.1 / 2) * z.2) (C := 1) fun η =>
    (snd_lb.smul (-(η.1 / 2))).mono (by rw [abs_neg, mul_one]; exact abs_eta2 η)
  have b := ((((n.mul n P).mul n P).mul r1 P).add (((v.mul v P).mul v P).mul r2 P)).const_mul
    (c := fun _ => 1 / 8) (K := 1) (by intro; norm_num [abs_le])
  obtain ⟨p, C, h⟩ := a.add b
  refine ⟨p, C, fun η => ?_⟩
  have := h η
  convert this using 1
  funext z
  simp only [ths]; ring

end RTS.StepFun
