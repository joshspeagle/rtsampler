import RTS.Bias.ReferenceSamplers.ConstantFrictionChain
import RTS.Directional.GaussianNoise.GaussianIntegrationByParts
import RTS.Dynamics.ProductTargets.CoordinateLeapfrogLaw

/-!
# The moment hierarchy of SGHMC with a position-dependent noise level (paper: `res:const-friction`)

`Cfg` is what is left of the chain after the projection to one coordinate: the law `ν` of the new position
and the momentum, with an exponential moment, and the identity that stationarity gives for every monomial.
`master` is the generator of the continuum limit applied to a monomial, up to an error of order `h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace RTS.ConstFrictionMoments

/-- The moments of `a + √v ζ` for a standard Gaussian `ζ`. -/
noncomputable def mom : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, a, _ => a
  | (j + 2), a, v => a * mom (j + 1) a v + (j + 1) * v * mom j a v

section gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem pow_gauss {e : E} (he : ‖e‖ = 1) (a s : ℝ) (j : ℕ) :
    Integrable (fun ζ : E => (a + s * ⟪ζ, e⟫) ^ j) (stdGaussian E) := by
  have h1 : Integrable (fun v : ℝ => (a + s * v) ^ j) (gaussianReal 0 1) := by
    refine ((PairLaw.gauss_pow j).const_mul ((|a| + |s|) ^ j)).mono' (by fun_prop) (.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ j
    calc |a + s * v| ≤ |a| + |s| * |v| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ _ := by nlinarith [abs_nonneg a, abs_nonneg s, abs_nonneg v, mul_nonneg (abs_nonneg a) (abs_nonneg v)]
  rw [← NoiseMoments.law_inner he] at h1
  have := h1.comp_measurable (by fun_prop : Measurable fun x : E => ⟪e, x⟫)
  exact this.congr (.of_forall fun x => by simp only [Function.comp, real_inner_comm])

theorem gauss_mom {e : E} (he : ‖e‖ = 1) (a s : ℝ) (j : ℕ) :
    ∫ ζ : E, (a + s * ⟪ζ, e⟫) ^ j ∂stdGaussian E = mom j a (s ^ 2) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [mom]
  | one =>
    have i1 := pow_gauss he 0 1 1
    simp only [zero_add, one_mul, pow_one] at i1 ⊢
    rw [integral_add (integrable_const a) (i1.const_mul s), integral_const_mul, integral_const]
    have : ∫ ζ : E, ⟪ζ, e⟫ ∂stdGaussian E = 0 := by
      have := integral_strongDual_stdGaussian (E := E) (InnerProductSpace.toDual ℝ E e)
      simpa [real_inner_comm] using this
    rw [this]; simp [mom]
  | more j ih0 ih1 =>
    have d : ∀ ζ : E, HasFDerivAt (fun ζ : E => (a + s * ⟪ζ, e⟫) ^ (j + 1))
        ((((j + 1 : ℕ) : ℝ) * (a + s * ⟪ζ, e⟫) ^ j) • (s • (innerSL ℝ e))) ζ := fun ζ => by
      have h1 : HasFDerivAt (fun ζ : E => a + s * ⟪ζ, e⟫) (s • (innerSL ℝ e)) ζ := by
        have : HasFDerivAt (fun ζ : E => ⟪ζ, e⟫) (innerSL ℝ e) ζ := by
          have := (innerSL ℝ e).hasFDerivAt (x := ζ)
          refine this.congr_of_eventuallyEq (.of_forall fun x => ?_)
          simp [real_inner_comm]
        exact (this.const_mul s).const_add a
      simpa using h1.pow (j + 1)
    have dv : ∀ ζ : E, fderiv ℝ (fun ζ : E => (a + s * ⟪ζ, e⟫) ^ (j + 1)) ζ e =
        ((j : ℝ) + 1) * s * (a + s * ⟪ζ, e⟫) ^ j := fun ζ => by
      rw [(d ζ).fderiv]
      simp [real_inner_self_eq_norm_sq, he]; ring
    have i0 := pow_gauss he a s (j + 1)
    have i1 : Integrable (fun ζ : E => ⟪ζ, e⟫ * (a + s * ⟪ζ, e⟫) ^ (j + 1)) (stdGaussian E) := by
      have b1 : MemLp (fun ζ : E => ⟪ζ, e⟫) 2 (stdGaussian E) := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        simpa using pow_gauss he 0 1 2
      have b2 : MemLp (fun ζ : E => (a + s * ⟪ζ, e⟫) ^ (j + 1)) 2 (stdGaussian E) := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        simpa [← pow_mul] using pow_gauss he a s ((j + 1) * 2)
      exact b1.integrable_mul b2
    have i2 : Integrable (fun ζ : E => fderiv ℝ (fun ζ : E => (a + s * ⟪ζ, e⟫) ^ (j + 1)) ζ e) (stdGaussian E) := by
      simp only [dv]; exact (pow_gauss he a s j).const_mul _
    have ibp := GaussIBP.gauss_ibp (fun ζ => (d ζ).differentiableAt) e i0 i1 i2
    simp only [dv] at ibp
    rw [integral_const_mul, ih0] at ibp
    have e1 : ∀ ζ : E, (a + s * ⟪ζ, e⟫) ^ (j + 2) = a * (a + s * ⟪ζ, e⟫) ^ (j + 1) +
        s * (⟪ζ, e⟫ * (a + s * ⟪ζ, e⟫) ^ (j + 1)) := fun ζ => by ring
    simp only [e1]
    rw [integral_add (i0.const_mul a) (i1.const_mul s), integral_const_mul, integral_const_mul, ih1, ibp]
    simp only [mom]; ring

end gauss

section dual

variable {S : Type*} {w : S → ℝ}

/-- `f = a + h b + O(h²)` with coefficients that grow at most like a power of `w`. -/
def Ex2 (w : S → ℝ) (f : ℝ → S → ℝ) (a b : S → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ s, |a s| ≤ C * w s ^ N ∧ |b s| ≤ C * w s ^ N ∧
    ∀ h, 0 ≤ h → h ≤ 1 → |f h s - a s - h * b s| ≤ C * h ^ 2 * w s ^ N

theorem Ex2.congr {f f' : ℝ → S → ℝ} {a b a' b' : S → ℝ} (H : Ex2 w f a b) (hf : ∀ h s, f h s = f' h s)
    (ha : ∀ s, a s = a' s) (hb : ∀ s, b s = b' s) : Ex2 w f' a' b' := by
  have e1 : f = f' := funext fun h => funext fun s => hf h s
  rw [← e1, ← funext ha, ← funext hb]; exact H

theorem ex2_pure {a : S → ℝ} {C : ℝ} {N : ℕ} (C0 : 0 ≤ C) (hw : ∀ s, 1 ≤ w s) (h : ∀ s, |a s| ≤ C * w s ^ N) :
    Ex2 w (fun _ s => a s) a fun _ => 0 := by
  refine ⟨C, N, C0, fun s => ⟨h s, ?_, fun t _ _ => ?_⟩⟩
  · have := pow_nonneg (zero_le_one.trans (hw s)) N
    simp; positivity
  · have := pow_nonneg (zero_le_one.trans (hw s)) N
    simp; positivity

theorem ex2_h {b : S → ℝ} {C : ℝ} {N : ℕ} (C0 : 0 ≤ C) (hw : ∀ s, 1 ≤ w s) (h : ∀ s, |b s| ≤ C * w s ^ N) :
    Ex2 w (fun t s => t * b s) (fun _ => 0) b := by
  refine ⟨C, N, C0, fun s => ⟨?_, h s, fun t _ _ => ?_⟩⟩
  · have := pow_nonneg (zero_le_one.trans (hw s)) N
    simp; positivity
  · have := pow_nonneg (zero_le_one.trans (hw s)) N
    simp; positivity

theorem Ex2.add (hw : ∀ s, 1 ≤ w s) {f f' : ℝ → S → ℝ} {a b a' b' : S → ℝ} (H : Ex2 w f a b) (H' : Ex2 w f' a' b') :
    Ex2 w (fun h s => f h s + f' h s) (fun s => a s + a' s) fun s => b s + b' s := by
  obtain ⟨C, N, C0, H⟩ := H
  obtain ⟨C', N', C0', H'⟩ := H'
  refine ⟨C + C', max N N', by positivity, fun s => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H s
  obtain ⟨h1', h2', h3'⟩ := H' s
  have p1 : w s ^ N ≤ w s ^ max N N' := pow_le_pow_right₀ (hw s) (le_max_left _ _)
  have p2 : w s ^ N' ≤ w s ^ max N N' := pow_le_pow_right₀ (hw s) (le_max_right _ _)
  refine ⟨?_, ?_, fun h h0 hh => ?_⟩
  · calc _ ≤ |a s| + |a' s| := abs_add_le _ _
      _ ≤ C * w s ^ max N N' + C' * w s ^ max N N' :=
        add_le_add (h1.trans (by gcongr)) (h1'.trans (by gcongr))
      _ = _ := by ring
  · calc _ ≤ |b s| + |b' s| := abs_add_le _ _
      _ ≤ C * w s ^ max N N' + C' * w s ^ max N N' :=
        add_le_add (h2.trans (by gcongr)) (h2'.trans (by gcongr))
      _ = _ := by ring
  · calc _ = |(f h s - a s - h * b s) + (f' h s - a' s - h * b' s)| := by congr 1; ring
      _ ≤ |f h s - a s - h * b s| + |f' h s - a' s - h * b' s| := abs_add_le _ _
      _ ≤ C * h ^ 2 * w s ^ max N N' + C' * h ^ 2 * w s ^ max N N' :=
        add_le_add ((h3 h h0 hh).trans (by gcongr)) ((h3' h h0 hh).trans (by gcongr))
      _ = _ := by ring

theorem Ex2.mul (hw : ∀ s, 1 ≤ w s) {f f' : ℝ → S → ℝ} {a b a' b' : S → ℝ} (H : Ex2 w f a b) (H' : Ex2 w f' a' b') :
    Ex2 w (fun h s => f h s * f' h s) (fun s => a s * a' s) fun s => a s * b' s + b s * a' s := by
  obtain ⟨C, N, C0, H⟩ := H
  obtain ⟨C', N', C0', H'⟩ := H'
  refine ⟨6 * (C * C'), N + N', by positivity, fun s => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H s
  obtain ⟨h1', h2', h3'⟩ := H' s
  have w0 : 0 ≤ w s := zero_le_one.trans (hw s)
  obtain ⟨X, hX⟩ : ∃ X, X = C * w s ^ N := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = C' * w s ^ N' := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have X0' : 0 ≤ X' := by rw [hX']; positivity
  have XX : C * C' * w s ^ (N + N') = X * X' := by rw [hX, hX', pow_add]; ring
  rw [← hX] at h1 h2
  rw [← hX'] at h1' h2'
  have m : ∀ {x y : ℝ}, |x| ≤ X → |y| ≤ X' → |x * y| ≤ X * X' := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) X0
  have XX0 : 0 ≤ X * X' := mul_nonneg X0 X0'
  refine ⟨?_, ?_, fun h h0 hh => ?_⟩
  · rw [mul_assoc, XX]; linarith [m h1 h1']
  · rw [mul_assoc, XX]
    linarith [abs_add_le (a s * b' s) (b s * a' s), m h1 h2', m h2 h1']
  · have r := h3 h h0 hh
    have r' := h3' h h0 hh
    have h2le : h ^ 2 ≤ 1 := pow_le_one₀ h0 hh
    obtain ⟨R, hR⟩ : ∃ R, R = f h s - a s - h * b s := ⟨_, rfl⟩
    obtain ⟨R', hR'⟩ : ∃ R', R' = f' h s - a' s - h * b' s := ⟨_, rfl⟩
    have ef : f h s = a s + h * b s + R := by rw [hR]; ring
    have ef' : f' h s = a' s + h * b' s + R' := by rw [hR']; ring
    rw [← hR, show C * h ^ 2 * w s ^ N = h ^ 2 * X by rw [hX]; ring] at r
    rw [← hR', show C' * h ^ 2 * w s ^ N' = h ^ 2 * X' by rw [hX']; ring] at r'
    have q1 : |a s * R'| ≤ h ^ 2 * (X * X') := by
      rw [abs_mul]; calc _ ≤ X * (h ^ 2 * X') := mul_le_mul h1 r' (abs_nonneg _) X0
        _ = _ := by ring
    have q2 : |h * b s * R'| ≤ h ^ 2 * (X * X') := by
      rw [abs_mul, abs_mul, abs_of_nonneg h0]
      calc _ ≤ 1 * X * (h ^ 2 * X') := by gcongr
        _ = _ := by ring
    have q3 : |R * a' s| ≤ h ^ 2 * (X * X') := by
      rw [abs_mul]; calc _ ≤ h ^ 2 * X * X' := by gcongr
        _ = _ := by ring
    have q4 : |R * (h * b' s)| ≤ h ^ 2 * (X * X') := by
      rw [abs_mul, abs_mul, abs_of_nonneg h0]
      calc _ ≤ h ^ 2 * X * (1 * X') := by gcongr
        _ = _ := by ring
    have q5 : |R * R'| ≤ h ^ 2 * (X * X') := by
      rw [abs_mul]
      calc _ ≤ h ^ 2 * X * (1 * X') :=
            mul_le_mul r (r'.trans (mul_le_mul_of_nonneg_right h2le X0')) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have q6 : |h ^ 2 * (b s * b' s)| ≤ h ^ 2 * (X * X') := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg h)]; exact mul_le_mul_of_nonneg_left (m h2 h2') (sq_nonneg h)
    change |f h s * f' h s - a s * a' s - h * (a s * b' s + b s * a' s)| ≤ _
    rw [show 6 * (C * C') * h ^ 2 * w s ^ (N + N') = 6 * (h ^ 2 * (X * X')) by rw [← XX]; ring, ef, ef',
      show (a s + h * b s + R) * (a' s + h * b' s + R') - a s * a' s - h * (a s * b' s + b s * a' s) =
        a s * R' + h * b s * R' + R * a' s + R * (h * b' s) + R * R' + h ^ 2 * (b s * b' s) by ring]
    have t1 := abs_add_le (a s * R' + h * b s * R' + R * a' s + R * (h * b' s) + R * R') (h ^ 2 * (b s * b' s))
    have t2 := abs_add_le (a s * R' + h * b s * R' + R * a' s + R * (h * b' s)) (R * R')
    have t3 := abs_add_le (a s * R' + h * b s * R' + R * a' s) (R * (h * b' s))
    have t4 := abs_add_le (a s * R' + h * b s * R') (R * a' s)
    have t5 := abs_add_le (a s * R') (h * b s * R')
    linarith

end dual

section step

/-- The two sides of the stationarity identity for the monomial `y^i p^j`, as functions of the step `h`, the
state `(y, p)` and the relative noise level `t`. -/
noncomputable def bd (Γ : ℝ) : ℕ → (ℝ × ℝ) × ℝ → ℝ
  | 0, _ => 0
  | 1, s => -(Γ * s.1.2 + s.1.1)
  | (j + 2), s => s.1.2 * bd Γ (j + 1) s + -(Γ * s.1.2 + s.1.1) * s.1.2 ^ (j + 1) + (j + 1) * (2 * Γ * s.2) * s.1.2 ^ j
noncomputable def cd : ℕ → (ℝ × ℝ) × ℝ → ℝ
  | 0, _ => 0
  | (i + 1), s => cd i s * s.1.1 + s.1.1 ^ i * -s.1.2

theorem bd_eq (Γ : ℝ) (j : ℕ) (s : (ℝ × ℝ) × ℝ) :
    bd Γ j s = -(j * (Γ * s.1.2 + s.1.1) * s.1.2 ^ (j - 1)) + j * (j - 1) * Γ * s.2 * s.1.2 ^ (j - 2) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [bd]
  | one => simp [bd]
  | more j _ ih =>
    rw [bd, ih]
    rcases j with _ | j
    · simp; ring
    · simp only [Nat.add_sub_cancel, show j + 1 + 1 - 2 = j by omega, show j + 1 + 2 - 1 = j + 1 + 1 by omega,
        show j + 1 + 2 - 2 = j + 1 by omega]
      push_cast; ring

theorem cd_eq (i : ℕ) (s : (ℝ × ℝ) × ℝ) : cd i s = -(i * s.1.1 ^ (i - 1) * s.1.2) := by
  induction i with
  | zero => simp [cd]
  | succ i ih =>
    rw [cd, ih]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

/-- The growth function. -/
def gr (z : ℝ × ℝ) : ℝ := 1 + |z.1| + |z.2|
theorem one_gr (z : ℝ × ℝ) : 1 ≤ gr z := by unfold gr; linarith [abs_nonneg z.1, abs_nonneg z.2]
theorem fst_gr (z : ℝ × ℝ) : |z.1| ≤ gr z := by unfold gr; linarith [abs_nonneg z.1, abs_nonneg z.2]
theorem snd_gr (z : ℝ × ℝ) : |z.2| ≤ gr z := by unfold gr; linarith [abs_nonneg z.1, abs_nonneg z.2]

variable {Γ M : ℝ}

abbrev St (M : ℝ) := (ℝ × ℝ) × Set.Icc (0 : ℝ) M
def st (s : St M) : (ℝ × ℝ) × ℝ := (s.1, s.2)

theorem ex_mom (hΓ : 0 ≤ Γ) (hM : 0 ≤ M) (j : ℕ) : Ex2 (fun s : St M => gr s.1)
    (fun h s => mom j (s.1.2 - h * (Γ * s.1.2 + s.1.1)) (h * (2 * Γ * s.2)))
    (fun s => s.1.2 ^ j) fun s => bd Γ j (st s) := by
  have hw : ∀ s : St M, 1 ≤ gr s.1 := fun s => one_gr _
  have e0 : Ex2 (fun s : St M => gr s.1) (fun h s => s.1.2 - h * (Γ * s.1.2 + s.1.1)) (fun s => s.1.2)
      fun s => -(Γ * s.1.2 + s.1.1) := by
    have a1 := ex2_pure (w := fun s : St M => gr s.1) (a := fun s => s.1.2) (C := 1) (N := 1) zero_le_one hw
      fun s => by simpa using snd_gr s.1
    have a2 := ex2_h (w := fun s : St M => gr s.1) (b := fun s => -(Γ * s.1.2 + s.1.1)) (C := Γ + 1) (N := 1)
      (by positivity) hw fun s => by
        rw [abs_neg, pow_one]
        calc _ ≤ |Γ * s.1.2| + |s.1.1| := abs_add_le _ _
          _ = Γ * |s.1.2| + |s.1.1| := by rw [abs_mul, abs_of_nonneg hΓ]
          _ ≤ Γ * gr s.1 + gr s.1 := by gcongr; exacts [snd_gr _, fst_gr _]
          _ = _ := by ring
    exact (a1.add hw a2).congr (fun h s => by ring) (fun s => by ring) fun s => by ring
  have ev : Ex2 (fun s : St M => gr s.1) (fun h s => h * (2 * Γ * (s.2 : ℝ))) (fun _ => 0) fun s => 2 * Γ * (s.2 : ℝ) :=
    ex2_h (C := 2 * Γ * M) (N := 0) (by positivity) hw fun s => by
      have h0 := s.2.2.1
      have h1 := s.2.2.2
      rw [abs_of_nonneg (by positivity), pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  induction j using Nat.twoStepInduction with
  | zero =>
    exact (ex2_pure (a := fun _ : St M => (1 : ℝ)) (C := 1) (N := 0) zero_le_one hw fun s => by simp).congr
      (fun h s => by simp [mom]) (fun s => by simp) fun s => by simp [bd]
  | one => exact e0.congr (fun h s => by simp [mom]) (fun s => by simp) fun s => by simp [bd, st]
  | more j ih0 ih1 =>
    have c0 := ex2_pure (w := fun s : St M => gr s.1) (a := fun _ => (j + 1 : ℝ)) (C := j + 1) (N := 0) (by positivity) hw
      fun s => by rw [abs_of_nonneg (by positivity)]; simp
    refine ((e0.mul hw ih1).add hw ((c0.mul hw ev).mul hw ih0)).congr (fun h s => ?_) (fun s => ?_) fun s => ?_
    · simp only [mom]
    · ring
    · simp only [bd, st]; ring

theorem ex_pos (i : ℕ) : Ex2 (fun s : St M => gr s.1) (fun h s => (s.1.1 - h * s.1.2) ^ i)
    (fun s => s.1.1 ^ i) fun s => cd i (st s) := by
  have hw : ∀ s : St M, 1 ≤ gr s.1 := fun s => one_gr _
  have e0 : Ex2 (fun s : St M => gr s.1) (fun h s => s.1.1 - h * s.1.2) (fun s => s.1.1) fun s => -s.1.2 := by
    have a1 := ex2_pure (w := fun s : St M => gr s.1) (a := fun s => s.1.1) (C := 1) (N := 1) zero_le_one hw
      fun s => by simpa using fst_gr s.1
    have a2 := ex2_h (w := fun s : St M => gr s.1) (b := fun s => -s.1.2) (C := 1) (N := 1) zero_le_one hw
      fun s => by simpa using snd_gr s.1
    exact (a1.add hw a2).congr (fun h s => by ring) (fun s => by ring) fun s => by ring
  induction i with
  | zero =>
    exact (ex2_pure (a := fun _ : St M => (1 : ℝ)) (C := 1) (N := 0) zero_le_one hw fun s => by simp).congr
      (fun h s => by simp) (fun s => by simp) fun s => by simp [cd]
  | succ i ih =>
    refine (ih.mul hw e0).congr (fun h s => by ring) (fun s => by ring) fun s => ?_
    simp only [cd, st]; ring

theorem ex_power (N : ℕ) (f : ℝ × ℝ → ℝ) (hf : ∀ z, |f z| ≤ gr z ^ N) :
    Ex2 (fun s : St M => gr s.1) (fun _ s => f s.1) (fun s => f s.1) fun _ => 0 :=
  ex2_pure (C := 1) (N := N) zero_le_one (fun s => one_gr _) fun s => by simpa using hf s.1

/-- The difference of the two sides is `h` times the generator, up to `h²`. -/
theorem ex_diff (hΓ : 0 ≤ Γ) (hM : 0 ≤ M) (i j : ℕ) : ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ (z : ℝ × ℝ) (t : ℝ), 0 ≤ t → t ≤ M →
    ∀ h, 0 ≤ h → h ≤ 1 →
      |z.1 ^ i * mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * t))| ≤ C * gr z ^ N ∧
      |(z.1 - h * z.2) ^ i * z.2 ^ j| ≤ C * gr z ^ N ∧
      |z.1 ^ i * mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * t)) - (z.1 - h * z.2) ^ i * z.2 ^ j -
        h * (z.1 ^ i * bd Γ j (z, t) - cd i (z, t) * z.2 ^ j)| ≤ C * h ^ 2 * gr z ^ N := by
  have hw : ∀ s : St M, 1 ≤ gr s.1 := fun s => one_gr _
  have p1 := ex_power (M := M) i (fun z => z.1 ^ i) fun z => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (fst_gr z) i
  have p2 := ex_power (M := M) j (fun z => z.2 ^ j) fun z => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (snd_gr z) j
  obtain ⟨C, N, C0, H⟩ := p1.mul hw (ex_mom hΓ hM j)
  obtain ⟨C', N', C0', H'⟩ := (ex_pos (M := M) i).mul hw p2
  refine ⟨3 * (C + C'), max N N', by positivity, fun z t t0 t1 h h0 h1 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H (z, ⟨t, t0, t1⟩)
  obtain ⟨b1, b2, b3⟩ := H' (z, ⟨t, t0, t1⟩)
  have a4 := a3 h h0 h1
  have b4 := b3 h h0 h1
  simp only [st] at a1 a2 a4 b1 b2 b4
  have G0 : 0 ≤ gr z ^ max N N' := by have := one_gr z; positivity
  have q1 : C * gr z ^ N ≤ C * gr z ^ max N N' := by
    gcongr; exacts [one_gr z, le_max_left _ _]
  have q2 : C' * gr z ^ N' ≤ C' * gr z ^ max N N' := by
    gcongr; exacts [one_gr z, le_max_right _ _]
  obtain ⟨G, hG⟩ : ∃ G, G = gr z ^ max N N' := ⟨_, rfl⟩
  rw [← hG] at q1 q2 G0 ⊢
  have h2 : h ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have q3 : C * h ^ 2 * gr z ^ N ≤ h ^ 2 * (C * G) := by
    have := mul_le_mul_of_nonneg_left q1 (sq_nonneg h); linarith
  have q4 : C' * h ^ 2 * gr z ^ N' ≤ h ^ 2 * (C' * G) := by
    have := mul_le_mul_of_nonneg_left q2 (sq_nonneg h); linarith
  have CG : 0 ≤ C * G := by positivity
  have CG' : 0 ≤ C' * G := by positivity
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX⟩ : ∃ X, X = z.1 ^ i * mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * t)) := ⟨_, rfl⟩
    rw [← hX] at a4 ⊢
    have e := abs_le.mp a4
    have e1 := abs_le.mp a1
    have e2 : |h * (z.1 ^ i * bd Γ j (z, t) + 0 * z.2 ^ j)| ≤ C * G := by
      rw [abs_mul, abs_of_nonneg h0]
      calc _ ≤ 1 * (C * gr z ^ N) := mul_le_mul h1 a2 (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact q1
    have e3 := abs_le.mp e2
    have e4 : h ^ 2 * (C * G) ≤ C * G := mul_le_of_le_one_left CG h2
    rw [abs_le]; constructor <;> linarith [e.1, e.2, e1.1, e1.2, e3.1, e3.2]
  · obtain ⟨X, hX⟩ : ∃ X, X = (z.1 - h * z.2) ^ i * z.2 ^ j := ⟨_, rfl⟩
    rw [← hX] at b4 ⊢
    have e := abs_le.mp b4
    have e1 := abs_le.mp b1
    have e2 : |h * (z.1 ^ i * 0 + cd i (z, t) * z.2 ^ j)| ≤ C' * G := by
      rw [abs_mul, abs_of_nonneg h0]
      calc _ ≤ 1 * (C' * gr z ^ N') := mul_le_mul h1 b2 (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact q2
    have e3 := abs_le.mp e2
    have e4 : h ^ 2 * (C' * G) ≤ C' * G := mul_le_of_le_one_left CG' h2
    rw [abs_le]; constructor <;> linarith [e.1, e.2, e1.1, e1.2, e3.1, e3.2]
  · have e : z.1 ^ i * mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * t)) - (z.1 - h * z.2) ^ i * z.2 ^ j -
        h * (z.1 ^ i * bd Γ j (z, t) - cd i (z, t) * z.2 ^ j) =
        (z.1 ^ i * mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * t)) - z.1 ^ i * z.2 ^ j -
          h * (z.1 ^ i * bd Γ j (z, t) + 0 * z.2 ^ j)) -
        ((z.1 - h * z.2) ^ i * z.2 ^ j - z.1 ^ i * z.2 ^ j - h * (z.1 ^ i * 0 + cd i (z, t) * z.2 ^ j)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h0' : 0 ≤ h ^ 2 * ((C + C') * G) := by positivity
    linarith

end step

section cfg

/-- All powers of the growth function have integrals bounded by the exponential moment. -/
theorem gr_int {θ : ℝ} (hθ : 0 < θ) (B : ℝ) (N : ℕ) : ∃ K, 0 ≤ K ∧ ∀ ν : Measure (ℝ × ℝ), IsProbabilityMeasure ν →
    ∫⁻ z, ENNReal.ofReal (exp (θ * (z.1 ^ 2 + z.2 ^ 2))) ∂ν ≤ ENNReal.ofReal B →
      Integrable (fun z => gr z ^ N) ν ∧ ∫ z, gr z ^ N ∂ν ≤ K := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (3 / θ) ^ N * N.factorial * exp θ := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  refine ⟨k * max B 0, by positivity, fun ν hν H => ?_⟩
  have pt : ∀ z : ℝ × ℝ, gr z ^ N ≤ k * exp (θ * (z.1 ^ 2 + z.2 ^ 2)) := fun z => by
    have g1 := one_gr z
    obtain ⟨u, hu⟩ : ∃ u, u = z.1 ^ 2 + z.2 ^ 2 := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; positivity
    have g2 : gr z ≤ 3 * (1 + u) := by
      unfold gr; rw [hu]
      nlinarith [sq_nonneg (|z.1| - 1), sq_nonneg (|z.2| - 1), sq_abs z.1, sq_abs z.2]
    have g3 : (θ * (1 + u)) ^ N ≤ N.factorial * exp (θ * (1 + u)) := by
      have := pow_div_factorial_le_exp (θ * (1 + u)) (by positivity) N
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    calc gr z ^ N ≤ (3 * (1 + u)) ^ N := pow_le_pow_left₀ (by linarith) g2 N
      _ = (3 / θ) ^ N * (θ * (1 + u)) ^ N := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ (3 / θ) ^ N * (N.factorial * exp (θ * (1 + u))) := by gcongr
      _ = _ := by rw [hk, ← hu, mul_add, mul_one, exp_add]; ring
  have me : Measurable fun z : ℝ × ℝ => exp (θ * (z.1 ^ 2 + z.2 ^ 2)) := by fun_prop
  have ie : Integrable (fun z : ℝ × ℝ => exp (θ * (z.1 ^ 2 + z.2 ^ 2))) ν := by
    refine ⟨me.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => (exp_pos _).le)]
    exact H.trans_lt ENNReal.ofReal_lt_top
  have mg : Measurable fun z : ℝ × ℝ => gr z ^ N := by unfold gr; fun_prop
  have ig : Integrable (fun z => gr z ^ N) ν := (ie.const_mul k).mono' mg.aestronglyMeasurable (.of_forall fun z => by
    rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (one_gr z)) N)]; exact pt z)
  refine ⟨ig, (integral_mono ig (ie.const_mul k) pt).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ k0.le
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => (exp_pos _).le) me.aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans ?_
  rcases le_total 0 B with h | h
  · rw [ENNReal.toReal_ofReal h]; exact le_max_left _ _
  · rw [ENNReal.ofReal_of_nonpos h]; simp

/-- The third-order expansion of the profile of `res:const-friction`. -/
noncomputable def T3 (β y : ℝ) : ℝ := 1 + β * y + β ^ 2 / 2 * (y ^ 2 - 1) + β ^ 3 / 6 * (y ^ 3 - 3 * y)

/-- The chain seen through one coordinate `(y, p)`: new position and momentum under a stationary law. The
noise friction is a share `κ` of the total friction `Γ`, and the profile `T` agrees with `T3` up to `β⁴`. -/
structure Cfg (Γ θ B M A : ℝ) (n : ℕ) where
  β : ℝ
  h : ℝ
  κ : ℝ
  T : ℝ → ℝ
  ν : Measure (ℝ × ℝ)
  β0 : 0 < β
  β1 : β ≤ 1
  h0 : 0 < h
  h1 : h ≤ 1
  κ0 : 0 ≤ κ
  κ1 : κ ≤ 1
  prob : IsProbabilityMeasure ν
  bound : ∫⁻ z, ENNReal.ofReal (exp (θ * (z.1 ^ 2 + z.2 ^ 2))) ∂ν ≤ ENNReal.ofReal B
  mT : Measurable T
  T0 : ∀ y, 0 ≤ T y
  T1 : ∀ y, T y ≤ M
  near : ∀ y, |T y - T3 β y| ≤ A * β ^ 4 * (1 + |y|) ^ n
  stat : ∀ i j, ∫ z, z.1 ^ i * mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * (1 + κ * (T z.1 - 1)))) ∂ν =
    ∫ z, (z.1 - h * z.2) ^ i * z.2 ^ j ∂ν

attribute [instance] Cfg.prob

variable {Γ θ B M A : ℝ} {n : ℕ}

/-- An integral with its value. -/
def HI {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (v : ℝ) : Prop := Integrable f μ ∧ ∫ z, f z ∂μ = v

theorem HI.add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {v w : ℝ} (h : HI μ f v) (h' : HI μ g w) :
    HI μ (fun z => f z + g z) (v + w) :=
  ⟨h.1.add h'.1, (integral_add h.1 h'.1).trans (by rw [h.2, h'.2])⟩

theorem HI.sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {v w : ℝ} (h : HI μ f v) (h' : HI μ g w) :
    HI μ (fun z => f z - g z) (v - w) :=
  ⟨h.1.sub h'.1, (integral_sub h.1 h'.1).trans (by rw [h.2, h'.2])⟩

theorem HI.mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {v : ℝ} (h : HI μ f v) (r : ℝ) :
    HI μ (fun z => r * f z) (r * v) :=
  ⟨h.1.const_mul r, (integral_const_mul r f).trans (by rw [h.2])⟩

theorem HI.congr {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {v w : ℝ} (h : HI μ f v) (hf : ∀ z, f z =
    g z) (hv : v = w) :
    HI μ g w := by
  rw [← funext hf, ← hv]; exact h

/-- Moments, and moments against the variation of the profile. -/
noncomputable def e (i j : ℕ) (c : Cfg Γ θ B M A n) : ℝ := ∫ z, z.1 ^ i * z.2 ^ j ∂c.ν
noncomputable def t (i j : ℕ) (c : Cfg Γ θ B M A n) : ℝ := ∫ z, (c.T z.1 - 1) * (z.1 ^ i * z.2 ^ j) ∂c.ν

theorem mono_gr (i j : ℕ) (z : ℝ × ℝ) : |z.1 ^ i * z.2 ^ j| ≤ gr z ^ (i + j) := by
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  have := zero_le_one.trans (one_gr z)
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (fst_gr z) i) (pow_le_pow_left₀ (abs_nonneg _) (snd_gr z) j)
    (by positivity) (by positivity)

/-- Functions of the state of polynomial growth have uniformly bounded integrals. -/
theorem int_bound (hθ : 0 < θ) (N : ℕ) : ∃ K, 0 ≤ K ∧ ∀ (c : Cfg Γ θ B M A n) (C : ℝ) (f : ℝ × ℝ → ℝ), Measurable f →
    (∀ z, |f z| ≤ C * gr z ^ N) → Integrable f c.ν ∧ |∫ z, f z ∂c.ν| ≤ C * K := by
  obtain ⟨K, K0, H⟩ := gr_int hθ B N
  refine ⟨K, K0, fun c C f mf hf => ?_⟩
  obtain ⟨i1, i2⟩ := H c.ν c.prob c.bound
  have C0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hf 0)
    have h2 : 0 < gr 0 ^ N := pow_pos (zero_lt_one.trans_le (one_gr 0)) N
    exact nonneg_of_mul_nonneg_left h1 h2
  refine ⟨(i1.const_mul C).mono' mf.aestronglyMeasurable (.of_forall fun z => hf z), ?_⟩
  refine (norm_integral_le_of_norm_le (f := f) (i1.const_mul C) (.of_forall fun z => hf z)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left i2 C0

theorem mono_int (hθ : 0 < θ) (i j : ℕ) (c : Cfg Γ θ B M A n) : Integrable (fun z : ℝ × ℝ => z.1 ^ i * z.2 ^ j) c.ν := by
  obtain ⟨K, _, H⟩ := int_bound (Γ := Γ) (B := B) (M := M) (A := A) (n := n) hθ (i + j)
  exact (H c 1 _ (by fun_prop) fun z => by rw [one_mul]; exact mono_gr i j z).1

theorem T_int (hθ : 0 < θ) (i j : ℕ) (c : Cfg Γ θ B M A n) :
    Integrable (fun z : ℝ × ℝ => (c.T z.1 - 1) * (z.1 ^ i * z.2 ^ j)) c.ν := by
  have mT := c.mT
  have m1 : Measurable fun z : ℝ × ℝ => c.T z.1 - 1 := (mT.comp measurable_fst).sub_const 1
  refine (mono_int hθ i j c).bdd_mul (c := M + 1) m1.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [c.T0 z.1, c.T1 z.1, (c.T0 z.1).trans (c.T1 z.1)]

/-- The moments are bounded over all configurations. -/
theorem e_bdd (hθ : 0 < θ) (i j : ℕ) : e i j =O[⊤] (fun _ : Cfg Γ θ B M A n => (1 : ℝ)) := by
  obtain ⟨K, _, H⟩ := int_bound (Γ := Γ) (B := B) (M := M) (A := A) (n := n) hθ (i + j)
  rw [isBigO_top]
  refine ⟨K, fun c => ?_⟩
  have := (H c 1 (fun z => z.1 ^ i * z.2 ^ j) (by fun_prop) fun z => by rw [one_mul]; exact mono_gr i j z).2
  simpa [e] using this

/-- The expansion of the moments against the profile. -/
theorem t_exp (hθ : 0 < θ) (i j : ℕ) : (fun c : Cfg Γ θ B M A n => t i j c - (c.β * e (i + 1) j c +
    c.β ^ 2 / 2 * (e (i + 2) j c - e i j c) + c.β ^ 3 / 6 * (e (i + 3) j c - 3 * e (i + 1) j c))) =O[⊤]
      fun c => c.β ^ 4 := by
  obtain ⟨K, _, H⟩ := int_bound (Γ := Γ) (B := B) (M := M) (A := A) (n := n) hθ (n + (i + j))
  rw [isBigO_top]
  refine ⟨A * K, fun c => ?_⟩
  have mT := c.mT
  have m1 : HI c.ν _ (e (i + 1) j c) := ⟨mono_int hθ (i + 1) j c, rfl⟩
  have m2 : HI c.ν _ (e (i + 2) j c) := ⟨mono_int hθ (i + 2) j c, rfl⟩
  have m3 : HI c.ν _ (e (i + 3) j c) := ⟨mono_int hθ (i + 3) j c, rfl⟩
  have m0 : HI c.ν _ (e i j c) := ⟨mono_int hθ i j c, rfl⟩
  have mt : HI c.ν _ (t i j c) := ⟨T_int hθ i j c, rfl⟩
  have eq : t i j c - (c.β * e (i + 1) j c + c.β ^ 2 / 2 * (e (i + 2) j c - e i j c) +
      c.β ^ 3 / 6 * (e (i + 3) j c - 3 * e (i + 1) j c)) =
      ∫ z, (c.T z.1 - T3 c.β z.1) * (z.1 ^ i * z.2 ^ j) ∂c.ν :=
    ((mt.sub (((m1.mul c.β).add ((m2.sub m0).mul (c.β ^ 2 / 2))).add
      ((m3.sub (m1.mul 3)).mul (c.β ^ 3 / 6)))).congr (fun z => by simp only [T3]; ring) rfl).2.symm
  rw [eq, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg c.β0.le 4)]
  have mT3 : Measurable (T3 c.β) := by unfold T3; fun_prop
  refine (H c (A * c.β ^ 4) _ (by fun_prop) fun z => ?_).2.trans (le_of_eq (by ring))
  rw [abs_mul, pow_add, ← mul_assoc]
  have g1 : (1 + |z.1|) ^ n ≤ gr z ^ n := pow_le_pow_left₀ (by positivity) (by unfold gr; linarith [abs_nonneg z.2]) n
  have A0 : 0 ≤ A * c.β ^ 4 := by
    have := (abs_nonneg _).trans (c.near 0)
    simpa using this
  exact mul_le_mul ((c.near z.1).trans (mul_le_mul_of_nonneg_left g1 A0)) (mono_gr i j z) (abs_nonneg _)
    (mul_nonneg A0 (pow_nonneg (zero_le_one.trans (one_gr z)) n))

/-- The generator of the limit applied to `x^i v^j` has a stationary mean of order `h`. -/
theorem master (hΓ : 0 ≤ Γ) (hM : 1 ≤ M) (hθ : 0 < θ) (i j : ℕ) :
    (fun c : Cfg Γ θ B M A n => i * e (i - 1) (j + 1) c - j * e (i + 1) (j - 1) c - Γ * j * e i j c +
      Γ * (j * (j - 1)) * (e i (j - 2) c + c.κ * t i (j - 2) c)) =O[⊤] fun c => c.h := by
  obtain ⟨C, N, C0, D⟩ := ex_diff (Γ := Γ) (M := M) hΓ (by linarith) i j
  obtain ⟨K, K0, H⟩ := int_bound (Γ := Γ) (B := B) (M := M) (A := A) (n := n) hθ N
  rw [isBigO_top]
  refine ⟨C * K, fun c => ?_⟩
  have mT := c.mT
  have τ0 : ∀ y, 0 ≤ 1 + c.κ * (c.T y - 1) := fun y => by nlinarith [c.T0 y, c.κ0, c.κ1, mul_nonneg c.κ0 (c.T0 y)]
  have τ1 : ∀ y, 1 + c.κ * (c.T y - 1) ≤ M := fun y => by
    have := mul_le_mul_of_nonneg_left (by linarith [c.T1 y] : c.T y - 1 ≤ M - 1) c.κ0
    have := mul_le_of_le_one_left (by linarith : 0 ≤ M - 1) c.κ1
    linarith
  have mm : ∀ j, Measurable fun z : ℝ × ℝ => mom j (z.2 - c.h * (Γ * z.2 + z.1)) (c.h * (2 * Γ * (1 + c.κ * (c.T z.1 - 1)))) :=
    fun j => by
      induction j using Nat.twoStepInduction with
      | zero => simp only [mom]; fun_prop
      | one => simp only [mom]; fun_prop
      | more j ih0 ih1 => simp only [mom]; fun_prop
  let G : ℝ × ℝ → ℝ := fun z => z.1 ^ i * bd Γ j (z, 1 + c.κ * (c.T z.1 - 1)) - cd i (z, 1 + c.κ * (c.T z.1 - 1)) * z.2 ^ j
  have Ge : ∀ z, G z = i * (z.1 ^ (i - 1) * z.2 ^ (j + 1)) - j * (z.1 ^ (i + 1) * z.2 ^ (j - 1)) - Γ * j * (z.1 ^ i * z.2 ^ j) +
      Γ * (j * (j - 1)) * (z.1 ^ i * z.2 ^ (j - 2) + c.κ * ((c.T z.1 - 1) * (z.1 ^ i * z.2 ^ (j - 2)))) := fun z => by
    simp only [G, bd_eq, cd_eq]
    rcases j with _ | j
    · simp; ring
    · simp only [Nat.add_sub_cancel]; push_cast; ring
  have i1 : HI c.ν _ (e (i - 1) (j + 1) c) := ⟨mono_int hθ (i - 1) (j + 1) c, rfl⟩
  have i2 : HI c.ν _ (e (i + 1) (j - 1) c) := ⟨mono_int hθ (i + 1) (j - 1) c, rfl⟩
  have i3 : HI c.ν _ (e i j c) := ⟨mono_int hθ i j c, rfl⟩
  have i4 : HI c.ν _ (e i (j - 2) c) := ⟨mono_int hθ i (j - 2) c, rfl⟩
  have i5 : HI c.ν _ (t i (j - 2) c) := ⟨T_int hθ i (j - 2) c, rfl⟩
  have IG : HI c.ν G (i * e (i - 1) (j + 1) c - j * e (i + 1) (j - 1) c - Γ * j * e i j c +
      Γ * (j * (j - 1)) * (e i (j - 2) c + c.κ * t i (j - 2) c)) :=
    ((((i1.mul i).sub (i2.mul j)).sub (i3.mul (Γ * j))).add
      ((i4.add (i5.mul c.κ)).mul (Γ * (j * (j - 1))))).congr (fun z => (Ge z).symm) rfl
  rw [← IG.2, Real.norm_eq_abs, Real.norm_of_nonneg c.h0.le]
  have pL := (H c C (fun z => z.1 ^ i * mom j (z.2 - c.h * (Γ * z.2 + z.1)) (c.h * (2 * Γ * (1 + c.κ * (c.T z.1 - 1)))))
    ((by fun_prop : Measurable fun z : ℝ × ℝ => z.1 ^ i).mul (mm j))
    fun z => (D z _ (τ0 z.1) (τ1 z.1) c.h c.h0.le c.h1).1).1
  have pR := (H c C (fun z => (z.1 - c.h * z.2) ^ i * z.2 ^ j) (by fun_prop)
    fun z => (D z _ (τ0 z.1) (τ1 z.1) c.h c.h0.le c.h1).2.1).1
  have mG : Measurable G := by
    have : G = fun z => i * (z.1 ^ (i - 1) * z.2 ^ (j + 1)) - j * (z.1 ^ (i + 1) * z.2 ^ (j - 1)) - Γ * j * (z.1 ^ i * z.2 ^ j) +
      Γ * (j * (j - 1)) * (z.1 ^ i * z.2 ^ (j - 2) + c.κ * ((c.T z.1 - 1) * (z.1 ^ i * z.2 ^ (j - 2)))) := funext Ge
    rw [this]; fun_prop
  have key := (H c (C * c.h ^ 2) (fun z => z.1 ^ i * mom j (z.2 - c.h * (Γ * z.2 + z.1)) (c.h * (2 * Γ * (1 +
      c.κ * (c.T z.1 - 1)))) -
    (z.1 - c.h * z.2) ^ i * z.2 ^ j - c.h * G z)
    ((((by fun_prop : Measurable fun z : ℝ × ℝ => z.1 ^ i).mul (mm j)).sub (by fun_prop)).sub (mG.const_mul _))
    fun z => (D z _ (τ0 z.1) (τ1 z.1) c.h c.h0.le c.h1).2.2).2
  have vL : HI c.ν _ (∫ z, (z.1 - c.h * z.2) ^ i * z.2 ^ j ∂c.ν) := ⟨pL, c.stat i j⟩
  have vR : HI c.ν _ (∫ z, (z.1 - c.h * z.2) ^ i * z.2 ^ j ∂c.ν) := ⟨pR, rfl⟩
  rw [((vL.sub vR).sub (IG.mul c.h)).2, sub_self, zero_sub, abs_neg, ← IG.2, abs_mul, abs_of_pos c.h0] at key
  have := c.h0
  rw [show C * c.h ^ 2 * K = c.h * (C * K * c.h) by ring] at key
  exact le_of_mul_le_mul_left key c.h0

end cfg

section hierarchy

variable {Γ θ B M A : ℝ} {n : ℕ}

/-- The error scales `β^k + h` and `κ β^k + h`. -/
noncomputable def D (k : ℕ) (c : Cfg Γ θ B M A n) : ℝ := c.β ^ k + c.h
noncomputable def Dk (k : ℕ) (c : Cfg Γ θ B M A n) : ℝ := c.κ * c.β ^ k + c.h
noncomputable def hh (c : Cfg Γ θ B M A n) : ℝ := c.h

theorem D_pos (k : ℕ) (c : Cfg Γ θ B M A n) : 0 < D k c := add_pos (pow_pos c.β0 k) c.h0
theorem Dk_pos (k : ℕ) (c : Cfg Γ θ B M A n) : 0 < Dk k c :=
  add_pos_of_nonneg_of_pos (mul_nonneg c.κ0 (pow_pos c.β0 k).le) c.h0

theorem of_le {f g : Cfg Γ θ B M A n → ℝ} (h0 : ∀ c, 0 ≤ f c) (h : ∀ c, f c ≤ g c) : f =O[⊤] g := by
  rw [isBigO_top]
  refine ⟨1, fun c => ?_⟩
  rw [Real.norm_of_nonneg (h0 c), Real.norm_of_nonneg ((h0 c).trans (h c)), one_mul]; exact h c

theorem h_D (k : ℕ) : hh =O[⊤] (D k : Cfg Γ θ B M A n → ℝ) :=
  of_le (fun c => c.h0.le) fun c => le_add_of_nonneg_left (pow_pos c.β0 k).le
theorem h_Dk (k : ℕ) : hh =O[⊤] (Dk k : Cfg Γ θ B M A n → ℝ) :=
  of_le (fun c => c.h0.le) fun c => le_add_of_nonneg_left (mul_nonneg c.κ0 (pow_pos c.β0 k).le)
theorem b_D (k : ℕ) : (fun c => c.β ^ k) =O[⊤] (D k : Cfg Γ θ B M A n → ℝ) :=
  of_le (fun c => (pow_pos c.β0 k).le) fun c => le_add_of_nonneg_right c.h0.le
theorem D_mono {j k : ℕ} (hjk : j ≤ k) : (D k) =O[⊤] (D j : Cfg Γ θ B M A n → ℝ) :=
  of_le (fun c => (D_pos k c).le) fun c => by
    have := pow_le_pow_of_le_one c.β0.le c.β1 hjk
    unfold D; linarith
theorem D_one (k : ℕ) : (D k) =O[⊤] (fun _ : Cfg Γ θ B M A n => (1 : ℝ)) := by
  rw [isBigO_top]
  refine ⟨2, fun c => ?_⟩
  rw [Real.norm_of_nonneg (D_pos k c).le]
  have := pow_le_one₀ (n := k) c.β0.le c.β1
  simp; unfold D; linarith [c.h1]

/-- A factor `β^m` raises the order. -/
theorem b_mul {f : Cfg Γ θ B M A n → ℝ} {k : ℕ} (m : ℕ) (hf : f =O[⊤] D k) : (fun c => c.β ^ m * f c) =O[⊤] D (m + k) := by
  refine ((isBigO_refl (fun c : Cfg Γ θ B M A n => c.β ^ m) ⊤).mul hf).trans (of_le (fun c => ?_) fun c => ?_)
  · exact mul_nonneg (pow_pos c.β0 m).le (D_pos k c).le
  · have := mul_le_of_le_one_left c.h0.le (pow_le_one₀ (n := m) c.β0.le c.β1)
    unfold D; rw [mul_add, pow_add]; linarith
theorem b_one {f : Cfg Γ θ B M A n → ℝ} (m : ℕ) (hf : f =O[⊤] fun _ => (1 : ℝ)) : (fun c => c.β ^ m * f c) =O[⊤] D m := by
  have := (isBigO_refl (fun c : Cfg Γ θ B M A n => c.β ^ m) ⊤).mul hf
  simp only [mul_one] at this
  exact this.trans (b_D m)
theorem k_mul {f : Cfg Γ θ B M A n → ℝ} {k : ℕ} (hf : f =O[⊤] D k) : (fun c => c.κ * f c) =O[⊤] Dk k := by
  refine ((isBigO_refl (fun c : Cfg Γ θ B M A n => c.κ) ⊤).mul hf).trans (of_le (fun c => ?_) fun c => ?_)
  · exact mul_nonneg c.κ0 (D_pos k c).le
  · have := mul_le_of_le_one_left c.h0.le c.κ1
    unfold D Dk; rw [mul_add]; linarith
theorem Dk_D (k : ℕ) : (Dk k) =O[⊤] (D k : Cfg Γ θ B M A n → ℝ) :=
  of_le (fun c => (Dk_pos k c).le) fun c => by
    have := mul_le_of_le_one_left (pow_pos c.β0 k).le c.κ1
    unfold D Dk; linarith
theorem k_mul' {f : Cfg Γ θ B M A n → ℝ} {k : ℕ} (hf : f =O[⊤] D k) : (fun c => c.κ * f c) =O[⊤] D k :=
  (k_mul hf).trans (Dk_D k)

theorem b_h {f : Cfg Γ θ B M A n → ℝ} (m : ℕ) (hf : f =O[⊤] hh) : (fun c => c.β ^ m * f c) =O[⊤] hh := by
  refine ((isBigO_refl (fun c : Cfg Γ θ B M A n => c.β ^ m) ⊤).mul hf).trans (of_le (fun c => ?_) fun c => ?_)
  · exact mul_nonneg (pow_pos c.β0 m).le c.h0.le
  · exact mul_le_of_le_one_left c.h0.le (pow_le_one₀ (n := m) c.β0.le c.β1)
theorem k_h {f : Cfg Γ θ B M A n → ℝ} (hf : f =O[⊤] hh) : (fun c => c.κ * f c) =O[⊤] hh := by
  refine ((isBigO_refl (fun c : Cfg Γ θ B M A n => c.κ) ⊤).mul hf).trans (of_le (fun c => ?_) fun c => ?_)
  · exact mul_nonneg c.κ0 c.h0.le
  · exact mul_le_of_le_one_left c.h0.le c.κ1

variable (hΓ : 0 < Γ) (hM : 1 ≤ M) (hθ : 0 < θ)

theorem e_zero (c : Cfg Γ θ B M A n) : e 0 0 c = 1 := by simp [e]

attribute [local irreducible] e t D Dk

include hΓ hM hθ

/-- Moments that are derivatives along the flow vanish in the limit. -/
theorem e01 : e 0 1 =O[⊤] (hh : Cfg Γ θ B M A n → ℝ) := (master hΓ.le hM hθ 1 0).congr_left fun c => by simp
theorem e11 : e 1 1 =O[⊤] (hh : Cfg Γ θ B M A n → ℝ) :=
  ((master hΓ.le hM hθ 2 0).const_mul_left (1 / 2)).congr_left fun c => by simp
theorem e21 : e 2 1 =O[⊤] (hh : Cfg Γ θ B M A n → ℝ) :=
  ((master hΓ.le hM hθ 3 0).const_mul_left (1 / 3)).congr_left fun c => by simp
theorem e31 : e 3 1 =O[⊤] (hh : Cfg Γ θ B M A n → ℝ) :=
  ((master hΓ.le hM hθ 4 0).const_mul_left (1 / 4)).congr_left fun c => by simp
theorem e41 : e 4 1 =O[⊤] (hh : Cfg Γ θ B M A n → ℝ) :=
  ((master hΓ.le hM hθ 5 0).const_mul_left (1 / 5)).congr_left fun c => by simp
theorem e10 : e 1 0 =O[⊤] (hh : Cfg Γ θ B M A n → ℝ) :=
  (((master hΓ.le hM hθ 0 1).add ((e01 hΓ hM hθ).const_mul_left Γ)).const_mul_left (-1)).congr_left fun c => by simp

/-- Degree two. -/
theorem e02 : (fun c : Cfg Γ θ B M A n => e 0 2 c - 1 - c.κ * t 0 0 c) =O[⊤] hh :=
  (((master hΓ.le hM hθ 0 2).add ((e11 hΓ hM hθ).const_mul_left 2)).const_mul_left (-1 / (2 * Γ))).congr_left fun c => by
    simp [e_zero]; field_simp; ring
theorem e20 : (fun c : Cfg Γ θ B M A n => e 2 0 c - 1 - c.κ * t 0 0 c) =O[⊤] hh :=
  ((e02 hΓ hM hθ).sub ((master hΓ.le hM hθ 1 1).add ((e11 hΓ hM hθ).const_mul_left Γ))).congr_left fun c => by
    simp; ring

omit hΓ hM in
/-- The expansion of `t` with every term at its order. -/
theorem t_of {i j k : ℕ} (hk : k ≤ 4) (h1 : (fun c : Cfg Γ θ B M A n => c.β ^ 1 * e (i + 1) j c) =O[⊤] D k)
    (h2 : (fun c : Cfg Γ θ B M A n => c.β ^ 2 * (e (i + 2) j c - e i j c)) =O[⊤] D k)
    (h3 : (fun c : Cfg Γ θ B M A n => c.β ^ 3 * (e (i + 3) j c - 3 * e (i + 1) j c)) =O[⊤] D k) :
    t i j =O[⊤] (D k : Cfg Γ θ B M A n → ℝ) :=
  (((((t_exp hθ i j).trans ((b_D 4).trans (D_mono hk))).add h1).add (h2.const_mul_left (1 / 2))).add
    (h3.const_mul_left (1 / 6))).congr_left fun c => by ring

omit hΓ hM in
theorem t_one (i j : ℕ) : t i j =O[⊤] (D 1 : Cfg Γ θ B M A n → ℝ) :=
  t_of hθ (by norm_num) (b_one 1 (e_bdd hθ _ _))
    ((b_one 2 ((e_bdd hθ _ _).sub (e_bdd hθ _ _))).trans (D_mono (by norm_num)))
    ((b_one 3 ((e_bdd hθ _ _).sub ((e_bdd hθ _ _).const_mul_left 3))).trans (D_mono (by norm_num)))

omit hΓ hM in
theorem t_two (i j : ℕ) (h : e (i + 1) j =O[⊤] (D 1 : Cfg Γ θ B M A n → ℝ)) : t i j =O[⊤] (D 2 : Cfg Γ θ B M A n → ℝ) :=
  t_of hθ (by norm_num) (b_mul 1 h) (b_one 2 ((e_bdd hθ _ _).sub (e_bdd hθ _ _)))
    ((b_one 3 ((e_bdd hθ _ _).sub ((e_bdd hθ _ _).const_mul_left 3))).trans (D_mono (by norm_num)))

/-- Degree three: the elimination. -/
theorem e30_lin : (fun c : Cfg Γ θ B M A n => (1 + 2 * Γ ^ 2) * e 3 0 c - 4 * Γ ^ 2 * (c.κ * t 1 0 c) -
    4 * Γ * (c.κ * t 0 1 c)) =O[⊤] hh :=
  ((((((e10 hΓ hM hθ).const_mul_left (4 * Γ ^ 2)).add ((e01 hΓ hM hθ).const_mul_left (4 * Γ))).add
    ((master hΓ.le hM hθ 1 2).const_mul_left (-2 * Γ))).add ((e21 hΓ hM hθ).const_mul_left (-4 * Γ - (1 + 2 * Γ ^ 2) * Γ))).add
    ((master hΓ.le hM hθ 0 3).const_mul_left (-2 / 3))).add ((master hΓ.le hM hθ 2 1).const_mul_left (-(1 + 2 * Γ ^ 2)))
    |>.congr_left fun c => by norm_num; ring

theorem e30_one : e 3 0 =O[⊤] (D 1 : Cfg Γ θ B M A n → ℝ) :=
  ((((e30_lin hΓ hM hθ).trans (h_D 1)).add ((k_mul' (t_one hθ 1 0)).const_mul_left (4 * Γ ^ 2))).add
    ((k_mul' (t_one hθ 0 1)).const_mul_left (4 * Γ))).const_mul_left (1 / (1 + 2 * Γ ^ 2)) |>.congr_left fun c => by
      field_simp; ring

theorem e12_lin : (fun c : Cfg Γ θ B M A n => e 1 2 c - e 3 0 c / 2) =O[⊤] hh :=
  (((master hΓ.le hM hθ 2 1).add ((e21 hΓ hM hθ).const_mul_left Γ)).const_mul_left (1 / 2)).congr_left fun c => by
    norm_num; ring

theorem e12_one : e 1 2 =O[⊤] (D 1 : Cfg Γ θ B M A n → ℝ) :=
  (((e12_lin hΓ hM hθ).trans (h_D 1)).add ((e30_one hΓ hM hθ).const_mul_left (1 / 2))).congr_left fun c => by ring

theorem e03_one : e 0 3 =O[⊤] (D 1 : Cfg Γ θ B M A n → ℝ) :=
  (((((master hΓ.le hM hθ 1 2).add ((e21 hΓ hM hθ).const_mul_left 2)).add ((e10 hΓ hM hθ).const_mul_left (-2 *
      Γ))).trans (h_D 1)).add
    ((e12_one hΓ hM hθ).const_mul_left (2 * Γ))).add ((k_mul' (t_one hθ 1 0)).const_mul_left (-2 * Γ)) |>.congr_left fun c => by
      norm_num; ring

/-- The mean of the profile, by two rounds of the same estimate. -/
theorem t00 : t 0 0 =O[⊤] (D 4 : Cfg Γ θ B M A n → ℝ) := by
  have a1 : (fun c : Cfg Γ θ B M A n => c.β ^ 1 * e (0 + 1) 0 c) =O[⊤] D 4 := (b_h 1 (e10 hΓ hM hθ)).trans (h_D 4)
  have a3 : (fun c : Cfg Γ θ B M A n => c.β ^ 3 * (e (0 + 3) 0 c - 3 * e (0 + 1) 0 c)) =O[⊤] D 4 :=
    b_mul 3 ((e30_one hΓ hM hθ).sub (((e10 hΓ hM hθ).const_mul_left 3).trans (h_D 1)))
  have s : ∀ k, t 0 0 =O[⊤] (D k : Cfg Γ θ B M A n → ℝ) →
      (fun c : Cfg Γ θ B M A n => c.β ^ 2 * (e (0 + 2) 0 c - e 0 0 c)) =O[⊤] D (2 + k) := fun k hk =>
    b_mul 2 ((((e20 hΓ hM hθ).trans (h_D k)).add (k_mul' hk)).congr_left fun c => by simp [e_zero])
  have r1 : t 0 0 =O[⊤] (D 3 : Cfg Γ θ B M A n → ℝ) :=
    t_of hθ (by norm_num) (a1.trans (D_mono (by norm_num))) (s 1 (t_one hθ 0 0)) (a3.trans (D_mono (by norm_num)))
  exact t_of hθ le_rfl a1 ((s 3 r1).trans (D_mono (by norm_num))) a3

theorem e20_four : (fun c : Cfg Γ θ B M A n => e 2 0 c - 1) =O[⊤] Dk 4 :=
  (((e20 hΓ hM hθ).trans (h_Dk 4)).add (k_mul (t00 hΓ hM hθ))).congr_left fun c => by ring
theorem e02_four : (fun c : Cfg Γ θ B M A n => e 0 2 c - 1) =O[⊤] Dk 4 :=
  (((e02 hΓ hM hθ).trans (h_Dk 4)).add (k_mul (t00 hΓ hM hθ))).congr_left fun c => by ring

theorem t10 : (fun c : Cfg Γ θ B M A n => t 1 0 c - c.β) =O[⊤] D 3 := by
  have a1 : (fun c : Cfg Γ θ B M A n => c.β ^ 1 * (e 2 0 c - 1)) =O[⊤] D 3 :=
    (b_mul 1 ((e20_four hΓ hM hθ).trans (Dk_D 4))).trans (D_mono (by norm_num))
  have a2 : (fun c : Cfg Γ θ B M A n => c.β ^ 2 * (e 3 0 c - e 1 0 c)) =O[⊤] D 3 :=
    b_mul 2 ((e30_one hΓ hM hθ).sub ((e10 hΓ hM hθ).trans (h_D 1)))
  have a3 : (fun c : Cfg Γ θ B M A n => c.β ^ 3 * (e 4 0 c - 3 * e 2 0 c)) =O[⊤] D 3 :=
    b_one 3 ((e_bdd hθ _ _).sub ((e_bdd hθ _ _).const_mul_left 3))
  exact ((((t_exp hθ 1 0).trans ((b_D 4).trans (D_mono (by norm_num)))).add a1).add (a2.const_mul_left (1 / 2))).add
    (a3.const_mul_left (1 / 6)) |>.congr_left fun c => by norm_num; ring

theorem t01 : t 0 1 =O[⊤] (D 4 : Cfg Γ θ B M A n → ℝ) :=
  t_of hθ le_rfl ((b_h 1 (e11 hΓ hM hθ)).trans (h_D 4)) ((b_h 2 ((e21 hΓ hM hθ).sub (e01 hΓ hM hθ))).trans (h_D 4))
    ((b_h 3 ((e31 hΓ hM hθ).sub ((e11 hΓ hM hθ).const_mul_left 3))).trans (h_D 4))

/-- The slope of the skew. -/
noncomputable def sk (Γ : ℝ) : ℝ := 4 * Γ ^ 2 / (2 * Γ ^ 2 + 1)

/-- **The third moment.** -/
theorem e30 : (fun c : Cfg Γ θ B M A n => e 3 0 c - c.κ * (sk Γ * c.β)) =O[⊤] Dk 3 :=
  ((((e30_lin hΓ hM hθ).trans (h_Dk 3)).add ((k_mul (t10 hΓ hM hθ)).const_mul_left (4 * Γ ^ 2))).add
    ((k_mul ((t01 hΓ hM hθ).trans (D_mono (show 3 ≤ 4 by norm_num)))).const_mul_left (4 * Γ))).const_mul_left (1 / (1 +
        2 * Γ ^ 2))
    |>.congr_left fun c => by unfold sk; field_simp; ring

/-- **The skew.** -/
theorem skew : (fun c : Cfg Γ θ B M A n => (e 3 0 c - 3 * e 1 0 c) - c.κ * (sk Γ * c.β)) =O[⊤] Dk 3 :=
  ((e30 hΓ hM hθ).add (((e10 hΓ hM hθ).const_mul_left (-3)).trans (h_Dk 3))).congr_left fun c => by ring

/-- Degree four: the elimination. -/
theorem e40_lin : (fun c : Cfg Γ θ B M A n => (4 + 3 * Γ ^ 2) * (e 4 0 c - 3) - (3 * (4 + 3 * Γ ^ 2) * (c.κ * t 0 0 c) +
    3 * (1 + 3 * Γ ^ 2) * (c.κ * t 2 0 c) + 18 * Γ * (c.κ * t 1 1 c) + 9 * (c.κ * t 0 2 c))) =O[⊤] hh :=
  ((((((((e20 hΓ hM hθ).const_mul_left (3 * (1 + 3 * Γ ^ 2))).add ((e02 hΓ hM hθ).const_mul_left 9)).add
    ((e11 hΓ hM hθ).const_mul_left (18 * Γ))).add ((master hΓ.le hM hθ 1 3).const_mul_left (-3))).add
    ((master hΓ.le hM hθ 2 2).const_mul_left (-(3 * (1 + 3 * Γ ^ 2) / (2 * Γ))))).add
    ((e31 hΓ hM hθ).const_mul_left (-(3 * (1 + 3 * Γ ^ 2) / Γ) - (4 + 3 * Γ ^ 2) * Γ))).add
    ((master hΓ.le hM hθ 0 4).const_mul_left (-(3 / (4 * Γ))))).add
    ((master hΓ.le hM hθ 3 1).const_mul_left (-(4 + 3 * Γ ^ 2)))
    |>.congr_left fun c => by norm_num; field_simp; ring

theorem e40_two : (fun c : Cfg Γ θ B M A n => e 4 0 c - 3) =O[⊤] D 2 :=
  (((((e40_lin hΓ hM hθ).trans (h_D 2)).add
    ((k_mul' ((t00 hΓ hM hθ).trans (D_mono (show 2 ≤ 4 by norm_num)))).const_mul_left (3 * (4 + 3 * Γ ^ 2)))).add
    ((k_mul' (t_two hθ 2 0 (e30_one hΓ hM hθ))).const_mul_left (3 * (1 + 3 * Γ ^ 2)))).add
    ((k_mul' (t_two hθ 1 1 ((e21 hΓ hM hθ).trans (h_D 1)))).const_mul_left (18 * Γ))).add
    ((k_mul' (t_two hθ 0 2 (e12_one hΓ hM hθ))).const_mul_left 9) |>.const_mul_left (1 / (4 + 3 * Γ ^ 2))
    |>.congr_left fun c => by field_simp; ring

/-- The first moment of the profile, one order further. -/
theorem t10_four : (fun c : Cfg Γ θ B M A n => t 1 0 c - c.β - c.β ^ 2 / 2 * e 3 0 c) =O[⊤] D 4 := by
  have a1 : (fun c : Cfg Γ θ B M A n => c.β ^ 1 * (e 2 0 c - 1)) =O[⊤] D 4 :=
    (b_mul 1 ((e20_four hΓ hM hθ).trans (Dk_D 4))).trans (D_mono (by norm_num))
  have a2 : (fun c : Cfg Γ θ B M A n => c.β ^ 2 * e 1 0 c) =O[⊤] D 4 := (b_h 2 (e10 hΓ hM hθ)).trans (h_D 4)
  have a3 : (fun c : Cfg Γ θ B M A n => c.β ^ 3 * ((e 4 0 c - 3) - 3 * (e 2 0 c - 1))) =O[⊤] D 4 :=
    (b_mul 3 ((e40_two hΓ hM hθ).sub ((((e20_four hΓ hM hθ).trans (Dk_D 4)).trans (D_mono
        (by norm_num))).const_mul_left 3))).trans
      (D_mono (by norm_num))
  exact ((((t_exp hθ 1 0).trans (b_D 4)).add a1).sub (a2.const_mul_left (1 / 2))).add
    (a3.const_mul_left (1 / 6)) |>.congr_left fun c => by norm_num; ring

/-- **The skew, with its cubic term.** -/
theorem skew_four : (fun c : Cfg Γ θ B M A n =>
    (e 3 0 c - 3 * e 1 0 c) - (c.κ * (sk Γ * c.β) + c.κ ^ 2 * (sk Γ ^ 2 * c.β ^ 3 / 2))) =O[⊤] Dk 4 := by
  have x : (fun c : Cfg Γ θ B M A n => c.κ * (c.β ^ 2 * (e 3 0 c - c.κ * (sk Γ * c.β)))) =O[⊤] Dk 4 := by
    have := (isBigO_refl (fun c : Cfg Γ θ B M A n => c.κ * c.β ^ 2) ⊤).mul (e30 (B := B) (A := A) (n := n) hΓ hM hθ)
    refine (this.trans (of_le (fun c => ?_) fun c => ?_)).congr_left fun c => by ring
    · exact mul_nonneg (mul_nonneg c.κ0 (sq_nonneg _)) (Dk_pos 3 c).le
    · have b2 : c.β ^ 2 ≤ 1 := pow_le_one₀ c.β0.le c.β1
      have h1 : c.κ * c.β ^ 2 ≤ 1 := by nlinarith [c.κ0, c.κ1, sq_nonneg c.β]
      have h2 := mul_le_of_le_one_left c.h0.le h1
      have b4 := (pow_pos c.β0 4).le
      have h3 : c.κ * c.β * (c.κ * c.β ^ 4) ≤ 1 * (c.κ * c.β ^ 4) :=
        mul_le_mul_of_nonneg_right (by nlinarith [c.κ0, c.κ1, c.β0, c.β1]) (mul_nonneg c.κ0 b4)
      unfold Dk; nlinarith
  exact ((((((e30_lin hΓ hM hθ).trans (h_Dk 4)).add ((k_mul (t10_four hΓ hM hθ)).const_mul_left (4 * Γ ^ 2))).add
    ((k_mul (t01 hΓ hM hθ)).const_mul_left (4 * Γ))).add (x.const_mul_left (2 * Γ ^ 2))).const_mul_left (1 / (1 + 2 * Γ ^ 2))).add
    (((e10 hΓ hM hθ).const_mul_left (-3)).trans (h_Dk 4)) |>.congr_left fun c => by unfold sk; field_simp; ring

theorem e22_two : (fun c : Cfg Γ θ B M A n => e 2 2 c - 1) =O[⊤] D 2 :=
  (((((master hΓ.le hM hθ 3 1).add ((e31 hΓ hM hθ).const_mul_left Γ)).trans (h_D 2)).add (e40_two hΓ hM
      hθ)).const_mul_left (1 / 3))
    |>.congr_left fun c => by norm_num; ring

/-- Degree five: the elimination, for the crude size only. -/
theorem e32_one : e 3 2 =O[⊤] (D 1 : Cfg Γ θ B M A n → ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 15 / 2 + 145 / 3 * Γ ^ 2 + 20 * Γ ^ 4 := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have a := (e30_one (B := B) (A := A) (n := n) hΓ hM hθ).add (k_mul' (t_one hθ 3 0))
  have b := ((e21 (B := B) (A := A) (n := n) hΓ hM hθ).trans (h_D 1)).add (k_mul' (t_one hθ 2 1))
  have d := (e12_one (B := B) (A := A) (n := n) hΓ hM hθ).add (k_mul' (t_one hθ 1 2))
  have f := (e03_one (B := B) (A := A) (n := n) hΓ hM hθ).add (k_mul' (t_one hθ 0 3))
  have r := ((((((master (B := B) (A := A) (n := n) hΓ.le hM hθ 0 5).const_mul_left (-1)).add
    ((master hΓ.le hM hθ 2 3).const_mul_left (-(5 / 2 * (1 + 4 * Γ ^ 2))))).add
    ((master hΓ.le hM hθ 1 4).const_mul_left (-(5 * Γ)))).add
    ((master hΓ.le hM hθ 3 2).const_mul_left (-(Γ * (55 / 2 + 30 * Γ ^ 2) / 3)))).add
    ((e41 hΓ hM hθ).const_mul_left (-(2 * Γ * (55 / 2 + 30 * Γ ^ 2) / 3)))).trans (h_D 1)
  refine ((((r.add (b.const_mul_left (15 * Γ * (1 + 4 * Γ ^ 2)))).add (d.const_mul_left (60 * Γ ^ 2))).add
    (f.const_mul_left (20 * Γ))).add (a.const_mul_left (2 * Γ ^ 2 * (55 / 2 + 30 * Γ ^ 2) / 3))).const_mul_left (1 / k)
    |>.congr_left fun c => ?_
  rw [one_div, inv_mul_eq_iff_eq_mul₀ k0.ne', hk]
  norm_num; ring

theorem e50_one : e 5 0 =O[⊤] (D 1 : Cfg Γ θ B M A n → ℝ) :=
  ((((master hΓ.le hM hθ 4 1).add ((e41 hΓ hM hθ).const_mul_left Γ)).const_mul_left (-1)).trans (h_D 1)).add
    ((e32_one hΓ hM hθ).const_mul_left 4) |>.congr_left fun c => by norm_num

theorem t20 : (fun c : Cfg Γ θ B M A n => t 2 0 c - c.β * e 3 0 c - c.β ^ 2) =O[⊤] D 4 := by
  have a2 : (fun c : Cfg Γ θ B M A n => c.β ^ 2 * ((e 4 0 c - 3) - (e 2 0 c - 1))) =O[⊤] D 4 :=
    b_mul 2 ((e40_two hΓ hM hθ).sub (((e20_four hΓ hM hθ).trans (Dk_D 4)).trans (D_mono (by norm_num))))
  have a3 : (fun c : Cfg Γ θ B M A n => c.β ^ 3 * (e 5 0 c - 3 * e 3 0 c)) =O[⊤] D 4 :=
    b_mul 3 ((e50_one hΓ hM hθ).sub ((e30_one hΓ hM hθ).const_mul_left 3))
  exact (((t_exp hθ 2 0).trans (b_D 4)).add (a2.const_mul_left (1 / 2))).add (a3.const_mul_left (1 / 6))
    |>.congr_left fun c => by norm_num; ring

theorem t02 : (fun c : Cfg Γ θ B M A n => t 0 2 c - c.β * e 3 0 c / 2) =O[⊤] D 4 := by
  have a1 := (b_h 1 (e12_lin (B := B) (A := A) (n := n) hΓ hM hθ)).trans (h_D 4)
  have a2 : (fun c : Cfg Γ θ B M A n => c.β ^ 2 * ((e 2 2 c - 1) - (e 0 2 c - 1))) =O[⊤] D 4 :=
    b_mul 2 ((e22_two hΓ hM hθ).sub (((e02_four hΓ hM hθ).trans (Dk_D 4)).trans (D_mono (by norm_num))))
  have a3 : (fun c : Cfg Γ θ B M A n => c.β ^ 3 * (e 3 2 c - 3 * e 1 2 c)) =O[⊤] D 4 :=
    b_mul 3 ((e32_one hΓ hM hθ).sub ((e12_one hΓ hM hθ).const_mul_left 3))
  exact ((((t_exp hθ 0 2).trans (b_D 4)).add a1).add (a2.const_mul_left (1 / 2))).add (a3.const_mul_left (1 / 6))
    |>.congr_left fun c => by norm_num; ring

theorem t11 : t 1 1 =O[⊤] (D 4 : Cfg Γ θ B M A n → ℝ) :=
  t_of hθ le_rfl ((b_h 1 (e21 hΓ hM hθ)).trans (h_D 4)) ((b_h 2 ((e31 hΓ hM hθ).sub (e11 hΓ hM hθ))).trans (h_D 4))
    ((b_h 3 ((e41 hΓ hM hθ).sub ((e21 hΓ hM hθ).const_mul_left 3))).trans (h_D 4))

/-- The coefficient of the fourth cumulant when the noise friction is a share `κ` of the friction. -/
noncomputable def ku (Γ κ : ℝ) : ℝ :=
  (κ ^ 2 * (sk Γ * (9 * Γ ^ 2 + 15 / 2)) + κ * (3 * (3 * Γ ^ 2 + 1))) / (3 * Γ ^ 2 + 4)

/-- **The fourth cumulant.** -/
theorem kurt : (fun c : Cfg Γ θ B M A n => (e 4 0 c - 6 * e 2 0 c + 3) - ku Γ c.κ * c.β ^ 2) =O[⊤] Dk 4 := by
  have x : (fun c : Cfg Γ θ B M A n => c.κ * (c.β * (e 3 0 c - c.κ * (sk Γ * c.β)))) =O[⊤] Dk 4 := by
    have := (isBigO_refl (fun c : Cfg Γ θ B M A n => c.κ * c.β) ⊤).mul (e30 (B := B) (A := A) (n := n) hΓ hM hθ)
    refine (this.trans (of_le (fun c => ?_) fun c => ?_)).congr_left fun c => by ring
    · exact mul_nonneg (mul_nonneg c.κ0 c.β0.le) (Dk_pos 3 c).le
    · have h1 : c.κ * c.β ≤ 1 := by nlinarith [c.κ0, c.κ1, c.β0, c.β1]
      have h2 := mul_le_of_le_one_left c.h0.le h1
      have h3 : c.κ * (c.κ * c.β ^ 4) ≤ 1 * (c.κ * c.β ^ 4) :=
        mul_le_mul_of_nonneg_right c.κ1 (mul_nonneg c.κ0 (pow_pos c.β0 4).le)
      unfold Dk; nlinarith
  exact ((((((((e40_lin hΓ hM hθ).trans (h_Dk 4)).add ((k_mul (t00 hΓ hM hθ)).const_mul_left (3 * (4 + 3 * Γ ^ 2)))).add
    ((k_mul (t20 hΓ hM hθ)).const_mul_left (3 * (1 + 3 * Γ ^ 2)))).add ((k_mul (t11 hΓ hM hθ)).const_mul_left (18 * Γ))).add
    ((k_mul (t02 hΓ hM hθ)).const_mul_left 9)).add (x.const_mul_left (9 * Γ ^ 2 + 15 / 2))).const_mul_left (1 / (3 *
        Γ ^ 2 + 4))).sub
    ((e20_four hΓ hM hθ).const_mul_left 6) |>.congr_left fun c => by unfold ku; field_simp; ring

end hierarchy

end RTS.ConstFrictionMoments
