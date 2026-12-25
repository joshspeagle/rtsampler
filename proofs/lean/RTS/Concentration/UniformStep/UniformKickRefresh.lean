import RTS.Concentration.UniformStep.KickInvariantVariables
import RTS.Concentration.FixedStep.StationaryExponentialMoments

/-!
# The kick and the refresh with constants that do not depend on the step (`lem:unif-step`(i), (ii), used for `thm:uniform`)

`near_kick`: a component of the direction after the noisy kick has mean `sk + O(s/D)` and centred moments `O((s/D)^j)` with
`s = σ²h²`, uniformly over kicks of bounded size. `near_refresh`: the same for the refresh with `ν²` in place of `s/D`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarKick

open Sampler NoisyStep DstarSmooth DstarNear DstarMoments StepNoise

/-! ### Pointwise expansions -/

theorem sq_of_expand {x l r B : ℝ} (hx : |x| ≤ B) (h : |x - l| ≤ r) : x ^ 2 ≤ l ^ 2 + 2 * B * r := by
  have B0 := (abs_nonneg x).trans hx
  have h1 : x * (x - l) ≤ B * r := by
    calc x * (x - l) ≤ |x| * |x - l| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ B * r := mul_le_mul hx h (abs_nonneg _) B0
  nlinarith [sq_nonneg (x - l)]

theorem near_of_expand' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f L G : Ω → ℝ}
    {a ε C B : ℝ} {M : ℕ → ℝ} (mf : Measurable f) (iG : ∀ j, Integrable (fun ω => G ω ^ j) P)
    (hG : ∀ j, ∫ ω, G ω ^ j ∂P ≤ M j) (iL : Integrable L P) (L0 : ∫ ω, L ω ∂P = 0) (ε0 : 0 ≤ ε) (C0 : 0 ≤ C)
    (B0 : 0 ≤ B) (hB : ∀ ω, |f ω - a| ≤ B) (h1 : ∀ ω, |f ω - a - L ω| ≤ C * ε * G ω)
    (h2 : ∀ ω, L ω ^ 2 ≤ C * ε * G ω) : Near P ε (Kb (C * (1 + 2 * B)) M) f a := by
  have q0 : ∀ ω, 0 ≤ C * ε * G ω := fun ω => (sq_nonneg _).trans (h2 ω)
  refine near_of_expand mf ⟨B + |a|, fun ω => ?_⟩ iG hG iL L0 ε0 (by positivity) (fun ω => (h1 ω).trans ?_) fun ω => ?_
  · have := abs_add_le (f ω - a) a
    rw [sub_add_cancel] at this
    linarith [hB ω]
  · nlinarith [mul_nonneg B0 (q0 ω)]
  · refine (sq_of_expand (hB ω) (h1 ω)).trans ?_
    linarith [h2 ω]

theorem le_sq_of_one_le {x q : ℝ} (h : 1 ≤ q) (hx : x ^ 2 ≤ q) : |x| ≤ q := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem kick_point : ∃ C, 0 ≤ C ∧ ∀ a b₀ w₀ x₀ : ℝ, |a| ≤ 1 → |b₀| ≤ 1 → w₀ ^ 2 ≤ x₀ → x₀ ≤ 4 →
    |a * At w₀ x₀ + b₀ * Bt w₀ x₀| ≤ C ∧ ∃ A₁ A₂ A₃ : ℝ, |A₁| ≤ C ∧ |A₂| ≤ C ∧ |A₃| ≤ C ∧
      ∀ w x δ f : ℝ, w ^ 2 ≤ x → f = a * At w x + (b₀ + δ) * Bt w x → |f| ≤ 1 →
        |f - (a * At w₀ x₀ + b₀ * Bt w₀ x₀) - (A₁ * (w - w₀) + A₂ * (x - x₀) + A₃ * δ)| ≤
          C * ((w - w₀) ^ 2 + (x - x₀) ^ 2 + δ ^ 2) := by
  obtain ⟨C, C1, H⟩ := expand_AB 5
  have C0 : 0 ≤ C := by linarith
  refine ⟨1 + 7 * C + 3 * C ^ 2, by positivity, fun a b₀ w₀ x₀ ha hb hw hx => ?_⟩
  obtain ⟨hA, hB, l, m, l', m', hl, hm, hl', hm', E⟩ := H w₀ x₀ hw (by linarith)
  have two : ∀ y z : ℝ, |y| ≤ C → |z| ≤ C → |a * y + b₀ * z| ≤ 2 * C := fun y z hy hz => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul ha hy (abs_nonneg _) zero_le_one
    have := mul_le_mul hb hz (abs_nonneg _) zero_le_one
    linarith
  have c2 : 0 ≤ C ^ 2 := by positivity
  have f0 := two _ _ hA hB
  refine ⟨f0.trans (by linarith), a * l + b₀ * l', a * m + b₀ * m', Bt w₀ x₀, (two _ _ hl hl').trans (by linarith),
    (two _ _ hm hm').trans (by linarith), hB.trans (by linarith), fun w x δ f hwx hf f1 => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (w - w₀) ^ 2 + (x - x₀) ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hQ]
  rcases le_or_gt x 5 with h5 | h5
  · obtain ⟨e1, e2⟩ := E w x hwx h5
    rw [← hQ] at e1 e2
    have hB' := (H w x hwx h5).2.1
    have b1 : |Bt w x - Bt w₀ x₀| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
    have b2 := sq_of_expand b1 e2
    have b3 : (l' * (w - w₀) + m' * (x - x₀)) ^ 2 ≤ 2 * C ^ 2 * Q := by
      have h1 : l' ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl' 2
      have h2 : m' ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm' 2
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (w - w₀))
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (x - x₀))
      rw [hQ]
      nlinarith [sq_nonneg (l' * (w - w₀) - m' * (x - x₀))]
    have b4 : |δ * (Bt w x - Bt w₀ x₀)| ≤ δ ^ 2 / 2 + 3 * C ^ 2 * Q := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|δ| - |Bt w x - Bt w₀ x₀|), sq_abs δ, sq_abs (Bt w x - Bt w₀ x₀)]
    have b5 : |a * (At w x - At w₀ x₀ - (l * (w - w₀) + m * (x - x₀)))| ≤ C * Q := by
      rw [abs_mul]; have := mul_le_mul ha e1 (abs_nonneg _) zero_le_one; linarith
    have b6 : |b₀ * (Bt w x - Bt w₀ x₀ - (l' * (w - w₀) + m' * (x - x₀)))| ≤ C * Q := by
      rw [abs_mul]; have := mul_le_mul hb e2 (abs_nonneg _) zero_le_one; linarith
    rw [show f - (a * At w₀ x₀ + b₀ * Bt w₀ x₀) - ((a * l + b₀ * l') * (w - w₀) + (a * m + b₀ * m') * (x - x₀) + Bt w₀ x₀ * δ) =
      a * (At w x - At w₀ x₀ - (l * (w - w₀) + m * (x - x₀))) + b₀ * (Bt w x - Bt w₀ x₀ - (l' * (w - w₀) + m' * (x - x₀))) +
        δ * (Bt w x - Bt w₀ x₀) by rw [hf]; ring]
    refine (abs_add_three _ _ _).trans ?_
    have p1 := mul_nonneg C0 Q0
    have p2 := mul_nonneg C0 (sq_nonneg δ)
    have p3 := mul_nonneg c2 (sq_nonneg δ)
    nlinarith [sq_nonneg δ]
  · have hq : 1 ≤ Q + δ ^ 2 := by rw [hQ]; nlinarith [sq_nonneg (w - w₀), sq_nonneg δ]
    have d1 := le_sq_of_one_le hq (by rw [hQ]; nlinarith [sq_nonneg (x - x₀), sq_nonneg δ] : (w - w₀) ^ 2 ≤ Q + δ ^ 2)
    have d2 := le_sq_of_one_le hq (by rw [hQ]; nlinarith [sq_nonneg (w - w₀), sq_nonneg δ] : (x - x₀) ^ 2 ≤ Q + δ ^ 2)
    have d3 := le_sq_of_one_le hq (by linarith : δ ^ 2 ≤ Q + δ ^ 2)
    have m1 : |(a * l + b₀ * l') * (w - w₀)| ≤ 2 * C * (Q + δ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul (two _ _ hl hl') d1 (abs_nonneg _) (by linarith)
    have m2 : |(a * m + b₀ * m') * (x - x₀)| ≤ 2 * C * (Q + δ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul (two _ _ hm hm') d2 (abs_nonneg _) (by linarith)
    have m3 : |Bt w₀ x₀ * δ| ≤ C * (Q + δ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hB d3 (abs_nonneg _) C0
    have t1 := abs_add_three ((a * l + b₀ * l') * (w - w₀)) ((a * m + b₀ * m') * (x - x₀)) (Bt w₀ x₀ * δ)
    have t2 := abs_sub (f - (a * At w₀ x₀ + b₀ * Bt w₀ x₀))
      ((a * l + b₀ * l') * (w - w₀) + (a * m + b₀ * m') * (x - x₀) + Bt w₀ x₀ * δ)
    have t3 := abs_sub f (a * At w₀ x₀ + b₀ * Bt w₀ x₀)
    have p1 := mul_le_mul_of_nonneg_left hq C0
    have p2 := mul_nonneg c2 (zero_le_one.trans hq)
    linarith

noncomputable def CP : ℝ := kick_point.choose
theorem CP_nonneg : 0 ≤ CP := kick_point.choose_spec.1

/-- The skeleton of `⟨v, direction after the kick⟩`: the noise replaced by its mean and `|noise|²` by its mean. -/
noncomputable def skel (l s a b p r : ℝ) : ℝ :=
  a * At (-(l * p)) (l ^ 2 * r + s) + (-(l * b)) * Bt (-(l * p)) (l ^ 2 * r + s)

noncomputable def CK : ℝ := 18 * (CP + 3 * CP ^ 2) * (1 + 2 * (1 + CP))
theorem CK_nonneg : 0 ≤ CK := by have := CP_nonneg; unfold CK; positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_dir_le {v : E} (hv : ‖v‖ ≤ 1) (u : Dir E) : |⟪v, (u : E)⟫| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [unit_dir, mul_one]; exact hv

theorem measurable_inner_dir {f : E → Dir E} (hf : Measurable f) (v : E) : Measurable fun ζ => ⟪v, (f ζ : E)⟫ :=
  (measurable_subtypeVal.comp hf).const_inner

theorem measurable_kick {g : E → E} (hg : Measurable g) (u : Dir E) : Measurable fun ζ => KK (g ζ) u := by
  have c : ∀ f : E × Dir E → Dir E, Measurable f → Measurable fun ζ => f (g ζ, u) :=
    fun f hf => hf.comp (hg.prodMk measurable_const)
  exact c (fun q => KK q.1 q.2) measurable_KK

theorem measurable_ref {g : E → E} (hg : Measurable g) (u : Dir E) : Measurable fun ζ => nrm u (g ζ) := by
  have c : ∀ f : Dir E × E → Dir E, Measurable f → Measurable fun ζ => f (u, g ζ) :=
    fun f hf => hf.comp (measurable_const.prodMk hg)
  exact c (fun q => nrm q.1 q.2) StepMoments.measurable_nrm

set_option maxHeartbeats 1000000 in
theorem near_kick {h σ d κ : ℝ} (h0 : 0 < h) (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E)
    (h16 : 16 ≤ Module.finrank ℝ E) (k1 : 1 ≤ κ) (k2 : κ ≤ 3 / 2) (hs : σ ^ 2 * h ^ 2 ≤ 1) {Y v : E} (u : Dir E)
    (hv : ‖v‖ ≤ 1) (hY : κ * h * ‖Y‖ ≤ 1) :
    Near (stdGaussian E) (σ ^ 2 * h ^ 2 / d ^ 2) (Kb CK MG)
      (fun ζ => ⟪v, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫)
      (skel (κ * h) (κ ^ 2 * (σ ^ 2 * h ^ 2)) ⟪v, (u : E)⟫ ⟪v, Y⟫ ⟪(u : E), Y⟫ (‖Y‖ ^ 2)) := by
  obtain ⟨l, hl⟩ : ∃ l, l = κ * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = l * (σ / d) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have s0 : 0 ≤ σ ^ 2 * h ^ 2 := by positivity
  have k3 : κ ^ 2 ≤ 9 / 4 := by nlinarith
  have hu := unit_dir u
  rw [← hl] at hY ⊢
  have cs : c ^ 2 * d ^ 2 = κ ^ 2 * (σ ^ 2 * h ^ 2) := by rw [hc, hl]; field_simp
  have cs' : c ^ 2 ≤ 9 / 4 * (σ ^ 2 * h ^ 2 / d ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), cs]; exact mul_le_mul_of_nonneg_right k3 s0
  have iu : |⟪(u : E), Y⟫| ≤ ‖Y‖ := by simpa [hu] using abs_real_inner_le_norm (u : E) Y
  have iv : |⟪v, Y⟫| ≤ ‖Y‖ := (abs_real_inner_le_norm v Y).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have iu2 : ⟪(u : E), Y⟫ ^ 2 ≤ ‖Y‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) iu 2
  have ha := inner_dir_le hv u
  have hb : |-(l * ⟪v, Y⟫)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_pos l0]; exact (mul_le_mul_of_nonneg_left iv l0.le).trans hY
  have hw : (-(l * ⟪(u : E), Y⟫)) ^ 2 ≤ l ^ 2 * ‖Y‖ ^ 2 + κ ^ 2 * (σ ^ 2 * h ^ 2) := by
    have := mul_le_mul_of_nonneg_left iu2 (sq_nonneg l)
    have : 0 ≤ κ ^ 2 * (σ ^ 2 * h ^ 2) := by positivity
    nlinarith
  have hx : l ^ 2 * ‖Y‖ ^ 2 + κ ^ 2 * (σ ^ 2 * h ^ 2) ≤ 4 := by
    have h1 : (l * ‖Y‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hY
    have h2 : κ ^ 2 * (σ ^ 2 * h ^ 2) ≤ 9 / 4 * 1 := mul_le_mul k3 hs s0 (by norm_num)
    rw [mul_pow] at h1; linarith
  obtain ⟨g0, A₁, A₂, A₃, a1, a2, a3, H⟩ := kick_point.choose_spec.2 _ _ _ _ ha hb hw hx
  change _ ≤ CP at a1 a2 a3 g0
  have C0 := CP_nonneg
  have nW : ‖l • Y‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg l0.le]; exact hY
  have G := GG_mom hd.le hD h16 hu.le hv nW
  have eW : ∀ ζ : E, l • (-Y + (σ / d) • ζ) = -(l • Y) + c • ζ := fun ζ => by rw [hc, smul_add, smul_neg, smul_smul]
  have w1 : ∀ v' ζ : E, ⟪v', l • (-Y + (σ / d) • ζ)⟫ = -(l * ⟪v', Y⟫) + c * ⟪v', ζ⟫ := fun v' ζ => by
    rw [eW, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right]
  have x1 : ∀ ζ : E, ‖l • (-Y + (σ / d) • ζ)‖ ^ 2 = l ^ 2 * ‖Y‖ ^ 2 + κ ^ 2 * (σ ^ 2 * h ^ 2) +
      (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) := fun ζ => by
    rw [eW, norm_add_sq_real, norm_neg, norm_smul, norm_smul, inner_neg_left, inner_smul_right, mul_pow, mul_pow,
      norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, ← cs]; ring
  obtain ⟨m1, z1⟩ := mean_inner (E := E) (u : E)
  obtain ⟨m2, z2⟩ := mean_inner (l • Y)
  obtain ⟨m3, z3⟩ := mean_inner v
  obtain ⟨m4, z4⟩ := mean_sq hD h16
  have j1 : Integrable (fun ζ : E => A₁ * (c * ⟪(u : E), ζ⟫)) (stdGaussian E) := (m1.const_mul c).const_mul A₁
  have j2' : Integrable (fun ζ : E => -(2 * c) * ⟪l • Y, ζ⟫) (stdGaussian E) := m2.const_mul _
  have j2'' : Integrable (fun ζ : E => c ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) (stdGaussian E) := m4.const_mul _
  have j2 : Integrable (fun ζ : E => A₂ * (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (‖ζ‖ ^ 2 - d ^ 2))) (stdGaussian E) :=
    (j2'.add j2'').const_mul A₂
  have j3 : Integrable (fun ζ : E => A₃ * (c * ⟪v, ζ⟫)) (stdGaussian E) := (m3.const_mul c).const_mul A₃
  have j12 : Integrable (fun ζ : E => A₁ * (c * ⟪(u : E), ζ⟫) + A₂ * (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)))
    (stdGaussian E) := j1.add j2
  have mg : Measurable fun ζ : E => l • (-Y + (σ / d) • ζ) := by fun_prop
  have mf : Measurable fun ζ : E => ⟪v, (KK (l • (-Y + (σ / d) • ζ)) u : E)⟫ := measurable_inner_dir (measurable_kick mg u) v
  have hGe : ∀ ζ, (c * ⟪(u : E), ζ⟫) ^ 2 + (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) ^ 2 + (c * ⟪v, ζ⟫) ^ 2 ≤
      18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) ζ := fun ζ => by
    have e : ‖ζ‖ ^ 2 - d ^ 2 = d * Yn d ζ := by unfold Yn; field_simp
    have h1 : (c ^ 2 * (d * Yn d ζ)) ^ 2 ≤ c ^ 2 * (9 / 4 * Yn d ζ ^ 2) := by
      have : (c ^ 2 * (d * Yn d ζ)) ^ 2 = c ^ 2 * ((c ^ 2 * d ^ 2) * Yn d ζ ^ 2) := by ring
      rw [this, cs]
      have h2 : κ ^ 2 * (σ ^ 2 * h ^ 2) ≤ 9 / 4 := by
        have := mul_le_mul k3 hs s0 (by norm_num : (0 : ℝ) ≤ 9 / 4); linarith
      gcongr
    have h2 : (c * ⟪(u : E), ζ⟫) ^ 2 + (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (d * Yn d ζ)) ^ 2 + (c * ⟪v, ζ⟫) ^ 2 ≤
        8 * c ^ 2 * GG d (u : E) v (l • Y) ζ := by
      unfold GG
      have k1 := sq_nonneg (-(2 * c) * ⟪l • Y, ζ⟫ - c ^ 2 * (d * Yn d ζ))
      have k2 := mul_nonneg (sq_nonneg c) (sq_nonneg (Yn d ζ))
      have k3 := mul_nonneg (sq_nonneg c) (sq_nonneg ⟪(u : E), ζ⟫)
      have k4 := mul_nonneg (sq_nonneg c) (sq_nonneg ⟪v, ζ⟫)
      nlinarith
    rw [e]
    refine h2.trans ?_
    have g0 := GG_nonneg d (u : E) v (l • Y) ζ
    have := mul_le_mul_of_nonneg_right cs' g0
    linarith
  have ε0 : 0 ≤ σ ^ 2 * h ^ 2 / d ^ 2 := by positivity
  refine near_of_expand' (L := fun ζ => A₁ * (c * ⟪(u : E), ζ⟫) + A₂ * (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) +
      A₃ * (c * ⟪v, ζ⟫)) (G := GG d (u : E) v (l • Y)) (C := 18 * (CP + 3 * CP ^ 2)) (B := 1 + CP) mf (fun j => (G j).1)
      (fun j => (G j).2) (j12.add j3) ?_ ε0 (by positivity) (by positivity) (fun ζ => ?_) (fun ζ => ?_) fun ζ => ?_
  · rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add j2' j2'', integral_const_mul, integral_const_mul, z1, z2, z3, z4]
    ring
  · exact (abs_sub _ _).trans (add_le_add (inner_dir_le hv _) g0)
  · have q1 := hGe ζ
    have q2 := w1 (u : E) ζ
    have q3 := w1 v ζ
    have q4 := x1 ζ
    obtain ⟨W, hW⟩ : ∃ W, W = l • (-Y + (σ / d) • ζ) := ⟨_, rfl⟩
    rw [← hW] at q2 q3 q4 ⊢
    have h1 : ⟪(u : E), W⟫ ^ 2 ≤ ‖W‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (u : E) W
      rw [hu, one_mul] at h1
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2 := inner_KK v W u
    rw [q3] at h2
    have key := H ⟪(u : E), W⟫ (‖W‖ ^ 2) (c * ⟪v, ζ⟫) ⟪v, (KK W u : E)⟫ h1 h2 (inner_dir_le hv _)
    rw [q2, q4, add_sub_cancel_left, add_sub_cancel_left] at key
    refine key.trans ?_
    calc CP * _ ≤ CP * (18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) ζ) := mul_le_mul_of_nonneg_left (hGe ζ) C0
      _ ≤ _ := by
        have g0 := GG_nonneg d (u : E) v (l • Y) ζ
        have : 0 ≤ 3 * CP ^ 2 * (18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) ζ) := by positivity
        linarith
  · have q : ∀ x y z : ℝ, (A₁ * x + A₂ * y + A₃ * z) ^ 2 ≤ 3 * CP ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
      have h1 : A₁ ^ 2 ≤ CP ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
      have h2 : A₂ ^ 2 ≤ CP ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
      have h3 : A₃ ^ 2 ≤ CP ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a3 2
      have k1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
      have k2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
      have k3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg z)
      nlinarith [sq_nonneg (A₁ * x - A₂ * y), sq_nonneg (A₁ * x - A₃ * z), sq_nonneg (A₂ * y - A₃ * z)]
    refine (q _ _ _).trans ?_
    calc 3 * CP ^ 2 * _ ≤ 3 * CP ^ 2 * (18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) ζ) :=
          mul_le_mul_of_nonneg_left (hGe ζ) (by positivity)
      _ ≤ _ := by
        have g0 := GG_nonneg d (u : E) v (l • Y) ζ
        have : 0 ≤ CP * (18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) ζ) := by positivity
        linarith

/-! ### The refresh -/

theorem refresh_point {a T : ℝ} (ha : |a| ≤ 1) (hT : 0 ≤ T) {η δ f : ℝ} (hf : |f| ≤ 1)
    (h : 0 < 1 + T + η → f = (a + δ) / √(1 + T + η)) :
    |f - a / √(1 + T) - (-(a / (2 * √(1 + T) ^ 3)) * η + 1 / √(1 + T) * δ)| ≤ 6 * (η ^ 2 + δ ^ 2) := by
  obtain ⟨s₀, hs0⟩ : ∃ s₀, s₀ = √(1 + T) := ⟨_, rfl⟩
  have s1 : 1 ≤ s₀ := by rw [hs0]; exact one_le_sqrt.mpr (by linarith)
  have s2 : s₀ ^ 2 = 1 + T := by rw [hs0]; exact sq_sqrt (by linarith)
  have p0 : 0 < s₀ := by linarith
  rw [← hs0]
  have c1 : |a / (2 * s₀ ^ 3)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s₀ ^ 3), div_le_iff₀ (by positivity)]
    have : 1 ≤ s₀ ^ 3 := one_le_pow₀ s1
    linarith
  rcases lt_or_ge (1 + T + η) (1 / 4) with hy | hy
  · have e1 : 3 / 4 ≤ |η| := by rw [abs_of_neg (by linarith)]; linarith
    have e2 : 9 / 16 ≤ η ^ 2 := by rw [← sq_abs]; nlinarith
    have e3 : |η| ≤ 4 / 3 * η ^ 2 := by nlinarith [sq_abs η]
    have t1 : |a / s₀| ≤ 1 := by rw [abs_div, abs_of_pos p0, div_le_one p0]; linarith
    have t2 : |-(a / (2 * s₀ ^ 3)) * η| ≤ 1 / 2 * |η| := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right c1 (abs_nonneg _)
    have t3 : |1 / s₀ * δ| ≤ |δ| := by
      rw [abs_mul]; refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_of_pos (by positivity), div_le_one p0]; exact s1
    have t4 := abs_sub (f - a / s₀) (-(a / (2 * s₀ ^ 3)) * η + 1 / s₀ * δ)
    have t5 := abs_sub f (a / s₀)
    have t6 := abs_add_le (-(a / (2 * s₀ ^ 3)) * η) (1 / s₀ * δ)
    nlinarith [sq_nonneg (|δ| - 1), sq_abs δ]
  · obtain ⟨s, hs⟩ : ∃ s, s = √(1 + T + η) := ⟨_, rfl⟩
    have r1 : 1 / 2 ≤ s := by rw [hs]; exact le_sqrt_of_sq_le (by linarith)
    have r2 : s ^ 2 = 1 + T + η := by rw [hs]; exact sq_sqrt (by linarith)
    have q0 : 0 < s := by linarith
    have hη : η = (s - s₀) * (s + s₀) := by linear_combination s2 - r2
    rw [h (by linarith), ← hs]
    have e1 : 1 / s - 1 / s₀ = -(η / (s * s₀ * (s + s₀))) := by rw [hη]; field_simp; ring
    have e2 : 1 / s - 1 / s₀ + 1 / (2 * s₀ ^ 3) * η = η ^ 2 * ((2 * s₀ + s) / (2 * s₀ ^ 3 * s * (s + s₀) ^ 2)) := by
      rw [hη]; field_simp; ring
    have b1 : |1 / s - 1 / s₀| ≤ 2 * |η| := by
      rw [e1, abs_neg, abs_div, abs_of_pos (by positivity : 0 < s * s₀ * (s + s₀)), div_le_iff₀ (by positivity)]
      have : 1 / 2 ≤ s * s₀ * (s + s₀) := by
        have h1 : 1 / 2 ≤ s * s₀ := by nlinarith
        nlinarith
      nlinarith [abs_nonneg η]
    have b2 : (2 * s₀ + s) / (2 * s₀ ^ 3 * s * (s + s₀) ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 1 ≤ s₀ ^ 3 := one_le_pow₀ s1
      have h4 : 1 ≤ 2 * s₀ ^ 3 * s := by nlinarith
      have h5 : 2 * s₀ + s ≤ 2 * (s + s₀) ^ 2 := by nlinarith
      have h6 : 0 ≤ (s + s₀) ^ 2 := by positivity
      nlinarith
    have b3 : |a * (1 / s - 1 / s₀ + 1 / (2 * s₀ ^ 3) * η)| ≤ 2 * η ^ 2 := by
      have h7 := mul_le_mul_of_nonneg_left b2 (sq_nonneg η)
      have h8 : 0 ≤ η ^ 2 * ((2 * s₀ + s) / (2 * s₀ ^ 3 * s * (s + s₀) ^ 2)) := by positivity
      rw [abs_mul, e2, abs_of_nonneg h8]
      exact (mul_le_of_le_one_left h8 ha).trans (h7.trans (by linarith))
    have b4 : |δ * (1 / s - 1 / s₀)| ≤ δ ^ 2 + η ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left b1 (abs_nonneg δ)
      nlinarith [sq_nonneg (|δ| - |η|), sq_abs δ, sq_abs η]
    rw [show (a + δ) / s - a / s₀ - (-(a / (2 * s₀ ^ 3)) * η + 1 / s₀ * δ) =
      a * (1 / s - 1 / s₀ + 1 / (2 * s₀ ^ 3) * η) + δ * (1 / s - 1 / s₀) by ring]
    refine (abs_add_le _ _).trans ?_
    nlinarith [sq_nonneg η, sq_nonneg δ]

noncomputable def CR : ℝ := 48 * (1 + 2 * 2)

theorem near_refresh {d ν : ℝ} (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E)
    (hT : ν ^ 2 * d ^ 2 ≤ 1) {v : E} (hv : ‖v‖ ≤ 1) (e : Dir E) :
    Near (stdGaussian E) (ν ^ 2) (Kb CR MG) (fun ζ => ⟪v, (nrm e ((e : E) + ν • ζ) : E)⟫)
      (⟪v, (e : E)⟫ / √(1 + ν ^ 2 * d ^ 2)) := by
  have he := unit_dir e
  have ha := inner_dir_le hv e
  have T0 : 0 ≤ ν ^ 2 * d ^ 2 := by positivity
  obtain ⟨a, haa⟩ : ∃ a, a = ⟪v, (e : E)⟫ := ⟨_, rfl⟩
  obtain ⟨s₀, hs0⟩ : ∃ s₀, s₀ = √(1 + ν ^ 2 * d ^ 2) := ⟨_, rfl⟩
  have s1 : 1 ≤ s₀ := by rw [hs0]; exact one_le_sqrt.mpr (by linarith)
  have p0 : 0 < s₀ := by linarith
  have G := GG_mom hd.le hD h16 he.le hv (by simp : ‖(0 : E)‖ ≤ 1)
  obtain ⟨m1, z1⟩ := mean_inner (E := E) (e : E)
  obtain ⟨m3, z3⟩ := mean_inner v
  obtain ⟨m4, z4⟩ := mean_sq hD h16
  have j1' : Integrable (fun ζ : E => 2 * ν * ⟪(e : E), ζ⟫) (stdGaussian E) := m1.const_mul _
  have j1'' : Integrable (fun ζ : E => ν ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) (stdGaussian E) := m4.const_mul _
  have j1 : Integrable (fun ζ : E => -(a / (2 * s₀ ^ 3)) * (2 * ν * ⟪(e : E), ζ⟫ + ν ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)))
    (stdGaussian E) := (j1'.add j1'').const_mul _
  have j3 : Integrable (fun ζ : E => 1 / s₀ * (ν * ⟪v, ζ⟫)) (stdGaussian E) := (m3.const_mul ν).const_mul _
  have nx : ∀ ζ : E, ‖(e : E) + ν • ζ‖ ^ 2 = 1 + ν ^ 2 * d ^ 2 + (2 * ν * ⟪(e : E), ζ⟫ + ν ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) := fun ζ => by
    rw [norm_add_sq_real, he, norm_smul, inner_smul_right, mul_pow, norm_eq_abs, sq_abs]; ring
  have mg : Measurable fun ζ : E => (e : E) + ν • ζ := by fun_prop
  have mf : Measurable fun ζ : E => ⟪v, (nrm e ((e : E) + ν • ζ) : E)⟫ := measurable_inner_dir (measurable_ref mg e) v
  have hGe : ∀ ζ, (2 * ν * ⟪(e : E), ζ⟫ + ν ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) ^ 2 + (ν * ⟪v, ζ⟫) ^ 2 ≤
      8 * ν ^ 2 * GG d (e : E) v 0 ζ := fun ζ => by
    have e' : ‖ζ‖ ^ 2 - d ^ 2 = d * Yn d ζ := by unfold Yn; field_simp
    have h1 : (ν ^ 2 * (d * Yn d ζ)) ^ 2 ≤ ν ^ 2 * Yn d ζ ^ 2 := by
      have : (ν ^ 2 * (d * Yn d ζ)) ^ 2 = ν ^ 2 * ((ν ^ 2 * d ^ 2) * Yn d ζ ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hT) (sq_nonneg _)
    rw [e']
    unfold GG
    have k1 := sq_nonneg (2 * ν * ⟪(e : E), ζ⟫ - ν ^ 2 * (d * Yn d ζ))
    have k2 := mul_nonneg (sq_nonneg ν) (sq_nonneg (Yn d ζ))
    have k3 := mul_nonneg (sq_nonneg ν) (sq_nonneg ⟪(e : E), ζ⟫)
    have k4 := mul_nonneg (sq_nonneg ν) (sq_nonneg ⟪v, ζ⟫)
    have k5 := mul_nonneg (sq_nonneg ν) (sq_nonneg ⟪(0 : E), ζ⟫)
    nlinarith
  rw [← haa, ← hs0]
  have t1 : |a / s₀| ≤ 1 := by rw [abs_div, abs_of_pos p0, div_le_one p0, haa]; linarith
  refine near_of_expand' (L := fun ζ => -(a / (2 * s₀ ^ 3)) * (2 * ν * ⟪(e : E), ζ⟫ + ν ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) +
      1 / s₀ * (ν * ⟪v, ζ⟫)) (G := GG d (e : E) v 0) (C := 48) (B := 2) mf (fun j => (G j).1)
      (fun j => (G j).2) (j1.add j3) ?_ (sq_nonneg _) (by norm_num) (by norm_num) (fun ζ => ?_) (fun ζ => ?_) fun ζ => ?_
  · rw [integral_add j1 j3, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_add j1' j1'', integral_const_mul, integral_const_mul, z1, z3, z4]
    ring
  · exact (abs_sub _ _).trans (by have := inner_dir_le hv (nrm e ((e : E) + ν • ζ)); linarith)
  · have key := refresh_point (a := a) (by rw [haa]; exact ha) T0 (η := 2 * ν * ⟪(e : E), ζ⟫ + ν ^ 2 * (‖ζ‖ ^ 2 - d ^ 2))
      (δ := ν * ⟪v, ζ⟫) (inner_dir_le hv (nrm e ((e : E) + ν • ζ))) (fun hy => by
        rw [← nx] at hy ⊢
        have n0 : (e : E) + ν • ζ ≠ 0 := fun h => by rw [h, norm_zero] at hy; norm_num at hy
        rw [nrm_coe n0, sqrt_sq (norm_nonneg _), inner_smul_right, inner_add_right, inner_smul_right, haa]
        rw [div_eq_inv_mul])
    rw [← hs0] at key
    refine key.trans ?_
    have := hGe ζ
    linarith
  · have c1 : (a / (2 * s₀ ^ 3)) ^ 2 ≤ 1 := by
      have : |a / (2 * s₀ ^ 3)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s₀ ^ 3), div_le_iff₀ (by positivity)]
        have : 1 ≤ s₀ ^ 3 := one_le_pow₀ s1
        rw [haa]; linarith
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    have c2 : (1 / s₀) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one p0).mpr s1)
    have q : ∀ x y : ℝ, (-(a / (2 * s₀ ^ 3)) * x + 1 / s₀ * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by
      have k1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg x)
      have k2 := mul_le_mul_of_nonneg_right c2 (sq_nonneg y)
      nlinarith [sq_nonneg (-(a / (2 * s₀ ^ 3)) * x - 1 / s₀ * y)]
    refine (q _ _).trans ?_
    have g0 := GG_nonneg d (e : E) v 0 ζ
    have := hGe ζ
    have : 0 ≤ ν ^ 2 * GG d (e : E) v 0 ζ := by positivity
    linarith

end RTS.DstarKick
