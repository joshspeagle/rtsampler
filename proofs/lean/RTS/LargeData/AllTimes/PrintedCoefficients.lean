import RTS.LargeData.AllTimes.LangevinReferenceOnePath
import RTS.LargeData.AllTimes.OneStepNearReference
/-!
# Strong noise with the printed coefficients of the Lyapunov function

Paper on constant speed, Online Appendix 1, `lem:s-drift-strong`, `lem:s-contraction` and `lem:s-two-copies`. The coefficients of the Lyapunov
function are the printed ones, `eq:s-coefficients`,

  `κ₁ = min{γ/10, m γ³/(75 M²)}`, `κ₂ = κ₁ m γ/(6 M)`, `β = (M + m)/2 + κ₁ γ`,

and one level `δ` serves for the drift and for the step. `LngStep.one_step` and `LngForm.exists_coef` say only that such coefficients exist.

* `coef`: the five inequalities between the coefficients follow from the friction `γ ≥ thrL m M = 3 √M max{(M/m - 1)^{1/3}, M/m - 1}`.
* `Drift`: the statement of the drift lemma. The vectors `X`, `Z`, `S`, `S̃` are divided by `√D`. `LngDrift.drift` is the derivative `𝒟` of the
  Lyapunov function `LngDefs.lyap`, and `LngDefs.err` is the disturbance `ℰ`.
* `drift_and_step`: the drift lemma and the inequality for one step, `E φ₁^q ≤ (1 - c h) φ^q + C_q h ℰ^q 𝒜^{40 q}` with `𝒜 = LngDefs.siz`.
* `two_copies`: two copies of the comparison chain with the same normal vector and the coefficients `β` and `κ₁`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.PrintedCoefficients
open Sampler NearFlow GelScore GelRef GelRay GelPrRay LngDefs LngForm LngDrift LngInc LngKick LngStp LngNoise LngUnit LngStep LngTwo
open ConstFrictionMoments (HI)

/-! ### The coefficients -/

/-- `κ₁ = min{γ/10, m γ³/(75 M²)}`. -/
noncomputable def ka (m M γ : ℝ) : ℝ := min (γ / 10) (m * γ ^ 3 / (75 * M ^ 2))

/-- `κ₂ = κ₁ m γ/(6 M)`. -/
noncomputable def kb (m M γ : ℝ) : ℝ := ka m M γ * m * γ / (6 * M)

/-- `β = (M + m)/2 + κ₁ γ`. -/
noncomputable def be (m M γ : ℝ) : ℝ := (M + m) / 2 + ka m M γ * γ

variable {m M γ : ℝ}

/-- **The printed coefficients satisfy the five inequalities** if the friction is at least `thrL m M`. -/
theorem coef (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : thrL m M ≤ γ) : Coef m M γ (ka m M γ) (kb m M γ) := by
  have M0 : 0 < M := by linarith
  obtain ⟨f2, f4, f6⟩ := thr_facts m0 mM hγ
  obtain ⟨t, ht⟩ : ∃ t, t = M / m - 1 := ⟨_, rfl⟩
  have d : (M - m) / 2 = m * t / 2 := by rw [ht]; field_simp
  rw [← ht] at f2 f4 f6
  have mM2 : m * (m * t ^ 2) ≤ m * (M * t ^ 2) := by gcongr
  rw [kb]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ka m M γ := ⟨_, rfl⟩
  rw [← hε]
  have e1 : ε ≤ γ / 10 := by rw [hε]; exact min_le_left _ _
  have e2 : ε ≤ m * γ ^ 3 / (75 * M ^ 2) := by rw [hε]; exact min_le_right _ _
  have e0 : 0 < ε := by rw [hε]; exact lt_min (by positivity) (by positivity)
  have g4 : 81 * (M * t ^ 2) ≤ γ ^ 4 / M := by rw [le_div_iff₀ M0]; linarith
  have g42 : 81 * t ^ 2 ≤ γ ^ 4 / M ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have g63 : 729 * t ^ 2 ≤ γ ^ 6 / M ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
  have q0 : 0 ≤ m * (m * t ^ 2) := by positivity
  have T : 1 / 4 * (m * (m * t ^ 2)) ≤ 2 / 5 * (γ * (ε * m)) ∧ 1 / 4 * (m * (m * t ^ 2)) ≤ 1 / 30 * (ε * m * (γ ^ 3 / M)) := by
    rw [ka] at hε
    rcases min_choice (γ / 10) (m * γ ^ 3 / (75 * M ^ 2)) with h | h
    · rw [← hε] at h
      rw [h]
      constructor
      · have := mul_le_mul_of_nonneg_left f2 m0.le
        nlinarith
      · have e : 1 / 30 * (γ / 10 * m * (γ ^ 3 / M)) = 1 / 300 * (m * (γ ^ 4 / M)) := by ring
        have := mul_le_mul_of_nonneg_left g4 m0.le
        rw [e]; nlinarith
    · rw [← hε] at h
      rw [h]
      constructor
      · have e : 2 / 5 * (γ * (m * γ ^ 3 / (75 * M ^ 2) * m)) = 2 / 375 * (m * (m * (γ ^ 4 / M ^ 2))) := by field_simp; ring
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g42 m0.le) m0.le
        rw [e]; nlinarith
      · have e : 1 / 30 * (m * γ ^ 3 / (75 * M ^ 2) * m * (γ ^ 3 / M)) = 1 / 2250 * (m * (m * (γ ^ 6 / M ^ 3))) := by field_simp; ring
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g63 m0.le) m0.le
        rw [e]; nlinarith
  refine ⟨e0, by positivity, e1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d]; exact le_trans (le_of_eq (by ring)) T.1
  · rw [d]; exact le_trans (le_of_eq (by ring)) (T.2.trans (le_of_eq (by field_simp; ring)))
  · rw [le_div_iff₀ (by positivity)] at e2
    have e : 4 / 25 * (γ * (ε * m * γ / (6 * M) * γ)) = ε * (2 * (m * γ ^ 3) / (75 * M)) := by field_simp; ring
    have k : ε * (2 * M) ≤ 2 * (m * γ ^ 3) / (75 * M) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [e]
    calc ε ^ 2 * (2 * M) = ε * (ε * (2 * M)) := by ring
      _ ≤ _ := by gcongr
  · exact le_of_eq (by field_simp; ring)
  · have e : 1 / 6 * (ε * m * (ε * m * γ / (6 * M) * γ)) = ε ^ 2 * (m * (m * (γ ^ 2 / (36 * M)))) := by field_simp; norm_num
    have k : t ^ 2 / 4 ≤ γ ^ 2 / (36 * M) := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [e, d]
    calc (ε * (m * t / 2)) ^ 2 = ε ^ 2 * (m * (m * (t ^ 2 / 4))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k m0.le) m0.le) (sq_nonneg ε)

/-- The conditions of the drift lemma hold for example for `m = M = 1` and `γ = 1`, where the friction may be any positive number. -/
example : Coef 1 1 1 (ka 1 1 1) (kb 1 1 1) := coef one_pos le_rfl one_pos (by rw [thrL]; norm_num)

/-- `β > 0` and `κ₁² ≤ β/2`. -/
theorem be_facts (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : thrL m M ≤ γ) : 0 < be m M γ ∧ ka m M γ ^ 2 ≤ be m M γ / 2 := by
  have C := coef m0 mM g0 hγ
  have M0 : 0 < M := by linarith
  have ε0 := C.ε0
  refine ⟨by rw [be]; positivity, ?_⟩
  rw [be]; nlinarith [mul_le_mul_of_nonneg_left C.ε1 ε0.le]

/-- **The first claim of the drift lemma**: `φ ≥ (1/8) min{β, 1} (|X|² + |Z|²)` for all vectors `X`, `Z` and all numbers `P`. -/
theorem phi_lower (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : thrL m M ≤ γ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Z : E) (P : ℝ) : min (be m M γ) 1 / 8 * (‖X‖ ^ 2 + ‖Z‖ ^ 2) ≤ phi (be m M γ) (ka m M γ) (kb m M γ) X Z P := by
  have η0 := (coef m0 mM g0 hγ).η0
  obtain ⟨b0, e2⟩ := be_facts m0 mM g0 hγ
  have := phi_ge b0 e2 η0.le X Z P
  have : 0 ≤ kb m M γ / 2 * P ^ 2 := by positivity
  linarith

/-! ### The drift and one step -/

/-- **The statement of the drift lemma** for the coefficients `β`, `ε = κ₁`, `η = κ₂`, a level `δ`, a rate `c₀` and a constant `C₀`. In every space of
dimension at least two and for every target in the class, `φ ≤ δ` implies `|X| ≤ 1` and `𝒟 ≤ -c₀ φ + C₀ ℰ`. -/
def Drift.{u} (β ε η δ c₀ C₀ m M γ : ℝ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : E → ℝ) (s : E → E),
    CTar U s m M → 2 ≤ Module.finrank ℝ E → ∀ h : ℝ, 0 ≤ h → ∀ (z : Phase E) (w : E × E), lyap β ε η z w ≤ δ →
      ‖un z.1 - un w.1‖ ≤ 1 ∧
      drift β ε η γ (un z.1 - un w.1) ((z.2 : E) - un w.2) (z.2 : E) (un (s (mid h z))) (un (s w.1)) ≤ -(c₀ * lyap β ε η z w) + C₀ * err s M h w

/-- **The drift lemma and the inequality for one step with the printed coefficients.** Let `0 < m ≤ M` and `γ ≥ thrL m M`. There are `δ ∈ (0, 1]`, `c₀ > 0`,
`C₀` and the numbers `k` of `LngDefs.Num.Step`, which depend only on `m`, `M` and `γ`. The Lyapunov function has the coefficients `be`, `ka`, `kb` in both
parts, the level is `δ` in both parts, and the exponent of the size of the comparison chain is `40 q` for the power `q`. -/
theorem drift_and_step.{u} (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : thrL m M ≤ γ) :
    ∃ (c₀ C₀ : ℝ) (k : LngDefs.Num), (k.β = be m M γ ∧ k.ε = ka m M γ ∧ k.η = kb m M γ ∧ k.r = fun q => 40 * q) ∧ k.Ok m M γ ∧ k.δ ≤ 1 ∧ 0 < c₀ ∧
      0 ≤ C₀ ∧ Drift.{u} (be m M γ) (ka m M γ) (kb m M γ) k.δ c₀ C₀ m M γ ∧ LngDefs.Num.Step.{u} k m M γ := by
  have M0 : 0 < M := by linarith
  have C := coef m0 mM g0 hγ
  obtain ⟨β0, e2⟩ := be_facts m0 mM g0 hγ
  obtain ⟨c₀, C₀, δ, c0, C00, δ0, δ1, hd⟩ := drift_le.{u} C m0 mM g0
  have hβ : be m M γ = (M + m) / 2 + ka m M γ * γ := rfl
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ka m M γ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = kb m M γ := ⟨_, rfl⟩
  obtain ⟨β, hb⟩ : ∃ β, β = be m M γ := ⟨_, rfl⟩
  rw [← hε, ← hb] at hβ
  rw [← hε, ← hη] at C hd
  rw [← hε, ← hb] at e2
  rw [← hb] at β0
  rw [← hε, ← hη, ← hb]
  simp only [← hβ] at hd
  have ε0 := C.ε0
  have η0 := C.η0
  choose A A0 hA using fun q : ℕ => inc_pow.{u} (γ := γ) q β0 e2 ε0.le η0.le c0 C00
  obtain ⟨l, hl⟩ : ∃ l, l = min β 1 / 8 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; exact div_pos (lt_min β0 one_pos) (by norm_num)
  have L1 := (lam_facts M0.le g0.le).1
  -- The drift for the two states of the chains, with the bound for the squared distance.
  have dr : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : E → ℝ)
      (s : E → E), CTar U s m M → 2 ≤ Module.finrank ℝ E → ∀ h : ℝ, 0 ≤ h → ∀ (z : Phase E) (w : E × E), lyap β ε η z w ≤ δ →
      ‖un z.1 - un w.1‖ ^ 2 + ‖(z.2 : E) - un w.2‖ ^ 2 ≤ 1 ∧
      drift β ε η γ (un z.1 - un w.1) ((z.2 : E) - un w.2) (z.2 : E) (un (s (mid h z))) (un (s w.1)) ≤
        -(c₀ * lyap β ε η z w) + C₀ * √(err s M h w) ^ 2 := by
    intro E _ _ _ _ _ U s T hD h h0 z w hφ
    have D0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
    obtain ⟨e, he⟩ : ∃ e, e = √(err s M h w) := ⟨_, rfl⟩
    obtain ⟨e0, ee, e3, e4, e5, e6⟩ := err_facts (s := s) (h := h) D0 M0.le w he
    have hh : h ≤ e := le_of_sq_le_sq (by have : 0 ≤ 1 / (Module.finrank ℝ E : ℝ) := by positivity
                                          linarith) e0
    obtain ⟨n1, dn⟩ := hd E (un z.1 - un w.1) ((z.2 : E) - un w.2) (z.2 : E) (un (s (mid h z))) (un (s w.1)) h e (norm_dir z.2) h0 hh
      (by rw [sub_sub_cancel]; exact e4) (by rw [sub_sub_cancel]; exact e5) e6 (score_conv D0 h0 T.toTar.fld T.conv z w)
      (by rw [← lyap_un D0]; exact hφ)
    rw [← lyap_un D0] at dn
    rw [← he]
    exact ⟨n1, dn⟩
  refine ⟨c₀, C₀, ⟨β, β, ε, η, min (c₀ / 2) 1, δ, fun q => A (q - 1) * (10 ^ 8 * (1 + 1 / l) * lam M γ ^ 10) ^ (8 * q) * cN (40 * q), fun q => 40 * q⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨β0, e2, hβ, ε0, by dsimp only; linarith [C.ε1], η0, ?_, lt_min (by positivity) one_pos, min_le_right _ _, δ0, fun q => ?_⟩,
    δ1, c0, C00, ?_, ?_⟩
  · dsimp only
    have t := C.t1
    have k0 : 0 ≤ ε * m := by positivity
    have k1 : 9 / 10 * γ * (ε * m) ≤ (γ - ε) * (ε * m) := mul_le_mul_of_nonneg_right (by linarith [C.ε1]) k0
    have k2 : 0 ≤ γ * (ε * m) := by positivity
    linarith
  · dsimp only
    have a1 := cN_nonneg (40 * q)
    have a2 := A0 (q - 1)
    have a3 : 0 ≤ lam M γ := by linarith
    positivity
  · intro E _ _ _ _ _ U s T hD h h0 z w hφ
    dsimp only at hφ
    obtain ⟨n1, dn⟩ := dr E U s T hD h h0 z w hφ
    rw [sq_sqrt (err_nonneg s M h w)] at dn
    exact ⟨by nlinarith [sq_nonneg ‖(z.2 : E) - un w.2‖, norm_nonneg (un z.1 - un w.1)], dn⟩
  · intro E _ _ _ _ _ U s T hD h c₁ c₂ h0 h1 hc hs z w hφ q hq
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    dsimp only at hφ ⊢
    rw [Nat.add_sub_cancel]
    have H := T.toTar.fld
    have D0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
    have pos : ∀ (z : Phase E) (w : E × E), 0 ≤ lyap β ε η z w := fun z w => by rw [lyap_un D0]; exact phi_nonneg β0 e2 η0.le _ _ _
    obtain ⟨n1, dn⟩ := dr E U s T hD h h0.le z w hφ
    have hlo : l * (‖un z.1 - un w.1‖ ^ 2 + ‖(z.2 : E) - un w.2‖ ^ 2) ≤ lyap β ε η z w := by
      rw [lyap_un D0, hl]
      have a := phi_ge β0 e2 η0.le (un z.1 - un w.1) ((z.2 : E) - un w.2) ⟪(z.2 : E), un z.1 - un w.1⟫
      have b := mul_nonneg (by positivity : 0 ≤ η / 2) (sq_nonneg ⟪(z.2 : E), un z.1 - un w.1⟫)
      linarith
    have hu₁ : Measurable fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2 :=
      ((GelRun.ray_meas T.cont h _).comp (measurable_const.prodMk measurable_id)).snd
    have P := pt H hD g0.le h0 h1 hc hs z w l0 (A0 q) (fun h e G X Z u S T du dZ dX mu mZ mX ru rZ rX => hA q E h e G X Z u S T du dZ dX mu mZ mX ru rZ rX)
      rfl (hφ.trans δ1) (pos z w) hlo n1 dn
    have er := err_nonneg s M h w
    have sz := siz_one s w
    have Aq := A0 q
    have I := int_step (μ := (stdGaussian E).prod (stdGaussian E)) (lin_hi hD g0.le h0.le h1 hs hu₁ β ε η (un z.1 - un w.1) ((z.2 : E) - un w.2)
      (un (s (mid h z))) z.2) (nN_mom hD (norm_dir z.2).le (dr_le (un z.1 - un w.1)) hu₁ (40 * (q + 1)))
      (by have a3 : 0 ≤ lam M γ := by linarith
          positivity) (fun ω => pow_nonneg (pos _ _) _) P
    refine I.trans (ENNReal.ofReal_le_ofReal ?_)
    have f0 : 0 ≤ lyap β ε η z w ^ (q + 1) := pow_nonneg (pos z w) _
    have f1 : min (c₀ / 2) 1 * h * lyap β ε η z w ^ (q + 1) ≤ c₀ / 2 * h * lyap β ε η z w ^ (q + 1) := by gcongr; exact min_le_left _ _
    rw [J]
    linarith

/-! ### Two copies of the comparison chain -/

/-- **Two copies of the comparison chain with the printed coefficients.** Let `0 < m ≤ M` and `γ ≥ thrL m M`, and let two copies make a step of the length
`h ≤ 1` with the same normal vector. The difference of their states changes by at most `h pc |w - w'|`, where the number `pc` depends only on `M` and `γ`.
There are `h⋆ > 0` and `c⋆ > 0`, which depend only on `m`, `M` and `γ`, such that for `h ≤ h⋆` the form `ψ(a, b) = β/2 |a|² + 1/2 |b|² + κ₁ a·b` of the
difference decreases by the factor `1 - c⋆ h`. -/
theorem two_copies (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : thrL m M ≤ γ) :
    ∃ hs cs : ℝ, 0 < hs ∧ hs ≤ 1 ∧ 0 < cs ∧ cs ≤ 1 ∧ ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (U : E → ℝ) (s : E → E), CTar U s m M → ∀ h : ℝ, 0 < h → ∀ (w w' : E × E) (ζ : E),
        (h ≤ 1 → ‖ref s γ h w ζ - ref s γ h w' ζ - (w - w')‖ ≤ h * pc M γ * ‖w - w'‖) ∧
        (h ≤ hs → nf (be m M γ) (ka m M γ) ((ref s γ h w ζ).1 - (ref s γ h w' ζ).1) ((ref s γ h w ζ).2 - (ref s γ h w' ζ).2) ≤
          (1 - cs * h) * nf (be m M γ) (ka m M γ) (w.1 - w'.1) (w.2 - w'.2)) := by
  have C := coef m0 mM g0 hγ
  have ε0 := C.ε0
  have ε1 : ka m M γ ≤ γ / 2 := by linarith [C.ε1]
  have hc : (M - m) ^ 2 ≤ 8 * ((γ - ka m M γ) * (ka m M γ * m)) := by
    have t := C.t1
    have k0 : 0 ≤ ka m M γ * m := by positivity
    have k1 : 9 / 10 * γ * (ka m M γ * m) ≤ (γ - ka m M γ) * (ka m M γ * m) := mul_le_mul_of_nonneg_right (by linarith [C.ε1]) k0
    have k2 : 0 ≤ γ * (ka m M γ * m) := by positivity
    linarith
  obtain ⟨-, -, r0, r1, t0, t1⟩ := consts (M := M) m0 mM ε0 ε1
  exact ⟨hr m M γ (ka m M γ), rt m M γ (ka m M γ), r0, r1, t0, t1, fun E _ _ _ _ _ U s T h h0 w w' ζ =>
    ⟨fun h1 => LngPath.near_id T.toTar.fld g0.le h0.le h1 w w' ζ, fun hh => two_step T.toTar.fld T.conv rfl m0 mM ε0 ε1 hc h0 hh w w' ζ⟩⟩

end RTS.PrintedCoefficients
