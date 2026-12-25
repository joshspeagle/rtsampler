import RTS.Bias.Overdamped.OverdampedMoments
import RTS.Directional.PoissonEquation.KineticDerivativesAllTimes

/-!
# Geometric decay of the chain, uniformly in the step (paper: `prop:langevin-poisson`)

* `mg`, `kp`: the shift that closes in time one, and the shift that is kept.
* `overlap`: from two starts at bounded distance the laws after `n` steps of size `1/n` overlap.
* `contraction`: a weighted oscillation shrinks by a fixed factor in `n` steps. The argument follows Hairer and Mattingly's proof of Harris's theorem.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.OverDecay

open ShiftedNoise OverChain OverBounds OverSmooth OverDrift
open ChainBounds (Force)
open ChainDecay (abs_sub_one_le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {S : ℕ → ℝ}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The shift closes in time one. -/
noncomputable def mg (n j : ℕ) : ℝ := 1 - j / n

/-- The shift is kept. -/
def kp (_ : ℕ) : ℝ := 1

theorem mg_good {n : ℕ} (hn : 2 ≤ n) : Good n (1 / n) (mg n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨by simp [mg], fun j hj => ?_, fun j _ => ?_⟩
  · have a : (j : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hj
    have b : 0 ≤ (j : ℝ) / n := by positivity
    rw [mg, abs_le]; constructor <;> linarith
  · have : mg n (j + 1) - mg n j = -(1 / n) := by unfold mg; push_cast; ring
    rw [this, abs_neg, abs_of_pos (by positivity)]

theorem mg_end {n : ℕ} (hn : 2 ≤ n) : mg n n = 0 := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [mg, div_self n0, sub_self]

theorem kp_good {n : ℕ} {h : ℝ} (h0 : 0 < h) : Good n h kp :=
  ⟨rfl, fun _ _ => by simp [kp], fun _ _ => by simp [kp, h0.le]⟩

theorem Lam_sq (hs : Force s S) {n : ℕ} {h : ℝ} (h0 : 0 < h) (hn : n * h ≤ 1)
    {a : ℕ → ℝ} (hG : Good n h a) (z w : E) :
    ∫⁻ o, ENNReal.ofReal (exp (Lam s h a z w n o) ^ 2) ∂PN E ≤
      ENNReal.ofReal (exp (2 * (Ce S 0 * (1 + ‖w‖)) ^ 2)) := by
  have C0 := Ce_nonneg hs 0
  have q := exp_martingale (E := E)
    (e := fun j o => (-2 : ℝ) • eta s h a j (pth s h z j o) w)
    (fun j => (measurable_eta hs.smooth.continuous z w j).const_smul (-2 : ℝ))
    (c := 2 * (Ce S 0 * √h * (1 + ‖w‖))) n (fun j hj o => by
      rw [norm_smul]
      have := (DerivNorm.norm_le_dn 0 (fun w => eta s h a j (pth s h z j o) w) w).trans
        (eta_bound hs h0 hG hj _ 0 w)
      norm_num; exact this)
  refine (lintegral_mono fun o => ENNReal.ofReal_le_ofReal ?_).trans (q.trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)))
  · rw [← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    have := Lam_le (s := s) h a z w n o
    simp only [inner_smul_right, ← mul_sum]
    change _ ≤ -2 * Mar s h a z n o w
    push_cast; linarith
  · have hs2 := mul_self_sqrt h0.le
    calc _ = (n * (√h * √h)) * (2 * (Ce S 0 * (1 + ‖w‖)) ^ 2) := by ring
      _ ≤ 1 * (2 * (Ce S 0 * (1 + ‖w‖)) ^ 2) := by rw [hs2]; gcongr
      _ = _ := one_mul _

variable (E) in
/-- The laws from two starts at distance at most `r` overlap after `n` steps, uniformly in `n`. -/
theorem overlap (hs : Force s S) (r : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ (z w : E), ‖w‖ ≤ r → ∀ f : E → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
      |Ex s n f n (z + w) - Ex s n f n z| ≤ 2 * (1 - ε) := by
  obtain ⟨B, hB⟩ : ∃ B, B = exp (2 * (Ce S 0 * (1 + r)) ^ 2) + 1 := ⟨_, rfl⟩
  have B2 : 2 ≤ B := by rw [hB]; linarith [one_le_exp (by positivity : 0 ≤ 2 * (Ce S 0 * (1 + r)) ^ 2)]
  have B0 : 0 < B := by linarith
  refine ⟨1 / B, by positivity, by rw [div_le_one B0]; linarith, ?_⟩
  intro n hn z w hw f hf f1
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h0 : 0 < 1 / (n : ℝ) := by positivity
  have hnh : (n : ℝ) * (1 / n) ≤ 1 := by rw [mul_one_div_cancel n0.ne']
  have hG := mg_good hn
  have C0 := Ce_nonneg hs 0
  have cs := hs.smooth.continuous
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = fun o => exp (Lam s (1 / n) (mg n) z w n o) := ⟨_, rfl⟩
  have mL : Measurable Λ := by
    rw [hΛ]; exact ((measurable_Lam cs z w n).mono (past_le n) le_rfl).exp
  have Λ0 : ∀ o, 0 ≤ Λ o := fun o => by rw [hΛ]; exact (exp_pos _).le
  have sq := Lam_sq hs h0 hnh hG z w
  have r0 : 0 ≤ r := (norm_nonneg w).trans hw
  have sqB : ∫⁻ o, ENNReal.ofReal (Λ o ^ 2) ∂PN E ≤ ENNReal.ofReal B := by
    rw [hΛ]
    refine sq.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hB]
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right zero_le_one)
    gcongr
  have i2 : Integrable (fun o => Λ o ^ 2) (PN E) := by
    refine ⟨(mL.pow_const 2).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun o => sq_nonneg _)).mpr
      (sqB.trans_lt ENNReal.ofReal_lt_top)
  have i1 : Integrable Λ (PN E) := by
    refine (i2.add (integrable_const (1 : ℝ))).mono' mL.aestronglyMeasurable (.of_forall fun o => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Λ0 o)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (Λ o - 1), Λ0 o]
  have I2 : ∫ o, Λ o ^ 2 ∂PN E ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun o => sq_nonneg _)
      (mL.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal B0.le sqB
  have I1 : ∫ o, Λ o ∂PN E = 1 := by
    have := integral_moved (s := s) h0 cs hG.a0 z w n (f := fun _ => (1 : ℝ)) measurable_const
    simp only [integral_const, probReal_univ, one_smul, mul_one] at this
    rw [hΛ]; exact this.symm
  have mp := (measurable_pth (h := 1 / n) cs z n).mono (past_le n) le_rfl
  have mf := hf.comp mp
  have if1 : Integrable (fun o => f (pth s (1 / n) z n o)) (PN E) :=
    (integrable_const (1 : ℝ)).mono' mf.aestronglyMeasurable (.of_forall fun o => f1 _)
  have if2 : Integrable (fun o => Λ o * f (pth s (1 / n) z n o)) (PN E) :=
    i1.mono (mL.mul mf).aestronglyMeasurable (.of_forall fun o => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (f1 _))
  have e : Ex s n f n (z + w) = ∫ o, Λ o * f (pth s (1 / n) z n o) ∂PN E := by
    rw [Ex, integral_moved (s := s) h0 cs hG.a0 z w n hf, hΛ]
    simp only [mg_end hn, zero_smul, add_zero]
  obtain ⟨η, hη⟩ : ∃ η, η = 2 / B := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one B0]; exact B2
  rw [e, Ex, ← integral_sub if2 if1]
  have ib : Integrable (fun o => Λ o + 1 - 2 * η * Λ o + η ^ 2 * Λ o ^ 2 / 2) (PN E) :=
    ((i1.add (integrable_const 1)).sub (i1.const_mul (2 * η))).add ((i2.const_mul (η ^ 2)).div_const 2)
  calc |∫ o, (Λ o * f (pth s (1 / n) z n o) - f (pth s (1 / n) z n o)) ∂PN E|
      ≤ ∫ o, (Λ o + 1 - 2 * η * Λ o + η ^ 2 * Λ o ^ 2 / 2) ∂PN E := by
        refine norm_integral_le_of_norm_le (μ := PN E)
          (f := fun o => Λ o * f (pth s (1 / n) z n o) - f (pth s (1 / n) z n o)) ib
          (.of_forall fun o => ?_)
        have : Λ o * f (pth s (1 / n) z n o) - f (pth s (1 / n) z n o) =
          (Λ o - 1) * f (pth s (1 / n) z n o) := by ring
        rw [this, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (f1 _)).trans (abs_sub_one_le (Λ0 o) η0 η1)
    _ = 2 - 2 * η + η ^ 2 / 2 * ∫ o, Λ o ^ 2 ∂PN E := by
        have j1 : Integrable (fun o => Λ o + 1 - 2 * η * Λ o) (PN E) :=
          (i1.add (integrable_const 1)).sub (i1.const_mul (2 * η))
        have j2 : Integrable (fun o => η ^ 2 * Λ o ^ 2 / 2) (PN E) := (i2.const_mul (η ^ 2)).div_const 2
        have j3 : Integrable (fun o => Λ o + 1) (PN E) := i1.add (integrable_const 1)
        rw [integral_add j1 j2, integral_sub j3 (i1.const_mul (2 * η)),
          integral_add i1 (integrable_const 1), integral_const_mul, integral_div, integral_const_mul, I1]
        simp; ring
    _ ≤ 2 - 2 * η + η ^ 2 / 2 * B := by gcongr
    _ = _ := by rw [hη]; field_simp; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function with bounded weighted oscillation is close to a constant. -/
theorem center {f W : E → ℝ} {A β : ℝ}
    (h : ∀ z z', |f z - f z'| ≤ A * (2 + β * W z + β * W z')) :
    ∃ c, ∀ z, |f z - c| ≤ A * (1 + β * W z) := by
  have p : ∀ z z', f z - A * (1 + β * W z) ≤ f z' + A * (1 + β * W z') := fun z z' => by
    have := (abs_le.mp (h z z')).2; linarith
  have bd : BddAbove (Set.range fun z => f z - A * (1 + β * W z)) :=
    ⟨f 0 + A * (1 + β * W 0), by rintro _ ⟨z, rfl⟩; exact p z 0⟩
  refine ⟨⨆ z, (f z - A * (1 + β * W z)), fun z => abs_le.mpr ⟨?_, ?_⟩⟩
  · have := ciSup_le (fun z' => p z' z); linarith
  · have := le_ciSup bd z; linarith

variable {κ K θ₀ : ℝ} {n₀ : ℕ}

theorem Ex_sub {hs : Continuous s} (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A B : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f g : E → ℝ} (hf : Gr θ A f) (hg : Gr θ B g) (m : ℕ)
    (z : E) : Ex s n (fun z => f z - g z) m z = Ex s n f m z - Ex s n g m z :=
  integral_sub (integrable_pth hs L hn h0 h1 hf z m) (integrable_pth hs L hn h0 h1 hg z m)

theorem Ex_const (n m : ℕ) (c : ℝ) (z : E) : Ex s n (fun _ => c) m z = c := by simp [Ex]

theorem Ex_mono (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A B : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f g : E → ℝ} (hf : Gr θ A f) (hg : Gr θ B g)
    (h : ∀ z, |f z| ≤ g z) (m : ℕ) (z : E) : |Ex s n f m z| ≤ Ex s n g m z :=
  norm_integral_le_of_norm_le (μ := PN E) (f := fun o => f (pth s (1 / n) z m o))
    (integrable_pth hs L hn h0 h1 hg z m) (.of_forall fun _ => h _)

/-- The weight halves up to a constant in `n` steps. -/
theorem weight_drift (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ θ₀) : ∃ K₁, 1 ≤ K₁ ∧ ∀ n ≥ n₀, ∀ z,
      Ex s n (fun z => exp (θ * V z)) n z ≤ exp (θ * V z) / 2 + K₁ := by
  have κ0 := L.κ0
  obtain ⟨q, hq⟩ : ∃ q, q = exp (-κ) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact exp_pos _
  have q1 : q < 1 := by rw [hq]; exact exp_lt_one_iff.mpr (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = θ₀ * (K / κ) := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; have := L.θ0; have := L.K0; positivity
  have q1' : 0 < 1 - q := by linarith
  refine ⟨exp (b + q * ((b + log 2) / (1 - q))), one_le_exp (by
    have := log_pos (by norm_num : (1 : ℝ) < 2); positivity), ?_⟩
  intro n hn z
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := L.n2; omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have k0 : 0 ≤ 1 - κ / n := by
    have : κ / n ≤ 1 := by rw [div_le_one n0]; linarith [L.κ1]
    linarith
  have pw : (1 - κ / n) ^ n ≤ q := by
    calc (1 - κ / n) ^ n ≤ exp (-(κ / n)) ^ n := by
          gcongr; linarith [add_one_le_exp (-(κ / n))]
      _ = q := by rw [← exp_nat_mul, hq]; congr 1; field_simp
  have mm := moment hs L hn z n h0.le h1
  have mp := (measurable_pth (h := 1 / n) hs z n).mono (past_le n) le_rfl
  have le : Ex s n (fun z => exp (θ * V z)) n z ≤ exp (q * (θ * V z) + b) := by
    have me : Measurable fun o => exp (θ * V (pth s (1 / n) z n o)) :=
      ((V_cont.measurable.comp mp).const_mul θ).exp
    rw [Ex, integral_eq_lintegral_of_nonneg_ae (.of_forall fun o => (exp_pos _).le)
      me.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (exp_pos _).le (mm.trans (ENNReal.ofReal_le_ofReal
      (exp_le_exp.mpr ?_)))
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pw (V_nonneg z)) h0.le
    have a2 := mul_le_mul_of_nonneg_right h1 (div_nonneg L.K0 κ0.le)
    rw [hb]; linarith
  refine le.trans ?_
  rcases le_or_gt ((b + log 2) / (1 - q)) (θ * V z) with h | h
  · rw [div_le_iff₀ q1'] at h
    have : exp (q * (θ * V z) + b) ≤ exp (θ * V z) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      calc _ = exp (q * (θ * V z) + b + log 2) := by rw [exp_add _ (log 2), exp_log (by norm_num)]
        _ ≤ _ := exp_le_exp.mpr (by linarith)
    have := exp_pos (b + q * ((b + log 2) / (1 - q)))
    linarith
  · have : exp (q * (θ * V z) + b) ≤ exp (b + q * ((b + log 2) / (1 - q))) := by
      refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h.le q0.le
      linarith
    have := exp_pos (θ * V z)
    linarith

set_option maxHeartbeats 1000000 in
theorem contraction (hs : Force s S) (L : Dr s κ K θ₀ n₀) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ θ₀) :
    ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ δ < 1 ∧ ∀ n ≥ n₀, ∀ (f : E → ℝ) (A : ℝ), 0 ≤ A → Measurable f →
      (∀ z z', |f z - f z'| ≤ A * (2 + β * exp (θ * V z) + β * exp (θ * V z'))) →
      ∀ z z', |Ex s n f n z - Ex s n f n z'| ≤
        (1 - δ) * A * (2 + β * exp (θ * V z) + β * exp (θ * V z')) := by
  have cs := hs.smooth.continuous
  obtain ⟨K₁, K1, hK⟩ := weight_drift cs L h0 h1
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 8 * K₁ + 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, ∀ z z' : E, V z ≤ log R₀ / θ → V z' ≤ log R₀ / θ → ‖z' - z‖ ≤ r :=
    ⟨2 * (log R₀ / θ), fun z z' h h' => (norm_sub_le _ _).trans (by linarith [norm_le_V z, norm_le_V z'])⟩
  obtain ⟨ε, ε0, ε1, hε⟩ := overlap E hs r
  obtain ⟨β, hβ⟩ : ∃ β, β = ε / (2 * K₁) := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  have βK : 2 * β * K₁ = ε := by rw [hβ]; field_simp
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 8) (min (ε / 2) (β / 16)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1 / 8 := by rw [hδ]; exact min_le_left _ _
  have δ2 : δ ≤ ε / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ β / 16 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β, δ, β0, δ0, by linarith, ?_⟩
  intro n hn f A A0 mf hf z z'
  have mV := (V_cont (E := E)).measurable
  obtain ⟨c, hc⟩ := center (W := fun z => exp (θ * V z)) hf
  obtain ⟨W, hW⟩ : ∃ W : E → ℝ, W = fun z => exp (θ * V z) := ⟨_, rfl⟩
  have W0 : ∀ z, 0 < W z := fun z => by rw [hW]; exact exp_pos _
  have mW : Measurable W := by rw [hW]; fun_prop
  have hc : ∀ z, |f z - c| ≤ A * (1 + β * W z) := by rw [hW]; exact hc
  change |_| ≤ (1 - δ) * A * (2 + β * (fun z => exp (θ * V z)) z + β * (fun z => exp (θ * V z)) z')
  rw [← hW]
  have hK' : ∀ z, Ex s n W n z ≤ W z / 2 + K₁ := by rw [hW]; exact hK n hn
  have W1 : ∀ z, 1 ≤ W z := fun z => by
    rw [hW]; exact one_le_exp (mul_nonneg h0.le (V_nonneg z))
  have gW : Gr θ 1 W := ⟨mW, fun z => by rw [hW, one_mul, abs_of_pos (exp_pos _)]⟩
  have one : ∀ z : E, 1 ≤ 1 * exp (θ * V z) := fun z => by
    rw [one_mul]; exact one_le_exp (mul_nonneg h0.le (V_nonneg z))
  -- split `f - c` into a bounded part and a part below the weight
  let g₁ : E → ℝ := fun z => max (-A) (min A (f z - c))
  let g₂ : E → ℝ := fun z => f z - c - g₁ z
  have m1 : Measurable g₁ := measurable_const.max (measurable_const.min (mf.sub_const c))
  have b1 : ∀ z, |g₁ z| ≤ A := fun z =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have b2 : ∀ z, |g₂ z| ≤ A * β * W z := fun z => by
    have k := abs_le.mp (hc z)
    have w := mul_nonneg (mul_nonneg A0 β0.le) (W0 z).le
    simp only [g₂, g₁]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      rcases max_cases (-A) (min A (f z - c)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      rcases min_cases A (f z - c) with ⟨e', _⟩ | ⟨e', _⟩ <;> (try rw [e']) <;> linarith
  have G1 : Gr θ A g₁ := ⟨m1, fun z => (b1 z).trans (by
    have := mul_le_mul_of_nonneg_left (one z) A0; linarith)⟩
  have G2 : Gr θ (A * β) g₂ := ⟨(mf.sub_const c).sub m1, fun z => by
    have := b2 z; rw [hW] at this; exact this⟩
  have GW : Gr θ (A * β) fun z => A * β * W z := ⟨mW.const_mul _, fun z => by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg A0 β0.le) (W0 z).le), hW]⟩
  have Gc : Gr θ |c| fun _ => c := ⟨measurable_const, fun z => by
    have := mul_le_mul_of_nonneg_left (one z) (abs_nonneg c); linarith⟩
  have G12 : Gr θ (A + A * β) fun z => g₁ z - g₂ z * (-1) := ⟨m1.sub (G2.1.mul_const _), fun z => by
    have a1 := G1.2 z
    have a2 := G2.2 z
    have := abs_sub (g₁ z) (g₂ z * (-1))
    rw [abs_mul] at this
    norm_num at this ⊢
    linarith⟩
  have G2' : Gr θ (A * β) fun z => g₂ z * (-1) := ⟨G2.1.mul_const _, fun z => by
    rw [abs_mul]; norm_num; exact G2.2 z⟩
  have hn2 : 2 ≤ n := L.n2.trans hn
  have ex2 : ∀ z, |Ex s n (fun z => g₂ z * (-1)) n z| ≤ A * β * (W z / 2 + K₁) := fun z => by
    refine (Ex_mono cs L hn h0.le h1 G2' GW (fun z => by
      rw [abs_mul]; norm_num; exact b2 z) n z).trans ?_
    have : Ex s n (fun z => A * β * W z) n z = A * β * Ex s n W n z := integral_const_mul _ _
    rw [this]
    exact mul_le_mul_of_nonneg_left (hK' z) (mul_nonneg A0 β0.le)
  have dec : ∀ z, Ex s n f n z = Ex s n g₁ n z - Ex s n (fun z => g₂ z * (-1)) n z + c := fun z => by
    rw [← Ex_sub (hs := cs) L hn h0.le h1 G1 G2' n z]
    have e1 : f = fun z => (g₁ z - g₂ z * (-1)) - (-c) := by funext z; simp only [g₂]; ring
    have Gc' : Gr θ |c| fun _ => -c := ⟨measurable_const, fun z => by rw [abs_neg]; exact Gc.2 z⟩
    conv_lhs => rw [e1]
    rw [Ex_sub (hs := cs) L hn h0.le h1 G12 Gc' n z, Ex_const]; ring
  have t : |Ex s n f n z - Ex s n f n z'| ≤ |Ex s n g₁ n z - Ex s n g₁ n z'| +
      A * β * (W z / 2 + K₁) + A * β * (W z' / 2 + K₁) := by
    rw [dec z, dec z']
    have x := abs_le.mp (ex2 z)
    have x' := abs_le.mp (ex2 z')
    have y1 := le_abs_self (Ex s n g₁ n z - Ex s n g₁ n z')
    have y2 := neg_abs_le (Ex s n g₁ n z - Ex s n g₁ n z')
    exact abs_le.mpr ⟨by linarith [x.1, x.2, x'.1, x'.2], by linarith [x.1, x.2, x'.1, x'.2]⟩
  have Wz := W0 z
  have Wz' := W0 z'
  rcases le_or_gt R₀ (W z + W z') with hR | hR
  · -- large weights
    have e1 : ∀ z, |Ex s n g₁ n z| ≤ A := fun z => by
      have GA : Gr θ A fun _ => A := ⟨measurable_const, fun z => by
        rw [abs_of_nonneg A0]; have := mul_le_mul_of_nonneg_left (one z) A0; linarith⟩
      have := Ex_mono cs L hn h0.le h1 G1 GA b1 n z
      rwa [Ex_const] at this
    have e2 : |Ex s n g₁ n z - Ex s n g₁ n z'| ≤ 2 * A :=
      (abs_sub _ _).trans (by linarith [e1 z, e1 z'])
    have key : 2 + β * (W z + W z') / 2 + 2 * β * K₁ ≤ (1 - δ) * (2 + β * (W z + W z')) := by
      rw [hR₀] at hR
      have u := mul_le_mul_of_nonneg_left hR β0.le
      have v := mul_le_mul_of_nonneg_right δ1 (by positivity : 0 ≤ β * (W z + W z'))
      nlinarith
    have := mul_le_mul_of_nonneg_left key A0
    calc _ ≤ _ := t
      _ ≤ A * (2 + β * (W z + W z') / 2 + 2 * β * K₁) := by linarith
      _ ≤ _ := this
      _ = _ := by ring
  · -- small weights
    have R1 : 0 < R₀ := by rw [hR₀]; linarith
    have vz : ∀ z, W z ≤ R₀ → V z ≤ log R₀ / θ := fun z h => by
      rw [le_div_iff₀' h0, le_log_iff_exp_le R1]; rw [hW] at h; exact h
    have hd := hr z z' (vz z (by linarith)) (vz z' (by linarith))
    have e2 : |Ex s n g₁ n z - Ex s n g₁ n z'| ≤ A * (2 * (1 - ε)) := by
      rcases A0.eq_or_lt with hA | hA
      · have b0 : g₁ = fun _ => 0 := funext fun z => by
          have := b1 z; rw [← hA] at this; exact abs_nonpos_iff.mp this
        rw [b0, Ex_const, Ex_const, ← hA]; simp
      have o := hε n hn2 z (z' - z) hd (fun z => A⁻¹ * g₁ z) (m1.const_mul _) fun z => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hA), inv_mul_le_iff₀ hA, mul_one]; exact b1 z
      rw [add_sub_cancel] at o
      have c : ∀ z, Ex s n (fun z => A⁻¹ * g₁ z) n z = A⁻¹ * Ex s n g₁ n z := fun z =>
        integral_const_mul _ _
      rw [c, c, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hA),
        inv_mul_le_iff₀ hA] at o
      rwa [abs_sub_comm]
    have key : 2 * (1 - ε) + β * (W z + W z') / 2 + 2 * β * K₁ ≤ (1 - δ) * (2 + β * (W z + W z')) := by
      have v := mul_le_mul_of_nonneg_right δ1 (by positivity : 0 ≤ β * (W z + W z'))
      have p : 0 ≤ β * (W z + W z') := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left key A0
    calc _ ≤ _ := t
      _ ≤ A * (2 * (1 - ε) + β * (W z + W z') / 2 + 2 * β * K₁) := by linarith
      _ ≤ _ := this
      _ = _ := by ring

end RTS.OverDecay