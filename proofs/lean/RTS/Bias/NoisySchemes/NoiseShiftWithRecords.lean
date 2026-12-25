import RTS.Bias.NoisySchemes.NoiseShiftRecords

/-!
# The noise shift of other splittings, with records (paper: `prop:noisy-scheme`)

`noisy_scheme`: for a radial target in dimension `D ≥ 3` and every `S > 0` the chains whose steps are drawn from finitely
many palindromic steps, with noisy scores, are uniformly ergodic, the bias of the stationary law is `h² ∑ p_j ⟨a_j, f⟩ + κ̄ η
Cov(f, L) + o(h²)`, and the noise shifts the means of all records inside a trajectory by the same `κ̄ η Cov(f, L)` up to
`o(h²)`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixScheme

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord BiasPot BiasErgodic
open BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixGrow NmixMerge NmixLocal NmixNear NmixSum NmixChain NmixMinor NmixLimit NmixMain NmixRecord NmixShift
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (Gr gr_one nsrc along_one pw along int_cont gr_dir)
open BiasNoise (Pot covL covL_eq pot_L L_growth L0_growth gr_fst pos_int)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-! ### Two estimates -/

/-- A function with exponential growth that is small on a large ball has a small integral against every test function. -/
theorem tail (h : Tame L m b M Γ γ) {lam A B ε : ℝ} (A0 : 0 ≤ A) (ε0 : 0 < ε) : ∃ R δ : ℝ,
    0 ≤ R ∧ 0 < δ ∧ ∀ (t : ℝ) (H : E → ℝ), 0 ≤ t →
    (∀ y, |H y| ≤ t * (A * exp (B * ‖y‖))) → (∀ y, ‖y‖ ≤ R → |H y| ≤ t * δ) →
      ∀ f : E → ℝ, (∀ x, |f x| ≤ wt lam x) → |∫ y, H y * f y ∂pos L| ≤ t * ε := by
  obtain ⟨C₁, h1⟩ : ∃ C₁, C₁ = ∫ y, wt lam y ∂pos L := ⟨_, rfl⟩
  obtain ⟨C₂, h2⟩ : ∃ C₂, C₂ = ∫ y, wt (B + lam + 1) y ∂pos L := ⟨_, rfl⟩
  have c1 : 0 ≤ C₁ := by rw [h1]; exact integral_nonneg fun y => (wt_pos _ _).le
  have c2 : 0 ≤ C₂ := by rw [h2]; exact integral_nonneg fun y => (wt_pos _ _).le
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * (A * C₂) / ε := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (2 * (C₁ + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  refine ⟨R, δ, R0, δ0, fun t H t0 g1 g2 f hf => ?_⟩
  have i1 : Integrable (wt lam) (pos L) := h.expint lam
  have i2 : Integrable (wt (B + lam + 1)) (pos L) := h.expint (B + lam + 1)
  have ig : Integrable (fun y => t * (δ * wt lam y + A * exp (-R) * wt (B + lam + 1) y)) (pos L) :=
    ((i1.const_mul δ).add (i2.const_mul (A * exp (-R)))).const_mul t
  have pt : ∀ y, ‖H y * f y‖ ≤ t * (δ * wt lam y + A * exp (-R) * wt (B + lam + 1) y) := fun y => by
    have w1 := (wt_pos lam y).le
    have w2 := (wt_pos (B + lam + 1) y).le
    rw [Real.norm_eq_abs, abs_mul]
    rcases le_total ‖y‖ R with hy | hy
    · calc |H y| * |f y| ≤ (t * δ) * wt lam y := mul_le_mul (g2 y hy) (hf y) (abs_nonneg _) (by positivity)
        _ = t * (δ * wt lam y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) t0
    · have e : exp (B * ‖y‖) * wt lam y ≤ exp (-R) * wt (B + lam + 1) y := by
        rw [wt, wt, ← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by nlinarith)
      calc |H y| * |f y| ≤ (t * (A * exp (B * ‖y‖))) * wt lam y := mul_le_mul (g1 y) (hf y) (abs_nonneg _) (by positivity)
        _ = t * (A * (exp (B * ‖y‖) * wt lam y)) := by ring
        _ ≤ t * (A * (exp (-R) * wt (B + lam + 1) y)) := by gcongr
        _ = t * (A * exp (-R) * wt (B + lam + 1) y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) t0
  have := norm_integral_le_of_norm_le ig (.of_forall pt)
  rw [Real.norm_eq_abs, integral_const_mul, integral_add (i1.const_mul δ) (i2.const_mul _), integral_const_mul,
      integral_const_mul, ← h1, ← h2] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ t0)
  have k1 : δ * C₁ ≤ ε / 2 := by
    calc δ * C₁ = ε / 2 * (C₁ / (C₁ + 1)) := by rw [hδ]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have k2 : A * exp (-R) * C₂ ≤ ε / 2 := by
    have e1 : A * C₂ = ε / 2 * R := by rw [hR]; field_simp
    have e2 : exp (-R) * R ≤ 1 := by
      have := add_one_le_exp R
      have p := exp_pos (-R)
      have q : exp (-R) * exp R = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      nlinarith
    calc A * exp (-R) * C₂ = exp (-R) * (A * C₂) := by ring
      _ = ε / 2 * (exp (-R) * R) := by rw [e1]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) e2
  linarith

/-- The effect of the first drift on a function that is close to `c (L - m₀)`. -/
theorem drift_pt (h : Tame L m b M Γ γ) {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) (y : E) (u : Dir E) (D m₀ c : ℝ)
    {G : ℝ}
    (hG : G = ‖scr L 0‖ + M * (‖y‖ + 1)) :
    |exp (L y - L (y + s • (u : E))) * D - c * (L y - m₀)| ≤
      exp G * |D - c * (L (y + s • (u : E)) - m₀)| + |c| * (t * (G * exp G * (|L y - m₀| + 1))) := by
  have M0 := h.M0
  have G0 : 0 ≤ G := by rw [hG]; have := norm_nonneg (scr L 0); positivity
  have t0 : 0 ≤ t := s0.trans st
  obtain ⟨d, hd⟩ : ∃ d, d = L (y + s • (u : E)) - L y := ⟨_, rfl⟩
  have ns : ‖y + s • (u : E) - y‖ = s := by rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg s0]
  have d1 : |d| ≤ t * G := by
    have := drift_bd h (x := y) (y := y + s • (u : E)) (B := G) fun v hv => by
      rw [hG]; exact scr_ball h (S := 1) ((y, u) : Phase E) (hv.trans (by rw [ns]; linarith))
    rw [ns, ← hd] at this
    calc |d| ≤ G * s := this
      _ ≤ G * t := mul_le_mul_of_nonneg_left st G0
      _ = _ := mul_comm _ _
  have d2 : |d| ≤ G := d1.trans (mul_le_of_le_one_left G0 t1)
  have e1 : L y - L (y + s • (u : E)) = -d := by rw [hd]; ring
  have e2 : L (y + s • (u : E)) - m₀ = (L y - m₀) + d := by rw [hd]; ring
  rw [e1, e2]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L y - m₀ := ⟨_, rfl⟩
  rw [← hℓ]
  have p1 : exp (-d) ≤ exp G := exp_le_exp.mpr (by linarith [neg_abs_le d])
  have p2 : |exp (-d) - 1| ≤ t * G * exp G := by
    have := exp_sub_one (-d)
    rw [abs_neg] at this
    exact this.trans (mul_le_mul d1 (exp_le_exp.mpr d2) (exp_pos _).le (by positivity))
  have e3 : exp (-d) * D - c * ℓ = exp (-d) * (D - c * (ℓ + d)) + c * ((exp (-d) - 1) * ℓ + exp (-d) * d) := by ring
  rw [e3]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_exp]; exact mul_le_mul_of_nonneg_right p1 (abs_nonneg _)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_exp]
    calc |exp (-d) - 1| * |ℓ| + exp (-d) * |d| ≤ t * G * exp G * |ℓ| + exp G * (t * G) :=
          add_le_add (mul_le_mul_of_nonneg_right p2 (abs_nonneg _)) (mul_le_mul p1 d1 (abs_nonneg _) (exp_pos _).le)
      _ = _ := by ring

/-! ### The density of the records -/

variable [Nontrivial E] {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {α : J → ℝ} {T : J → List Sub}
    (P : Measure J)
  [IsProbabilityMeasure P]

/-- The density of the stationary law to second order. -/
noncomputable def da (L : E → ℝ) (p : E → ℝ) (m₀ θ t : ℝ) (x : E) : ℝ := 1 + t ^ 2 * (p x + θ * (L x - m₀))

/-- The noise share of the density at the noise level `σ`. -/
noncomputable def th (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (α : J → ℝ)
    (T : J → List Sub)
    (P : Measure J) (σ : ℝ) : ℝ := (cod E : ℝ)⁻¹ * σ ^ 2 / 12 * kb α T P

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [MeasurableSingletonClass J] in
theorem th_bd (α : J → ℝ) (T : J → List Sub) (P : Measure J) (Sg : ℝ) :
    ∃ X, 0 ≤ X ∧ ∀ σ, 0 ≤ σ → σ ≤ Sg → |th E α T P σ| ≤ X := by
  refine ⟨nn⁻¹ * Sg ^ 2 / 12 * |kb α T P|, by positivity, fun σ σ0 σ1 => ?_⟩
  rw [th, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ * σ ^ 2 / 12)]
  have : σ ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ σ0 σ1 2
  gcongr

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [MeasurableSingletonClass J] in
theorem th_zero (α : J → ℝ) (T : J → List Sub) (P : Measure J) : th E α T P 0 = 0 := by simp [th]

section dens

variable {p : E → ℝ} {Ap Al lam m₀ : ℝ}

theorem Eo_da (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {S t : ℝ} (S0 : 0 ≤ S) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {k : ℕ}
    (kt : k * t ≤ S) (l0 : 0 ≤ lam) (cp : Continuous p) (hp : ∀ x, |p x| ≤ Ap * wt lam x)
        (hl : ∀ x, |L x - m₀| ≤ Al * wt lam x) (θ : ℝ)
    (o : Option J) (z : Phase E) : Eo L α T P σ t k o (fun y => da L p m₀ θ t y.1) z =
      Eo L α T P σ t k o (fun _ => 1) z + t ^
          2 * (Eo L α T P σ t k o (fun y => p y.1) z + θ * Eo L α T P σ t k o (fun y => L y.1 - m₀) z) := by
  have g1 : Gr fun y : Phase E => p y.1 := gr_fst cp.measurable l0 hp
  have g2 : Gr fun y : Phase E => L y.1 - m₀ := gr_fst (f := fun x => L x - m₀) (h.smooth.continuous.measurable.sub_const _) l0
      hl
  have g3 : Gr fun y : Phase E => p y.1 + θ * (L y.1 - m₀) := g1.add (g2.smul θ)
  have e1 := Eo_lin P h hT σ S0 t0 t1 kt gr_one g3 o (t ^ 2) z
  rw [Eo_lin P h hT σ S0 t0 t1 kt g1 g2 o θ z] at e1
  exact e1

/-- On bounded sets the noise share of the density of the steps is that of the stationary law. -/
theorem near_q (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg R : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg)
    (R0 : 0 ≤ R) (l0 : 0 ≤ lam) (cp : Continuous p) (hp : ∀ x, |p x| ≤ Ap * wt lam x) (hl : ∀ x, |L x - m₀| ≤ Al * wt lam x)
        {δ : ℝ} (δ0 : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ o : Option J, ∀ k ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |Eo L α T P σ (S / K) k o (fun y => da L p m₀ (th E α T P σ) (S / K) y.1) z - Eo L α T P 0 (S / K) k o
          (fun y => da L p m₀ 0 (S / K) y.1) z -
        (S / K) ^ 2 * th E α T P σ * (L z.1 - m₀)| ≤ (S / K) ^ 2 * δ := by
  have cL := h.smooth.continuous
  obtain ⟨X, X0, hX⟩ := th_bd (E := E) α T P Sg
  have g1 : Gr fun y : Phase E => p y.1 := gr_fst cp.measurable l0 hp
  have g2 : Gr fun y : Phase E => L y.1 - m₀ := gr_fst (f := fun x => L x - m₀) (cL.measurable.sub_const _) l0 hl
  filter_upwards [(tend_step S0).eventually ev_unit, noise_dens P (α := α) (T := T) h hD hT S0 Sg0 R0 (ε := δ / 4)
      (by positivity),
    Eo_avg P (α := α) (T := T) (f := fun y : Phase E => p y.1) h hD hT S0 R0 Sg0 (cp.comp continuous_fst) g1 (ε := δ / 4)
        (by positivity),
    Eo_avg P (α := α) (T := T) (f := fun y : Phase E => L y.1 - m₀) h hD hT S0 R0 Sg0
        ((cL.sub continuous_const).comp continuous_fst) g2
      (ε := δ / (4 * (X + 1))) (by positivity),
    eventually_gt_atTop 0] with K ht h1 h2 h3 K0 σ σ0 σ1 o k hk z hz
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have a1 := h1 σ σ0 σ1 o k hk z hz
  have a2 := h2 σ σ0 σ1 o k hk z hz
  have a3 := h2 0 le_rfl Sg0 o k hk z hz
  have a4 := h3 σ σ0 σ1 o k hk z hz
  have θX := hX σ σ0 σ1
  obtain ⟨t, htt⟩ : ∃ t, t = S / (K : ℝ) := ⟨_, rfl⟩
  have Kt : (K : ℝ) * t = S := by rw [htt]; field_simp
  rw [← htt] at ht a1 a2 a3 a4 ⊢
  obtain ⟨t0, t1⟩ := ht
  have kt : (k : ℝ) * t ≤ S := by rw [← Kt]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) t0.le
  rw [Eo_da P h hT σ S0.le t0.le t1 kt l0 cp hp hl _ o z, Eo_da P h hT 0 S0.le t0.le t1 kt l0 cp hp hl _ o z]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = th E α T P σ := ⟨_, rfl⟩
  have a1' : |Eo L α T P σ t k o (fun _ => 1) z - Eo L α T P 0 t k o (fun _ => 1) z - t ^
      2 * (θ * (L z.1 - L (fl L (k * t) z).1))| ≤ δ / 4 * t ^ 2 := by
    rw [hθ, th]; exact a1
  rw [← hθ] at θX ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = (fl L (k * t) z).1 := ⟨_, rfl⟩
  rw [← hq] at a1' a2 a3 a4
  obtain ⟨A₁, h1⟩ : ∃ A₁, A₁ = Eo L α T P σ t k o (fun _ => 1) z := ⟨_, rfl⟩
  obtain ⟨A₂, h2⟩ : ∃ A₂, A₂ = Eo L α T P 0 t k o (fun _ => 1) z := ⟨_, rfl⟩
  obtain ⟨B₁, h3⟩ : ∃ B₁, B₁ = Eo L α T P σ t k o (fun y => p y.1) z := ⟨_, rfl⟩
  obtain ⟨B₂, h4⟩ : ∃ B₂, B₂ = Eo L α T P 0 t k o (fun y => p y.1) z := ⟨_, rfl⟩
  obtain ⟨C₁, h5⟩ : ∃ C₁, C₁ = Eo L α T P σ t k o (fun y => L y.1 - m₀) z := ⟨_, rfl⟩
  rw [← h1, ← h2] at a1' ⊢
  rw [← h3] at a2 ⊢
  rw [← h4] at a3 ⊢
  rw [← h5] at a4 ⊢
  have e : A₁ + t ^ 2 * (B₁ + θ * C₁) - (A₂ + t ^ 2 * (B₂ + 0 * Eo L α T P 0 t k o (fun y => L y.1 - m₀) z)) - t ^
      2 * θ * (L z.1 - m₀) =
      (A₁ - A₂ - t ^ 2 * (θ * (L z.1 - L q))) + t ^ 2 * ((B₁ - p q) - (B₂ - p q) + θ * (C₁ - (L q - m₀))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  have k1 : |θ * (C₁ - (L q - m₀))| ≤ δ / 4 := by
    rw [abs_mul]
    calc _ ≤ X * (δ / (4 * (X + 1))) := mul_le_mul θX a4 (abs_nonneg _) X0
      _ = δ / 4 * (X / (X + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have k2 : |(B₁ - p q) - (B₂ - p q) + θ * (C₁ - (L q - m₀))| ≤ 3 * (δ / 4) := by
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add a2 a3)) k1).trans (le_of_eq (by ring)))
  have := mul_le_mul_of_nonneg_left k2 (sq_nonneg t)
  linarith

/-- The growth of the noise share of the density of the steps. -/
theorem grow_q (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg : ℝ} (S0 : 0 ≤ S)
    (Sg0 : 0 ≤ Sg)
    (l0 : 0 ≤ lam) (cp : Continuous p) (Ap0 : 0 ≤ Ap) (Al0 : 0 ≤ Al) (hp : ∀ x, |p x| ≤ Ap * wt lam x)
        (hl : ∀ x, |L x - m₀| ≤ Al * wt lam x) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ (o : Option J) (k : ℕ), k * t ≤ S → ∀ z : Phase E,
      |Eo L α T P σ t k o (fun y => da L p m₀ (th E α T P σ) t y.1) z - Eo L α T P 0 t k o (fun y => da L p m₀ 0 t y.1) z -
        t ^ 2 * th E α T P σ * (L z.1 - m₀)| ≤ t ^ 2 * (A * exp (B * ‖z.1‖)) := by
  have cL := h.smooth.continuous
  obtain ⟨X, X0, hX⟩ := th_bd (E := E) α T P Sg
  obtain ⟨A₁, B₁, A1, B1, H1⟩ := noise_grow P (α := α) (T := T) h hD hT S0 Sg0
  obtain ⟨A₂, B₂, A2, B2, H2⟩ := Eo_bd P (α := α) (T := T) h hT (Sg := Sg) S0 l0
  refine ⟨A₁ + 2 * (Ap * A₂) + X * (Al * A₂) + X * Al, B₁ + B₂ + lam, by positivity, by
      positivity, fun σ σ0 σ1 t t0 t1 o k kt z => ?_⟩
  rw [Eo_da P h hT σ S0 t0 t1 kt l0 cp hp hl _ o z, Eo_da P h hT 0 S0 t0 t1 kt l0 cp hp hl _ o z]
  have a1 := H1 σ σ0 σ1 t t0 t1 o k kt z
  have σ' : |σ| ≤ Sg := by rwa [abs_of_nonneg σ0]
  have z' : |(0 : ℝ)| ≤ Sg := by rwa [abs_zero]
  have a2 := (H2 σ σ' t t0 t1 k kt o (fun y => p y.1) (cp.measurable.comp measurable_fst) Ap (fun y => hp y.1) z).2
  have a3 := (H2 0 z' t t0 t1 k kt o (fun y => p y.1) (cp.measurable.comp measurable_fst) Ap (fun y => hp y.1) z).2
  have a4 :=
      (H2 σ σ' t t0 t1 k kt o (fun y => L y.1 - m₀) ((cL.measurable.sub_const _).comp measurable_fst) Al (fun y => hl y.1) z).2
  have a5 := hl z.1
  have θX := hX σ σ0 σ1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = th E α T P σ := ⟨_, rfl⟩
  rw [← hθ] at θX ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = exp ((B₁ + B₂ + lam) * ‖z.1‖) := ⟨_, rfl⟩
  have nz := norm_nonneg z.1
  have w1 : exp (B₁ * ‖z.1‖) ≤ w := by rw [hw]; exact exp_le_exp.mpr (by nlinarith [mul_nonneg B2 nz, mul_nonneg l0 nz])
  have w2 : exp (B₂ * ‖z.1‖) ≤ w := by rw [hw]; exact exp_le_exp.mpr (by nlinarith [mul_nonneg B1 nz, mul_nonneg l0 nz])
  have w3 : wt lam z.1 ≤ w := by rw [hw]; exact exp_le_exp.mpr (by nlinarith [mul_nonneg B1 nz, mul_nonneg B2 nz])
  have w0 : 0 ≤ w := by rw [hw]; exact (exp_pos _).le
  rw [← hw]
  obtain ⟨A₃, h1⟩ : ∃ A₃, A₃ = Eo L α T P σ t k o (fun _ => 1) z := ⟨_, rfl⟩
  obtain ⟨A₄, h2⟩ : ∃ A₄, A₄ = Eo L α T P 0 t k o (fun _ => 1) z := ⟨_, rfl⟩
  obtain ⟨B₃, h3⟩ : ∃ B₃, B₃ = Eo L α T P σ t k o (fun y => p y.1) z := ⟨_, rfl⟩
  obtain ⟨B₄, h4⟩ : ∃ B₄, B₄ = Eo L α T P 0 t k o (fun y => p y.1) z := ⟨_, rfl⟩
  obtain ⟨C₁, h5⟩ : ∃ C₁, C₁ = Eo L α T P σ t k o (fun y => L y.1 - m₀) z := ⟨_, rfl⟩
  rw [← h1, ← h2] at a1 ⊢
  rw [← h3] at a2 ⊢
  rw [← h4] at a3 ⊢
  rw [← h5] at a4 ⊢
  have e : A₃ + t ^ 2 * (B₃ + θ * C₁) - (A₄ + t ^ 2 * (B₄ + 0 * Eo L α T P 0 t k o (fun y => L y.1 - m₀) z)) - t ^
      2 * θ * (L z.1 - m₀) =
      (A₃ - A₄) + t ^ 2 * (B₃ - B₄ + θ * C₁ - θ * (L z.1 - m₀)) := by ring
  rw [e]
  have b1 : |A₃ - A₄| ≤ t ^ 2 * (A₁ * w) :=
      a1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w1 A1) (sq_nonneg t))
  have b2 : |B₃| ≤ Ap * A₂ * w := a2.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left w2 (by positivity))
  have b3 : |B₄| ≤ Ap * A₂ * w := a3.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left w2 (by positivity))
  have b4 : |θ * C₁| ≤ X * (Al * A₂) * w := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul θX (a4.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left w2 (by positivity))) (abs_nonneg _) X0
  have b5 : |θ * (L z.1 - m₀)| ≤ X * Al * w := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul θX (a5.trans (mul_le_mul_of_nonneg_left w3 Al0)) (abs_nonneg _) X0
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  have k : |B₃ - B₄ + θ * C₁ - θ * (L z.1 - m₀)| ≤ Ap * A₂ * w + Ap * A₂ * w + X * (Al * A₂) * w + X * Al * w :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b2 b3)) b4)) b5)
  have := mul_le_mul_of_nonneg_left k (sq_nonneg t)
  calc _ ≤ t ^ 2 * (A₁ * w) + t ^ 2 * (Ap * A₂ * w + Ap * A₂ * w + X * (Al * A₂) * w + X * Al * w) := add_le_add b1 this
    _ = _ := by ring

end dens

/-! ### The records -/

section records

variable {lam : ℝ}

/-- The bias theorem in terms of the density, for functions that are bounded by a multiple of the weight. -/
theorem bias_a (h : Tame L m b M Γ γ) (l0 : 0 < lam) {S t σ ε : ℝ} {ν : Measure E} {a : J → E → ℝ}
    (ha : ∀ j, Pot L S lam (src L (fw (α j) (T j)) S) (a j))
    (hb : ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) → |∫ y, f y ∂ν - ∫ y,
        f y ∂pos L - t ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
      nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * t ^ 2) {A : ℝ} (A0 : 0 < A) {f : E → ℝ} (mf : Measurable f)
          (hf : ∀ x, |f x| ≤ A * wt lam x) :
    |∫ y, f y ∂ν - ∫ y, da L (fun x => ∑ j, P.real {j} * a j x) (∫ y, L y ∂pos L) (th E α T P σ) t y * f y ∂pos
        L| ≤ A * ε * t ^ 2 := by
  have mg : Measurable fun x => A⁻¹ * f x := mf.const_mul _
  have hg : ∀ x, |A⁻¹ * f x| ≤ wt lam x := fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0]; exact hf x
  have r := hb _ mg hg
  have i1 := pos_int h mg (A := 1) fun x => by rw [one_mul]; exact hg x
  obtain ⟨i3, e3⟩ := covL_eq h l0 mg (A := 1) fun x => by rw [one_mul]; exact hg x
  have i4 := fun j => (pot_int h (ha j) mg hg).2
  obtain ⟨m₀, hm⟩ : ∃ m₀, m₀ = ∫ y, L y ∂pos L := ⟨_, rfl⟩
  rw [← hm] at i3 e3 ⊢
  have e4 : ∀ x, da L (fun x => ∑ j, P.real {j} * a j x) m₀ (th E α T P σ) t x * (A⁻¹ * f x) =
      A⁻¹ * f x + t ^ 2 * (∑ j, P.real {j} * (a j x * (A⁻¹ * f x)) + th E α T P σ * ((L x - m₀) * (A⁻¹ * f x))) := fun x => by
    rw [da, add_mul, one_mul, mul_assoc, add_mul, Finset.sum_mul, mul_assoc]
    simp only [mul_assoc]
  have e5 : ∫ y, da L (fun x => ∑ j, P.real {j} * a j x) m₀ (th E α T P σ) t y * (A⁻¹ * f y) ∂pos L =
      ∫ y,
          A⁻¹ * f y ∂pos L + t ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * (A⁻¹ * f x) ∂pos L + th E α T P σ * covL L fun x =>
              A⁻¹ * f x) := by
    simp only [e4]
    have i5 : Integrable (fun x => ∑ j, P.real {j} * (a j x * (A⁻¹ * f x))) (pos L) := integrable_finsetSum _ fun j _ =>
        (i4 j).const_mul _
    have i6 : Integrable (fun x => ∑ j, P.real {j} * (a j x * (A⁻¹ * f x)) + th E α T P σ * ((L x - m₀) * (A⁻¹ * f x)))
        (pos L) :=
      i5.add (i3.const_mul _)
    rw [integral_add i1 (i6.const_mul _), integral_const_mul (t ^ 2), integral_add i5 (i3.const_mul _),
      integral_finsetSum _ fun j _ => (i4 j).const_mul _, integral_const_mul (th E α T P σ), e3]
    congr 3
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have e6 : ∫ y, da L (fun x => ∑ j, P.real {j} * a j x) m₀ (th E α T P σ) t y * (A⁻¹ * f y) ∂pos L =
      A⁻¹ * ∫ y, da L (fun x => ∑ j, P.real {j} * a j x) m₀ (th E α T P σ) t y * f y ∂pos L := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by simp only []; ring)
  rw [← th, sub_sub, ← e5, e6, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0] at r
  exact r.trans (le_of_eq (by ring))

/-- **The mean of `f` at a record** as a function of the start: the position after `n` steps with random choices, possibly
one more step with the scheme `o`, and a drift of arc `r h`. -/
noncomputable def rc (L : E → ℝ) (α : J → ℝ) (T : J → List Sub) (P : Measure J) [IsProbabilityMeasure P] (S : ℝ) (K : ℕ)
    (σ : ℝ) (n : ℕ) (o : Option J)
    (r : ℝ) (f : E → ℝ) (x : E) : ℝ := ∫ θ, f (wP L σ (wf α T (S / K) (S / K * r) o) n (x, θ)) ∂nu E P

variable {S t s : ℝ} {n : ℕ} {o : Option J}

theorem rc_bd (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hn : (n + o.toList.length : ℕ) * t ≤ S) (l0 : 0 ≤ lam) {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    (Measurable fun x => ∫ θ, f (wP L σ (wf α T t s o) n (x, θ)) ∂nu E P) ∧
      ∀ x, (∀ θ, |f (wP L σ (wf α T t s o) n (x, θ))| ≤ exp (lam * (S + 2)) * wt lam x) ∧
        |∫ θ, f (wP L σ (wf α T t s o) n (x, θ)) ∂nu E P| ≤ exp (lam * (S + 2)) * wt lam x := by
  have mm := (meas_w h σ (wf α T t s o) n).2.1
  refine ⟨((mf.comp mm).stronglyMeasurable.integral_prod_right' (ν := nu E P)).measurable, fun x => ?_⟩
  have pt : ∀ θ, |f (wP L σ (wf α T t s o) n (x, θ))| ≤ exp (lam * (S + 2)) * wt lam x := fun θ => by
    have ad := (wb_ad (α := α) (T := T) hT t0 t1 s0 s1 o (l := ch n θ.2.1) (S := S) (by rw [ch_len]; exact hn)).2
    have b : ‖wP L σ (wf α T t s o) n (x, θ)‖ ≤ ‖x‖ + (S + 2) := rn_norm ad.d θ.2.2 (x, θ.1)
    refine (hf _).trans ?_
    rw [wt, wt, ← exp_add]
    exact exp_le_exp.mpr (by nlinarith)
  refine ⟨pt, ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := nu E P) (f := fun θ => f (wP L σ (wf α T t s o) n (x, θ))) (.of_forall pt)
  rwa [probReal_univ, mul_one] at this

/-- The exchange of the ends for a record. -/
theorem rc_exch (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hn : (n + o.toList.length : ℕ) * t ≤ S) (l0 : 0 ≤ lam) {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x)
        {a : E → ℝ}
    (ma : Measurable a) {A : ℝ} (hA : ∀ x, |a x| ≤ A * wt lam x) :
    Integrable (fun y => adj (nu E P) (wP L σ (wb α T t s o) n) (wW L σ (wb α T t s o) n) a y * f y) (pos L) ∧
      ∫ x, a x * ∫ θ, f (wP L σ (wf α T t s o) n (x, θ)) ∂nu E P ∂pos L =
        ∫ y, adj (nu E P) (wP L σ (wb α T t s o) n) (wW L σ (wb α T t s o) n) a y * f y ∂pos L := by
  haveI := h.prob
  obtain ⟨-, m1, m2⟩ := meas_w h σ (wb α T t s o) n
  have m3 := (meas_w h σ (wf α T t s o) n).2.1
  obtain ⟨-, B⟩ := rc_bd P (α := α) (T := T) h hT σ t0 t1 s0 s1 hn l0 mf hf
  have i0 : Integrable (fun x => A * exp (lam * (S + 2)) * wt (2 * lam) x) (pos L) := (h.expint (2 * lam)).const_mul _
  have i : Integrable (fun p : E × (Dir E × ((ℕ → J) × (ℕ → E))) => f (wP L σ (wf α T t s o) n p) * a p.1)
      ((pos L).prod (nu E P)) := by
    refine (i0.comp_fst (nu E P)).mono' ((mf.comp m3).mul (ma.comp measurable_fst)).aestronglyMeasurable
        (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have w := (wt_pos lam p.1).le
    calc _ ≤ (exp (lam * (S + 2)) * wt lam p.1) * (A * wt lam p.1) :=
           mul_le_mul ((B p.1).1 p.2) (hA p.1) (abs_nonneg _) (by positivity)
      _ = A * exp (lam * (S + 2)) * (wt lam p.1 * wt lam p.1) := by ring
      _ = _ := by rw [wt, wt, ← exp_add]; congr 2; ring
  obtain ⟨-, r2, r3⟩ := two_pair m1 m3 m2 (fun G mG => rev_w P h σ (wb_rev (fun j => (hT j).pal) t s o) n mG) ma mf i
  exact ⟨r2, r3⟩

/-- The adjoint of a record. -/
theorem adj_rc (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) (S0 : 0 ≤ S) (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ s)
    (s1 : s ≤ 1)
    (hn : (n + o.toList.length : ℕ) * t ≤ S) (l0 : 0 ≤ lam) {a : E → ℝ} (ma : Measurable a) {A : ℝ}
        (hA : ∀ x, |a x| ≤ A * wt lam x) (y : E) :
    Integrable (fun u : Dir E => exp (L y - L (y + s • (u : E))) * Eo L α T P σ t (n + o.toList.length) o (fun z => a z.1)
        (y + s • (u : E), u)) (unif E) ∧
      adj (nu E P) (wP L σ (wb α T t s o) n) (wW L σ (wb α T t s o) n) a y =
        ∫ u, exp (L y - L (y + s • (u : E))) * Eo L α T P σ t (n + o.toList.length) o (fun z => a z.1) (y + s • (u : E), u)
            ∂unif E := by
  have ga : Gr fun z : Phase E => a z.1 := gr_fst ma l0 hA
  have gE := Eo_gr P h hT σ S0 t0 t1 hn ga o
  have ad0 : Ad 1 [Sub.drift s] := ⟨by simpa [darc, abs_of_nonneg s0] using s1, by simp [karc], by simp [karc]⟩
  constructor
  · refine (gr_dir (Ew_gr h 0 ad0 gE) y).2.congr (.of_forall fun u => ?_)
    have := Ew_first h 0 s ad0 gE y u
    rw [Ew_nil] at this
    exact this
  · have ad : ∀ c : ℕ → J, Ad (S + 2) (wb α T t s o (ch n c)) := fun c =>
      (wb_ad (α := α) (T := T) hT t0 t1 s0 s1 o (l := ch n c) (S := S) (by rw [ch_len]; exact hn)).1
    have e := (mean_w P h σ (S := S + 2) (by linarith) ad ga y).2
    refine Eq.trans e (integral_congr_ae (.of_forall fun u => ?_))
    simp only
    rw [Eo, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun c => ?_)
    have e2 : wb α T t s o (ch n c) = .drift s :: xn α T t (n + o.toList.length) (ex o c) := by rw [wb, xn, ch_ex]
    have a2 := ad c
    simp only
    rw [e2] at a2 ⊢
    exact Ew_first h σ s a2 ga y u

end records

section drift

variable {s t A₁ B₁ Al lam X c m₀ g₀ : ℝ}

/-- The growth after the first drift. -/
theorem drift_grow (h : Tame L m b M Γ γ) (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) (A1 : 0 ≤ A₁) (B1 : 0 ≤ B₁) (Al0 : 0 ≤ Al)
    (l0 : 0 ≤ lam)
    (X0 : 0 ≤ X) (hl : ∀ x, |L x - m₀| ≤ Al * wt lam x) (hc : |c| ≤ t ^ 2 * X) (hg₀ : g₀ = ‖scr L 0‖ + M) (y : E) (u : Dir E)
        {D : ℝ}
    (hD : |D - c * (L (y + s • (u : E)) - m₀)| ≤ t ^ 2 * (A₁ * exp (B₁ * ‖y + s • (u : E)‖))) :
    |exp (L y - L (y + s • (u : E))) * D - c * (L y - m₀)| ≤
      t ^ 2 * ((A₁ * exp (B₁ + g₀) + X * ((Al + 1) * exp (2 * g₀))) * exp ((B₁ + 2 * M + lam) * ‖y‖)) := by
  have M0 := h.M0
  have t0 := s0.trans st
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have nz := norm_nonneg y
  have ny : ‖y + s • (u : E)‖ ≤ ‖y‖ + 1 := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg s0]; exact st.trans t1
  obtain ⟨G, hG⟩ : ∃ G, G = ‖scr L 0‖ + M * (‖y‖ + 1) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; have := norm_nonneg (scr L 0); positivity
  have eG : G = g₀ + M * ‖y‖ := by rw [hG, hg₀]; ring
  refine (drift_pt h s0 st t1 y u D m₀ c hG).trans ?_
  have a2 : exp (B₁ * ‖y + s • (u : E)‖) ≤ exp (B₁ * (‖y‖ + 1)) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ny B1)
  have a3 := hl y
  have a4 := one_le_wt l0 y
  have a5 : G ≤ exp G := by linarith [add_one_le_exp G]
  have n1 := mul_nonneg M0.le nz
  have n2 := mul_nonneg l0 nz
  have n3 := mul_nonneg B1 nz
  have k1 : exp G * |D - c * (L (y + s • (u : E)) - m₀)| ≤ t ^ 2 * (A₁ * exp (B₁ + g₀) * exp ((B₁ + 2 * M + lam) * ‖y‖)) := by
    have c1 : exp G * exp (B₁ * (‖y‖ + 1)) ≤ exp (B₁ + g₀) * exp ((B₁ + 2 * M + lam) * ‖y‖) := by
      rw [← exp_add, ← exp_add, eG]
      exact exp_le_exp.mpr (by linarith)
    calc _ ≤ exp G * (t ^ 2 * (A₁ * exp (B₁ * (‖y‖ + 1)))) :=
          mul_le_mul_of_nonneg_left (hD.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 A1) t2)) (exp_pos _).le
      _ = t ^ 2 * (A₁ * (exp G * exp (B₁ * (‖y‖ + 1)))) := by ring
      _ ≤ t ^ 2 * (A₁ * (exp (B₁ + g₀) * exp ((B₁ + 2 * M + lam) * ‖y‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 A1) t2
      _ = _ := by ring
  have k2 : |c| * (t * (G * exp G * (|L y - m₀| + 1))) ≤ t ^
      2 * (X * ((Al + 1) * exp (2 * g₀)) * exp ((B₁ + 2 * M + lam) * ‖y‖)) := by
    have c1 : G * exp G * (|L y - m₀| + 1) ≤ exp G * exp G * ((Al + 1) * wt lam y) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right a5 (exp_pos _).le) ?_ (by positivity) (by positivity)
      rw [add_mul, one_mul]; exact add_le_add a3 a4
    have c2 : exp G * exp G * wt lam y ≤ exp (2 * g₀) * exp ((B₁ + 2 * M + lam) * ‖y‖) := by
      rw [wt, ← exp_add, ← exp_add, ← exp_add, eG]
      exact exp_le_exp.mpr (by linarith)
    have c0 : 0 ≤ G * exp G * (|L y - m₀| + 1) := by positivity
    calc _ ≤ t ^ 2 * X * (1 * (G * exp G * (|L y - m₀| + 1))) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_right t1 c0) (mul_nonneg t0 c0) (by positivity)
      _ ≤ t ^ 2 * X * (exp G * exp G * ((Al + 1) * wt lam y)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left c1 (by positivity)
      _ = t ^ 2 * X * ((Al + 1) * (exp G * exp G * wt lam y)) := by ring
      _ ≤ t ^ 2 * X * ((Al + 1) * (exp (2 * g₀) * exp ((B₁ + 2 * M + lam) * ‖y‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c2 (by positivity)) (by positivity)
      _ = _ := by ring
  exact (add_le_add k1 k2).trans (le_of_eq (by ring))

/-- The size after the first drift on a ball. -/
theorem drift_small (h : Tame L m b M Γ γ) (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) (Al0 : 0 ≤ Al) (l0 : 0 ≤ lam)
    (X0 : 0 ≤ X) (hl : ∀ x, |L x - m₀| ≤ Al * wt lam x) (hc : |c| ≤ t ^ 2 * X) (hg₀ : g₀ = ‖scr L 0‖ + M) {R GR δ : ℝ}
        (hGR : GR = g₀ + M * R)
    (hZ : X * (GR * exp GR * (Al * exp (lam * R) + 1)) * t ≤ δ / 2) {y : E} (hy : ‖y‖ ≤ R) (u : Dir E) {D : ℝ}
    (hD : |D - c * (L (y + s • (u : E)) - m₀)| ≤ t ^ 2 * (δ / (2 * exp GR))) :
    |exp (L y - L (y + s • (u : E))) * D - c * (L y - m₀)| ≤ t ^ 2 * δ := by
  have M0 := h.M0
  have t0 := s0.trans st
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have nz := norm_nonneg y
  obtain ⟨G, hG⟩ : ∃ G, G = ‖scr L 0‖ + M * (‖y‖ + 1) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; have := norm_nonneg (scr L 0); positivity
  have GG : G ≤ GR := by
    have := mul_le_mul_of_nonneg_left hy M0.le
    rw [hG, hGR, hg₀]; linarith
  refine (drift_pt h s0 st t1 y u D m₀ c hG).trans ?_
  have k1 : exp G * |D - c * (L (y + s • (u : E)) - m₀)| ≤ t ^ 2 * (δ / 2) := by
    calc _ ≤ exp GR * (t ^ 2 * (δ / (2 * exp GR))) := mul_le_mul (exp_le_exp.mpr GG) hD (abs_nonneg _) (exp_pos _).le
      _ = _ := by field_simp
  have k2 : |c| * (t * (G * exp G * (|L y - m₀| + 1))) ≤ t ^ 2 * (δ / 2) := by
    have a3 : |L y - m₀| ≤ Al * exp (lam * R) := (hl y).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy l0)) Al0)
    have c1 : G * exp G * (|L y - m₀| + 1) ≤ GR * exp GR * (Al * exp (lam * R) + 1) :=
      mul_le_mul (mul_le_mul GG (exp_le_exp.mpr GG) (exp_pos _).le (G0.trans GG)) (by linarith) (by positivity)
        (mul_nonneg (G0.trans GG) (exp_pos _).le)
    calc _ ≤ t ^ 2 * X * (t * (GR * exp GR * (Al * exp (lam * R) + 1))) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_left c1 t0) (by positivity) (by positivity)
      _ = t ^ 2 * (X * (GR * exp GR * (Al * exp (lam * R) + 1)) * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ t2
  exact (add_le_add k1 k2).trans (le_of_eq (by ring))

/-- A bound of a mean over the direction from a bound at every direction. -/
theorem mean_pt {e F₁ F₀ : Dir E → ℝ} {D₁ D₀ c C : ℝ} (j1 : Integrable (fun u => e u * F₁ u) (unif E))
    (j0 : Integrable (fun u => e u * F₀ u) (unif E)) (q1 : D₁ = ∫ u, e u * F₁ u ∂unif E) (q0 : D₀ = ∫ u, e u * F₀ u ∂unif E)
    (hC : ∀ u, |e u * (F₁ u - F₀ u) - c| ≤ C) : |D₁ - D₀ - c| ≤ C := by
  have j2 : Integrable (fun u => e u * F₁ u - e u * F₀ u) (unif E) := j1.sub j0
  have e0 : ∫ _ : Dir E, c ∂unif E = c := by rw [integral_const, probReal_univ, one_smul]
  have e1 : ∫ u, (e u * (F₁ u - F₀ u) - c) ∂unif E = D₁ - D₀ - c := by
    have e2 : ∀ u, e u * (F₁ u - F₀ u) - c = (e u * F₁ u - e u * F₀ u) - c := fun u => by ring
    simp only [e2]
    rw [integral_sub j2 (integrable_const _), integral_sub j1 j0, e0, ← q1, ← q0]
  have := norm_integral_le_of_norm_le_const (μ := unif E) (C := C) (f := fun u => e u * (F₁ u - F₀ u) - c) (.of_forall hC)
  rw [probReal_univ, mul_one, e1] at this
  exact this

end drift

section main

variable {S Sg lam : ℝ}

/-- **The noise share of a record** as the integral of the test function against a density `H`, which is a mean over the
direction. -/
theorem rcd_dens (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (S0 : 0 ≤ S) (l0 : 0 < lam) {p : E → ℝ} {Ap Al m₀ : ℝ}
    (cp : Continuous p)
    (hp : ∀ x, |p x| ≤ Ap * wt lam x) (hm : m₀ = ∫ y, L y ∂pos L) (hl : ∀ x, |L x - m₀| ≤ Al * wt lam x) (σ θ : ℝ) {t s : ℝ}
        (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) {n k : ℕ} {o : Option J} (hk : k = n + o.toList.length) (kt : k * t ≤ S) {f : E → ℝ}
    (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    ∃ H : E → ℝ,
        (∀ y C,
            (∀ u : Dir E,
                |exp (L y - L (y + s • (u : E))) * (Eo L α T P σ t k o (fun z => da L p m₀ θ t z.1) (y + s • (u : E), u) -
        Eo L α T P 0 t k o (fun z => da L p m₀ 0 t z.1) (y + s • (u : E), u)) - t ^ 2 * θ * (L y - m₀)| ≤ C) → |H y| ≤ C) ∧
      ∫ y, H y * f y ∂pos L = ∫ x, da L p m₀ θ t x * ∫ ω, f (wP L σ (wf α T t s o) n (x, ω)) ∂nu E P ∂pos L -
        ∫ x, da L p m₀ 0 t x * ∫ ω, f (wP L 0 (wf α T t s o) n (x, ω)) ∂nu E P ∂pos L - t ^ 2 * (θ * covL L f) := by
  have cL := h.smooth.continuous
  subst hk
  have mda : ∀ θ : ℝ, Measurable (da L p m₀ θ t) := fun θ => by
    have c : Continuous (da L p m₀ θ t) := continuous_const.add
        (continuous_const.mul (cp.add (continuous_const.mul (cL.sub continuous_const))))
    exact c.measurable
  have bda : ∀ θ : ℝ, ∀ x, |da L p m₀ θ t x| ≤ (1 + (Ap + |θ| * Al)) * wt lam x := fun θ x => by
    have w1 := one_le_wt l0.le x
    have e : |p x + θ * (L x - m₀)| ≤ (Ap + |θ| * Al) * wt lam x := by
      rw [add_mul, mul_assoc]
      refine (abs_add_le _ _).trans (add_le_add (hp x) ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hl x) (abs_nonneg _)
    have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
    calc |da L p m₀ θ t x| ≤ |(1 : ℝ)| + |t ^ 2 * (p x + θ * (L x - m₀))| := abs_add_le _ _
      _ ≤ 1 * wt lam x + (Ap + |θ| * Al) * wt lam x := by
        rw [abs_one, one_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
        exact add_le_add w1 ((mul_le_of_le_one_left (abs_nonneg _) t2).trans e)
      _ = _ := by ring
  obtain ⟨i1, y1⟩ := rc_exch P (α := α) (T := T) h hT σ t0 t1 s0 s1 kt l0.le mf hf (mda θ) (bda θ)
  obtain ⟨i0, y0⟩ := rc_exch P (α := α) (T := T) h hT 0 t0 t1 s0 s1 kt l0.le mf hf (mda 0) (bda 0)
  obtain ⟨i3, e3⟩ := covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x
  have adj1 := adj_rc P (α := α) (T := T) h hT σ S0 t0 t1 s0 s1 kt l0.le (mda θ) (bda θ)
  have adj0 := adj_rc P (α := α) (T := T) h hT 0 S0 t0 t1 s0 s1 kt l0.le (mda 0) (bda 0)
  rw [← hm] at i3 e3
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = adj (nu E P) (wP L σ (wb α T t s o) n) (wW L σ (wb α T t s o) n) (da L p m₀ θ t) := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = adj (nu E P) (wP L 0 (wb α T t s o) n) (wW L 0 (wb α T t s o) n) (da L p m₀ 0 t) := ⟨_, rfl⟩
  rw [← hD₁] at i1 y1 adj1
  rw [← hD₀] at i0 y0 adj0
  refine ⟨fun y => D₁ y - D₀ y - t ^ 2 * θ * (L y - m₀), fun y C hC => mean_pt (adj1 y).1 (adj0 y).1 (adj1 y).2 (adj0 y).2 hC,
      ?_⟩
  rw [y1, y0]
  have e : ∀ y, (D₁ y - D₀ y - t ^ 2 * θ * (L y - m₀)) * f y = D₁ y * f y - D₀ y * f y - t ^ 2 * θ * ((L y - m₀) * f y) :=
      fun y => by ring
  simp only [e]
  have i10 : Integrable (fun y => D₁ y * f y - D₀ y * f y) (pos L) := i1.sub i0
  rw [integral_sub i10 (i3.const_mul _), integral_sub i1 i0, integral_const_mul, e3]; ring

/-- **The noise shift of the records.** If the bias of the stationary laws has the expansion of `prop:noisy-scheme`(ii), then
the noise shifts the means of all records by `κ̄ η Cov(f, L)` up to `o(h²)`, uniformly in the number of steps, the scheme of
the last step, the drift, the noise level and the test function. -/
theorem record_shift (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg)
    (l0 : 0 < lam) {μ : ℕ → ℝ → Measure E} {a : J → E → ℝ} (ha : ∀ j, Pot L S lam (src L (fw (α j) (T j)) S) (a j))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
        nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option J), n + o.toList.length ≤ K → ∀ r, 0 ≤ r → r ≤ 1 →
      ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, rc L α T P S K σ n o r f x ∂μ K σ - ∫ x, rc L α T P S K 0 n o r f x ∂μ K 0 -
          (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2 := by
  haveI := h.prob
  have M0 := h.M0
  have cL := h.smooth.continuous
  have pp := pot_mean P h l0 ha
  obtain ⟨p, hpp⟩ : ∃ p : E → ℝ, p = fun x => ∑ j, P.real {j} * a j x := ⟨_, rfl⟩
  rw [← hpp] at pp
  obtain ⟨m₀, hm⟩ : ∃ m₀, m₀ = ∫ y, L y ∂pos L := ⟨_, rfl⟩
  obtain ⟨Ap, hp⟩ := pp.bd
  have Ap0 : 0 ≤ Ap := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hp 0)) (wt_pos _ _)
  obtain ⟨Al, Al0, hl⟩ := L0_growth h l0
  rw [← hm] at hl
  obtain ⟨X, X0, hX⟩ := th_bd (E := E) α T P Sg
  obtain ⟨A₁, B₁, A1, B1, H1⟩ := grow_q P (α := α) (T := T) h hD hT S0.le Sg0 l0.le pp.cont Ap0 Al0.le hp hl
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = ‖scr L 0‖ + M := ⟨_, rfl⟩
  have g0 : 0 ≤ g₀ := by rw [hg₀]; have := norm_nonneg (scr L 0); positivity
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = A₁ * exp (B₁ + g₀) + X * ((Al + 1) * exp (2 * g₀)) := ⟨_, rfl⟩
  have A2 : 0 ≤ A₂ := by rw [hA₂]; positivity
  obtain ⟨R, δ, R0, δ0, Ht⟩ := tail h (lam := lam) (B := B₁ + 2 * M + lam) A2 (half_pos ε0)
  obtain ⟨GR, hGR⟩ : ∃ GR, GR = g₀ + M * R := ⟨_, rfl⟩
  have GR0 : 0 ≤ GR := by rw [hGR]; positivity
  obtain ⟨Ag, hAg⟩ : ∃ Ag, Ag = exp (lam * (S + 2)) := ⟨_, rfl⟩
  have Ag0 : 0 < Ag := by rw [hAg]; exact exp_pos _
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X * (GR * exp GR * (Al * exp (lam * R) + 1)) := ⟨_, rfl⟩
  filter_upwards [(tend_step S0).eventually ev_unit, eventually_gt_atTop 0, hb (ε / (4 * Ag)) (by positivity),
    near_q P (α := α) (T := T) h hD hT S0 Sg0 (R := R + 1) (by linarith) l0.le pp.cont hp hl (δ := δ / (2 * exp GR))
        (by positivity),
    (tend_step S0).eventually (ev_mul Z (ε := δ / 2) (by positivity))] with K ht K0 hbK hnK hZK σ σ0 σ1 n o hn r r0 r1 f mf hf
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have b1 := hbK σ σ0 σ1
  have b0 := hbK 0 le_rfl Sg0
  have n1 := hnK σ σ0 σ1 o (n + o.toList.length) hn
  have θX := hX σ σ0 σ1
  simp only [rc]
  obtain ⟨t, htt⟩ : ∃ t, t = S / (K : ℝ) := ⟨_, rfl⟩
  have Kt : (K : ℝ) * t = S := by rw [htt]; field_simp
  rw [← htt] at ht b1 b0 n1 hZK ⊢
  obtain ⟨t0, t1⟩ := ht
  have kt : ((n + o.toList.length : ℕ) : ℝ) * t ≤ S := by
    rw [← Kt]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) t0.le
  obtain ⟨s, hs⟩ : ∃ s, s = t * r := ⟨_, rfl⟩
  rw [← hs]
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have st : s ≤ t := by rw [hs]; exact mul_le_of_le_one_right t0.le r1
  have s1 := st.trans t1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = th E α T P σ := ⟨_, rfl⟩
  have eθ : nn⁻¹ * σ ^ 2 / 12 * kb α T P = θ := by rw [hθ, th]
  -- the stationary laws
  obtain ⟨mσ, Bσ⟩ := rc_bd P (α := α) (T := T) h hT σ t0.le t1 s0 s1 kt l0.le mf hf
  obtain ⟨m0', B0'⟩ := rc_bd P (α := α) (T := T) h hT 0 t0.le t1 s0 s1 kt l0.le mf hf
  rw [← hAg] at Bσ B0'
  have x1 := bias_a P (α := α) (T := T) h l0 ha b1 Ag0 mσ fun x => (Bσ x).2
  have x0 := bias_a P (α := α) (T := T) h l0 ha b0 Ag0 m0' fun x => (B0' x).2
  rw [← hpp, ← hm, ← hθ] at x1
  rw [← hpp, ← hm, th_zero] at x0
  -- the density of the record
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have cθ : |t ^ 2 * θ| ≤ t ^ 2 * X := by
    rw [abs_mul, abs_of_nonneg t2]; exact mul_le_mul_of_nonneg_left (by rw [hθ]; exact θX) t2
  have G1 := H1 σ σ0 σ1 t t0.le t1 o _ kt
  rw [← hθ] at G1 n1
  obtain ⟨H, w, eH⟩ := rcd_dens P (α := α) (T := T) h hT S0.le l0 pp.cont hp hm hl σ θ t0.le t1 s0 s1 (o := o) (n := n) rfl kt
      mf hf
  have w1 : ∀ y, |H y| ≤ t ^ 2 * (A₂ * exp ((B₁ + 2 * M + lam) * ‖y‖)) := fun y => w y _ fun u => by
    rw [hA₂]
    exact drift_grow h s0 st t1 A1 B1 Al0.le l0.le X0 hl cθ hg₀ y u (G1 (y + s • (u : E), u))
  have w2 : ∀ y, ‖y‖ ≤ R → |H y| ≤ t ^ 2 * δ := fun y hy => w y _ fun u => by
    refine drift_small h s0 st t1 Al0.le l0.le X0 hl cθ hg₀ hGR (by rw [← hZ]; exact hZK) hy u (n1 (y + s • (u : E), u) ?_)
    refine (norm_add_le _ _).trans (add_le_add hy ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg s0]; exact s1
  have fin := Ht (t ^ 2) H t2 w1 w2 f hf
  rw [eH] at fin
  have eA : Ag * (ε / (4 * Ag)) = ε / 4 := by field_simp
  rw [eA] at x1 x0
  rw [eθ]
  obtain ⟨I₁, h1⟩ : ∃ I₁, I₁ = ∫ x, da L p m₀ θ t x * ∫ ω, f (wP L σ (wf α T t s o) n (x, ω)) ∂nu E P ∂pos L := ⟨_, rfl⟩
  obtain ⟨I₀, h0⟩ : ∃ I₀, I₀ = ∫ x, da L p m₀ 0 t x * ∫ ω, f (wP L 0 (wf α T t s o) n (x, ω)) ∂nu E P ∂pos L := ⟨_, rfl⟩
  obtain ⟨Y₁, h3⟩ : ∃ Y₁, Y₁ = ∫ x, ∫ ω, f (wP L σ (wf α T t s o) n (x, ω)) ∂nu E P ∂μ K σ := ⟨_, rfl⟩
  obtain ⟨Y₀, h4⟩ : ∃ Y₀, Y₀ = ∫ x, ∫ ω, f (wP L 0 (wf α T t s o) n (x, ω)) ∂nu E P ∂μ K 0 := ⟨_, rfl⟩
  rw [← h1] at x1 fin
  rw [← h0] at x0 fin
  rw [← h3] at x1 ⊢
  rw [← h4] at x0 ⊢
  have e : Y₁ - Y₀ - t ^ 2 * (θ * covL L f) = (Y₁ - I₁) - (Y₀ - I₀) + (I₁ - I₀ - t ^ 2 * (θ * covL L f)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add x1 x0)) fin).trans (le_of_eq (by ring)))

/-- **`prop:noisy-scheme`** for radial targets: uniform ergodicity, the bias of the stationary law, and the noise shift of
all records. -/
theorem noisy_scheme (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E)
    (hT : ∀ j, Stp (α j) (T j)) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : J → E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L α T S K σ P) (wt lam) C ρ M' (μ K σ) ∧ ∀ g : E ≃ₗᵢ[ℝ] E,
          (μ K σ).map g = μ K σ) ∧
      (∀ j, Pot L S lam (src L (fw (α j) (T j)) S) (a j)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option J), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 →
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L α T P S K σ n o r f x ∂μ K σ - ∫ x, rc L α T P S K 0 n o r f x ∂μ K 0 -
            (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3⟩ := radial_x P hrot h hD hT S0 Sg0 l0
  exact ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, fun ε ε0 => eventually_atTop.mp
    (record_shift P h (by omega) hT S0 Sg0 l0 h2 (fun ε ε0 => eventually_atTop.mpr (h3 ε ε0)) ε0)⟩

end main

end RTS.NmixScheme
