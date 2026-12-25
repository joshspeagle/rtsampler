import RTS.Bias.NoisySchemes.NoisyRandomStepDensity

/-!
# The noise shift of other splittings (paper: `prop:noisy-scheme`)

Every step of the refreshed chain draws one of finitely many steps, each with a kick of arc `α j` at both ends and a
palindromic inner word `T j`. End kicks that meet are one kick with one noise vector. `radial_x`: for a radial target in
dimension `D ≥ 3` the chains are uniformly ergodic, and the bias of the stationary law is `h² ∑ p_j ⟨a_j, f⟩ + κ̄ η Cov(f, L)
+ o(h²)` with `η = c σ² h²/12`, uniformly for bounded noise levels and over all test functions with the weight.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixMain

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord BiasPot BiasErgodic
open BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixMerge NmixLocal NmixNear NmixSum NmixChain NmixMinor NmixLimit
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (Gr gr_one nsrc along_one pw along int_cont)
open BiasNoise (Pot covL covL_eq pot_L L_growth L0_growth)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E]
  {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ} {α : J → ℝ} {T : J → List Sub} (P : Measure J) [IsProbabilityMeasure P]

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- A linear combination of two solutions. -/
theorem pot_lin (h : Tame L m b M Γ γ) {S lam : ℝ} (l0 : 0 < lam) {q q' a a' : E → ℝ} (ha : Pot L S lam q a)
    (ha' : Pot L S lam q' a') (θ : ℝ) :
    Pot L S lam (fun x => q x + θ * q' x) fun x => a x + θ * a' x := by
  obtain ⟨A, hA⟩ := ha.bd
  obtain ⟨A', hA'⟩ := ha'.bd
  have c : ∀ {g : E → ℝ}, Continuous g → ∀ x, Integrable (fun u : Dir E => g (fl L S (x, u)).1) (unif E) := fun {g} cg x =>
    int_cont (f := fun z => g (fl L S z).1) (cg.comp (continuous_fst.comp (cont_fl h S))) x
  have cc : Continuous fun x => a x + θ * a' x := ha.cont.add (continuous_const.mul ha'.cont)
  refine ⟨cc, ⟨A + |θ| * A', fun x => ?_⟩, fun x => ?_, ?_⟩
  · rw [add_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add (hA x) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA' x) (abs_nonneg _)
  · rw [int_Pk h S cc.measurable x, integral_add (c ha.cont x) ((c ha'.cont x).const_mul _), integral_const_mul,
      ← int_Pk h S ha.cont.measurable x, ← int_Pk h S ha'.cont.measurable x, ← ha.eq x, ← ha'.eq x]
    ring
  · have i := (pot_int h ha measurable_const (f := fun _ => 0) (fun x => by simpa using (wt_pos lam x).le)).1
    have i' := (pot_int h ha' measurable_const (f := fun _ => 0) (fun x => by simpa using (wt_pos lam x).le)).1
    rw [integral_add i (i'.const_mul _), integral_const_mul, ha.mean, ha'.mean, mul_zero, add_zero]

/-- **The leading bias** along every sequence of noise levels. -/
theorem seq_x (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg lam : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg)
    (l0 : 0 < lam) {q₁ K₂ C₁ ρ₁ M₁ : ℝ} {s : ℕ → ℝ} (s0 : ∀ K, 0 ≤ s K) (s1 : ∀ K, s K ≤ Sg) {μ : ℕ → Measure E}
    (hdr : ∀ᶠ K : ℕ in atTop, Drift (Xk L α T S K (s K) P) (wt lam) q₁ K₂)
    (herg : ∀ᶠ K : ℕ in atTop, Erg (Xk L α T S K (s K) P) (wt lam) C₁ ρ₁ M₁ (μ K)) {a : J → E → ℝ}
    (ha : ∀ j, Pot L S lam (src L (fw (α j) (T j)) S) (a j)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
        nn⁻¹ * s K ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2 := by
  haveI := h.prob
  haveI := markov_Pk h S
  obtain ⟨p, hp⟩ : ∃ p : E → ℝ, p = fun x => ∑ j, P.real {j} * a j x := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E → ℝ, ℓ = fun x => L x - ∫ y, L y ∂pos L := ⟨_, rfl⟩
  have pp : Pot L S lam (fun x => ∑ j, P.real {j} * src L (fw (α j) (T j)) S x) p := by rw [hp]; exact pot_mean P h l0 ha
  have pl : Pot L S lam (nsrc L S fun _ => 1) ℓ := by rw [hℓ]; exact pot_L h l0 S
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, θ = fun K => nn⁻¹ * s K ^ 2 / 12 * kb α T P := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = nn⁻¹ * Sg ^ 2 / 12 * |kb α T P| := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have θ1 : ∀ K, |θ K| ≤ X := fun K => by
    rw [hθ, hX]
    simp only
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ * s K ^ 2 / 12)]
    have : s K ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ (s0 K) (s1 K) 2
    gcongr
  have pa : ∀ K, Pot L S lam (qx α T P L S (s K)) fun x => p x + θ K * ℓ x := fun K => by
    have := pot_lin h l0 pp pl (θ K)
    rw [hθ] at this ⊢
    exact this
  obtain ⟨Ap, hAp⟩ := pp.bd
  obtain ⟨Al, hAl⟩ := pl.bd
  have Ap0 : 0 ≤ Ap := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hAp 0)) (wt_pos _ _)
  have Al0 : 0 ≤ Al := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hAl 0)) (wt_pos _ _)
  obtain ⟨A, hA⟩ : ∃ A, A = Ap + X * Al := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have ba : ∀ K x, |p x + θ K * ℓ x| ≤ A * wt lam x := fun K x => by
    rw [hA, add_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add (hAp x) ?_)
    rw [abs_mul]; exact mul_le_mul (θ1 K) (hAl x) (abs_nonneg _) X0
  obtain ⟨Aq, Aq0, hAq⟩ := qx_growth P (α := α) (T := T) h (Sg := Sg) S0.le l0
  have bq := fun K x => hAq (s K) (s0 K) (s1 K) x
  have hs : ∀ K, |s K| ≤ Sg := fun K => by rw [abs_of_nonneg (s0 K)]; exact s1 K
  have F : Fam (pos L) (fun _ : ℕ => nu E P) (fun K => xF L α T S K (s K)) (fun K => xW L α T S K (s K)) S :=
    ⟨fun _ => inferInstance, fun K => rev_x P h (fun j => (hT j).pal) α S K (s K), fun K p => path_x hT S0.le K (s K) p⟩
  obtain ⟨A₁, B₁, A1, B1, h1⟩ := dens_grow_x P (α := α) (T := T) h hD hT S0 Sg0
  obtain ⟨A₂, B₂, A2, B2, h2⟩ := adj_grow P (α := α) (T := T) h hT (Sg := Sg) S0 l0.le A0
  have bPa : ∀ K x, |∫ y, p y + θ K * ℓ y ∂Pk L S x| ≤ (A + Aq) * wt lam x := fun K x => by
    have e1 : ∫ y, p y + θ K * ℓ y ∂Pk L S x = p x + θ K * ℓ x - qx α T P L S (s K) x := by have := (pa K).eq x; linarith
    rw [e1, add_mul]; exact (abs_sub _ _).trans (add_le_add (ba K x) (bq K x))
  have fin := main (fun C => h.expint C) l0.le F (P := Pk L S) hdr herg (κ := fun K => (S / K) ^ 2) (by
      filter_upwards [eventually_gt_atTop 0] with K hK
      have : (0 : ℝ) < K := by exact_mod_cast hK
      positivity) (a := fun K x => p x + θ K * ℓ x) (q := fun K => qx α T P L S (s K))
    (fun K => (pa K).cont.measurable)
    (fun K => ((continuous_finsetSum _ fun j _ => continuous_const.mul (src_cont h _ S)).add
      (continuous_const.mul (BiasExp.nsrc_cont h S continuous_const))).measurable) ba (fun K => (pa K).eq)
          (fun K => (pa K).mean)
    (fun x => to_zero fun ε ε0 => by
      filter_upwards [dens_x P (α := α) (T := T) h hD hT S0 Sg0 (norm_nonneg x) ε0] with K hK
      exact hK (s K) (s0 K) (s1 K) x le_rfl) (A₁ := A₁ + Aq) (B₁ := B₁ + lam) (by
      filter_upwards [h1] with K hK x
      have e1 : exp (B₁ * ‖x‖) ≤ exp ((B₁ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
      have e2 : wt lam x ≤ exp ((B₁ + lam) * ‖x‖) := exp_le_exp.mpr
          (by nlinarith [norm_nonneg x, mul_nonneg B1 (norm_nonneg x)])
      refine (abs_sub _ _).trans ?_
      rw [add_mul]
      exact add_le_add ((hK (s K) (s0 K) (s1 K) x).trans (mul_le_mul_of_nonneg_left e1 A1))
        ((bq K x).trans (mul_le_mul_of_nonneg_left e2 Aq0)))
    (fun x => to_zero fun ε ε0 => by
      have hAl' : ∀ x, |ℓ x| ≤ Al * wt lam x := hAl
      filter_upwards [adj_x P (α := α) (T := T) h hD hT S0 Sg0 (norm_nonneg x) pp.cont Ap0 l0.le hAp (half_pos ε0),
        adj_x P (α := α) (T := T) h hD hT S0 Sg0 (norm_nonneg x) pl.cont Al0 l0.le hAl' (ε := ε / (2 * (X + 1)))
            (by positivity),
        (tend_step S0).eventually ev_unit, eventually_gt_atTop 0] with K g1 g2 ht K0
      have K0' : (0 : ℝ) < K := by exact_mod_cast K0
      have KS : S ≤ K := (div_le_one K0').mp ht.2
      have r1 := g1 (s K) (s0 K) (s1 K) x le_rfl
      have r2 := g2 (s K) (s0 K) (s1 K) x le_rfl
      have i1 := (adj_mean P (α := α) (T := T) h hT S0.le K0 KS (s K) pp.cont.measurable Ap0 l0.le hAp x).1
      have i2 := (adj_mean P (α := α) (T := T) h hT S0.le K0 KS (s K) pl.cont.measurable Al0 l0.le hAl x).1
      have e1 : adj (nu E P) (xF L α T S K (s K)) (xW L α T S K (s K)) (fun x => p x + θ K * ℓ x) x =
          adj (nu E P) (xF L α T S K (s K)) (xW L α T S K (s K)) p x + θ K * adj (nu E P) (xF L α T S K (s K))
              (xW L α T S K (s K)) ℓ x := by
        rw [adj, adj, adj, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
        exact integral_congr_ae (.of_forall fun θ' => by simp only []; ring)
      have c : ∀ {g : E → ℝ}, Continuous g → Integrable (fun u : Dir E => g (fl L S (x, u)).1) (unif E) := fun {g} cg =>
        int_cont (f := fun z => g (fl L S z).1) (cg.comp (continuous_fst.comp (cont_fl h S))) x
      have e2 : ∫ y, p y + θ K * ℓ y ∂Pk L S x = ∫ y, p y ∂Pk L S x + θ K * ∫ y, ℓ y ∂Pk L S x := by
        rw [int_Pk h S (pa K).cont.measurable x, int_Pk h S pp.cont.measurable x, int_Pk h S pl.cont.measurable x,
          integral_add (c pp.cont) ((c pl.cont).const_mul _), integral_const_mul]
      rw [e1, e2]
      have e3 : ∀ a b c d : ℝ, a + θ K * b - (c + θ K * d) = (a - c) + θ K * (b - d) := fun a b c d => by ring
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      have k : |θ K * (adj (nu E P) (xF L α T S K (s K)) (xW L α T S K (s K)) ℓ x - ∫ y, ℓ y ∂Pk L S x)| ≤ ε / 2 := by
        rw [abs_mul]
        calc _ ≤ X * (ε / (2 * (X + 1))) := mul_le_mul (θ1 K) r2 (abs_nonneg _) X0
          _ = ε / 2 * (X / (X + 1)) := by field_simp
          _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      linarith) (A₂ := A₂ + (A + Aq)) (B₂ := B₂ + lam) (by
      filter_upwards [h2] with K hK x
      have e1 : exp (B₂ * ‖x‖) ≤ exp ((B₂ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
      have e2 : wt lam x ≤ exp ((B₂ + lam) * ‖x‖) := exp_le_exp.mpr
          (by nlinarith [norm_nonneg x, mul_nonneg B2 (norm_nonneg x)])
      refine (abs_sub _ _).trans ?_
      rw [add_mul]
      exact add_le_add ((hK (s K) (hs K) _ (pa K).cont.measurable (ba K) x).trans (mul_le_mul_of_nonneg_left e1 A2))
        ((bPa K x).trans (mul_le_mul_of_nonneg_left e2 (by positivity)))) ε0
  filter_upwards [fin] with K hK f mf hf
  have r := hK f mf hf
  obtain ⟨i3, e3⟩ := covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x
  have i4 := fun j => (pot_int h (ha j) mf hf).2
  have e : ∫ x, (p x + θ K * ℓ x) * f x ∂pos L = ∑ j, P.real {j} * ∫ x,
      a j x * f x ∂pos L + nn⁻¹ * s K ^ 2 / 12 * kb α T P * covL L f := by
    have e4 : ∀ x, (p x + θ K * ℓ x) * f x = ∑ j, P.real {j} * (a j x * f x) + θ K * ((L x - ∫ y, L y ∂pos L) * f x) :=
        fun x => by
      rw [hp, hℓ]; simp only [add_mul, Finset.sum_mul, mul_assoc]
    simp only [e4]
    rw [integral_add (integrable_finsetSum _ fun j _ => (i4 j).const_mul _) (i3.const_mul _),
        integral_finsetSum _ fun j _ => (i4 j).const_mul _,
      integral_const_mul, e3, hθ]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rwa [e] at r

/-- **The leading bias, uniformly for bounded noise levels.** -/
theorem bias_x (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg lam : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg)
    (l0 : 0 < lam) {q₁ K₂ C₁ ρ₁ M₁ : ℝ} {K₀ : ℕ} {μ : ℕ → ℝ → Measure E}
    (hdr : ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Drift (Xk L α T S K σ P) (wt lam) q₁ K₂)
    (herg : ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L α T S K σ P) (wt lam) C₁ ρ₁ M₁ (μ K σ)) {a : J → E → ℝ}
    (ha : ∀ j, Pot L S lam (src L (fw (α j) (T j)) S) (a j)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
        nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2 := by
  classical
  -- the bound for the noise level `σ` and `K` steps
  let Ok : ℕ → ℝ → Prop := fun K σ => ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
        nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2
  let s : ℕ → ℝ := fun K => if H : ∃ σ, 0 ≤ σ ∧ σ ≤ Sg ∧ ¬Ok K σ then H.choose else 0
  have hs : ∀ K, 0 ≤ s K ∧ s K ≤ Sg := fun K => by
    simp only [s]
    split_ifs with H
    · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
    · exact ⟨le_rfl, Sg0⟩
  have key := seq_x P h hD hT S0 Sg0 l0 (s := s) (fun K => (hs K).1) (fun K => (hs K).2) (μ := fun K => μ K (s K))
    (eventually_atTop.mpr ⟨K₀, fun K hK => hdr K hK _ (hs K).1 (hs K).2⟩)
    (eventually_atTop.mpr ⟨K₀, fun K hK => herg K hK _ (hs K).1 (hs K).2⟩) ha ε0
  filter_upwards [key] with K hK σ σ0 σ1
  by_contra hc
  have H : ∃ σ, 0 ≤ σ ∧ σ ≤ Sg ∧ ¬Ok K σ := ⟨σ, σ0, σ1, hc⟩
  have es : s K = H.choose := by simp only [s]; rw [dif_pos H]
  have := H.choose_spec.2.2
  rw [← es] at this
  exact this hK

/-- **`prop:noisy-scheme`(i), (ii)** for radial targets. Every step draws its scheme with probability `P {j}`, independently
of everything else. -/
theorem radial_x (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E)
    (hT : ∀ j, Stp (α j) (T j)) {S Sg lam : ℝ} (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : J → E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L α T S K σ P) (wt lam) C ρ M' (μ K σ) ∧ ∀ g : E ≃ₗᵢ[ℝ] E,
          (μ K σ).map g = μ K σ) ∧
      (∀ j, Pot L S lam (src L (fw (α j) (T j)) S) (a j)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2 := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨q, K₁, C, ρ, M₁, K₀, H⟩ := erg_x P hrot h hD hT S0 Sg0 l0
  have H' : ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Drift (Xk L α T S K σ P) (wt lam) q K₁ ∧
      ∃ μ, Erg (Xk L α T S K σ P) (wt lam) C ρ M₁ μ ∧ ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ := fun K hK σ σ0 σ1 =>
    H K hK σ (by rw [abs_of_nonneg σ0]; exact σ1)
  choose! μ hμ using fun K hK σ σ0 σ1 => (H' K hK σ σ0 σ1).2
  have pt : ∀ j, ∃ a, Pot L S lam (src L (fw (α j) (T j)) S) a := fun j => by
    obtain ⟨-, -, -, -, -, a, -, -, a1, a2, a3, a4, -⟩ := BiasGauss.radial_clean hrot h hD (stp_scheme h hD2 (hT j)) S0 l0
    exact ⟨a, a1, a2, a3, a4⟩
  choose a ha using pt
  refine ⟨C, ρ, M₁, K₀, μ, a, hμ, ha, fun ε ε0 => eventually_atTop.mp ?_⟩
  exact bias_x P h hD2 hT S0 Sg0 l0 (fun K hK σ σ0 σ1 => (H' K hK σ σ0 σ1).1) (fun K hK σ σ0 σ1 => (hμ K hK σ σ0 σ1).1) ha ε0

end RTS.NmixMain
