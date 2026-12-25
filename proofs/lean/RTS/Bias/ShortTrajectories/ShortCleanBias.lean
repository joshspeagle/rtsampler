import RTS.Bias.ShortTrajectories.ShortStationaryBias

/-!
# The clean bias for short trajectories (paper: `thm:clean-general`)

* `gen_mean`: `E_π Λψ = 0` for the generator `Λ = Δ + s · ∇` and `ψ ∈ C⁴` with growth.
* `clean_first`: part (i) for every regular target, with an error `O(S)`.
* `clean_general`: parts (i) and (ii) when the derivatives of the potential up to the order six grow at most exponentially.
* `clean_limit`: part (i) as an iterated limit.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.GapClean

open Sampler FlowMap BiasTame BiasSource BiasKernel BiasMain BiasPot BiasErgodic BiasGauss GapGrow GapSmall GapExp GapFirst GapSecond GapBias ShadowWord
open FlowOmega (lieN)
open ShadowDensity (fld)
open ShadowThm (scr Hess)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {l : List Sub}

/-- The limit of the leading bias as the length goes to zero, `-D E [φ X²ψ]`. -/
noncomputable def d0 (L : E → ℝ) (l : List Sub) (ψ : E → ℝ) : ℝ := -(Module.finrank ℝ E) * ∫ z, ph L l z * Xk L (fun p => ψ p.1) 2 z ∂rho L

/-- The coefficient of `S²`, `-(D/12) E [(a₀ + φ) X⁴ψ]`. -/
noncomputable def d2 (L : E → ℝ) (l : List Sub) (a₀ ψ : E → ℝ) : ℝ :=
  -(Module.finrank ℝ E / 12) * ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => ψ p.1) 4 z ∂rho L

variable [Nontrivial E]

/-- The generator as a mean over the direction. -/
theorem gen_eq (hD : 2 ≤ Module.finrank ℝ E) {ψ : E → ℝ} (cψ : ContDiff ℝ 3 ψ) (x : E) :
    gen L ψ x = Module.finrank ℝ E * ∫ u : Dir E, Xk L (fun p => ψ p.1) 2 (x, u) ∂unif E := by
  have D2 : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have g : ∫ u : Dir E, Xk L (fun p => ψ p.1) 2 (x, u) ∂unif E = gen L ψ x / Module.finrank ℝ E := TextCleanMisc.generator (L := L) cψ hD x
  rw [g, mul_div_cancel₀ _ (by linarith)]

theorem eg_gen (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {ψ : E → ℝ} (hψ : Gx 4 ψ) : Eg (gen L ψ) := by
  have k2 := pos_lie (n := 2) (field_of (score_two h)) hψ 2 (by norm_num)
  obtain ⟨c, A, B, A0, B0, H⟩ := ex_Xk k2
  have e : gen L ψ = fun x => (Module.finrank ℝ E : ℝ) * ∫ u : Dir E, Xk L (fun p => ψ p.1) 2 (x, u) ∂unif E := funext fun x => gen_eq hD (hψ.1.of_le (by norm_num)) x
  rw [e]
  refine ⟨continuous_const.mul (cont_mean c), Module.finrank ℝ E * A, B, by positivity, B0, fun x => ?_⟩
  rw [abs_mul, Nat.abs_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (int_dir (f := fun u : Dir E => Xk L (fun p => ψ p.1) 2 (x, u)) (c.measurable.comp measurable_prodMk_left) fun u => H (x, u)).2

/-- **The generator has mean zero.** -/
theorem gen_mean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {ψ : E → ℝ} (hψ : Gx 4 ψ) : ∫ x, gen L ψ x ∂pos L = 0 := by
  have k := pos_lie (n := 2) (field_of (score_two h)) hψ
  obtain ⟨C, C0, H⟩ := even_two h (gx4_diff hψ) (fun _ => rfl) k
  have m2 := mean_gen h hD (hψ.1.of_le (by norm_num)) (a := fun _ => 1) ⟨continuous_const, 1, 0, zero_le_one, le_rfl, fun x => by simp⟩ (k 2 (by norm_num))
  simp only [one_mul] at m2
  have D2 : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  set I := ∫ z : Phase E, lieN (fld (scr L)) (fun p => ψ p.1) 2 (emb z) ∂rho L with hI
  set n := nr L (fun _ : Phase E => (1:ℝ))
  have n0 : 0 ≤ n := nr_nonneg _
  have b : ∀ S : ℝ, 0 < S → S ≤ 1 → |I| ≤ 2 * C * n * S ^ 2 := fun S S0 S1 => by
    have e := H S S0.le S1 (fun _ => 1) (ex_const 1) (fun _ => rfl)
    have i := int_fl h hD S (F := fun z => ψ z.1) (hψ.1.continuous.comp continuous_fst).aestronglyMeasurable
    simp only [one_mul, emb] at e
    rw [i, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < S ^ 2 / 2)] at e
    have : S ^ 2 / 2 * |I| ≤ S ^ 2 / 2 * (2 * C * n * S ^ 2) := e.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left this (by positivity)
  have z : I = 0 := by
    by_contra hne
    have p : 0 < |I| := abs_pos.mpr hne
    set q := 2 * C * n
    have q0 : 0 ≤ q := by positivity
    have s0 : 0 < min 1 (|I| / (2 * (q + 1))) := by positivity
    have s1 : min 1 (|I| / (2 * (q + 1))) ≤ 1 := min_le_left _ _
    have := b _ s0 s1
    set s := min 1 (|I| / (2 * (q + 1)))
    have s2 : s ^ 2 ≤ s := by nlinarith
    have s3 : s ≤ |I| / (2 * (q + 1)) := min_le_right _ _
    have : q * s ^ 2 ≤ |I| / 2 := by
      calc q * s ^ 2 ≤ (q + 1) * (|I| / (2 * (q + 1))) := by gcongr <;> linarith
        _ = _ := by field_simp
    linarith
  rw [z] at m2
  have := (div_eq_zero_iff.mp m2.symm).resolve_right (by linarith)
  exact this

/-- A function whose centred version is in the range of the generator. -/
theorem eg_range (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {f ψ : E → ℝ} (hψ : Gx 4 ψ) (e : ∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) : Eg f := by
  obtain ⟨c, A, B, A0, B0, H⟩ := eg_gen h hD hψ
  have ef : f = fun x => gen L ψ x + ∫ y, f y ∂pos L := funext fun x => by rw [e x]; ring
  set k := ∫ y, f y ∂pos L
  rw [ef]
  refine ⟨c.add continuous_const, A + |k|, B, by positivity, B0, fun x => (abs_add_le _ _).trans ?_⟩
  have : 1 ≤ exp (B * ‖x‖) := one_le_exp (by positivity)
  nlinarith [H x, abs_nonneg k]

/-- The pairing of a function of mean zero does not see the constant. -/
theorem pair_range (h : Tame L m b M Γ γ) {a f ψ : E → ℝ} (ha : Eg a) (ma : ∫ x, a x ∂pos L = 0) (hf : Eg f) (e : ∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) :
    ∫ x, a x * f x ∂pos L = ∫ x, a x * gen L ψ x ∂pos L := by
  haveI := h.prob
  have i1 : Integrable (fun x => a x * f x) (pos L) := (cs (ha.mem h) (hf.mem h)).1
  have i2 : Integrable a (pos L) := (ha.mem h).integrable (by norm_num)
  have s : ∫ x, a x * gen L ψ x ∂pos L = ∫ x, a x * f x ∂pos L - (∫ x, a x ∂pos L) * ∫ y, f y ∂pos L := by
    rw [← integral_mul_const, ← integral_sub i1 (i2.mul_const _)]
    exact integral_congr_ae (.of_forall fun x => by simp only [e x]; ring)
  rw [s, ma, zero_mul, sub_zero]

/-- The solutions of the Poisson equation for the short lengths, with the leading bias of the discrete chain. -/
theorem family (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) : ∃ (c S₀ : ℝ) (a : ℝ → E → ℝ), 0 < S₀ ∧ Short L c S₀ ∧
    ∀ S, 0 < S → S ≤ S₀ → Sol L l S (a S) ∧ (∀ a', Sol L l S a' → a' = a S) ∧ ∀ f, Eg f → HasBias L l S f (∫ x, a S x * f x ∂pos L) := by
  classical
  obtain ⟨S₁, S10, S11, H⟩ := bias_small h hD hl
  obtain ⟨c, S₂, S20, G⟩ := short h hD
  refine ⟨c, min S₁ S₂, fun S => if hS : 0 < S ∧ S ≤ S₁ then (H S hS.1 hS.2).choose else 0, lt_min S10 S20, G.mono (min_le_right _ _), fun S S0 Sm => ?_⟩
  have hS : 0 < S ∧ S ≤ S₁ := ⟨S0, Sm.trans (min_le_left _ _)⟩
  simp only [dif_pos hS]
  exact (H S hS.1 hS.2).choose_spec

/-- **`thm:clean-general`(i) for every regular target.** The leading bias of `f = E_π f + Λψ` tends to `-D E [φ X²ψ]` at the rate `S`. -/
theorem clean_first (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) : ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧
    ∀ f ψ : E → ℝ, Gx 4 ψ → (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) →
      ∃ (δ : ℝ → ℝ) (C : ℝ), ∀ S, 0 < S → S ≤ S₀ → HasBias L l S f (δ S) ∧ |δ S - d0 L l ψ| ≤ C * S := by
  obtain ⟨c, S₀, a, S00, G, H⟩ := family h hD hl
  refine ⟨S₀, S00, G.S1, fun f ψ hψ e => ?_⟩
  obtain ⟨C, C0, B⟩ := lead (l := l) h hD hψ
  have ef := eg_range h hD hψ e
  have c0 := G.c0
  have N0 : 0 ≤ nr L (ph L l) := nr_nonneg _
  refine ⟨fun S => ∫ x, a S x * f x ∂pos L, C * ((2 / c + 1) * nr L (ph L l)), fun S S0 S1 => ?_⟩
  obtain ⟨s, -, hb⟩ := H S S0 S1
  refine ⟨hb f ef, ?_⟩
  simp only
  rw [pair_range h s.eg s.mean ef e]
  refine (B S S0 (S1.trans G.S1) _ s).trans ?_
  have n1 := sol_norm h hD s (G.gap S S0 S1)
  have n2 := nr_add h s.eg.fst (ex_phi h l)
  set N := nr L (ph L l)
  set n := nr L fun z => a S z.1
  have n3 : S * n ≤ 2 / c * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith
  have S2 : S ≤ 1 := S1.trans G.S1
  calc C * S ^ 2 * nr L (fun z => a S z.1 + ph L l z) ≤ C * S ^ 2 * (n + N) := by gcongr
    _ = C * S * (S * n + S * N) := by ring
    _ ≤ C * S * (2 / c * N + 1 * N) := by gcongr
    _ = _ := by ring

/-- **`thm:clean-general`(i), (ii)** when the derivatives of the potential up to the order six grow at most exponentially. The function `a S` is the only solution of
the Poisson equation, and `⟨a S, f⟩` is the leading bias of `f`. -/
theorem clean_general (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hL : Gx 6 L) (hl : Scheme L l) : ∃ (S₀ : ℝ) (a : ℝ → E → ℝ), 0 < S₀ ∧ S₀ ≤ 1 ∧
    (∀ S, 0 < S → S ≤ S₀ → Sol L l S (a S) ∧ (∀ a', Sol L l S a' → a' = a S) ∧ ∀ f, Eg f → HasBias L l S f (∫ x, a S x * f x ∂pos L)) ∧
    (∀ f ψ : E → ℝ, Gx 4 ψ → (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) →
      ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → |∫ x, a S x * f x ∂pos L - d0 L l ψ| ≤ C * S ^ 2) ∧
    ∀ a₀ : E → ℝ, Lim L l a₀ →
      (∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → √(∫ x, (a S x - a₀ x) ^ 2 ∂pos L) ≤ C * S ^ 2) ∧
      (∀ f, Eg f → ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → |∫ x, a S x * f x ∂pos L - ∫ x, a₀ x * f x ∂pos L| ≤ C * S ^ 2) ∧
      (∀ f ψ : E → ℝ, Gx 4 ψ → (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) → ∫ x, a₀ x * f x ∂pos L = d0 L l ψ) ∧
      ∀ f ψ : E → ℝ, Gx 6 ψ → (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) →
        ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → |∫ x, a S x * f x ∂pos L - (d0 L l ψ + S ^ 2 * d2 L l a₀ ψ)| ≤ C * S ^ 4 := by
  obtain ⟨c, S₀, a, S00, G, H⟩ := family h hD hl
  have first : ∀ f ψ : E → ℝ, Gx 4 ψ → (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) →
      ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → |∫ x, a S x * f x ∂pos L - d0 L l ψ| ≤ C * S ^ 2 := fun f ψ hψ e => by
    obtain ⟨C, C0, B⟩ := lead (l := l) h hD hψ
    obtain ⟨C', C0', B'⟩ := bdd (l := l) h hD hL G
    refine ⟨C * (C' + nr L (ph L l)), fun S S0 S1 => ?_⟩
    obtain ⟨s, -, -⟩ := H S S0 S1
    rw [pair_range h s.eg s.mean (eg_range h hD hψ e) e]
    refine (B S S0 (S1.trans G.S1) _ s).trans ?_
    have n2 := nr_add h s.eg.fst (ex_phi h l)
    have n3 := B' S S0 S1 _ s
    calc C * S ^ 2 * nr L (fun z => a S z.1 + ph L l z) ≤ C * S ^ 2 * (C' + nr L (ph L l)) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨S₀, a, S00, G.S1, H, first, fun a₀ h0 => ?_⟩
  obtain ⟨C, C0, N⟩ := near h hD hL G h0
  have e0 := eg_of h0.gr
  have conv : ∀ f, Eg f → ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → |∫ x, a S x * f x ∂pos L - ∫ x, a₀ x * f x ∂pos L| ≤ C * S ^ 2 := fun f hf => by
    refine ⟨C * √(∫ x, f x ^ 2 ∂pos L), fun S S0 S1 => ?_⟩
    obtain ⟨s, -, -⟩ := H S S0 S1
    have q := N S S0 S1 _ s
    have i1 := (cs (s.eg.mem h) (hf.mem h)).1
    have i2 := (cs (e0.mem h) (hf.mem h)).1
    have md : MemLp (fun x => a S x - a₀ x) 2 (pos L) := (s.eg.mem h).sub (e0.mem h)
    have e : ∫ x, a S x * f x ∂pos L - ∫ x, a₀ x * f x ∂pos L = ∫ x, (a S x - a₀ x) * f x ∂pos L := by
      rw [← integral_sub i1 i2]; exact integral_congr_ae (.of_forall fun x => by ring)
    have n : nr L (fun z => a S z.1 - a₀ z.1) = √(∫ x, (a S x - a₀ x) ^ 2 ∂pos L) := by
      unfold nr; rw [int_fst (g := fun x => (a S x - a₀ x) ^ 2) ((s.eg.1.sub e0.1).pow 2).aestronglyMeasurable]
    rw [n] at q
    rw [e]
    refine (cs md (hf.mem h)).2.trans ?_
    calc _ ≤ C * S ^ 2 * √(∫ x, f x ^ 2 ∂pos L) := by gcongr
      _ = _ := by ring
  refine ⟨⟨C, fun S S0 S1 => ?_⟩, conv, fun f ψ hψ e => ?_, fun f ψ hψ e => ?_⟩
  · obtain ⟨s, -, -⟩ := H S S0 S1
    have q := N S S0 S1 _ s
    unfold nr at q
    rwa [int_fst (g := fun x => (a S x - a₀ x) ^ 2) ((s.eg.1.sub e0.1).pow 2).aestronglyMeasurable] at q
  · -- two limits of the same function of the length
    obtain ⟨C₁, h1⟩ := first f ψ hψ e
    obtain ⟨C₂, h2⟩ := conv f (eg_range h hD hψ e)
    have lim : ∀ (C : ℝ) (y : ℝ), (∀ S, 0 < S → S ≤ S₀ → |∫ x, a S x * f x ∂pos L - y| ≤ C * S ^ 2) →
        Tendsto (fun S => ∫ x, a S x * f x ∂pos L) (𝓝[>] 0) (𝓝 y) := fun C y hy => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have t : Tendsto (fun S : ℝ => C * S ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun S : ℝ => C * S ^ 2) (𝓝 0) (𝓝 (C * 0 ^ 2)) := (continuous_const.mul (continuous_pow 2)).tendsto 0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (.of_forall fun S => norm_nonneg _) ?_ t
      filter_upwards [Ioc_mem_nhdsGT S00] with S hS
      exact hy S hS.1 hS.2
    exact tendsto_nhds_unique (lim C₂ _ h2) (lim C₁ _ h1)
  · obtain ⟨C', C0', B⟩ := second h hD hL G h0 hψ
    refine ⟨C', fun S S0 S1 => ?_⟩
    obtain ⟨s, -, -⟩ := H S S0 S1
    have hψ4 := hψ.mono (show 4 ≤ 6 by norm_num)
    rw [pair_range h s.eg s.mean (eg_range h hD hψ4 e) e]
    exact B S S0 S1 _ s

/-- **`thm:clean-general`(i) as an iterated limit.** -/
theorem clean_limit (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) {f ψ : E → ℝ} (hψ : Gx 4 ψ)
    (e : ∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) : ∃ δ : ℝ → ℝ, (∀ᶠ S in 𝓝[>] (0:ℝ), HasBias L l S f (δ S)) ∧ Tendsto δ (𝓝[>] 0) (𝓝 (d0 L l ψ)) := by
  obtain ⟨S₀, S00, -, H⟩ := clean_first h hD hl
  obtain ⟨δ, C, B⟩ := H f ψ hψ e
  refine ⟨δ, ?_, ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT S00] with S hS
    exact (B S hS.1 hS.2).1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have t : Tendsto (fun S : ℝ => C * S) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun S : ℝ => C * S) (𝓝 0) (𝓝 (C * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun S => norm_nonneg _) ?_ t
    filter_upwards [Ioc_mem_nhdsGT S00] with S hS
    exact (B S hS.1 hS.2).2

end RTS.GapClean
