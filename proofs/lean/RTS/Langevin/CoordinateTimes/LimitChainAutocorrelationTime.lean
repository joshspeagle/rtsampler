import RTS.Langevin.CoordinateTimes.RunAverageAnyCenter
import RTS.Langevin.CoordinateTimes.AutocorrelationTime

/-!
# The autocorrelation time of the limit linear chain at every step (addition to `thm:chain-times`(iv) and `cor:attained`)

At a fixed point `(R, 0)` of the limit map the first component of the limit linear chain has the variance `R`. `orbit_iat` gives its
integrated autocorrelation time in closed form,
`R τ = σ² + (1 - ρ)/(1 + ρ) (2R/h)²` with `ρ = (1 + T)^(-1/2)`, at every step. Without refresh `ρ = 1` and `R τ = σ²` (`orbit_free`).

* `cost`: `R B τ_D → (1 + (γᵣ/γₙ) R²/(1 - γᵣ h/2)) σ₁²` as `D → ∞` at every fixed step `h ≤ h₀`, uniformly over the stationary laws
  that are invariant under rotations. Without refresh the limit is `σ₁²`.
* `attained`: `cor:attained` at every fixed step `h ≤ h₁`, where `h₁` depends on `γₙ` alone. The limit `h → 0` is not needed.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RevFExact

open Sampler NoisyStep StepMoments StepDrift Existence CoordPath CoordNoisy LimitLinear CoordStable LangevinLimit IatNear IatCorr IatAttain
  RevFCenter

variable {h σ T R γn γr : ℝ}

/-- **The integrated autocorrelation time of the limit linear chain**, for every step and every refresh. -/
theorem orbit_iat (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (hT : 0 ≤ T) (hF : Fl h σ T (R, 0) = (R, 0)) :
    R * iat (fun k => (M h σ T R ^ k) 0 0) = σ ^ 2 + (1 - rf T) / (1 + rf T) * (2 * R / h) ^ 2 := by
  have st := stable h0 hR hσ hT hF
  have s0 := LinChainCorr.summable_entry st 0 0
  have s1 := LinChainCorr.summable_entry st 1 0
  obtain ⟨g0, hg0⟩ : ∃ g, g = ∑' k, (M h σ T R ^ k) 0 0 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g, g = ∑' k, (M h σ T R ^ k) 1 0 := ⟨_, rfl⟩
  have next : ∀ (i : Fin 2) (k : ℕ), (M h σ T R ^ (k + 1)) i 0 =
      M h σ T R i 0 * (M h σ T R ^ k) 0 0 + M h σ T R i 1 * (M h σ T R ^ k) 1 0 := fun i k => by
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
  have sum : ∀ i : Fin 2, ∑' k, (M h σ T R ^ (k + 1)) i 0 = M h σ T R i 0 * g0 + M h σ T R i 1 * g1 := fun i => by
    simp only [next]
    rw [(s0.mul_left _).tsum_add (s1.mul_left _), tsum_mul_left, tsum_mul_left, ← hg0, ← hg1]
  -- the column `(g0, g1)` of `∑ M^k` solves `g = (1, 0) + M g`
  have e0 : g0 = 1 + ((1 - h / 2 * bv h σ R) * g0 + h / 2 * (1 + lv h σ R - bv h σ R * (h / 2)) * g1) := by
    conv_lhs => rw [hg0, s0.tsum_eq_zero_add, pow_zero, Matrix.one_apply_eq, sum 0]
    rfl
  have e1 : g1 = 0 + (-(rf T * bv h σ R) * g0 + rf T * (lv h σ R - bv h σ R * (h / 2)) * g1) := by
    conv_lhs => rw [hg1, s1.tsum_eq_zero_add, pow_zero, Matrix.one_apply_ne (by decide), sum 1]
    rfl
  have I : iat (fun k => (M h σ T R ^ k) 0 0) = 2 * g0 - 1 := by
    have a : ∑' k, (M h σ T R ^ (k + 1)) 0 0 = g0 - 1 := by
      have := s0.tsum_eq_zero_add
      rw [pow_zero, Matrix.one_apply_eq, ← hg0] at this
      linarith
    rw [iat, a]; ring
  rw [I]
  have b0 := bv_pos h0 hR hσ
  have r0 := rf_pos hT
  -- the fixed point and unit speed
  have f := mean_fix h0 hR hσ hT hF
  have sp := speed h0 hR hσ
  generalize bv h σ R = b at *
  generalize lv h σ R = l at *
  generalize rf T = r at *
  have r1 : (1 + r) ≠ 0 := by positivity
  have b1 := b0.ne'
  have h1 := h0.ne'
  have g1e : g1 = -(2 * r) / (h * (1 + r)) := by
    rw [eq_div_iff (mul_ne_zero h1 r1)]
    linear_combination (-2 * r) * e0 + h * e1
  have g0e : g0 = 2 / (h * b) - 4 * R * r / (h ^ 2 * (1 + r)) := by
    have k : g0 = (2 + 2 * b * R * g1) / (h * b) := by
      rw [eq_div_iff (mul_ne_zero h1 b1)]
      linear_combination 2 * e0 + 2 * g1 * f
    rw [k, g1e]
    field_simp
    ring
  have se : σ ^ 2 = 4 * R / (h * b) - 4 * R ^ 2 / h ^ 2 - R := by
    have q : b * (b * h ^ 2 * (R + σ ^ 2) - 4 * R * h + 4 * b * R ^ 2) = 0 := by
      linear_combination h ^ 2 * sp - 2 * (h * (l - b * (h / 2)) + 2 * b * R - h) * f
    have q2 := (mul_eq_zero.mp q).resolve_left b1
    field_simp
    linarith
  rw [g0e, se]
  field_simp
  ring

/-- **Without refresh** `R` times the autocorrelation time is the variance `σ²` of the gradient noise, at every step. -/
theorem orbit_free (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (hF : Fl h σ 0 (R, 0) = (R, 0)) :
    R * iat (fun k => (M h σ 0 R ^ k) 0 0) = σ ^ 2 := by
  have a := orbit_iat h0 hR hσ le_rfl hF
  have e : rf 0 = 1 := by simp [rf]
  rwa [e, sub_self, zero_div, zero_mul, add_zero] at a

/-- **The cost of an effective sample at every step.** With batches of `B` data, `σ² = σ₁²/B`, and at a fixed step `h ≤ h₀`, the product
of `R`, the limit of the variance of a coordinate, and the cost `B τ_D` of an effective sample tends to
`(1 + (γᵣ/γₙ) R²/(1 - γᵣ h/2)) σ₁²` as `D → ∞`, if the refresh factor is exactly `1 - γᵣ h`. Without refresh this is `σ₁²`. -/
theorem cost (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → rf T = 1 - γr * h → h ≤ h0 →
    ∃ R, 0 < R ∧ Fl h σ T (R, 0) = (R, 0) ∧ ∀ ε : ℝ, 0 < ε → ∃ D₀ δ : ℝ, 0 < δ ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ → ∀ e : E, ‖e‖ = 1 → ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
          |R * (B * iat (rho h σ d κ ν μ e)) - (1 + γr / γn * (R ^ 2 / (1 - γr * h / 2))) * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h0, h00, C₀, C₀0, H⟩ := IatMain.chain_times hγ hr
  refine ⟨h0, h00, fun h σ T S rr hh => ?_⟩
  obtain ⟨R, R0, -, F, -, Lim⟩ := H h σ T S hh
  refine ⟨R, R0, F, fun ε hε => ?_⟩
  have hp := S.h0
  have s0 := S.hσ
  obtain ⟨D₀, δ, δ0, K⟩ := Lim _ _ _ CoordLangevin.noise_seq (ε * σ ^ 2 / R) (by positivity)
  refine ⟨D₀, δ, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ inv e he B σ1 hB hs => ?_⟩
  have k := K E d κ ν P hd hν μ pμ hμ inv e he
  rw [show acf (seqL CoordChain.γ2) CoordLangevin.wseq h σ T R (fun x => x) = fun k => (M h σ T R ^ k) 0 0 from
    funext fun k => acf_eq hp s0 S.hT R0 F CoordLangevin.noise_seq k] at k
  have I := orbit_iat hp R0 s0 S.hT F
  obtain ⟨t, ht⟩ : ∃ t, t = iat (fun k => (M h σ T R ^ k) 0 0) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = iat (rho h σ d κ ν μ e) := ⟨_, rfl⟩
  rw [← ht] at k I
  rw [← hx] at k ⊢
  have ρ0 := rf_pos S.hT
  have p1 : 0 < 1 - γr * h / 2 := by linarith
  have eB : B * σ ^ 2 = σ1 ^ 2 := by rw [hs]; field_simp
  have val : B * (R * t) = (1 + γr / γn * (R ^ 2 / (1 - γr * h / 2))) * σ1 ^ 2 := by
    have γe : γn = σ ^ 2 * h / 2 := by linarith [S.noise]
    have p2 : (1 + (1 - γr * h)) = 2 * (1 - γr * h / 2) := by ring
    rw [I, rr, p2, γe, ← eB]
    field_simp
    ring
  rw [← val, ← eB, show R * (B * x) - B * (R * t) = B * (R * (x - t)) by ring, abs_mul, abs_mul, abs_of_pos hB, abs_of_pos R0]
  calc B * (R * |x - t|) ≤ B * (R * (ε * σ ^ 2 / R)) := by gcongr
    _ = _ := by field_simp

/-- **`cor:attained` at every fixed step.** `h₁` depends on `γₙ` alone. For every step `h ≤ h₁`, every `ε` and every center `c`, the
average of the first `n` positions along `e` has the mean `⟪e, c⟫`, and `n B Var(xbar)` is within `ε σ₁²` of `σ₁²` for large `D` and
`n`. -/
theorem attained (hγ : 0 < γn) : ∃ h1, 0 < h1 ∧ ∀ h, 0 < h → h ≤ h1 → ∀ ε : ℝ, 0 < ε →
    ∃ N₀ n₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, n₀ ≤ n → ∀ e c : EuclideanSpace ℝ (Fin N), ‖e‖ = 1 →
    ∀ B σ1 : ℝ, 0 < B → 0 < σ1 → h = 2 * γn * B / σ1 ^ 2 →
      let P := (pstart (EuclideanSpace ℝ (Fin N)) c).prod (seqL (NL (EuclideanSpace ℝ (Fin N))))
      let xbar := fun p : (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))) ×
          (ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) =>
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪e, (prun (√(N : ℝ) * h) (σ1 / √B) N c p.1 p.2 i).1⟫
      ∫ p, xbar p ∂P = ⟪e, c⟫ ∧ |n * B * Var[xbar; P] - σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h1, h10, C₀, C₀0, H⟩ := start_times hγ le_rfl
  refine ⟨h1, h10, fun h h0 hle ε hε => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(2 * γn / h) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; positivity
  have s2 : σ ^ 2 = 2 * γn / h := by rw [hσ]; exact sq_sqrt (by positivity)
  have S : Scaled γn 0 h σ 0 := ⟨h0, σ0, by rw [s2]; field_simp, le_rfl, .of_eq (by norm_num)⟩
  obtain ⟨R, R0, -, F, K⟩ := H h σ 0 S hle
  obtain ⟨D₀, δ, C, δ0, C0, V⟩ := K _ _ _ CoordLangevin.noise_seq (exp 2 * (6 * exp 4)) (ε * σ ^ 2 / 2) (by positivity) (by positivity)
  rw [show acf (seqL CoordChain.γ2) CoordLangevin.wseq h σ 0 R (fun x => x) = fun k => (M h σ 0 R ^ k) 0 0 from
    funext fun k => acf_eq h0 σ0 le_rfl R0 F CoordLangevin.noise_seq k, orbit_free h0 R0 σ0 F] at V
  obtain ⟨N₀, hN⟩ := exists_nat_ge (max 16 (|D₀| ^ 2))
  simp only [max_le_iff] at hN
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * C / (ε * σ ^ 2))
  refine ⟨N₀, n₀ + 1, fun N hN' n hn e c he B σ1 hB hσ1 hh => ?_⟩
  have c0 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN'
  have n16 : 16 ≤ N := by exact_mod_cast hN.1.trans c0
  have n1 : n ≠ 0 := by omega
  have np : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n1
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  haveI : Nontrivial (EuclideanSpace ℝ (Fin N)) := Module.finrank_pos_iff.mp (by rw [fr]; omega)
  have P := NfxConc.par (E := EuclideanSpace ℝ (Fin N)) (T := 0) (ν := 0) h0 σ0 le_rfl (by rw [fr]; exact n16) le_rfl (by simp)
  rw [fr] at P
  have big : D₀ ≤ √(N : ℝ) := (le_abs_self _).trans (le_sqrt_of_sq_le (hN.2.trans c0))
  have k := (V _ _ _ _ P big (by simpa using δ0.le) _ (gstart_prob _) (gstart_inv _)
    (gstart_exp _ (by rw [fr]; exact n16)) e he).2 n n1
  obtain ⟨m1, m2⟩ := moments h0 σ n16 n1 e c
  have sB : σ1 / √B = σ := by rw [hσ]; exact level hγ h0 hB hσ1 hh
  have eB : B * σ ^ 2 = σ1 ^ 2 := by rw [← sB, div_pow, sq_sqrt hB.le]; field_simp
  rw [sB]
  refine ⟨m1, ?_⟩
  rw [m2]
  obtain ⟨v, hv⟩ : ∃ v, v = Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 e i p;
    (gstart (EuclideanSpace ℝ (Fin N))).prod (seqL (NL (EuclideanSpace ℝ (Fin N))))] := ⟨_, rfl⟩
  rw [← hv] at k ⊢
  have cn : C / n ≤ ε * σ ^ 2 / 2 := by
    have x : 2 * C / (ε * σ ^ 2) ≤ n := hn₀.trans (by exact_mod_cast (by omega : n₀ ≤ n))
    rw [div_le_iff₀ (by positivity)] at x
    rw [div_le_iff₀ np]
    linarith
  rw [show (n : ℝ) * B * v - σ1 ^ 2 = B * (n * v - σ ^ 2) by rw [← eB]; ring, abs_mul, abs_of_pos hB, ← eB]
  calc B * |n * v - σ ^ 2| ≤ B * (ε * σ ^ 2 / 2 + ε * σ ^ 2 / 2) := by gcongr; linarith
    _ = _ := by ring

end RTS.RevFExact
