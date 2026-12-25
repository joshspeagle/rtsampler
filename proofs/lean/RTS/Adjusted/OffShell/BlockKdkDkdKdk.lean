import RTS.Bias.NoisySchemes.NoiseShiftKdkRdkd
import RTS.Bias.ShortTrajectories.SplittingStepBound

/-!
# The block KDK, DKD, KDK (paper: `cor:block`)

`block` is the palindromic composition of a KDK step, a DKD step and a KDK step of the same size, written for the arc one.

* `const_block`: its constants are `α₂ = 1/216` and `β₂ = 0`. For steps of size `h` the block has the arc `3h`, so its
  modifier is `h² uᵀHu/24` (`modifier`).
* `clean`: on the Gaussian the bias of the stationary law is `o(h²)`, for every palindromic composition with nonnegative arcs
  and `β₂ = 0`.
* `noisy`: with noisy scores and shared evaluations the noise constant is `1/12` for the arc one, which is `3/4` per step
  of size `h` (`block_step`).
* `energy_small`: the energy error of a trajectory of fixed length is `O(h⁴)`, uniformly for starts in a ball.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.ShelBlock

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowMain ShadowWord ShadowGauss BiasKernel BiasMain BiasTame
  BiasSource BiasRun BiasDrift BiasGauss MixtWord BiasPot
open BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixScheme NmixConst NmixCases
open BiasNoise (Pot covL)
open GaussianStart (L0)

/-! ### The composition -/

/-- The sub-moves of the block between its two end kicks. The arcs are fractions of the arc of the block. -/
noncomputable def inner3 : List Sub :=
  [.drift (1 / 3), .kick (1 / 6), .drift (1 / 6), .kick (1 / 3), .drift (1 / 6), .kick (1 / 6), .drift (1 / 3)]

/-- KDK, DKD, KDK, each with a third of the arc. -/
noncomputable def block : List Sub := fw (1 / 6) inner3

/-- The block of the arc `3h` consists of three steps of size `h`. -/
theorem block_eq (h : ℝ) : block.map (scale (3 * h)) = KDK h ++ DKD h ++ KDK h := by
  simp only [block, fw, inner3, KDK, DKD, List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append, scale,
    List.cons.injEq, Sub.drift.injEq, Sub.kick.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem stp_block : Stp (1 / 6) inner3 :=
  ⟨by norm_num, by simp only [inner3, Pos]; norm_num, rfl, by simp only [inner3, dsum]; norm_num, by simp only [inner3, ksum]; norm_num⟩

theorem pal_block : block.reverse = block := rfl

theorem pos_block : Pos block := by simp only [block, fw, inner3, List.cons_append, List.nil_append, Pos]; norm_num

theorem dsum_block : dsum block = 1 := by simp only [block, fw, inner3, List.cons_append, List.nil_append, dsum]; norm_num

theorem ksum_block : ksum block = 1 := by simp only [block, fw, inner3, List.cons_append, List.nil_append, ksum]; norm_num

/-- `α₂ = 1/216` and `β₂ = 0`. -/
theorem const_block : alpha block = 1 / 216 ∧ beta block = 0 := by
  have e : ShadowWord.path block = ⟨1, 1, 1 / 2, 1 / 3 + 1 / 108, 1 / 3⟩ := by
    ext <;> simp only [ShadowWord.path, block, fw, inner3, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
      ShadowWord.Path.add] <;> norm_num
  rw [alpha, ShadowWord.beta, e]; norm_num

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The modifier of the block of three steps of size `h` is `h² uᵀHu/24`, on every target. -/
theorem modifier (H : E → E →L[ℝ] E) (s : E → E) (h : ℝ) (z : Phase E) :
    (3 * h) ^ 2 * phiW (alpha block) (beta block) H s z = h ^ 2 * (⟪(z.2 : E), H z.1 z.2⟫ / 24) := by
  rw [phiW, const_block.1, const_block.2]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-! ### The energy error on the Gaussian -/

/-- On the Gaussian the modifier of a composition with `β₂ = 0` is constant. -/
theorem phi_const {l : List Sub} (hb : beta l = 0) (z : Phase E) : phiW (alpha l) (beta l) (Hess L0) (scr L0) z = alpha l := by
  rw [CleanSeries.phiW_eq, hb]; ring

/-- A palindromic composition with `β₂ = 0` has the energy error `O(h⁴)` over a trajectory of length `S = K h`, uniformly for
starts in a ball. -/
theorem energy_small (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1)
    (hb : beta l = 0) {S : ℝ} (S0 : 0 < S) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K : ℕ, S ≤ K → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |energy L0 (fun _ : Unit => fld (scr L0)) (moves (l.map (scale (S / K))) fun _ : Fin K => ()) z| ≤ C * (S / K) ^ 4 := by
  haveI : CompactSpace (Dir E) := inferInstance
  have hU : IsCompact (Metric.closedBall (0 : E) (R + S * darc l) ×ˢ (univ : Set (Dir E))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨C, C0, H⟩ := trajectory_word (L := (L0 : E → ℝ)) contDiff_L0 hD hl hd hk hU
  refine ⟨C * S, by positivity, fun K hK z hz => ?_⟩
  have K0 : (0 : ℝ) < K := S0.trans_le hK
  have h0 : 0 < S / K := by positivity
  have h1 : |S / K| ≤ 1 := by rw [abs_of_pos h0, div_le_one K0]; exact hK
  have mv : ∀ k : ℕ, ‖((st (fld (scr (L0 : E → ℝ))) (l.map (scale (S / K))))^[k] z).1 - z.1‖ ≤ k * (S / K * darc l) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h2 := st_disp (F := fld (scr (L0 : E → ℝ))) l h0.le ((st (fld (scr (L0 : E → ℝ))) (l.map (scale (S / K))))^[k] z)
      have h3 := norm_sub_le_norm_sub_add_norm_sub ((st (fld (scr (L0 : E → ℝ))) (l.map (scale (S / K))))
        ((st (fld (scr (L0 : E → ℝ))) (l.map (scale (S / K))))^[k] z)).1
        ((st (fld (scr (L0 : E → ℝ))) (l.map (scale (S / K))))^[k] z).1 z.1
      push_cast; linarith
  have := H (S / K) h1 K z fun k hk => by
    refine ⟨?_, mem_univ _⟩
    rw [mem_closedBall_zero_iff]
    have h2 := mv k
    have h3 := norm_le_norm_add_norm_sub' ((st (fld (scr (L0 : E → ℝ))) (l.map (scale (S / K))))^[k] z).1 z.1
    have h4 : (k : ℝ) * (S / K * darc l) ≤ S * darc l := by
      have : (k : ℝ) ≤ K := by exact_mod_cast hk.le
      calc (k : ℝ) * (S / K * darc l) ≤ K * (S / K * darc l) :=
            mul_le_mul_of_nonneg_right this (mul_nonneg h0.le (darc_nonneg l))
        _ = S * darc l := by field_simp
    linarith
  rw [phi_const hb, phi_const hb, sub_self, mul_zero, sub_zero, abs_of_pos h0] at this
  refine this.trans (le_of_eq ?_)
  field_simp

/-! ### The stationary law on the Gaussian -/

theorem src_beta {l : List Sub} (hb : beta l = 0) (S : ℝ) : src (L0 : E → ℝ) l S = fun _ => 0 := by
  funext x; rw [src_gauss, hb]; ring

theorem pot_zero (S : ℝ) {lam : ℝ} : Pot (L0 : E → ℝ) S lam (fun _ => 0) fun _ => 0 :=
  ⟨continuous_const, ⟨0, fun x => by simp⟩, fun x => by simp, by simp⟩

variable [Nontrivial E]

/-- On the standard normal target in dimension `D ≥ 3` a palindromic composition with nonnegative arcs and `β₂ = 0` has the
bias `o(h²)`, for every trajectory length `S > 0`. -/
theorem clean (hD : 3 ≤ Module.finrank ℝ E) {l : List Sub} (hp : Pos l) (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1)
    (hb : beta l = 0) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E,
      (∀ K ≥ K₀, Erg (Tk L0 l S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, d1, -, d3, d4, d5, d6, -, d7⟩ := radial_clean (L := (L0 : E → ℝ)) rot_L0 tame_L0 hD
    (GapWord.scheme tame_L0 (by omega) hp hl hd hk) S0 l0
  have pa : Pot (L0 : E → ℝ) S lam (src L0 l S) a := ⟨d3, d4, d5, d6⟩
  rw [src_beta hb] at pa
  have a0 : a = fun _ => 0 := same rot_L0 tame_L0 hD S0 l0 pa (pot_zero S)
  refine ⟨C, ρ, M', K₀, μ, d1, fun ε ε0 => ?_⟩
  filter_upwards [d7 ε ε0] with K h f mf hf
  have := h f mf hf
  rw [pos_L0, a0] at this
  simpa using this

/-- **The block with noisy scores.** The two end kicks of neighbouring blocks share one evaluation. For the arc one the
noise constant is `1/12`, at the trajectory ends and at all records. The clean part of the bias is `o(h²)`. -/
theorem noisy (hD : 3 ≤ Module.finrank ℝ E) {S Sg lam : ℝ} (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg →
        Erg (Xk (L0 : E → ℝ) (fun _ : Unit => 1 / 6) (fun _ => inner3) S K σ (dirac ())) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ((cod E : ℝ)⁻¹ * σ ^ 2 / 12 * (1 / 12) * covL L0 f)| ≤ ε * (S / K) ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option Unit), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L0 (fun _ : Unit => 1 / 6) (fun _ => inner3) (dirac ()) S K σ n o r f x ∂μ K σ -
            ∫ x, rc L0 (fun _ : Unit => 1 / 6) (fun _ => inner3) (dirac ()) S K 0 n o r f x ∂μ K 0 -
              (S / K) ^ 2 * ((cod E : ℝ)⁻¹ * σ ^ 2 / 12 * (1 / 12) * covL L0 f)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, h4⟩ := one_scheme (L := (L0 : E → ℝ)) rot_L0 tame_L0 hD stp_block S0 Sg0 l0
  have c : (2 * (1 / 6 : ℝ)) ^ 3 + cub inner3 = 1 / 12 := by simp only [inner3, cub]; norm_num
  rw [c] at h3 h4
  have h2' : Pot (L0 : E → ℝ) S lam (src L0 block S) a := h2
  rw [src_beta const_block.2] at h2'
  have a0 : a = fun _ => 0 := same rot_L0 tame_L0 hD S0 l0 h2' (pot_zero S)
  refine ⟨C, ρ, M', K₀, μ, h1, fun ε ε0 => ?_, h4⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have := H K hK σ σ0 σ1 f mf hf
  rw [pos_L0, a0] at this
  simpa using this

/-- The noise constant of the block for steps of size `h`: `η = σ² c h²/12 · 3/4`. -/
theorem block_step (c σ h : ℝ) : (3 * h) ^ 2 * (c * σ ^ 2 / 12 * (1 / 12)) = σ ^ 2 * c * h ^ 2 / 12 * (3 / 4) := by ring

/-- With independent noise in every kick the constant is `1/18` for the arc one, which is `1/2` per step of size `h`. -/
theorem cub_block : cub block = 1 / 18 ∧ (3 : ℝ) ^ 2 * (1 / 18) = 1 / 2 := by
  constructor
  · simp only [block, fw, inner3, List.cons_append, List.nil_append, cub]; norm_num
  · norm_num

end

end RTS.ShelBlock
