import RTS.HighDim.ExactGradients.RefreshedAutocorrelations
import RTS.HighDim.ExactGradients.RefreshedCoordinates
import RTS.HighDim.ExactGradients.UnadjustedHmc

/-!
# The limit chain over the range of trajectories (paper: `thm:limit-chain`(ii)-(iv), `thm:unadjusted`, `ass:C`(i))

`Fam h K E μ`: the dimensions of `E i` tend to infinity and `μ i` is a rotation-invariant stationary law of the refreshed DKD
chain with exact gradients on `N(0, I_D)`, at the step `h` with `K` steps per trajectory.

* `exists_fam`: such families exist for `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`.
* `limit_chain`: their limits as `D → ∞`: the law of `k` coordinates in total variation, the process of `k` coordinates, the
  process of the fluctuations of `|x|²`, and the midpoint scalars at every step.
* `unadjusted_ray`, `unadjusted_hmc`: the correlations and the efficiencies of `thm:unadjusted`. The optimum is
  `RadiusUnadjusted.optimum`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusRange

open Sampler RadialChain RadiusStep RadiusChain RadiusPolar RadiusMean RadiusLimit RadiusGauss RadiusTV CoordProb CoordPath
  CoordWeak
open RadiusUnadjusted RadiusHmc RadiusJac RadiusPair
open RadiusCoord (Ch Ch_meas AR AR_meas)
open RadiusFluct (fl fl_meas Vr br)

/-- Rotation-invariant stationary laws of the refreshed chain, in dimensions that tend to infinity. -/
structure Fam (h : ℝ) (K : ℕ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (μ : ∀ i, Measure (E i)) : Prop where
  dim : Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop
  rot : ∀ i, Rot (μ i)
  inv : ∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i)

/-- **The hypotheses can hold**: the families exist. -/
theorem exists_fam {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) : ∃ h₀, 0 < h₀ ∧ ∃ N : ℕ,
    ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ →
      ∃ μ : ∀ i : ℕ, Measure (EuclideanSpace ℝ (Fin (i + N + 1))), (∀ i, IsProbabilityMeasure (μ i)) ∧
        Fam h K (fun i : ℕ => EuclideanSpace ℝ (Fin (i + N + 1))) μ := by
  obtain ⟨h₀, h00, D₀, H⟩ := exists_stationary hϑ h01 hϑ₁
  refine ⟨h₀, h00, D₀, fun h K h0 hh k0 k1 => ?_⟩
  have f : ∀ i : ℕ, Module.finrank ℝ (EuclideanSpace ℝ (Fin (i + D₀ + 1))) = i + D₀ + 1 := fun i => finrank_euclideanSpace_fin
  choose μ p inv rot using fun i : ℕ => H (EuclideanSpace ℝ (Fin (i + D₀ + 1))) (by rw [f]; omega) h K h0 hh k0 k1
  refine ⟨μ, p, ?_, rot, inv⟩
  simp only [f]
  exact tendsto_atTop_mono (fun i => (by omega : i ≤ i + D₀ + 1)) tendsto_id

section families

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)]

/-- The limits of `thm:limit-chain` for the step `h`, `K` steps per trajectory and the rapidity `δ`. With `Θ = K θ` and
`R_c = δ/sinh δ`: `marginal` is (ii), `coords` is (iii), `radius` is (iv), and `mid` is `ass:C`(i). -/
structure Limits (h : ℝ) (K : ℕ) (δ : ℝ) (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] : Prop where
  marginal : ∀ (k : ℕ) (f : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (f i)) →
    Tendsto (fun i => tvDist ((μ i).map (co (f i))) ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √(δ / sinh δ) • t))
      atTop (𝓝 0)
  coords : ∀ (k : ℕ) (f : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (f i)) → ∀ (e : ∀ i, Dir (E i)) (n : ℕ),
    Tendsto (fun i => fdd (Ch_meas (e i) (√(Module.finrank ℝ (E i)) * h) K) (co_meas (f i)) (stdGaussian (E i)) (μ i) n) atTop
      (𝓝 (fdd (AR_meas k (cos (K * LimitOrbit.angle δ)) (√(δ / sinh δ) * sin (K * LimitOrbit.angle δ))) measurable_id
        (stdGaussian (EuclideanSpace ℝ (Fin k))) ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √(δ / sinh δ) • t) n))
  radius : ∀ (e : ∀ i, Dir (E i)) (n : ℕ),
    Tendsto (fun i => fdd (Ch_meas (e i) (√(Module.finrank ℝ (E i)) * h) K) (fl_meas (δ / sinh δ)) (stdGaussian (E i)) (μ i) n)
        atTop
      (𝓝 (fdd (RadiusProcess.G_meas (mulL (cos (K * ra δ)))) measurable_id (gl (br h δ K)) (gl (Vr h δ)) n))
  mid : ∀ j : ℕ, Small atTop (fun i => (μ i).prod (unif (E i))) fun i z =>
    (‖mid (√(Module.finrank ℝ (E i)) * h) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z)‖ ^ 2 / Module.finrank ℝ (E i),
      ⟪mid (√(Module.finrank ℝ (E i)) * h) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z),
        ((ray (E i) (√(Module.finrank ℝ (E i)) * h) j z).2 : E i)⟫ / √(Module.finrank ℝ (E i))) - (δ / sinh δ + h ^ 2 / 4, h / 2)

end families

/-- **`thm:limit-chain`(ii), (iii), (iv) and `ass:C`(i)** for `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`. -/
theorem limit_chain {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) : ∃ h₀, 0 < h₀ ∧
    ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → ∀ δ, 0 < δ → 2 * δ * tanh (δ / 2) = h ^ 2 →
      ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
        [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] (μ : ∀ i, Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)], Fam h K E μ → Limits h K δ μ := by
  obtain ⟨h₀, h00, h2, H⟩ := RadiusLag.range hϑ h01 hϑ₁
  refine ⟨h₀, h00, ?_⟩
  intro h K h0 hh k0 k1 δ d0 hd E _ _ _ _ _ _ μ _ F
  obtain ⟨hK, G⟩ := H h K h0 hh k0 k1 δ d0 hd
  have r := G E μ F.dim F.inv
  have c := r.conc
  have R0 : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  exact ⟨fun k f hf => RadiusMarginal.marginal c R0 F.rot hf, fun k f hf e n =>
      RadiusCoord.process h0 d0 hd c F.rot F.inv e hf n,
    fun e n => RadiusFluct.process r h0 (hh.trans_lt h2) d0 hd e F.inv hK n, fun j => midpoint c h0 R0.le (fix_Rc h0 d0 hd) j⟩

/-! ### Efficiencies for small steps -/

theorem per_cont (r : ℝ) : ContinuousAt per r := by
  have a : Tendsto (fun x : ℝ => ENNReal.ofReal (1 - x)) (𝓝 r) (𝓝 (ENNReal.ofReal (1 - r))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.sub tendsto_id)
  have b : Tendsto (fun x : ℝ => ENNReal.ofReal (1 + x)) (𝓝 r) (𝓝 (ENNReal.ofReal (1 + r))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.add tendsto_id)
  refine ENNReal.Tendsto.div a ?_ b (.inl ENNReal.ofReal_ne_top)
  rcases le_or_gt r 0 with h | h
  · left; simp; linarith
  · right; simp; linarith

/-- For `h → 0`, `K h → ϑ` and lag-one autocorrelations `r → ρ` the effective sample size per gradient is `h · eff ρ 1 ϑ` at
leading order. -/
theorem eff_small {ι : Type*} {l : Filter ι} {h r : ι → ℝ} {K : ι → ℕ} {ϑ ρ : ℝ} (ϑ0 : 0 < ϑ) (h0 : ∀ i, 0 < h i)
    (hK : Tendsto (fun i => K i * h i) l (𝓝 ϑ)) (hr : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i => eff (r i) (h i) (K i * h i) / ENNReal.ofReal (h i)) l (𝓝 (eff ρ 1 ϑ)) := by
  have a : Tendsto (fun i => per (r i)) l (𝓝 (per ρ)) := (per_cont ρ).tendsto.comp hr
  have b : Tendsto (fun i => ENNReal.ofReal (1 / (K i * h i))) l (𝓝 (ENNReal.ofReal (1 / ϑ))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.div hK ϑ0.ne')
  have c := ENNReal.Tendsto.mul a (.inr ENNReal.ofReal_ne_top) b (.inl ?_)
  · refine c.congr fun i => ?_
    have p : ENNReal.ofReal (h i) ≠ 0 := by simpa using h0 i
    rw [eff, mul_div_assoc, ← ENNReal.ofReal_div_of_pos (h0 i)]
    congr 2
    have := (h0 i).ne'
    rcases eq_or_ne (K i : ℝ) 0 with z | z
    · simp [z]
    · field_simp
  · simpa using ϑ0

/-- **`thm:unadjusted`, the ray tracer.** Let `0 < ϑ < π/√2`, `h → 0` and `K h → ϑ`. For all small `h` the autocorrelations of
`x₁`, `x₁²` and `|x|²` at the ends of the trajectories tend, as `D → ∞`, to `ρ^n`, `(ρ²)^n` and `ϱ^n` with `ρ = cos (K θ)`,
`ϱ = cos (K α)`. The effective sample sizes per gradient of autoregressions with these correlations are `h · eff · 1 ϑ` at
leading order, at the correlations `cos ϑ`, `cos² ϑ` and `cos (√2 ϑ)`. -/
theorem unadjusted_ray {ϑ : ℝ} (ϑ0 : 0 < ϑ) (hϑ : ϑ * √2 < π) {h δ : ℕ → ℝ} {K : ℕ → ℕ} (h0 : ∀ m, 0 < h m) (d0 : ∀ m, 0 < δ m)
    (hd : ∀ m, 2 * δ m * tanh (δ m / 2) = h m ^ 2) (hh : Tendsto h atTop (𝓝 0)) (hK : Tendsto (fun m => K m * h m) atTop (𝓝 ϑ)) :
    (∀ᶠ m in atTop, ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
        [∀ i, FiniteDimensional ℝ (E i)]
        [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] (μ : ∀ i, Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)], Fam (h m) (K m) E μ → ∀ (e : ∀ i, Dir (E i)) (f : ∀ i, E i), (∀ i, ‖f i‖ = 1) →
            ∀ n : ℕ,
          Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ⟪f i, p.1⟫)
            fun p => ⟪f i, run (Ch (e i) (√(Module.finrank ℝ (E i)) * h m) (K m)) p.1 p.2 n⟫) atTop
              (𝓝 (cos (K m * LimitOrbit.angle (δ m)) ^ n)) ∧
          Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ⟪f i, p.1⟫ ^ 2)
            fun p => ⟪f i, run (Ch (e i) (√(Module.finrank ℝ (E i)) * h m) (K m)) p.1 p.2 n⟫ ^ 2) atTop
              (𝓝 ((cos (K m * LimitOrbit.angle (δ m)) ^ 2) ^ n)) ∧
          Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ‖p.1‖ ^ 2)
            fun p => ‖run (Ch (e i) (√(Module.finrank ℝ (E i)) * h m) (K m)) p.1 p.2 n‖ ^ 2) atTop
                (𝓝 (cos (K m * ra (δ m)) ^ n))) ∧
      Tendsto (fun m => eff (cos (K m * LimitOrbit.angle (δ m))) (h m) (K m * h m) / ENNReal.ofReal (h m)) atTop
          (𝓝 (eff (cos ϑ) 1 ϑ)) ∧
      Tendsto (fun m => eff (cos (K m * LimitOrbit.angle (δ m)) ^ 2) (h m) (K m * h m) / ENNReal.ofReal (h m)) atTop
        (𝓝 (eff (cos ϑ ^ 2) 1 ϑ)) ∧
      Tendsto (fun m => eff (cos (K m * ra (δ m))) (h m) (K m * h m) / ENNReal.ofReal (h m)) atTop
          (𝓝 (eff (cos (√2 * ϑ)) 1 ϑ)) := by
  obtain ⟨a, b, c⟩ := RadiusLag.small_step h0 d0 hd hh hK
  have s0 : 0 < √2 := by positivity
  obtain ⟨ϑ₁, l1, l2⟩ := exists_between ((lt_div_iff₀ s0).mpr hϑ)
  obtain ⟨h₀, h00, H⟩ := RadiusLag.autocorrelations (ϑ₀ := ϑ / 2) (by positivity) (by linarith) ((lt_div_iff₀ s0).mp l2)
  refine ⟨?_, eff_small ϑ0 h0 hK a, eff_small ϑ0 h0 hK b, eff_small ϑ0 h0 hK c⟩
  filter_upwards [(tendsto_order.mp hh).2 h₀ h00, (tendsto_order.mp hK).1 (ϑ / 2) (by linarith), (tendsto_order.mp hK).2 ϑ₁ l1]
    with m m1 m2 m3
  intro E _ _ _ _ _ _ μ _ F e f hf n
  exact H (h m) (K m) (h0 m) m1.le m2.le m3.le (δ m) (d0 m) (hd m) E μ F.dim F.rot F.inv e f hf n

/-- **`thm:unadjusted`, HMC.** Let `ϑ > 0` with `ϑ ∉ π ℤ`, `h → 0` and `K h → ϑ`. For all small `h` and every dimension the
endpoint chain has one stationary law, and `x·e`, `(x·e)²` and `|x|²` have the autocorrelations and the efficiencies of
autoregressions with the lag-one values `c`, `c²` and `c²`, where `c = cos (K φ_h)`. The efficiencies are `h · eff · 1 ϑ` at
leading order, at the correlations `cos ϑ`, `cos² ϑ` and `cos² ϑ`. -/
theorem unadjusted_hmc {ϑ : ℝ} (ϑ0 : 0 < ϑ) (hϑ : |cos ϑ| < 1) {h : ℕ → ℝ} {K : ℕ → ℕ} (h0 : ∀ m, 0 < h m)
    (hh : Tendsto h atTop (𝓝 0)) (hK : Tendsto (fun m => K m * h m) atTop (𝓝 ϑ)) :
    (∀ᶠ m in atTop, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
        [BorelSpace E] [Nontrivial E] (e : E), ‖e‖ = 1 → ∃ μ : Measure E, IsProbabilityMeasure μ ∧
          (∀ ν : Measure E, IsProbabilityMeasure ν → (Stat (hmcK (h m) (K m)) (stdGaussian E) ν ↔ ν = μ)) ∧
          Auto (μ.prod (seqL (stdGaussian E))) (fun i p => ⟪e, run (hmcK (h m) (K m)) p.1 p.2 i⟫) (cos (K m * ang (h m))) ∧
          Auto (μ.prod (seqL (stdGaussian E))) (fun i p => ⟪e, run (hmcK (h m) (K m)) p.1 p.2 i⟫ ^ 2)
              (cos (K m * ang (h m)) ^ 2) ∧
          Auto (μ.prod (seqL (stdGaussian E))) (fun i p => ‖run (hmcK (h m) (K m)) p.1 p.2 i‖ ^ 2) (cos (K m * ang (h m)) ^ 2)) ∧
      Tendsto (fun m => eff (cos (K m * ang (h m))) (h m) (K m * h m) / ENNReal.ofReal (h m)) atTop (𝓝 (eff (cos ϑ) 1 ϑ)) ∧
      Tendsto (fun m => eff (cos (K m * ang (h m)) ^ 2) (h m) (K m * h m) / ENNReal.ofReal (h m)) atTop
          (𝓝 (eff (cos ϑ ^ 2) 1 ϑ)) := by
  have a : Tendsto (fun m => cos (K m * ang (h m))) atTop (𝓝 (cos ϑ)) := (continuous_cos.tendsto _).comp (ang_lim h0 hh hK)
  refine ⟨?_, eff_small ϑ0 h0 hK a, eff_small ϑ0 h0 hK (a.pow 2)⟩
  filter_upwards [(tendsto_order.mp hh).2 2 (by norm_num), (tendsto_order.mp a.abs).2 1 hϑ] with m m1 m2
  intro E _ _ _ _ _ _ e he
  refine ⟨Reference.gauss E (cos (ang (h m) / 2)), inferInstance, fun ν _ => (hmc (h0 m) m1 m2 he).1, ?_⟩
  exact (hmc (h0 m) m1 m2 he).2 ((hmc (h0 m) m1 m2 he).1.mpr rfl)

end RTS.RadiusRange
