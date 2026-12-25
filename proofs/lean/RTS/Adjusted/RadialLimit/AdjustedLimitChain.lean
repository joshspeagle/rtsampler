import RTS.Adjusted.RadialLimit.TaggedCoordinate
import RTS.Adjusted.RadialLimit.AdjustedLimitKernel
import RTS.Dynamics.ProductTargets.ProductStartLaw
import RTS.Adjusted.Exactness.ExactnessInstances

/-!
# The limit chain of the adjusted ray tracer (paper: `res:radial-chain`)

`trajK ℓ ϑ n` is one iteration of the adjusted ray tracer on `N(0, I_D)`, `D = n + 1`, with a full refresh, seen in the
position: `u` is uniform, `K = ⌊ϑ/h_⊥ + 1/2⌋` DKD steps with `h_⊥ = ℓ D^{-1/4}` lead to `x_K`, and `x_K` is accepted with
probability `min {1, e^{-W}}`. As `D → ∞` the pairs `((|x|² - D)/√(2D), x_0)` along the chain converge in law to the
limit chain `limK` with `κ = √2 ℓ²/12`, `r = cos √2ϑ` and the rotation by `ϑ` (`LargeRadialLimit.radial_chain`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeRadialChain

open Sampler GaussianStart RadialStep Trajectory MartsLimit LargeTag LargeNoise LargeLimitChain LargeFeller ReversibleChain
open ProductStart (dir dir_of dir_meas dir_law)

local notation "N" => gaussianReal 0 1

/-- `((|x|² - D)/√(2D), x_0)`, `D = n + 1`. -/
noncomputable def pr (n : ℕ) (x : LargeNoise.Sp n) : R2 := !₂[rad n x, x 0]

theorem measurable_pr (n : ℕ) : Measurable (pr n) := by
  have := measurable_rad n
  unfold pr; fun_prop

/-! ### The kernel of one iteration -/

/-- The sub-moves of the trajectory of `MartsLimit.W`. -/
noncomputable def mv (ℓ ϑ : ℝ) (n : ℕ) : List (Sub × Unit) :=
  moves (DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ))) fun _ : Fin ⌊ϑ / (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) + 1 / 2⌋₊ => ()

/-- The acceptance probability. -/
noncomputable def acW (ℓ ϑ : ℝ) (n : ℕ) (p : LargeNoise.Sp n × Dir (LargeNoise.Sp n)) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (exp (-W ℓ ϑ n p)))

/-- The end of the trajectory. -/
noncomputable def en (ℓ ϑ : ℝ) (n : ℕ) (p : LargeNoise.Sp n × Dir (LargeNoise.Sp n)) : LargeNoise.Sp n :=
  (Sampler.run field (mv ℓ ϑ n) p).1

theorem measurable_acW (ℓ ϑ : ℝ) (n : ℕ) : Measurable (acW ℓ ϑ n) := by
  have := measurable_W ℓ ϑ n
  unfold acW; fun_prop

theorem acW_le (ℓ ϑ : ℝ) (n : ℕ) (p : LargeNoise.Sp n × Dir (LargeNoise.Sp n)) : acW ℓ ϑ n p ≤ 1 := by
  rw [acW, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

theorem measurable_en (ℓ ϑ : ℝ) (n : ℕ) : Measurable (en ℓ ϑ n) :=
  measurable_fst.comp (measurable_run' (measurable_field (E := LargeNoise.Sp n)) (mv ℓ ϑ n)).1

/-- One iteration of the adjusted ray tracer with a full refresh, as a kernel for the position. -/
noncomputable def trajK (ℓ ϑ : ℝ) (n : ℕ) : Kernel (LargeNoise.Sp n) (LargeNoise.Sp n) :=
  ExactChain.draw (unif (LargeNoise.Sp n)) (acW ℓ ϑ n) (en ℓ ϑ n) Prod.fst (measurable_acW ℓ ϑ n) (measurable_en ℓ ϑ n)
    measurable_fst

instance (ℓ ϑ : ℝ) (n : ℕ) : IsMarkovKernel (trajK ℓ ϑ n) := ExactChain.markov_draw _ _ _ (acW_le ℓ ϑ n)

/-! ### The link to the exact chain -/

section link

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A full refresh of the second component. -/
noncomputable def refr {U : Type*} [MeasurableSpace U] (χ : Measure U) [SFinite χ] : Kernel (E × U) (E × U) :=
  (Kernel.deterministic Prod.fst measurable_fst) ×ₖ Kernel.const (E × U) χ

theorem lintegral_refr {U : Type*} [MeasurableSpace U] {χ : Measure U} [SFinite χ] {g : E × U → ℝ≥0∞} (hg : Measurable g)
    (z : E × U) : ∫⁻ z', g z' ∂refr χ z = ∫⁻ u, g (z.1, u) ∂χ := by
  rw [refr, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply, lintegral_prod _ hg.aemeasurable]
  exact lintegral_dirac' _ hg.lintegral_prod_right'

/-- A full refresh followed by the adjusted chain of `thm:exactness` moves the position by the kernel `draw` of the refreshed
trajectory: the flip after a rejection does not change the position. -/
theorem position_law {U B : Type*} [MeasurableSpace U] [MeasurableSpace B] {χ : Measure U} [IsProbabilityMeasure χ]
    {ρ : Measure (E × U)} {b : B} {Ψ : B → E × U → E × U} {R : E × U → E × U} {ι : B → B} {V : B → E × U → ℝ}
    (h : Paired ρ (dirac b) Ψ R ι V) (hR : ∀ z, (R z).1 = z.1) {a : E × U → ℝ≥0∞} {e : E × U → E} (ha : Measurable a)
    (he : Measurable e) (ea : ∀ p, a p = ENNReal.ofReal (min 1 (exp (-V b p)))) (ee : ∀ p, e p = (Ψ b p).1) (z : E × U) :
    ((ExactChain.adjusted h ∘ₖ refr χ) z).map Prod.fst = ExactChain.draw χ a e Prod.fst ha he measurable_fst z.1 := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg1 : Measurable fun p : E × U => g p.1 := hg.comp measurable_fst
  have mV : Measurable fun p : (E × U) × B => V p.2 p.1 := h.measW
  have mΨ : Measurable fun p : (E × U) × B => Ψ p.2 p.1 := h.measΨ
  have mR : Measurable R := h.flipρ.measurable
  have mA : Measurable fun q : E × U => ∫⁻ z', g z'.1 ∂ExactChain.adjusted h q := hg1.lintegral_kernel
  have eA : ∀ q : E × U, ∫⁻ z', g z'.1 ∂ExactChain.adjusted h q = a q * g (e q) + (1 - a q) * g q.1 := fun q => by
    rw [ExactChain.adjusted, ExactChain.lintegral_draw _ _ _ hg1, lintegral_dirac' _ (by
      have := measurable_acc mV
      exact ((this.mul (hg1.comp mΨ)).add ((measurable_const.sub this).mul (hg1.comp (mR.comp measurable_fst)))).comp
        measurable_prodMk_left)]
    have : acc (fun p : (E × U) × B => V p.2 p.1) (q, b) = a q := by
      rw [ea, acc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
    simp only [this, hR, ← ee]
  rw [lintegral_map hg measurable_fst, Kernel.lintegral_comp _ _ _ hg1, lintegral_refr mA,
      ExactChain.lintegral_draw ha he measurable_fst hg]
  exact lintegral_congr fun u => eA _

end link

/-- `trajK` is the position part of one full refresh followed by the adjusted chain of `thm:exactness` with the same
sub-moves. -/
theorem trajK_adjusted (ℓ ϑ : ℝ) (n : ℕ) : ∃ (m : ℕ) (s : Fin m → Sub) (_ : ∀ i, s (Fin.rev i) = s i)
    (_ : MeasurePreserving (fun ω : Fin m → Unit => ω ∘ Fin.rev) (dirac fun _ => ()) (dirac fun _ => ())),
    (List.ofFn fun i => (s i, ())) = mv ℓ ϑ n ∧ ∃ h : Paired (rho (L0 : LargeNoise.Sp n → ℝ)) (dirac fun _ : Fin m => ())
      (fun ω => Sampler.run field (List.ofFn fun i => (s i, ω i))) Sampler.flip (fun ω => ω ∘ Fin.rev)
      (fun ω => energy L0 field (List.ofFn fun i => (s i, ω i))),
      ∀ z, ((ExactChain.adjusted h ∘ₖ refr (unif (LargeNoise.Sp n))) z).map Prod.fst = trajK ℓ ϑ n z.1 := by
  obtain ⟨l, hl⟩ : ∃ l, l = mv ℓ ϑ n := ⟨_, rfl⟩
  have rv : l.reverse = l := by
    have hT : (DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ))).reverse = DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := rfl
    rw [hl, mv, ← moves_rev hT]
  let s : Fin l.length → Sub := fun i => (l.get i).1
  have hs : ∀ i, s (Fin.rev i) = s i := fun i => by
    have a : (Fin.rev i).1 = l.length - 1 - i.1 := by rw [Fin.val_rev]; omega
    have h1 : i.1 < l.reverse.length := by rw [List.length_reverse]; exact i.2
    have b : l.reverse[i.1] = l[(Fin.rev i).1] := by rw [List.getElem_reverse]; simp only [a]
    have c : l.reverse[i.1] = l[i.1] := by simp only [rv]
    simp only [s, List.get_eq_getElem]
    rw [← b, c]
  have mr : Measurable fun ω : Fin l.length → Unit => ω ∘ Fin.rev :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.rev i)
  have hω : MeasurePreserving (fun ω : Fin l.length → Unit => ω ∘ Fin.rev) (dirac fun _ => ()) (dirac fun _ => ()) :=
    ⟨mr, Measure.map_dirac' mr _⟩
  have e0 : (List.ofFn fun i => (s i, ())) = l := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [s]
  have h : Paired (rho (L0 : LargeNoise.Sp n → ℝ)) (dirac fun _ : Fin l.length => ())
      (fun ω => Sampler.run field (List.ofFn fun i => (s i, ω i))) Sampler.flip (fun ω => ω ∘ Fin.rev)
      (fun ω => energy L0 field (List.ofFn fun i => (s i, ω i))) := ray_paired measurable_field measurable_L0 hs hω
  have e1 : ∀ p : LargeNoise.Sp n × Dir (LargeNoise.Sp n), acW ℓ ϑ n p =
      ENNReal.ofReal (min 1 (exp (-energy L0 field (List.ofFn fun i => (s i, ())) p))) := fun p => by
    rw [e0, hl]; rfl
  have e2 : ∀ p : LargeNoise.Sp n × Dir (LargeNoise.Sp n), en ℓ ϑ n p =
      (Sampler.run field (List.ofFn fun i => (s i, ())) p).1 := fun p => by rw [e0, hl]; rfl
  refine ⟨l.length, s, hs, hω, e0.trans hl, h, fun z => ?_⟩
  exact position_law h (fun z => rfl) (measurable_acW ℓ ϑ n) (measurable_en ℓ ϑ n) e1 e2 z

/-! ### The deterministic limit of one trajectory -/

theorem tt_sq (n : ℕ) : EnergyLaw.tt n ^ 2 = ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
  rw [EnergyLaw.tt, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem hh_tt (ℓ : ℝ) (n : ℕ) : ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) = hh ℓ (EnergyLaw.tt n) := by
  rw [hh, tt_sq, rpow_neg (by positivity), div_inv_eq_mul]

theorem tt_four (n : ℕ) : (EnergyLaw.tt n ^ 4)⁻¹ = √((n : ℝ) + 1) := by
  rw [EnergyLaw.tt, ← rpow_natCast, ← rpow_mul (by positivity), ← rpow_neg (by positivity), sqrt_eq_rpow]; norm_num

theorem mv_eq (ℓ ϑ : ℝ) (n : ℕ) : mv ℓ ϑ n = moves (DKD (hh ℓ (EnergyLaw.tt n)))
    fun _ : Fin (EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n)) => () := by
  rw [mv, hh_tt, ← tt_sq]; rfl

section det

variable {n : ℕ → ℕ} {x : ∀ i, LargeNoise.Sp (n i)}

theorem D_tendsto (hn : Tendsto n atTop atTop) : Tendsto (fun i => (n i : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hn)

/-- The squared norm along points whose image under `pr` converges. -/
theorem norm_lim (hn : Tendsto n atTop atTop) {r : ℝ} (hx : Tendsto (fun i => rad (n i) (x i)) atTop (𝓝 r)) :
    Tendsto (fun i => ‖x i‖ ^ 2 / ((n i : ℝ) + 1)) atTop (𝓝 1) := by
  have D := D_tendsto hn
  have a : Tendsto (fun i => √2 * rad (n i) (x i) / √((n i : ℝ) + 1)) atTop (𝓝 0) :=
    (hx.const_mul √2).div_atTop (tendsto_sqrt_atTop.comp D)
  have := a.add_const 1
  rw [zero_add] at this
  refine this.congr fun i => ?_
  have p : (0 : ℝ) < (n i : ℝ) + 1 := by positivity
  have s := sq_sqrt p.le
  have s0 := sqrt_pos.mpr p
  have s2 : √(2 : ℝ) ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  rw [rad, sqrt_mul two_pos.le]
  field_simp
  rw [s]; ring

set_option maxHeartbeats 1000000 in
theorem det {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hn : Tendsto n atTop atTop) {u : ∀ i, Dir (LargeNoise.Sp (n i))} {s : R2}
    {a b : ℝ} (hx : Tendsto (fun i => pr (n i) (x i)) atTop (𝓝 s))
    (ha : Tendsto (fun i => ⟪x i, (u i : LargeNoise.Sp (n i))⟫) atTop (𝓝 a))
    (hb : Tendsto (fun i => √((n i : ℝ) + 1) * (u i : LargeNoise.Sp (n i)) 0) atTop (𝓝 b)) {r' : ℝ}
    (hr' : r' = -kap ℓ + (s 0 + kap ℓ) * cos (√2 * ϑ) + a * sin (√2 * ϑ)) :
    Tendsto (fun i => W ℓ ϑ (n i) (x i, u i)) atTop (𝓝 (kap ℓ * (s 0 - r'))) ∧
      Tendsto (fun i => pr (n i) (en ℓ ϑ (n i) (x i, u i))) atTop (𝓝 !₂[r', cos ϑ * s 1 + sin ϑ * b]) := by
  have c0 : Tendsto (fun i => rad (n i) (x i)) atTop (𝓝 (s 0)) :=
    ((by fun_prop : Continuous fun v : R2 => v 0).tendsto s).comp hx
  have c1 : Tendsto (fun i => x i 0) atTop (𝓝 (s 1)) := ((by fun_prop : Continuous fun v : R2 => v 1).tendsto s).comp hx
  have D := D_tendsto hn
  have nR : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  let t : ℕ → ℝ := fun i => EnergyLaw.tt (n i)
  have tpos : ∀ i, 0 < t i := fun i => EnergyLaw.tt_pos _
  have tlim : Tendsto t atTop (𝓝 0) := EnergyLaw.tt_tendsto.comp hn
  let z : ∀ i, Phase (LargeNoise.Sp (n i)) := fun i => (x i, u i)
  have hnn : ∀ i, nn (t i) = cod (LargeNoise.Sp (n i)) := fun i => by
    have := cod_Sp (n i)
    rw [EnergyLaw.nn_tt]; exact_mod_cast this.symm
  have ev0 : ∀ᶠ i in atTop, 0 < n i := hn.eventually_gt_atTop 0
  -- the ratio of the two normalizations
  have ρ1 : Tendsto (fun i => √(2 * ((n i : ℝ) + 1)) / √(2 * (n i : ℝ))) atTop (𝓝 1) := by
    have e : ∀ᶠ i in atTop, √(1 + ((n i : ℝ))⁻¹) = √(2 * ((n i : ℝ) + 1)) / √(2 * (n i : ℝ)) := by
      filter_upwards [ev0] with i hi
      have p : (0 : ℝ) < n i := by exact_mod_cast hi
      rw [← sqrt_div (by positivity)]
      congr 1; field_simp
    have := ((tendsto_inv_atTop_zero.comp nR).const_add 1).sqrt
    simp only [Function.comp_def, add_zero, sqrt_one] at this
    exact this.congr' e
  have s2n : Tendsto (fun i => √(2 * (n i : ℝ))) atTop atTop := tendsto_sqrt_atTop.comp (nR.const_mul_atTop two_pos)
  have s2D : Tendsto (fun i => √(2 * ((n i : ℝ) + 1))) atTop atTop := tendsto_sqrt_atTop.comp (D.const_mul_atTop two_pos)
  -- the start in the radial plane
  let mt : ℕ → ℝ := fun i => (mm (z i) - (n i : ℝ)) / √(2 * (n i : ℝ))
  have mt1 : Tendsto mt atTop (𝓝 (s 0)) := by
    have e : ∀ᶠ i in atTop, rad (n i) (x i) * (√(2 * ((n i : ℝ) + 1)) / √(2 * (n i : ℝ))) +
        (1 - ⟪x i, (u i : LargeNoise.Sp (n i))⟫ ^ 2) / √(2 * (n i : ℝ)) = mt i := by
      filter_upwards [ev0] with i hi
      have p : (0 : ℝ) < n i := by exact_mod_cast hi
      have q1 := (sqrt_pos.mpr (by positivity : 0 < 2 * ((n i : ℝ) + 1))).ne'
      have q2 := (sqrt_pos.mpr (by positivity : 0 < 2 * (n i : ℝ))).ne'
      simp only [mt, rad, mm, qq, z]
      field_simp
      ring
    have := (c0.mul ρ1).add ((((ha.pow 2).const_sub 1)).div_atTop s2n)
    rw [mul_one, add_zero] at this
    exact this.congr' e
  have mpos : ∀ᶠ i in atTop, 0 < mm (z i) := by
    have a1 : Tendsto (fun i => mt i + √(2 * (n i : ℝ)) / 2) atTop atTop := mt1.add_atTop (s2n.atTop_div_const two_pos)
    filter_upwards [a1.eventually_gt_atTop 0, ev0] with i h1 hi
    have p : (0 : ℝ) < n i := by exact_mod_cast hi
    have q2 := sqrt_pos.mpr (by positivity : 0 < 2 * (n i : ℝ))
    have q3 := sq_sqrt (by positivity : 0 ≤ 2 * (n i : ℝ))
    have h2 := mul_pos h1 q2
    simp only [mt] at h2
    rw [add_mul, div_mul_cancel₀ _ q2.ne'] at h2
    nlinarith
  let V : ℕ → ℂ := fun i => VV ℓ (t i) (z i)
  have Vre : ∀ i, (V i).re = mt i + kap ℓ := fun i => by simp only [V, VV, mt, t, EnergyLaw.nn_tt]
  have Vim : ∀ i, (V i).im = ⟪x i, (u i : LargeNoise.Sp (n i))⟫ := fun i => rfl
  have Vr : Tendsto (fun i => (V i).re) atTop (𝓝 (s 0 + kap ℓ)) := by simp only [Vre]; exact mt1.add_const _
  have Vi : Tendsto (fun i => (V i).im) atTop (𝓝 a) := by simp only [Vim]; exact ha
  have cplx : ∀ {f : ℕ → ℂ} {p q : ℝ}, Tendsto (fun i => (f i).re) atTop (𝓝 p) → Tendsto (fun i => (f i).im) atTop (𝓝 q) →
      Tendsto f atTop (𝓝 ⟨p, q⟩) := fun {f p q} hp hq => by
    have := ((Complex.continuous_ofReal.tendsto _).comp hp).add
      (((Complex.continuous_ofReal.tendsto _).comp hq).mul_const Complex.I)
    rw [← Complex.mk_eq_add_mul_I] at this
    exact this.congr fun i => (Complex.mk_eq_add_mul_I _ _).symm
  have V1 := cplx Vr Vi
  let T : ℕ → ℂ := fun i => tag (t i) (EuclideanSpace.single 0 1 : LargeNoise.Sp (n i)) (z i)
  have Tr : Tendsto (fun i => (T i).re) atTop (𝓝 (s 1)) := by
    refine c1.congr fun i => ?_
    simp only [T, tag, z]; rw [EuclideanSpace.inner_single_left]; simp
  have Ti : Tendsto (fun i => (T i).im) atTop (𝓝 b) := by
    refine hb.congr fun i => ?_
    simp only [T, tag, z]
    rw [EuclideanSpace.inner_single_left, div_eq_inv_mul, tt_four]; simp
  have T1 := cplx Tr Ti
  -- the bounds
  have bdd : ∀ᶠ i in atTop, ‖V i‖ ≤ 1 / t i / 2 := by
    have : Tendsto (fun i => ‖V i‖ * t i) atTop (𝓝 0) := by simpa using V1.norm.mul tlim
    filter_upwards [this.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i h
    rw [div_div, le_div_iff₀ (by have := tpos i; positivity)]; linarith
  obtain ⟨C, hC, t₀, ht₀, H⟩ := tag_uniform hℓ hϑ
  obtain ⟨C', hC', t₁, ht₁, H'⟩ := uniform_limit hℓ hϑ
  let K : ℕ → ℕ := fun i => EnergyLaw.steps ℓ ϑ (t i)
  have hK : ∀ i, |(K i : ℝ) * (ℓ * t i ^ 2) - ϑ| ≤ ℓ * t i ^ 2 / 2 := fun i => floor_steps (by have := tpos i; positivity) hϑ
  have et0 : ∀ᶠ i in atTop, t i ≤ t₀ := (tlim.eventually (gt_mem_nhds ht₀)).mono fun _ h => h.le
  have et1 : ∀ᶠ i in atTop, t i ≤ t₁ := (tlim.eventually (gt_mem_nhds ht₁)).mono fun _ h => h.le
  let zK : ∀ i, Phase (LargeNoise.Sp (n i)) := fun i => (stp (hh ℓ (t i)))^[K i] (z i)
  have run_eq : ∀ i, Sampler.run field (mv ℓ ϑ (n i)) (z i) = zK i := fun i => by rw [mv_eq]; exact run_iter _ _ _
  have small : ∀ {f : ℕ → ℝ} {L : ℝ}, Tendsto f atTop (𝓝 L) → Tendsto (fun i => f i * t i ^ 2) atTop (𝓝 0) := fun {f L} h => by
    have := h.mul (tlim.pow 2)
    simpa using this
  have b1 : Tendsto (fun i => VV ℓ (t i) (zK i) - rot (√2 * ϑ) (V i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (small ((V1.norm.const_add 1).const_mul C))
    filter_upwards [et0, mpos, bdd, ev0] with i h1 h2 h3 h4
    exact (H _ (t i) (K i) (z i) (EuclideanSpace.single 0 1) (tpos i) h1 (hnn i) (by rw [cod_Sp]; exact h4) h2 h3 (hK i)).1
  have b2 : Tendsto (fun i => tag (t i) (EuclideanSpace.single 0 1 : LargeNoise.Sp (n i)) (zK i) - rot ϑ (T i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (small (T1.norm.const_mul C))
    filter_upwards [et0, mpos, bdd, ev0] with i h1 h2 h3 h4
    exact (H _ (t i) (K i) (z i) (EuclideanSpace.single 0 1) (tpos i) h1 (hnn i) (by rw [cod_Sp]; exact h4) h2 h3 (hK i)).2
  -- the end in the radial plane
  have reT : Tendsto Complex.re (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_re.tendsto 0
  have imT : Tendsto Complex.im (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_im.tendsto 0
  let mK : ℕ → ℝ := fun i => (mm (zK i) - (n i : ℝ)) / √(2 * (n i : ℝ))
  have mK1 : Tendsto mK atTop (𝓝 r') := by
    have h1 := (reT.comp b1).add ((Vr.const_mul (cos (√2 * ϑ))).add (Vi.const_mul (sin (√2 * ϑ))))
    have h2 := h1.sub_const (kap ℓ)
    have e : 0 + (cos (√2 * ϑ) * (s 0 + kap ℓ) + sin (√2 * ϑ) * a) - kap ℓ = r' := by rw [hr']; ring
    rw [e] at h2
    refine h2.congr fun i => ?_
    simp only [Function.comp_def, Complex.sub_re, rot, VV, mK, t, EnergyLaw.nn_tt]
    ring
  have qK1 : Tendsto (fun i => qq (zK i)) atTop (𝓝 (0 + (cos (√2 * ϑ) * a - sin (√2 * ϑ) * (s 0 + kap ℓ)))) := by
    refine ((imT.comp b1).add ((Vi.const_mul (cos (√2 * ϑ))).sub (Vr.const_mul (sin (√2 * ϑ))))).congr fun i => ?_
    simp only [Function.comp_def, Complex.sub_im, rot, VV]
    ring
  have rK : Tendsto (fun i => rad (n i) (zK i).1) atTop (𝓝 r') := by
    have e : ∀ᶠ i in atTop, mK i / (√(2 * ((n i : ℝ) + 1)) / √(2 * (n i : ℝ))) + (qq (zK i) ^ 2 - 1) / √(2 * ((n i : ℝ) + 1)) =
        rad (n i) (zK i).1 := by
      filter_upwards [ev0] with i hi
      have p : (0 : ℝ) < n i := by exact_mod_cast hi
      have q1 := (sqrt_pos.mpr (by positivity : 0 < 2 * ((n i : ℝ) + 1))).ne'
      have q2 := (sqrt_pos.mpr (by positivity : 0 < 2 * (n i : ℝ))).ne'
      simp only [mK, rad, mm]
      field_simp
      ring
    have := (mK1.div ρ1 one_ne_zero).add (((qK1.pow 2).sub_const 1).div_atTop s2D)
    rw [div_one, add_zero] at this
    exact this.congr' e
  have tK : Tendsto (fun i => (zK i).1 0) atTop (𝓝 (cos ϑ * s 1 + sin ϑ * b)) := by
    have h1 := (reT.comp b2).add ((Tr.const_mul (cos ϑ)).add (Ti.const_mul (sin ϑ)))
    rw [zero_add] at h1
    refine h1.congr fun i => ?_
    simp only [Function.comp_def, Complex.sub_re, rot, tag]
    rw [EuclideanSpace.inner_single_left]; simp
  constructor
  · -- the energy error
    have h1 : Tendsto (fun i => W ℓ ϑ (n i) (x i, u i) - Flim ℓ ϑ (V i)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (small ((V1.norm.const_add 1).const_mul C'))
      filter_upwards [et1, mpos, bdd, ev0] with i h1 h2 h3 h4
      have e : W ℓ ϑ (n i) (x i, u i) = EnergyLaw.WW ℓ (t i) (K i) (V i) := by
        have := energy_eq hℓ (tpos i) (hnn i) (by rw [cod_Sp]; exact h4) (K i) h2
        rw [← this]
        change energy L0 field (mv ℓ ϑ (n i)) (z i) = _
        rw [mv_eq]
      rw [e]
      exact H' (t i) (K i) (fun k => (Phi ℓ (t i))^[k] (V i)) (tpos i) h1 h3 (hK i) fun k => Function.iterate_succ_apply' _ _ _
    have h2 : Tendsto (fun i => Flim ℓ ϑ (V i)) atTop (𝓝 (kap ℓ * ((s 0 + kap ℓ) * (1 - cos (√2 * ϑ)) - a * sin (√2 * ϑ)))) :=
      ((Vr.mul_const _).sub (Vi.mul_const _)).const_mul _
    have h3 := h1.add h2
    have e : 0 + kap ℓ * ((s 0 + kap ℓ) * (1 - cos (√2 * ϑ)) - a * sin (√2 * ϑ)) = kap ℓ * (s 0 - r') := by rw [hr']; ring
    rw [e] at h3
    exact h3.congr fun i => by ring
  · -- the end point
    have e : ∀ i, en ℓ ϑ (n i) (x i, u i) = (zK i).1 := fun i => congrArg Prod.fst (run_eq i)
    simp only [e]
    have h : Tendsto (fun i => ![rad (n i) (zK i).1, (zK i).1 0]) atTop (𝓝 ![r', cos ϑ * s 1 + sin ϑ * b]) := by
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      · exact rK
      · exact tK
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h

end det

end RTS.LargeRadialChain
