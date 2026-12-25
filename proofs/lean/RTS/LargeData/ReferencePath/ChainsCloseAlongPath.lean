import RTS.LargeData.ReferencePath.StaysCloseToReference
import RTS.LargeData.ReferencePath.RunMaximum

/-!
# The two chains stay close along the whole path (paper: `thm:large-data`)

`BigPath.rate` bounds the distance of the chain and its reference chain at one time. Here the bound holds for all times `k ≤ T / e²` at once, outside of an event with a
probability of the order `e²`. The distance `Ph` of the corrected positions grows by a factor `1 + O(e²)` in one step, so the maximal inequality `BigAlgoMax.maxi_pair`
applies to it. The velocities and the distance of the reference chain from the mode have bounded fourth moments, and for them a sum over the steps is enough.

* `whole`: the midpoints, in units of `e`, and the velocities times `e`;
* `radius`: the distance of the reference chain from the mode;
* `pos_le`: the positions in terms of the midpoints and the velocities.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigAlgoCore

open GrowRuns BigDefs BigCorr BigPairVel BigPairStep BigPath
open ChainStep (mid)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positions are at most as far apart as the midpoints and the velocities. -/
theorem pos_le {h e C : ℝ} (e0 : 0 < e) (C1 : 1 ≤ C) (h0 : 0 ≤ h) (hh : h ≤ C * e ^ 2) (z z' : E × E) :
    ‖z.1 - z'.1‖ / e ≤ C * (dd h e (z, z') + e * ‖z.2‖ + e * ‖z'.2‖) := by
  have k : z.1 - z'.1 = (mid h z - mid h z') - (h / 2) • (z.2 - z'.2) := by unfold mid; module
  have d0 : 0 ≤ dd h e (z, z') := by unfold dd; positivity
  have a : ‖mid h z - mid h z'‖ = e * dd h e (z, z') := by unfold dd; field_simp
  have b : ‖(h / 2) • (z.2 - z'.2)‖ ≤ e * (C * (e * ‖z.2‖ + e * ‖z'.2‖)) := by
    rw [norm_smul, norm_of_nonneg (by positivity)]
    calc h / 2 * ‖z.2 - z'.2‖ ≤ (C * e ^ 2) * (‖z.2‖ + ‖z'.2‖) := by gcongr; exacts [by linarith, norm_sub_le _ _]
      _ = _ := by ring
  rw [div_le_iff₀ e0, k]
  refine (norm_sub_le _ _).trans ((add_le_add (le_of_eq a) b).trans ?_)
  have := mul_le_mul_of_nonneg_right C1 (mul_nonneg e0.le d0)
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The reference chain leaves a ball of a fixed radius within `T / e²` steps only with a probability of the order `e²`.** -/
theorem radius {C α T C₀ : ℝ} (α0 : 0 < α) : ∃ M, 0 ≤ M ∧ ∀ {B : Type u} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α →
    ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k₀ : ℕ, k₀ * e ^ 2 ≤ T → ∀ δ, 0 < δ →
    paths μ ν {o | ∃ k ≤ k₀, δ ≤ ‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ ∨ δ ≤ e * ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ∨
      δ ≤ e * ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖} ≤ ENNReal.ofReal (M * e ^ 2 / δ ^ 4) := by
  obtain ⟨M₁, M₁0, mom⟩ := BigMom.moments.{u} (E := E) (C := C) (T := T) (C₀ := C₀) α0
  refine ⟨(|T| + 1) * M₁, by positivity, ?_⟩
  intro B _ _ _ p H s n K m q₀ h c σ e N ν _ hν μ _ hμ k₀ hk₀ δ δ0
  have e0 := N.e0
  have r1 := fun j => BigIter.run_meas2 (F1_meas N) measurable_id j
  have r0 := fun j => BigIter.run_meas2 (F0_meas (H := H) (n := n) (K := K) (m := m) (q₀ := q₀) (h := h) (c := c) (σ := σ)) measurable_id j
  have mm : Measurable (mid h : E × E → E) := by unfold mid; fun_prop
  have main := BigAlgoMax.union (P := paths μ ν) (t := (δ / e) ^ 4) (D := M₁) (n := k₀)
    (f := fun k o => (‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ / e) ^ 4 + ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 4 +
      ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ^ 4)
    (s := fun k => {o | δ ≤ ‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ ∨ δ ≤ e * ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ∨
      δ ≤ e * ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖})
    (fun k => ((((mm.comp (r0 k)).sub_const m).norm.div_const e).pow_const 4 |>.add ((r0 k).snd.norm.pow_const 4)).add ((r1 k).snd.norm.pow_const 4))
    (by positivity) (fun k hk => mom N ν hν μ hμ k (le_trans (by gcongr) hk₀)) (fun k o ho => by
      have p4 : ∀ x : ℝ, δ / e ≤ x → (δ / e) ^ 4 ≤ x ^ 4 := fun x hx => pow_le_pow_left₀ (by positivity) hx 4
      have a1 : 0 ≤ (‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ / e) ^ 4 := by positivity
      have a2 : 0 ≤ ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 4 := by positivity
      have a3 : 0 ≤ ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ^ 4 := by positivity
      rcases ho with ho | ho | ho
      · have := p4 _ (div_le_div_of_nonneg_right ho e0.le); linarith
      · have := p4 _ ((div_le_iff₀' e0).mpr ho); linarith
      · have := p4 _ ((div_le_iff₀' e0).mpr ho); linarith)
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have k1 : (k₀ + 1 : ℝ) * e ^ 2 ≤ |T| + 1 := by
    have h1 := le_abs_self T
    have h2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le N.e1
    linarith
  calc (k₀ + 1 : ℝ) * (M₁ / (δ / e) ^ 4) = ((k₀ + 1 : ℝ) * e ^ 2) * M₁ * e ^ 2 / δ ^ 4 := by field_simp
    _ ≤ (|T| + 1) * M₁ * e ^ 2 / δ ^ 4 := by gcongr

/-- **The chain stays close to its reference chain along the whole path.** Both start at the same point and use the same batches and refresh vectors. For all `k ≤ T / e²` at
once, the distance of the midpoints in units of `e` is below `δ`, except with probability `M e² / δ⁴`. The number `M` is fixed before the chain, the scores and the number `e`. -/
theorem whole {C α T C₀ : ℝ} (α0 : 0 < α) : ∃ M, 0 ≤ M ∧ ∀ {B : Type u} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α →
    ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k₀ : ℕ, k₀ * e ^ 2 ≤ T → ∀ δ, 0 < δ → δ ≤ 1 →
    paths μ ν {o | ∃ k ≤ k₀, δ ≤ dd h e (run (F1 s n K h c σ) o.1 o.2 k, run (F0 H n K m q₀ h c σ) o.1 o.2 k) + e * ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ +
      e * ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖} ≤ ENNReal.ofReal (M * e ^ 2 / δ ^ 4) := by
  by_cases ok : 1 ≤ C ∧ α ≤ 1
  swap
  · exact ⟨0, le_rfl, fun N => absurd ⟨N.C1, N.α1⟩ ok⟩
  obtain ⟨C1, α1⟩ := ok
  obtain ⟨M₁, M₁0, mom⟩ := BigMom.moments.{u} (E := E) (C := C) (T := T) (C₀ := C₀) α0
  obtain ⟨M₀, M₀0, rad⟩ := radius.{u} (E := E) (C := C) (T := T) (C₀ := C₀) α0
  obtain ⟨C', hC'⟩ : ∃ C', C' = C / α := ⟨_, rfl⟩
  have CC : C ≤ C' := by rw [hC', le_div_iff₀ α0]; nlinarith
  have hα : 1 ≤ C' * α := by rw [hC', div_mul_cancel₀ _ α0.ne']; exact C1
  have C1' : 1 ≤ C' := C1.trans CC
  have C0' : 0 < C' := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 + (Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2) := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by
    have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2) := by positivity
    linarith
  obtain ⟨-, a2, a3⟩ := consts C1' G1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = wt C' G := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ c5, c5 = c₅ C' G := ⟨_, rfl⟩
  rw [← hΛ] at a2
  rw [← hc5] at a3
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = max C₀ 0 := ⟨_, rfl⟩
  have D0 : 0 ≤ D₀ := by rw [hD₀]; exact le_max_right _ _
  obtain ⟨MR, hMR⟩ : ∃ MR, MR = 4 * 1 + 4 * M₁ := ⟨_, rfl⟩
  have MR0 : 0 ≤ MR := by rw [hMR]; positivity
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = exp (c5 * |T|) * (4 * C' ^ 4 * (1 + D₀) + |T| * c5 * MR) := ⟨_, rfl⟩
  have M₂0 : 0 ≤ M₂ := by rw [hM₂]; positivity
  refine ⟨(M₂ + M₀) * (8 * C' ^ 2) ^ 4, by positivity, ?_⟩
  intro B _ _ _ p H s n K m q₀ h c σ e N ν _ hν μ _ hμ k₀ hk₀ δ δ0 δ1
  have N' := mono N CC
  have e0 := N.e0
  have mF := F1_meas N
  have mF' := F0_meas (H := H) (n := n) (K := K) (m := m) (q₀ := q₀) (h := h) (c := c) (σ := σ)
  -- the level for the corrected positions and for the velocities
  obtain ⟨η, hη⟩ : ∃ η, η = δ / (8 * C' ^ 2) := ⟨_, rfl⟩
  have C2 : 1 ≤ C' ^ 2 := one_le_pow₀ C1'
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have δη : δ = 8 * C' ^ 2 * η := by rw [hη]; field_simp
  have start : ∫⁻ z, ENNReal.ofReal (Ph p K m q₀ h c e Λ (z, z)) ∂μ ≤ ENNReal.ofReal (4 * C' ^ 4 * e ^ 2 * 1 + 4 * C' ^ 4 * e ^ 2 * D₀) := by
    refine lin2 (g := fun _ => 1) (k := fun z => (‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) (by positivity) (by positivity) (fun _ => zero_le_one) (fun _ => by positivity)
      zero_le_one D0 measurable_const (fun z => ?_) (by simp) (hμ.trans (ENNReal.ofReal_le_ofReal (by rw [hD₀]; exact le_max_left _ _)))
    have h1 := Ph_start (Λ := Λ) N' hα z
    have h2 : ‖z.2‖ ^ 2 ≤ 1 + ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) := by
      have : 0 ≤ (‖mid h z - m‖ / e) ^ 4 := by positivity
      nlinarith [sq_nonneg (‖z.2‖ ^ 2 - 1)]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * C' ^ 4 * e ^ 2 by positivity)
    linarith
  have hR : ∀ j < k₀, ∫⁻ o, ENNReal.ofReal (rr m h e (run (F1 s n K h c σ) o.1 o.2 j, run (F0 H n K m q₀ h c σ) o.1 o.2 j) ^ 2) ∂paths μ ν ≤ ENNReal.ofReal MR :=
    fun j hj => by
      rw [hMR]
      exact lin2 (by norm_num) (by norm_num) (fun _ => zero_le_one) (fun _ => by positivity) zero_le_one M₁0 measurable_const (fun o => rr_le _) (by simp)
        (mom N ν hν μ hμ j (le_trans (by gcongr) hk₀))
  have far := BigAlgoMax.maxi_pair (ρ := ν.prod (stdGaussian E)) mF mF' (μ := μ) (Ph_cont (Λ := Λ) N).measurable (rr_cont.pow 2).measurable (fun q => Ph_nonneg (by linarith) q)
    (fun _ => sq_nonneg _) (a := c5 * e ^ 2) (b := c5 * e ^ 4) (G₀ := 4 * C' ^ 4 * e ^ 2 * 1 + 4 * C' ^ 4 * e ^ 2 * D₀) (M := MR) (t := η ^ 2) (by positivity) (by positivity)
    (by positivity) MR0 (by positivity) (fun z z' => by rw [hc5, hΛ]; exact Ph_step N' hα hν hG z z') start k₀ hR
  have kT : (k₀ : ℝ) * e ^ 2 ≤ |T| := hk₀.trans (le_abs_self T)
  have far' := far.trans (ENNReal.ofReal_le_ofReal (show _ ≤ M₂ * e ^ 2 / η ^ 2 by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc exp (c5 * e ^ 2 * k₀) * (4 * C' ^ 4 * e ^ 2 * 1 + 4 * C' ^ 4 * e ^ 2 * D₀ + k₀ * (c5 * e ^ 4) * MR)
        = exp (c5 * (k₀ * e ^ 2)) * (4 * C' ^ 4 * (1 + D₀) + (k₀ * e ^ 2) * c5 * MR) * e ^ 2 := by
          rw [show c5 * e ^ 2 * (k₀ : ℝ) = c5 * (k₀ * e ^ 2) by ring]; ring
      _ ≤ exp (c5 * |T|) * (4 * C' ^ 4 * (1 + D₀) + |T| * c5 * MR) * e ^ 2 := by gcongr
      _ = M₂ * e ^ 2 := by rw [hM₂]))
  have near := rad N ν hν μ hμ k₀ hk₀ η η0
  -- outside of the two events the midpoints are close for all steps
  refine (measure_mono (t := {o : (E × E) × (ℕ → B × E) | ∃ k ≤ k₀, η ^ 2 ≤ Ph p K m q₀ h c e Λ (run (F1 s n K h c σ) o.1 o.2 k, run (F0 H n K m q₀ h c σ) o.1 o.2 k)} ∪
    {o | ∃ k ≤ k₀, η ≤ ‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ ∨ η ≤ e * ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ∨
      η ≤ e * ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖}) ?_).trans ((measure_union_le _ _).trans ((add_le_add far' near).trans ?_))
  · rintro o ⟨k, hk, ho⟩
    by_contra no
    rw [Set.mem_union, not_or] at no
    obtain ⟨n1, n2⟩ := no
    have b1 : Ph p K m q₀ h c e Λ (run (F1 s n K h c σ) o.1 o.2 k, run (F0 H n K m q₀ h c σ) o.1 o.2 k) < η ^ 2 := by
      by_contra x; exact n1 ⟨k, hk, not_lt.mp x⟩
    have b2 : e * ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ < η := by by_contra x; exact n2 ⟨k, hk, Or.inr (Or.inl (not_lt.mp x))⟩
    have b3 : e * ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ < η := by by_contra x; exact n2 ⟨k, hk, Or.inr (Or.inr (not_lt.mp x))⟩
    have b4 := dd_le N' hα a2 (run (F1 s n K h c σ) o.1 o.2 k, run (F0 H n K m q₀ h c σ) o.1 o.2 k)
    obtain ⟨d, hd⟩ : ∃ d, d = dd h e (run (F1 s n K h c σ) o.1 o.2 k, run (F0 H n K m q₀ h c σ) o.1 o.2 k) := ⟨_, rfl⟩
    rw [← hd] at ho b4
    have b5 : e ^ 2 * ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 2 ≤ η ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) b3.le 2
    have b6 : d ≤ 6 * C' ^ 2 * η := by
      refine le_of_sq_le_sq (b4.trans ?_) (by positivity)
      calc _ ≤ 18 * C' ^ 4 * (η ^ 2 + η ^ 2) := by gcongr
        _ = _ := by ring
    have b7 := mul_le_mul_of_nonneg_right C2 η0.le
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : M₂ * e ^ 2 / η ^ 2 ≤ M₂ * e ^ 2 / η ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_of_le_one η0.le η1 (by norm_num))
    calc _ ≤ M₂ * e ^ 2 / η ^ 4 + M₀ * e ^ 2 / η ^ 4 := by gcongr
      _ = _ := by
        have X0 : 0 < 8 * C' ^ 2 := by positivity
        rw [δη, mul_pow (8 * C' ^ 2) η 4]
        generalize 8 * C' ^ 2 = X at X0 ⊢
        field_simp

end RTS.BigAlgoCore
