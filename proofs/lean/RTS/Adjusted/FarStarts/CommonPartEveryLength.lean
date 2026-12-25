import RTS.Adjusted.FarStarts.CommonPartShort
import RTS.Bias.EveryLength.DoeblinAccessRank
import RTS.Bias.EveryLength.FixedLengthInputs

/-!
# A common part of a few steps at every trajectory length, any lists of sub-moves (paper: `prop:kdk-ergodic`, `thm:every-length`)

The trajectories use random lists of schemes, and the laws of their lengths converge to a law with a point `T > 0` in its support.
All trajectories with a length near `T` are close to the flow at time `T`, and their second differences have a common bound. So
`ClasDoeb.doeblin_fix` gives a common part.

* `word_reg`: bounds for the first and the second differences of a trajectory that are the same for all lists of sub-moves.
* `len_low`: the probability that the length lies in an interval.
* `minor_any`: a common part of a fixed number of steps of the unadjusted chain on a ball, with constants that do not depend on
  the schemes in the list and on `K ≥ K₀`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.KergPair

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasPath BiasDrift
  BiasGauss GapSteer GapNoiseDoeblin MixtWord KergFar KergRev KergShort ZigRev ZigSec ZigNoise ZigErg ClasNear ClasDoeb

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {m b M Γ γ : ℝ}

/-- **First and second differences of a trajectory.** The bound is the same for all lists of sub-moves of length at most `S`. -/
theorem word_reg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) :
    ∃ C, 1 ≤ C ∧ ∀ T : List Sub, Traj S T → Reg (st (fld (scr L)) T) R C := by
  obtain ⟨Cg, Cg0, hC⟩ := field_bd h hD (R := R + S) (sb := 0) (Ls := 0) (by positivity) le_rfl le_rfl
  obtain ⟨Cs, Cs0, hS⟩ := gn_dd h hD (R + S) (sb := 0) (Ls := 0) (Gs := 0) le_rfl le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = Cg + Cs := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨exp (12 * (S * (1 + 3 * c))), one_le_exp (by positivity), fun T₁ hT => ?_⟩
  have F := hC (fun _ => 0) (by simp) (by simp) 1 zero_le_one one_le_two 0
  have D := hS (fun _ => 0) (lev2_const (by simp)) 1 zero_le_one one_le_two 0
  simp only [gn_clean, norm_zero, add_zero, mul_one] at F D
  have le1 : Cg ≤ c := by rw [hc]; linarith
  have le2 : Cs ≤ c := by rw [hc]; linarith
  have f1 : ∀ (_ : Unit) (y : E), ‖y‖ ≤ R + S → ‖fld (scr L) y‖ ≤ c := fun _ y hy => (F.1 y hy).trans le1
  have f2 : ∀ (_ : Unit) (y y' : E), ‖y‖ ≤ R + S → ‖y'‖ ≤ R + S → ‖fld (scr L) y - fld (scr L) y'‖ ≤ c * ‖y - y'‖ :=
    fun _ y y' _ _ => (F.2 y y').trans (mul_le_mul_of_nonneg_right le1 (norm_nonneg _))
  obtain ⟨d1, d2, d3⟩ := hT.len
  obtain ⟨T, hT'⟩ : ∃ T, T = T₁.map fun s => (s, ()) := ⟨_, rfl⟩
  have aT : arcs T ≤ S := by rw [hT', (list_ex T₁ 0 0).2.1, d1]; exact hT.le
  have eT : ex (fun _ : Unit => c) (fun _ => c) T ≤ S * (1 + 3 * c) := by
    rw [hT', (list_ex T₁ c c).1, d1, d2]
    have := mul_le_mul_of_nonneg_right hT.le (by positivity : 0 ≤ 1 + 3 * c)
    linarith
  have eX : ∀ z : Phase E, st (fld (scr L)) T₁ z = Sampler.run (fun _ : Unit => fld (scr L)) T z := fun z => by rw [hT']; rfl
  refine ⟨fun z z' hz hz' => ?_, fun lm l0 z₀ z₁ z₂ h0 h1 h2 => ?_⟩
  · rw [eX, eX]
    obtain ⟨r1, -, -⟩ := run_dev (g := fun _ : Unit => fld (scr L)) (fun _ => c0) (fun _ => c0) (x₀ := 0) (ρ := R + S)
      (fun ζ y hy => f1 ζ y (by simpa using hy)) (fun ζ y y' hy hy' => f2 ζ y y' (by simpa using hy) (by simpa using hy')) T z z'
      (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith)
    exact r1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
      have : 0 ≤ S * (1 + 3 * c) := by positivity
      linarith)) (by positivity))
  · rw [eX, eX, eX]
    refine (ZigSec.run_dd (g := fun _ : Unit => fld (scr L)) (G := fun _ => c) (fun _ => c0) (ρ := R + S) f1 f2 l0
      (fun _ y₀ y₁ y₂ r0 r1 r2 => (D lm l0 y₀ y₁ y₂ r0 r1 r2).trans (mul_le_mul_of_nonneg_right le2 (by positivity))) T z₀ z₁ z₂
      (by linarith) (by linarith) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (Ph_nonneg l0 _ _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reg_mono {F : Phase E → Phase E} {R C C' : ℝ} (H : Reg F R C) (hC : C ≤ C') : Reg F R C' where
  lip z z' hz hz' := (H.lip z z' hz hz').trans (mul_le_mul_of_nonneg_right hC (by positivity))
  sd lm l0 z₀ z₁ z₂ h0 h1 h2 := (H.sd lm l0 z₀ z₁ z₂ h0 h1 h2).trans (mul_le_mul_of_nonneg_right hC (Ph_nonneg l0 _ _ _))

/-- The probability that the length lies in an interval, from the probabilities of the numbers of steps. -/
theorem len_low {ι J : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {P : Measure ι} {w : ι →
    List J} {K : ℕ}
    {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) (hlen : ∀ k, k ≤ K → P {i | (w i).length = k} = ENNReal.ofReal (p k)) {t a' b' g : ℝ}
    (hg : g ≤ ∑ k ∈ wd t a' b' K, p k) :
    ENNReal.ofReal g ≤ P {i | a' ≤ (w i).length * t ∧ (w i).length * t ≤ b'} := by
  calc ENNReal.ofReal g ≤ ENNReal.ofReal (∑ k ∈ wd t a' b' K, p k) := ENNReal.ofReal_le_ofReal hg
    _ = ∑ k ∈ wd t a' b' K, P ((fun i => (w i).length) ⁻¹' {k}) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => p0 k]
        exact Finset.sum_congr rfl fun k hk => (hlen k (Finset.mem_range_succ_iff.mp (Finset.mem_filter.mp hk).1)).symm
    _ = P ((fun i => (w i).length) ⁻¹' ↑(wd t a' b' K)) :=
        sum_measure_preimage_singleton _ fun k _ => (Set.to_countable _).measurableSet
    _ ≤ _ := measure_mono fun i hi => by
        have hi' : (w i).length ∈ wd t a' b' K := Finset.mem_coe.mp hi
        exact (Finset.mem_filter.mp hi').2

/-- **A common part of the unadjusted chain at every length.** The limit law of the length has a point `T > 0` in its support.
The constants do not depend on the law of the schemes in the list and on `K ≥ K₀`. -/
theorem minor_any [Nontrivial E] {J : Type} [Fintype J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : J → List Sub}
    (hl : ∀ j, Pos (l j)) (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) {S : ℝ} (S0 : 0 < S) {pr : ℕ → ℕ → ℝ}
    {ν : Measure ℝ} (H : Law S pr ν) {T : ℝ} (Ts : T ∈ ν.support) (T0 : 0 < T) (r₀ : ℝ) :
    ∃ (K₀ n₀ : ℕ) (ε : ℝ), 1 ≤ K₀ ∧ 1 ≤ n₀ ∧ 0 < ε ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ (ι : Type) [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P]
        (w : ι → List J), (∀ i, (w i).length ≤ K) → (∀ k, k ≤ K → P {i | (w i).length = k} = ENNReal.ofReal (pr K k)) →
          ∃ ν' : Measure E, ENNReal.ofReal ε ≤ ν' univ ∧
            ∀ x, ‖x‖ ≤ r₀ → ν' ≤ (ker ((unif E).prod P) (wF L fun i => mw l (S / K) (w i)) ^ n₀) x := by
  have hF := fld_lip h
  -- the Doeblin condition for maps near the flow at time `T`
  have pth : ∀ z, ‖(fl L T z).1 - z.1‖ ≤ T := fun z => (disp_flow hF T z).trans (by rw [abs_of_pos T0])
  obtain ⟨R₀, R00, dob⟩ := doeblin_fix (continuous_flow_right hF T) (flow_flip_flow hF T) T0.le pth (far_all h hD T0)
  obtain ⟨Cf, Cf1, HC⟩ := flow_reg h hD (S := T) R00 T0.le
  obtain ⟨Cw, Cw1, HW⟩ := word_reg h hD (S := S) R00 S0.le
  obtain ⟨δ₂, δ20, dob⟩ := dob (max Cw Cf) (le_max_of_le_left (by linarith)) (reg_mono (HC T T0.le le_rfl) (le_max_right _ _))
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r₀
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₁ δ₂ := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact lt_min δ10 δ20
  have le1 : δ ≤ δ₁ := by rw [hδ]; exact min_le_left _ _
  have le2 : δ ≤ δ₂ := by rw [hδ]; exact min_le_right _ _
  -- the trajectories with a length near `T`
  have ha : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).dsum, hd]
  obtain ⟨C₀, C00, hC₀⟩ := conv_mix hF hd hk ha (max R₀ R₁) S0.le
  obtain ⟨g, g0, -, -, K₁, k1, W⟩ := H.near Ts (show 0 < δ / 2 by positivity)
  obtain ⟨ε, ε0, dob⟩ := dob g g0
  obtain ⟨K₃, hK₃⟩ := exists_nat_ge (max S (2 * C₀ * S / δ))
  refine ⟨max K₁ (K₃ + 1), n, ε, k1.trans (le_max_left _ _), n1, ε0, fun K hK ι _ _ _ P _ w hw hlen => ?_⟩
  have hK1 : K₁ ≤ K := (le_max_left _ _).trans hK
  have hK3 : K₃ + 1 ≤ K := (le_max_right _ _).trans hK
  have K0 : (0 : ℝ) < K := by exact_mod_cast k1.trans hK1
  have KK₃ : (K₃ : ℝ) ≤ K := by exact_mod_cast (show K₃ ≤ K by omega)
  have nn := (H.wts K (k1.trans hK1)).nn
  have W := W K hK1
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one K0]; exact (le_max_left _ _).trans (hK₃.trans KK₃)
  have Kt : K * t = S := by rw [ht, mul_div_cancel₀ _ K0.ne']
  have ct : C₀ * t ≤ δ / 2 := by
    have := (le_max_right _ _).trans (hK₃.trans KK₃)
    rw [div_le_iff₀ δ0] at this
    rw [ht, mul_div_assoc', div_le_iff₀ K0]; linarith
  rw [← ht] at W ⊢
  have kS : ∀ i, ((w i).length : ℝ) * t ≤ S := fun i => by
    have : ((w i).length : ℝ) ≤ K := by exact_mod_cast hw i
    rw [← Kt]; exact mul_le_mul_of_nonneg_right this t0
  have tr : ∀ i, Traj S (mw l t (w i)) := fun i => by
    obtain ⟨a1, a2, a3⟩ := traj_word hl hd hk t0 (w i)
    exact ⟨a1, by rw [a2, a3], by rw [a2]; exact kS i⟩
  obtain ⟨Gd, hGd⟩ : ∃ Gd : Set ι, Gd = {i | T - δ / 2 ≤ (w i).length * t ∧ (w i).length * t ≤ T + δ / 2} := ⟨_, rfl⟩
  have near : ∀ i ∈ Gd, ∀ z : Phase E, ‖z.1‖ ≤ max R₀ R₁ → ‖(st (fld (scr L)) (mw l t (w i)) z).1 - (fl L T z).1‖ ≤ δ :=
    fun i hi z hz => by
      rw [hGd] at hi
      have c := (le_max_left _ _).trans (hC₀ t t0 t1 (w i) (kS i) z hz)
      rw [dist_eq_norm] at c
      have e2 : flow (fld (scr L)) ((w i).length * t) z = flow (fld (scr L)) ((w i).length * t - T) (fl L T z) := by
        have := flow_add hF T ((w i).length * t - T) z
        rwa [add_sub_cancel] at this
      have d3 : ‖(flow (fld (scr L)) ((w i).length * t) z).1 - (fl L T z).1‖ ≤ δ / 2 := by
        rw [e2]
        exact (disp_flow hF _ _).trans (abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (flow (fld (scr L)) ((w i).length * t) z).1 _).trans ?_
      linarith
  have mY : Measurable fun q : Phase E × ι => st (fld (scr L)) (mw l t (w q.2)) q.1 := (meas_z h fun i => mw l t (w i)).1
  have pG : ENNReal.ofReal g ≤ P Gd := by rw [hGd]; exact len_low nn hlen W
  exact dob ι P (fun i z => st (fld (scr L)) (mw l t (w i)) z) Gd Gd mY pG (Set.to_countable _).measurableSet pG
    (fun i hi z hz => (near i hi z (hz.trans (le_max_right _ _))).trans le1)
    fun i hi => ⟨reg_mono (HW _ (tr i)) (le_max_left _ _), fun z hz => (near i hi z (hz.trans (le_max_left _ _))).trans le2⟩

end RTS.KergPair
