import RTS.Adjusted.FarStarts.FarEnergyErrors

/-!
# Trajectories from states far from the mode (paper: `prop:far-start`)

`wd h l` is the list of sub-moves of the steps `l`, where `true` is a DKD step and `false` a KDK step. `word_dkd`: if the first
step is DKD, the energy error tends to infinity with the size of the score. `word_kdk`: if the first step is KDK, it is at most
`K τ + o(1)`, and the trajectory runs along the score (`word_pos`).
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.FarRun

open Sampler FarStep FarWord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The field of exact gradients, `c s(x)` with `c = 1/(D-1)`. -/
noncomputable def fd (s : E → E) : Unit → E → E := fun _ x => (1 / (cod E : ℝ)) • s x

/-- One step, DKD for `true` and KDK for `false`. -/
noncomputable def sb (h : ℝ) (b : Bool) : List (Sub × Unit) := (if b then DKD h else KDK h).map fun m => (m, ())

/-- The sub-moves of a trajectory. -/
noncomputable def wd (h : ℝ) (l : List Bool) : List (Sub × Unit) := l.flatMap (sb h)

/-- A drift. -/
noncomputable def dr (t : ℝ) (z : Phase E) : Phase E := (z.1 + t • (z.2 : E), z.2)

/-- A kick of arc `a`. -/
noncomputable def ki (s : E → E) (a : ℝ) (z : Phase E) : Phase E := (z.1, kk (cod E : ℝ) a (s z.1) z.2)

variable {L : E → ℝ} {s : E → E} {M h τ η : ℝ}

theorem run_d (z : Phase E) : run (fd s) (sb h true) z = dr (h / 2) (ki s h (dr (h / 2) z)) := rfl

theorem run_k (z : Phase E) : run (fd s) (sb h false) z = ki s (h / 2) (dr h (ki s (h / 2) z)) := rfl

theorem en_d (z : Phase E) : energy L (fd s) (sb h true) z =
    L (dr (h / 2) (ki s h (dr (h / 2) z))).1 - L z.1 + lk (cod E : ℝ) h (s (dr (h / 2) z).1) z.2 := by
  have e : tot (fd s) (sb h true) z = 0 + (log (ZK (h • (1 / (cod E : ℝ)) • s (dr (h / 2) z).1) z.2) + (0 + 0)) := rfl
  rw [energy, e, run_d, lk]; ring

theorem en_k (z : Phase E) : energy L (fd s) (sb h false) z =
    L (dr h (ki s (h / 2) z)).1 - L z.1 + (lk (cod E : ℝ) (h / 2) (s z.1) z.2 +
      lk (cod E : ℝ) (h / 2) (s (dr h (ki s (h / 2) z)).1) (ki s (h / 2) z).2) := by
  have e : tot (fd s) (sb h false) z = log (ZK ((h / 2) • (1 / (cod E : ℝ)) • s z.1) z.2) + (0 +
      (log (ZK ((h / 2) • (1 / (cod E : ℝ)) • s (dr h (ki s (h / 2) z)).1) (ki s (h / 2) z).2) + 0)) := rfl
  rw [energy, e, run_k, lk, lk]
  change L (dr h (ki s (h / 2) z)).1 - L z.1 + _ = _
  ring

theorem en_append (g : Unit → E → E) (l l' : List (Sub × Unit)) (z : Phase E) :
    energy L g (l ++ l') z = energy L g l z + energy L g l' (run g l z) := by
  simp only [energy, run_append, tot_append]; ring

theorem run_cons (b : Bool) (l : List Bool) (z : Phase E) :
    run (fd s) (wd h (b :: l)) z = run (fd s) (wd h l) (run (fd s) (sb h b) z) := by
  rw [wd, List.flatMap_cons, run_append]; rfl

theorem en_cons (b : Bool) (l : List Bool) (z : Phase E) : energy L (fd s) (wd h (b :: l)) z =
    energy L (fd s) (sb h b) z + energy L (fd s) (wd h l) (run (fd s) (sb h b) z) := by
  rw [wd, List.flatMap_cons, en_append]; rfl

section steps

variable (hF : Far L s M h τ)
include hF

theorem dr_near {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) : ‖s (dr t z).1 - s z.1‖ ≤ M * t := by
  refine (hF.lip _ _).trans (le_of_eq ?_)
  rw [dr]; simp [norm_smul, abs_of_nonneg t0]

theorem al_dr {t : ℝ} (t0 : 0 ≤ t) : Tendsto (dr t : Phase E → Phase E) (Al s) (Al s) := al_drift (dr_near hF t0)

theorem big_dr {F : Filter (Phase E)} (h1 : Tendsto (fun z : Phase E => ‖s z.1‖) F atTop) {t : ℝ} (t0 : 0 ≤ t) :
    Tendsto (fun z : Phase E => ‖s (dr t z).1‖) F atTop := big_move h1 (dr_near hF t0)

variable (n0 : 0 < (cod E : ℝ))
include n0

omit hF in
theorem al_ki {a : ℝ} (a0 : 0 < a) : Tendsto (ki s a : Phase E → Phase E) (Al s) (Al s) := al_kick n0 a0

omit hF in
theorem cone_ki {a : ℝ} (a0 : 0 < a) (η0 : 0 < η) : Tendsto (ki s a : Phase E → Phase E) (Cone s η) (Al s) := cone_kick n0 a0 η0

/-- A step keeps aligned states aligned. -/
theorem al_st (b : Bool) : Tendsto (run (fd s) (sb h b)) (Al s) (Al s) := by
  have h0 := hF.h0
  cases b
  · exact (al_ki n0 (by positivity)).comp ((al_dr hF h0.le).comp (al_ki n0 (by positivity)))
  · exact (al_dr hF (by positivity)).comp ((al_ki n0 h0).comp (al_dr hF (by positivity)))

/-- The energy error of a DKD step: the error of the midpoint rule and three terms that vanish for aligned states. -/
theorem split_d (z : Phase E) : ∃ e : ℝ, |e| ≤ τ ∧ energy L (fd s) (sb h true) z = e +
    ((lk (cod E : ℝ) h (s (dr (h / 2) z).1) z.2 - h * ‖s (dr (h / 2) z).1‖) +
      h / 2 * (al s (dr (h / 2) z) + al s (ki s h (dr (h / 2) z)))) := by
  refine ⟨_, hF.mid z.1 z.2 (ki s h (dr (h / 2) z)).2, ?_⟩
  rw [en_d, inner_add_left]
  simp only [al, ki, dr]; ring

/-- The energy error of a KDK step. -/
theorem split_k (z : Phase E) : ∃ e : ℝ, |e| ≤ τ ∧ energy L (fd s) (sb h false) z = e +
    ((lk (cod E : ℝ) (h / 2) (s z.1) z.2 - h / 2 * ‖s z.1‖) + (lk (cod E : ℝ) (h / 2) (s (dr h (ki s (h / 2) z)).1)
      (ki s (h / 2) z).2 - h / 2 * ‖s (dr h (ki s (h / 2) z)).1‖) +
      h / 2 * (al s (ki s (h / 2) z) + al s (dr h (ki s (h / 2) z)))) := by
  refine ⟨_, hF.trap z.1 (ki s (h / 2) z).2, ?_⟩
  rw [en_k, inner_add_right]
  simp only [al, ki, dr]; ring

/-- For aligned states the energy error of a step is at most `τ + o(1)`. -/
theorem al_en (b : Bool) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ z in Al s, |energy L (fd s) (sb h b) z| ≤ τ + ε := by
  have h0 := hF.h0
  have key : ∀ {T : Phase E → ℝ}, Tendsto T (Al s) (𝓝 0) → (∀ z, ∃ e : ℝ, |e| ≤ τ ∧ energy L (fd s) (sb h b) z = e + T z) →
      ∀ᶠ z in Al s, |energy L (fd s) (sb h b) z| ≤ τ + ε := fun {T} hT he => by
    have := (hT.abs).eventually (gt_mem_nhds (by simpa using ε0))
    filter_upwards [this] with z hz
    obtain ⟨e, e1, e2⟩ := he z
    rw [e2]; exact (abs_add_le _ _).trans (by linarith)
  cases b
  · refine key ?_ (split_k hF n0)
    have t1 := al_ki (s := s) n0 (a := h / 2) (by positivity)
    have t2 := (al_dr hF h0.le).comp t1
    have := ((al_lk (s := s) n0 (a := h / 2) (by positivity)).add ((al_lk (s := s) n0 (a := h / 2) (by positivity)).comp t2)).add
      (((al_tendsto.comp t1).add (al_tendsto.comp t2)).const_mul (h / 2))
    simp only [add_zero, mul_zero] at this
    exact this
  · refine key ?_ (split_d hF n0)
    have t1 := al_dr hF (t := h / 2) (by positivity)
    have t2 := (al_ki (s := s) n0 h0).comp t1
    have := ((al_lk (s := s) n0 h0).comp t1).add (((al_tendsto.comp t1).add (al_tendsto.comp t2)).const_mul (h / 2))
    simp only [add_zero, mul_zero] at this
    exact this

/-- A KDK step from the cone ends in an aligned state. -/
theorem cone_st (η0 : 0 < η) : Tendsto (run (fd s) (sb h false)) (Cone s η) (Al s) := by
  have h0 := hF.h0
  exact (al_ki n0 (by positivity)).comp ((al_dr hF h0.le).comp (cone_ki n0 (by positivity) η0))

/-- The energy error of a KDK step from the cone. -/
theorem cone_en (η0 : 0 < η) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ z in Cone s η, energy L (fd s) (sb h false) z ≤ τ + ε := by
  have h0 := hF.h0
  have t1 := cone_ki (s := s) n0 (a := h / 2) (by positivity) η0
  have t2 := (al_dr hF h0.le).comp t1
  have := ((al_tendsto.comp t1).add (al_tendsto.comp t2)).const_mul (h / 2)
  rw [add_zero, mul_zero] at this
  filter_upwards [this.eventually (gt_mem_nhds ε0)] with z hz
  obtain ⟨e, e1, e2⟩ := split_k hF n0 z
  have a1 := lk_le n0 (a := h / 2) (by positivity) (s z.1) z.2
  have a2 := lk_le n0 (a := h / 2) (by positivity) (s (dr h (ki s (h / 2) z)).1) (ki s (h / 2) z).2
  simp only [Function.comp] at hz
  rw [e2]; linarith [le_abs_self e]

/-! ### Trajectories -/

theorem al_run (l : List Bool) : Tendsto (run (fd s) (wd h l)) (Al s) (Al s) := by
  induction l with
  | nil => exact tendsto_id
  | cons b l ih => exact (ih.comp (al_st hF n0 b)).congr fun z => (run_cons b l z).symm

/-- Aligned states have small energy errors. -/
theorem word_al (l : List Bool) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ z in Al s, |energy L (fd s) (wd h l) z| ≤ l.length * τ + ε := by
  induction l generalizing ε with
  | nil => exact .of_forall fun z => by simp [wd, energy, run, tot, ε0.le]
  | cons b l ih =>
    filter_upwards [al_en hF n0 b (half_pos ε0), (al_st hF n0 b).eventually (ih (half_pos ε0))] with z a1 a2
    rw [en_cons]
    refine (abs_add_le _ _).trans ?_
    push_cast [List.length_cons]; linarith

/-- **A first KDK step**: the energy error is at most `K τ + o(1)`. -/
theorem word_kdk (l : List Bool) (η0 : 0 < η) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ z in Cone s η, energy L (fd s) (wd h (false :: l)) z ≤ (l.length + 1) * τ + ε := by
  filter_upwards [cone_en hF n0 η0 (half_pos ε0), (cone_st hF n0 η0).eventually (word_al hF n0 l (half_pos ε0))] with z a1 a2
  rw [en_cons]; linarith [le_abs_self (energy L (fd s) (wd h l) (run (fd s) (sb h false) z))]

/-- States with a large score and a cosine between `-1 + η` and `1 - η`. -/
def Mid (s : E → E) (η : ℝ) : Filter (Phase E) := Big s ⊓ 𝓟 {z | |⟪(z.2 : E), s z.1⟫| ≤ (1 - η) * ‖s z.1‖}

omit hF n0 in
theorem mid_big : Tendsto (fun z : Phase E => ‖s z.1‖) (Mid s η) atTop := big_tendsto.mono_left inf_le_left

omit n0 in
/-- The cosine changes little in a drift. -/
theorem mid_dr (η0 : 0 < η) {t : ℝ} (t0 : 0 ≤ t) : Tendsto (dr t : Phase E → Phase E) (Mid s η) (Mid s (η / 2)) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (big_dr hF mid_big t0), tendsto_principal.mpr ?_⟩
  filter_upwards [mid_big.eventually_ge_atTop (4 * (M * t) / η), mem_inf_of_right (mem_principal_self _)] with z a1 a2
  have b := dr_near hF t0 z
  have b1 : |⟪(z.2 : E), s (dr t z).1 - s z.1⟫| ≤ M * t := (inner_le _ _).trans b
  have b2 : ‖s z.1‖ - M * t ≤ ‖s (dr t z).1‖ := by
    have := norm_sub_norm_le (s z.1) (s (dr t z).1)
    rw [norm_sub_rev] at this; linarith
  have b3 : ⟪(z.2 : E), s (dr t z).1⟫ = ⟪(z.2 : E), s z.1⟫ + ⟪(z.2 : E), s (dr t z).1 - s z.1⟫ := by rw [inner_sub_right]; ring
  have Mt : 0 ≤ M * t := mul_nonneg hF.M0 t0
  rw [div_le_iff₀ η0] at a1
  have a2' : |⟪(z.2 : E), s z.1⟫| ≤ (1 - η) * ‖s z.1‖ := a2
  have η1 : (1 - η) * ‖s z.1‖ ≥ 0 := (abs_nonneg _).trans a2'
  change |⟪(z.2 : E), s (dr t z).1⟫| ≤ (1 - η / 2) * ‖s (dr t z).1‖
  rw [b3]
  refine (abs_add_le _ _).trans ?_
  rcases le_or_gt η 1 with h1 | h1
  · nlinarith [mul_le_mul_of_nonneg_left b2 (by linarith : (0 : ℝ) ≤ 1 - η / 2)]
  · have z0 : ‖s z.1‖ = 0 := by nlinarith [norm_nonneg (s z.1)]
    have m0 : M * t = 0 := by rw [z0] at a1; linarith
    have e0 : ‖s (dr t z).1‖ = 0 := by
      have := norm_sub_norm_le (s (dr t z).1) (s z.1)
      linarith [norm_nonneg (s (dr t z).1)]
    rw [z0, mul_zero] at a2'
    rw [e0, mul_zero]; linarith

omit hF n0 in
theorem mid_cone (η : ℝ) : Mid s η ≤ Cone s η := by
  refine inf_le_inf_left _ (principal_mono.mpr fun z hz => ?_)
  have := (abs_le.mp (show |⟪(z.2 : E), s z.1⟫| ≤ (1 - η) * ‖s z.1‖ from hz)).1
  change (-1 + η) * ‖s z.1‖ ≤ _
  linarith

/-- **A first DKD step**: the energy error tends to infinity with the size of the score. -/
theorem word_dkd (l : List Bool) (η0 : 0 < η) : Tendsto (energy L (fd s) (wd h (true :: l))) (Mid s η) atTop := by
  have h0 := hF.h0
  have t1 := mid_dr hF η0 (t := h / 2) (by positivity)
  have t2 : Tendsto (ki s h ∘ dr (h / 2) : Phase E → Phase E) (Mid s η) (Al s) :=
    (cone_ki n0 h0 (half_pos η0)).comp (t1.mono_right (mid_cone _))
  have t3 : Tendsto (run (fd s) (sb h true)) (Mid s η) (Al s) := (al_dr hF (by positivity)).comp t2
  have g1 : Tendsto (fun z : Phase E => h * η / 4 * ‖s (dr (h / 2) z).1‖ + ((cod E : ℝ) * log (η / 2 / 2) - τ - (l.length * τ + 1)))
      (Mid s η) atTop :=
    tendsto_atTop_add_const_right _ _ ((big_dr hF mid_big (by positivity)).const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' _ ?_ g1
  filter_upwards [t3.eventually (word_al hF n0 l one_pos), t1.eventually (mem_inf_of_right (mem_principal_self _)),
    t1.eventually (mid_big.eventually_gt_atTop 0)] with z a1 a2 a3
  obtain ⟨e, e1, e2⟩ := split_d hF n0 z
  have a2' := abs_le.mp (show |⟪(z.2 : E), s (dr (h / 2) z).1⟫| ≤ (1 - η / 2) * ‖s (dr (h / 2) z).1‖ from a2)
  have b1 := lk_ge (u := z.2) n0 h0 (norm_pos_iff.mp a3) (half_pos η0) (by linarith [a2'.1])
  have b2 := al_nonneg (s := s) (ki s h (dr (h / 2) z))
  have b3 : η / 2 * ‖s (dr (h / 2) z).1‖ ≤ al s (dr (h / 2) z) := by
    have : al s (dr (h / 2) z) = ‖s (dr (h / 2) z).1‖ - ⟪(z.2 : E), s (dr (h / 2) z).1⟫ := rfl
    rw [this]; linarith [a2'.2]
  have b4 : h / 2 * (η / 2 * ‖s (dr (h / 2) z).1‖) ≤ h / 2 * (al s (dr (h / 2) z) + al s (ki s h (dr (h / 2) z))) := by
    gcongr; linarith
  rw [en_cons, e2]
  linarith [neg_abs_le e, neg_abs_le (energy L (fd s) (wd h l) (run (fd s) (sb h true) z))]

/-! ### The end of the trajectory -/

/-- One step moves aligned states by `h` along the score. -/
theorem al_pos (b : Bool) : Tendsto (fun z : Phase E => (run (fd s) (sb h b) z).1 - z.1 - h • sh s z.1) (Al s) (𝓝 0) := by
  have h0 := hF.h0
  cases b
  · have := (al_dir.comp (al_ki (s := s) n0 (a := h / 2) (by positivity))).const_smul h
    rw [smul_zero] at this
    refine this.congr fun z => ?_
    rw [run_k]; simp only [Function.comp, ki, dr]; module
  · have t1 := al_dr hF (t := h / 2) (by positivity)
    have a1 := (al_dir (s := s)).const_smul (h / 2)
    have a2 := (al_dir.comp ((al_ki (s := s) n0 h0).comp t1)).const_smul (h / 2)
    have a3 := (sh_move al_big (dr_near hF (t := h / 2) (by positivity))).const_smul (h / 2)
    have := (a1.add a2).add a3
    simp only [smul_zero, add_zero] at this
    refine this.congr fun z => ?_
    rw [run_d]; simp only [Function.comp, ki, dr]; module

omit n0 in
theorem st_near (b : Bool) (z : Phase E) : ‖s (run (fd s) (sb h b) z).1 - s z.1‖ ≤ M * h := by
  have h0 := hF.h0
  refine (hF.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hF.M0)
  cases b
  · rw [run_k]; simp [ki, dr, norm_smul, abs_of_pos h0]
  · rw [run_d]
    have : (dr (h / 2) (ki s h (dr (h / 2) z))).1 - z.1 = (h / 2) • (z.2 : E) + (h / 2) • ((ki s h (dr (h / 2) z)).2 : E) := by
      simp only [ki, dr]; module
    rw [this]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, dir_norm, dir_norm, Real.norm_of_nonneg (by positivity)]; ring

theorem pos_al (l : List Bool) :
    Tendsto (fun z : Phase E => (run (fd s) (wd h l) z).1 - z.1 - (l.length * h) • sh s z.1) (Al s) (𝓝 0) := by
  induction l with
  | nil => simp [wd, run, tendsto_const_nhds]
  | cons b l ih =>
    have := ((ih.comp (al_st hF n0 b)).add (al_pos hF n0 b)).add
      ((sh_move al_big (st_near hF b)).const_smul ((l.length : ℝ) * h))
    simp only [smul_zero, add_zero] at this
    refine this.congr fun z => ?_
    rw [run_cons]; push_cast [Function.comp, List.length_cons]; module

/-- **The trajectory runs along the score**, over the distance `K h`. -/
theorem word_pos (l : List Bool) (η0 : 0 < η) :
    Tendsto (fun z : Phase E => (run (fd s) (wd h (false :: l)) z).1 - z.1 - ((l.length + 1) * h) • sh s z.1) (Cone s η) (𝓝 0) := by
  have h0 := hF.h0
  have a1 := (al_dir.comp (cone_ki (s := s) n0 (a := h / 2) (by positivity) η0)).const_smul h
  have := (((pos_al hF n0 l).comp (cone_st hF n0 η0)).add a1).add
    ((sh_move cone_big (st_near hF false)).const_smul ((l.length : ℝ) * h))
  simp only [smul_zero, add_zero] at this
  refine this.congr fun z => ?_
  have e : (run (fd s) (sb h false) z).1 = z.1 + h • ((ki s (h / 2) z).2 : E) := rfl
  have e1 : (ki s (h / 2) z).1 = z.1 := rfl
  rw [run_cons]; simp only [Function.comp, e, e1]; module

end steps

end RTS.FarRun
