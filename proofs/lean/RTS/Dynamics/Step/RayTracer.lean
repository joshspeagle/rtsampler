import RTS.Dynamics.Step.KickJacobian
import RTS.Basics.Metropolis.ReversalPairedMaps

/-!
# The ray tracer satisfies the conditions of the exactness theorem
(paper: `lem:reversal`, `prop:step`(iii), `thm:jacobian`(i), last claim of `thm:exactness`)

A trajectory is a list of drifts and kicks. A kick uses a field `g b`, which may be noisy, biased or
random through the batch `b`, at the point where it acts. Nothing is assumed about `g` beyond
measurability.
-/

open MeasureTheory Measure Real Set Metric
open scoped RealInnerProductSpace ENNReal Pointwise

namespace RTS.Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### One kick, with field times arc `w`. For `w = 0` it is the identity. -/

noncomputable def ZK (w : E) (u : Dir E) : ℝ := Z ‖w‖ (‖w‖⁻¹ • w) (u : E)

omit [InnerProductSpace ℝ E] in
theorem norm_dir (u : Dir E) : ‖(u : E)‖ = 1 := by simp

theorem ZK_pos (w : E) (u : Dir E) : 0 < ZK w u := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [ZK, Z]
  · exact Z_pos _ (polar hw).1 (norm_dir u)

theorem norm_kick_field (w : E) (u : Dir E) : ‖kick ‖w‖ (‖w‖⁻¹ • w) (u : E)‖ = 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [kick, Z]
  · exact norm_kick _ (polar hw).1 (norm_dir u)

/-- The kick `K₁` of `eq:kick` with `δ = |w|` and `ê = w/|w|`. -/
noncomputable def KK (w : E) (u : Dir E) : Dir E :=
  ⟨kick ‖w‖ (‖w‖⁻¹ • w) (u : E), by simpa using norm_kick_field w u⟩

theorem KK_zero (u : Dir E) : KK (0 : E) u = u := by
  ext; simp [KK, kick, Z]

/-- The kick undoes itself after a flip. -/
theorem KK_neg_KK (w : E) (u : Dir E) : KK w (-KK w u) = -u := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [KK_zero]
  ext
  have h := flip_kick_flip (e := ‖w‖⁻¹ • w) (u := (KK w u : E)) ‖w‖
  have h2 : kick (-‖w‖) (‖w‖⁻¹ • w) (KK w u : E) = u := kick_neg_kick _ (polar hw).1 (norm_dir u)
  rw [h2] at h
  change kick ‖w‖ (‖w‖⁻¹ • w) (-(KK w u : E)) = -(u : E)
  rw [← h, neg_neg]

/-- The normalizer after a flip is the inverse of the normalizer before it. -/
theorem ZK_neg_KK (w : E) (u : Dir E) : ZK w (-KK w u) = (ZK w u)⁻¹ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [ZK, Z]
  rw [ZK, ZK, ← Z_kick _ (polar hw).1 (norm_dir u)]
  simp [Z, KK]

/-! ### Trajectories -/

/-- Phase space. -/
abbrev Phase (E : Type*) [NormedAddCommGroup E] := E × Dir E

/-- Sub-moves of a splitting step: a drift of arc `a`, or a kick of arc `a`. -/
inductive Sub
  | drift (a : ℝ)
  | kick (a : ℝ)

variable {B : Type*} (g : B → E → E)

/-- A sub-move, with the batch `b` for a kick. -/
noncomputable def act : Sub × B → Phase E → Phase E
  | (.drift a, _), z => (z.1 + a • (z.2 : E), z.2)
  | (.kick a, b), z => (z.1, KK (a • g b z.1) z.2)

/-- `log Z` of a kick, and `0` for a drift. -/
noncomputable def lz : Sub × B → Phase E → ℝ
  | (.drift _, _), _ => 0
  | (.kick a, b), z => log (ZK (a • g b z.1) z.2)

noncomputable def run : List (Sub × B) → Phase E → Phase E
  | [], z => z
  | m :: l, z => run l (act g m z)

/-- `∑ log Z` along the trajectory. -/
noncomputable def tot : List (Sub × B) → Phase E → ℝ
  | [], _ => 0
  | m :: l, z => lz g m z + tot l (act g m z)

/-- The velocity flip. -/
def flip (z : Phase E) : Phase E := (z.1, -z.2)

omit [InnerProductSpace ℝ E] in
theorem flip_flip (z : Phase E) : flip (flip z) = z := by simp [flip]

theorem run_append (l l' : List (Sub × B)) (z : Phase E) :
    run g (l ++ l') z = run g l' (run g l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih => exact ih _

theorem tot_append (l l' : List (Sub × B)) (z : Phase E) :
    tot g (l ++ l') z = tot g l z + tot g l' (run g l z) := by
  induction l generalizing z with
  | nil => simp [tot, run]
  | cons m l ih => simp only [List.cons_append, tot, run, ih]; ring

/-- Drifts and kicks are reversed by the flip. -/
theorem act_flip_act (m : Sub × B) (z : Phase E) : act g m (flip (act g m z)) = flip z := by
  obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m
  · simp [act, flip]
  · simp [act, flip, KK_neg_KK]

theorem lz_flip_act (m : Sub × B) (z : Phase E) : lz g m (flip (act g m z)) = -lz g m z := by
  obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m
  · simp [lz]
  · simp [act, lz, flip, ZK_neg_KK, log_inv]

/-- `lem:reversal`: the sub-moves in reverse order, from the flipped end, lead to the flipped start. -/
theorem run_reverse (l : List (Sub × B)) (z : Phase E) :
    run g l.reverse (flip (run g l z)) = flip z := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih =>
    rw [List.reverse_cons, run_append]
    change run g [m] (run g l.reverse (flip (run g l (act g m z)))) = _
    rw [ih]; exact act_flip_act g m z

/-- The second part of (Pair): the Jacobians of a trajectory and of its reversal multiply to `1`. -/
theorem tot_reverse (l : List (Sub × B)) (z : Phase E) :
    tot g l.reverse (flip (run g l z)) = -tot g l z := by
  induction l generalizing z with
  | nil => simp [tot]
  | cons m l ih =>
    rw [List.reverse_cons, tot_append]
    change tot g l.reverse (flip (run g l (act g m z))) +
      tot g [m] (run g l.reverse (flip (run g l (act g m z)))) = _
    rw [ih, run_reverse]
    simp only [tot, lz_flip_act]; ring

/-- Condition (M): a trajectory is a bijection. Its inverse is again a trajectory between two flips. -/
theorem run_bijective (l : List (Sub × B)) : Function.Bijective (run g l) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun z => flip (run g l.reverse (flip z)), fun z => ?_, fun z => ?_⟩
  · beta_reduce; rw [run_reverse, flip_flip]
  · have := run_reverse g l.reverse (flip z)
    rwa [List.reverse_reverse, flip_flip] at this

/-! ### Jacobian -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The uniform law on the unit sphere. -/
noncomputable def unif (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Dir E) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance [Nontrivial E] : IsProbabilityMeasure (unif E) := by
  constructor
  rw [unif, _root_.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => toSphere_ne_zero (volume : Measure E) (Measure.measure_univ_eq_zero.mp h))
    (measure_ne_top _ _)

instance : SFinite (unif E) := by unfold unif; infer_instance

variable (E) in
/-- `D - 1`. -/
noncomputable def cod : ℕ := Module.finrank ℝ E - 1

/-- `thm:kick`(iii) for the uniform law, with field times arc `w`. -/
theorem lintegral_KK (w : E) {f : Dir E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (KK w u) * ENNReal.ofReal (exp (-(cod E * log (ZK w u)))) ∂unif E =
      ∫⁻ u, f u ∂unif E := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [KK_zero, ZK, Z]
  have h := lintegral_kickS ‖w‖ (volume : Measure E) (polar hw).1 hf
  rw [unif, lintegral_smul_measure, lintegral_smul_measure, ← h]
  congr 1
  refine lintegral_congr fun u => ?_
  have : exp (-(cod E * log (ZK w u))) = (ZK w u ^ (Module.finrank ℝ E - 1))⁻¹ := by
    rw [exp_neg, ← log_pow, exp_log (pow_pos (ZK_pos w u) _)]; rfl
  rw [this]; rfl

variable [MeasurableSpace B]

theorem measurable_KK : Measurable fun p : E × Dir E => KK p.1 p.2 := by
  refine Measurable.subtype_mk ?_
  unfold kick Z; fun_prop

theorem measurable_ZK : Measurable fun p : E × Dir E => ZK p.1 p.2 := by
  unfold ZK Z; fun_prop

variable {g} (hg : Measurable fun p : E × B => g p.2 p.1)
include hg

theorem measurable_act (m : Sub) : Measurable fun p : Phase E × B => act g (m, p.2) p.1 := by
  cases m with
  | drift a => simp only [act]; fun_prop
  | kick a =>
    have h : Measurable fun p : Phase E × B => a • g p.2 p.1.1 :=
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).const_smul a
    have h2 : Measurable fun p : Phase E × B => p.1.2 := measurable_snd.comp measurable_fst
    have h1 : Measurable fun p : Phase E × B => p.1.1 := measurable_fst.comp measurable_fst
    have h3 : Measurable fun p : Phase E × B => KK (a • g p.2 p.1.1) p.1.2 :=
by
      have h4 : Measurable fun p : Phase E × B => (a • g p.2 p.1.1, p.1.2) := h.prodMk h2
      have h5 := (measurable_KK (E := E)).comp h4
      simpa only [Function.comp_def] using h5
    exact h1.prodMk h3

theorem measurable_lz (m : Sub) : Measurable fun p : Phase E × B => lz g (m, p.2) p.1 := by
  cases m with
  | drift a => exact measurable_const
  | kick a =>
    have h : Measurable fun p : Phase E × B => a • g p.2 p.1.1 :=
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).const_smul a
    have h2 : Measurable fun p : Phase E × B => p.1.2 := measurable_snd.comp measurable_fst
    have h3 : Measurable fun p : Phase E × B => ZK (a • g p.2 p.1.1) p.1.2 :=
by
      have h4 : Measurable fun p : Phase E × B => (a • g p.2 p.1.1, p.1.2) := h.prodMk h2
      have h5 := (measurable_ZK (E := E)).comp h4
      simpa only [Function.comp_def] using h5
    exact h3.log

theorem measurable_act' (m : Sub × B) : Measurable (act g m) := by
  obtain ⟨m, b⟩ := m
  have h : Measurable fun z : Phase E => (z, b) := measurable_id.prodMk measurable_const
  exact (measurable_act hg m).comp h

theorem measurable_lz' (m : Sub × B) : Measurable (lz g m) := by
  obtain ⟨m, b⟩ := m
  have h : Measurable fun z : Phase E => (z, b) := measurable_id.prodMk measurable_const
  exact (measurable_lz hg m).comp h

theorem measurable_run' (l : List (Sub × B)) : Measurable (run g l) ∧ Measurable (tot g l) := by
  induction l with
  | nil => exact ⟨measurable_id, measurable_const⟩
  | cons m l ih =>
    have a := measurable_act' hg m
    exact ⟨ih.1.comp a, (measurable_lz' hg m).add (ih.2.comp a)⟩

/-- `thm:jacobian`(i) for one sub-move. -/
theorem lintegral_act (m : Sub × B) {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (act g m z) * ENNReal.ofReal (exp (-(cod E * lz g m z))) ∂(volume.prod (unif E)) =
      ∫⁻ z, f z ∂(volume.prod (unif E)) := by
  have hm : Measurable fun z => f (act g m z) * ENNReal.ofReal (exp (-(cod E * lz g m z))) :=
    (hf.comp (measurable_act' hg m)).mul
      (measurable_exp.comp ((measurable_lz' hg m).const_mul _).neg).ennreal_ofReal
  obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m
  · rw [lintegral_prod_symm' _ hm, lintegral_prod_symm' _ hf]
    refine lintegral_congr fun u => ?_
    simp only [act, lz, mul_zero, neg_zero, exp_zero, ENNReal.ofReal_one, mul_one]
    exact lintegral_add_right_eq_self (fun x => f (x, u)) (a • (u : E))
  · rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hf.aemeasurable]
    refine lintegral_congr fun x => ?_
    exact lintegral_KK (a • g b x) (f := fun u => f (x, u)) (hf.comp measurable_prodMk_left)

/-- `thm:jacobian`(i): a trajectory has the Jacobian `∏ Z_k^{-(D-1)}` with respect to `dx du`. -/
theorem lintegral_run (l : List (Sub × B)) {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (run g l z) * ENNReal.ofReal (exp (-(cod E * tot g l z))) ∂(volume.prod (unif E)) =
      ∫⁻ z, f z ∂(volume.prod (unif E)) := by
  induction l with
  | nil => simp [run, tot]
  | cons m l ih =>
    obtain ⟨a, b⟩ := measurable_run' hg l
    have mF : Measurable fun z => f (run g l z) *
        ENNReal.ofReal (exp (-(cod E * tot g l z))) :=
      (hf.comp a).mul (measurable_exp.comp (b.const_mul (cod E : ℝ)).neg).ennreal_ofReal
    rw [← ih, ← lintegral_act hg m mF]
    refine lintegral_congr fun z => ?_
    simp only [run, tot]
    rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 3; ring

/-! ### Exactness -/

omit hg
variable (L : E → ℝ)

/-- `ρ₀ = π ⊗ Unif(S)` with `π = e^{-L}`. -/
noncomputable def rho : Measure (Phase E) :=
  ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))).prod (unif E)

/-- The energy error `eq:W`. -/
noncomputable def energy (g : B → E → E) (l : List (Sub × B)) (z : Phase E) : ℝ :=
  L (run g l z).1 - L z.1 + cod E * tot g l z

variable {L} (hL : Measurable L)
include hL

theorem lintegral_rho {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂rho L = ∫⁻ z, ENNReal.ofReal (exp (-L z.1)) * f z ∂(volume.prod (unif E)) := by
  have h : Measurable fun x => ENNReal.ofReal (exp (-L x)) := by fun_prop
  have h' : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) := h.comp measurable_fst
  rw [rho, prod_withDensity_left h]
  exact lintegral_withDensity_eq_lintegral_mul _ h' hf

include hg

/-- The change of variables under `ρ₀`, `∫ f(Ψ z) e^{-W(z)} ρ₀(dz) = ∫ f dρ₀`. -/
theorem lintegral_energy (l : List (Sub × B)) {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (run g l z) * ENNReal.ofReal (exp (-energy L g l z)) ∂rho L = ∫⁻ z, f z ∂rho L := by
  obtain ⟨a, b⟩ := measurable_run' hg l
  have hW : Measurable (energy L g l) := by unfold energy; fun_prop
  have h : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) := by fun_prop
  have m1 : Measurable fun z => f (run g l z) * ENNReal.ofReal (exp (-energy L g l z)) :=
    (hf.comp a).mul (measurable_exp.comp hW.neg).ennreal_ofReal
  have m2 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) * f z := h.mul hf
  rw [lintegral_rho hL hf, lintegral_rho hL m1, ← lintegral_run hg l m2]
  refine lintegral_congr fun z => ?_
  have : ENNReal.ofReal (exp (-L z.1)) * ENNReal.ofReal (exp (-energy L g l z)) =
      ENNReal.ofReal (exp (-L (run g l z).1)) * ENNReal.ofReal (exp (-(cod E * tot g l z))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
      ← exp_add]
    congr 2; unfold energy; ring
  calc _ = f (run g l z) * (ENNReal.ofReal (exp (-L z.1)) *
        ENNReal.ofReal (exp (-energy L g l z))) := by ring
    _ = _ := by rw [this]; ring

omit hg hL

/-- The sub-moves of a trajectory: the splitting step `T` once for each batch `ω 0, …, ω (K-1)`. -/
def moves (T : List Sub) {K : ℕ} (ω : Fin K → B) : List (Sub × B) :=
  (List.ofFn ω).flatMap fun b => T.map fun m => (m, b)

omit [MeasurableSpace B] in
theorem moves_rev {T : List Sub} (hT : T.reverse = T) {K : ℕ} (ω : Fin K → B) :
    moves T (ω ∘ Fin.rev) = (moves T ω).reverse := by
  have h : List.ofFn (ω ∘ Fin.rev) = (List.ofFn ω).reverse := by
    apply List.ext_getElem <;> simp [Fin.rev]
    intro i h1; congr 1; ext; simp; omega
  rw [moves, moves, h, List.reverse_flatMap]
  congr 1
  funext b
  simp only [Function.comp_apply]
  rw [← List.map_reverse, hT]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_flip : Measurable (flip : Phase E → Phase E) := by
  have : Measurable fun u : Dir E => -u := by
    refine Measurable.subtype_mk ?_
    fun_prop
  exact measurable_fst.prodMk (this.comp measurable_snd)

theorem unif_neg : MeasurePreserving (fun u : Dir E => -u) (unif E) (unif E) := by
  have mn : Measurable fun u : Dir E => -u := by
    refine Measurable.subtype_mk ?_
    fun_prop
  refine ⟨mn, ?_⟩
  rw [unif, Measure.map_smul]
  · congr 1
    ext s hs
    rw [Measure.map_apply mn hs, toSphere_apply' _ hs, toSphere_apply' _ (mn hs)]
    congr 1
    have : Ioo (0 : ℝ) 1 • ((Subtype.val : Dir E → E) '' ((fun u => -u) ⁻¹' s)) =
        -(Ioo (0 : ℝ) 1 • ((Subtype.val : Dir E → E) '' s)) := by
      ext y
      simp only [Set.mem_neg, Set.mem_smul]
      constructor
      · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨r, hr, _, ⟨-u, hu, rfl⟩, by simp⟩
      · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, h⟩
        refine ⟨r, hr, _, ⟨-u, by simpa using hu, rfl⟩, ?_⟩
        rw [← neg_neg y, ← h]; simp
    rw [this, Measure.measure_neg]
  · exact mn.aemeasurable

theorem flip_rho :
    MeasurePreserving flip (rho L) (rho L) :=
  (MeasurePreserving.id _).prod unif_neg

include hg

theorem measurable_moves (T : List Sub) (K : ℕ) :
    Measurable (fun p : Phase E × (Fin K → B) => run g (moves T p.2) p.1) ∧
      Measurable (fun p : Phase E × (Fin K → B) => tot g (moves T p.2) p.1) := by
  have one : ∀ T : List Sub,
      Measurable (fun p : Phase E × B => run g (T.map fun m => (m, p.2)) p.1) ∧
      Measurable (fun p : Phase E × B => tot g (T.map fun m => (m, p.2)) p.1) := by
    intro T
    induction T with
    | nil => exact ⟨measurable_fst, measurable_const⟩
    | cons m T ih =>
      have a := (measurable_act hg m).prodMk measurable_snd
      exact ⟨ih.1.comp a, (measurable_lz hg m).add (ih.2.comp a)⟩
  induction K with
  | zero => simpa [moves, run, tot] using measurable_fst
  | succ K ih =>
    have h0 : Measurable fun p : Phase E × (Fin (K + 1) → B) => (p.1, p.2 0) := by fun_prop
    have h1 : Measurable fun p : Phase E × (Fin (K + 1) → B) =>
        (run g (T.map fun m => (m, p.2 0)) p.1, fun i : Fin K => p.2 i.succ) :=
      ((one T).1.comp h0).prodMk (by fun_prop)
    have e : ∀ ω : Fin (K + 1) → B, moves T ω =
        (T.map fun m => (m, ω 0)) ++ moves T fun i : Fin K => ω i.succ := by
      intro ω; simp [moves, List.ofFn_succ]
    simp only [e, run_append, tot_append]
    exact ⟨ih.1.comp h1, ((one T).2.comp h0).add (ih.2.comp h1)⟩

include hL

/-- Last claim of `thm:exactness`: with any measurable kick field, any palindromic splitting step and
any batch law that is invariant under reversal of the order, the ray tracer satisfies (M), (Pair)
and (N). -/
theorem paired {T : List Sub} (hT : T.reverse = T) {K : ℕ} {Ξ : Measure (Fin K → B)}
    (hΞ : MeasurePreserving (fun ω : Fin K → B => ω ∘ Fin.rev) Ξ Ξ) :
    Paired (rho L) Ξ (fun ω => run g (moves T ω)) flip (fun ω => ω ∘ Fin.rev)
      (fun ω => energy L g (moves T ω)) where
  measΨ := (measurable_moves hg T K).1
  measW := by
    obtain ⟨a, b⟩ := measurable_moves hg T K
    exact ((hL.comp (measurable_fst.comp a)).sub (hL.comp (measurable_fst.comp measurable_fst))).add
      (b.const_mul _)
  flip := flip_flip
  flipρ := flip_rho
  ι_invol ω := by funext i; simp
  ιΞ := hΞ
  pair ω z := by rw [moves_rev hT, run_reverse]
  odd ω z := by
    rw [moves_rev hT, energy, run_reverse, tot_reverse, energy]
    simp only [flip]; ring
  cov ω _ hf := lintegral_energy hg hL (moves T ω) hf

/-- The DKD and KDK steps of arc `h`. -/
noncomputable def DKD (h : ℝ) : List Sub := [.drift (h / 2), .kick h, .drift (h / 2)]
noncomputable def KDK (h : ℝ) : List Sub := [.kick (h / 2), .drift h, .kick (h / 2)]

omit hL hg in
/-- Independent batches satisfy (N). -/
theorem iid_rev (K : ℕ) (P : Measure B) [IsProbabilityMeasure P] :
    MeasurePreserving (fun ω : Fin K → B => ω ∘ Fin.rev) (Measure.pi fun _ => P)
      (Measure.pi fun _ => P) := by
  have := measurePreserving_piCongrLeft (fun _ : Fin K => P) Fin.revPerm
  convert this using 1
  funext ω i
  obtain ⟨j, rfl⟩ := Fin.revPerm.surjective i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp

/-- `thm:exactness`(i) for the ray tracer: `K` DKD steps with independent batches, tested with the energy error `eq:W` and with a flip
after a rejection, preserve `ρ₀`. -/
theorem dkd_invariant [Nontrivial E]
    [IsProbabilityMeasure ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x)))]
    (h : ℝ) (K : ℕ) (P : Measure B) [IsProbabilityMeasure P] {f : Phase E → ℝ≥0∞}
    (hf : Measurable f) :
    let Ψ := fun ω : Fin K → B => run g (moves (DKD h) ω)
    let a := acc (fun p : Phase E × (Fin K → B) => energy L g (moves (DKD h) p.2) p.1)
    ∫⁻ p, (a p * f (Ψ p.2 p.1) + (1 - a p) * f (flip p.1))
      ∂((rho L).prod (Measure.pi fun _ => P)) = ∫⁻ z, f z ∂rho L := by
  have : IsProbabilityMeasure (rho L) := by unfold rho; infer_instance
  exact batch_chain_invariant (paired hg hL (T := DKD h) rfl (iid_rev K P)) hf

end RTS.Sampler
