import RTS.Bias.RadialTargets.BiasTheoremFamily
import RTS.Bias.AveragedStep.GaussianSecondDifferences

/-!
# Trajectories with a fresh batch in every step (paper: `eq:kick`, `sec:weak`)

`gn s σ a` is the kick field with the score noise `σ(x) ζ` and the factor `a / (D-1)`. A trajectory of `K` steps with the noises `ω 0, …, ω (K-1)`
is a composition of `K` steps with constant noise (`run_succ`). Its path has the length `S`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasRun

open Sampler FlowSteps BiasKernel BiasMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section moves

variable {B : Type*} {g : B → E → E}

/-- A pass with the batch `b` is a pass with the field `g b`. -/
theorem run_const (T : List Sub) (b : B) (z : Phase E) :
    run g (T.map fun m => (m, b)) z = st (g b) T z ∧ tot g (T.map fun m => (m, b)) z = lt (g b) T z := by
  induction T generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons m T ih =>
    have a1 : act g (m, b) z = act (fun _ : Unit => g b) (m, ()) z := by cases m <;> rfl
    have a2 : lz g (m, b) z = lz (fun _ : Unit => g b) (m, ()) z := by cases m <;> rfl
    obtain ⟨h1, h2⟩ := ih (act g (m, b) z)
    simp only [st, lt, List.map, run, tot] at h1 h2 ⊢
    rw [h1, h2, a1, a2]
    exact ⟨rfl, rfl⟩

theorem moves_zero (T : List Sub) (ω : Fin 0 → B) : moves T ω = [] := by simp [moves]

theorem moves_succ (T : List Sub) {K : ℕ} (ω : Fin (K + 1) → B) :
    moves T ω = (T.map fun m => (m, ω 0)) ++ moves T fun i : Fin K => ω i.succ := by
  simp [moves, List.ofFn_succ]

theorem run_succ (T : List Sub) {K : ℕ} (ω : Fin (K + 1) → B) (z : Phase E) :
    run g (moves T ω) z = run g (moves T fun i : Fin K => ω i.succ) (st (g (ω 0)) T z) ∧
      tot g (moves T ω) z = lt (g (ω 0)) T z + tot g (moves T fun i : Fin K => ω i.succ) (st (g (ω 0)) T z) := by
  rw [moves_succ, run_append, tot_append, (run_const T (ω 0) z).1, (run_const T (ω 0) z).2]
  exact ⟨rfl, rfl⟩

/-- The path length. -/
theorem run_disp (l : List Sub) {h : ℝ} (h0 : 0 ≤ h) : ∀ (K : ℕ) (ω : Fin K → B) (z : Phase E),
    ‖(run g (moves (l.map (scale h)) ω) z).1 - z.1‖ ≤ K * (h * darc l) := by
  intro K
  induction K with
  | zero => intro ω z; simp [moves_zero, run]
  | succ K ih =>
    intro ω z
    rw [(run_succ _ ω z).1]
    have h1 := ih (fun i => ω i.succ) (st (g (ω 0)) (l.map (scale h)) z)
    have h2 := st_disp (F := g (ω 0)) l h0 z
    have := norm_add_le ((run g (moves (l.map (scale h)) fun i : Fin K => ω i.succ) (st (g (ω 0)) (l.map (scale h)) z)).1 -
      (st (g (ω 0)) (l.map (scale h)) z).1) ((st (g (ω 0)) (l.map (scale h)) z).1 - z.1)
    rw [sub_add_sub_cancel] at this
    push_cast; linarith

end moves

variable [FiniteDimensional ℝ E]

/-- The kick field with the score noise `σ(x) ζ` and the factor `a / (D-1)`. -/
noncomputable def gn (s : E → E) (sg : E → ℝ) (a : ℝ) (ζ x : E) : E := (a * (cod E : ℝ)⁻¹) • (s x + sg x • ζ)

variable [MeasurableSpace E] [BorelSpace E]

theorem meas_gn {s : E → E} {sg : E → ℝ} (ms : Measurable s) (mg : Measurable sg) (a : ℝ) :
    Measurable fun p : E × E => gn s sg a p.2 p.1 := by
  unfold gn
  exact ((ms.comp measurable_fst).add ((mg.comp measurable_fst).smul measurable_snd)).const_smul _

variable (E) in
/-- The law of the noises of a trajectory. -/
noncomputable def noise (K : ℕ) : Measure (Fin K → E) := Measure.pi fun _ => stdGaussian E

instance (K : ℕ) : IsProbabilityMeasure (noise E K) := by unfold noise; infer_instance

/-- The end of a trajectory of `K` steps of size `S/K`. -/
noncomputable def nF (s : E → E) (sg : E → ℝ) (a : ℝ) (l : List Sub) (S : ℝ) (K : ℕ) : E × (Dir E × (Fin K → E)) → E :=
  endp (gn s sg a) (l.map (scale (S / K))) K

/-- Its energy error. -/
noncomputable def nW (L : E → ℝ) (s : E → E) (sg : E → ℝ) (a : ℝ) (l : List Sub) (S : ℝ) (K : ℕ) : E × (Dir E × (Fin K → E)) → ℝ :=
  eerr L (gn s sg a) (l.map (scale (S / K))) K

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scale_rev {l : List Sub} (hl : l.reverse = l) (h : ℝ) : (l.map (scale h)).reverse = l.map (scale h) := by
  rw [← List.map_reverse, hl]

theorem nF_path {s : E → E} {sg : E → ℝ} {a : ℝ} (l : List Sub) {S : ℝ} (S0 : 0 ≤ S) (K : ℕ) (p : E × (Dir E × (Fin K → E))) :
    ‖nF s sg a l S K p - p.1‖ ≤ S * darc l := by
  have h := run_disp (g := gn s sg a) l (h := S / K) (by positivity) K p.2.2 (p.1, p.2.1)
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp; exact mul_nonneg S0 (darc_nonneg l)
  · have : (0 : ℝ) < K := by exact_mod_cast hK
    refine le_of_eq ?_; field_simp

theorem fam [Nontrivial E] {L : E → ℝ} [IsProbabilityMeasure (pos L)] (mL : Measurable L) {s : E → E} (ms : Measurable s) {sg : ℕ → E → ℝ}
    (mg : ∀ K, Measurable (sg K)) (a : ℕ → ℝ) {l : List Sub} (hl : l.reverse = l) {S : ℝ} (S0 : 0 ≤ S) :
    Fam (pos L) (fun K => (unif E).prod (noise E K)) (fun K => nF s (sg K) (a K) l S K) (fun K => nW L s (sg K) (a K) l S K) (S * darc l) where
  prob K := inferInstance
  rev K := rev_run mL (meas_gn ms (mg K) (a K)) (scale_rev hl _) K (iid_rev K _)
  path K p := by
    have := nF_path (s := s) (sg := sg K) (a := a K) l S0 K p
    have := norm_le_norm_add_norm_sub' (nF s (sg K) (a K) l S K p) p.1
    linarith

end RTS.BiasRun
