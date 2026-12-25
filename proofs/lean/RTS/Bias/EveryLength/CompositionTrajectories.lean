import RTS.Bias.EveryLength.ErgodicEveryLength
import RTS.Bias.ShortTrajectories.ShortNoisyChains
import RTS.Bias.ShortTrajectories.RegularTargetExamples

/-!
# Trajectories of compositions with nonnegative arcs (paper: `thm:every-length`)

* `word_reg`, `word_good`: bounds for noisy trajectories of a composition, and an event on which they are close to the clean ones.
* `word_fac`, `word_dev`: the effect of a factor of the scores on one step and on a trajectory.
* `word_near`: clean trajectories of a composition are close to the flow.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasWord

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift GapSteer GapNoise ZigRev ZigSec ZigLan ZigNoise

universe u

section step

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The effect of a factor of the field on one step of a composition.** -/
theorem word_fac {F : E → E} {ρ B Λ : ℝ} (B0 : 0 ≤ B) (L0 : 0 ≤ Λ) (hB : ∀ y, ‖y‖ ≤ ρ → ‖F y‖ ≤ B) (hL : ∀ y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ → ‖F y - F y'‖ ≤ Λ * ‖y - y'‖) (l : List Sub) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ a, 0 ≤ a → a ≤ 2 → ∀ z z' : Phase E, ‖z.1‖ + darc l ≤ ρ → ‖z'.1‖ + darc l ≤ ρ →
      ‖(st (fun y => a • F y) (l.map (scale t)) z).1 - (st F (l.map (scale t)) z').1‖ + ‖((st (fun y => a • F y) (l.map (scale t)) z).2 : E) - (st F (l.map (scale t)) z').2‖ ≤
        C * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖ + t * |a - 1|) := by
  induction l with
  | nil =>
    refine ⟨1, zero_le_one, fun t t0 _ a _ _ z z' _ _ => ?_⟩
    have : 0 ≤ t * |a - 1| := by positivity
    simp only [List.map_nil, st, run, one_mul]; linarith
  | cons s l ih =>
    obtain ⟨C, C0, ih⟩ := ih
    cases s with
    | drift α =>
      refine ⟨C * (1 + |α|), by positivity, fun t t0 t1 a a0 a2 z z' hz hz' => ?_⟩
      have da : darc (.drift α :: l) = |α| + darc l := rfl
      rw [da] at hz hz'
      have tα : |t * α| ≤ |α| := by rw [abs_mul, abs_of_nonneg t0]; exact mul_le_of_le_one_left (abs_nonneg _) t1
      have mv : ∀ w : Phase E, ‖w.1 + (t * α) • (w.2 : E)‖ ≤ ‖w.1‖ + |α| := fun w => (norm_add_le _ _).trans (by
        rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]; linarith)
      have i := ih t t0 t1 a a0 a2 (z.1 + (t * α) • (z.2 : E), z.2) (z'.1 + (t * α) • (z'.2 : E), z'.2) (by have := mv z; simp only; linarith) (by have := mv z'; simp only; linarith)
      have e1 : st (fun y => a • F y) ((Sub.drift α :: l).map (scale t)) z = st (fun y => a • F y) (l.map (scale t)) (z.1 + (t * α) • (z.2 : E), z.2) := rfl
      have e2 : st F ((Sub.drift α :: l).map (scale t)) z' = st F (l.map (scale t)) (z'.1 + (t * α) • (z'.2 : E), z'.2) := rfl
      rw [e1, e2]
      refine i.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ C0
      have e3 : z.1 + (t * α) • (z.2 : E) - (z'.1 + (t * α) • (z'.2 : E)) = (z.1 - z'.1) + (t * α) • ((z.2 : E) - z'.2) := by module
      have n1 : ‖z.1 + (t * α) • (z.2 : E) - (z'.1 + (t * α) • (z'.2 : E))‖ ≤ ‖z.1 - z'.1‖ + |α| * ‖(z.2 : E) - z'.2‖ := by
        rw [e3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right tα (norm_nonneg _))
      simp only
      have p1 : 0 ≤ |α| * ‖z.1 - z'.1‖ := by positivity
      have p2 : 0 ≤ |α| * (t * |a - 1|) := by positivity
      linarith
    | kick α =>
      obtain ⟨X, hX⟩ : ∃ X, X = exp (2 * (2 * |α| * B)) := ⟨_, rfl⟩
      have X1 : 1 ≤ X := by rw [hX]; exact one_le_exp (by positivity)
      refine ⟨C * (1 + X * (1 + |α| * (2 * Λ + B))), by positivity, fun t t0 t1 a a0 a2 z z' hz hz' => ?_⟩
      have da : darc (.kick α :: l) = darc l := rfl
      rw [da] at hz hz'
      have dn := darc_nonneg l
      have bz : ‖F z.1‖ ≤ B := hB _ (by linarith)
      have bz' : ‖F z'.1‖ ≤ B := hB _ (by linarith)
      have i := ih t t0 t1 a a0 a2 (z.1, KK ((t * α) • (a • F z.1)) z.2) (z'.1, KK ((t * α) • F z'.1) z'.2) (by simpa using hz) (by simpa using hz')
      have e1 : st (fun y => a • F y) ((Sub.kick α :: l).map (scale t)) z = st (fun y => a • F y) (l.map (scale t)) (z.1, KK ((t * α) • (a • F z.1)) z.2) := rfl
      have e2 : st F ((Sub.kick α :: l).map (scale t)) z' = st F (l.map (scale t)) (z'.1, KK ((t * α) • F z'.1) z'.2) := rfl
      rw [e1, e2]
      refine i.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ C0
      have k := KK_dev ((t * α) • (a • F z.1)) ((t * α) • F z'.1) z.2 z'.2
      have tα : |t * α| ≤ |α| := by rw [abs_mul, abs_of_nonneg t0]; exact mul_le_of_le_one_left (abs_nonneg _) t1
      have w1 : ‖(t * α) • (a • F z.1)‖ ≤ 2 * |α| * B := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg a0]
        calc |t * α| * (a * ‖F z.1‖) ≤ |α| * (2 * B) := by gcongr
          _ = _ := by ring
      have w2 : ‖(t * α) • (a • F z.1) - (t * α) • F z'.1‖ ≤ |α| * (2 * Λ + B) * (‖z.1 - z'.1‖ + t * |a - 1|) := by
        have e : (t * α) • (a • F z.1) - (t * α) • F z'.1 = (t * α) • (a • (F z.1 - F z'.1) + (a - 1) • F z'.1) := by module
        rw [e, norm_smul, Real.norm_eq_abs]
        have h1 : ‖a • (F z.1 - F z'.1) + (a - 1) • F z'.1‖ ≤ a * ‖F z.1 - F z'.1‖ + |a - 1| * ‖F z'.1‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg a0, Real.norm_eq_abs]
        have h2 : a * ‖F z.1 - F z'.1‖ ≤ 2 * (Λ * ‖z.1 - z'.1‖) := mul_le_mul a2 (hL _ _ (by linarith) (by linarith)) (norm_nonneg _) (by norm_num)
        have h3 : |a - 1| * ‖F z'.1‖ ≤ |a - 1| * B := mul_le_mul_of_nonneg_left bz' (abs_nonneg _)
        calc |t * α| * ‖a • (F z.1 - F z'.1) + (a - 1) • F z'.1‖ ≤ |t * α| * (2 * (Λ * ‖z.1 - z'.1‖) + |a - 1| * B) := by gcongr; linarith
          _ = |t * α| * (2 * (Λ * ‖z.1 - z'.1‖)) + |α| * B * (t * |a - 1|) := by rw [abs_mul, abs_of_nonneg t0]; ring
          _ ≤ |α| * (2 * (Λ * ‖z.1 - z'.1‖)) + |α| * B * (t * |a - 1|) := by gcongr
          _ ≤ |α| * (2 * (Λ * ‖z.1 - z'.1‖)) + |α| * B * (t * |a - 1|) + (|α| * B * ‖z.1 - z'.1‖ + 2 * (|α| * Λ) * (t * |a - 1|)) := le_add_of_nonneg_right (by positivity)
          _ = _ := by ring
      have x1 : exp (2 * ‖(t * α) • (a • F z.1)‖) ≤ X := by rw [hX]; exact exp_le_exp.mpr (by linarith)
      have k2 : ‖(KK ((t * α) • (a • F z.1)) z.2 : E) - KK ((t * α) • F z'.1) z'.2‖ ≤ X * ‖(z.2 : E) - z'.2‖ + X * (|α| * (2 * Λ + B) * (‖z.1 - z'.1‖ + t * |a - 1|)) := by
        have e : (KK ((t * α) • (a • F z.1)) z.2 : E) - KK ((t * α) • F z'.1) z'.2 =
            ((KK ((t * α) • (a • F z.1)) z.2 : E) - KK ((t * α) • F z'.1) z'.2 - ((z.2 : E) - z'.2)) + ((z.2 : E) - z'.2) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        have k3 := mul_le_mul x1 w2 (norm_nonneg _) (by linarith : (0 : ℝ) ≤ X)
        have k4 := mul_le_mul_of_nonneg_right (sub_le_sub_right x1 1) (norm_nonneg ((z.2 : E) - z'.2))
        linarith
      simp only
      obtain ⟨p, hp⟩ : ∃ p, p = ‖z.1 - z'.1‖ := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, q = ‖(z.2 : E) - z'.2‖ := ⟨_, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r, r = t * |a - 1| := ⟨_, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, c = |α| * (2 * Λ + B) := ⟨_, rfl⟩
      have p0 : 0 ≤ p := by rw [hp]; positivity
      have q0 : 0 ≤ q := by rw [hq]; positivity
      have r0 : 0 ≤ r := by rw [hr]; positivity
      have c0 : 0 ≤ c := by rw [hc]; positivity
      rw [← hp, ← hq, ← hr, ← hc] at k2
      rw [← hp, ← hr, ← hq, ← hc]
      have X0 : 0 ≤ X := by linarith
      have s1 : 0 ≤ X * p := by positivity
      have s2 : 0 ≤ X * r := by positivity
      have s3 : 0 ≤ X * (c * q) := by positivity
      calc _ ≤ p + (X * q + X * (c * (p + r))) + r := by linarith
        _ ≤ p + (X * q + X * (c * (p + r))) + r + (q + X * p + X * r + X * (c * q)) := le_add_of_nonneg_right (by positivity)
        _ = _ := by ring

end step

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The end of `k` steps of size `t` of the composition `l` with the noise vectors `ω`. -/
noncomputable def Wn (L : E → ℝ) (sg : E → ℝ) (a : ℝ) (l : List Sub) (t : ℝ) {k : ℕ} (ω : Fin k → E) (z : Phase E) : Phase E := run (gn (scr L) sg a) (moves (l.map (scale t)) ω) z

theorem meas_Wn (h : Tame L m b M Γ γ) {sg : E → ℝ} (mg : Measurable sg) (a : ℝ) (l : List Sub) (t : ℝ) (k : ℕ) : Measurable fun p : Phase E × (Fin k → E) => Wn L sg a l t p.2 p.1 :=
  (measurable_moves (meas_gn h.contScr.continuous.measurable mg a) (l.map (scale t)) k).1

/-- **Bounds for noisy trajectories that contain the number of steps only through the length.** -/
theorem word_reg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) {R S N sb Ls Gs : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (N0 : 0 ≤ N) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (Gs0 : 0 ≤ Gs) : ∃ C, 1 ≤ C ∧ ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, k * t ≤ S → ∀ ω : Fin k → E, ∑ i, ‖ω i‖ ≤ N * k →
      Reg (Wn L sg a l t ω) R C := by
  obtain ⟨Cg, Cg0, hC⟩ := field_bd h hD (R := R + S) (by positivity) sb0 Ls0
  obtain ⟨Cs, Cs0, hS⟩ := gn_dd h hD (R + S) (sb := sb) Ls0 Gs0
  obtain ⟨c, hc⟩ : ∃ c, c = Cg + Cs := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = S * (1 + karc l * (3 * c * (1 + N))) := ⟨_, rfl⟩
  have k0 := karc_nonneg l
  have dl : darc l = 1 := hl.dsum.trans hd
  have X0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨exp (12 * X), one_le_exp (by positivity), fun sg hsg a a0 a2 t t0 k hk ω hω => ?_⟩
  have G0 : ∀ ζ : E, 0 ≤ c * (1 + ‖ζ‖) := fun ζ => by positivity
  have F := hC sg hsg.lev.bd hsg.lev.lip a a0 a2
  have le1 : ∀ ζ : E, Cg * (1 + ‖ζ‖) ≤ c * (1 + ‖ζ‖) := fun ζ => mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  have le2 : ∀ ζ : E, Cs * (1 + ‖ζ‖) ≤ c * (1 + ‖ζ‖) := fun ζ => mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  have f1 : ∀ (ζ : E) y, ‖y‖ ≤ R + S → ‖gn (scr L) sg a ζ y‖ ≤ c * (1 + ‖ζ‖) := fun ζ y hy => ((F ζ).1 y hy).trans (le1 ζ)
  have f2 : ∀ (ζ : E) y y', ‖gn (scr L) sg a ζ y - gn (scr L) sg a ζ y'‖ ≤ c * (1 + ‖ζ‖) * ‖y - y'‖ := fun ζ y y' => ((F ζ).2 y y').trans (mul_le_mul_of_nonneg_right (le1 ζ) (norm_nonneg _))
  obtain ⟨T, hT⟩ : ∃ T, T = moves (l.map (scale t)) ω := ⟨_, rfl⟩
  obtain ⟨j1, j2, -⟩ := moves_ex (fun ζ : E => c * (1 + ‖ζ‖)) (fun ζ : E => c * (1 + ‖ζ‖)) l t0 k ω
  rw [← hT] at j1 j2
  rw [dl] at j1
  rw [dl, mul_one] at j2
  have aT : arcs T ≤ S := by rw [j2]; exact hk
  have eT : ex (fun ζ : E => c * (1 + ‖ζ‖)) (fun ζ : E => c * (1 + ‖ζ‖)) T ≤ X := by
    have e : ∑ i, t * (1 + karc l * (2 * (c * (1 + ‖ω i‖)) + c * (1 + ‖ω i‖))) = k * t * (1 + karc l * (3 * c)) + karc l * (3 * c) * t * ∑ i, ‖ω i‖ := by
      have e1 : ∀ i : Fin k, t * (1 + karc l * (2 * (c * (1 + ‖ω i‖)) + c * (1 + ‖ω i‖))) = t * (1 + karc l * (3 * c)) + karc l * (3 * c) * t * ‖ω i‖ := fun i => by ring
      simp only [e1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [j1, e, hX]
    have k1 := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ karc l * (3 * c) * t)
    have k2 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 1 + karc l * (3 * c))
    have k3 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ karc l * (3 * c) * N)
    linarith
  have F1 : Wn L sg a l t ω = run (gn (scr L) sg a) T := by funext z; rw [hT]; rfl
  rw [F1]
  refine ⟨fun z z' hz hz' => ?_, fun lm l0 z₀ z₁ z₂ h0 h1 h2 => ?_⟩
  · obtain ⟨r1, -, -⟩ := run_dev (g := gn (scr L) sg a) G0 G0 (x₀ := 0) (ρ := R + S) (fun ζ y hy => f1 ζ y (by simpa using hy)) (fun ζ y y' _ _ => f2 ζ y y') T z z'
      (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith)
    exact r1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity))
  · refine (run_dd (g := gn (scr L) sg a) G0 (ρ := R + S) f1 (fun ζ y y' _ _ => f2 ζ y y') l0 (fun ζ y₀ y₁ y₂ r0 r1 r2 =>
      (hS sg hsg a a0 a2 ζ lm l0 y₀ y₁ y₂ r0 r1 r2).trans (mul_le_mul_of_nonneg_right (le2 ζ) (by positivity))) T z₀ z₁ z₂ (by linarith) (by linarith) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (Ph_nonneg l0 _ _ _)

/-- **With probability at least `1/4` a noisy trajectory is close to the clean one, uniformly on a ball**, and its first and second differences are bounded. The constant `C` does not depend on the distance `e`. -/
theorem word_good [Nontrivial E] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) {R S sb Ls Gs : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) :
    ∃ C, 1 ≤ C ∧ (∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, k * t ≤ S → Reg (Wn L sg a l t fun _ : Fin k => 0) R C) ∧
      ∀ e : ℝ, 0 < e → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ k : ℕ, 0 < k → k ≤ K →
        ∃ Gd : Set (Fin k → E), MeasurableSet Gd ∧ ENNReal.ofReal (1 / 4) ≤ noise E k Gd ∧ ∀ ω ∈ Gd, Reg (Wn L sg a l (S / K) ω) R C ∧
          ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(Wn L sg a l (S / K) ω z).1 - (Wn L sg a l (S / K) (fun _ : Fin k => 0) z).1‖ +
            ‖((Wn L sg a l (S / K) ω z).2 : E) - (Wn L sg a l (S / K) (fun _ : Fin k => 0) z).2‖ ≤ e := by
  classical
  obtain ⟨N, N0, HN⟩ := good_noise E
  obtain ⟨C, C1, HC⟩ := word_reg h hD hl hd R0 S0 N0 sb0 Ls0 Gs0
  obtain ⟨Cn, Cn0, Hn⟩ := near_end h hD l (R := R) R0 S0 sb0 Ls0
  have clean : ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, k * t ≤ S → Reg (Wn L sg a l t fun _ : Fin k => 0) R C :=
    fun sg hsg a a0 a2 t t0 k hk => HC sg hsg a a0 a2 t t0 k hk _ (by simp only [norm_zero, Finset.sum_const_zero]; positivity)
  refine ⟨C, C1, clean, fun e e0 => ?_⟩
  have C0 : 0 < C := by linarith
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = e / (8 * C) := ⟨_, rfl⟩
  have e20 : 0 < e₂ := by rw [he₂]; positivity
  -- a finite net
  have cK : IsCompact {z : Phase E | ‖z.1‖ ≤ R} := by
    have : {z : Phase E | ‖z.1‖ ≤ R} = Metric.closedBall (0 : E) R ×ˢ univ := by ext z; simp
    rw [this]; exact (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨net, ns, nf, cov⟩ := cK.finite_cover_balls e20
  obtain ⟨W, hW⟩ : ∃ W : Finset (Phase E), W = nf.toFinset := ⟨_, rfl⟩
  have Wm : ∀ z, z ∈ W ↔ z ∈ net := fun z => by rw [hW]; exact nf.mem_toFinset
  obtain ⟨q, hq⟩ : ∃ q, q = (e / 4) ^ 2 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max (max 1 S) (4 * (W.card * (Cn * S)) / q))
  have k1 : (1 : ℝ) ≤ K₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hK₀)
  refine ⟨K₀, by exact_mod_cast k1, fun K hK sg hsg a a0 a2 k hk hkK => ?_⟩
  have KK : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
  have K0 : (0 : ℝ) < K := by linarith
  have kS : S ≤ K := ((le_max_right _ _).trans ((le_max_left _ _).trans hK₀)).trans KK
  have kq : 4 * (W.card * (Cn * S)) / q ≤ K := ((le_max_right _ _).trans hK₀).trans KK
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have kt : k * t ≤ S := by
    have : (k : ℝ) ≤ K := by exact_mod_cast hkK
    calc (k : ℝ) * t ≤ K * t := mul_le_mul_of_nonneg_right this t0
      _ = S := by rw [ht]; field_simp
  obtain ⟨Gn, mG, pG, hG⟩ := HN k hk
  let f : Phase E → (Fin k → E) → ℝ≥0∞ := fun z ω => ENNReal.ofReal (N2 (Wn L sg a l t ω z) (Wn L sg a l t (fun _ : Fin k => 0) z))
  have mf : ∀ z, Measurable (f z) := fun z =>
    (meas_N2 ((meas_Wn h hsg.lev.meas a l t k).comp (f := fun ω : Fin k → E => (z, ω)) (by fun_prop)) measurable_const).ennreal_ofReal
  have q0' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr q0).ne'
  have bad : ∀ z ∈ W, noise E k {ω | ENNReal.ofReal q ≤ f z ω} ≤ ENNReal.ofReal (Cn * (S / K) / q) := fun z hz => by
    refine (meas_ge_le_lintegral_div (mf z).aemeasurable q0' ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos q0]
    refine ENNReal.div_le_div_right ?_ _
    have := Hn K (by exact_mod_cast K0) kS sg hsg.lev a a0 a2 z (ns ((Wm z).mp hz)) k hkK
    rw [← ht] at this
    rw [← ht]; exact this
  have mB : MeasurableSet (⋃ z ∈ W, {ω | ENNReal.ofReal q ≤ f z ω}) := Finset.measurableSet_biUnion _ fun z _ => measurableSet_le measurable_const (mf z)
  have pB : noise E k (⋃ z ∈ W, {ω | ENNReal.ofReal q ≤ f z ω}) ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum bad).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ q0] at kq
    have : (W.card : ℝ) * (Cn * (S / K) / q) = W.card * (Cn * S) / (K * q) := by field_simp
    rw [this, div_le_iff₀ (by positivity)]; linarith
  refine ⟨Gn \ ⋃ z ∈ W, {ω | ENNReal.ofReal q ≤ f z ω}, mG.diff mB, ?_, fun ω hω => ?_⟩
  · refine le_trans ?_ (le_measure_sdiff)
    refine le_trans (le_of_eq ?_) (tsub_le_tsub pG pB)
    rw [← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  · have r1 := HC sg hsg a a0 a2 t t0 k kt ω (hG ω hω.1)
    have r2 := clean sg hsg a a0 a2 t t0 k kt
    rw [← ht]
    refine ⟨r1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (cov hz)
    have yR : ‖y.1‖ ≤ R := ns hy
    have d := Metric.mem_ball.mp hzy
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at d
    have nb : ¬ ENNReal.ofReal q ≤ f y ω := fun hb => hω.2 (mem_iUnion₂.mpr ⟨y, (Wm y).mpr hy, hb⟩)
    have nb' : N2 (Wn L sg a l t ω y) (Wn L sg a l t (fun _ : Fin k => 0) y) < q := (ENNReal.ofReal_lt_ofReal_iff q0).mp (not_le.mp nb)
    have n1 := r1.lip z y hz yR
    have n2 := r2.lip y z yR hz
    rw [norm_sub_rev y.1, norm_sub_rev (y.2 : E)] at n2
    have dd' : C * (‖z.1 - y.1‖ + ‖(z.2 : E) - y.2‖) ≤ e / 4 := by
      have : C * (‖z.1 - y.1‖ + ‖(z.2 : E) - y.2‖) ≤ C * (e₂ + e₂) := mul_le_mul_of_nonneg_left (by linarith [d.1, d.2]) C0.le
      refine this.trans (le_of_eq ?_)
      rw [he₂]; field_simp; ring
    have n3 : ‖(Wn L sg a l t ω y).1 - (Wn L sg a l t (fun _ : Fin k => 0) y).1‖ ≤ e / 4 ∧ ‖((Wn L sg a l t ω y).2 : E) - (Wn L sg a l t (fun _ : Fin k => 0) y).2‖ ≤ e / 4 := by
      rw [N2, hq] at nb'
      constructor
      · exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖((Wn L sg a l t ω y).2 : E) - (Wn L sg a l t (fun _ : Fin k => 0) y).2‖]) (by positivity) |>.2
      · exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖(Wn L sg a l t ω y).1 - (Wn L sg a l t (fun _ : Fin k => 0) y).1‖]) (by positivity) |>.2
    have t1 : ‖(Wn L sg a l t ω z).1 - (Wn L sg a l t (fun _ : Fin k => 0) z).1‖ ≤ ‖(Wn L sg a l t ω z).1 - (Wn L sg a l t ω y).1‖ +
        ‖(Wn L sg a l t ω y).1 - (Wn L sg a l t (fun _ : Fin k => 0) y).1‖ + ‖(Wn L sg a l t (fun _ : Fin k => 0) y).1 - (Wn L sg a l t (fun _ : Fin k => 0) z).1‖ := by
      refine le_trans (le_of_eq ?_) norm_add₃_le; congr 1; abel
    have t2 : ‖((Wn L sg a l t ω z).2 : E) - (Wn L sg a l t (fun _ : Fin k => 0) z).2‖ ≤ ‖((Wn L sg a l t ω z).2 : E) - (Wn L sg a l t ω y).2‖ +
        ‖((Wn L sg a l t ω y).2 : E) - (Wn L sg a l t (fun _ : Fin k => 0) y).2‖ + ‖((Wn L sg a l t (fun _ : Fin k => 0) y).2 : E) - (Wn L sg a l t (fun _ : Fin k => 0) z).2‖ := by
      refine le_trans (le_of_eq ?_) norm_add₃_le; congr 1; abel
    linarith [n3.1, n3.2]

/-! ### Clean trajectories and the flow -/

/-- A clean trajectory as an iterate. -/
theorem Wn_clean (L : E → ℝ) (sg : E → ℝ) (a : ℝ) (l : List Sub) (t : ℝ) (k : ℕ) (z : Phase E) :
    Wn L sg a l t (fun _ : Fin k => 0) z = (st (fun y => a • fld (scr L) y) (l.map (scale t)))^[k] z := by
  have e : gn (scr L) sg a (0 : E) = fun y => a • fld (scr L) y := by
    funext x; unfold gn fld; rw [smul_zero, add_zero, mul_smul]
  rw [Wn, run_rep, e]

/-- **The effect of a factor of the scores on a clean trajectory.** -/
theorem word_dev (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) {R S : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ a, 0 ≤ a → a ≤ 2 → ∀ k : ℕ, k * t ≤ S →
    ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(Wn L (fun _ => 0) a l t (fun _ : Fin k => (0 : E)) z).1 - (Wn L (fun _ => 0) 1 l t (fun _ : Fin k => (0 : E)) z).1‖ ≤ C * |a - 1| := by
  have dl : darc l = 1 := hl.dsum.trans hd
  obtain ⟨C, C1, H⟩ := word_reg h hD hl hd (R := R + S + 1) (S := S) (N := 0) (by positivity) S0 le_rfl (sb := 0) (Ls := 0) (Gs := 0) le_rfl le_rfl le_rfl
  obtain ⟨B, B0, hB, hB'⟩ := ball_bounds (fld_lip h) (R + S + 1)
  obtain ⟨C₁, C10, st1⟩ := word_fac B0 B0 hB hB' l
  obtain ⟨D, hDd⟩ : ∃ D, D = C * C₁ := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hDd]; positivity
  refine ⟨S * D, by positivity, fun t t0 t1 a a0 a2 => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Phase E → Phase E, A = st (fun y => a • fld (scr L) y) (l.map (scale t)) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A : Phase E → Phase E, A = st (fun y => (1 : ℝ) • fld (scr L) y) (l.map (scale t)) := ⟨_, rfl⟩
  have ind : ∀ k : ℕ, k * t ≤ S → ∀ z : Phase E, ‖z.1‖ + k * t ≤ R + S → ‖(A^[k] z).1 - (A₁^[k] z).1‖ + ‖((A^[k] z).2 : E) - (A₁^[k] z).2‖ ≤ k * (D * (t * |a - 1|)) := by
    intro k
    induction k with
    | zero => intro _ z _; simp
    | succ k ih =>
      intro hk z hz
      push_cast at hk hz
      have mv : ∀ (F : E → E), ‖(st F (l.map (scale t)) z).1‖ ≤ ‖z.1‖ + t := fun F => by
        have h1 := st_disp (F := F) l t0 z
        rw [dl, mul_one] at h1
        have h2 := norm_sub_norm_le (st F (l.map (scale t)) z).1 z.1
        linarith
      have hzR : ‖z.1‖ ≤ R + S := by have : 0 ≤ ((k : ℝ) + 1) * t := by positivity
                                     linarith
      have s1 : ‖(A z).1 - (A₁ z).1‖ + ‖((A z).2 : E) - (A₁ z).2‖ ≤ C₁ * (t * |a - 1|) := by
        have := st1 t t0 t1 a a0 a2 z z (by rw [dl]; linarith) (by rw [dl]; linarith)
        rw [hA, hA₁]; simpa only [one_smul, sub_self, norm_zero, zero_add, add_zero] using this
      have a1 := mv fun y => a • fld (scr L) y
      have a2' := mv fun y => (1 : ℝ) • fld (scr L) y
      rw [← hA] at a1
      rw [← hA₁] at a2'
      have rg := (H (fun _ => 0) (lev2_const (by simp)) a a0 a2 t t0 k (by linarith) (fun _ => 0) (by simp)).lip (A z) (A₁ z) (by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) t0])
        (by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) t0])
      rw [Wn_clean, Wn_clean, ← hA] at rg
      have i := ih (by linarith) (A₁ z) (by linarith)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have t1' : ‖(A^[k] (A z)).1 - (A₁^[k] (A₁ z)).1‖ ≤ ‖(A^[k] (A z)).1 - (A^[k] (A₁ z)).1‖ + ‖(A^[k] (A₁ z)).1 - (A₁^[k] (A₁ z)).1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have t2' : ‖((A^[k] (A z)).2 : E) - (A₁^[k] (A₁ z)).2‖ ≤ ‖((A^[k] (A z)).2 : E) - (A^[k] (A₁ z)).2‖ + ‖((A^[k] (A₁ z)).2 : E) - (A₁^[k] (A₁ z)).2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have s2 := rg.trans (mul_le_mul_of_nonneg_left s1 (by linarith))
      have e : C * (C₁ * (t * |a - 1|)) = D * (t * |a - 1|) := by rw [hDd]; ring
      rw [e] at s2
      push_cast
      linarith
  intro k hk z hz
  have i := ind k hk z (by linarith)
  rw [Wn_clean, Wn_clean, ← hA, ← hA₁]
  refine (le_add_of_nonneg_right (norm_nonneg _)).trans (i.trans ?_)
  calc (k : ℝ) * (D * (t * |a - 1|)) = (k * t) * (D * |a - 1|) := by ring
    _ ≤ S * (D * |a - 1|) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

/-- **Clean trajectories are close to the flow**, uniformly on balls, if the factor of the scores is close to `1`. -/
theorem word_near (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) {R S δ : ℝ} (R0 : 0 ≤ R) (S0 : 0 < S) (δ0 : 0 < δ) :
    ∃ (a₀ : ℝ) (K₀ : ℕ), 0 < a₀ ∧ a₀ ≤ 1 / 2 ∧ 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, ∀ a, |a - 1| ≤ a₀ → ∀ z : Phase E, ‖z.1‖ ≤ R →
      ‖(Wn L sg a l (S / K) (fun _ : Fin K => (0 : E)) z).1 - (fl L S z).1‖ ≤ δ := by
  have hF := fld_lip h
  obtain ⟨C, C0, H⟩ := word_dev h hD hl hd R0 S0.le
  obtain ⟨C₂, C20, H₂⟩ := FlowSteps.conv hF hd hk R S0.le
  have lim : Tendsto (fun K : ℕ => C₂ * (S / K)) atTop (𝓝 (C₂ * 0)) := (tendsto_const_div_atTop_nhds_zero_nat S).const_mul C₂
  rw [mul_zero] at lim
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (lim.eventually (ge_mem_nhds (show 0 < δ / 2 by positivity)))
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge S
  refine ⟨min (1 / 2) (δ / 2 / (C + 1)), max 1 (max K₁ K₂), by positivity, min_le_left _ _, le_max_left _ _, fun K hK sg a ha z hz => ?_⟩
  have hK0 : 0 < K := (le_max_left _ _).trans hK
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK0
  have hK1 := hK₁ K (((le_max_left _ _).trans (le_max_right _ _)).trans hK)
  have SK : S ≤ K := hK₂.trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hK)
  have ha1 := abs_le.mp (ha.trans (min_le_left _ _))
  have t0 : 0 ≤ S / K := by positivity
  have kS : K * (S / K) = S := mul_div_cancel₀ _ K0.ne'
  have e0 : Wn L sg a l (S / K) (fun _ : Fin K => (0 : E)) z = Wn L (fun _ => 0) a l (S / K) (fun _ : Fin K => (0 : E)) z := by rw [Wn_clean, Wn_clean]
  have d1 := H (S / K) t0 ((div_le_one K0).mpr SK) a (by linarith [ha1.1]) (by linarith [ha1.2]) K kS.le z hz
  have d2 := H₂ K hK0 SK z hz K le_rfl
  have e1 : (st (fld (scr L)) (l.map (scale (S / K))))^[K] z = Wn L (fun _ => 0) 1 l (S / K) (fun _ : Fin K => (0 : E)) z := by
    rw [Wn_clean]; simp only [one_smul]
  rw [e1, kS] at d2
  have d2' : ‖(Wn L (fun _ => 0) 1 l (S / K) (fun _ : Fin K => (0 : E)) z).1 - (fl L S z).1‖ ≤ δ / 2 := by
    rw [← dist_eq_norm]; exact (le_max_left _ _).trans (d2.trans hK1)
  have d1' : C * |a - 1| ≤ δ / 2 := by
    have h1 := ha.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg (a - 1)]
  rw [e0]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Wn L (fun _ => 0) 1 l (S / K) (fun _ : Fin K => (0 : E)) z).1 _).trans ?_
  linarith

end RTS.ClasWord
