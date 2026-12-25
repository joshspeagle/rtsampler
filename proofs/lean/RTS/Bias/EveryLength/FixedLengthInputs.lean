import RTS.Bias.RandomLength.ErgodicInfiniteSupport
import RTS.Bias.EveryLength.RayLeavesBall
import RTS.Bias.EveryLength.PairsCoverOpenSet
import RTS.Bias.EveryLength.DoeblinAccessRank

/-!
# Two inputs for the chain with a fixed length (paper: `thm:every-length`)

* `far_all`: for every regular target and every length `T > 0`, every point is connected by trajectories of length `T` to a point of full rank.
* `near_flow`: a clean trajectory with `k` steps of size `S / K` ends close to the flow at time `T` if `k S / K` is close to `T` and the factor `a` of the scores is close to `1`,
  uniformly on balls.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasNear

universe u

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasDrift BiasTame BiasSource BiasRun BiasPath NoisyStep ZigNoise ClasReach ClasPair

section far

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- An even number of pieces of length `T` of one trajectory. -/
theorem chain_two (h : Tame L m b M Γ γ) (T : ℝ) (z : Phase E) (j : ℕ) : Relation.ReflTransGen (Two (fl L T)) z.1 (fl L ((2 * j : ℕ) * T) z).1 := by
  have hF := fld_lip h
  induction j with
  | zero =>
    have : fl L ((2 * 0 : ℕ) * T) z = z := by simp only [mul_zero, Nat.cast_zero, zero_mul]; exact flow_zero hF z
    rw [this]
  | succ j ih =>
    refine ih.tail ⟨(fl L ((2 * j : ℕ) * T) z).2, (fl L ((2 * j : ℕ) * T + T) z).2, ?_⟩
    have e1 : fl L T ((fl L ((2 * j : ℕ) * T) z).1, (fl L ((2 * j : ℕ) * T) z).2) = fl L ((2 * j : ℕ) * T + T) z := (flow_add hF _ _ z).symm
    have e2 : fl L T ((fl L ((2 * j : ℕ) * T + T) z).1, (fl L ((2 * j : ℕ) * T + T) z).2) = fl L ((2 * j : ℕ) * T + T + T) z := (flow_add hF _ _ z).symm
    rw [e1, e2]
    congr 2; push_cast; ring

/-- **Every point is connected to a point of full rank.** -/
theorem far_all (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {T : ℝ} (T0 : 0 < T) (y : E) :
    ∃ y', Relation.ReflTransGen (Two (fl L T)) y y' ∧ ∃ (e₁ e₂ : Dir E) (P₁ P₂ : E →L[ℝ] E) (Λ : E ≃L[ℝ] E) (ρ κ : ℝ), Full (fl L T) y' e₁ e₂ P₁ P₂ Λ ρ κ := by
  obtain ⟨R₀, H⟩ := OntoMain.onto h hD T0
  obtain ⟨u, k, hk, hR⟩ := LeavMain.leave_multiple h T0 y R₀
  obtain ⟨j, rfl⟩ := hk.two_dvd
  refine ⟨_, chain_two h T (y, u) j, ?_⟩
  obtain ⟨u₁, u₂, P₁, P₂, Λ, ρ, κ, ρ0, κ1, ap⟩ := H _ hR
  refine ⟨u₁, u₂, P₁, P₂, Λ, ρ, κ, ρ0, κ.2, by exact_mod_cast κ1, fun a ha a' ha' => ?_⟩
  have := ap a (mem_closedBall_zero_iff.mpr ha) a' (mem_closedBall_zero_iff.mpr ha')
  simp only [Gm, zero_add]
  exact this

end far

section near

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The effect of a factor of the field on one step. -/
theorem step_fac {F : E → E} {R B : ℝ} (hB : ∀ y, ‖y‖ ≤ R + 1 → ‖F y‖ ≤ B) (B0 : 0 ≤ B) {t a : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {z : Phase E} (hz : ‖z.1‖ ≤ R) :
    ‖(st (fun y => a • F y) (DKD t) z).1 - (st F (DKD t) z).1‖ + ‖((st (fun y => a • F y) (DKD t) z).2 : E) - (st F (DKD t) z).2‖ ≤ 2 * (exp (2 * B) * B) * t * |a - 1| := by
  obtain ⟨x, u⟩ := z
  obtain ⟨y, hy⟩ : ∃ y, y = x + (t / 2) • (u : E) := ⟨_, rfl⟩
  have yb : ‖F y‖ ≤ B := hB y (by
    have h1 : ‖(t / 2) • (u : E)‖ = t / 2 := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]
    have h2 := norm_add_le x ((t / 2) • (u : E))
    rw [hy]; simp only at hz; linarith)
  have e1 : st (fun y => a • F y) (DKD t) (x, u) = (y + (t / 2) • (KK (t • (a • F y)) u : E), KK (t • (a • F y)) u) := by rw [hy]; rfl
  have e2 : st F (DKD t) (x, u) = (y + (t / 2) • (KK (t • F y) u : E), KK (t • F y) u) := by rw [hy]; rfl
  rw [e1, e2]
  have k := KK_dev (t • F y) (t • (a • F y)) u u
  have n1 : ‖t • F y‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg t0]
    exact (mul_le_of_le_one_left (norm_nonneg _) t1).trans yb
  have n2 : ‖t • F y - t • (a • F y)‖ ≤ t * |a - 1| * B := by
    have : t • F y - t • (a • F y) = (t * (1 - a)) • F y := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg t0, abs_sub_comm 1 a]
    exact mul_le_mul_of_nonneg_left yb (by positivity)
  obtain ⟨v, hv⟩ : ∃ v, v = ‖(KK (t • (a • F y)) u : E) - KK (t • F y) u‖ := ⟨_, rfl⟩
  have kv : v ≤ exp (2 * B) * (t * |a - 1| * B) := by
    rw [hv, norm_sub_rev]
    simp only [sub_self, sub_zero, norm_zero, mul_zero, zero_add] at k
    refine k.trans (mul_le_mul (exp_le_exp.mpr (by linarith)) n2 (norm_nonneg _) (exp_pos _).le)
  have pos : ‖y + (t / 2) • (KK (t • (a • F y)) u : E) - (y + (t / 2) • (KK (t • F y) u : E))‖ ≤ v := by
    have : y + (t / 2) • (KK (t • (a • F y)) u : E) - (y + (t / 2) • (KK (t • F y) u : E)) = (t / 2) • ((KK (t • (a • F y)) u : E) - KK (t • F y) u) := by module
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), ← hv]
    exact mul_le_of_le_one_left (by rw [hv]; exact norm_nonneg _) (by linarith)
  simp only
  rw [← hv]
  calc _ ≤ v + v := add_le_add pos le_rfl
    _ ≤ 2 * (exp (2 * B) * (t * |a - 1| * B)) := by linarith
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E]

/-- A clean trajectory as an iterate. -/
theorem Fn_clean (L : E → ℝ) (sg : E → ℝ) (a t : ℝ) (k : ℕ) (z : Phase E) :
    Fn L sg a t (fun _ : Fin k => 0) z = (st (fun y => a • fld (scr L) y) (DKD t))^[k] z := by
  have e : gn (scr L) sg a (0 : E) = fun y => a • fld (scr L) y := by
    funext x; unfold gn fld; rw [smul_zero, add_zero, mul_smul]
  rw [Fn, run_rep, e]

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- **The effect of a factor of the scores on a clean trajectory.** -/
theorem fac_dev (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ a, 0 ≤ a → a ≤ 2 → ∀ k : ℕ, k * t ≤ S →
    ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(Fn L (fun _ => 0) a t (fun _ : Fin k => (0 : E)) z).1 - (Fn L (fun _ => 0) 1 t (fun _ : Fin k => (0 : E)) z).1‖ ≤ C * |a - 1| := by
  obtain ⟨C, C1, H⟩ := noisy_reg h hD (R := R + S + 1) (S := S) (N := 0) (by positivity) S0 le_rfl (sb := 0) (Ls := 0) (Gs := 0) le_rfl le_rfl le_rfl
  obtain ⟨B, B0, hB, -⟩ := ball_bounds (fld_lip h) (R + S + 1)
  obtain ⟨D, hDd⟩ : ∃ D, D = C * (2 * (exp (2 * B) * B)) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hDd]; positivity
  refine ⟨S * D, by positivity, fun t t0 t1 a a0 a2 => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Phase E → Phase E, A = st (fun y => a • fld (scr L) y) (DKD t) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A : Phase E → Phase E, A = st (fun y => (1 : ℝ) • fld (scr L) y) (DKD t) := ⟨_, rfl⟩
  have ind : ∀ k : ℕ, k * t ≤ S → ∀ z : Phase E, ‖z.1‖ + k * t ≤ R + S → ‖(A^[k] z).1 - (A₁^[k] z).1‖ + ‖((A^[k] z).2 : E) - (A₁^[k] z).2‖ ≤ k * (D * t * |a - 1|) := by
    intro k
    induction k with
    | zero => intro _ z _; simp
    | succ k ih =>
      intro hk z hz
      push_cast at hk hz
      have mv : ∀ (F : E → E), ‖(st F (DKD t) z).1‖ ≤ ‖z.1‖ + t := fun F => by
        have h1 := st_disp (F := F) (DKD 1) t0 z
        rw [← DKD_scale, darc_one.1, mul_one] at h1
        have h2 := norm_sub_norm_le (st F (DKD t) z).1 z.1
        linarith
      have hzR : ‖z.1‖ ≤ R + S := by have : 0 ≤ ((k : ℝ) + 1) * t := by positivity
                                     linarith
      have s1 : ‖(A z).1 - (A₁ z).1‖ + ‖((A z).2 : E) - (A₁ z).2‖ ≤ 2 * (exp (2 * B) * B) * t * |a - 1| := by
        have := step_fac (F := fld (scr L)) hB B0 (a := a) t0 t1 hzR
        rw [hA, hA₁]; simpa only [one_smul] using this
      have a1 := mv fun y => a • fld (scr L) y
      have a2' := mv fun y => (1 : ℝ) • fld (scr L) y
      rw [← hA] at a1
      rw [← hA₁] at a2'
      have rg := (H (fun _ => 0) (lev2_const (by simp)) a a0 a2 t t0 k (by linarith) (fun _ => 0) (by simp)).lip (A z) (A₁ z) (by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) t0])
        (by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) t0])
      rw [Fn_clean, Fn_clean, ← hA] at rg
      have i := ih (by linarith) (A₁ z) (by linarith)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have t1' : ‖(A^[k] (A z)).1 - (A₁^[k] (A₁ z)).1‖ ≤ ‖(A^[k] (A z)).1 - (A^[k] (A₁ z)).1‖ + ‖(A^[k] (A₁ z)).1 - (A₁^[k] (A₁ z)).1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have t2' : ‖((A^[k] (A z)).2 : E) - (A₁^[k] (A₁ z)).2‖ ≤ ‖((A^[k] (A z)).2 : E) - (A^[k] (A₁ z)).2‖ + ‖((A^[k] (A₁ z)).2 : E) - (A₁^[k] (A₁ z)).2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have s2 := rg.trans (mul_le_mul_of_nonneg_left s1 (by linarith))
      have e : C * (2 * (exp (2 * B) * B) * t * |a - 1|) = D * t * |a - 1| := by rw [hDd]; ring
      rw [e] at s2
      push_cast
      linarith
  intro k hk z hz
  have i := ind k hk z (by linarith)
  rw [Fn_clean, Fn_clean, ← hA, ← hA₁]
  refine (le_add_of_nonneg_right (norm_nonneg _)).trans (i.trans ?_)
  calc (k : ℝ) * (D * t * |a - 1|) = (k * t) * (D * |a - 1|) := by ring
    _ ≤ S * (D * |a - 1|) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

/-- **Clean trajectories are close to the flow**, uniformly on balls, if the length is close to `T` and the factor of the scores is close to `1`. -/
theorem near_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S δ : ℝ} (R0 : 0 ≤ R) (S0 : 0 < S) (δ0 : 0 < δ) : ∃ (η a₀ : ℝ) (K₀ : ℕ), 0 < η ∧ 0 < a₀ ∧ a₀ ≤ 1 / 2 ∧ 1 ≤ K₀ ∧
    ∀ K ≥ K₀, ∀ sg : E → ℝ, ∀ a, |a - 1| ≤ a₀ → ∀ k ≤ K, ∀ T, |k * (S / K) - T| ≤ η → ∀ z : Phase E, ‖z.1‖ ≤ R →
      ‖(Fn L sg a (S / K) (fun _ : Fin k => (0 : E)) z).1 - (fl L T z).1‖ ≤ δ := by
  have hF := fld_lip h
  obtain ⟨C, C0, H⟩ := fac_dev h hD R0 S0.le
  obtain ⟨C₂, C20, H₂⟩ := FlowSteps.conv hF DKD_sums.1 DKD_sums.2 R S0.le
  have lim : Tendsto (fun K : ℕ => C₂ * (S / K)) atTop (𝓝 (C₂ * 0)) := (tendsto_const_div_atTop_nhds_zero_nat S).const_mul C₂
  rw [mul_zero] at lim
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (lim.eventually (ge_mem_nhds (show 0 < δ / 3 by positivity)))
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge S
  refine ⟨δ / 3, min (1 / 2) (δ / 3 / (C + 1)), max 1 (max K₁ K₂), by positivity, by positivity, min_le_left _ _, le_max_left _ _, fun K hK sg a ha k hk T hT z hz => ?_⟩
  have hK0 : 0 < K := (le_max_left _ _).trans hK
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK0
  have hK1 := hK₁ K (((le_max_left _ _).trans (le_max_right _ _)).trans hK)
  have SK : S ≤ K := hK₂.trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hK)
  have ha1 := abs_le.mp (ha.trans (min_le_left _ _))
  have t0 : 0 ≤ S / K := by positivity
  have kS : k * (S / K) ≤ S := by
    have : (k : ℝ) ≤ K := by exact_mod_cast hk
    calc k * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right this t0
      _ = S := mul_div_cancel₀ _ K0.ne'
  have e0 : Fn L sg a (S / K) (fun _ : Fin k => (0 : E)) z = Fn L (fun _ => 0) a (S / K) (fun _ : Fin k => (0 : E)) z := by rw [Fn_clean, Fn_clean]
  have d1 := H (S / K) t0 ((div_le_one K0).mpr SK) a (by linarith [ha1.1]) (by linarith [ha1.2]) k kS z hz
  have d2 := H₂ K hK0 SK z hz k hk
  have e1 : (st (fld (scr L)) ((DKD 1).map (scale (S / K))))^[k] z = Fn L (fun _ => 0) 1 (S / K) (fun _ : Fin k => (0 : E)) z := by
    rw [Fn_clean, ← DKD_scale]; simp only [one_smul]
  rw [e1] at d2
  have d2' : ‖(Fn L (fun _ => 0) 1 (S / K) (fun _ : Fin k => (0 : E)) z).1 - (fl L (k * (S / K)) z).1‖ ≤ δ / 3 := by
    rw [← dist_eq_norm]; exact (le_max_left _ _).trans (d2.trans hK1)
  have d3 : ‖(fl L (k * (S / K)) z).1 - (fl L T z).1‖ ≤ δ / 3 := by
    have e2 : fl L (k * (S / K)) z = fl L (k * (S / K) - T) (fl L T z) := by
      have := flow_add hF T (k * (S / K) - T) z
      rwa [add_sub_cancel] at this
    rw [e2]; exact (disp_flow hF _ _).trans hT
  have d1' : C * |a - 1| ≤ δ / 3 := by
    have h1 := ha.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg (a - 1)]
  rw [e0]
  calc _ = ‖((Fn L (fun _ => 0) a (S / K) (fun _ : Fin k => (0 : E)) z).1 - (Fn L (fun _ => 0) 1 (S / K) (fun _ : Fin k => (0 : E)) z).1) +
        ((Fn L (fun _ => 0) 1 (S / K) (fun _ : Fin k => (0 : E)) z).1 - (fl L (k * (S / K)) z).1) + ((fl L (k * (S / K)) z).1 - (fl L T z).1)‖ := by congr 1; abel
    _ ≤ _ := norm_add₃_le
    _ ≤ δ := by linarith

end near

end RTS.ClasNear
