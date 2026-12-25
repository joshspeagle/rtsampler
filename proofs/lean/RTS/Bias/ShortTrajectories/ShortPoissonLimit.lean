import RTS.Bias.ShortTrajectories.ShortPoisson
import RTS.Bias.ShortTrajectories.ShortErgodicity

/-!
# The solution of the Poisson equation as the length goes to zero (paper: `thm:clean-general`)

The potential has derivatives up to the order six that grow at most exponentially, `X` is the derivative along the flow, `Λ = Δ + s · ∇`.

* `bdd`: the solutions `a_S` are bounded in `L²(π)` uniformly over the short lengths.
* `lead`: `⟨a_S, Λψ⟩ = -D E [φ X²ψ] + O(S²)` for `ψ ∈ C⁴` with growth.
* `near`: `‖a_S - a₀‖ = O(S²)` when `a₀ ∈ C⁴` with growth solves `Λ a₀ = -D E_u X²φ`.
* `second`: `⟨a_S, Λψ⟩ = -D E [φ X²ψ] - (D/12) S² E [(a₀ + φ) X⁴ψ] + O(S⁴)` for `ψ ∈ C⁶` with growth.
* `along`: the values along the trajectory, `E [(a_S + φ)(z_0) (f(x_t) - f(x_0))] = t² (t² - S²)/24 E [(a₀ + φ) X⁴f] + O(t² S⁴)`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.GapSecond

open Sampler FlowMap BiasTame BiasSource BiasKernel BiasMain BiasPot BiasErgodic GapGrow GapSmall GapExp GapFirst ShadowWord
open FlowOmega (lieN)
open ShadowDensity (fld)
open ShadowThm (scr Hess)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {l : List Sub}

/-- The derivatives along the flow of a function of the position. -/
theorem pos_lie {n : ℕ} (hF : Gx n (fld (scr L))) {ψ : E → ℝ} (hψ : Gx (n + 2) ψ) : ∀ k ≤ n + 2, Gr 0 (lieN (fld (scr L)) (fun p => ψ p.1) k) :=
  fun k hk => (lie_pos hF hψ k hk).mono (Nat.zero_le _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem fieldL {n : ℕ} (hL : Gx (n + 1) L) : Gx n (fld (scr L)) := field_of (score_of hL)

/-- The derivatives along the flow of the correction. -/
theorem phi_lie (hL : Gx 6 L) : ∀ k ≤ 4, Gr 0 (lieN (fld (scr L)) (phE L l) k) :=
  fun k hk => (lie_growth (n := 3) ((fieldL (n := 5) hL).mono (by norm_num)) (phE_growth (n := 4) hL) k hk).mono (Nat.zero_le _)

theorem ex_Xk {g : E × E → ℝ} {k : ℕ} (hg : Gr 0 (lieN (fld (scr L)) g k)) : Ex (Xk L g k) := ex_of hg

variable [Nontrivial E]

/-- The gap of the short chains, with one bound for all lengths up to `S₀`. -/
structure Short (L : E → ℝ) (c S₀ : ℝ) : Prop where
  c0 : 0 < c
  S1 : S₀ ≤ 1
  gap : ∀ S, 0 < S → S ≤ S₀ → Gp L S (c * S)

theorem short (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : ∃ c S₀ : ℝ, 0 < S₀ ∧ Short L c S₀ := by
  obtain ⟨c, S₀, c0, S00, G⟩ := GapErg.gap h hD
  exact ⟨c, min S₀ 1, lt_min S00 one_pos, c0, min_le_right _ _, fun S S0 S1 => G S S0 (S1.trans (min_le_left _ _))⟩

theorem Short.mono {c S₀ S₁ : ℝ} (g : Short L c S₀) (hS : S₁ ≤ S₀) : Short L c S₁ := ⟨g.c0, hS.trans g.S1, fun S S0 S1 => g.gap S S0 (S1.trans hS)⟩

variable {c S₀ : ℝ}

theorem nr_nonneg (F : Phase E → ℝ) : 0 ≤ nr L F := sqrt_nonneg _

/-- The equation for the limit of the solutions as the length goes to zero. -/
structure Lim (L : E → ℝ) (l : List Sub) (a₀ : E → ℝ) : Prop where
  gr : Gx 4 a₀
  eq : ∀ x, gen L a₀ x = -(Module.finrank ℝ E) * ∫ u : Dir E, Xk L (phE L l) 2 (x, u) ∂unif E
  mean : ∫ x, a₀ x ∂pos L = 0

theorem gx4_diff {n : ℕ} {ψ : E → ℝ} (hψ : Gx n ψ) : ContDiff ℝ (n : ℕ) fun p : E × E => ψ p.1 := hψ.1.comp contDiff_fst

/-- **The solutions are bounded in `L²(π)`** uniformly over the short lengths. -/
theorem bdd (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hL : Gx 6 L) (g₀ : Short L c S₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ a, Sol L l S a → nr L (fun z => a z.1) ≤ C := by
  have c0 := g₀.c0
  obtain ⟨C, C0, H⟩ := even_two h (phE_growth (l := l) (n := 4) hL).1 phE_even (phi_lie hL)
  set N := nr L (Xk L (phE L l) 2)
  have N0 : 0 ≤ N := nr_nonneg _
  refine ⟨2 * (N / 2 + C) / c ^ 2, by positivity, fun S S0 S1 a s => ?_⟩
  have S2 := S1.trans g₀.S1
  have ea := s.eg.fst
  have ep := ex_phi h l
  have eaS := ea.comp_fl h S
  have epS := ep.comp_fl h S
  have r := rev_id h hD S ep ea phi_even (ev_fst a)
  have b := balance h hD s s.eg
  have x2 : ∫ z, (a z.1 + ph L l z) * a (fl L S z).1 ∂rho L = ∫ z, a z.1 * a (fl L S z).1 ∂rho L + ∫ z, ph L l z * a (fl L S z).1 ∂rho L := by
    rw [← integral_add ((ea.mul eaS).int h) ((ep.mul eaS).int h)]; exact integral_congr_ae (.of_forall fun z => by ring)
  have x3 : ∫ z, (a z.1 + ph L l z) * a z.1 ∂rho L = ∫ z, a z.1 * a z.1 ∂rho L + ∫ z, ph L l z * a z.1 ∂rho L := by
    rw [← integral_add ((ea.mul ea).int h) ((ep.mul ea).int h)]; exact integral_congr_ae (.of_forall fun z => by ring)
  have o := osc_pair (S := S) h hD s.eg
  have e := H S S0.le S2 _ ea (ev_fst a)
  simp only [phE_emb] at e
  have c1 := nr_pair h ea (ex_Xk (phi_lie (l := l) hL 2 (by norm_num)))
  have g := g₀.gap S S0 S1 a (s.eg.mem h) s.mean
  rw [← nr_fst s.eg] at g
  have y1 : ∫ z, a z.1 * ph L l (fl L S z) ∂rho L = ∫ z, ph L l (fl L S z) * a z.1 ∂rho L := integral_congr_ae (.of_forall fun z => mul_comm _ _)
  have y2 : ∫ z, a z.1 * ph L l z ∂rho L = ∫ z, ph L l z * a z.1 ∂rho L := integral_congr_ae (.of_forall fun z => mul_comm _ _)
  rw [y1, y2] at e
  set n := nr L fun z => a z.1
  have n0 : 0 ≤ n := nr_nonneg _
  have S4 : S ^ 4 ≤ S ^ 2 := pow_le_pow_of_le_one S0.le S2 (by norm_num)
  have o1 : osc L S a ^ 2 ≤ 2 * (N / 2 + C) * S ^ 2 * n := by
    have e1 := (abs_le.mp e).2
    have e2 := (abs_le.mp c1).2
    have e3 : C * S ^ 4 * n ≤ C * S ^ 2 * n := by gcongr
    have e4 : S ^ 2 / 2 * ∫ z, a z.1 * Xk L (phE L l) 2 z ∂rho L ≤ S ^ 2 / 2 * (n * N) := by gcongr
    rw [o]; nlinarith
  have o2 : (c * S * n) ^ 2 ≤ osc L S a ^ 2 := pow_le_pow_left₀ (by positivity) g 2
  rcases n0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [le_div_iff₀ (by positivity)]
    have : c ^ 2 * n * (S ^ 2 * n) ≤ 2 * (N / 2 + C) * (S ^ 2 * n) := by nlinarith
    have := le_of_mul_le_mul_right this (by positivity)
    linarith

/-- The pairing with `X²ψ`. -/
theorem pair_two (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {a : E → ℝ} (ha : Eg a) {ψ : E → ℝ} (hψ : Gx 4 ψ) :
    ∫ z, (a z.1 + ph L l z) * Xk L (fun p => ψ p.1) 2 z ∂rho L =
      (∫ x, a x * gen L ψ x ∂pos L) / Module.finrank ℝ E + ∫ z, ph L l z * Xk L (fun p => ψ p.1) 2 z ∂rho L := by
  have k2 := pos_lie (n := 2) (field_of (score_two h)) hψ 2 (by norm_num)
  have e2 := ex_Xk k2
  rw [← mean_gen h hD (hψ.1.of_le (by norm_num)) ha k2]
  change _ = ∫ z : Phase E, a z.1 * Xk L (fun p => ψ p.1) 2 z ∂rho L + _
  rw [← integral_add ((ha.fst.mul e2).int h) (((ex_phi h l).mul e2).int h)]
  exact integral_congr_ae (.of_forall fun z => by ring)

/-- **The first term.** `⟨a_S, Λψ⟩ = -D E [φ X²ψ] + O(S²) ‖a_S + φ‖`. -/
theorem lead (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {ψ : E → ℝ} (hψ : Gx 4 ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S, 0 < S → S ≤ 1 → ∀ a, Sol L l S a →
      |∫ x, a x * gen L ψ x ∂pos L - -(Module.finrank ℝ E) * ∫ z, ph L l z * Xk L (fun p => ψ p.1) 2 z ∂rho L| ≤ C * S ^ 2 * nr L (fun z => a z.1 + ph L l z) := by
  have k := pos_lie (n := 2) (field_of (score_two h)) hψ
  obtain ⟨C, C0, H⟩ := even_two h (gx4_diff hψ) (fun _ => rfl) k
  have D2 : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  refine ⟨2 * C * Module.finrank ℝ E, by positivity, fun S S0 S1 a s => ?_⟩
  have e := H S S0.le S1 _ (s.eg.fst.add (ex_phi h l)) (fun z => by rw [phi_even z]; rfl)
  have b := balance h hD s (eg_of hψ)
  simp only [emb] at e
  rw [b, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < S ^ 2 / 2), pair_two h hD s.eg hψ] at e
  set I := ∫ x, a x * gen L ψ x ∂pos L
  set J := ∫ z, ph L l z * Xk L (fun p => ψ p.1) 2 z ∂rho L
  set n := nr L fun z => a z.1 + ph L l z
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have d0 : 0 < d := by linarith
  have e' : |I / d + J| ≤ 2 * C * S ^ 2 * n := by
    have : S ^ 2 / 2 * |I / d + J| ≤ S ^ 2 / 2 * (2 * C * S ^ 2 * n) := e.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left this (by positivity)
  have q : I - -d * J = d * (I / d + J) := by field_simp; ring
  rw [q, abs_mul, abs_of_pos d0]
  calc _ ≤ d * (2 * C * S ^ 2 * n) := by gcongr
    _ = _ := by ring

/-- **The solutions converge in `L²(π)`** at the rate `S²`. -/
theorem near (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hL : Gx 6 L) (g₀ : Short L c S₀) {a₀ : E → ℝ} (h0 : Lim L l a₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ a, Sol L l S a → nr L (fun z => a z.1 - a₀ z.1) ≤ C * S ^ 2 := by
  have c0 := g₀.c0
  obtain ⟨C, C0, H⟩ := even_two h (phE_growth (l := l) (n := 4) hL).1 phE_even (phi_lie hL)
  have k := pos_lie (n := 2) (field_of (score_two h)) h0.gr
  obtain ⟨C', C0', H'⟩ := even_two h (gx4_diff h0.gr) (fun _ => rfl) k
  refine ⟨2 * (C + C') / c ^ 2, by positivity, fun S S0 S1 a s => ?_⟩
  have S2 := S1.trans g₀.S1
  have e0 := eg_of h0.gr
  set b : E → ℝ := fun x => a x - a₀ x with hb
  have eb : Eg b := by
    obtain ⟨k1, A, B, A0, B0, H1⟩ := s.eg
    obtain ⟨k2, A', B', A0', B0', H2⟩ := e0
    refine ⟨k1.sub k2, A + A', B + B', by positivity, by positivity, fun x => ?_⟩
    have e1 : exp (B * ‖x‖) ≤ exp ((B + B') * ‖x‖) := exp_le_exp.mpr (by gcongr; linarith)
    have e2 : exp (B' * ‖x‖) ≤ exp ((B + B') * ‖x‖) := exp_le_exp.mpr (by gcongr; linarith)
    calc _ ≤ A * exp (B * ‖x‖) + A' * exp (B' * ‖x‖) := (abs_sub _ _).trans (add_le_add (H1 x) (H2 x))
      _ ≤ A * exp ((B + B') * ‖x‖) + A' * exp ((B + B') * ‖x‖) := by gcongr
      _ = _ := by ring
  have mb : ∫ x, b x ∂pos L = 0 := by
    haveI := h.prob
    rw [hb, integral_sub ((s.eg.mem h).integrable (by norm_num)) ((e0.mem h).integrable (by norm_num)), s.mean, h0.mean, sub_zero]
  have fb := eb.fst
  have f0 := e0.fst
  have ep := ex_phi h l
  have fbS := fb.comp_fl h S
  have r1 := rev_id h hD S ep fb phi_even (ev_fst b)
  have r2 := rev_id h hD S f0 fb (ev_fst a₀) (ev_fst b)
  have bal := balance h hD s eb
  have x2 : ∫ z, (a z.1 + ph L l z) * b (fl L S z).1 ∂rho L =
      ∫ z, b z.1 * b (fl L S z).1 ∂rho L + ∫ z, a₀ z.1 * b (fl L S z).1 ∂rho L + ∫ z, ph L l z * b (fl L S z).1 ∂rho L := by
    rw [← integral_add ((fb.mul fbS).int h) ((f0.mul fbS).int h), ← integral_add (((fb.mul fbS).add (f0.mul fbS)).int h) ((ep.mul fbS).int h)]
    exact integral_congr_ae (.of_forall fun z => by simp only [hb]; ring)
  have x3 : ∫ z, (a z.1 + ph L l z) * b z.1 ∂rho L = ∫ z, b z.1 * b z.1 ∂rho L + ∫ z, a₀ z.1 * b z.1 ∂rho L + ∫ z, ph L l z * b z.1 ∂rho L := by
    rw [← integral_add ((fb.mul fb).int h) ((f0.mul fb).int h), ← integral_add (((fb.mul fb).add (f0.mul fb)).int h) ((ep.mul fb).int h)]
    exact integral_congr_ae (.of_forall fun z => by simp only [hb]; ring)
  have o := osc_pair (S := S) h hD eb
  have e1 := H S S0.le S2 _ fb (ev_fst b)
  have e2 := H' S S0.le S2 _ fb (ev_fst b)
  simp only [phE_emb] at e1
  simp only [emb] at e2
  have g := g₀.gap S S0 S1 b (eb.mem h) mb
  rw [← nr_fst eb] at g
  have y1 : ∫ z, b z.1 * ph L l (fl L S z) ∂rho L = ∫ z, ph L l (fl L S z) * b z.1 ∂rho L := integral_congr_ae (.of_forall fun z => mul_comm _ _)
  have y2 : ∫ z, b z.1 * ph L l z ∂rho L = ∫ z, ph L l z * b z.1 ∂rho L := integral_congr_ae (.of_forall fun z => mul_comm _ _)
  have y3 : ∫ z, b z.1 * a₀ (fl L S z).1 ∂rho L = ∫ z, a₀ (fl L S z).1 * b z.1 ∂rho L := integral_congr_ae (.of_forall fun z => mul_comm _ _)
  have y4 : ∫ z : Phase E, b z.1 * a₀ z.1 ∂rho L = ∫ z, a₀ z.1 * b z.1 ∂rho L := integral_congr_ae (.of_forall fun z => mul_comm _ _)
  rw [y1, y2] at e1
  rw [y3, y4] at e2
  -- the terms of second order cancel
  have cancel : ∫ z, b z.1 * Xk L (phE L l) 2 z ∂rho L + ∫ z, b z.1 * Xk L (fun p => a₀ p.1) 2 z ∂rho L = 0 := by
    have m2 := mean_gen h hD (h0.gr.1.of_le (by norm_num)) eb (k 2 (by norm_num))
    change ∫ z, b z.1 * Xk L (fun p => a₀ p.1) 2 z ∂rho L = _ at m2
    have D2 : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    have d0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
    have ex2 := ex_Xk (phi_lie (l := l) hL 2 (by norm_num))
    rw [m2, int_split h ((fb.mul ex2).int h), ← integral_div]
    have i : ∀ x, ∫ u : Dir E, b x * Xk L (phE L l) 2 (x, u) ∂unif E = -(b x * gen L a₀ x / Module.finrank ℝ E) := fun x => by
      rw [integral_const_mul, h0.eq x]; field_simp
    change ∫ x, ∫ u : Dir E, b x * Xk L (phE L l) 2 (x, u) ∂unif E ∂pos L + _ = 0
    simp only [i, integral_neg, neg_add_cancel]
  set n := nr L fun z => b z.1
  have n0 : 0 ≤ n := nr_nonneg _
  have o1 : osc L S b ^ 2 ≤ 2 * (C + C') * S ^ 4 * n := by
    have e1' := (abs_le.mp e1).2
    have e2' := (abs_le.mp e2).2
    have e3 : S ^ 2 / 2 * ∫ z, b z.1 * Xk L (phE L l) 2 z ∂rho L + S ^ 2 / 2 * ∫ z, b z.1 * Xk L (fun p => a₀ p.1) 2 z ∂rho L = 0 := by rw [← mul_add, cancel, mul_zero]
    rw [o]; nlinarith
  have o2 : (c * S * n) ^ 2 ≤ osc L S b ^ 2 := pow_le_pow_left₀ (by positivity) g 2
  change n ≤ _
  rcases n0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : c ^ 2 * n * (S ^ 2 * n) ≤ 2 * (C + C') * S ^ 2 * (S ^ 2 * n) := by nlinarith
    have := le_of_mul_le_mul_right this (by positivity)
    linarith

/-- The solution and the correction in terms of the limit. -/
theorem w_near (h : Tame L m b M Γ γ) {S : ℝ} {a a₀ : E → ℝ} (s : Sol L l S a) (e0 : Eg a₀) {G : Phase E → ℝ} (hG : Ex G) :
    |∫ z, (a z.1 + ph L l z) * G z ∂rho L - ∫ z, (a₀ z.1 + ph L l z) * G z ∂rho L| ≤ nr L (fun z => a z.1 - a₀ z.1) * nr L G := by
  have ea := s.eg.fst
  have f0 := e0.fst
  have ep := ex_phi h l
  have e : ∫ z, (a z.1 + ph L l z) * G z ∂rho L - ∫ z, (a₀ z.1 + ph L l z) * G z ∂rho L = ∫ z, (a z.1 - a₀ z.1) * G z ∂rho L := by
    rw [← integral_sub (((ea.add ep).mul hG).int h) (((f0.add ep).mul hG).int h)]
    exact integral_congr_ae (.of_forall fun z => by ring)
  rw [e]; exact nr_pair h (ea.sub f0) hG

theorem w_norm (h : Tame L m b M Γ γ) {S : ℝ} {a a₀ : E → ℝ} (s : Sol L l S a) (e0 : Eg a₀) :
    nr L (fun z => a z.1 + ph L l z) ≤ nr L (fun z => a z.1 - a₀ z.1) + nr L (fun z => a₀ z.1 + ph L l z) := by
  have := nr_add h (s.eg.fst.sub e0.fst) (e0.fst.add (ex_phi h l))
  refine (le_of_eq (congrArg (nr L) (funext fun z => ?_))).trans this
  ring

/-- **The balance of the second and the fourth order.** `E [w X²f] = -S²/12 E [(a₀ + φ) X⁴f] + O(S⁴)` with `w = a_S + φ`. -/
theorem order_four (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hL : Gx 6 L) (g₀ : Short L c S₀) {a₀ : E → ℝ} (h0 : Lim L l a₀) {f : E → ℝ}
    (hf : Gx 6 f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ a, Sol L l S a →
      |∫ z, (a z.1 + ph L l z) * Xk L (fun p => f p.1) 2 z ∂rho L + S ^ 2 / 12 * ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L| ≤ C * S ^ 4 ∧
      |∫ z, (a z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L - ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L| ≤ C * S ^ 2 ∧
      nr L (fun z => a z.1 + ph L l z) ≤ C := by
  have k := pos_lie (n := 4) ((fieldL (n := 5) hL).mono (by norm_num)) hf
  obtain ⟨C, C0, H⟩ := even_four h (gx4_diff hf) (fun _ => rfl) k
  obtain ⟨C', C0', H'⟩ := near h hD hL g₀ h0
  have e0 := eg_of h0.gr
  have e4 := ex_Xk (k 4 (by norm_num))
  set W := nr L fun z => a₀ z.1 + ph L l z
  set N := nr L (Xk L (fun p => f p.1) 4)
  have W0 : 0 ≤ W := nr_nonneg _
  have N0 : 0 ≤ N := nr_nonneg _
  refine ⟨2 * C * (C' + W) + C' * N + (C' + W), by positivity, fun S S0 S1 a s => ?_⟩
  have S2 := S1.trans g₀.S1
  have nb := H' S S0 S1 a s
  have wn : nr L (fun z => a z.1 + ph L l z) ≤ C' + W := by
    refine (w_norm h s e0).trans (add_le_add (nb.trans ?_) le_rfl)
    have : S ^ 2 ≤ 1 := pow_le_one₀ S0.le S2
    nlinarith
  have w4 : |∫ z, (a z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L - ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L| ≤ C' * N * S ^ 2 := by
    refine (w_near h s e0 e4).trans ?_
    calc _ ≤ C' * S ^ 2 * N := by gcongr
      _ = _ := by ring
  have e := H S S0.le S2 _ (s.eg.fst.add (ex_phi h l)) (fun z => by rw [phi_even z]; rfl)
  have bal := balance h hD s (eg_of hf)
  simp only [emb] at e
  rw [bal, sub_self, zero_sub] at e
  set I2 := ∫ z, (a z.1 + ph L l z) * Xk L (fun p => f p.1) 2 z ∂rho L
  set I4 := ∫ z, (a z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L
  set J4 := ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L
  set n := nr L fun z => a z.1 + ph L l z
  have q : |I2 + S ^ 2 / 12 * I4| ≤ 2 * C * S ^ 4 * n := by
    have e' : S ^ 2 / 2 * |I2 + S ^ 2 / 12 * I4| ≤ S ^ 2 / 2 * (2 * C * S ^ 4 * n) := by
      rw [← abs_of_pos (by positivity : 0 < S ^ 2 / 2), ← abs_mul, abs_of_pos (by positivity : 0 < S ^ 2 / 2), ← abs_neg]
      refine (le_of_eq (congrArg _ ?_)).trans (e.trans (le_of_eq ?_)) <;> ring
    exact le_of_mul_le_mul_left e' (by positivity)
  have S20 : 0 ≤ S ^ 2 := by positivity
  have S40 : 0 ≤ S ^ 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have t : I2 + S ^ 2 / 12 * J4 = (I2 + S ^ 2 / 12 * I4) - S ^ 2 / 12 * (I4 - J4) := by ring
    rw [t]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ S ^ 2 / 12)]
    have a1 : 2 * C * S ^ 4 * n ≤ 2 * C * S ^ 4 * (C' + W) := by gcongr
    have a2 : S ^ 2 / 12 * |I4 - J4| ≤ S ^ 2 / 12 * (C' * N * S ^ 2) := by gcongr
    have a3 : S ^ 2 / 12 * (C' * N * S ^ 2) ≤ C' * N * S ^ 4 := by nlinarith [mul_nonneg (mul_nonneg C0' N0) S40]
    nlinarith [mul_nonneg (add_nonneg C0' W0) S40]
  · refine w4.trans ?_
    have : 0 ≤ (2 * C * (C' + W) + (C' + W)) * S ^ 2 := by positivity
    nlinarith
  · have : 0 ≤ 2 * C * (C' + W) + C' * N := by positivity
    linarith

/-- **The second term.** `⟨a_S, Λψ⟩ = -D E [φ X²ψ] - (D/12) S² E [(a₀ + φ) X⁴ψ] + O(S⁴)`. -/
theorem second (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hL : Gx 6 L) (g₀ : Short L c S₀) {a₀ : E → ℝ} (h0 : Lim L l a₀) {ψ : E → ℝ}
    (hψ : Gx 6 ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ a, Sol L l S a →
      |∫ x, a x * gen L ψ x ∂pos L - (-(Module.finrank ℝ E) * ∫ z, ph L l z * Xk L (fun p => ψ p.1) 2 z ∂rho L +
        S ^ 2 * (-(Module.finrank ℝ E / 12) * ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => ψ p.1) 4 z ∂rho L))| ≤ C * S ^ 4 := by
  obtain ⟨C, C0, H⟩ := order_four h hD hL g₀ h0 hψ
  have D2 : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  refine ⟨Module.finrank ℝ E * C, by positivity, fun S S0 S1 a s => ?_⟩
  have e := (H S S0 S1 a s).1
  rw [pair_two h hD s.eg (hψ.mono (by norm_num))] at e
  set I := ∫ x, a x * gen L ψ x ∂pos L
  set J := ∫ z, ph L l z * Xk L (fun p => ψ p.1) 2 z ∂rho L
  set J4 := ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => ψ p.1) 4 z ∂rho L
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have d0 : 0 < d := by linarith
  have q : I - (-d * J + S ^ 2 * (-(d / 12) * J4)) = d * (I / d + J + S ^ 2 / 12 * J4) := by field_simp; ring
  rw [q, abs_mul, abs_of_pos d0, mul_assoc]
  exact mul_le_mul_of_nonneg_left e d0.le

/-- **The values along the trajectory.** `E [w(z_0) (f(x_t) - f(x_0))] = t² (t² - S²)/24 E [(a₀ + φ) X⁴f] + O(t² S⁴)` for `0 ≤ t ≤ S`. -/
theorem along (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hL : Gx 6 L) (g₀ : Short L c S₀) {a₀ : E → ℝ} (h0 : Lim L l a₀) {f : E → ℝ}
    (hf : Gx 6 f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ a, Sol L l S a → ∀ t, 0 ≤ t → t ≤ S →
      |∫ z, (a z.1 + ph L l z) * f (fl L t z).1 ∂rho L - ∫ z, (a z.1 + ph L l z) * f z.1 ∂rho L -
        t ^ 2 * (t ^ 2 - S ^ 2) / 24 * ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L| ≤ C * (t ^ 2 * S ^ 4) := by
  have k := pos_lie (n := 4) ((fieldL (n := 5) hL).mono (by norm_num)) hf
  obtain ⟨C, C0, H⟩ := even_four h (gx4_diff hf) (fun _ => rfl) k
  obtain ⟨C', C0', H'⟩ := order_four h hD hL g₀ h0 hf
  refine ⟨C * C' + C', by positivity, fun S S0 S1 a s t t0 t1 => ?_⟩
  obtain ⟨o1, o2, o3⟩ := H' S S0 S1 a s
  have e := H t t0 (t1.trans (S1.trans g₀.S1)) _ (s.eg.fst.add (ex_phi h l)) (fun z => by rw [phi_even z]; rfl)
  simp only [emb] at e
  set F := ∫ z, (a z.1 + ph L l z) * f (fl L t z).1 ∂rho L - ∫ z, (a z.1 + ph L l z) * f z.1 ∂rho L
  set I2 := ∫ z, (a z.1 + ph L l z) * Xk L (fun p => f p.1) 2 z ∂rho L
  set I4 := ∫ z, (a z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L
  set J4 := ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L
  set n := nr L fun z => a z.1 + ph L l z
  have t20 : 0 ≤ t ^ 2 := by positivity
  have ts : t ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ t0 t1 2
  have ts4 : t ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ t0 t1 4
  have b1 : C * t ^ 6 * n ≤ C * C' * (t ^ 2 * S ^ 4) := by
    calc C * t ^ 6 * n = C * (t ^ 2 * t ^ 4) * n := by ring
      _ ≤ C * (t ^ 2 * S ^ 4) * C' := by gcongr; exact nr_nonneg _
      _ = _ := by ring
  have b2 : |t ^ 2 / 2 * (I2 + S ^ 2 / 12 * J4)| ≤ t ^ 2 / 2 * (C' * S ^ 4) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]; gcongr
  have b3 : |t ^ 4 / 24 * (I4 - J4)| ≤ t ^ 2 / 24 * (C' * S ^ 4) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 4 / 24)]
    calc _ ≤ t ^ 4 / 24 * (C' * S ^ 2) := by gcongr
      _ = t ^ 2 / 24 * (C' * (t ^ 2 * S ^ 2)) := by ring
      _ ≤ t ^ 2 / 24 * (C' * (S ^ 2 * S ^ 2)) := by gcongr
      _ = _ := by ring
  have q : F - t ^ 2 * (t ^ 2 - S ^ 2) / 24 * J4 = (F - t ^ 2 / 2 * I2 - t ^ 4 / 24 * I4) + t ^ 2 / 2 * (I2 + S ^ 2 / 12 * J4) + t ^ 4 / 24 * (I4 - J4) := by ring
  rw [q]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_nonneg C0' (mul_nonneg t20 (by positivity : 0 ≤ S ^ 4))
  nlinarith

end RTS.GapSecond
