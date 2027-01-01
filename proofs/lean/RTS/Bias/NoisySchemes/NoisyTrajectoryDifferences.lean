import RTS.Bias.NoisySchemes.NoisyRandomStepMinorization
import RTS.Bias.EveryLength.UniformErgodicEveryLength

/-!
# Differences of noisy trajectories with random steps (paper: `prop:noisy-scheme`(i), compare `thm:every-length`)

* `rn_reg`: if the sum of the noises, weighted with the arcs of the kicks, is bounded, then the first and the second
  differences of a noisy trajectory are bounded. The bound does not depend on the list of the sub-moves and on the noise level.
* `good_x`: with probability at least `1/4` this holds and the trajectory is close to the flow, uniformly on a ball.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.NanyReg

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
open NmixWord NmixMerge NmixSum NmixChain NmixErg NmixMinor
open BiasPath (N2 N2_nonneg ex arcs run_dev field_bd)
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (em em_nonneg)
open ZigSec (run_dd Ph Ph_nonneg)
open ZigNoise (Reg Lev2 lev2_const gn_dd)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ex_pc (c : ℝ) (l : List Sub) : ∀ ω : ℕ → E, ex (fun ζ : E => c * (1 + ‖ζ‖)) (fun ζ : E => c * (1 + ‖ζ‖)) (pn l ω) =
    darc l + 3 * c * (karc l + ns l ω) := by
  induction l with
  | nil => intro ω; simp [pn, ex, darc, karc, ns]
  | cons s l ih =>
    intro ω
    cases s with
    | drift a => simp only [pn, ex, darc, karc, ns, ih (sh ω)]; ring
    | kick a => simp only [pn, ex, darc, karc, ns, ih (sh ω)]; ring

variable [MeasurableSpace E] [BorelSpace E] {L : E → ℝ} {m b M Γ γ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem nf_gn (L : E → ℝ) (σ : ℝ) : nf L σ = gn (scr L) (fun _ => σ) 1 := by
  funext ζ x; rw [nf, gn, one_mul]

/-- **First and second differences of a noisy trajectory.** The bound depends only on the radius, on the bound `S` of the arcs, on
the bound `N` of the weighted sum of the noises and on the bound `Sg` of the noise level. -/
theorem rn_reg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S N Sg : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (N0 : 0 ≤ N)
    (Sg0 : 0 ≤ Sg) : ∃ C, 1 ≤ C ∧ ∀ σ, |σ| ≤ Sg → ∀ l, Ad S l → ∀ ω : ℕ → E, ns l ω ≤ N → Reg (rn L σ l ω) R C := by
  obtain ⟨Cg, Cg0, hC⟩ := field_bd h hD (R := R + S) (by positivity) Sg0 (le_refl 0)
  obtain ⟨Cs, Cs0, hS⟩ := gn_dd h hD (R + S) (sb := Sg) (le_refl 0) (le_refl 0)
  obtain ⟨c, hc⟩ : ∃ c, c = Cg + Cs := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = S + 3 * c * (S + N) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨exp (12 * X), one_le_exp (by positivity), fun σ hσ l hl ω hω => ?_⟩
  have hsg : Lev2 (fun _ : E => σ) Sg 0 0 := lev2_const hσ
  have G0 : ∀ ζ : E, 0 ≤ c * (1 + ‖ζ‖) := fun ζ => by positivity
  have F := hC (fun _ => σ) hsg.lev.bd hsg.lev.lip 1 zero_le_one one_le_two
  have le1 : ∀ ζ : E, Cg * (1 + ‖ζ‖) ≤ c * (1 + ‖ζ‖) := fun ζ =>
    mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  have le2 : ∀ ζ : E, Cs * (1 + ‖ζ‖) ≤ c * (1 + ‖ζ‖) := fun ζ =>
    mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  have f1 : ∀ (ζ : E) y, ‖y‖ ≤ R + S → ‖nf L σ ζ y‖ ≤ c * (1 + ‖ζ‖) := fun ζ y hy => by
    rw [nf_gn]; exact ((F ζ).1 y hy).trans (le1 ζ)
  have f2 : ∀ (ζ : E) y y', ‖nf L σ ζ y - nf L σ ζ y'‖ ≤ c * (1 + ‖ζ‖) * ‖y - y'‖ := fun ζ y y' => by
    rw [nf_gn]; exact ((F ζ).2 y y').trans (mul_le_mul_of_nonneg_right (le1 ζ) (norm_nonneg _))
  have aT : arcs (pn l ω) ≤ S := by rw [arcs_pn]; exact hl.d
  have eT : ex (fun ζ : E => c * (1 + ‖ζ‖)) (fun ζ : E => c * (1 + ‖ζ‖)) (pn l ω) ≤ X := by
    rw [ex_pc, hX]
    exact add_le_add hl.d (mul_le_mul_of_nonneg_left (add_le_add hl.k hω) (by positivity))
  refine ⟨fun z z' hz hz' => ?_, fun lm l0 z₀ z₁ z₂ h0 h1 h2 => ?_⟩
  · obtain ⟨r1, -, -⟩ := run_dev (g := nf L σ) G0 G0 (x₀ := 0) (ρ := R + S) (fun ζ y hy => f1 ζ y (by simpa using hy))
      (fun ζ y y' _ _ => f2 ζ y y') (pn l ω) z z' (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith)
    exact r1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity))
  · refine (run_dd (g := nf L σ) G0 (ρ := R + S) f1 (fun ζ y y' _ _ => f2 ζ y y') l0 (fun ζ y₀ y₁ y₂ r0 r1 r2 => ?_) (pn l ω)
      z₀ z₁ z₂ (by linarith) (by linarith) (by linarith)).trans ?_
    · rw [nf_gn]
      exact (hS (fun _ => σ) hsg 1 zero_le_one one_le_two ζ lm l0 y₀ y₁ y₂ r0 r1 r2).trans
        (mul_le_mul_of_nonneg_right (le2 ζ) (by positivity))
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (Ph_nonneg l0 _ _ _)

section good

variable {J : Type} [MeasurableSpace J] [Finite J] [MeasurableSingletonClass J] {α : J → ℝ} {T : J → List Sub} (P : Measure J)
    [IsProbabilityMeasure P]

/-- **With probability at least `1/4` a noisy trajectory with random steps is close to the flow, uniformly on a ball**, and its
first and second differences are bounded. The constant `C` does not depend on the distance `e`. -/
theorem good_x (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (hD : 2 ≤ Module.finrank ℝ E) {R S Sg : ℝ} (R0 : 0 ≤ R)
    (S0 : 0 < S) (Sg0 : 0 ≤ Sg) :
    ∃ C, 1 ≤ C ∧ Reg (fl L S) R C ∧ ∀ e : ℝ, 0 < e → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ σ, |σ| ≤ Sg →
      ∃ G : Set ((ℕ → J) × (ℕ → E)), MeasurableSet G ∧ ENNReal.ofReal (1 / 4) ≤ (seqL P).prod (seqL (stdGaussian E)) G ∧
        ∀ q ∈ G, Reg (rn L σ (xw α T S K q.1) q.2) R C ∧
          ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(rn L σ (xw α T S K q.1) q.2 z).1 - (fl L S z).1‖ ≤ e := by
  classical
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = exp ((S + 1) * em E 1) := ⟨_, rfl⟩
  have C20 : 0 < C₂ := by rw [hC₂]; exact exp_pos _
  obtain ⟨Cr, Cr1, HC⟩ := rn_reg h hD (R := R) (S := S + 1) (N := 4 * C₂) R0 (by positivity) (by positivity) Sg0
  obtain ⟨Cf, Cf1, HF⟩ := ZigErg.flow_reg h hD R0 S0.le
  obtain ⟨C, hC⟩ : ∃ C, C = max Cr Cf := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by rw [hC]; exact Cr1.trans (le_max_left _ _)
  have C0 : 0 < C := by linarith
  have rf : Reg (fl L S) R C := CommonPartOfChain.reg_mono (HF S S0.le le_rfl) (by rw [hC]; exact le_max_right _ _)
  obtain ⟨Cn, Cn0, Hn⟩ := NmixNear.near_traj (α := α) (T := T) h hD hT R0 S0.le Sg0
  refine ⟨C, C1, rf, fun e e0 => ?_⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = e / (8 * C) := ⟨_, rfl⟩
  have e20 : 0 < e₂ := by rw [he₂]; positivity
  -- a finite net
  have cK : IsCompact {z : Phase E | ‖z.1‖ ≤ R} := by
    have : {z : Phase E | ‖z.1‖ ≤ R} = Metric.closedBall (0 : E) R ×ˢ univ := by ext z; simp
    rw [this]; exact (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨net, nsub, nfin, cov⟩ := cK.finite_cover_balls e20
  obtain ⟨W, hW⟩ : ∃ W : Finset (Phase E), W = nfin.toFinset := ⟨_, rfl⟩
  have Wm : ∀ z, z ∈ W ↔ z ∈ net := fun z => by rw [hW]; exact nfin.mem_toFinset
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (e / 4) ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  -- the number of steps
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge (max S (4 * (W.card + 1) * (Cn * S) / Q))
  refine ⟨K₂ + 1, by omega, fun K hK σ hσ => ?_⟩
  have K0 : 0 < K := by omega
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KK₂ : (K₂ : ℝ) ≤ K := by exact_mod_cast (show K₂ ≤ K by omega)
  have KS : S ≤ K := (le_max_left _ _).trans (hK₂.trans KK₂)
  have KC : 4 * (W.card + 1) * (Cn * S) / Q ≤ K := (le_max_right _ _).trans (hK₂.trans KK₂)
  have t0 : 0 ≤ S / K := by positivity
  have t1 : S / K ≤ 1 := by rw [div_le_one K0']; exact KS
  have eS : (K : ℝ) * (S / K) = S := by field_simp
  -- small noises
  obtain ⟨m1, b1⟩ := pair_bd P α T S K (g := fun l (ω : ℕ → E) => ns l ω) meas_ns (C := C₂) fun c => by
    have ad := xw_ad (α := α) (T := T) hT K0 S0.le KS c
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans
        ((ns_mom 1 _ ad.s).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [one_mul]; have := add_one_le_exp (ns (xw α T S K c) ω); linarith
    · rw [hC₂]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right ad.k (em_nonneg _))
  have p1 := markov m1 (Q := 4 * C₂) (η := 1 / 4) (by positivity) b1 (by linarith)
  -- the distance at the points of the net
  have far : ∀ z ∈ W, Measurable (fun q : (ℕ → J) × (ℕ → E) => N2 (rn L σ (xw α T S K q.1) q.2 z) (fl L S z)) ∧
      (seqL P).prod (seqL (stdGaussian E)) {q | Q < N2 (rn L σ (xw α T S K q.1) q.2 z) (fl L S z)} ≤
        ENNReal.ofReal (1 / (4 * (W.card + 1))) := fun z hz => by
    have mN : ∀ l, Measurable fun ω : ℕ → E => N2 (rn L σ l ω z) (fl L S z) := fun l =>
      BiasPath.meas_N2 ((meas_rn h σ l).1.comp (f := fun ω : ℕ → E => (z, ω)) (measurable_const.prodMk measurable_id))
          measurable_const
    obtain ⟨m2, b2⟩ := pair_bd P α T S K (g := fun l ω => N2 (rn L σ l ω z) (fl L S z)) mN (C := Cn * (S / K)) fun c => by
      have := (Hn σ hσ (S / K) t0 t1 (ch K c) (by rw [ch_len, eS]) z (nsub ((Wm z).mp hz))).1
      rw [ch_len, eS] at this
      exact this
    refine ⟨m2, markov m2 Q0 b2 ?_⟩
    rw [div_le_iff₀ Q0] at KC
    rw [mul_div_assoc', div_le_iff₀ K0', div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨Bd, hB⟩ : ∃ Bd : Set ((ℕ → J) × (ℕ → E)), Bd = ⋃ z ∈ W, {q | Q < N2 (rn L σ (xw α T S K q.1) q.2 z) (fl L S z)} :=
    ⟨_, rfl⟩
  have mB : MeasurableSet Bd := by
    rw [hB]; exact Finset.measurableSet_biUnion _ fun z hz => measurableSet_lt measurable_const (far z hz).1
  have pB : (seqL P).prod (seqL (stdGaussian E)) Bd ≤ ENNReal.ofReal (1 / 4) := by
    rw [hB]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z hz => (far z hz).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨Gn, hGn⟩ : ∃ Gn : Set ((ℕ → J) × (ℕ → E)), Gn = {q | ns (xw α T S K q.1) q.2 ≤ 4 * C₂} := ⟨_, rfl⟩
  have mG : MeasurableSet Gn := by rw [hGn]; exact measurableSet_le m1 measurable_const
  have pG : ENNReal.ofReal (3 / 4) ≤ (seqL P).prod (seqL (stdGaussian E)) Gn := by
    have e1 : Gnᶜ = {q | 4 * C₂ < ns (xw α T S K q.1) q.2} := by rw [hGn]; ext q; simp
    have a := prob_add_prob_compl (μ := (seqL P).prod (seqL (stdGaussian E))) mG
    have b' : 1 - ENNReal.ofReal (1 / 4) ≤ (seqL P).prod (seqL (stdGaussian E)) Gn := by
      rw [tsub_le_iff_right, ← a]
      exact add_le_add le_rfl (by rw [e1]; exact p1)
    refine le_trans (le_of_eq ?_) b'
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  refine ⟨Gn \ Bd, mG.diff mB, ?_, fun q hq => ?_⟩
  · refine le_trans ?_ le_measure_sdiff
    refine le_trans ?_ (tsub_le_tsub pG pB)
    rw [← ENNReal.ofReal_sub _ (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have ad := xw_ad (α := α) (T := T) hT K0 S0.le KS q.1
    have nq : ns (xw α T S K q.1) q.2 ≤ 4 * C₂ := by have := hq.1; rw [hGn] at this; exact this
    have r1 : Reg (rn L σ (xw α T S K q.1) q.2) R C :=
      CommonPartOfChain.reg_mono (HC σ hσ _ ad q.2 nq) (by rw [hC]; exact le_max_left _ _)
    refine ⟨r1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (cov hz)
    have yR : ‖y.1‖ ≤ R := nsub hy
    have d := Metric.mem_ball.mp hzy
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at d
    have nb : N2 (rn L σ (xw α T S K q.1) q.2 y) (fl L S y) ≤ Q :=
      not_lt.mp fun hb => hq.2 (by rw [hB]; exact mem_iUnion₂.mpr ⟨y, (Wm y).mpr hy, hb⟩)
    have n1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (r1.lip z y hz yR)
    have n2 := (le_add_of_nonneg_right (norm_nonneg _)).trans (rf.lip y z yR hz)
    rw [norm_sub_rev y.1, norm_sub_rev (y.2 : E)] at n2
    have dd' : C * (‖z.1 - y.1‖ + ‖(z.2 : E) - y.2‖) ≤ e / 4 := by
      have : C * (‖z.1 - y.1‖ + ‖(z.2 : E) - y.2‖) ≤ C * (e₂ + e₂) :=
        mul_le_mul_of_nonneg_left (by linarith [d.1, d.2]) C0.le
      refine this.trans (le_of_eq ?_)
      rw [he₂]; field_simp; ring
    have n3 : ‖(rn L σ (xw α T S K q.1) q.2 y).1 - (fl L S y).1‖ ≤ e / 4 := by
      rw [N2, hQ] at nb
      exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖((rn L σ (xw α T S K q.1) q.2 y).2 : E) - (fl L S y).2‖])
        (by positivity)).2
    have tr : ‖(rn L σ (xw α T S K q.1) q.2 z).1 - (fl L S z).1‖ ≤
        ‖(rn L σ (xw α T S K q.1) q.2 z).1 - (rn L σ (xw α T S K q.1) q.2 y).1‖ +
          ‖(rn L σ (xw α T S K q.1) q.2 y).1 - (fl L S y).1‖ + ‖(fl L S y).1 - (fl L S z).1‖ := by
      refine le_trans (le_of_eq ?_) norm_add₃_le; congr 1; abel
    linarith

end good

end RTS.NanyReg
