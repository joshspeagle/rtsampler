import RTS.HighDim.ProductQuartic.ProductEnergySmallStep

/-!
# The variance of the energy error of a product target (paper: `res:product-quartic`(i))

`var_small`: at a fixed dimension and a fixed length `S`, `Var W / h⁴` with `h = S / K` tends to `Var[φ(Φ_S z) - φ(z)]` as `K
→ ∞`.
`energy_var`: the iterated limit, first `h → 0` and then `D → ∞`, of `Var W / (D h_⊥⁴)` is `2 (Γ(0) - Γ(θ))`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanVar

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField MeanShadow MeanPhi MeanSmall
open KickStep (avg)
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero)
open SamplerRun (sv LD co)
open ShadowThm (scr Hess)
open ShadowDensity (fld)
open FlowSteps (st lt)
open FlowMap (flow)

variable {L l l1 l2 : ℝ → ℝ} {n : ℕ} {ε : ℝ}

theorem iter_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E) {h : ℝ}
    (h0 : 0 ≤ h)
    (z : Phase E) (k : ℕ) : ‖((st F (DKD h))^[k] z).1 - z.1‖ ≤ k * h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := FlowSteps.st_disp (F := F) (DKD 1) h0 ((st F (DKD h))^[k] z)
    rw [← FlowSteps.DKD_scale, show FlowSteps.darc (DKD 1) = 1 by norm_num [FlowSteps.darc, DKD], mul_one] at this
    rw [Function.iterate_succ_apply']
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((st F (DKD h))^[k] z).1 _).trans ?_
    push_cast; linarith

/-- The bound of the energy error by a function of the start. -/
theorem dominate (P : Pt L l l1 l2) (hn : 1 ≤ n) {S : ℝ} (hS : 0 ≤ S) {η : ℝ} (hη : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K →
    S ≤ K →
    ∀ z : Phase (Sp n), |Wn L n (S / K) K z| ≤ C * (∑ i, exp (η * L (z.1 i))) ^ 3 * (S / K) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := env P (S + 1) hη
  refine ⟨4 * ((n : ℝ) + 1) ^ 4 * C ^ 3 * S, by positivity, fun K K0 hK z => ?_⟩
  have k0 : (0 : ℝ) < K := by exact_mod_cast K0
  obtain ⟨h, hh⟩ : ∃ h, h = S / (K : ℝ) := ⟨_, rfl⟩
  have h0 : 0 ≤ h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one k0]; exact hK
  have Kh : (K : ℝ) * h = S := by rw [hh]; field_simp
  obtain ⟨A, hA⟩ : ∃ A, A = C * ∑ i, exp (η * L (z.1 i)) := ⟨_, rfl⟩
  have le : ∀ i, C * exp (η * L (z.1 i)) ≤ A := fun i => by
    rw [hA]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => exp (η * L (z.1 i))) (fun _ _ => (exp_pos _).le)
      (Finset.mem_univ i)) C0
  have A1 : 1 ≤ A := (hC (z.1 0) (z.1 0) (by simp; linarith)).1.trans (le 0)
  rw [← hh, Wn, FlowSteps.energy_sum, fld_eq P.po]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b : ∀ k ∈ Finset.range K, |LD L (lz1 L) (st (Fl l n) (DKD h) ((st (Fl l n) (DKD h))^[k] z)).1 -
    LD L (lz1 L) ((st (Fl l n) (DKD h))^[k] z).1 +
      cod (Sp n) * lt (Fl l n) (DKD h) ((st (Fl l n) (DKD h))^[k] z)| ≤ 4 * ((n : ℝ) + 1) ^ 4 * A ^ 3 * h ^ 3 := fun k hk => by
    refine step_bound P hn h0 h1 _ A1 fun i t ht => ?_
    have kK : (k : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hk).le
    have d := (coord_le (((st (Fl l n) (DKD h))^[k] z).1 - z.1) i).trans (iter_dist (Fl l n) h0 z k)
    have d2 : |t - z.1 i| ≤ S + 1 := by
      have e : t - z.1 i = (t - ((st (Fl l n) (DKD h))^[k] z).1 i) + (((st (Fl l n) (DKD h))^[k] z).1 - z.1) i := by simp
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have : (k : ℝ) * h ≤ S := by rw [← Kh]; gcongr
      linarith
    obtain ⟨-, a, b, c⟩ := hC (z.1 i) t d2
    exact ⟨a.trans (le i), b.trans (le i), c.trans (le i)⟩
  refine (Finset.sum_le_sum b).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hA, ← Kh]; ring

theorem Wn_meas (P : Po L l l1) (h : ℝ) (K : ℕ) : Measurable (Wn L n h K) := by
  have cF : Continuous (Fl l n) := (Fl_lip P).continuous
  have mg : Measurable fun p : Sp n × Unit => (fun _ : Unit => fld (scr (LD (n := n) L (lz1 L)))) p.2 p.1 := by
    rw [fld_eq P]; exact cF.measurable.comp measurable_fst
  obtain ⟨a, b⟩ := measurable_run' (g := fun _ : Unit => fld (scr (LD (n := n) L (lz1 L)))) mg (moves (DKD h) fun _ : Fin K =>
    ())
  have cL := P.cL
  have mL : Measurable (LD (n := n) L (lz1 L)) := by unfold LD; fun_prop
  exact ((mL.comp (measurable_fst.comp a)).sub (mL.comp measurable_fst)).add (b.const_mul _)

/-- The energy error divided by `h²` converges at every start. -/
theorem point (P : Pt L l l1 l2) (h6 : ContDiff ℝ 6 L) (hn : 1 ≤ n) {S : ℝ} (hS : 0 < S) (z : Phase (Sp n)) :
    Tendsto (fun K : ℕ => Wn L n (S / K) K z / (S / K) ^ 2) atTop (𝓝 (-(Ph L n (flow (Fl l n) S z) - Ph L n z))) := by
  have hD : 2 ≤ Module.finrank ℝ (Sp n) := by simp; omega
  have cLD : ContDiff ℝ 6 (LD (n := n) L (lz1 L)) := by
    unfold LD
    exact ContDiff.sum fun i _ => (h6.comp (contDiff_euclidean.mp contDiff_id i)).add contDiff_const
  have cU : IsCompact (closedBall (0 : Sp n) (‖z.1‖ + S) ×ˢ (univ : Set (Dir (Sp n)))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨C, C0, hC⟩ := ShadowThm.trajectory_DKD cLD hD cU
  have cP := (Ph_mem P.po hn).1
  have T := FlowSteps.tendsto_run (Fl_lip P.po (n := n)) FlowSteps.DKD_sums.1 FlowSteps.DKD_sums.2 hS.le z
  have T2 : Tendsto (fun K : ℕ => -(Ph L n ((st (Fl l n) (DKD (S / K)))^[K] z) - Ph L n z))
    atTop (𝓝 (-(Ph L n (flow (Fl l n) S z) - Ph L n z))) := by
    refine (((cP.tendsto _).comp T).sub_const _).neg.congr fun K => ?_
    simp only [Function.comp]
    rw [← FlowSteps.DKD_scale, (FlowSteps.run_moves _ K z).1]
  have T3 : Tendsto (fun K : ℕ => Wn L n (S / K) K z / (S / K) ^ 2 - -(Ph L n ((st (Fl l n) (DKD (S / K)))^[K] z) - Ph L n z))
    atTop (𝓝 0) := by
    have lim : Tendsto (fun K : ℕ => C * S * (S / K) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat S).pow 2).const_mul (C * S)
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈S⌉₊] with K K0 hK
    have k0 : (0 : ℝ) < K := by exact_mod_cast K0
    have KS : S ≤ K := (Nat.le_ceil S).trans (by exact_mod_cast hK)
    obtain ⟨h, hh⟩ : ∃ h, h = S / (K : ℝ) := ⟨_, rfl⟩
    have h0 : 0 < h := by rw [hh]; positivity
    have h1 : h ≤ 1 := by rw [hh, div_le_one k0]; exact KS
    have Kh : (K : ℝ) * h = S := by rw [hh]; field_simp
    rw [← hh]
    have b := hC h (by rwa [abs_of_pos h0]) K z fun k hk => by
      refine ⟨?_, mem_univ _⟩
      rw [mem_closedBall_zero_iff]
      have d := iter_dist (fld (scr (LD (n := n) L (lz1 L)))) h0.le z k
      have : (k : ℝ) * h ≤ S := by rw [← Kh]; gcongr
      have := norm_le_norm_add_norm_sub' ((st (fld (scr (LD (n := n) L (lz1 L)))) (DKD h))^[k] z).1 z.1
      linarith
    rw [abs_of_pos h0, Kh, fld_eq P.po] at b
    have e : Wn L n h K z / h ^ 2 - -(Ph L n ((st (Fl l n) (DKD h))^[K] z) - Ph L n z) =
        (Wn L n h K z - -h ^ 2 * (Ph L n ((st (Fl l n) (DKD h))^[K] z) - Ph L n z)) / h ^ 2 := by field_simp
    rw [norm_eq_abs, e, abs_div, abs_of_pos (by positivity : 0 < h ^ 2), div_le_iff₀ (by positivity)]
    have w : Wn L n h K z = energy (LD L (lz1 L)) (fun _ : Unit => Fl l n) (moves (DKD h) fun _ : Fin K => ()) z :=
      by rw [Wn, fld_eq P.po]
    rw [w]
    exact b.trans_eq (by ring)
  have := T3.add T2
  simpa using this

/-- **The variance of the energy error as `h → 0`** at a fixed dimension. -/
theorem var_small (P : Pt L l l1 l2) (h6 : ContDiff ℝ 6 L) (hn : 1 ≤ n) {S : ℝ} (hS : 0 < S) :
    Tendsto (fun K : ℕ => Var[Wn L n (S / K) K; rh L n] / (S / K) ^ 4) atTop
      (𝓝 (Var[fun z => Ph L n (flow (Fl l n) S z) - Ph L n z; rh L n])) := by
  have pr := prob_rh P.po (n := n)
  obtain ⟨ε, H⟩ := exists_ex P.po
  have e6 : 0 < ε / 6 := by have := H.pos; positivity
  obtain ⟨C, C0, hC⟩ := dominate P hn hS.le e6
  have cL := P.po.cL
  obtain ⟨G, hG⟩ : ∃ G : Phase (Sp n) → ℝ, G = fun z => C * (∑ i, exp (ε / 6 * L (z.1 i))) ^ 3 := ⟨_, rfl⟩
  have cG : Continuous G := by rw [hG]; fun_prop
  have G0 : ∀ z, 0 ≤ G z := fun z => by rw [hG]; positivity
  have IG2 : Integrable (fun z => G z ^ 2) (rh L n) := by
    have cf : Continuous fun y : LeapMap.Z => exp (ε / 6 * L y.1) := by fun_prop
    have a := (av_moment P.po H (n := n) (k := 3) cf (C := 1) fun y => by
      rw [one_mul, ← exp_nat_mul]
      refine exp_le_exp.mpr ?_
      rw [En]; push_cast
      nlinarith [mul_nonneg H.pos.le (sq_nonneg y.2)]).1
    refine (a.const_mul (C ^ 2 * ((n : ℝ) + 1) ^ 6)).congr (.of_forall fun z => ?_)
    have D0 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [hG, Av_eq, co]
    rw [show 2 * 3 = 6 from rfl, div_pow]
    field_simp
  have MG : MemLp G 2 (rh L n) := (memLp_two_iff_integrable_sq cG.aestronglyMeasurable).mpr IG2
  have IG : Integrable G (rh L n) := MG.integrable one_le_two
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Phase (Sp n) → ℝ, Y = fun (K : ℕ) z => Wn L n (S / K) K z / (S / K) ^ 2 := ⟨_, rfl⟩
  have mY : ∀ K, AEStronglyMeasurable (Y K) (rh L n) := fun K => by
    rw [hY]; exact ((Wn_meas P.po _ K).div_const _).aestronglyMeasurable
  have bY : ∀ᶠ K : ℕ in atTop, ∀ z, |Y K z| ≤ G z := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈S⌉₊] with K K0 hK z
    have k0 : (0 : ℝ) < K := by exact_mod_cast K0
    have := hC K K0 ((Nat.le_ceil S).trans (by exact_mod_cast hK)) z
    have t0 : 0 < (S / K) ^ 2 := by positivity
    simp only [hY, hG]
    rw [abs_div, abs_of_pos t0, div_le_iff₀ t0]; exact this
  obtain ⟨Q, hQ⟩ : ∃ Q : Phase (Sp n) → ℝ, Q = fun z => -(Ph L n (flow (Fl l n) S z) - Ph L n z) := ⟨_, rfl⟩
  have pY : ∀ z, Tendsto (fun K => Y K z) atTop (𝓝 (Q z)) := fun z => by rw [hY, hQ]; exact point P h6 hn hS z
  have M1 : Tendsto (fun K => ∫ z, Y K z ∂rh L n) atTop (𝓝 (∫ z, Q z ∂rh L n)) :=
    tendsto_integral_filter_of_dominated_convergence G (.of_forall mY) (bY.mono fun K h => .of_forall h) IG (.of_forall pY)
  have M2 : Tendsto (fun K => ∫ z, Y K z ^ 2 ∂rh L n) atTop (𝓝 (∫ z, Q z ^ 2 ∂rh L n)) :=
    tendsto_integral_filter_of_dominated_convergence (fun z => G z ^ 2) (.of_forall fun K => (mY K).pow 2)
      (bY.mono fun K h => .of_forall fun z => by
        rw [norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h z) 2) IG2 (.of_forall fun z => (pY z).pow 2)
  have mQ : MemLp Q 2 (rh L n) := by
    have := (Ph_mem P.po hn).2
    have f := this.comp_measurePreserving (fl_mp P.po hn (S / √((n : ℝ) + 1)))
    have D0 : √((n : ℝ) + 1) ≠ 0 := by positivity
    have e : Ph L n ∘ fl l n (S / √((n : ℝ) + 1)) = fun z => Ph L n (flow (Fl l n) S z) := by
      funext z; simp only [Function.comp, fl]; rw [mul_div_cancel₀ _ D0]
    rw [e] at f
    rw [hQ]; exact (f.sub this).neg
  have V : Tendsto (fun K => ∫ z, Y K z ^ 2 ∂rh L n - (∫ z, Y K z ∂rh L n) ^ 2) atTop (𝓝 (Var[Q; rh L n])) := by
    have : Var[Q; rh L n] = ∫ z, Q z ^ 2 ∂rh L n - (∫ z, Q z ∂rh L n) ^ 2 := by rw [variance_eq_sub mQ]; rfl
    rw [this]; exact M2.sub (M1.pow 2)
  have eQ : Var[Q; rh L n] = Var[fun z => Ph L n (flow (Fl l n) S z) - Ph L n z; rh L n] := by
    rw [hQ]; exact variance_neg
  rw [← eQ]
  refine V.congr' ?_
  filter_upwards [bY, eventually_gt_atTop 0] with K hK K0
  have k0 : (0 : ℝ) < K := by exact_mod_cast K0
  have t0 : S / (K : ℝ) ≠ 0 := by positivity
  have mK : MemLp (Y K) 2 (rh L n) := MG.mono (mY K) (.of_forall fun z => by
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (G0 z)]; exact hK z)
  have e1 : Var[Y K; rh L n] = ∫ z, Y K z ^ 2 ∂rh L n - (∫ z, Y K z ∂rh L n) ^ 2 := by rw [variance_eq_sub mK]; rfl
  have e2 : Y K = fun z => ((S / K) ^ 2)⁻¹ * Wn L n (S / K) K z := by
    funext z; simp only [hY]; exact div_eq_inv_mul _ _
  rw [← e1, e2, variance_const_mul]
  field_simp

/-- **`res:product-quartic`(i), the variance of the energy error**: at the orbital angle `θ` the limit of `Var W / (D h_⊥⁴)`,
with
`h_⊥ = θ / K` and `h = √D h_⊥`, first as `K → ∞` and then as `D → ∞`, is `2 (Γ(0) - Γ(θ))`. -/
theorem energy_var (P : Pt L l l1 l2) (h6 : ContDiff ℝ 6 L) {X : ℝ → ℝ} (V : Vol L l l1 (p1 l l1) X) {θ : ℝ} (hθ : 0 < θ) :
    ∃ G : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → Tendsto (fun K : ℕ => Var[Wn L n (√((n : ℝ) + 1) * (θ / K)) K; rh L n]
      / (((n : ℝ) + 1) * (θ / K) ^ 4)) atTop
      (𝓝 (G n))) ∧ Tendsto G atTop (𝓝 (2 * (Gam L l l1 X 0 - Gam L l l1 X θ))) := by
  refine ⟨_, fun n hn => ?_, full_limit P V hθ.le⟩
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have s0 : 0 < √((n : ℝ) + 1) := by positivity
  refine ((var_small P h6 hn (mul_pos s0 hθ)).const_mul ((n : ℝ) + 1)).congr fun K => ?_
  have e : √((n : ℝ) + 1) * θ / K = √((n : ℝ) + 1) * (θ / K) := by ring
  have q : √((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt D0.le]
  rw [e, mul_pow, q]
  rcases eq_or_ne (θ / (K : ℝ)) 0 with h | h
  · rw [h]; simp
  · field_simp

end RTS.MeanVar
