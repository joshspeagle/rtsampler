import RTS.Bias.NoisySchemes.NoisyWordTrajectoryWeight
import RTS.Bias.RadialTargets.ErgodicityRadial

/-!
# The refreshed chain with noisy scores and random steps (paper: `prop:noisy-scheme`, compare `lem:gc-identity`)

The state of the chain is the position. One transition draws a new velocity, a sequence of steps and a sequence of noises.
`rev_x`: the exchange of the two ends of the trajectory multiplies the law by `e^{-W}`. `equi_x`: the kernel commutes with
rotations if the target is radial. `mean_x`: the means with the weight `e^{-W}` are means over the velocity and the choices
of the averages `Ew` over the noise.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixChain

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
open NmixWord NmixMerge NmixSum BiasEqui BiasRadial
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (Gr gr_one)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} [MeasurableSpace J]

/-- The law of the first velocity, of the choices of the steps and of the noises. -/
noncomputable def nu (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E]
    (P : Measure J) [IsProbabilityMeasure P] : Measure (Dir E × ((ℕ → J) × (ℕ → E))) :=
  (unif E).prod ((seqL P).prod (seqL (stdGaussian E)))

section defs

variable (L : E → ℝ) (α : J → ℝ) (T : J → List Sub) (S : ℝ) (K : ℕ) (σ : ℝ)

/-- The end of a trajectory with `K` steps of size `S/K`. -/
noncomputable def xE (p : E × (Dir E × ((ℕ → J) × (ℕ → E)))) : Phase E := rn L σ (xw α T S K p.2.2.1) p.2.2.2 (p.1, p.2.1)

/-- The position at the end. -/
noncomputable def xF (p : E × (Dir E × ((ℕ → J) × (ℕ → E)))) : E := (xE L α T S K σ p).1

/-- The energy error of the trajectory. -/
noncomputable def xW (p : E × (Dir E × ((ℕ → J) × (ℕ → E)))) : ℝ := wn L σ (xw α T S K p.2.2.1) p.2.2.2 (p.1, p.2.1)

/-- **The refreshed chain** with `K` steps of size `S/K` and noisy scores at the noise level `σ`. -/
noncomputable def Xk (P : Measure J) [IsProbabilityMeasure P] : Kernel E E := ker (nu E P) (xF L α T S K σ)

end defs

variable {L : E → ℝ} {m b M Γ γ : ℝ} {α : J → ℝ} {T : J → List Sub}

theorem xw_rev (hT : ∀ j, (T j).reverse = T j) (S : ℝ) (K : ℕ) (c : ℕ → J) : (xw α T S K c).reverse = xw α T S K (rv K c) := by
  rw [xw, ← List.map_reverse, wx_rev hT, ch_rev, xw]

theorem xw_darc (hT : ∀ j, Stp (α j) (T j)) {S : ℝ} (S0 : 0 ≤ S) (K : ℕ) (c : ℕ → J) : darc (xw α T S K c) ≤ S := by
  obtain ⟨p, d, -, -⟩ := wx_arc hT none none (ch K c)
  have t0 : 0 ≤ S / K := by positivity
  rw [xw, darc_pos (NmixNear.pos_scale t0 p)]
  have e : dsum ((wx α T none (ch K c) none).map (scale (S / K))) = S / K * dsum (wx α T none (ch K c) none) := by
    rw [← darc_pos (NmixNear.pos_scale t0 p), ← darc_pos p, darc_scale t0]
  rw [e, d, ch_len]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using S0
  · have : (0 : ℝ) < K := by exact_mod_cast hK
    rw [div_mul_cancel₀ _ this.ne']

theorem path_x (hT : ∀ j, Stp (α j) (T j)) {S : ℝ} (S0 : 0 ≤ S) (K : ℕ) (σ : ℝ) (p : E × (Dir E × ((ℕ → J) × (ℕ → E)))) :
    ‖xF L α T S K σ p‖ ≤ ‖p.1‖ + S := rn_norm (xw_darc hT S0 K p.2.2.1) p.2.2.2 (p.1, p.2.1)

section meas

variable [Finite J] [MeasurableSingletonClass J]

theorem meas_x (h : Tame L m b M Γ γ) (α : J → ℝ) (T : J → List Sub) (S : ℝ) (K : ℕ) (σ : ℝ) :
    Measurable (xE L α T S K σ) ∧ Measurable (xF L α T S K σ) ∧ Measurable (xW L α T S K σ) := by
  have c : Measurable fun p : E × (Dir E × ((ℕ → J) × (ℕ → E))) => (p.2.2.1, (((p.1, p.2.1) : Phase E), p.2.2.2)) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have g1 : Measurable fun q : (ℕ → J) × (Phase E × (ℕ → E)) =>
      rn L σ ((wx α T none (ch K q.1) none).map (scale (S / K))) q.2.2 q.2.1 :=
    meas_ch K (g := fun l (q : Phase E × (ℕ → E)) => rn L σ ((wx α T none l none).map (scale (S / K))) q.2 q.1) fun l =>
        (meas_rn h σ _).1
  have g2 : Measurable fun q : (ℕ → J) × (Phase E × (ℕ → E)) =>
      wn L σ ((wx α T none (ch K q.1) none).map (scale (S / K))) q.2.2 q.2.1 :=
    meas_ch K (g := fun l (q : Phase E × (ℕ → E)) => wn L σ ((wx α T none l none).map (scale (S / K))) q.2 q.1) fun l =>
        (meas_rn h σ _).2
  have e1 := g1.comp c
  have e2 := g2.comp c
  have h1 : Measurable (xE L α T S K σ) := e1
  have h2 : Measurable (xW L α T S K σ) := e2
  exact ⟨h1, measurable_fst.comp h1, h2⟩

variable (P : Measure J) [IsProbabilityMeasure P]

instance nu_prob [Nontrivial E] : IsProbabilityMeasure (nu E P) := by unfold nu; infer_instance

theorem markov_x [Nontrivial E] (h : Tame L m b M Γ γ) (α : J → ℝ) (T : J → List Sub) (S : ℝ) (K : ℕ) (σ : ℝ) :
    IsMarkovKernel (Xk L α T S K σ P) := markov_ker (meas_x h α T S K σ).2.1

omit [Finite J] [MeasurableSingletonClass J] in
/-- The order of integration. -/
theorem lint_x [Nontrivial E] (h : Tame L m b M Γ γ) {F : E × (Dir E × ((ℕ → J) × (ℕ → E))) → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ p, F p ∂((pos L).prod (nu E P)) =
      ∫⁻ c, ∫⁻ ω, ∫⁻ z : Phase E, F (z.1, (z.2, (c, ω))) ∂rho L ∂seqL (stdGaussian E) ∂seqL P := by
  haveI := h.prob
  have m1 : Measurable fun r : (E × Dir E) × ((ℕ → J) × (ℕ → E)) => F (r.1.1, (r.1.2, r.2)) :=
    mF.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have m2 : Measurable fun q : (ℕ → J) × (ℕ → E) => ∫⁻ z : E × Dir E, F (z.1, (z.2, q)) ∂((pos L).prod (unif E)) :=
      m1.lintegral_prod_left'
  rw [nu, lint_assoc _ _ _ mF, rho_eq]
  exact lintegral_prod _ m2.aemeasurable

/-- **The exchange of the ends of a trajectory** with noisy scores and random steps. -/
theorem rev_x [Nontrivial E] (h : Tame L m b M Γ γ) (hT : ∀ j, (T j).reverse = T j) (α : J → ℝ) (S : ℝ) (K : ℕ) (σ : ℝ) :
    Rev (pos L) (nu E P) (xF L α T S K σ) (xW L α T S K σ) := by
  haveI := h.prob
  obtain ⟨-, m1, m2⟩ := meas_x h α T S K σ
  refine ⟨m1, m2, fun G mG => ?_⟩
  have h1 : Measurable fun p : E × (Dir E × ((ℕ → J) × (ℕ → E))) =>
      G (p.1, xF L α T S K σ p) * ENNReal.ofReal (exp (-xW L α T S K σ p)) :=
    (mG.comp (measurable_fst.prodMk m1)).mul m2.neg.exp.ennreal_ofReal
  have h2 : Measurable fun p : E × (Dir E × ((ℕ → J) × (ℕ → E))) => G (xF L α T S K σ p, p.1) :=
      mG.comp (m1.prodMk measurable_fst)
  rw [lint_x P h h1, lint_x P h h2]
  have hm : Measurable fun c : ℕ → J => ∫⁻ ω, ∫⁻ z : Phase E,
      G ((rn L σ (xw α T S K c) ω z).1, z.1) ∂rho L ∂seqL (stdGaussian E) :=
    (meas_ch (Y := Unit) K (g := fun l _ => ∫⁻ ω, ∫⁻ z : Phase E,
        G ((rn L σ ((wx α T none l none).map (scale (S / K))) ω z).1, z.1) ∂rho L
      ∂seqL (stdGaussian E)) fun l => measurable_const).comp (f := fun c : ℕ → J => (c, ()))
          (measurable_id.prodMk measurable_const)
  refine Eq.trans (lintegral_congr fun c => ?_) ((rv_law (N := P) K).lintegral_comp hm)
  have := rev_word h σ (xw α T S K c) mG
  rw [xw_rev hT] at this
  exact this

/-- The kernel commutes with rotations. -/
theorem equi_x [Nontrivial E] (h : Tame L m b M Γ γ) (hs : Rot (scr L)) (α : J → ℝ) (T : J → List Sub) (S : ℝ) (K : ℕ)
    (σ : ℝ) :
    Equi (Xk L α T S K σ P) := fun g x => by
  have mm := (meas_x h α T S K σ).2.1
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mp :
      MeasurePreserving (Prod.map (rotD g : Dir E → Dir E) (Prod.map (id : (ℕ → J) → ℕ → J) fun (ω : ℕ → E) i => g (ω i)))
      (nu E P) (nu E P) :=
    (⟨mr, LargeSquare.unif_rot g⟩ : MeasurePreserving (rotD g) (unif E) (unif E)).prod
        ((MeasurePreserving.id _).prod (noise_rot g))
  have mx : ∀ x : E, Measurable fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => xF L α T S K σ (x, θ) :=
      fun x => mm.comp measurable_prodMk_left
  rw [Xk, ker_apply mm, ker_apply mm, Measure.map_map g.continuous.measurable (mx x)]
  conv_rhs => rw [← mp.map_eq]
  rw [Measure.map_map (mx (g x)) mp.measurable]
  congr 1
  funext θ
  change g (rn L σ (xw α T S K θ.2.1) θ.2.2 (x, θ.1)).1 = (rn L σ (xw α T S K θ.2.1) (fun i => g (θ.2.2 i))
      (rotS g (x, θ.1))).1
  rw [rn_rot g hs]; rfl

/-! ### Means with the weight -/

/-- A nonnegative function with bounded iterated means. -/
theorem prod_int {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {a : Measure X} {c : Measure Y} [IsProbabilityMeasure a]
    [IsProbabilityMeasure c]
    {F : X × Y → ℝ} (mF : Measurable F) {C : ℝ} (C0 : 0 ≤ C) (i : ∀ x, Integrable (fun y => F (x, y)) c)
        (H : ∀ x, ∫ y, |F (x, y)| ∂c ≤ C) :
    Integrable F (a.prod c) ∧ ∫ p, |F p| ∂(a.prod c) ≤ C := by
  have ma : Measurable fun p => |F p| := mF.abs
  obtain ⟨h1, h2⟩ := int_of (μ := a.prod c) ma (fun _ => abs_nonneg _) C0 (by
    rw [lintegral_prod _ ma.ennreal_ofReal.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal |F (x, y)| ∂c ∂a ≤ ∫⁻ _, ENNReal.ofReal C ∂a := lintegral_mono fun x => by
          rw [← ofReal_integral_eq_lintegral_ofReal (i x).abs (.of_forall fun _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (H x)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one])
  exact ⟨(integrable_norm_iff mF.aestronglyMeasurable).mp h1, h2⟩

/-- **The means with the weight** `e^{-W}`, with bounds that are uniform in the noise level and the number of steps. -/
theorem mean_x [Nontrivial E] (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) {S Sg B : ℝ} (S0 : 0 ≤ S) (B0 : 0 ≤ B) :
    ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧ ∀ σ, |σ| ≤ Sg → ∀ K : ℕ, 0 < K → S ≤ K → ∀ f : Phase E → ℝ, Measurable f → ∀ A, 0 ≤ A →
      (∀ z, |f z| ≤ A * exp (B * ‖z.1‖)) → ∀ x : E,
        (∀ u c, |Ew L σ (xw α T S K c) f (x, u)| ≤ A * (A' * exp (B' * ‖x‖))) ∧
        Integrable (fun θ => f (xE L α T S K σ (x, θ)) * exp (-xW L α T S K σ (x, θ))) (nu E P) ∧
        ∫ θ, f (xE L α T S K σ (x, θ)) * exp (-xW L α T S K σ (x, θ)) ∂nu E P =
          ∫ u, ∫ c, Ew L σ (xw α T S K c) f (x, u) ∂seqL P ∂unif E := by
  obtain ⟨A', B', A0, B0', H⟩ := Ew_bd h (S := S + 1) (Sg := Sg) (by linarith) B0
  refine ⟨A', B', A0, B0', fun σ hσ K K0 KS f mf A A0' hf x => ?_⟩
  have ad := fun c => xw_ad (α := α) (T := T) hT K0 S0 KS c
  obtain ⟨C, hC⟩ : ∃ C, C = A * (A' * exp (B' * ‖x‖)) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have h1 := fun (u : Dir E) c => H σ hσ _ (ad c) f mf A hf (x, u)
  have h2 := fun (u : Dir E) c => H σ hσ _ (ad c) (fun z => |f z|) mf.abs A (fun z => by rw [abs_abs]; exact hf z) (x, u)
  simp only at h1 h2
  rw [← hC] at h1 h2 ⊢
  refine ⟨fun u c => (h1 u c).2, ?_⟩
  obtain ⟨mE, -, mW⟩ := meas_x h α T S K σ
  have mF : Measurable fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => f (xE L α T S K σ (x, θ)) * exp (-xW L α T S K σ (x, θ)) :=
    (mf.comp (mE.comp measurable_prodMk_left)).mul (mW.comp measurable_prodMk_left).neg.exp
  -- the noise
  have i1 : ∀ u c, Integrable (fun ω => f (xE L α T S K σ (x, (u, (c, ω)))) * exp (-xW L α T S K σ (x, (u, (c, ω)))))
      (seqL (stdGaussian E)) :=
    fun u c => (h1 u c).1.congr (.of_forall fun ω => mul_comm _ _)
  have b1 : ∀ u c, ∫ ω, |f (xE L α T S K σ (x, (u, (c, ω)))) * exp (-xW L α T S K σ (x, (u, (c, ω))))| ∂seqL
      (stdGaussian E) ≤ C := fun u c => by
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (h2 u c).2)
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [abs_mul, abs_exp]
    exact mul_comm _ _
  -- the choices
  have s2 := fun u => prod_int (a := seqL P) (c := seqL (stdGaussian E))
    (F := fun q => f (xE L α T S K σ (x, (u, q))) * exp (-xW L α T S K σ (x, (u, q)))) (mF.comp measurable_prodMk_left) C0
        (i1 u) (b1 u)
  -- the velocity
  have s3 := prod_int (a := unif E) (c := (seqL P).prod (seqL (stdGaussian E))) mF C0 (fun u => (s2 u).1) (fun u => (s2 u).2)
  refine ⟨s3.1, ?_⟩
  rw [nu, integral_prod _ s3.1]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [integral_prod _ (s2 u).1]
  refine integral_congr_ae (.of_forall fun c => ?_)
  exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)

end meas

end RTS.NmixChain
