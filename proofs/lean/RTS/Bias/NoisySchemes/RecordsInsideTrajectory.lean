import RTS.Bias.NoisySchemes.NoiseShiftSplittings

/-!
# Records inside a trajectory (paper: `prop:noisy-scheme`(iv))

A record is the position after `n` steps with random choices, possibly one more step with a given scheme, and a drift of arc
`r h` with `0 ≤ r ≤ 1`. This covers the positions after every step and the positions of all score evaluations of DKD, KDK and
RDKD. `rev_w`: the ends of such a word can be exchanged (`wb_rev`: the reversed word starts with the drift and then takes the
given step). `mean_w`: its means with the weight `e^{-W}` are means over the velocity and the choices of the averages over
the noise.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixRecord

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord BiasPot BiasErgodic
open BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixGrow NmixMerge NmixLocal NmixNear NmixSum NmixChain NmixMinor NmixLimit NmixMain
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (Gr gr_one nsrc along_one pw along int_cont)
open BiasNoise (Pot covL covL_eq pot_L L_growth L0_growth)

/-! ### Exchange with two different maps -/

section abstract_part

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {pr : Measure X} [IsProbabilityMeasure pr] {ν : Measure Θ}
    [IsProbabilityMeasure ν]
  {F F' : X × Θ → X} {W : X × Θ → ℝ}

theorem two_int (mF : Measurable F) (mF' : Measurable F') (mW : Measurable W)
    (sym : ∀ G : X × X → ℝ≥0∞, Measurable G →
      ∫⁻ p, G (p.1, F p) * ENNReal.ofReal (exp (-W p)) ∂(pr.prod ν) = ∫⁻ p, G (F' p, p.1) ∂(pr.prod ν)) {G : X × X → ℝ}
          (mG : Measurable G) :
    (Integrable (fun p => G (p.1, F p) * exp (-W p)) (pr.prod ν) ↔ Integrable (fun p => G (F' p, p.1)) (pr.prod ν)) ∧
      ∫ p, G (p.1, F p) * exp (-W p) ∂(pr.prod ν) = ∫ p, G (F' p, p.1) ∂(pr.prod ν) := by
  have m1 : Measurable fun p : X × Θ => (p.1, F p) := measurable_fst.prodMk mF
  have m2 : Measurable fun p : X × Θ => (F' p, p.1) := mF'.prodMk measurable_fst
  have md : Measurable fun p : X × Θ => exp (-W p).toNNReal := by fun_prop
  have md' : Measurable fun p : X × Θ => (exp (-W p)).toNNReal := by fun_prop
  have me : Measurable fun p : X × Θ => ENNReal.ofReal (exp (-W p)) := by fun_prop
  have key : ((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)).map (fun p : X × Θ => (p.1, F p)) =
      (pr.prod ν).map fun p : X × Θ => (F' p, p.1) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf m1, lintegral_map hf m2, ← sym f hf]
    have := lintegral_withDensity_eq_lintegral_mul (pr.prod ν) me (hf.comp m1)
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · refine lintegral_congr fun p => ?_
      simp only [Pi.mul_apply, Function.comp]; ring
  have a1 : Integrable G ((pr.prod ν).map fun p : X × Θ => (F' p, p.1)) ↔
      Integrable (fun p => G (F' p, p.1)) (pr.prod ν) := integrable_map_measure mG.aestronglyMeasurable m2.aemeasurable
  have a2 : Integrable G (((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)).map (fun p : X × Θ => (p.1, F p)))
      ↔
      Integrable (fun p => G (p.1, F p)) ((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)) :=
    integrable_map_measure mG.aestronglyMeasurable m1.aemeasurable
  have a3 := integrable_withDensity_iff_integrable_smul (μ := pr.prod ν) md' (g := fun p : X × Θ => G (p.1, F p))
  have e3 : (fun p : X × Θ => (exp (-W p)).toNNReal • G (p.1, F p)) = fun p => G (p.1, F p) * exp (-W p) := by
    funext p
    rw [NNReal.smul_def, Real.coe_toNNReal _ (exp_pos _).le, smul_eq_mul, mul_comm]
  rw [e3] at a3
  refine ⟨by rw [← a3, ← a2, key, a1], ?_⟩
  have b1 : ∫ y, G y ∂((pr.prod ν).map fun p : X × Θ => (F' p, p.1)) = ∫ p, G (F' p, p.1) ∂(pr.prod ν) :=
    integral_map m2.aemeasurable mG.aestronglyMeasurable
  have b2 : ∫ y, G y ∂(((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)).map (fun p : X × Θ => (p.1, F p))) =
      ∫ p, G (p.1, F p) ∂((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)) :=
    integral_map m1.aemeasurable mG.aestronglyMeasurable
  rw [← b1, ← key, b2, integral_withDensity_eq_integral_smul md', e3]

/-- The mean of `f` at the end of `F'` against the function `a` of the start is the mean of `f` against the adjoint of `a`. -/
theorem two_pair (mF : Measurable F) (mF' : Measurable F') (mW : Measurable W)
    (sym : ∀ G : X × X → ℝ≥0∞, Measurable G →
      ∫⁻ p, G (p.1, F p) * ENNReal.ofReal (exp (-W p)) ∂(pr.prod ν) = ∫⁻ p, G (F' p, p.1) ∂(pr.prod ν)) {a f : X → ℝ}
    (ma : Measurable a) (mf : Measurable f) (i : Integrable (fun p : X × Θ => f (F' p) * a p.1) (pr.prod ν)) :
    Integrable (fun x => a x * ∫ θ, f (F' (x, θ)) ∂ν) pr ∧ Integrable (fun y => adj ν F W a y * f y) pr ∧
      ∫ x, a x * ∫ θ, f (F' (x, θ)) ∂ν ∂pr = ∫ y, adj ν F W a y * f y ∂pr := by
  obtain ⟨s1, s2⟩ := two_int mF mF' mW sym (G := fun q => f q.1 * a q.2)
      ((mf.comp measurable_fst).mul (ma.comp measurable_snd))
  have j := s1.mpr i
  have e2 : ∀ z, ∫ θ, f z * a (F (z, θ)) * exp (-W (z, θ)) ∂ν = adj ν F W a z * f z := fun z => by
    simp only [mul_assoc]; rw [integral_const_mul, adj, mul_comm]
  have e3 : ∀ z, ∫ θ, f (F' (z, θ)) * a z ∂ν = a z * ∫ θ, f (F' (z, θ)) ∂ν := fun z => by rw [integral_mul_const, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · have := i.integral_prod_left; simpa only [e3] using this
  · have := j.integral_prod_left; simpa only [e2] using this
  · simp only [← e3]
    rw [← integral_prod _ i, ← s2, integral_prod _ j]
    simp only [e2]

end abstract_part

/-! ### Words that depend on the first choices -/

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E]
  {J : Type} [MeasurableSpace J]

local notation "nn" => (cod E : ℝ)

section defs

/-- The end of the word `W` of the first `n` choices. -/
noncomputable def wE (L : E → ℝ) (σ : ℝ) (W : List J → List Sub) (n : ℕ) (p : E × (Dir E × ((ℕ → J) × (ℕ → E)))) : Phase E :=
  rn L σ (W (ch n p.2.2.1)) p.2.2.2 (p.1, p.2.1)

/-- The position at the end. -/
noncomputable def wP (L : E → ℝ) (σ : ℝ) (W : List J → List Sub) (n : ℕ) (p : E × (Dir E × ((ℕ → J) × (ℕ → E)))) : E :=
    (wE L σ W n p).1

/-- The energy error. -/
noncomputable def wW (L : E → ℝ) (σ : ℝ) (W : List J → List Sub) (n : ℕ) (p : E × (Dir E × ((ℕ → J) × (ℕ → E)))) : ℝ :=
  wn L σ (W (ch n p.2.2.1)) p.2.2.2 (p.1, p.2.1)

end defs

variable {L : E → ℝ} {m b M Γ γ : ℝ} {α : J → ℝ} {T : J → List Sub}

section meas

variable [Finite J] [MeasurableSingletonClass J]

theorem meas_w (h : Tame L m b M Γ γ) (σ : ℝ) (W : List J → List Sub) (n : ℕ) :
    Measurable (wE L σ W n) ∧ Measurable (wP L σ W n) ∧ Measurable (wW L σ W n) := by
  have c : Measurable fun p : E × (Dir E × ((ℕ → J) × (ℕ → E))) => (p.2.2.1, (((p.1, p.2.1) : Phase E), p.2.2.2)) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have g1 : Measurable fun q : (ℕ → J) × (Phase E × (ℕ → E)) => rn L σ (W (ch n q.1)) q.2.2 q.2.1 :=
    meas_ch n (g := fun l (q : Phase E × (ℕ → E)) => rn L σ (W l) q.2 q.1) fun l => (meas_rn h σ _).1
  have g2 : Measurable fun q : (ℕ → J) × (Phase E × (ℕ → E)) => wn L σ (W (ch n q.1)) q.2.2 q.2.1 :=
    meas_ch n (g := fun l (q : Phase E × (ℕ → E)) => wn L σ (W l) q.2 q.1) fun l => (meas_rn h σ _).2
  have e1 := g1.comp c
  have e2 := g2.comp c
  have h1 : Measurable (wE L σ W n) := e1
  have h2 : Measurable (wW L σ W n) := e2
  exact ⟨h1, measurable_fst.comp h1, h2⟩

variable (P : Measure J) [IsProbabilityMeasure P]

/-- **The exchange of the ends** of a word whose reversal is `W'` with the reversed choices. -/
theorem rev_w (h : Tame L m b M Γ γ) (σ : ℝ) {W W' : List J → List Sub} (hW : ∀ l, (W l).reverse = W' l.reverse) (n : ℕ)
    {G : E × E → ℝ≥0∞}
    (mG : Measurable G) : ∫⁻ p, G (p.1, wP L σ W n p) * ENNReal.ofReal (exp (-wW L σ W n p)) ∂((pos L).prod (nu E P)) =
      ∫⁻ p, G (wP L σ W' n p, p.1) ∂((pos L).prod (nu E P)) := by
  haveI := h.prob
  obtain ⟨-, m1, m2⟩ := meas_w h σ W n
  obtain ⟨-, m3, -⟩ := meas_w h σ W' n
  have h1 : Measurable fun p : E × (Dir E × ((ℕ → J) × (ℕ → E))) =>
      G (p.1, wP L σ W n p) * ENNReal.ofReal (exp (-wW L σ W n p)) :=
    (mG.comp (measurable_fst.prodMk m1)).mul m2.neg.exp.ennreal_ofReal
  have h2 : Measurable fun p : E × (Dir E × ((ℕ → J) × (ℕ → E))) => G (wP L σ W' n p, p.1) :=
      mG.comp (m3.prodMk measurable_fst)
  rw [lint_x P h h1, lint_x P h h2]
  have hm : Measurable fun c : ℕ → J => ∫⁻ ω, ∫⁻ z : Phase E,
      G ((rn L σ (W' (ch n c)) ω z).1, z.1) ∂rho L ∂seqL (stdGaussian E) :=
    (meas_ch (Y := Unit) n (g := fun l _ => ∫⁻ ω, ∫⁻ z : Phase E, G ((rn L σ (W' l) ω z).1, z.1) ∂rho L
      ∂seqL (stdGaussian E)) fun l => measurable_const).comp (f := fun c : ℕ → J => (c, ()))
          (measurable_id.prodMk measurable_const)
  refine Eq.trans (lintegral_congr fun c => ?_) ((rv_law (N := P) n).lintegral_comp hm)
  have := rev_word h σ (W (ch n c)) mG
  rw [hW, ch_rev] at this
  exact this

/-- The means with the weight `e^{-W}` as iterated means. -/
theorem mean_w (h : Tame L m b M Γ γ) (σ : ℝ) {W : List J → List Sub} {n : ℕ} {S : ℝ} (S0 : 0 ≤ S)
    (hW : ∀ c : ℕ → J, Ad S (W (ch n c)))
    {f : Phase E → ℝ} (gf : Gr f) (x : E) :
    Integrable (fun θ => f (wE L σ W n (x, θ)) * exp (-wW L σ W n (x, θ))) (nu E P) ∧
      ∫ θ, f (wE L σ W n (x, θ)) * exp (-wW L σ W n (x, θ)) ∂nu E P = ∫ u, ∫ c,
          Ew L σ (W (ch n c)) f (x, u) ∂seqL P ∂unif E := by
  obtain ⟨mf, A, B, A0', B0, hf⟩ := gf
  obtain ⟨A', B', A0, B0', H⟩ := Ew_bd h (S := S) (Sg := |σ|) S0 B0
  obtain ⟨C, hC⟩ : ∃ C, C = A * (A' * exp (B' * ‖x‖)) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have h1 := fun (u : Dir E) c => H σ le_rfl _ (hW c) f mf A hf (x, u)
  have h2 := fun (u : Dir E) c => H σ le_rfl _ (hW c) (fun z => |f z|) mf.abs A (fun z => by rw [abs_abs]; exact hf z) (x, u)
  simp only at h1 h2
  rw [← hC] at h1 h2
  obtain ⟨mE, -, mW⟩ := meas_w h σ W n
  have mF : Measurable fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => f (wE L σ W n (x, θ)) * exp (-wW L σ W n (x, θ)) :=
    (mf.comp (mE.comp measurable_prodMk_left)).mul (mW.comp measurable_prodMk_left).neg.exp
  have i1 : ∀ u c, Integrable (fun ω => f (wE L σ W n (x, (u, (c, ω)))) * exp (-wW L σ W n (x, (u, (c, ω)))))
      (seqL (stdGaussian E)) :=
    fun u c => (h1 u c).1.congr (.of_forall fun ω => mul_comm _ _)
  have b1 : ∀ u c, ∫ ω, |f (wE L σ W n (x, (u, (c, ω)))) * exp (-wW L σ W n (x, (u, (c, ω))))| ∂seqL (stdGaussian E) ≤ C :=
      fun u c => by
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (h2 u c).2)
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [abs_mul, abs_exp]
    exact mul_comm _ _
  have s2 := fun u => prod_int (a := seqL P) (c := seqL (stdGaussian E))
    (F := fun q => f (wE L σ W n (x, (u, q))) * exp (-wW L σ W n (x, (u, q)))) (mF.comp measurable_prodMk_left) C0 (i1 u)
        (b1 u)
  have s3 := prod_int (a := unif E) (c := (seqL P).prod (seqL (stdGaussian E))) mF C0 (fun u => (s2 u).1) (fun u => (s2 u).2)
  refine ⟨s3.1, ?_⟩
  rw [nu, integral_prod _ s3.1]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [integral_prod _ (s2 u).1]
  refine integral_congr_ae (.of_forall fun c => ?_)
  exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)

end meas

/-! ### The words of the records -/

/-- `n` steps, possibly one more step with the scheme `o`, and a drift of arc `s`. -/
noncomputable def wf (α : J → ℝ) (T : J → List Sub) (t s : ℝ) (o : Option J) (l : List J) : List Sub :=
  (wx α T none (l ++ o.toList) none).map (scale t) ++ [.drift s]

/-- The reversed word. -/
noncomputable def wb (α : J → ℝ) (T : J → List Sub) (t s : ℝ) (o : Option J) (l : List J) : List Sub :=
  .drift s :: (wx α T none (o.toList ++ l) none).map (scale t)

omit [MeasurableSpace J] in
theorem wb_rev (hT : ∀ j, (T j).reverse = T j) (t s : ℝ) (o : Option J) (l : List J) :
    (wb α T t s o l).reverse = wf α T t s o l.reverse := by
  have e : o.toList.reverse = o.toList := by cases o <;> rfl
  rw [wb, wf, List.reverse_cons, ← List.map_reverse, wx_rev hT, List.reverse_append, e]

omit [MeasurableSpace J] in
theorem wb_ad (hT : ∀ j, Stp (α j) (T j)) {S t s : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) (o : Option J)
    {l : List J}
    (hl : (l.length + o.toList.length : ℕ) * t ≤ S) : Ad (S + 2) (wb α T t s o l) ∧ Ad (S + 2) (wf α T t s o l) := by
  have a1 := wx_ad hT t0 t1 (c := o.toList ++ l) (S := S) (by rw [List.length_append, add_comm]; exact hl) none none
  have a2 := wx_ad hT t0 t1 (c := l ++ o.toList) (S := S) (by rw [List.length_append]; exact hl) none none
  have e1 : darc [Sub.drift s] = s := by simp [darc, abs_of_nonneg s0]
  have e2 : karc [Sub.drift s] = 0 := by simp [karc]
  constructor
  · refine ⟨?_, ?_, fun m hm => ?_⟩
    · have : darc (wb α T t s o l) = |s| + darc ((wx α T none (o.toList ++ l) none).map (scale t)) := rfl
      rw [this, abs_of_nonneg s0]; linarith [a1.d]
    · have : karc (wb α T t s o l) = karc ((wx α T none (o.toList ++ l) none).map (scale t)) := rfl
      rw [this]; linarith [a1.k]
    · rcases List.mem_cons.mp hm with rfl | hm
      · rw [e2]; exact zero_le_one
      · exact a1.s m hm
  · refine ⟨?_, ?_, fun m hm => ?_⟩
    · rw [wf, darc_append, e1]; linarith [a2.d]
    · rw [wf, karc_append, e2]; linarith [a2.k]
    · rcases List.mem_append.mp hm with hm | hm
      · exact a2.s m hm
      · rw [List.mem_singleton.mp hm, e2]; exact zero_le_one

/-- The choices with a given first member. -/
def ex (o : Option J) (c : ℕ → J) : ℕ → J := match o with
  | none => c
  | some j => cons (j, c)

theorem meas_ex (o : Option J) : Measurable (ex o : (ℕ → J) → ℕ → J) := by
  cases o with
  | none => exact measurable_id
  | some j => exact measurable_cons.comp measurable_prodMk_left

omit [MeasurableSpace J] in
theorem ch_ex (o : Option J) (n : ℕ) (c : ℕ → J) : ch (n + o.toList.length) (ex o c) = o.toList ++ ch n c := by
  cases o with
  | none => simp [ex]
  | some j =>
    change ch (n + 1) (cons (j, c)) = j :: ch n c
    rw [ch, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

omit [MeasurableSpace J] [Nontrivial E] in
/-- The first drift. -/
theorem Ew_first (h : Tame L m b M Γ γ) (σ s : ℝ) {S : ℝ} {l : List Sub} (hl : Ad S (.drift s :: l)) {f : Phase E → ℝ}
    (gf : Gr f) (x : E)
    (u : Dir E) : Ew L σ (.drift s :: l) f (x, u) = exp (L x - L (x + s • (u : E))) * Ew L σ l f (x + s • (u : E), u) := by
  have e4 : ∀ ζ : E, exp (-wm L σ (.drift s) ζ (x, u)) * Ew L σ l f (am L σ (.drift s) ζ (x, u)) =
      exp (L x - L (x + s • (u : E))) * Ew L σ l f (x + s • (u : E), u) := fun ζ => by
    have : am L σ (.drift s) ζ (x, u) = (x + s • (u : E), u) := rfl
    simp only [wm, this, lz, mul_zero, add_zero, neg_sub]
  rw [Ew_cons h σ hl gf]
  simp only [e4]
  rw [integral_const, probReal_univ, one_smul]

end RTS.NmixRecord
