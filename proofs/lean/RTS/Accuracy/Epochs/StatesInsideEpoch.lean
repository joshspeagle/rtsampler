import RTS.Accuracy.Epochs.EpochTheorem

/-!
# The states inside an epoch (paper: `thm:epochs`)

`EpoMain.epochs` is about the chain at the ends of the epochs. `records` compares the law of the position after the first `j`
steps of an epoch (`stage`) with the stationary law at the ends. The means of a function `f(x)` differ by `O(h²)`, so the
coefficient of `h` in the bias is the same for the states after every step.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.EpoRec

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances TavgExpand EpoStep EpoWord EpoExp EpoAlg EpoHarris EpoCoeff EpoMean EpoLaw EpoBias EpoMain BiasTerm
open CutSharp (small small_eq)
open NfxBias (One)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {Γ : Set E} {h₀ : ℝ}

section general
variable {k : ℝ → Kernel (E × E) (E × E)} {p₁ p₂ p₃ : (E × E → ℝ) → E × E → ℝ} {θ B : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem tame_int [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : Tame V h₀ k) (mV : Measurable V) {φ : E × E → ℝ}
    (mφ : Measurable φ) (sφ : Slow V φ) (θ0 : 0 < θ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ h₀) {μ : Measure (E × E)}
    (bμ : ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B) : Integrable φ (k h ∘ₘ μ) := by
  obtain ⟨η, A, η0, A0, hA⟩ := T θ θ0
  refine slow_int mφ mV sφ η0 (B := ENNReal.ofReal A * ENNReal.ofReal B)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  rw [Measure.lintegral_bind (k h).aemeasurable (by fun_prop)]
  refine (lintegral_mono (hA h h0 h1)).trans ?_
  simp only [ENNReal.ofReal_mul A0]
  rw [lintegral_const_mul _ (by fun_prop)]
  gcongr

/-- **The change of a mean** by a kernel with an expansion. -/
theorem change [∀ h, IsMarkovKernel (k h)] (X : Expands V Γ h₀ k p₁ p₂ p₃) (hh : h₀ ≤ 1) (mV : Measurable V) {φ : E × E → ℝ} (hφ : Test V Γ φ) (θ0 : 0 < θ)
    (B0 : 0 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B → Integrable φ (k h ∘ₘ μ) ∧
        |∫ z, φ z ∂(k h ∘ₘ μ) - ∫ z, φ z ∂μ - h * ∫ z, p₁ φ z ∂μ| ≤ C * h ^ 2 := by
  obtain ⟨A, A0, hA⟩ := ex2 X hh hφ θ θ0
  refine ⟨A * B, by positivity, fun h h0 h1 μ hμ bμ => ?_⟩
  have ic := tame_int X.tame mV hφ.1.1.continuous.measurable hφ.1.slow' θ0 h0 h1 bμ
  obtain ⟨ia, ea⟩ := comp_int ic
  obtain ⟨iW, lW⟩ := mean_bd (by fun_prop) (fun z => (exp_pos (θ * V z)).le) B0 bμ
  have m := mean_le (f := fun z => act (k h) φ z - φ z - h * p₁ φ z) (by positivity : 0 ≤ A * h ^ 2) iW lW (hA h h0 h1)
  have i1 : Integrable φ μ := slow_int hφ.1.1.continuous.measurable mV hφ.1.slow' θ0 ENNReal.ofReal_ne_top bμ
  have t1 := X.test₁ φ hφ
  have i2 : Integrable (p₁ φ) μ := slow_int t1.1.1.continuous.measurable mV t1.1.slow' θ0 ENNReal.ofReal_ne_top bμ
  have ia' : Integrable (act (k h) φ) μ := ia
  have ea' : ∫ z, φ z ∂(k h ∘ₘ μ) = ∫ z, act (k h) φ z ∂μ := ea
  have i3 : Integrable (fun z => act (k h) φ z - φ z) μ := ia'.sub i1
  rw [integral_sub i3 (i2.const_mul h), integral_sub ia' i1, integral_const_mul] at m
  refine ⟨ic, ?_⟩
  rw [ea']
  exact m.trans (le_of_eq (by ring))

end general

/-- Half a refresh does not change the law of the position. -/
theorem swap_mean {γ h : ℝ} {f : E → ℝ} (mf : Measurable f) (pf : ∀ g ∈ Γ, ∀ x, f (x + g) = f x) {μ μ' : Measure (E × E)}
    (i2 : Integrable (fun z : E × E => f z.1) μ')
    (eq : ∀ g : E × E → ℝ≥0∞, Measurable g → InvE Γ g → ∫⁻ z, ∫⁻ y, g y ∂refresh E (γ / 2) h z ∂μ' = ∫⁻ z, g z ∂μ) :
    Integrable (fun z : E × E => f z.1) μ ∧ ∫ z, f z.1 ∂μ = ∫ z, f z.1 ∂μ' := by
  have pos : ∀ F : E → ℝ≥0∞, Measurable F → (∀ g ∈ Γ, ∀ x, F (x + g) = F x) → ∫⁻ z : E × E, F z.1 ∂μ = ∫⁻ z, F z.1 ∂μ' :=
    fun F mF pF => by
      rw [← eq (fun z => F z.1) (by fun_prop) fun g hg z => by simp only [Prod.fst_add, pF g hg]]
      refine lintegral_congr fun z => ?_
      rw [lint_O (γ / 2) h (by fun_prop)]
      simp [mv]
  have i1 : Integrable (fun z : E × E => f z.1) μ := ⟨(mf.comp measurable_fst).aestronglyMeasurable, by
    have := i2.2
    rw [hasFiniteIntegral_iff_enorm] at this ⊢
    rwa [pos (fun x => ‖f x‖ₑ) (by fun_prop) fun g hg x => by simp only [pf g hg x]]⟩
  refine ⟨i1, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i2,
    pos (fun x => ENNReal.ofReal (f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x],
    pos (fun x => ENNReal.ofReal (-f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x]]

variable {β Ω : Type*} [Fintype β] [MeasurableSpace β] [Fintype Ω] {n : β → E → E} {Sh : β → E → E →L[ℝ] E}
  {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {R γ : ℝ} {s : E → E} {p : Ω → ℝ} {w : Ω → List β} {m : ℕ}

/-- **The law of the state after the first `j` steps** of an epoch that starts from the law `μ`. -/
noncomputable def stage (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) (p : Ω → ℝ) (w : Ω → List β) (h : ℝ)
    (j : ℕ) (μ : Measure (E × E)) : Measure (E × E) := epoch s n Kh γ p (fun i => (w i).take j) h ∘ₘ μ

variable [MeasurableSingletonClass β]

theorem stage_eq (hγ : 0 < γ) {h : ℝ} (hh : 0 < h) (N : Reg V Γ s n Sh Kh h₀ R)
    (pK : ∀ b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) {μ μ' : Measure (E × E)}
    (eq : ∀ g : E × E → ℝ≥0∞, Measurable g → InvE Γ g → ∫⁻ z, ∫⁻ y, g y ∂refresh E (γ / 2) h z ∂μ' = ∫⁻ z, g z ∂μ) (j : ℕ)
    (g : E × E → ℝ≥0∞) (mg : Measurable g) (ig : InvE Γ g) :
    ∫⁻ z, ∫⁻ y, g y ∂refresh E (γ / 2) h z ∂(epochQ s n Kh γ p (fun i => (w i).take j) h ∘ₘ μ') =
      ∫⁻ z, g z ∂stage s n Kh γ p w h j μ := by
  have kP : Keep Γ (epoch s n Kh γ p (fun i => (w i).take j) h) :=
    Keep.mix fun i => Keep.word (fun b f mf hf => inv_Pb N pK b mf hf) _
  have e : epoch s n Kh γ p (fun i => (w i).take j) h ∘ₖ refresh E (γ / 2) h =
      refresh E (γ / 2) h ∘ₖ epochQ s n Kh γ p (fun i => (w i).take j) h := by
    rw [epoch, epochQ, comp_mx, mx_comp]
    congr 1; funext i; exact wk_swap (fun b => swap hγ hh b) _
  rw [stage, Measure.lintegral_bind (Kernel.aemeasurable _) mg.aemeasurable, ← eq _ mg.lintegral_kernel (kP g mg ig),
    Measure.lintegral_bind (Kernel.aemeasurable _) mg.lintegral_kernel.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [← Kernel.lintegral_comp _ _ _ mg, ← Kernel.lintegral_comp _ _ _ mg, e]

/-- The first-order coefficient of a part of an epoch on functions of the position. -/
theorem first_pos {Cv : ℝ} (Q : Quad V Cv) (H : Reg V Γ s n Sh Kh h₀ R) (hp : Wt p) (hm : ∀ i, (w i).length = m) {j : ℕ}
    (hj : j ≤ m) {f : E → ℝ} (t : Test V Γ fun z : E × E => f z.1) :
    (EF s n Sh γ p fun i => (w i).take j).1 (fun z => f z.1) = fun z => (j : ℝ) * gen s γ (fun z => f z.1) z := by
  funext z
  have e : ∀ i, (wF (TF s n Sh γ) ((w i).take j)).1 (fun z => f z.1) z = (j : ℝ) * gen s γ (fun z => f z.1) z := fun i => by
    have a := congrFun ((rep_word (γ := γ) Q H ((w i).take j)).1 ⟨_, t⟩) z
    change (wF (TF s n Sh γ) ((w i).take j)).1 (fun z => f z.1) z = _ at a
    rw [a, wt_one (Tb_one Q H), List.length_take, hm, min_eq_left hj, Dop_sum (fld_nf Q.nonneg H), rep_L0 Q H γ ⟨_, t⟩]
    change (j : ℝ) • ((L0 Q H γ) ⟨_, t⟩).1 z +
      fderiv ℝ (fun z : E × E => f z.1) z (((w i).take j).map fun b => nf n b z).sum = _
    rw [sum_nf, fderiv_froz t.1.1 fun c => by simp, add_zero]; rfl
  change ∑ i, p i * (wF (TF s n Sh γ) ((w i).take j)).1 (fun z => f z.1) z = _
  simp only [e]
  rw [← sum_mul, hp.one, one_mul]

variable {r : E → E} {μ₀ : Measure E} {U : E → ℝ} {g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {a κ K L C : ℝ}

theorem recordsS (T : Space Γ r μ₀ U s g W S γ a κ K L C) (B : Bat Γ n Sh Kh M h₀ R) (hp : Wt p) (m0 : 0 < m)
    (hm : ∀ i, (w i).length = m) (zero : ∀ x, ∑ i, p i • nS n (w i) x = 0) :
    ∃ h₁, 0 < h₁ ∧ ∀ f : E → ℝ, Test (Vq a W) Γ (fun z : E × E => f z.1) → ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ →
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (epoch s n (small h₀ Kh) γ p w h) μ → ∀ j ≤ m,
        Integrable (fun z => f z.1) (stage s n (small h₀ Kh) γ p w h j μ) ∧
        |∫ z, f z.1 ∂stage s n (small h₀ Kh) γ p w h j μ - ∫ z, f z.1 ∂μ| ≤ D * h ^ 2 := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := reg T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  have h1' : min h₀ 1 ≤ 1 := min_le_right _ _
  have hw : ∀ i, w i ≠ [] := fun i h => by have := hm i; rw [h] at this; simp at this; omega
  obtain ⟨h₁, θ, A, h10, h11, θ0, A0, F⟩ := law T.conf N hh h1' Li hl B.small_pK T.pV T.recur T.red hp hw
  have Q := quad_of_sys Y
  have mV := Q.cont.measurable
  have X : ∀ j, Ex (Vq a W) Γ (min h₀ 1) (epochQ s n (small h₀ Kh) γ p fun i => (w i).take j)
      (EF s n Sh γ p fun i => (w i).take j) := fun j => mix_expands hp Q.nonneg mV fun i =>
    word_expands h1' Q.nonneg mV (fun h b => Qb_markov (γ := γ) N h b) (fun b => step_expands Q Y.fric h1' N b) _
  refine ⟨h₁, h10, fun f hf => ?_⟩
  have mk : ∀ j h, IsMarkovKernel (epochQ s n (small h₀ Kh) γ p (fun i => (w i).take j) h) := fun j h => epochQ_markov N hp h
  choose D D0 hD using fun j => change (X j) h1' mV hf θ0 A0
  have mf : Measurable f := hf.1.1.continuous.measurable.comp (measurable_prodMk_right (y := (0 : E)))
  have pf : ∀ g ∈ Γ, ∀ x, f (x + g) = f x := fun g hg x => by simpa using hf.2 g hg (x, 0)
  refine ⟨∑ j ∈ range (m + 1), D j + D m, by have := sum_nonneg fun j (_ : j ∈ range (m + 1)) => D0 j; linarith [D0 m],
    fun h h0 hh1 μ hμ sμ j hj => ?_⟩
  obtain ⟨μ', hμ', sμ', bμ, bμ', eq⟩ := (F h h0 hh1).2 μ hμ sμ
  obtain ⟨i1, e1⟩ := same_mean mV hf θ0 bμ bμ' eq
  obtain ⟨ij, dj⟩ := hD j h h0 (hh1.trans h11) μ' hμ' bμ'
  obtain ⟨im, dm⟩ := hD m h h0 (hh1.trans h11) μ' hμ' bμ'
  obtain ⟨is, es⟩ := swap_mean mf pf ij (stage_eq Y.fric h0 N (B.small_pK h) eq j)
  refine ⟨is, ?_⟩
  -- the generator has a small mean, since the full epoch keeps the law
  have tk : (fun i => (w i).take m) = w := funext fun i => List.take_of_length_le (hm i).le
  rw [first_pos Q N hp hm hj hf, integral_const_mul] at dj
  rw [first_pos Q N hp hm le_rfl hf, integral_const_mul] at dm
  have st : ∫ z : E × E, f z.1 ∂(epochQ s n (small h₀ Kh) γ p (fun i => (w i).take m) h ∘ₘ μ') = ∫ z, f z.1 ∂μ' := by
    have mk : IsMarkovKernel (epochQ s n (small h₀ Kh) γ p w h) := epochQ_markov N hp h
    have i0 : Integrable (fun z : E × E => f z.1) μ' := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
      ENNReal.ofReal_ne_top bμ'
    rw [tk] at im ⊢
    exact (comp_int im).2.trans (stat_integral sμ' (mf.comp measurable_fst) hf.2 i0).2
  rw [st, sub_self, zero_sub, abs_neg] at dm
  obtain ⟨G, hG⟩ : ∃ G, G = ∫ z, gen s γ (fun z : E × E => f z.1) z ∂μ' := ⟨_, rfl⟩
  rw [← hG] at dj dm
  have q1 : |h * (j * G)| ≤ D m * h ^ 2 := by
    refine le_trans ?_ dm
    rw [abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    gcongr
  have q2 : D j ≤ ∑ j ∈ range (m + 1), D j := single_le_sum (f := D) (fun j _ => D0 j) (mem_range.mpr (by omega))
  rw [es, e1]
  have q3 := abs_add_le (∫ z : E × E, f z.1 ∂(epochQ s n (small h₀ Kh) γ p (fun i => (w i).take j) h ∘ₘ μ') - ∫ z, f z.1 ∂μ' -
    h * (j * G)) (h * (j * G))
  rw [sub_add_cancel] at q3
  calc _ ≤ D j * h ^ 2 + D m * h ^ 2 := q3.trans (add_le_add dj q1)
    _ ≤ _ := by rw [← add_mul]; gcongr

/-- **The states inside an epoch.** The mean of `f(x)` after any number `j ≤ m` of steps of an epoch differs by at most `D h²` from
the mean under the stationary law at the ends of the epochs. -/
theorem records {N : E × E → ℝ} {pr : Measure E} (G : Target N Γ pr s γ) (B : Bat Γ n Sh Kh M h₀ R) (hp : Wt p) (m0 : 0 < m)
    (hm : ∀ i, (w i).length = m) (zero : ∀ x, ∑ i, p i • nS n (w i) x = 0) :
    ∃ h₁, 0 < h₁ ∧ ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) → ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ →
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (epoch s n Kh γ p w h) μ → ∀ j ≤ m,
        Integrable (fun z => f z.1) (stage s n Kh γ p w h j μ) ∧
        |∫ z, f z.1 ∂stage s n Kh γ p w h j μ - ∫ z, f z.1 ∂μ| ≤ D * h ^ 2 := by
  obtain ⟨r, μ₀, U, ⟨g, W, S, a, κ, K, L, C, c, T, hc, q1, q2⟩, rfl⟩ := G
  obtain ⟨h₁, h10, F⟩ := recordsS T B hp m0 hm zero
  have e : ∀ (u : Ω → List β) h, 0 < h → h ≤ min h₁ h₀ → epoch s n (small h₀ Kh) γ p u h = epoch s n Kh γ p u h :=
    fun u h k1 k2 => by
      have : kF s n (small h₀ Kh) h = kF s n Kh h := by unfold kF; rw [small_eq k1 (k2.trans (min_le_right _ _))]
      unfold epoch Pk kK; rw [this]
  refine ⟨min h₁ h₀, lt_min h10 B.h0, fun f hf => ?_⟩
  obtain ⟨D, D0, hD⟩ := F f (test_swap hc q2 hf)
  refine ⟨D, D0, fun h k1 k2 μ hμ sμ j hj => ?_⟩
  have := hD h k1 (k2.trans (min_le_left _ _)) μ hμ (by rwa [e _ h k1 k2]) j hj
  simpa only [stage, e _ h k1 k2] using this

end RTS.EpoRec
