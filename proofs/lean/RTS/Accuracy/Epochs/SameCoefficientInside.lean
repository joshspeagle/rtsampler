import RTS.Accuracy.Epochs.StatesInsideEpoch
import RTS.Accuracy.Epochs.RandomOrderBias

/-!
# The same coefficient of `h²` after every step of an epoch (paper: `thm:s-epochs`)

`EpoRec.records` says that the mean of a function `f(x)` after the first `j` steps of an epoch differs from its mean at the ends of the epochs
by `O(h²)`. This is the order of the bias itself. If every batch has error zero in the mean over the random order, `records_third` shows that
the difference is `O(h³)`. So the coefficient of `h²` is the same after every step, and for averages along a run.

**The reason.** The first two coefficients of `j` steps are `j L` and `j² L²/2` on functions of the position, where `L` is the generator
(`second_pos`). The mean of `L² f` under the stationary distribution is `O(h)`. The full epoch keeps the stationary distribution, so the
mean of `m h L f` is `O(h³)`, and that of `j h L f` too.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoSame

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances TavgExpand EpoStep EpoWord EpoExp EpoAlg EpoHarris EpoCoeff EpoMean EpoLaw EpoBias EpoMain BiasTerm EpoRec EpoRand
  EpoCoef
open CutSharp (small small_eq)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {Γ : Set E} {h₀ : ℝ}

section general
variable {k : ℝ → Kernel (E × E) (E × E)} {p₁ p₂ p₃ : (E × E → ℝ) → E × E → ℝ} {θ B : ℝ}

/-- **The change of a mean** by a kernel with an expansion, to second order. -/
theorem change₂ [∀ h, IsMarkovKernel (k h)] (X : Expands V Γ h₀ k p₁ p₂ p₃) (hh : h₀ ≤ 1) (mV : Measurable V) {φ : E × E → ℝ} (hφ : Test V Γ φ)
    (θ0 : 0 < θ) (B0 : 0 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B → Integrable φ (k h ∘ₘ μ) ∧
        |∫ z, φ z ∂(k h ∘ₘ μ) - ∫ z, φ z ∂μ - h * ∫ z, p₁ φ z ∂μ - h ^ 2 * ∫ z, p₂ φ z ∂μ| ≤ C * h ^ 3 := by
  have third : BO V h₀ 3 fun h z => act (k h) φ z - φ z - h * p₁ φ z - h ^ 2 * p₂ φ z := by
    have r : BO V h₀ 4 _ := X.rem φ hφ
    have r3 : BO V h₀ (3 + 0) _ := (BO.slow (h₀ := h₀) (X.test₃ φ hφ).1.slow').pow 3
    exact ((r.le (by norm_num) hh).add r3).congr fun h h0 h1 z => by ring
  obtain ⟨A, A0, hA⟩ := third θ θ0
  refine ⟨A * B, by positivity, fun h h0 h1 μ hμ bμ => ?_⟩
  have ic := tame_int X.tame mV hφ.1.1.continuous.measurable hφ.1.slow' θ0 h0 h1 bμ
  obtain ⟨ia, ea⟩ := comp_int ic
  obtain ⟨iW, lW⟩ := mean_bd (by fun_prop) (fun z => (exp_pos (θ * V z)).le) B0 bμ
  have m := mean_le (f := fun z => act (k h) φ z - φ z - h * p₁ φ z - h ^ 2 * p₂ φ z) (by positivity : 0 ≤ A * h ^ 3) iW lW (hA h h0 h1)
  have int : ∀ {ψ}, Test V Γ ψ → Integrable ψ μ := fun t => slow_int t.1.1.continuous.measurable mV t.1.slow' θ0 ENNReal.ofReal_ne_top bμ
  have ia' : Integrable (act (k h) φ) μ := ia
  have ea' : ∫ z, φ z ∂(k h ∘ₘ μ) = ∫ z, act (k h) φ z ∂μ := ea
  have i1 := (int (X.test₁ φ hφ)).const_mul h
  have i3 : Integrable (fun z => act (k h) φ z - φ z) μ := ia'.sub (int hφ)
  have i4 : Integrable (fun z => act (k h) φ z - φ z - h * p₁ φ z) μ := i3.sub i1
  rw [integral_sub i4 ((int (X.test₂ φ hφ)).const_mul (h ^ 2)), integral_sub i3 i1, integral_sub ia' (int hφ), integral_const_mul,
    integral_const_mul] at m
  refine ⟨ic, ?_⟩
  rw [ea']
  exact m.trans (le_of_eq (by ring))

end general

variable {β Ω : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype Ω] {s : E → E} {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {R γ : ℝ} {p : Ω → ℝ} {m : ℕ} {v : Ω → Fin m → β} {M : ℕ → ℝ}

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype Ω] in
theorem take_word (v : Fin m → β) {j : ℕ} (hj : j ≤ m) : (List.ofFn v).take j = List.ofFn fun i : Fin j => v (Fin.castLE hj i) := by
  refine List.ext_getElem (by simp [hj]) fun i _ _ => by simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The second coefficient of the first `j` steps** on functions of the position is `j² L² / 2`. -/
theorem second_pos {Cv : ℝ} (Q : Quad V Cv) (H : Reg V Γ s n Sh Kh h₀ R) (hp : Wt p) (one : ∀ i x, ∑ ω, p ω • n (v ω i) x = 0) {j : ℕ}
    (hj : j ≤ m) {f : E → ℝ} (t : Test V Γ fun z : E × E => f z.1) :
    (EF s n Sh γ p fun ω => (List.ofFn (v ω)).take j).2.1 (fun z => f z.1) =
      fun z => (j : ℝ) ^ 2 / 2 * gen s γ (gen s γ fun z => f z.1) z := by
  let φ : TS Q.nonneg Γ := ⟨_, t⟩
  let N : β → Module.End ℝ (TS Q.nonneg Γ) := fun b => Dop (fld_nf Q.nonneg H b)
  let C : β → Module.End ℝ (TS Q.nonneg Γ) := fun b => Dop (H.kb Q b)
  have z1 : ∀ i : Fin j, ∑ ω, p ω • N (v ω (Fin.castLE hj i)) = 0 := fun i => ext_TS fun ψ z => by
    rw [sum_TS]
    have l : ∀ ω, p ω • (N (v ω (Fin.castLE hj i)) ψ).1 z =
        ((fderiv ℝ ψ.1 z).comp (ContinuousLinearMap.inr ℝ E E)) (p ω • n (v ω (Fin.castLE hj i)) z.1) := fun ω => by rw [map_smul]; rfl
    simp only [l]
    rw [← _root_.map_sum, one, map_zero]; rfl
  have zero : ∑ ω, p ω • ((List.ofFn fun i : Fin j => v ω (Fin.castLE hj i)).map N).sum = 0 := by
    simp only [List.map_ofFn, List.sum_ofFn, smul_sum]
    rw [Finset.sum_comm]
    exact sum_eq_zero fun i _ => z1 i
  have vel : ∀ (z : E × E) (c : E), fderiv ℝ (fun z : E × E => f z.1) z (0, c) = 0 := fun z c => fderiv_froz t.1.1 fun c => by simp
  have Nz : ∀ b, N b φ = 0 := fun b => Subtype.ext (funext fun z => vel z _)
  have Cz : ∀ b, C b φ = 0 := fun b => Subtype.ext (funext fun z => vel z _)
  have sz : ∀ (T : β → Module.End ℝ (TS Q.nonneg Γ)), (∀ b, T b φ = 0) → ∀ l : List β, (l.map T).sum φ = 0 := fun T hT l => by
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, List.sum_cons, LinearMap.add_apply, hT, ih, add_zero]
  have k := mean_two (T := Tb Q H γ) (L := L0 Q H γ) (N := N) (C := C) hp.one (w := fun ω => List.ofFn fun i : Fin j => v ω (Fin.castLE hj i))
    (fun _ => List.length_ofFn) (Tb_one Q H) (fun b => Tb_two Q H b) (nf_comm Q.nonneg H) zero
  rw [mean_lag (p := p) (v := fun ω (i : Fin j) => v ω (Fin.castLE hj i)) z1, mul_zero, zero_mul, sub_self, smul_zero, add_zero] at k
  simp only [take_word _ hj]
  rw [show (fun z : E × E => f z.1) = φ.1 from rfl, rep_two Q H φ, k, LinearMap.add_apply, LinearMap.sum_apply,
    sum_eq_zero fun ω _ => ?_, add_zero, rep_L0 Q H γ φ, rep_L0 Q H γ (L0 Q H γ φ)]
  · rfl
  · rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, sz N Nz, sz C Cz, map_zero, smul_zero,
      add_zero, smul_zero]

variable {r : E → E} {μ₀ : Measure E} {U : E → ℝ} {g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {a κ K L C : ℝ}

theorem thirdS (T : Space Γ r μ₀ U s g W S γ a κ K L C) (B : Bat Γ n Sh Kh M h₀ R) (hp : Wt p) (m0 : 0 < m)
    (one : ∀ i x, ∑ ω, p ω • n (v ω i) x = 0) :
    ∃ h₁, 0 < h₁ ∧ ∀ f : E → ℝ, Test (Vq a W) Γ (fun z : E × E => f z.1) → ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ →
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (epoch s n (small h₀ Kh) γ p (fun ω => List.ofFn (v ω)) h) μ → ∀ j ≤ m,
        Integrable (fun z => f z.1) (stage s n (small h₀ Kh) γ p (fun ω => List.ofFn (v ω)) h j μ) ∧
        |∫ z, f z.1 ∂stage s n (small h₀ Kh) γ p (fun ω => List.ofFn (v ω)) h j μ - ∫ z, f z.1 ∂μ| ≤ D * h ^ 3 := by
  obtain ⟨w, hw'⟩ : ∃ w : Ω → List β, w = fun ω => List.ofFn (v ω) := ⟨_, rfl⟩
  have hm : ∀ i, (w i).length = m := fun i => by rw [hw']; exact List.length_ofFn
  have zero : ∀ x, ∑ i, p i • nS n (w i) x = 0 := fun x => by
    simp only [hw', nS, List.map_ofFn, List.sum_ofFn, smul_sum]
    rw [Finset.sum_comm]
    exact sum_eq_zero fun i _ => one i x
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
  rw [← hw']
  refine ⟨h₁, h10, fun f hf => ?_⟩
  have mk : ∀ j h, IsMarkovKernel (epochQ s n (small h₀ Kh) γ p (fun i => (w i).take j) h) := fun j h => epochQ_markov N hp h
  choose D D0 hD using fun j => change₂ (X j) h1' mV hf θ0 A0
  have mf : Measurable f := hf.1.1.continuous.measurable.comp (measurable_prodMk_right (y := (0 : E)))
  have pf : ∀ g ∈ Γ, ∀ x, f (x + g) = f x := fun g hg x => by simpa using hf.2 g hg (x, 0)
  -- the generator applied to `f`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = gen s γ fun z : E × E => f z.1 := ⟨_, rfl⟩
  have tφ : Test (Vq a W) Γ φ := by
    rw [hφ, show (fun z : E × E => f z.1) = (⟨_, hf⟩ : TS Q.nonneg Γ).1 from rfl, rep_L0 Q N γ]; exact (L0 Q N γ _).2
  obtain ⟨D', D'0, hD'⟩ := change (X m) h1' mV tφ θ0 A0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have tk : (fun i => (w i).take m) = w := funext fun i => List.take_of_length_le (hm i).le
  refine ⟨∑ j ∈ range (m + 1), D j + D m + m * D' * m, by
    have := sum_nonneg fun j (_ : j ∈ range (m + 1)) => D0 j
    have := D0 m
    positivity, fun h h0 hh1 μ hμ sμ j hj => ?_⟩
  obtain ⟨μ', hμ', sμ', bμ, bμ', eq⟩ := (F h h0 hh1).2 μ hμ sμ
  obtain ⟨i1, e1⟩ := same_mean mV hf θ0 bμ bμ' eq
  obtain ⟨ij, dj⟩ := hD j h h0 (hh1.trans h11) μ' hμ' bμ'
  obtain ⟨im, dm⟩ := hD m h h0 (hh1.trans h11) μ' hμ' bμ'
  obtain ⟨im', dm'⟩ := hD' h h0 (hh1.trans h11) μ' hμ' bμ'
  obtain ⟨is, es⟩ := swap_mean mf pf ij (stage_eq Y.fric h0 N (B.small_pK h) eq j)
  refine ⟨is, ?_⟩
  have st : ∀ {ψ : E × E → ℝ}, Test (Vq a W) Γ ψ → Integrable ψ (epochQ s n (small h₀ Kh) γ p (fun i => (w i).take m) h ∘ₘ μ') →
      ∫ z, ψ z ∂(epochQ s n (small h₀ Kh) γ p (fun i => (w i).take m) h ∘ₘ μ') = ∫ z, ψ z ∂μ' := fun {ψ} tψ iψ => by
    have mk : IsMarkovKernel (epochQ s n (small h₀ Kh) γ p w h) := epochQ_markov N hp h
    have mψ : Measurable ψ := tψ.1.1.continuous.measurable
    have i0 : Integrable ψ μ' := slow_int mψ mV tψ.1.slow' θ0 ENNReal.ofReal_ne_top bμ'
    rw [tk] at iψ ⊢
    exact (comp_int iψ).2.trans (stat_integral sμ' mψ tψ.2 i0).2
  have two : ∀ {i : ℕ}, i ≤ m → (EF s n Sh γ p fun ω => (w ω).take i).2.1 (fun z => f z.1) = fun z => (i : ℝ) ^ 2 / 2 * gen s γ φ z :=
    fun {i} hi => by rw [hw', hφ]; exact second_pos Q N hp one hi hf
  rw [first_pos Q N hp hm hj hf, two hj, integral_const_mul, integral_const_mul] at dj
  rw [first_pos Q N hp hm le_rfl hf, two le_rfl, integral_const_mul, integral_const_mul, st hf im] at dm
  rw [tk, first_coef Q N hp hm zero tφ, integral_const_mul] at dm'
  rw [tk] at im'
  have s' := st tφ (by rw [tk]; exact im')
  rw [tk] at s'
  rw [s', sub_self, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by linarith : (0 : ℝ) < m)] at dm'
  rw [es, e1]
  rw [← hφ] at dj dm
  generalize ∫ z, gen s γ φ z ∂μ' = K₂ at dj dm dm'
  generalize ∫ z, φ z ∂μ' = G at dj dm
  generalize ∫ z : E × E, f z.1 ∂(epochQ s n (small h₀ Kh) γ p (fun i => (w i).take j) h ∘ₘ μ') = x at dj ⊢
  generalize ∫ z : E × E, f z.1 ∂μ' = y at dj dm ⊢
  -- `K₂` is of order `h`, and `h m G + h² m² K₂ / 2` of order `h³`
  have q0 : |K₂| ≤ D' * h := by
    have e : h * (m * |K₂|) ≤ h * (D' * h) := by linarith [dm']
    have := le_of_mul_le_mul_left e h0
    exact (le_mul_of_one_le_left (abs_nonneg _) m1).trans this
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have jm : (j : ℝ) ≤ m := by exact_mod_cast hj
  have q1 : |h * (m * G) + h ^ 2 * (m ^ 2 / 2 * K₂)| ≤ D m * h ^ 3 := by
    rw [← abs_neg]; refine (le_of_eq (congrArg _ ?_)).trans dm; ring
  have q2 : D j ≤ ∑ j ∈ range (m + 1), D j := single_le_sum (f := D) (fun j _ => D0 j) (mem_range.mpr (by omega))
  have q3 : |(j : ℝ) / m * (h * (m * G) + h ^ 2 * (m ^ 2 / 2 * K₂))| ≤ D m * h ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by linarith)).mpr jm)).trans q1
  have q4 : |h ^ 2 * (j * (m - j) / 2 * K₂)| ≤ m * D' * h ^ 3 * m := by
    have c : (0 : ℝ) ≤ j * (m - j) / 2 := by have := mul_nonneg j0 (sub_nonneg.mpr jm); positivity
    have c' : (j : ℝ) * (m - j) / 2 ≤ m * m := by nlinarith
    rw [abs_mul, abs_mul, abs_of_nonneg c, abs_of_pos (pow_pos h0 2)]
    calc _ ≤ h ^ 2 * (m * m * (D' * h)) := by gcongr
      _ = _ := by ring
  have e : x - y = (x - y - h * (j * G) - h ^ 2 * (j ^ 2 / 2 * K₂)) + j / m * (h * (m * G) + h ^ 2 * (m ^ 2 / 2 * K₂)) -
      h ^ 2 * (j * (m - j) / 2 * K₂) := by field_simp; ring
  rw [e]
  have t1 := abs_sub (x - y - h * (j * G) - h ^ 2 * (j ^ 2 / 2 * K₂) + j / m * (h * (m * G) + h ^ 2 * (m ^ 2 / 2 * K₂)))
    (h ^ 2 * (j * (m - j) / 2 * K₂))
  have t2 := abs_add_le (x - y - h * (j * G) - h ^ 2 * (j ^ 2 / 2 * K₂)) (j / m * (h * (m * G) + h ^ 2 * (m ^ 2 / 2 * K₂)))
  calc _ ≤ D j * h ^ 3 + D m * h ^ 3 + m * D' * h ^ 3 * m := by linarith
    _ ≤ (∑ j ∈ range (m + 1), D j) * h ^ 3 + D m * h ^ 3 + m * D' * h ^ 3 * m := by gcongr
    _ = _ := by ring

/-- **The states inside an epoch, to third order.** If every batch of an epoch has error zero in the mean over the random order, the mean of
`f(x)` after any number `j ≤ m` of steps of an epoch differs by at most `D h³` from the mean under the stationary law at the ends of the epochs. -/
theorem records_third {N : E × E → ℝ} {pr : Measure E} (G : Target N Γ pr s γ) (B : Bat Γ n Sh Kh M h₀ R) (hp : Wt p) (m0 : 0 < m)
    (one : ∀ i x, ∑ ω, p ω • n (v ω i) x = 0) :
    ∃ h₁, 0 < h₁ ∧ ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) → ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ →
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (epoch s n Kh γ p (fun ω => List.ofFn (v ω)) h) μ → ∀ j ≤ m,
        Integrable (fun z => f z.1) (stage s n Kh γ p (fun ω => List.ofFn (v ω)) h j μ) ∧
        |∫ z, f z.1 ∂stage s n Kh γ p (fun ω => List.ofFn (v ω)) h j μ - ∫ z, f z.1 ∂μ| ≤ D * h ^ 3 := by
  obtain ⟨r, μ₀, U, ⟨g, W, S, a, κ, K, L, C, c, T, hc, q1, q2⟩, rfl⟩ := G
  obtain ⟨h₁, h10, F⟩ := thirdS T B hp m0 one
  have e : ∀ (u : Ω → List β) h, 0 < h → h ≤ min h₁ h₀ → epoch s n (small h₀ Kh) γ p u h = epoch s n Kh γ p u h :=
    fun u h k1 k2 => by
      have : kF s n (small h₀ Kh) h = kF s n Kh h := by unfold kF; rw [small_eq k1 (k2.trans (min_le_right _ _))]
      unfold epoch Pk kK; rw [this]
  refine ⟨min h₁ h₀, lt_min h10 B.h0, fun f hf => ?_⟩
  obtain ⟨D, D0, hD⟩ := F f (test_swap hc q2 hf)
  refine ⟨D, D0, fun h k1 k2 μ hμ sμ j hj => ?_⟩
  have := hD h k1 (k2.trans (min_le_left _ _)) μ hμ (by rwa [e _ h k1 k2]) j hj
  simpa only [stage, e _ h k1 k2] using this

end RTS.EpoSame
