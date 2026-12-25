import RTS.Models.PoissonModels.FamilyDecaySums
import RTS.Models.PoissonModels.FamilyOneStep

/-!
# Limits of smooth functions and of Poisson equations (sixth part of `MdlDec`)

`ultra_limit`: along an ultrafilter, smooth functions with locally bounded derivatives converge together with all derivatives. No Cauchy
property and no choice of a subsequence is needed.
`member`: every member of the family has a solution of the Poisson equation `gen φ = g - a`. The growth of `φ` and the size of `a` are
bounded with constants from the family. The solution is a limit of the normalized sums as the step tends to zero.
`limit`: a second limit, over the members.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlDecLim

open KineticChain ChainBounds Schedules MdlDefs MdlDecFoster MdlDecHarris MdlDecPot MdlDecGen ChainPoisson ChainGenerator DerivNorm

section smooth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem finite_forms [FiniteDimensional ℝ Z] (k : ℕ) : FiniteDimensional ℝ (Z [×k]→L[ℝ] ℝ) := by
  let T : (Z [×k]→L[ℝ] ℝ) →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Z) ℝ :=
    { toFun := fun A => A.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective T ContinuousMultilinearMap.toMultilinearMap_injective

/-- **Compactness.** Along an ultrafilter, smooth functions with locally bounded derivatives have a smooth limit, and all derivatives
converge. -/
theorem ultra_limit [FiniteDimensional ℝ Z] (U : Ultrafilter ℕ) {f : ℕ → Z → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hb : ∀ (k : ℕ) (r : ℝ), ∃ B, ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ Metric.ball (0 : Z) r, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ B) :
    ∃ g : Z → ℝ, ContDiff ℝ ∞ g ∧ ∀ (k : ℕ) (x : Z),
      Tendsto (fun n => iteratedFDeriv ℝ k (f n) x) U (𝓝 (iteratedFDeriv ℝ k g x)) := by
  have lim : ∀ (k : ℕ) (x : Z), ∃ y, Tendsto (fun n => iteratedFDeriv ℝ k (f n) x) U (𝓝 y) := by
    intro k x
    have := finite_forms (Z := Z) k
    have : ProperSpace (Z [×k]→L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
    obtain ⟨B, hB⟩ := hb k (‖x‖ + 1)
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : Z [×k]→L[ℝ] ℝ) B).ultrafilter_le_nhds
      (U.map fun n => iteratedFDeriv ℝ k (f n) x) (by
        rw [le_principal_iff]
        exact hB.mono fun n hn => mem_closedBall_zero_iff.mpr (hn x (by simp)))
    exact ⟨y, hy⟩
  choose p hp using lim
  have unif : ∀ k, TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ k (f n)) (p k) U Set.univ := by
    intro k
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x _
    obtain ⟨B, hB⟩ := hb (k + 1) (‖x‖ + 1)
    have B0 : 0 < |B| + 1 := by positivity
    have lipn : ∀ᶠ n in (U : Filter ℕ), ∀ y ∈ Metric.ball (0 : Z) (‖x‖ + 1),
        ‖iteratedFDeriv ℝ k (f n) y - iteratedFDeriv ℝ k (f n) x‖ ≤ (|B| + 1) * ‖y - x‖ := by
      filter_upwards [hB] with n hn y hy
      exact (convex_ball (0 : Z) (‖x‖ + 1)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ k (f n))
        (fun w _ => (hf n).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k) w)
        (fun w hw => by rw [norm_fderiv_iteratedFDeriv]; exact (hn w hw).trans (by linarith [le_abs_self B])) (by simp) hy
    have lipp : ∀ y ∈ Metric.ball (0 : Z) (‖x‖ + 1), ‖p k y - p k x‖ ≤ (|B| + 1) * ‖y - x‖ := fun y hy =>
      le_of_tendsto ((hp k y).sub (hp k x)).norm (lipn.mono fun n hn => hn y hy)
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (3 * (|B| + 1))) := ⟨_, rfl⟩
    have δ0 : 0 < δ := by rw [hδ]; positivity
    have δ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
    have δ2 : (|B| + 1) * δ ≤ ε / 3 := by
      have : δ ≤ ε / (3 * (|B| + 1)) := by rw [hδ]; exact min_le_right _ _
      calc _ ≤ (|B| + 1) * (ε / (3 * (|B| + 1))) := by gcongr
        _ = _ := by field_simp
    refine ⟨Metric.ball x δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x δ0), ?_⟩
    have near : ∀ᶠ n in (U : Filter ℕ), dist (iteratedFDeriv ℝ k (f n) x) (p k x) < ε / 3 :=
      (hp k x).eventually (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [lipn, near] with n h1 h2 y hy
    have hy' : ‖y - x‖ < δ := by rwa [← dist_eq_norm]
    have mem : y ∈ Metric.ball (0 : Z) (‖x‖ + 1) := by
      rw [mem_ball_zero_iff]
      calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < _ := by linarith
    have s1 : (|B| + 1) * ‖y - x‖ ≤ ε / 3 := (mul_le_mul_of_nonneg_left hy'.le B0.le).trans δ2
    have a1 := (lipp y mem).trans s1
    have a2 := (h1 y mem).trans s1
    rw [dist_eq_norm, norm_sub_rev] at h2
    rw [dist_eq_norm]
    have e : p k y - iteratedFDeriv ℝ k (f n) y = (p k y - p k x) + (p k x - iteratedFDeriv ℝ k (f n) x) -
        (iteratedFDeriv ℝ k (f n) y - iteratedFDeriv ℝ k (f n) x) := by abel
    rw [e]
    calc _ ≤ ‖p k y - p k x‖ + ‖p k x - iteratedFDeriv ℝ k (f n) x‖ + ‖iteratedFDeriv ℝ k (f n) y - iteratedFDeriv ℝ k (f n) x‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε := by linarith
  let g : Z → ℝ := fun x => (p 0 x) 0
  have H : HasFTaylorSeriesUpTo ∞ g (fun x k => p k x) := by
    refine ⟨fun x => rfl, fun k _ x => ?_, fun k _ => ?_⟩
    · have := hasFDerivAt_of_tendstoLocallyUniformlyOn (𝕜 := ℝ) isOpen_univ
        (f := fun n => iteratedFDeriv ℝ k (f n)) (g := p k)
        (f' := fun n x => fderiv ℝ (iteratedFDeriv ℝ k (f n)) x)
        (g' := fun x => (p (k + 1) x).curryLeft) (l := (U : Filter ℕ)) (x := x) ?_
        (fun n x _ => ((hf n).differentiable_iteratedFDeriv
          (by exact_mod_cast ENat.natCast_lt_top k) x).hasFDerivAt) (fun x _ => hp k x) (Set.mem_univ x)
      · exact this
      · simp only [fderiv_iteratedFDeriv]
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Z)
          ℝ).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (unif (k + 1))
    · rw [← continuousOn_univ]
      exact (unif k).continuousOn (.of_forall fun n =>
        ((hf n).continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn)
  refine ⟨g, H.contDiff, fun k x => ?_⟩
  have := H.eq_iteratedFDeriv (m := k) (by exact_mod_cast le_top) x
  rw [← this]; exact hp k x

theorem dn_tends {ι : Type*} {l : Filter ι} {f : ι → Z → ℝ} {g : Z → ℝ} {z : Z}
    (h : ∀ k, Tendsto (fun n => iteratedFDeriv ℝ k (f n) z) l (𝓝 (iteratedFDeriv ℝ k g z))) (k : ℕ) :
    Tendsto (fun n => dn k (f n) z) l (𝓝 (dn k g z)) := tendsto_finsetSum _ fun i _ => (h i).norm

/-- A bounded sequence of numbers converges along an ultrafilter. -/
theorem number (U : Ultrafilter ℕ) {a : ℕ → ℝ} {M : ℝ} (h : ∀ᶠ n in (U : Filter ℕ), |a n| ≤ M) :
    ∃ x, |x| ≤ M ∧ Tendsto a U (𝓝 x) := by
  obtain ⟨x, hx, t⟩ := (isCompact_closedBall (0 : ℝ) M).ultrafilter_le_nhds (U.map a) (by
    rw [le_principal_iff]; exact h.mono fun n hn => mem_closedBall_zero_iff.mpr hn)
  exact ⟨x, mem_closedBall_zero_iff.mp hx, t⟩

end smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The generator is continuous along convergence of the derivatives, for every filter. -/
theorem gen_tends {ι : Type*} {l : Filter ι} (s : E → E) (γ : ℝ) {f : ι → E × E → ℝ} {g : E × E → ℝ} (z : E × E)
    (h : ∀ k, Tendsto (fun n => iteratedFDeriv ℝ k (f n) z) l (𝓝 (iteratedFDeriv ℝ k g z))) :
    Tendsto (fun n => gen s γ (f n) z) l (𝓝 (gen s γ g z)) := by
  have h1 : ∀ w, Tendsto (fun n => fderiv ℝ (f n) z w) l (𝓝 (fderiv ℝ g z w)) := fun w => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E × E) ℝ fun _ => w).continuous.tendsto _).comp (h 1)
    have e : ∀ f : E × E → ℝ, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E × E) ℝ fun _ => w)
        (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z w := fun f => by
      change iteratedFDeriv ℝ 1 f z (fun _ => w) = _
      rw [iteratedFDeriv_one_apply]
    simpa only [Function.comp_def, e] using this
  have h2 : ∀ w, Tendsto (fun n => fderiv ℝ (fderiv ℝ (f n)) z w w) l (𝓝 (fderiv ℝ (fderiv ℝ g) z w w)) := fun w => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E × E) ℝ fun _ => w).continuous.tendsto _).comp (h 2)
    have e : ∀ f : E × E → ℝ, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E × E) ℝ fun _ => w)
        (iteratedFDeriv ℝ 2 f z) = fderiv ℝ (fderiv ℝ f) z w w := fun f => by
      change iteratedFDeriv ℝ 2 f z (fun _ => w) = _
      rw [iteratedFDeriv_two_apply]
    simpa only [Function.comp_def, e] using this
  exact (h1 _).add ((tendsto_finsetSum _ fun i _ => h2 _).const_mul γ)

/-- The hyperfilter on the natural numbers. -/
noncomputable abbrev hyp : Ultrafilter ℕ := hyperfilter ℕ

theorem hyp_le : (hyp : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

theorem local_ev {F X : Type*} [Norm F] {f : ℕ → F → X} {f' : F → X} (h : Local f f') (z : F) :
    ∀ᶠ j in (hyp : Filter ℕ), f j z = f' z := by
  obtain ⟨J, hJ⟩ := h ‖z‖
  exact hyp_le ((eventually_ge_atTop J).mono fun j hj => hJ j hj z le_rfl)

variable [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- **The Poisson equation of a member.** The growth of the solution and the size of the constant depend on the family only. -/
theorem member (hM : Merge E) (hK : Keep E) {c : Con} (hc : c.Ok) {γ : ℝ} (hγ : 0 < γ) (G : ℕ → ℝ → ℝ) :
    ∃ (Φ : ℕ → ℝ → ℝ) (M : ℝ), (∀ k θ, 0 ≤ Φ k θ) ∧ ∀ (s : E → E) (V g : E × E → ℝ), Mem c γ s V → Rated V G g →
      ∃ (φ : E × E → ℝ) (a : ℝ), Rated V Φ φ ∧ |a| ≤ M ∧ ∀ z, gen s γ φ z = g z - a := by
  have ch : ∀ (k : ℕ) (θ : ℝ), ∃ C, 0 ≤ C ∧ (0 < θ → ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      ∀ n ≥ n₁, ∀ g, Rated V G g → ContDiff ℝ ∞ (pot s γ n g) ∧ ∀ z, dn k (pot s γ n g) z ≤ C * exp (θ * V z)) := fun k θ => by
    by_cases h : 0 < θ
    · obtain ⟨C, C0, hC⟩ := pot_bound E hM hK hc hγ G k h
      exact ⟨C, C0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose Φ Φ0 hΦ using ch
  obtain ⟨M, -, hav⟩ := avg_bound E hc hγ G hc.θ0 le_rfl
  obtain ⟨C, ρ, C0, ρ0, ρ1, hD⟩ := decay E hc hγ hc.θ0 le_rfl
  refine ⟨Φ, M, Φ0, fun s V g h hg => ?_⟩
  -- the sums are formed with `-g`
  have hg' : Rated V G fun z => -g z := ⟨hg.1.neg, fun i θ h0 z => by rw [dn_neg hg.1]; exact hg.2 i θ h0 z⟩
  obtain ⟨g', eg⟩ : ∃ g' : E × E → ℝ, g' = fun z => -g z := ⟨_, rfl⟩
  rw [← eg] at hg'
  have gr := rated_gr hg' hc.θ0
  obtain ⟨n₀, F⟩ := Foster.of_mem hc h hc.θ0 le_rfl
  obtain ⟨A, hA⟩ := h.shift
  obtain ⟨n₃, -, h₃⟩ := hΦ 3 1 one_pos s V h
  -- the sums solve the equation up to an error that vanishes
  have T : ∀ z, Tendsto (fun n : ℕ => gen s γ (pot s γ n g') z + (g' z - avg s γ n g')) atTop (𝓝 0) := fun z => by
    have t1 := gen_vanishes F.cs hγ hA zero_le_one (ψ := fun n => pot s γ n g') (fun n hn => h₃ n hn g' hg') z
    have t2 : Tendsto (fun n : ℕ => n * (Ex s γ n (pot s γ n g') 1 z - pot s γ n g' z) + (g' z - avg s γ n g')) atTop (𝓝 0) := by
      have t : Tendsto (fun n : ℕ => C * |G 0 c.θ₀| * ρ ^ n * exp (c.θ₀ * V z)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul (C * |G 0 c.θ₀|)).mul_const (exp (c.θ₀ * V z))
      refine squeeze_zero_norm' ?_ t
      filter_upwards [eventually_ge_atTop n₀] with n hn
      exact pot_step F hn gr (fun m z => hD s V h n₀ F n hn _ g' gr m z) z
    have := t2.sub t1
    rw [sub_zero] at this
    exact this.congr fun n => by ring
  -- the limit along the hyperfilter
  obtain ⟨N, -, hN⟩ := hΦ 0 1 one_pos s V h
  have up : Tendsto (fun n => n + N) (hyp : Filter ℕ) atTop := (tendsto_add_atTop_nat N).mono_left hyp_le
  have bd : ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∀ᶠ n in (hyp : Filter ℕ), ∀ z, dn k (pot s γ (n + N) g') z ≤ Φ k θ * exp (θ * V z) := by
    intro k θ h0
    obtain ⟨n₁, -, h₁⟩ := hΦ k θ h0 s V h
    filter_upwards [up.eventually (eventually_ge_atTop n₁)] with n hn using (h₁ _ hn g' hg').2
  obtain ⟨φ, cφ, tφ⟩ := ultra_limit hyp (f := fun n => pot s γ (n + N) g') (fun n => (hN _ (Nat.le_add_left N n) g' hg').1)
    fun k r => ⟨Φ k 1 * exp (1 * c.b r), (bd k 1 one_pos).mono fun n hn x hx => (le_dn le_rfl _ x).trans ((hn x).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.low r x (mem_ball_zero_iff.mp hx).le) zero_le_one))
        (Φ0 k 1)))⟩
  obtain ⟨a, ha, ta⟩ := number hyp (a := fun n => avg s γ (n + N) g') (M := M) (by
    filter_upwards [up.eventually (eventually_ge_atTop n₀)] with n hn using hav s V h n₀ F _ hn g' hg')
  refine ⟨φ, -a, ⟨cφ, fun i θ h0 z => ?_⟩, by rwa [abs_neg], fun z => ?_⟩
  · exact le_of_tendsto (dn_tends (fun k => tφ k z) i) ((bd i θ h0).mono fun n hn => hn z)
  · have l1 := (gen_tends s γ z fun k => tφ k z).add ((tendsto_const_nhds (x := g' z)).sub ta)
    have := tendsto_nhds_unique l1 ((T z).comp up)
    rw [eg] at this
    linarith

variable (E) in
/-- **The Poisson equation of a limit of members.** -/
theorem limit (hM : Merge E) (hK : Keep E) : Limit E := by
  intro c hc γ hγ G
  obtain ⟨Φ, M, Φ0, hΦ⟩ := member E hM hK hc hγ G
  refine ⟨Φ, fun s V g s' V' g' h hg ls lV lg _ _ => ?_⟩
  choose φ a hφ ha eq using fun j => hΦ (s j) (V j) (g j) (h j) (hg j)
  obtain ⟨ψ, cψ, tψ⟩ := ultra_limit hyp (f := φ) (fun j => (hφ j).1) fun k r =>
    ⟨Φ k 1 * exp (1 * c.b r), .of_forall fun j x hx => (le_dn le_rfl _ x).trans (((hφ j).2 k 1 one_pos x).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((h j).low r x (mem_ball_zero_iff.mp hx).le) zero_le_one))
        (Φ0 k 1)))⟩
  obtain ⟨b, -, tb⟩ := number hyp (a := a) (M := M) (.of_forall ha)
  refine ⟨ψ, b, ⟨cψ, fun i θ h0 z => ?_⟩, fun z => ?_⟩
  · refine le_of_tendsto (dn_tends (fun k => tψ k z) i) ((local_ev lV z).mono fun j hj => ?_)
    rw [← hj]; exact (hφ j).2 i θ h0 z
  · refine tendsto_nhds_unique (gen_tends s' γ z fun k => tψ k z) (((tendsto_const_nhds (x := g' z)).sub tb).congr' ?_)
    filter_upwards [local_ev ls z.1, local_ev lg z] with j h1 h2
    rw [← h2, ← eq j z, gen, gen, h1]

end RTS.MdlDecLim
