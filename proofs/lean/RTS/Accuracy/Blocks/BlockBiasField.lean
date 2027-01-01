import RTS.Accuracy.Blocks.BlockGeometry

/-!
# The field of the bias, restricted to a block (paper: `cor:blocks`)

`P` is the orthogonal projection on the block `K`, and `cut A = P A P` is the block of an operator `A`.
* `avg_form`: the average of `(v · A v - tr A) ψ(P v)` over the velocity is the average of `(u · (cut A) u - tr (cut A)) ψ(u)` over the
  velocity `u` of the block. The part of `v` outside the block drops out, because the reflection of this part preserves the Gaussian law.
* `avg_field`: hence, in the mean of `⟨g(P x, P v), W(x, v)⟩` with values of `g` in the block, a field `W` with the components
  `d · e + v · G_e v - tr G_e` can be replaced by `hat`, which contains the block of `d` and the blocks of the `G_e` only.
* `field_bound`: the Cauchy-Schwarz bound with the second moment of `hat`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkField

open DerivNorm StepExpansion StepSplitting ExplGrad ExplNoise ExplThird AnisoCollapse BlkGeom KineticRefresh BiasFormula RandomStep
open ExplSize (quadN)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Submodule ℝ E}

variable (K) in
/-- The block of an operator. -/
noncomputable def cut (A : E →L[ℝ] E) : K →L[ℝ] K := K.orthogonalProjectionOnto.comp (A.comp K.subtypeL)

theorem cut_in (A : E →L[ℝ] E) (u v : K) : ⟪cut K A u, v⟫ = ⟪A (u : E), (v : E)⟫ :=
  K.inner_orthogonalProjectionOnto_eq_of_mem_right v (A u)

theorem cut_sym {A : E →L[ℝ] E} (h : ∀ a c, ⟪A a, c⟫ = ⟪a, A c⟫) (u v : K) : ⟪cut K A u, v⟫ = ⟪u, cut K A v⟫ := by
  rw [cut_in, h, real_inner_comm, ← cut_in, real_inner_comm]

theorem cut_qf (A : E →L[ℝ] E) (u : K) : qf (cut K A) u = ⟪(u : E), A (u : E)⟫ -
    ∑ i, ⟪(stdOrthonormalBasis ℝ K i : E), A (stdOrthonormalBasis ℝ K i : E)⟫ := by
  rw [qf, trc, real_inner_comm, cut_in, real_inner_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [real_inner_comm, cut_in, real_inner_comm]

/-- The field of the block. -/
noncomputable def hat (d : E) (G : Fin (Module.finrank ℝ K) → E →L[ℝ] E) (u : K) : K :=
  K.orthogonalProjectionOnto d + ∑ k, qf (cut K (G k)) u • stdOrthonormalBasis ℝ K k

theorem hat_in (d : E) (G : Fin (Module.finrank ℝ K) → E →L[ℝ] E) (u : K) (k : Fin (Module.finrank ℝ K)) :
    ⟪hat d G u, stdOrthonormalBasis ℝ K k⟫ = ⟪K.orthogonalProjectionOnto d, stdOrthonormalBasis ℝ K k⟫ + qf (cut K (G k)) u := by
  rw [hat, inner_add_left, sum_inner]
  congr 1
  simp only [inner_smul_left, conj_trivial, (stdOrthonormalBasis ℝ K).inner_eq_ite]
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- A slow function is integrable in the velocity. -/
theorem fib_int {V : E × E → ℝ} {Cv : ℝ} (Q : Quad V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (x : E) :
    Integrable (fun v => ψ (x, v)) (stdGaussian E) := by
  have m : ∀ v, mv (x, 0) 0 1 v = (x, v) := fun v => by simp [mv]
  have := Um_int Q h.1.continuous h.slow' (x, 0) le_rfl zero_le_one zero_le_one le_rfl
  simpa only [m] using this

/-- **The average over the velocity outside the block**: only the block of the operator remains. -/
theorem avg_form {ψ : K × K → ℝ} (h : SC (fun z : K × K => ‖z‖ ^ 2) ψ) (x : E) (A : E →L[ℝ] E) :
    ∫ v, qf A v * ψ (PP K (x, v)) ∂stdGaussian E =
      ∫ u, qf (cut K A) u * ψ (K.orthogonalProjectionOnto x, u) ∂stdGaussian K := by
  obtain ⟨-, a2, a3⟩ := lin_ibp (.of_quad quadN) (SC_lift h) x A
  obtain ⟨-, b2, b3⟩ := lin_ibp (.of_quad quadN) h (K.orthogonalProjectionOnto x) (cut K A)
  have mP : Measurable (K.orthogonalProjectionOnto : E → K) := K.orthogonalProjectionOnto.continuous.measurable
  have c1 : Continuous (fderiv ℝ ψ) := (h.1.fderiv_right (m := ∞) (by simp)).continuous
  have c2 : Continuous fun u : K => fderiv ℝ ψ (K.orthogonalProjectionOnto x, u) (0, cut K A u) := by fun_prop
  have e1 : ∀ v, fderiv ℝ (fun z => ψ (PP K z)) (x, v) (0, A v) =
      fderiv ℝ ψ (K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto v) (0, K.orthogonalProjectionOnto (A v)) := fun v => by
    rw [fd_lift _ h.1, PP_apply, PP_apply]; simp only [map_zero]
  simp only [e1] at a2 a3
  rw [← gauss_proj (V := K)] at b2 b3
  have b2' : Integrable (fun v : E => fderiv ℝ ψ (K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto v)
      (0, cut K A (K.orthogonalProjectionOnto v))) (stdGaussian E) :=
    (integrable_map_measure c2.aestronglyMeasurable mP.aemeasurable).mp b2
  rw [integral_map mP.aemeasurable c2.aestronglyMeasurable, gauss_proj (V := K)] at b3
  change ∫ v, (⟪v, A v⟫ - trc A) * _ ∂_ = ∫ u, (⟪u, cut K A u⟫ - trc (cut K A)) * _ ∂_
  rw [← b3]
  refine Eq.trans a3.symm ?_
  rw [← sub_eq_zero, ← integral_sub a2 b2']
  -- the difference is odd under the reflection of the part outside the block
  have odd : ∀ v, fderiv ℝ ψ (K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto (K.reflection v))
        (0, K.orthogonalProjectionOnto (A (K.reflection v))) -
      fderiv ℝ ψ (K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto (K.reflection v))
        (0, cut K A (K.orthogonalProjectionOnto (K.reflection v))) =
      -(fderiv ℝ ψ (K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto v) (0, K.orthogonalProjectionOnto (A v)) -
        fderiv ℝ ψ (K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto v) (0, cut K A (K.orthogonalProjectionOnto v))) :=
      fun v => by
    have r : K.reflection v = (2 : ℝ) • (K.orthogonalProjectionOnto v : E) - v := by
      rw [K.reflection_apply, two_smul, two_smul]; rfl
    have p : K.orthogonalProjectionOnto (K.reflection v) = K.orthogonalProjectionOnto v := by
      rw [r, map_sub, map_smul, K.orthogonalProjectionOnto_mem_subspace_eq_self, two_smul, add_sub_cancel_right]
    have q : K.orthogonalProjectionOnto (A (K.reflection v)) =
        (2 : ℝ) • cut K A (K.orthogonalProjectionOnto v) - K.orthogonalProjectionOnto (A v) := by
      rw [r, map_sub, map_smul, map_sub, map_smul]; rfl
    rw [p, q]
    have s : ((0 : K), (2 : ℝ) • cut K A (K.orthogonalProjectionOnto v) - K.orthogonalProjectionOnto (A v)) =
        (2 : ℝ) • ((0 : K), cut K A (K.orthogonalProjectionOnto v)) - ((0 : K), K.orthogonalProjectionOnto (A v)) := by simp
    rw [s, map_sub, map_smul, smul_eq_mul]; ring
  have c3 : Continuous fun v : E => fderiv ℝ ψ (K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto v)
        (0, K.orthogonalProjectionOnto (A v)) -
      fderiv ℝ ψ (K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto v) (0, cut K A (K.orthogonalProjectionOnto v)) := by
    fun_prop
  have k := integral_map (μ := stdGaussian E) K.reflection.continuous.measurable.aemeasurable c3.aestronglyMeasurable
  rw [show (stdGaussian E).map K.reflection = stdGaussian E from stdGaussian_map K.reflection] at k
  simp only [odd] at k
  rw [integral_neg] at k
  change ∫ v, (_ - _) ∂_ = 0
  linarith

/-- **The field may be replaced by the field of the block** in the mean against a function with values in the block. -/
theorem avg_field {g : K × K → K} (hg : SC (fun z : K × K => ‖z‖ ^ 2) g) (x : E) {W : E → E} {d : E}
    {G : Fin (Module.finrank ℝ K) → E →L[ℝ] E}
    (h : ∀ v k, ⟪W v, (stdOrthonormalBasis ℝ K k : E)⟫ = ⟪d, (stdOrthonormalBasis ℝ K k : E)⟫ + qf (G k) v) :
    ∫ v, ⟪((g (PP K (x, v)) : K) : E), W v⟫ ∂stdGaussian E =
      ∫ v, ⟪g (PP K (x, v)), hat d G (K.orthogonalProjectionOnto v)⟫ ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ K
  have V0 : ∀ z : K × K, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  have mP : Measurable (K.orthogonalProjectionOnto : E → K) := K.orthogonalProjectionOnto.continuous.measurable
  have sb : ∀ k, SC (fun z : K × K => ‖z‖ ^ 2) fun z => ⟪g z, b k⟫ := fun k => SC_inner V0 hg (SC.const V0 _)
  have i1 : ∀ k, Integrable (fun v => ⟪g (PP K (x, v)), b k⟫ * ⟪d, (b k : E)⟫) (stdGaussian E) := fun k =>
    (fib_int quadN (SC_lift (sb k)) x).mul_const _
  have i2 : ∀ k, Integrable (fun v => qf (G k) v * ⟪g (PP K (x, v)), b k⟫) (stdGaussian E) := fun k =>
    (lin_ibp (.of_quad quadN) (SC_lift (sb k)) x (G k)).1
  have i3 : ∀ k, Integrable (fun u => qf (cut K (G k)) u * ⟪g (K.orthogonalProjectionOnto x, u), b k⟫) (stdGaussian K) := fun k =>
    (lin_ibp (.of_quad quadN) (sb k) (K.orthogonalProjectionOnto x) (cut K (G k))).1
  have m3 : ∀ k, Continuous fun u => qf (cut K (G k)) u * ⟪g (K.orthogonalProjectionOnto x, u), b k⟫ := fun k => by
    have := hg.1.continuous
    unfold qf; fun_prop
  have i4 : ∀ k, Integrable (fun v : E => qf (cut K (G k)) (K.orthogonalProjectionOnto v) * ⟪g (PP K (x, v)), b k⟫) (stdGaussian E) :=
    fun k => by
      have := i3 k
      rw [← gauss_proj (V := K)] at this
      exact (integrable_map_measure (m3 k).aestronglyMeasurable mP.aemeasurable).mp this
  have e1 : ∀ v, ⟪((g (PP K (x, v)) : K) : E), W v⟫ =
      ∑ k, (⟪g (PP K (x, v)), b k⟫ * ⟪d, (b k : E)⟫ + qf (G k) v * ⟪g (PP K (x, v)), b k⟫) := fun v => by
    rw [← K.inner_orthogonalProjectionOnto_eq_of_mem_left, ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (K.orthogonalProjectionOnto (W v)), K.inner_orthogonalProjectionOnto_eq_of_mem_right, h]; ring
  have e2 : ∀ v, ⟪g (PP K (x, v)), hat d G (K.orthogonalProjectionOnto v)⟫ =
      ∑ k, (⟪g (PP K (x, v)), b k⟫ * ⟪d, (b k : E)⟫ +
        qf (cut K (G k)) (K.orthogonalProjectionOnto v) * ⟪g (PP K (x, v)), b k⟫) := fun v => by
    rw [← b.sum_inner_mul_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (hat d G _), hat_in, K.inner_orthogonalProjectionOnto_eq_of_mem_right]; ring
  have i5 : ∀ k, Integrable (fun v => ⟪g (PP K (x, v)), b k⟫ * ⟪d, (b k : E)⟫ + qf (G k) v * ⟪g (PP K (x, v)), b k⟫) (stdGaussian E) :=
    fun k => (i1 k).add (i2 k)
  have i6 : ∀ k, Integrable (fun v : E => ⟪g (PP K (x, v)), b k⟫ * ⟪d, (b k : E)⟫ +
      qf (cut K (G k)) (K.orthogonalProjectionOnto v) * ⟪g (PP K (x, v)), b k⟫) (stdGaussian E) := fun k => (i1 k).add (i4 k)
  simp only [e1, e2]
  rw [integral_finsetSum _ fun k _ => i5 k, integral_finsetSum _ fun k _ => i6 k]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_add (i1 k) (i2 k), integral_add (i1 k) (i4 k)]
  congr 1
  have := avg_form (sb k) x (G k)
  beta_reduce at this
  rw [this, ← gauss_proj (V := K), integral_map mP.aemeasurable (m3 k).aestronglyMeasurable]
  rfl

/-- The second moment of the field of the block. -/
theorem hat_moment (d : E) {G : Fin (Module.finrank ℝ K) → E →L[ℝ] E} (sym : ∀ k a c, ⟪G k a, c⟫ = ⟪a, G k c⟫) :
    ∫ v, ‖hat d G (K.orthogonalProjectionOnto v)‖ ^ 2 ∂stdGaussian E = ‖K.orthogonalProjectionOnto d‖ ^ 2 +
      2 * ∑ k, ∑ i, ‖cut K (G k) (stdOrthonormalBasis ℝ K i)‖ ^ 2 := by
  have mP : Measurable (K.orthogonalProjectionOnto : E → K) := K.orthogonalProjectionOnto.continuous.measurable
  have c : Continuous fun u : K => ‖hat d G u‖ ^ 2 := by unfold hat qf; fun_prop
  rw [← quad_moment quadN (K.orthogonalProjectionOnto d) (fun k => cut K (G k)) (fun u k => hat_in d G u k)
    (fun k u v => cut_sym (sym k) u v), ← gauss_proj (V := K), integral_map mP.aemeasurable c.aestronglyMeasurable]

/-- Operators that map slow fields to slow fields. -/
def OpSC (A : E → E →L[ℝ] E) : Prop :=
  ∀ Y : E × E → E, SC (fun z : E × E => ‖z‖ ^ 2) Y → SC (fun z : E × E => ‖z‖ ^ 2) fun z => A z.1 (Y z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem hat_SC {d : E → E} {G : E → Fin (Module.finrank ℝ K) → E →L[ℝ] E} (hd : SC (fun z : E × E => ‖z‖ ^ 2) fun z => d z.1)
    (hG : ∀ k, OpSC fun x => G x k) :
    SC (fun z : E × E => ‖z‖ ^ 2) fun z => ((hat (d z.1) (G z.1) (K.orthogonalProjectionOnto z.2) : K) : E) := by
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  have s1 : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ((K.orthogonalProjectionOnto z.2 : K) : E) :=
    SC.clm V0 (K.subtypeL.comp K.orthogonalProjectionOnto) (SC_snd quadN)
  have s2 : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ((K.orthogonalProjectionOnto (d z.1) : K) : E) :=
    SC.clm V0 (K.subtypeL.comp K.orthogonalProjectionOnto) hd
  have s3 : ∀ k, SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => qf (cut K (G z.1 k)) (K.orthogonalProjectionOnto z.2) := fun k => by
    have t := (SC_inner V0 s1 (hG k _ s1)).add ((SC.sum univ V0 fun i _ =>
      SC_inner V0 (SC.const V0 (stdOrthonormalBasis ℝ K i : E)) (hG k _ (SC.const V0 (stdOrthonormalBasis ℝ K i : E)))).smul (-1))
    refine cast (congrArg (SC _) (funext fun z => ?_)) t
    rw [cut_qf]; simp only [smul_eq_mul]; ring
  have t := s2.add (SC.sum univ V0 fun k _ => SC_smul V0 (s3 k) (SC.const V0 (stdOrthonormalBasis ℝ K k : E)))
  refine cast (congrArg (SC _) (funext fun z => ?_)) t
  simp only [hat, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]

/-- **The bound for the mean of `⟨g(P x, P v), W(x, v)⟩`** by the second moments of `g` and of the field of the block. -/
theorem field_bound {s : E → E} {pr : Measure E} {pr₁ : Measure K} (P : Prd (fun z : E × E => ‖z‖ ^ 2) {0} s pr)
    (law : pr.map K.orthogonalProjectionOnto = pr₁) {g : K × K → K} (hg : SC (fun z : K × K => ‖z‖ ^ 2) g) {W : E × E → E}
    (hW : SC (fun z : E × E => ‖z‖ ^ 2) W) {d : E → E}
    {G : E → Fin (Module.finrank ℝ K) → E →L[ℝ] E} (hd : SC (fun z : E × E => ‖z‖ ^ 2) fun z => d z.1) (hG : ∀ k, OpSC fun x => G x k)
    (sym : ∀ x k a c, ⟪G x k a, c⟫ = ⟪a, G x k c⟫)
    (h : ∀ x v k, ⟪W (x, v), (stdOrthonormalBasis ℝ K k : E)⟫ = ⟪d x, (stdOrthonormalBasis ℝ K k : E)⟫ + qf (G x k) v) :
    |∫ z, ⟪((g (PP K z) : K) : E), W z⟫ ∂pr.prod (stdGaussian E)| ≤ √(∫ z, ‖g z‖ ^ 2 ∂pr₁.prod (stdGaussian K)) *
      √(∫ x, (‖K.orthogonalProjectionOnto (d x)‖ ^ 2 +
        2 * ∑ k, ∑ i, ‖cut K (G x k) (stdOrthonormalBasis ℝ K i)‖ ^ 2) ∂pr) := by
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  have := P.prob
  have sg : SC (fun z : E × E => ‖z‖ ^ 2) fun z => ((g (PP K z) : K) : E) := SC.clm V0 K.subtypeL (SC_lift hg)
  have sh := hat_SC (K := K) hd hG
  have e : ∫ z, ⟪((g (PP K z) : K) : E), W z⟫ ∂pr.prod (stdGaussian E) =
      ∫ z, ⟪((g (PP K z) : K) : E), ((hat (d z.1) (G z.1) (K.orthogonalProjectionOnto z.2) : K) : E)⟫ ∂pr.prod (stdGaussian E) := by
    rw [integral_prod _ (P.int _ (SC_inner V0 sg hW)), integral_prod _ (P.int _ (SC_inner V0 sg sh))]
    exact integral_congr_ae (.of_forall fun x => avg_field hg x (h x))
  rw [e]
  refine (cs_bound (.of_quad quadN) P sg sh).trans_eq ?_
  congr 2
  · have c : Continuous fun z => ‖g z‖ ^ 2 := by have := hg.1.continuous; fun_prop
    rw [← law_joint law, integral_map (PP K).continuous.measurable.aemeasurable c.aestronglyMeasurable]
    simp only [Submodule.norm_coe]
  · rw [integral_prod _ (P.int _ (SC_normsq V0 sh))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Submodule.norm_coe]
    exact hat_moment (d x) (sym x)

end RTS.BlkField
