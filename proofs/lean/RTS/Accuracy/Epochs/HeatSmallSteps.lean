import RTS.Accuracy.Epochs.HeatResponse

/-!
# Heat of shuffled epochs, part 8: the autocorrelation for small steps (paper: `prop:epoch-heat`)

For small `h` the matrix `stepM γ h` is close to `exp (h A)`, where `A = !![0, 1; -1, -γ]` is the drift of the Langevin equation `dx = v dt`,
`dv = -x dt - γ v dt + √(2γ) dW` (`stepM_limit`). The covariance of the responses is close to a multiple of the identity (`cov2_limit`). So the
autocorrelation `r(d)` is close to `C γ (d h)`, the autocorrelation function of the stationary position of the Langevin equation
(`Langevin.corr_solution`), uniformly for `d ≤ m` as long as `m h` stays bounded (`autoc_uniform`).
-/

open Filter Topology Matrix Finset

namespace RTS.EpoHeat

open RefreshExpansion Langevin LinChainLimit

variable {γ τ : ℝ} {h : ℕ → ℝ} {m : ℕ → ℕ}

/-! ### One step -/

theorem ca_limit (h0 : Tendsto h atTop (𝓝 0)) : Tendsto (fun j => ca γ (h j)) atTop (𝓝 1) := by
  have c : Continuous (ca γ) := by unfold ca; fun_prop
  have l := (c.tendsto 0).comp h0
  rw [show ca γ 0 = 1 by simp [ca]] at l
  exact l

/-- One step without noise is close to the flow of the Langevin equation without noise. -/
theorem stepM_limit (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun j => (h j)⁻¹ • (stepM γ (h j) - 1)) atTop (𝓝 (drift γ)) := by
  have c1 := ca_limit (γ := γ) h0
  have d : Tendsto (fun j => (h j)⁻¹ * (ca γ (h j) - 1)) atTop (𝓝 (-γ)) := by
    have d := ca_deriv γ 0
    rw [hasDerivAt_iff_tendsto_slope_zero] at d
    have hh : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨h0, .of_forall fun j => (hpos j).ne'⟩
    have := d.comp hh
    simpa [Function.comp_def, ca] using this
  have e : ∀ j, (h j)⁻¹ • (stepM γ (h j) - 1) =
      !![-(h j / 2), 1 - h j ^ 2 / 4; -ca γ (h j), (h j)⁻¹ * (ca γ (h j) - 1) - ca γ (h j) * (h j / 2)] := fun j => by
    have := (hpos j).ne'
    ext a b
    fin_cases a <;> fin_cases b
    · simp [stepM]; field_simp
    · simp [stepM]; field_simp
    · simp [stepM]; field_simp
    · simp [stepM]; field_simp; ring
  simp only [e]
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  fin_cases a <;> fin_cases b <;> simp only [drift, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · simpa using (h0.div_const 2).neg
  · simpa using ((h0.pow 2).div_const 4).const_sub 1
  · exact c1.neg
  · simpa using d.sub (c1.mul (h0.div_const 2))

/-! ### Powers, uniformly -/

/-- `A_h^d` is close to `exp (d h G)`, uniformly for `d ≤ m`, when `(A_h - 1) / h → G` and `m h` converges. -/
theorem pow_uniform {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R] {A : ℕ → R} {G : R}
    (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (hA : Tendsto (fun j => (h j)⁻¹ • (A j - 1)) atTop (𝓝 G))
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 τ)) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ d ≤ m j, ‖A j ^ d - NormedSpace.exp (((d : ℝ) * h j) • G)‖ ≤ ε j := by
  let _ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  let B : ℕ → R := fun j => NormedSpace.exp (h j • G)
  have hB : Tendsto (fun j => (h j)⁻¹ • (B j - 1)) atTop (𝓝 G) := by
    have d := hasDerivAt_exp_smul_const (𝕂 := ℝ) G (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul, hasDerivAt_iff_tendsto_slope_zero] at d
    have hh : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨h0, .of_forall fun j => (hpos j).ne'⟩
    refine (d.comp hh).congr fun j => ?_
    simp [B, Function.comp]
  have pB : ∀ (j d : ℕ), B j ^ d = NormedSpace.exp (((d : ℝ) * h j) • G) := fun j d => by
    simp only [B]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  let K : ℝ := ‖G‖ + 1
  have K0 : 0 ≤ K := by positivity
  have bd : ∀ {X : ℕ → R}, Tendsto (fun j => (h j)⁻¹ • (X j - 1)) atTop (𝓝 G) → ∀ᶠ j in atTop, ‖X j‖ ≤ Real.exp (h j * K) := fun {X} hX => by
    filter_upwards [hX.norm.eventually_lt_const (show ‖G‖ < K by simp [K])] with j hj
    have hp := hpos j
    have e : X j = 1 + h j • ((h j)⁻¹ • (X j - 1)) := by rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]; abel
    calc ‖X j‖ ≤ ‖(1 : R)‖ + ‖h j • ((h j)⁻¹ • (X j - 1))‖ := by conv_lhs => rw [e]
                                                                 exact norm_add_le _ _
      _ ≤ 1 + h j * K := by rw [norm_one, norm_smul, Real.norm_of_nonneg hp.le]; gcongr
      _ ≤ Real.exp (h j * K) := by linarith [Real.add_one_le_exp (h j * K)]
  refine ⟨fun j => ((m j : ℝ) * h j) * Real.exp (((m j : ℝ) * h j) * K) * ‖(h j)⁻¹ • (A j - 1) - (h j)⁻¹ • (B j - 1)‖, ?_, ?_⟩
  · have l1 : Tendsto (fun j => ‖(h j)⁻¹ • (A j - 1) - (h j)⁻¹ • (B j - 1)‖) atTop (𝓝 0) := by simpa using (hA.sub hB).norm
    have l2 := (hm.mul (Real.continuous_exp.tendsto _ |>.comp (hm.mul_const K))).mul l1
    rwa [mul_zero] at l2
  · filter_upwards [bd hA, bd hB] with j a1 a2 d hd
    have hp := hpos j
    have e : A j - B j = h j • ((h j)⁻¹ • (A j - 1) - (h j)⁻¹ • (B j - 1)) := by
      rw [← smul_sub, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]; abel
    have dm : (d : ℝ) ≤ m j := by exact_mod_cast hd
    rw [← pB]
    refine (pow_sub_le (Real.one_le_exp (by positivity)) a1 a2 d).trans ?_
    have q : (d : ℝ) * Real.exp (h j * K) ^ d * ‖A j - B j‖ =
        ((d : ℝ) * h j) * Real.exp (((d : ℝ) * h j) * K) * ‖(h j)⁻¹ • (A j - 1) - (h j)⁻¹ • (B j - 1)‖ := by
      conv_lhs => rw [e, norm_smul, Real.norm_of_nonneg hp.le, ← Real.exp_natCast_mul]
      ring_nf
    rw [q]
    gcongr

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra Matrix.linfty_opNormOneClass in
/-- The entries of the powers of `stepM`, uniformly. -/
theorem entry_uniform (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 τ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ d ≤ m j, ∀ a b, |(stepM γ (h j) ^ d) a b - flow γ ((d : ℝ) * h j) a b| ≤ ε j := by
  obtain ⟨ε, l, H⟩ := pow_uniform (R := Matrix (Fin 2) (Fin 2) ℝ) hpos h0 (stepM_limit (γ := γ) hpos h0) hm
  refine ⟨ε, l, ?_⟩
  filter_upwards [H] with j hj d hd a b
  refine le_trans ?_ (hj d hd)
  have key : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, |X a b| ≤ ‖X‖ := fun X => by
    have h1 : ‖X a b‖₊ ≤ ‖X‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact (single_le_sum (f := fun j => ‖X a j‖₊) (fun _ _ => zero_le) (mem_univ b)).trans
        (Finset.le_sup (f := fun i => ∑ j, ‖X i j‖₊) (mem_univ a))
    exact_mod_cast h1
  exact key (stepM γ (h j) ^ d - NormedSpace.exp (((d : ℝ) * h j) • drift γ))

/-! ### The covariance of the responses -/

/-- The sums `∑ (M^l b)_i (M^l b)_j` over `l`. -/
noncomputable def cov2 (γ h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∑' l, (stepM γ h ^ l *ᵥ errV γ h) i * (stepM γ h ^ l *ᵥ errV γ h) j

theorem cov2_summable {h : ℝ} (hs : Stable γ h) (i j : Fin 2) :
    Summable fun l => (stepM γ h ^ l *ᵥ errV γ h) i * (stepM γ h ^ l *ᵥ errV γ h) j := by
  have e : ∀ i l, respL γ h (Pi.single i 1) l = (stepM γ h ^ l *ᵥ errV γ h) i := fun i l => by simp [respL]
  obtain ⟨r, r1, r0, C, C0, hC⟩ := respL_bound hs (Pi.single i 1)
  obtain ⟨r', r1', r0', C', C0', hC'⟩ := respL_bound hs (Pi.single j 1)
  simp only [e] at hC hC'
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one r0.le r1).mul_left (C * C')) fun l => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ (C * r ^ l) * (C' * r' ^ l) := mul_le_mul (hC l) (hC' l) (abs_nonneg _) (by positivity)
    _ ≤ (C * r ^ l) * (C' * 1) := by gcongr; exact pow_le_one₀ r0'.le r1'.le
    _ = _ := by ring

/-- `S = b bᵀ + M S Mᵀ`. -/
theorem cov2_eq {h : ℝ} (hs : Stable γ h) :
    cov2 γ h = Matrix.vecMulVec (errV γ h) (errV γ h) + stepM γ h * cov2 γ h * (stepM γ h)ᵀ := by
  ext i j
  rw [cov2, Matrix.of_apply, (cov2_summable hs i j).tsum_eq_zero_add, Matrix.add_apply]
  congr 1
  · simp [Matrix.vecMulVec_apply]
  · have s : ∀ k a, (stepM γ h ^ (k + 1) *ᵥ errV γ h) a = ∑ p, stepM γ h a p * (stepM γ h ^ k *ᵥ errV γ h) p := fun k a => by
      rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    have e : ∀ k, (stepM γ h ^ (k + 1) *ᵥ errV γ h) i * (stepM γ h ^ (k + 1) *ᵥ errV γ h) j =
        ∑ q, ∑ p, stepM γ h i p * stepM γ h j q * ((stepM γ h ^ k *ᵥ errV γ h) p * (stepM γ h ^ k *ᵥ errV γ h) q) := fun k => by
      rw [s, s, sum_mul_sum, Finset.sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
    simp only [e, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, sum_mul]
    rw [Summable.tsum_finsetSum fun q _ => summable_sum fun p _ => (cov2_summable hs p q).mul_left _]
    refine sum_congr rfl fun q _ => ?_
    rw [Summable.tsum_finsetSum fun p _ => (cov2_summable hs p q).mul_left _]
    refine sum_congr rfl fun p _ => ?_
    rw [tsum_mul_left]; ring

/-- For small steps the covariance of the responses is `h / (2 γ)` times the identity. -/
theorem cov2_limit (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun j => (h j)⁻¹ • cov2 γ (h j)) atTop (𝓝 !![1 / (2 * γ), 0; 0, 1 / (2 * γ)]) := by
  have g0 := hγ.ne'
  have tr : (drift γ).trace = -γ := by simp [drift, Matrix.trace_fin_two]
  have dt : (drift γ).det = 1 := by simp [drift, Matrix.det_fin_two]
  have eM : ∀ j, 1 + h j • ((h j)⁻¹ • (stepM γ (h j) - 1)) = stepM γ (h j) := fun j => by
    rw [smul_smul, mul_inv_cancel₀ (hpos j).ne', one_smul]; abel
  refine lyapunov_limit hpos h0 (stepM_limit hpos h0) (Q := fun j => ((h j) ^ 2)⁻¹ • Matrix.vecMulVec (errV γ (h j)) (errV γ (h j)))
    (Q₀ := !![0, 0; 0, 1]) ?_ (by rw [tr, dt]; simpa using g0) (.of_forall fun j => ?_) ?_ ?_ ?_
  · have c1 := ca_limit (γ := γ) h0
    have e : ∀ j, ((h j) ^ 2)⁻¹ • Matrix.vecMulVec (errV γ (h j)) (errV γ (h j)) =
        !![h j ^ 2 / 4, h j * ca γ (h j) / 2; h j * ca γ (h j) / 2, ca γ (h j) ^ 2] := fun j => by
      have := (hpos j).ne'
      ext a b
      fin_cases a <;> fin_cases b <;> first | (simp [errV]; field_simp; done) | (simp [errV]; field_simp; ring)
    simp only [e]
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    fin_cases a <;> fin_cases b <;> simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simpa using (h0.pow 2).div_const 4
    · simpa using (h0.mul c1).div_const 2
    · simpa using (h0.mul c1).div_const 2
    · simpa using c1.pow 2
  · ext a b; simp [cov2, mul_comm]
  · filter_upwards [h0.eventually_lt_const (show (0 : ℝ) < 2 by norm_num)] with j hj
    have hp := (hpos j).ne'
    rw [eM, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
    have h1 := cov2_eq ((stable_iff hγ (hpos j)).mpr hj)
    have h2 : cov2 γ (h j) - stepM γ (h j) * cov2 γ (h j) * (stepM γ (h j))ᵀ = Matrix.vecMulVec (errV γ (h j)) (errV γ (h j)) := by
      nth_rewrite 1 [h1]; abel
    rw [h2]; congr 1; field_simp
  · ext a b; fin_cases a <;> fin_cases b <;> simp
  · have dT : (drift γ)ᵀ = !![0, -1; 1, -γ] := by ext i l; fin_cases i <;> fin_cases l <;> rfl
    rw [dT, drift, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext a b; fin_cases a <;> fin_cases b
    · simp
    · simp
    · simp
    · simp; field_simp; norm_num

/-! ### The autocorrelation -/

/-- The autocorrelation from the powers of the matrix. -/
theorem autoc_eq {h : ℝ} (hs : Stable γ h) (h0 : 0 < h) (d : ℕ) :
    autoc γ h d = (stepM γ h ^ d) 0 0 + (stepM γ h ^ d) 0 1 * (cov2 γ h 1 0 / cov2 γ h 0 0) := by
  have e00 : cov2 γ h 0 0 = ∑' l, resp γ h l ^ 2 := by
    rw [cov2, Matrix.of_apply]; exact tsum_congr fun l => (sq _).symm
  have p := lag_pos hs h0
  have e : ∀ l, resp γ h l * resp γ h (l + d) = (stepM γ h ^ d) 0 0 * ((stepM γ h ^ l *ᵥ errV γ h) 0 * (stepM γ h ^ l *ᵥ errV γ h) 0) +
      (stepM γ h ^ d) 0 1 * ((stepM γ h ^ l *ᵥ errV γ h) 1 * (stepM γ h ^ l *ᵥ errV γ h) 0) := fun l => by
    have s : resp γ h (l + d) = ∑ p, (stepM γ h ^ d) 0 p * (stepM γ h ^ l *ᵥ errV γ h) p := by
      rw [resp, add_comm l d, pow_add, ← Matrix.mulVec_mulVec]; rfl
    rw [s, Fin.sum_univ_two, resp]; ring
  rw [autoc, tsum_congr e, ((cov2_summable hs 0 0).mul_left _).tsum_add ((cov2_summable hs 1 0).mul_left _), tsum_mul_left, tsum_mul_left]
  have e00' : ∑' l, (stepM γ h ^ l *ᵥ errV γ h) 0 * (stepM γ h ^ l *ᵥ errV γ h) 0 = cov2 γ h 0 0 := rfl
  have e10' : ∑' l, (stepM γ h ^ l *ᵥ errV γ h) 1 * (stepM γ h ^ l *ᵥ errV γ h) 0 = cov2 γ h 1 0 := rfl
  rw [e00', e10', ← e00]
  rw [← e00] at p
  have := p.ne'
  field_simp

/-- **The autocorrelation for small steps**: `r(d)` is close to `C γ (d h)`, uniformly for `d ≤ m`, when `m h` converges. -/
theorem autoc_uniform (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 τ)) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ d ≤ m j, |autoc γ (h j) d - C γ ((d : ℝ) * h j)| ≤ ε j := by
  obtain ⟨ε, l, H⟩ := entry_uniform (γ := γ) hpos h0 hm
  have k := cov2_limit hγ hpos h0
  have k1 : Tendsto (fun j => cov2 γ (h j) 1 0 / cov2 γ (h j) 0 0) atTop (𝓝 0) := by
    have := (entry k 1 0).div (entry k 0 0) (by simp [hγ.ne'])
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_div] at this
    exact this.congr fun j => mul_div_mul_left _ _ (inv_ne_zero (hpos j).ne')
  have l2 := l.add ((l.const_add 1).mul k1.abs)
  simp only [add_zero, abs_zero, mul_zero] at l2
  refine ⟨_, l2, ?_⟩
  filter_upwards [H, h0.eventually_lt_const (show (0 : ℝ) < 2 by norm_num)] with j hj hj2 d hd
  rw [autoc_eq ((stable_iff hγ (hpos j)).mpr hj2) (hpos j)]
  have a := hj d hd 0 0
  have b := hj d hd 0 1
  have t0 : 0 ≤ (d : ℝ) * h j := mul_nonneg (Nat.cast_nonneg d) (hpos j).le
  have s1 : |S γ ((d : ℝ) * h j)| ≤ 1 := by
    have := sq_le_one hγ.le t0
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (C γ ((d : ℝ) * h j))])
  have b' : |(stepM γ (h j) ^ d) 0 1| ≤ 1 + ε j := by
    have : (stepM γ (h j) ^ d) 0 1 = S γ ((d : ℝ) * h j) + ((stepM γ (h j) ^ d) 0 1 - flow γ ((d : ℝ) * h j) 0 1) := by rw [S]; ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add s1 b)
  have e : (stepM γ (h j) ^ d) 0 0 + (stepM γ (h j) ^ d) 0 1 * (cov2 γ (h j) 1 0 / cov2 γ (h j) 0 0) - C γ ((d : ℝ) * h j) =
      ((stepM γ (h j) ^ d) 0 0 - flow γ ((d : ℝ) * h j) 0 0) + (stepM γ (h j) ^ d) 0 1 * (cov2 γ (h j) 1 0 / cov2 γ (h j) 0 0) := by
    rw [C]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add a ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right b' (abs_nonneg _)

end RTS.EpoHeat
