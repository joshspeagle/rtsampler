import RTS.Dynamics.Step.LyapunovOneStep

/-!
# Smooth coefficients of the kick (`lem:unif-step`, used for `thm:uniform`)

The kick by a vector `w` uses `sinh |w| / |w|` and `(cosh |w| - 1) / |w|²`. Both are entire functions of `|w|²`, so the kick has
second-order expansions whose constants do not degenerate as the kick tends to zero.
-/

open Real Filter Topology Set FormalMultilinearSeries

namespace RTS.DstarSmooth

open LyapunovStep

/-! ### Second-order expansions on a compact convex set -/

theorem expand_on {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {U K : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hK : IsCompact K) (hc : Convex ℝ K) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ K, |f a| ≤ C ∧ ∃ L : V →L[ℝ] ℝ, ‖L‖ ≤ C ∧ ∀ b ∈ K, |f b - f a - L (b - a)| ≤ C * ‖b - a‖ ^ 2 := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨A, hA⟩ := (h1.mono hKU).exists_lipschitzOnWith one_ne_zero hc hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (h1.continuousOn.mono hKU)
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  refine ⟨max (A : ℝ) (max B B'), le_max_of_le_left A.2, fun a ha =>
    ⟨(hB' a ha).trans ((le_max_right _ _).trans (le_max_right _ _)), fderiv ℝ f a,
      (hB a ha).trans ((le_max_left _ _).trans (le_max_right _ _)), fun b hb => ?_⟩⟩
  have hs : segment ℝ a b ⊆ K := hc.segment_subset ha hb
  have key := (convex_segment (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (f' := fderiv ℝ f)
    (φ := fderiv ℝ f a) (C := A * ‖b - a‖) (x := a) (y := b) (fun x hx => ?_) (fun x hx => ?_) (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  · rw [Real.norm_eq_abs] at key
    refine key.trans ?_
    rw [mul_assoc, ← sq]
    gcongr
    exact le_max_left _ _
  · exact ((hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hKU (hs hx)))).hasFDerivAt.hasFDerivWithinAt
  · have h2 := hA.dist_le_mul x (hs hx) a ha
    rw [dist_eq_norm, dist_eq_norm] at h2
    refine h2.trans ?_
    gcongr
    have := segment_subset_closedBall_left a b hx
    rwa [Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, ← norm_neg (a - b), neg_sub] at this

/-- The same in two variables. -/
theorem expand_two {f : ℝ × ℝ → ℝ} {U K : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hK : IsCompact K) (hc : Convex ℝ K) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ K, |f a| ≤ C ∧ ∃ l m : ℝ, |l| ≤ C ∧ |m| ≤ C ∧ ∀ b ∈ K,
      |f b - f a - (l * (b.1 - a.1) + m * (b.2 - a.2))| ≤ C * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
  obtain ⟨C, C0, H⟩ := expand_on hU hf hK hc hKU
  refine ⟨C, C0, fun a ha => ⟨(H a ha).1, ?_⟩⟩
  obtain ⟨L, hL, h⟩ := (H a ha).2
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  refine ⟨L (1, 0), L (0, 1), ?_, ?_, fun b hb => ?_⟩
  · have := L.le_opNorm (1, 0); rw [n1, mul_one] at this; exact this.trans hL
  · have := L.le_opNorm (0, 1); rw [n2, mul_one] at this; exact this.trans hL
  have e : L (b - a) = L (1, 0) * (b.1 - a.1) + L (0, 1) * (b.2 - a.2) := by
    have : b - a = (b.1 - a.1) • ((1 : ℝ), (0 : ℝ)) + (b.2 - a.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [← e]
  refine (h b hb).trans (mul_le_mul_of_nonneg_left ?_ C0)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_cases |b.1 - a.1| |b.2 - a.2| with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, sq_abs]
  · linarith [sq_nonneg (b.2 - a.2)]
  · linarith [sq_nonneg (b.1 - a.1)]

/-! ### The entire functions `∑ xⁿ / (2n + k)!` -/

open scoped Nat

noncomputable def co (k n : ℕ) : ℝ := ((2 * n + k)! : ℝ)⁻¹
/-- `S 1 x = sinh √x / √x` and `S 2 x = (cosh √x - 1) / x` for `x > 0`. -/
noncomputable def S (k : ℕ) (x : ℝ) : ℝ := ofScalarsSum (E := ℝ) (co k) x

theorem S_eq (k : ℕ) (x : ℝ) : S k x = ∑' n, x ^ n / ((2 * n + k)! : ℝ) := by
  rw [S, ofScalarsSum_eq_tsum]
  exact tsum_congr fun n => by rw [co, smul_eq_mul]; field_simp

theorem radius_top (k : ℕ) : (ofScalars ℝ (co k)).radius = ⊤ := by
  refine ofScalars_radius_eq_top_of_tendsto ℝ (co k) (.of_forall fun n => by unfold co; positivity) ?_
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) lim
  have f0 : (0 : ℝ) < (2 * n + k)! := by positivity
  have e : ((2 * n.succ + k)! : ℝ) = (2 * n + k + 2) * ((2 * n + k + 1) * (2 * n + k)!) := by
    rw [show 2 * n.succ + k = (2 * n + k) + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [co, co, norm_inv, norm_inv, Real.norm_of_nonneg f0.le, Real.norm_of_nonneg (by positivity), e]
  have n0 : (0 : ℝ) ≤ n := by positivity
  have k0 : (0 : ℝ) ≤ k := by positivity
  rw [div_inv_eq_mul, le_div_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, div_le_one (by positivity)]
  have : ((n : ℝ) + 1) ≤ (2 * n + k + 2) * (2 * n + k + 1) := by nlinarith [mul_nonneg n0 k0, mul_nonneg n0 n0, mul_nonneg k0 k0]
  calc ((2 * n + k)! : ℝ) * (n + 1) ≤ (2 * n + k)! * ((2 * n + k + 2) * (2 * n + k + 1)) := by gcongr
    _ = _ := by ring

theorem contDiff_S (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (S k) := by
  refine AnalyticOnNhd.contDiff ?_
  have h := ((ofScalars ℝ (co k)).hasFPowerSeriesOnBall (by rw [radius_top]; exact ENNReal.zero_lt_top)).analyticOnNhd
  rw [radius_top] at h
  intro x _
  exact h x (by simp)

theorem S_at_zero (k : ℕ) : S k 0 = 1 / (k ! : ℝ) := by
  rw [S_eq, tsum_eq_single 0 fun n hn => by simp [hn]]; simp

theorem S_one {x : ℝ} (hx : 0 < x) : S 1 x = a1 x := by
  have h := (hasSum_sinh √x).tsum_eq
  have e : ∀ n : ℕ, √x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) = √x * (x ^ n / ((2 * n + 1)! : ℝ)) := fun n => by
    rw [pow_succ, pow_mul, sq_sqrt hx.le]; ring
  simp only [e, tsum_mul_left] at h
  rw [S_eq, a1, ← h, mul_div_cancel_left₀ _ (sqrt_pos.mpr hx).ne']

theorem S_two {x : ℝ} (hx : 0 < x) : S 2 x = a2 x := by
  have h := ((hasSum_nat_add_iff' 1).mpr (hasSum_cosh √x)).tsum_eq
  have e : ∀ n : ℕ, √x ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ) = x * (x ^ n / ((2 * n + 2)! : ℝ)) := fun n => by
    rw [pow_mul, sq_sqrt hx.le, pow_succ, show 2 * (n + 1) = 2 * n + 2 by ring]; ring
  simp only [e, tsum_mul_left] at h
  rw [S_eq, a2, eq_div_iff hx.ne', mul_comm, h]
  simp

/-! ### The normalizer and the two components -/

noncomputable def Zt (w x : ℝ) : ℝ := 1 + x * S 2 x + w * S 1 x
/-- The coefficient of the old direction. -/
noncomputable def At (w x : ℝ) : ℝ := (Zt w x)⁻¹
/-- The coefficient of the kick vector. -/
noncomputable def Bt (w x : ℝ) : ℝ := (S 1 x + S 2 x * w) * (Zt w x)⁻¹

theorem Zt_zero : Zt 0 0 = 1 := by simp [Zt]

theorem Zt_pos {w x : ℝ} (h : w ^ 2 ≤ x) : 0 < Zt w x := by
  rcases (sq_nonneg w).trans h |>.eq_or_lt with h0 | h0
  · have : w = 0 := by rw [← h0] at h; exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg w))
    rw [this, ← h0, Zt_zero]; exact one_pos
  · have s0 := sqrt_pos.mpr h0
    have sh := sinh_pos_iff.mpr s0
    have hw : -√x ≤ w := (abs_le.mp (abs_le_sqrt h)).1
    have e2 : 1 + x * a2 x = cosh √x := by rw [a2]; field_simp; ring
    have e1 : √x * a1 x = sinh √x := by rw [a1]; field_simp
    have a0 : 0 < a1 x := by rw [a1]; positivity
    have := mul_le_mul_of_nonneg_right hw a0.le
    have := sinh_lt_cosh √x
    rw [Zt, S_one h0, S_two h0, e2]; linarith

def KM (M : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ M}

theorem isCompact_KM (M : ℝ) : IsCompact (KM M) := by
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-(M + 1)) (M + 1) ×ˢ Icc 0 M)).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ M} := isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter h2
  · rintro ⟨w, x⟩ ⟨h1, h2⟩
    simp only at h1 h2
    have x0 := (sq_nonneg w).trans h1
    have := abs_le.mp (abs_le_of_sq_le_sq (by nlinarith : w ^ 2 ≤ (M + 1) ^ 2) (by linarith))
    exact ⟨⟨this.1, this.2⟩, x0, h2⟩

theorem convex_KM (M : ℝ) : Convex ℝ (KM M) := by
  have h1 : Convex ℝ {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧ p.1 ^ 2 ≤ p.2} :=
    (even_two.convexOn_pow : ConvexOn ℝ univ fun x : ℝ => x ^ 2).convex_epigraph
  have h2 : Convex ℝ {p : ℝ × ℝ | p.2 ≤ M} := (convex_Iic M).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have e : KM M = {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧ p.1 ^ 2 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ M} := by ext p; simp [KM]
  rw [e]; exact h1.inter h2

theorem contDiff_Zt : ContDiff ℝ 2 fun p : ℝ × ℝ => Zt p.1 p.2 := by
  have s1 : ContDiff ℝ 2 fun p : ℝ × ℝ => S 1 p.2 := (contDiff_S 1).comp contDiff_snd
  have s2 : ContDiff ℝ 2 fun p : ℝ × ℝ => S 2 p.2 := (contDiff_S 2).comp contDiff_snd
  unfold Zt; fun_prop

theorem isOpen_ne : IsOpen {p : ℝ × ℝ | Zt p.1 p.2 ≠ 0} :=
  isOpen_ne_fun contDiff_Zt.continuous continuous_const

theorem KM_sub (M : ℝ) : KM M ⊆ {p : ℝ × ℝ | Zt p.1 p.2 ≠ 0} := fun _ h => (Zt_pos h.1).ne'

theorem contDiffOn_At : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => At p.1 p.2) {p | Zt p.1 p.2 ≠ 0} :=
  contDiff_Zt.contDiffOn.inv fun _ h => h

theorem contDiffOn_Bt : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Bt p.1 p.2) {p | Zt p.1 p.2 ≠ 0} := by
  have s1 : ContDiff ℝ 2 fun p : ℝ × ℝ => S 1 p.2 := (contDiff_S 1).comp contDiff_snd
  have s2 : ContDiff ℝ 2 fun p : ℝ × ℝ => S 2 p.2 := (contDiff_S 2).comp contDiff_snd
  have : ContDiff ℝ 2 fun p : ℝ × ℝ => S 1 p.2 + S 2 p.2 * p.1 := by fun_prop
  exact this.contDiffOn.mul contDiffOn_At

/-- Second-order expansions of both coefficients, uniformly over kicks of bounded size. -/
theorem expand_AB (M : ℝ) : ∃ C, 1 ≤ C ∧ ∀ w₀ x₀ : ℝ, w₀ ^ 2 ≤ x₀ → x₀ ≤ M → |At w₀ x₀| ≤ C ∧ |Bt w₀ x₀| ≤ C ∧
    ∃ l m l' m' : ℝ, |l| ≤ C ∧ |m| ≤ C ∧ |l'| ≤ C ∧ |m'| ≤ C ∧ ∀ w x : ℝ, w ^ 2 ≤ x → x ≤ M →
      |At w x - At w₀ x₀ - (l * (w - w₀) + m * (x - x₀))| ≤ C * ((w - w₀) ^ 2 + (x - x₀) ^ 2) ∧
      |Bt w x - Bt w₀ x₀ - (l' * (w - w₀) + m' * (x - x₀))| ≤ C * ((w - w₀) ^ 2 + (x - x₀) ^ 2) := by
  obtain ⟨C₁, c1, H1⟩ := expand_two isOpen_ne contDiffOn_At (isCompact_KM M) (convex_KM M) (KM_sub M)
  obtain ⟨C₂, c2, H2⟩ := expand_two isOpen_ne contDiffOn_Bt (isCompact_KM M) (convex_KM M) (KM_sub M)
  refine ⟨C₁ + C₂ + 1, by linarith, fun w₀ x₀ h1 h2 => ?_⟩
  obtain ⟨a1, l, m, a2, a3, a4⟩ := H1 (w₀, x₀) ⟨h1, h2⟩
  obtain ⟨b1, l', m', b2, b3, b4⟩ := H2 (w₀, x₀) ⟨h1, h2⟩
  refine ⟨a1.trans (by linarith), b1.trans (by linarith), l, m, l', m', by linarith, by linarith, by linarith, by linarith,
    fun w x h3 h4 => ⟨(a4 (w, x) ⟨h3, h4⟩).trans ?_, (b4 (w, x) ⟨h3, h4⟩).trans ?_⟩⟩
  · gcongr; linarith
  · gcongr; linarith

end RTS.DstarSmooth
