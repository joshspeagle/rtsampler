import RTS.Directional.NoiseLimit.RandomDampingCovariance

/-!
# The limit of the second moments (paper: `thm:noise-limit`)

`limit`: the second moments converge geometrically to one fixed point, which lies between two multiples of the comparison chain.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DampLimit

open DampCov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {h c s q : ℝ}

theorem ee_smul (t : ℝ) (z : E × E) : ee h c (t • z) = t • ee h c z := by
  simp only [ee, Prod.smul_fst, Prod.smul_snd]; module

theorem T_smul (k : E →L[ℝ] E) (t : ℝ) (z : E × E) : T H h c k (t • z) = t • T H h c k z := by
  refine Prod.ext ?_ ?_
  · simp only [T, ee_smul, _root_.map_smul, Prod.smul_fst]; module
  · simp only [T, ee_smul, _root_.map_smul, Prod.smul_fst, Prod.smul_snd]; module

theorem Gs_smul (t : ℝ) (z : E × E) : Gs J V (t • z) = t ^ 2 * Gs J V z := by
  simp only [Gs, Prod.smul_fst, Prod.smul_snd, _root_.map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

theorem T_cont (k : E →L[ℝ] E) : Continuous (T H h c k) := by unfold T ee; fun_prop

theorem Gs_cont : Continuous (Gs J V) := by unfold Gs; fun_prop

theorem Op_cont {F : E × E → ℝ} (hF : Continuous F) : Continuous (Op p K H h c F) := by
  unfold Op; exact continuous_finsetSum _ fun b _ => continuous_const.mul (hF.comp (T_cont _))

theorem Op_sub (F G : E × E → ℝ) (z : E × E) : Op p K H h c (fun z => F z - G z) z = Op p K H h c F z - Op p K H h c G z := by
  simp only [Op, mul_sub, sum_sub_distrib]

theorem Op_add (F G : E × E → ℝ) (z : E × E) : Op p K H h c (fun z => F z + G z) z = Op p K H h c F z + Op p K H h c G z := by
  simp only [Op, mul_add, sum_add_distrib]

theorem Op_mul (t : ℝ) (F : E × E → ℝ) (z : E × E) : Op p K H h c (fun z => t * F z) z = t * Op p K H h c F z := by
  simp only [Op, mul_sum]; exact sum_congr rfl fun b _ => by ring

/-- **Two steps contract.** -/
theorem two_steps [FiniteDimensional ℝ E] (S : Step p K A H J V h c s q) (s0 : 0 < s) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ z, Op p K H h c (Op p K H h c (Gs J V)) z ≤ γ ^ 4 * Gs J V z := by
  let F := Op p K H h c (Op p K H h c (Gs J V))
  have cF : Continuous F := Op_cont (Op_cont Gs_cont)
  have Fs : ∀ (t : ℝ) z, F (t • z) = t ^ 2 * F z := fun t z => by
    simp only [F, Op, T_smul, Gs_smul, mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun b _ => by ring
  have ne : ∀ z ∈ Metric.sphere (0 : E × E) 1, z ≠ 0 := fun z hz h0 => by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; exact zero_ne_one hz
  obtain ⟨κ, κ1, hκ⟩ : ∃ κ < 1, ∀ z ∈ Metric.sphere (0 : E × E) 1, F z / Gs J V z ≤ κ := by
    rcases (Metric.sphere (0 : E × E) 1).eq_empty_or_nonempty with e | e
    · exact ⟨0, zero_lt_one, fun z hz => by rw [e] at hz; exact hz.elim⟩
    · obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : E × E) 1).exists_isMaxOn e
        (cF.continuousOn.div Gs_cont.continuousOn fun z hz => (S.Gs_pos (ne z hz)).ne')
      exact ⟨F y / Gs J V y, (div_lt_one (S.Gs_pos (ne y hy))).mpr (S.strict s0 hχ (ne y hy)), hm⟩
  obtain ⟨k, hk⟩ : ∃ k, k = max κ (1 / 2) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; exact lt_max_of_lt_right (by norm_num)
  have k1 : k < 1 := by rw [hk]; exact max_lt κ1 (by norm_num)
  refine ⟨√√k, by positivity, ?_, fun z => ?_⟩
  · rw [sqrt_lt' one_pos, one_pow, sqrt_lt' one_pos, one_pow]; exact k1
  · rw [show √√k ^ 4 = (√√k ^ 2) ^ 2 by ring, sq_sqrt (sqrt_nonneg _), sq_sqrt k0.le]
    change F z ≤ _
    by_cases hz : z = 0
    · have : z = (0 : ℝ) • z := by rw [hz, smul_zero]
      rw [this, Fs, Gs_smul]; simp
    · have nz := norm_pos_iff.mpr hz
      have m : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : E × E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']
      have a := hκ _ m
      rw [Fs, Gs_smul, mul_div_mul_left _ _ (by positivity), div_le_iff₀ (S.Gs_pos hz)] at a
      exact a.trans (mul_le_mul_of_nonneg_right (hk ▸ le_max_left _ _) (S.Gs_nonneg z))

theorem Op_le (S : Step p K A H J V h c s q) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) (z : E × E) :
    Op p K H h c (Gs J V) z ≤ Gs J V z := by
  have := S.above z
  have := hχ (ee h c z)
  have := (sq_nonneg _).trans (S.V_ge z.2)
  nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) this]

/-- Geometric decay of a sequence of functions. -/
theorem decay (S : Step p K A H J V h c s q) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) {κ δ R D : ℝ}
    (hκ : ∀ z, Op p K H h c (Op p K H h c (Gs J V)) z ≤ κ * Gs J V z) (δ0 : 0 < δ) (R0 : 0 ≤ R) (D0 : 0 ≤ D) (δ1 : δ ≤ 1)
    (hδ : κ < δ ^ 2 ∨ κ ≤ δ ^ 2 ∧ R = 0) {F : ℕ → E × E → ℝ} (F0 : ∀ z, F 0 z ≤ D * Gs J V z)
    (hF : ∀ k z, F (k + 1) z ≤ Op p K H h c (F k) z + R * δ ^ k * Gs J V z) : ∃ C, 0 ≤ C ∧ ∀ k z, F k z ≤ C * δ ^ k * Gs J V z := by
  obtain ⟨C, C0, C1, C2, C3⟩ : ∃ C, 0 ≤ C ∧ D ≤ C ∧ D + R ≤ C * δ ∧ κ * C + 2 * R ≤ C * δ ^ 2 := by
    rcases hδ with a | ⟨a, b⟩
    · have a' : 0 < δ ^ 2 - κ := by linarith
      refine ⟨D + (D + R) / δ + 2 * R / (δ ^ 2 - κ), by positivity, ?_, ?_, ?_⟩
      · have : 0 ≤ (D + R) / δ + 2 * R / (δ ^ 2 - κ) := by positivity
        linarith
      · have : 0 ≤ (D + 2 * R / (δ ^ 2 - κ)) * δ := by positivity
        have e : (D + R) / δ * δ = D + R := by field_simp
        nlinarith
      · have : 0 ≤ (D + (D + R) / δ) * (δ ^ 2 - κ) := by positivity
        have e : 2 * R / (δ ^ 2 - κ) * (δ ^ 2 - κ) = 2 * R := by field_simp
        nlinarith
    · subst b
      refine ⟨D + D / δ, by positivity, ?_, ?_, ?_⟩
      · have : 0 ≤ D / δ := by positivity
        linarith
      · have : 0 ≤ D * δ := by positivity
        have e : D / δ * δ = D := by field_simp
        nlinarith
      · have : 0 ≤ D + D / δ := by positivity
        nlinarith
  refine ⟨C, C0, fun k => ?_⟩
  have G0 := S.Gs_nonneg
  have key : ∀ k, (∀ z, F k z ≤ C * δ ^ k * Gs J V z) ∧ ∀ z, F (k + 1) z ≤ C * δ ^ (k + 1) * Gs J V z := fun k => by
    induction k with
    | zero =>
      refine ⟨fun z => ?_, fun z => ?_⟩
      · rw [pow_zero, mul_one]; exact (F0 z).trans (mul_le_mul_of_nonneg_right C1 (G0 z))
      · refine (hF 0 z).trans ?_
        have a := S.Op_mono F0 z
        rw [Op_mul] at a
        have b := mul_le_mul_of_nonneg_left (Op_le S hχ z) D0
        rw [zero_add, pow_one, pow_zero, mul_one]
        have := mul_le_mul_of_nonneg_right C2 (G0 z)
        linarith
    | succ k ih =>
      refine ⟨ih.2, fun z => ?_⟩
      have dk : 0 ≤ δ ^ k := by positivity
      have a := S.Op_mono (fun y => (hF k y).trans (add_le_add (S.Op_mono ih.1 y) le_rfl)) z
      rw [Op_add, Op_mul] at a
      have a1 : Op p K H h c (Op p K H h c fun z => C * δ ^ k * Gs J V z) z ≤ C * δ ^ k * (κ * Gs J V z) := by
        have : (Op p K H h c fun z => C * δ ^ k * Gs J V z) = fun z => C * δ ^ k * Op p K H h c (Gs J V) z := funext fun z => Op_mul _ _ z
        rw [this, Op_mul]; exact mul_le_mul_of_nonneg_left (hκ z) (by positivity)
      have a2 := mul_le_mul_of_nonneg_left (Op_le S hχ z) (by positivity : 0 ≤ R * δ ^ k)
      have a3 : R * δ ^ (k + 1) * Gs J V z ≤ R * δ ^ k * Gs J V z := by
        refine mul_le_mul_of_nonneg_right ?_ (G0 z)
        rw [pow_succ]; nlinarith [mul_nonneg R0 dk]
      have a4 := hF (k + 1) z
      have a5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C3 dk) (G0 z)
      calc _ ≤ δ ^ k * (κ * C + 2 * R) * Gs J V z := by linarith
        _ ≤ δ ^ k * (C * δ ^ 2) * Gs J V z := a5
        _ = _ := by ring
  exact (key k).1

/-- The fresh noise of one step. `ν e` is the variance that the score noise adds along `e`. -/
noncomputable def Nz (ν : E → ℝ) (h c s : ℝ) (z : E × E) : ℝ := ν (ee h c z) + s ^ 2 * ‖z.2‖ ^ 2

theorem super (S : Step p K A H J V h c s q) {ν : E → ℝ} {a : ℝ} (a1 : 1 ≤ a)
    (up : ∀ e, ν e + a * (chi p K A e / (1 - q / 4)) ≤ a * (2 * ⟪e - A e, e⟫)) {F : E × E → ℝ} (hF : ∀ z, F z ≤ a * Gs J V z) (z : E × E) :
    Op p K H h c F z + Nz ν h c s z ≤ a * Gs J V z := by
  have x := S.Op_mono hF z
  rw [Op_mul] at x
  have y := mul_le_mul_of_nonneg_left (S.above z) (by linarith : 0 ≤ a)
  have u := up (ee h c z)
  have v := S.V_ge z.2
  have w : s ^ 2 * ‖z.2‖ ^ 2 ≤ a * (s ^ 2 * ⟪z.2, V z.2⟫) := by
    have : 0 ≤ s ^ 2 * ⟪z.2, V z.2⟫ := mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans v)
    calc _ ≤ s ^ 2 * ⟪z.2, V z.2⟫ := by gcongr
      _ ≤ _ := by nlinarith
  unfold Nz; linarith

theorem sub (S : Step p K A H J V h c s q) {ν : E → ℝ} {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 - q / 4)
    (lo : ∀ e, a * (2 * ⟪e - A e, e⟫ - chi p K A e) ≤ ν e) {F : E × E → ℝ} (hF : ∀ z, a * Gs J V z ≤ F z) (z : E × E) :
    a * Gs J V z ≤ Op p K H h c F z + Nz ν h c s z := by
  have x := S.Op_mono hF z
  rw [Op_mul] at x
  have y := mul_le_mul_of_nonneg_left (S.below z) a0
  have u := lo (ee h c z)
  have v0 := (sq_nonneg _).trans (S.V_ge z.2)
  have w : a * (s ^ 2 * ⟪z.2, V z.2⟫) ≤ s ^ 2 * ‖z.2‖ ^ 2 := by
    calc _ = s ^ 2 * (a * ⟪z.2, V z.2⟫) := by ring
      _ ≤ s ^ 2 * ((1 - q / 4) * ⟪z.2, V z.2⟫) := by gcongr
      _ ≤ _ := by gcongr; exact S.V_le _
  unfold Nz; linarith

theorem hchi {ν : E → ℝ} (ν0 : ∀ e, 0 ≤ ν e) {a : ℝ} (a1 : 1 ≤ a) (up : ∀ e, ν e + a * (chi p K A e / (1 - q / 4)) ≤ a * (2 * ⟪e - A e, e⟫))
    (e : E) : 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4) := by
  have := up e
  have := ν0 e
  have : 0 ≤ a * (2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) := by linarith
  exact nonneg_of_mul_nonneg_right this (by linarith)

variable {γ : ℝ}

/-- **The fixed point.** `N` is the fresh noise of a step, `F` an upper and `L` a lower solution. -/
theorem fixed_of_bounds (S : Step p K A H J V h c s q) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) (γ0 : 0 < γ)
    (γ1 : γ < 1)
    (hγ : ∀ z, Op p K H h c (Op p K H h c (Gs J V)) z ≤ γ ^ 4 * Gs J V z) {N F L : E × E → ℝ} (N0 : ∀ z, 0 ≤ N z)
        (F0 : ∀ z, 0 ≤ F z)
    (hF : ∀ z, Op p K H h c F z + N z ≤ F z) {D : ℝ} (D0 : 0 ≤ D) (L1 : ∀ z, L z ≤ D * Gs J V z)
    (hL : ∀ z, L z ≤ Op p K H h c L z + N z) :
    ∃ Γ : E × E → ℝ, (∀ z, Γ z = Op p K H h c Γ z + N z) ∧ ∀ z, L z ≤ Γ z ∧ Γ z ≤ F z := by
  let W : (E × E → ℝ) → E × E → ℝ := fun F z => Op p K H h c F z + N z
  let f : ℕ → E × E → ℝ := fun k => W^[k] fun _ => 0
  have fs : ∀ k z, f (k + 1) z = Op p K H h c (f k) z + N z := fun k z => by simp only [f, Function.iterate_succ_apply']; rfl
  have mono : ∀ k z, f k z ≤ f (k + 1) z := fun k => by
    induction k with
    | zero => intro z; rw [fs]; simp only [f, Function.iterate_zero, id, Op, mul_zero, sum_const_zero, zero_add]; exact N0 z
    | succ k ih => intro z; rw [fs k, fs (k + 1)]; exact add_le_add (S.Op_mono ih z) le_rfl
  have ub : ∀ k z, f k z ≤ F z := fun k => by
    induction k with
    | zero => exact F0
    | succ k ih => intro z; rw [fs]; exact (add_le_add (S.Op_mono ih z) le_rfl).trans (hF z)
  let Γ : E × E → ℝ := fun z => ⨆ k, f k z
  have lim : ∀ z, Tendsto (fun k => f k z) atTop (𝓝 (Γ z)) := fun z =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => mono k z) ⟨_, by rintro _ ⟨k, rfl⟩; exact ub k z⟩
  let f' : ℕ → E × E → ℝ := fun k => W^[k] L
  have fs' : ∀ k z, f' (k + 1) z = Op p K H h c (f' k) z + N z := fun k z => by simp only [f', Function.iterate_succ_apply']; rfl
  have lb : ∀ k z, L z ≤ f' k z := fun k => by
    induction k with
    | zero => intro z; exact le_rfl
    | succ k ih => intro z; rw [fs']; exact (hL z).trans (add_le_add (S.Op_mono ih z) le_rfl)
  obtain ⟨C, C0, hC⟩ := decay S hχ (κ := γ ^ 4) (δ := γ) (R := 0) (D := D) hγ γ0 le_rfl D0 γ1.le
    (Or.inl (pow_lt_pow_right_of_lt_one₀ γ0 γ1 (by norm_num))) (F := fun k z => f' k z - f k z)
    (fun z => by simpa [f, f'] using L1 z) fun k z => by rw [fs, fs', Op_sub]; linarith
  refine ⟨Γ, fun z => ?_, fun z => ⟨?_, le_of_tendsto' (lim z) fun k => ub k z⟩⟩
  · refine tendsto_nhds_unique ((lim z).comp (tendsto_add_atTop_nat 1)) ?_
    have : Tendsto (fun k => Op p K H h c (f k) z + N z) atTop (𝓝 (Op p K H h c Γ z + N z)) :=
      (tendsto_finsetSum _ fun b _ => (lim _).const_mul _).add_const _
    exact this.congr fun k => (fs k z).symm
  · have t : Tendsto (fun k => f k z + C * γ ^ k * Gs J V z) atTop (𝓝 (Γ z + C * 0 * Gs J V z)) :=
      (lim z).add (((tendsto_pow_atTop_nhds_zero_of_lt_one γ0.le γ1).const_mul C).mul_const _)
    rw [mul_zero, zero_mul, add_zero] at t
    exact ge_of_tendsto' t fun k => by linarith [lb k z, hC k z]

/-- **Convergence to the fixed point.** `u` are the second moments and `l` the means of the chain. -/
theorem converge_of_fixed (S : Step p K A H J V h c s q) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) (γ0 : 0 < γ)
    (γ1 : γ < 1)
    (hγ : ∀ z, Op p K H h c (Op p K H h c (Gs J V)) z ≤ γ ^ 4 * Gs J V z) {N Γ : E × E → ℝ}
    (hΓ : ∀ z, Γ z = Op p K H h c Γ z + N z) {a : ℝ} (a0 : 0 ≤ a) (Γ0 : ∀ z, |Γ z| ≤ a * Gs J V z) {u l : ℕ → E × E → ℝ}
        {r : B → E × E → ℝ}
    {D : ℝ} (D0 : 0 ≤ D) (hr : ∀ z, ∑ b, p b * r b z ^ 2 ≤ a * Gs J V z) (u0 : ∀ z, |u 0 z| ≤ D * Gs J V z) (l0 : ∀ z, l 0 z ^ 2 ≤
        D * Gs J V z)
    (hl : ∀ k z, l (k + 1) z = ∑ b, p b * l k (T H h c (K b) z))
    (hu : ∀ k z, u (k + 1) z = Op p K H h c (u k) z + N z + 2 * ∑ b, p b * (l k (T H h c (K b) z) * r b z)) :
    ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, |u k z - Γ z| ≤ C * γ ^ k * Gs J V z := by
  have G0 := S.Gs_nonneg
  obtain ⟨M, M0, hM⟩ := decay S hχ (κ := γ ^ 4) (δ := γ ^ 2) (R := 0) (D := D) hγ (by positivity) le_rfl D0
      (pow_le_one₀ γ0.le γ1.le)
    (Or.inr ⟨by rw [← pow_mul], rfl⟩) (F := fun k z => l k z ^ 2) l0 fun k z => by
      rw [hl, zero_mul, zero_mul, add_zero]
      have cs' := sum_mul_sq_le_sq_mul_sq univ (fun b => √(p b)) (fun b => √(p b) * l k (T H h c (K b) z))
      have e1 : ∑ b, √(p b) * (√(p b) * l k (T H h c (K b) z)) = ∑ b, p b * l k (T H h c (K b) z) :=
        sum_congr rfl fun b _ => by rw [← mul_assoc, mul_self_sqrt (S.p0 b)]
      have e2 : ∑ b, √(p b) ^ 2 = 1 := by rw [← S.p1]; exact sum_congr rfl fun b _ => sq_sqrt (S.p0 b)
      have e3 : ∑ b, (√(p b) * l k (T H h c (K b) z)) ^ 2 = Op p K H h c (fun z => l k z ^ 2) z :=
        sum_congr rfl fun b _ => by rw [mul_pow, sq_sqrt (S.p0 b)]
      rw [e1, e2, e3, one_mul] at cs'; exact cs'
  have pert : ∀ k z, |2 * ∑ b, p b * (l k (T H h c (K b) z) * r b z)| ≤ (M + a) * γ ^ k * Gs J V z := fun k z => by
    have gk : 0 < γ ^ k := by positivity
    have x : |2 * ∑ b, p b * (l k (T H h c (K b) z) * r b z)| ≤
        (γ ^ k)⁻¹ * Op p K H h c (fun z => l k z ^ 2) z + γ ^ k * ∑ b, p b * r b z ^ 2 := by
      rw [Op, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
      obtain ⟨x, hx⟩ : ∃ x, x = l k (T H h c (K b) z) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = r b z := ⟨_, rfl⟩
      rw [← hx, ← hy]
      have t : |2 * (x * y)| ≤ (γ ^ k)⁻¹ * x ^ 2 + γ ^ k * y ^ 2 := by
        have e : (γ ^ k)⁻¹ * x ^ 2 + γ ^ k * y ^ 2 - 2 * (x * y) = (γ ^ k)⁻¹ * (x - γ ^ k * y) ^ 2 := by field_simp; ring
        have e' : (γ ^ k)⁻¹ * x ^ 2 + γ ^ k * y ^ 2 + 2 * (x * y) = (γ ^ k)⁻¹ * (x + γ ^ k * y) ^ 2 := by field_simp; ring
        have i1 : 0 ≤ (γ ^ k)⁻¹ * (x - γ ^ k * y) ^ 2 := by positivity
        have i2 : 0 ≤ (γ ^ k)⁻¹ * (x + γ ^ k * y) ^ 2 := by positivity
        rw [abs_le]; constructor <;> linarith
      rw [show 2 * (p b * (x * y)) = p b * (2 * (x * y)) by ring, abs_mul, abs_of_nonneg (S.p0 b)]
      calc _ ≤ p b * ((γ ^ k)⁻¹ * x ^ 2 + γ ^ k * y ^ 2) := mul_le_mul_of_nonneg_left t (S.p0 b)
        _ = _ := by ring
    have y : Op p K H h c (fun z => l k z ^ 2) z ≤ M * (γ ^ 2) ^ k * Gs J V z := by
      have := S.Op_mono (hM k) z
      rw [Op_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (Op_le S hχ z) (by positivity))
    calc _ ≤ (γ ^ k)⁻¹ * (M * (γ ^ 2) ^ k * Gs J V z) + γ ^ k * (a * Gs J V z) := x.trans (add_le_add
          (mul_le_mul_of_nonneg_left y (by positivity)) (mul_le_mul_of_nonneg_left (hr z) gk.le))
      _ = _ := by rw [← pow_mul, mul_comm 2 k, pow_mul]; field_simp
  obtain ⟨C, C0, hC⟩ := decay S hχ (κ := γ ^ 4) (δ := γ) (R := M + a) (D := D + a) hγ γ0 (by linarith) (by linarith) γ1.le
    (Or.inl (pow_lt_pow_right_of_lt_one₀ γ0 γ1 (by norm_num))) (F := fun k z => |u k z - Γ z|)
    (fun z => by
      have := abs_sub (u 0 z) (Γ z)
      have := u0 z
      have := Γ0 z
      linarith) fun k z => by
        have e : u (k + 1) z - Γ z = Op p K H h c (fun z => u k z - Γ z) z + 2 * ∑ b, p b * (l k (T H h c (K b) z) * r b z) := by
          rw [Op_sub, hu, hΓ z]
          have := hΓ z
          linarith
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ (pert k z))
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun b _ => ?_))
        rw [abs_mul, abs_of_nonneg (S.p0 b)]
  exact ⟨C, γ, C0, γ0, γ1, hC⟩

/-- **The fixed point and its bounds.** -/
theorem fixed [FiniteDimensional ℝ E] (S : Step p K A H J V h c s q) (s0 : 0 < s) {ν : E → ℝ} (ν0 : ∀ e, 0 ≤ ν e) {a a' : ℝ} (a1 : 1 ≤ a)
    (up : ∀ e, ν e + a * (chi p K A e / (1 - q / 4)) ≤ a * (2 * ⟪e - A e, e⟫)) (a0' : 0 ≤ a') (a1' : a' ≤ 1 - q / 4)
    (lo : ∀ e, a' * (2 * ⟪e - A e, e⟫ - chi p K A e) ≤ ν e) :
    ∃ Γ : E × E → ℝ, (∀ z, Γ z = Op p K H h c Γ z + Nz ν h c s z) ∧ ∀ z, a' * Gs J V z ≤ Γ z ∧ Γ z ≤ a * Gs J V z := by
  have hχ := hchi ν0 a1 up
  obtain ⟨γ, γ0, γ1, hγ⟩ := two_steps S s0 hχ
  exact fixed_of_bounds S hχ γ0 γ1 hγ (fun z => add_nonneg (ν0 _) (by positivity)) (fun z => mul_nonneg (by linarith) (S.Gs_nonneg z))
    (super S a1 up fun _ => le_rfl) a0' (fun _ => le_rfl) (sub S a0' a1' lo fun _ => le_rfl)

/-- **Convergence with a decaying mean.** `u` are the second moments and `l` the means. -/
theorem converge [FiniteDimensional ℝ E] (S : Step p K A H J V h c s q) (s0 : 0 < s) {ν : E → ℝ} (ν0 : ∀ e, 0 ≤ ν e) {a : ℝ} (a1 : 1 ≤ a)
    (up : ∀ e, ν e + a * (chi p K A e / (1 - q / 4)) ≤ a * (2 * ⟪e - A e, e⟫)) {Γ : E × E → ℝ}
    (hΓ : ∀ z, Γ z = Op p K H h c Γ z + Nz ν h c s z) (Γ0 : ∀ z, |Γ z| ≤ a * Gs J V z) {u l : ℕ → E × E → ℝ} {r : B → E → ℝ} {D : ℝ} (D0 : 0 ≤ D)
    (hr : ∀ e, ∑ b, p b * r b e ^ 2 = ν e) (u0 : ∀ z, |u 0 z| ≤ D * Gs J V z) (l0 : ∀ z, l 0 z ^ 2 ≤ D * Gs J V z)
    (hl : ∀ k z, l (k + 1) z = ∑ b, p b * l k (T H h c (K b) z))
    (hu : ∀ k z, u (k + 1) z = Op p K H h c (u k) z + Nz ν h c s z + 2 * ∑ b, p b * (l k (T H h c (K b) z) * r b (ee h c z))) :
    ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, |u k z - Γ z| ≤ C * γ ^ k * Gs J V z := by
  have hχ := hchi ν0 a1 up
  obtain ⟨γ, γ0, γ1, hγ⟩ := two_steps S s0 hχ
  have G0 := S.Gs_nonneg
  have νG : ∀ z, ν (ee h c z) ≤ a * Gs J V z := fun z => by
    have x := super S a1 up (F := fun _ => 0) (fun z => mul_nonneg (by linarith) (G0 z)) z
    simp only [Op, mul_zero, sum_const_zero, zero_add, Nz] at x
    have : 0 ≤ s ^ 2 * ‖z.2‖ ^ 2 := by positivity
    linarith
  exact converge_of_fixed S hχ γ0 γ1 hγ hΓ (by linarith) Γ0 (r := fun b z => r b (ee h c z)) D0 (fun z => (hr _).trans_le (νG z)) u0 l0 hl hu

end RTS.DampLimit
