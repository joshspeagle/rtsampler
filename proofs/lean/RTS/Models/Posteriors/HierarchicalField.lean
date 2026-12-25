import RTS.Models.Posteriors.NormalPriorBlocks

/-!
# The descent field of hierarchical models

The parameters are effects of two kinds, `μ a` and `z r`, and the logarithms `τ g` of the scales. The field is
`F = (μ, z, ε clip(τ) / (1 + b |(μ, z)|))` with `clip t = max(-1, min(1, t))`. The centered model `MdlHierCentered` uses `ε = 1` and
`b = 0`. The non-centered model `MdlHier` uses a small `ε` and `b = 1`.
* `lip`, `grow`: the field is Lipschitz, and `⟪x, F x⟫` tends to infinity.
* `model_hier`: a potential `Φ` plus independent normal priors is a model if the derivative of `Φ` along `F` is bounded below.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlHierField

open MdlDefs MdlNetBase MdlNetBlock MdlNetPrior

/-- Effects `μ` with the index set `A`, effects `z` with the index set `R`, and logarithms `τ` of scales with the index set `G`. -/
abbrev Par (A R G : Type*) := EuclideanSpace ℝ (A ⊕ R ⊕ G)

variable {A R G : Type*}

/-- The effects `μ`. -/
def mu (x : Par A R G) (a : A) : ℝ := x (.inl a)

/-- The effects `z`. -/
def ze (x : Par A R G) (r : R) : ℝ := x (.inr (.inl r))

/-- The logarithms of the scales. -/
def ta (x : Par A R G) (g : G) : ℝ := x (.inr (.inr g))

/-- `t` limited to the interval from `-1` to `1`. -/
noncomputable def clip (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem clip_eq (t : ℝ) : clip t = (max 1 |t|)⁻¹ * t := by
  unfold clip
  rcases le_total 1 t with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num), abs_of_nonneg (by linarith), max_eq_right h, inv_mul_cancel₀ (by linarith)]
  · rcases le_total (-1) t with h' | h'
    · rw [min_eq_right h, max_eq_right h', max_eq_left (abs_le.2 ⟨h', h⟩), inv_one, one_mul]
    · rw [min_eq_right h, max_eq_left h', abs_of_nonpos (by linarith), max_eq_right (by linarith), inv_mul_eq_div,
        div_neg, div_self (by linarith)]

theorem abs_clip (t : ℝ) : |clip t| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_lip (s t : ℝ) : |clip s - clip t| ≤ |s - t| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem clip_mul (t : ℝ) : |t| - 1 ≤ clip t * t := by
  rw [clip_eq, mul_assoc, ← abs_mul_abs_self t]
  rcases le_total 1 |t| with h | h
  · rw [max_eq_right h, ← mul_assoc, inv_mul_cancel₀ (by linarith)]; linarith
  · nlinarith [abs_nonneg t, inv_nonneg.2 (zero_le_one.trans (le_max_left 1 |t|)), mul_nonneg (abs_nonneg t) (abs_nonneg t),
      mul_nonneg (inv_nonneg.2 (zero_le_one.trans (le_max_left 1 |t|))) (mul_nonneg (abs_nonneg t) (abs_nonneg t))]

/-- The number of the block: the effects form the block `1` and the scales the block `0`. -/
def lay : A ⊕ R ⊕ G → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => 0)

theorem lay_le (j : A ⊕ R ⊕ G) : lay j ≤ 1 := by rcases j with a | r | g <;> simp [lay]

variable [Fintype A] [Fintype R] [Fintype G]

/-- The effects alone: the logarithms of the scales are replaced by zero. -/
noncomputable def eff : Par A R G →L[ℝ] Par A R G := blk lay 1

theorem eff_le (x : Par A R G) : ‖eff x‖ ≤ ‖x‖ := (blocks lay_le).norm_le le_rfl x

/-- The prior of the parameters as three sums: effects `μ`, effects `z`, and logarithms of the scales. -/
theorem nprior_par (m v : A → ℝ) (m' v' : R → ℝ) (t w : G → ℝ) (x : Par A R G) :
    nprior (Sum.elim m (Sum.elim m' t)) (Sum.elim v (Sum.elim v' w)) x =
      ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, (ze x r - m' r) ^ 2 / (2 * v' r) + ∑ g, (ta x g - t g) ^ 2 / (2 * w g) := by
  simp only [nprior, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mu, ze, ta]
  ring

theorem mu_le (x : Par A R G) (a : A) : |mu x a| ≤ ‖eff x‖ := coord_le (eff x) (.inl a)

theorem ze_le (x : Par A R G) (r : R) : |ze x r| ≤ ‖eff x‖ := coord_le (eff x) (.inr (.inl r))

variable (ε b : ℝ)

/-- **The field** `(μ, z, ε clip(τ) / (1 + b |(μ, z)|))`. -/
noncomputable def hfld (x : Par A R G) : Par A R G :=
  WithLp.toLp 2 (Sum.elim (mu x) (Sum.elim (ze x) fun g => ε * clip (ta x g) / (1 + b * ‖eff x‖)))

/-- The field multiplies the coordinate `j` by this number between `0` and `1`. -/
noncomputable def mlt (x : Par A R G) : A ⊕ R ⊕ G → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun g => ε / (1 + b * ‖eff x‖) * (max 1 |ta x g|)⁻¹)

theorem hfld_eq (x : Par A R G) (j : A ⊕ R ⊕ G) : hfld ε b x j = mlt ε b x j * x j := by
  rcases j with a | r | g
  · simp [hfld, mlt, mu]
  · simp [hfld, mlt, ze]
  · simp only [hfld, mlt, Sum.elim_inr, clip_eq]
    change _ = ε / (1 + b * ‖eff x‖) * (max 1 |ta x g|)⁻¹ * ta x g
    ring

variable {ε b} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (b0 : 0 ≤ b)
include ε0 b0

theorem fac_pos (x : Par A R G) : 0 < ε / (1 + b * ‖eff x‖) := by positivity

include ε1

theorem fac_le (x : Par A R G) : ε / (1 + b * ‖eff x‖) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : 0 ≤ b * ‖eff x‖ := by positivity
  linarith

theorem mlt_mem (x : Par A R G) (j : A ⊕ R ⊕ G) : 0 ≤ mlt ε b x j ∧ mlt ε b x j ≤ 1 := by
  rcases j with a | r | g
  · simp [mlt]
  · simp [mlt]
  · have h1 := fac_pos ε0 b0 x
    have h2 := fac_le ε0 ε1 b0 x
    have h3 : (max 1 |ta x g|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    have h4 : 0 ≤ (max 1 |ta x g|)⁻¹ := inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
    exact ⟨mul_nonneg h1.le h4, mul_le_one₀ h2 h4 h3⟩

omit ε0 ε1 b0 in
theorem inner_hfld (x : Par A R G) : ⟪x, hfld ε b x⟫ = ∑ j, mlt ε b x j * x j ^ 2 := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [hfld_eq]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem hfld_size (x : Par A R G) : ‖hfld ε b x‖ ^ 2 ≤ ⟪x, hfld ε b x⟫ := by
  rw [inner_hfld, EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨h1, h2⟩ := mlt_mem ε0 ε1 b0 x j
  rw [hfld_eq, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- **The field is Lipschitz.** -/
theorem lip : ∃ ℓ : ℝ, ∀ x y : Par A R G, ‖hfld ε b x - hfld ε b y‖ ≤ ℓ * ‖x - y‖ := by
  have h : ∀ (j : A ⊕ R ⊕ G) (x y : Par A R G), |hfld ε b x j - hfld ε b y j| ≤ (1 + b) * ‖x - y‖ := fun j x y => by
    have h0 : |x j - y j| ≤ ‖x - y‖ := coord_le (x - y) j
    have n0 := norm_nonneg (x - y)
    rcases j with a | r | g
    · exact h0.trans (by nlinarith)
    · exact h0.trans (by nlinarith)
    · change |ε * clip (ta x g) / (1 + b * ‖eff x‖) - ε * clip (ta y g) / (1 + b * ‖eff y‖)| ≤ _
      have p : 0 < 1 + b * ‖eff x‖ := by positivity
      have q : 0 < 1 + b * ‖eff y‖ := by positivity
      have h1 : |clip (ta x g) - clip (ta y g)| ≤ ‖x - y‖ := (clip_lip _ _).trans h0
      have h2 : |‖eff y‖ - ‖eff x‖| ≤ ‖x - y‖ := by
        rw [abs_sub_comm]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [← map_sub]; exact eff_le _
      have e : ε * clip (ta x g) / (1 + b * ‖eff x‖) - ε * clip (ta y g) / (1 + b * ‖eff y‖) =
          ε * ((clip (ta x g) - clip (ta y g)) / (1 + b * ‖eff x‖) +
            clip (ta y g) * (b * (‖eff y‖ - ‖eff x‖)) / ((1 + b * ‖eff x‖) * (1 + b * ‖eff y‖))) := by
        field_simp; ring
      have h3 : |(clip (ta x g) - clip (ta y g)) / (1 + b * ‖eff x‖)| ≤ ‖x - y‖ := by
        rw [abs_div, abs_of_pos p]
        exact (div_le_self (abs_nonneg _) (by nlinarith [mul_nonneg b0 (norm_nonneg (eff x))])).trans h1
      have h4 : |clip (ta y g) * (b * (‖eff y‖ - ‖eff x‖)) / ((1 + b * ‖eff x‖) * (1 + b * ‖eff y‖))| ≤ b * ‖x - y‖ := by
        rw [abs_div, abs_of_pos (mul_pos p q)]
        refine (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (by nlinarith [mul_nonneg b0 (norm_nonneg (eff x))])
          (by nlinarith [mul_nonneg b0 (norm_nonneg (eff y))]))).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg b0]
        exact (mul_le_of_le_one_left (by positivity) (abs_clip _)).trans (mul_le_mul_of_nonneg_left h2 b0)
      rw [e, abs_mul, abs_of_pos ε0]
      refine (mul_le_of_le_one_left (abs_nonneg _) ε1).trans ((abs_add_le _ _).trans ?_)
      linarith
  refine ⟨Fintype.card (A ⊕ R ⊕ G) * (1 + b), fun x y => (norm_le_sum _).trans ?_⟩
  refine (sum_le_sum fun j _ => h j x y).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **`⟪x, F x⟫` tends to infinity.** -/
theorem grow : ∀ K, ∃ B, ∀ x : Par A R G, ⟪x, hfld ε b x⟫ ≤ K → ‖x‖ ≤ B := by
  intro K
  refine ⟨Fintype.card (A ⊕ R ⊕ G) * (1 + |K| + (1 + b * (1 + |K|)) * |K| / ε), fun x hx => ?_⟩
  rw [inner_hfld] at hx
  have t0 : ∀ j ∈ (univ : Finset (A ⊕ R ⊕ G)), 0 ≤ mlt ε b x j * x j ^ 2 := fun j _ =>
    mul_nonneg (mlt_mem ε0 ε1 b0 x j).1 (sq_nonneg _)
  have K1 := hx.trans (le_abs_self K)
  have one : ∀ j, mlt ε b x j * x j ^ 2 ≤ |K| := fun j => (single_le_sum t0 (mem_univ j)).trans K1
  have p0 : 0 ≤ (1 + b * (1 + |K|)) * |K| / ε := by positivity
  have he : ‖eff x‖ ≤ 1 + |K| := by
    have h1 : ‖eff x‖ ^ 2 ≤ |K| := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (sum_le_sum fun j _ => ?_).trans K1
      rcases j with a | r | g
      · simp [eff, lay, mlt]
      · simp [eff, lay, mlt]
      · have := t0 (.inr (.inr g)) (mem_univ _)
        simpa [eff, lay] using this
    nlinarith [norm_nonneg (eff x), abs_nonneg K]
  have hc : ∀ j ∈ (univ : Finset (A ⊕ R ⊕ G)), |x j| ≤ 1 + |K| + (1 + b * (1 + |K|)) * |K| / ε := fun j _ => by
    rcases j with a | r | g
    · exact ((mu_le x a).trans he).trans (le_add_of_nonneg_right p0)
    · exact ((ze_le x r).trans he).trans (le_add_of_nonneg_right p0)
    · have h1 := one (.inr (.inr g))
      have e : mlt ε b x (.inr (.inr g)) * x (.inr (.inr g)) ^ 2 = ε / (1 + b * ‖eff x‖) * (clip (ta x g) * ta x g) := by
        rw [clip_eq]
        change ε / (1 + b * ‖eff x‖) * (max 1 |ta x g|)⁻¹ * ta x g ^ 2 = _
        ring
      have h2 := clip_mul (ta x g)
      have h3 : 0 < ε / (1 + b * ‖eff x‖) := fac_pos ε0 b0 x
      rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      have h4 : |K| * (1 + b * ‖eff x‖) ≤ |K| * (1 + b * (1 + |K|)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg K)
      have h5 : clip (ta x g) * ta x g ≤ (1 + b * (1 + |K|)) * |K| / ε := by
        rw [le_div_iff₀ ε0]; linarith
      change |ta x g| ≤ _
      linarith [abs_nonneg K]
  refine (norm_le_sum x).trans ((sum_le_sum hc).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Hierarchical models.** A potential `Φ` plus independent normal priors is a model if `Φ` does not decrease along the field by more than
a constant. -/
theorem model_hier {m v : A ⊕ R ⊕ G → ℝ} (v0 : ∀ j, 0 < v j) {Φ : Par A R G → ℝ}
    (sm : Sm (fun x => Φ x + nprior m v x) fun x => Φ x + nprior m v x) (one : ∀ x, 1 ≤ Φ x + nprior m v x) {ρ C D : ℝ} (ρ0 : 0 < ρ)
    (low : ∀ x, ρ * ‖x‖ ^ 2 ≤ Φ x + nprior m v x + C) (dΦ : Differentiable ℝ Φ)
    (desc : ∀ x, -D ≤ fderiv ℝ Φ x (hfld ε b x)) : Model (fun x => Φ x + nprior m v x) (hfld ε b) := by
  obtain ⟨ρ', C', ρ0', -, -, h2⟩ := nprior_desc m v0
  have C1 := le_abs_self C
  have C2 := le_abs_self C'
  have D1 := le_abs_self D
  have C3 := abs_nonneg C
  have C4 := abs_nonneg C'
  have D2 := abs_nonneg D
  refine model_of sm one (c := min ρ ρ') (C := |C| + |C'| + |D|) (lt_min ρ0 ρ0') (fun x => ?_) (lip ε0 ε1 b0)
    (hfld_size ε0 ε1 b0) (grow ε0 ε1 b0) fun x => ?_
  · have := mul_le_mul_of_nonneg_right (min_le_left ρ ρ') (sq_nonneg ‖x‖)
    linarith [low x]
  · have h3 := h2 x (hfld ε b x) (mlt ε b x) (mlt_mem ε0 ε1 b0 x) (hfld_eq ε b x)
    rw [← inner_hfld] at h3
    have h4 : 0 ≤ ⟪x, hfld ε b x⟫ := (sq_nonneg _).trans (hfld_size ε0 ε1 b0 x)
    have h5 := mul_le_mul_of_nonneg_right (min_le_right ρ ρ') h4
    rw [fderiv_fun_add (dΦ x) ((temp_nprior m v).1.differentiable (by simp) x)]
    change _ ≤ fderiv ℝ Φ x (hfld ε b x) + fderiv ℝ (nprior m v) x (hfld ε b x) + _
    linarith [desc x]

end RTS.MdlHierField
