import RTS.Dynamics.GaussianEnergy.MartsEnergyError

/-!
# A tagged coordinate along a trajectory (paper: `res:radial-chain`)

Along DKD steps on `N(0, I_D)` with `h_⊥ = ℓ D^{-1/4}` the pair `(e·x, √D e·u)` rotates by the orbital angle, for every fixed
vector `e`, up to a relative error `O(D^{-1/4})` that is uniform over `|V₀| ≤ D^{1/8}/2` (`tag_uniform`).
-/

open Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.LargeTag

open Sampler GaussianStart RadialStep Trajectory MartsLimit

/-! ### Scalar estimates -/

theorem hyp_bounds {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    |sinh δ - δ| ≤ δ ^ 2 * δ ∧ 0 ≤ cosh δ - 1 ∧ cosh δ - 1 ≤ δ ^ 2 ∧ 0 ≤ sinh δ ∧ sinh δ ≤ 2 * δ := by
  obtain ⟨a, b⟩ := sinh_cosh_bounds (x := δ) (by rwa [abs_of_pos h0])
  rw [abs_of_pos h0] at a b
  have p2 : 0 < δ ^ 2 := by positivity
  have p3 : δ ^ 3 ≤ δ := by nlinarith
  have p4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith
  have p5 : δ ^ 5 ≤ δ ^ 3 := by nlinarith [pow_pos h0 3]
  have p6 : 0 < δ ^ 3 := by positivity
  have c1 := one_le_cosh δ
  have s0 := (sinh_pos_iff.mpr h0).le
  rw [abs_le] at a b
  refine ⟨?_, by linarith, by linarith [b.2], s0, by linarith [a.2]⟩
  rw [abs_le]; constructor <;> nlinarith [a.1, a.2]

/-- The two coefficients of a kick. -/
theorem kick_coeff {a δ w : ℝ} (h0 : 0 < δ) (h1 : δ ≤ a) (hw : |w| ≤ a) (ha : a ≤ 1 / 4) :
    |(cosh δ - w * sinh δ)⁻¹ - 1| ≤ 6 * a ^ 2 ∧ |(sinh δ - (cosh δ - 1) * w) / δ - 1| ≤ 2 * a ^ 2 := by
  obtain ⟨s1, c0, c1, s0, s2⟩ := hyp_bounds h0 (by linarith)
  have a0 : 0 < a := h0.trans_le h1
  have d2 : δ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h0.le h1 2
  have w0 := abs_nonneg w
  have k1 : |w * sinh δ| ≤ 2 * a ^ 2 := by
    rw [abs_mul, abs_of_nonneg s0]
    calc |w| * sinh δ ≤ a * (2 * a) := mul_le_mul hw (s2.trans (by linarith)) s0 a0.le
      _ = _ := by ring
  have z1 : |cosh δ - w * sinh δ - 1| ≤ 3 * a ^ 2 := by
    rw [abs_le] at k1 ⊢; constructor <;> linarith [k1.1, k1.2]
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have z2 : 1 / 2 ≤ cosh δ - w * sinh δ := by linarith [(abs_le.mp z1).1]
  constructor
  · have e : (cosh δ - w * sinh δ)⁻¹ - 1 = -(cosh δ - w * sinh δ - 1) / (cosh δ - w * sinh δ) := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos (by linarith : 0 < cosh δ - w * sinh δ), div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg a]
  · have e : (sinh δ - (cosh δ - 1) * w) / δ - 1 = ((sinh δ - δ) - (cosh δ - 1) * w) / δ := by field_simp; ring
    rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    refine (abs_sub _ _).trans ?_
    have k2 : |(cosh δ - 1) * w| ≤ a ^ 2 * δ := by
      rw [abs_mul, abs_of_nonneg c0]
      calc (cosh δ - 1) * |w| ≤ δ ^ 2 * a := mul_le_mul c1 hw w0 (by positivity)
        _ = δ * a * δ := by ring
        _ ≤ a * a * δ := by gcongr
        _ = _ := by ring
    have : δ ^ 2 * δ ≤ a ^ 2 * δ := mul_le_mul_of_nonneg_right d2 h0.le
    linarith

theorem abs_tanh_le (x : ℝ) : |tanh x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → 0 ≤ tanh y ∧ tanh y ≤ y := fun y hy => by
    have c := cosh_pos y
    have m : MonotoneOn (fun z => z * cosh z - sinh z) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun z hz => ?_
      have hz : 0 < z := by simpa using hz
      have d : HasDerivAt (fun z => z * cosh z - sinh z) (1 * cosh z + z * sinh z - cosh z) z :=
        ((hasDerivAt_id z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z)
      rw [d.deriv]
      have := mul_nonneg hz.le (sinh_pos_iff.mpr hz).le
      linarith
    have h := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    simp only [zero_mul, sinh_zero, sub_zero] at h
    rw [tanh_eq_sinh_div_cosh]
    exact ⟨div_nonneg (sinh_nonneg_iff.mpr hy) c.le, by rw [div_le_iff₀ c]; linarith⟩
  rcases le_total 0 x with h | h
  · obtain ⟨a, b⟩ := key x h
    rw [abs_of_nonneg a, abs_of_nonneg h]; exact b
  · obtain ⟨a, b⟩ := key (-x) (by linarith)
    rw [tanh_neg] at a b
    rw [abs_of_nonpos (by linarith : tanh x ≤ 0), abs_of_nonpos h]; exact b

set_option maxHeartbeats 1000000 in
/-- One step against a rotation by `b`. -/
theorem tag_local {a b ζ B X V : ℝ} (b0 : 0 < b) (b1 : b ≤ a) (ha : a ≤ 1 / 4) (hζ : |ζ - 1| ≤ 6 * a ^ 2)
    (hB : |B - b| ≤ 6 * a ^ 2) :
    ‖(⟨X + b / 2 * V + b / 2 * (ζ * (V - B * (X + b / 2 * V))), ζ * (V - B * (X + b / 2 * V))⟩ : ℂ) - rot b ⟨X, V⟩‖ ≤
      40 * a ^ 2 * ‖(⟨X, V⟩ : ℂ)‖ := by
  obtain ⟨N, hN⟩ : ∃ N, N = ‖(⟨X, V⟩ : ℂ)‖ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  have hX : |X| ≤ N := by rw [hN]; exact Complex.abs_re_le_norm (⟨X, V⟩ : ℂ)
  have hV : |V| ≤ N := by rw [hN]; exact Complex.abs_im_le_norm (⟨X, V⟩ : ℂ)
  obtain ⟨c1, c2⟩ := sin_cos_small b0 (by linarith)
  rw [one_mul, abs_of_nonneg (sq_nonneg b)] at c1 c2
  have a0 : 0 < a := b0.trans_le b1
  have bb : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ b0.le b1 2
  have a2 : a ^ 2 ≤ a / 4 := by nlinarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X + b / 2 * V := ⟨_, rfl⟩
  have mul_b : ∀ {p q P Q : ℝ}, |p| ≤ P → |q| ≤ Q → |p * q| ≤ P * Q := fun hp hq => by
    rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
  have yx : |Y - X| ≤ a / 2 * N := by
    rw [hY, add_sub_cancel_left]; exact mul_b (by rw [abs_of_pos (by linarith)]; linarith) hV
  have y1 : |Y| ≤ 2 * N := by
    have := abs_add_le (Y - X) X
    rw [sub_add_cancel] at this
    nlinarith
  have hB2 : |B| ≤ 5 / 2 * a := by
    have := abs_add_le (B - b) b
    rw [sub_add_cancel, abs_of_pos b0] at this
    linarith
  have by1 : |B * Y| ≤ 5 / 2 * a * (2 * N) := mul_b hB2 y1
  have vb : |V - B * Y| ≤ 3 * N := by
    refine (abs_sub _ _).trans ?_
    nlinarith
  have k1 : |(ζ - 1) * (V - B * Y)| ≤ 6 * a ^ 2 * (3 * N) := mul_b hζ vb
  obtain ⟨V', hV'⟩ : ∃ V', V' = ζ * (V - B * Y) := ⟨_, rfl⟩
  have vv : |V' - V| ≤ 10 * a * N := by
    have e : V' - V = (ζ - 1) * (V - B * Y) - B * Y := by rw [hV']; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right a2 N0]
  have k2 : |(B - b) * Y| ≤ 6 * a ^ 2 * (2 * N) := mul_b hB y1
  have k3 : |b * (Y - X)| ≤ a * (a / 2 * N) := mul_b (by rwa [abs_of_pos b0]) yx
  have k4 : |(b - sin b) * X| ≤ a ^ 2 * N := mul_b (c2.trans bb) hX
  have k5 : |(1 - cos b) * V| ≤ a ^ 2 * N := mul_b (c1.trans bb) hV
  have k6 : |(1 - cos b) * X| ≤ a ^ 2 * N := mul_b (c1.trans bb) hX
  have k7 : |(b - sin b) * V| ≤ a ^ 2 * N := mul_b (c2.trans bb) hV
  have k8 : |b / 2 * (V' - V)| ≤ a / 2 * (10 * a * N) := mul_b (by rw [abs_of_pos (by linarith)]; linarith) vv
  have im : |V' - (cos b * V - sin b * X)| ≤ 33 * (a ^ 2 * N) := by
    have e : V' - (cos b * V - sin b * X) = (ζ - 1) * (V - B * Y) - (B - b) * Y - b * (Y - X) - (b - sin b) * X +
        (1 - cos b) * V := by rw [hV']; ring
    rw [e]
    rw [abs_le] at k1 k2 k3 k4 k5 ⊢
    constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]
  have re : |Y + b / 2 * V' - (cos b * X + sin b * V)| ≤ 7 * (a ^ 2 * N) := by
    have e : Y + b / 2 * V' - (cos b * X + sin b * V) = (1 - cos b) * X + (b - sin b) * V + b / 2 * (V' - V) := by
      rw [hY]; ring
    rw [e]
    rw [abs_le] at k6 k7 k8 ⊢
    constructor <;> nlinarith [k6.1, k6.2, k7.1, k7.2, k8.1, k8.2]
  rw [← hN, ← hY, ← hV']
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have := add_le_add re im
  simp only [rot, Complex.sub_re, Complex.sub_im]
  linarith

/-- The accumulated error over `k` steps. -/
theorem gron {b x : ℝ} (x0 : 0 ≤ x) {P : ℕ → ℂ} {K : ℕ} (h : ∀ k < K, ‖P (k + 1) - rot b (P k)‖ ≤ x * ‖P k‖) :
    ∀ k ≤ K, ‖P k - rot (k * b) (P 0)‖ ≤ ((1 + x) ^ k - 1) * ‖P 0‖ := by
  intro k
  induction k with
  | zero => intro _; simp [rot_zero]
  | succ k ih =>
    intro hk
    have i := ih (by omega)
    have n : ‖P k‖ ≤ (1 + x) ^ k * ‖P 0‖ := by
      have := norm_add_le (P k - rot (k * b) (P 0)) (rot (k * b) (P 0))
      rw [sub_add_cancel, norm_rot] at this
      linarith
    have e : P (k + 1) - rot ((k + 1 : ℕ) * b) (P 0) = (P (k + 1) - rot b (P k)) + rot b (P k - rot (k * b) (P 0)) := by
      rw [rot_sub, rot_rot]; push_cast; rw [add_mul, one_mul]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rot]
    have s := (h k (by omega)).trans (mul_le_mul_of_nonneg_left n x0)
    have : ((1 + x) ^ (k + 1) - 1) * ‖P 0‖ = x * ((1 + x) ^ k * ‖P 0‖) + ((1 + x) ^ k - 1) * ‖P 0‖ := by ring
    linarith

/-! ### One step of the sampler -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pair `(e·x, √D e·u)`, with `√D = t⁻⁴`. -/
noncomputable def tag (t : ℝ) (e : E) (z : Phase E) : ℂ := ⟨⟪e, z.1⟫, ⟪e, (z.2 : E)⟫ / t ^ 4⟩

/-- One DKD step. -/
noncomputable def stp (h : ℝ) (z : Phase E) : Phase E := run field ((DKD h).map fun m => (m, ())) z

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
theorem tag_step {ℓ t a : ℝ} (hℓ : 0 < ℓ) (t0 : 0 < t) (t8 : t ^ 8 ≤ 1 / 2) (hn : nn t = cod E) (h0 : 0 < cod E)
    {z : Phase E} (hz : 0 < mm z) (e : E) (h1 : del ℓ t ((VV ℓ t z).re - kap ℓ) (VV ℓ t z).im ≤ a)
    (h2 : |bet ℓ t ((VV ℓ t z).re - kap ℓ) (VV ℓ t z).im| + del ℓ t ((VV ℓ t z).re - kap ℓ) (VV ℓ t z).im / 2 ≤ a)
    (h3 : ℓ * t ^ 2 ≤ a) (h4 : t ^ 8 ≤ a ^ 2) (ha : a ≤ 1 / 4) :
    ‖tag t e (stp (hh ℓ t) z) - rot (ℓ * t ^ 2) (tag t e z)‖ ≤ 40 * a ^ 2 * ‖tag t e z‖ := by
  obtain ⟨x, u⟩ := z
  have n0 : (0 : ℝ) < nn t := by rw [hn]; exact_mod_cast h0
  have hp : 0 < hh ℓ t := by unfold hh; positivity
  obtain ⟨h, hh_def⟩ : ∃ h, h = hh ℓ t := ⟨_, rfl⟩
  rw [← hh_def] at hp ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = x + (h / 2) • (u : E) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪x, (u : E)⟫ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ‖x‖ ^ 2 - q ^ 2 := ⟨_, rfl⟩
  have hz : 0 < m := by rw [hm, hq]; exact hz
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have yu : ⟪y, (u : E)⟫ = q + h / 2 := by
    rw [hy, inner_add_left, inner_smul_left, uu, hq]; simp
  have yy : ‖y‖ ^ 2 = m + (q + h / 2) ^ 2 := by
    have : ‖y‖ ^ 2 = ‖x‖ ^ 2 + h * q + h ^ 2 / 4 := by
      rw [hy, norm_add_sq_real, inner_smul_right, norm_smul, Sampler.norm_dir, mul_one, norm_eq_abs, sq_abs, hq]; ring
    rw [this, hm]; ring
  have y0 : y ≠ 0 := by
    intro e; rw [e] at yy; simp at yy; nlinarith [sq_nonneg (q + h / 2)]
  have ny := norm_pos_iff.mpr y0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (m - nn t) / √(2 * nn t) := ⟨_, rfl⟩
  have s0 : √(2 * nn t) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have eP : PP ℓ t μ q = ‖y‖ ^ 2 := by
    rw [PP, hμ, mul_div_cancel₀ _ s0, yy, ← hh_def]; ring
  have sP : √(PP ℓ t μ q) = ‖y‖ := by rw [eP, sqrt_sq ny.le]
  have eV : (VV ℓ t (x, u)).re - kap ℓ = μ := by
    simp only [VV]; rw [add_sub_cancel_right, hμ, hm, hq]; rfl
  have eI : (VV ℓ t (x, u)).im = q := hq.symm
  rw [eV, eI] at h1 h2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = del ℓ t μ q := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = bet ℓ t μ q := ⟨_, rfl⟩
  rw [← hδ] at h1 h2
  rw [← hβ] at h2
  have eδ : δ = h * (1 / nn t) * ‖y‖ := by rw [hδ, del, sP, ← hh_def]
  have δ0 : 0 < δ := by rw [eδ]; positivity
  have eβ : β + δ / 2 = artanh ((q + h / 2) / ‖y‖) := by
    rw [hβ, bet, sP, ← hδ, ← hh_def]; ring
  have rng : (q + h / 2) / ‖y‖ ∈ Set.Ioo (-1 : ℝ) 1 := by
    have : |q + h / 2| < ‖y‖ := abs_lt_of_sq_lt_sq (by rw [yy]; linarith) ny.le
    rw [abs_lt] at this
    exact ⟨by rw [lt_div_iff₀ ny]; linarith, by rw [div_lt_one ny]; exact this.2⟩
  have eT : tanh (β + δ / 2) = (q + h / 2) / ‖y‖ := by rw [eβ, tanh_artanh rng]
  obtain ⟨w, hw⟩ : ∃ w, w = (q + h / 2) / ‖y‖ := ⟨_, rfl⟩
  have w1 : |w| ≤ a := by
    rw [hw, ← eT]
    refine (abs_tanh_le _).trans ((abs_add_le _ _).trans ?_)
    rw [abs_of_pos (by linarith : 0 < δ / 2)]; exact h2
  obtain ⟨hζ, hg⟩ := kick_coeff δ0 h1 w1 ha
  -- the kick
  have ea : 0 < h * (1 / nn t) := by positivity
  have ew : h • field () y = -((h * (1 / nn t)) • y) := by rw [field, smul_neg, smul_smul, hn]
  have nw : ‖-((h * (1 / nn t)) • y)‖ = δ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg ea.le, eδ]
  have ax : ‖-((h * (1 / nn t)) • y)‖⁻¹ • -((h * (1 / nn t)) • y) = -(‖y‖⁻¹ • y) := by
    rw [nw, smul_neg, smul_smul, eδ]; congr 2; field_simp
  have iw : ⟪(u : E), -(‖y‖⁻¹ • y)⟫ = -w := by
    rw [inner_neg_right, inner_smul_right, real_inner_comm, yu, hw]; ring
  obtain ⟨u', hu'⟩ : ∃ u', u' = KK (-((h * (1 / nn t)) • y)) u := ⟨_, rfl⟩
  have eu : (u' : E) = (cosh δ - w * sinh δ)⁻¹ • ((u : E) - ((sinh δ - (cosh δ - 1) * w) / ‖y‖) • y) := by
    rw [hu']
    change kick ‖_‖ (‖_‖⁻¹ • _) (u : E) = _
    rw [ax, nw, kick, Z, iw]
    congr 1
    · congr 1; ring
    · rw [smul_neg, smul_smul, ← sub_eq_add_neg]; congr 2; ring
  have ez : stp h (x, u) = (y + (h / 2) • (u' : E), u') := by
    simp only [stp, DKD, List.map, run, act, ← hy, ew, ← hu']
  -- the scalar recursion
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪e, x⟫ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ⟪e, (u : E)⟫ / t ^ 4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ℓ * t ^ 2 := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have eh : h * t ^ 4 = b := by rw [hh_def, hb, hh]; field_simp
  have eu0 : ⟪e, (u : E)⟫ = t ^ 4 * V := by rw [hV]; field_simp
  have eY : ⟪e, y⟫ = X + b / 2 * V := by
    rw [hy, inner_add_right, inner_smul_right, ← hX, eu0, ← eh]; ring
  obtain ⟨B, hB⟩ : ∃ B, B = b / (1 - t ^ 8) * ((sinh δ - (cosh δ - 1) * w) / δ) := ⟨_, rfl⟩
  have en : nn t * t ^ 8 = 1 - t ^ 8 := by rw [nn]; field_simp
  have eBy : (sinh δ - (cosh δ - 1) * w) / ‖y‖ = t ^ 4 * B := by
    rw [hB, ← en, ← eh, eδ]; field_simp
  have eV' : ⟪e, (u' : E)⟫ / t ^ 4 = (cosh δ - w * sinh δ)⁻¹ * (V - B * (X + b / 2 * V)) := by
    rw [eu, inner_smul_right, inner_sub_right, inner_smul_right, eBy, eY, eu0]; field_simp
  have Bb : |B - b| ≤ 6 * a ^ 2 := by
    have a0 : 0 < a := δ0.trans_le h1
    obtain ⟨g, hg'⟩ : ∃ g, g = (sinh δ - (cosh δ - 1) * w) / δ := ⟨_, rfl⟩
    rw [← hg'] at hg hB
    have p : 0 < t ^ 8 := by positivity
    have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
    have r : |1 / (1 - t ^ 8) - 1| ≤ 2 * a ^ 2 := by
      have e : 1 / (1 - t ^ 8) - 1 = t ^ 8 / (1 - t ^ 8) := by
        have : 1 - t ^ 8 ≠ 0 := by linarith
        field_simp; ring
      rw [e, abs_of_nonneg (div_nonneg p.le (by linarith)), div_le_iff₀ (by linarith)]
      nlinarith
    have g2 : |g| ≤ 2 := by
      have := abs_add_le (g - 1) 1
      rw [sub_add_cancel, abs_one] at this; linarith
    have e : B - b = b * ((1 / (1 - t ^ 8) - 1) * g + (g - 1)) := by rw [hB]; ring
    rw [e, abs_mul, abs_of_pos b0]
    have k : |(1 / (1 - t ^ 8) - 1) * g + (g - 1)| ≤ 6 * a ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul r g2 (abs_nonneg _) (by positivity)
      linarith
    have b1 : b ≤ 1 := by rw [hb]; linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) b1).trans k
  have T := tag_local (X := X) (V := V) b0 (by rwa [hb]) ha hζ Bb
  have e1 : tag t e (stp h (x, u)) = ⟨X + b / 2 * V + b / 2 * ((cosh δ - w * sinh δ)⁻¹ * (V - B * (X + b / 2 * V))),
      (cosh δ - w * sinh δ)⁻¹ * (V - B * (X + b / 2 * V))⟩ := by
    rw [ez, tag, ← eV']
    congr 1
    simp only
    rw [inner_add_right, inner_smul_right, eY, ← eh]; field_simp
  have e2 : tag t e (x, u) = ⟨X, V⟩ := by rw [tag, hX, hV]
  rw [e1, e2, ← hb]
  exact T

/-! ### The trajectory -/

omit [FiniteDimensional ℝ E] in
theorem run_iter (h : ℝ) (K : ℕ) (z : Phase E) : run field (moves (DKD h) fun _ : Fin K => ()) z = (stp h)^[K] z := by
  induction K generalizing z with
  | zero => simp [moves, run]
  | succ K ih =>
    have e : moves (DKD h) (fun _ : Fin (K + 1) => ()) =
        ((DKD h).map fun m => (m, ())) ++ moves (DKD h) fun _ : Fin K => () := by
      simp [moves, List.ofFn_succ]
    rw [e, run_append, ih, Function.iterate_succ_apply]; rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem VV_iter {ℓ t : ℝ} (hℓ : 0 < ℓ) (t0 : 0 < t) (hn : nn t = cod E) (h0 : 0 < cod E) {z : Phase E} (hz : 0 < mm z)
    (k : ℕ) : VV ℓ t ((stp (hh ℓ t))^[k] z) = (Phi ℓ t)^[k] (VV ℓ t z) ∧ 0 < mm ((stp (hh ℓ t))^[k] z) := by
  induction k with
  | zero => exact ⟨rfl, hz⟩
  | succ k ih =>
    obtain ⟨a, b, -⟩ := dkd_step hℓ t0 hn h0 ih.2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1]
    exact ⟨a, b⟩

set_option maxHeartbeats 800000 in
/-- Uniformly over `|V₀| ≤ D^{1/8}/2` and over the vector `e`, the end of a trajectory with `|K h_⊥ - ϑ| ≤ h_⊥/2` is a rotation
of the start: by `√2 ϑ` in the radial plane and by `ϑ` for `(e·x, √D e·u)`. -/
theorem tag_uniform {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∃ C, 0 < C ∧ ∃ t₀, 0 < t₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (t : ℝ) (K : ℕ) (z : Phase E) (e : E), 0 < t → t ≤ t₀ → nn t = cod E → 0 < cod E → 0 < mm z →
      ‖VV ℓ t z‖ ≤ 1 / t / 2 → |K * (ℓ * t ^ 2) - ϑ| ≤ ℓ * t ^ 2 / 2 →
      ‖VV ℓ t ((stp (hh ℓ t))^[K] z) - rot (√2 * ϑ) (VV ℓ t z)‖ ≤ C * (1 + ‖VV ℓ t z‖) * t ^ 2 ∧
        ‖tag t e ((stp (hh ℓ t))^[K] z) - rot ϑ (tag t e z)‖ ≤ C * ‖tag t e z‖ * t ^ 2 := by
  obtain ⟨C, hC, t₀, ht₀, hloc⟩ := local_step hℓ
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * ℓ + C + 1 := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 80 * A ^ 2 * ϑ / ℓ := ⟨_, rfl⟩
  have C20 : 0 < C2 := by rw [hC2]; positivity
  refine ⟨4 * C * ϑ / ℓ + ℓ + 2 * C2, by positivity,
    min t₀ (min (1 / 2) (min (2 * ϑ / ℓ) (min (ℓ / (4 * C * ϑ)) (min (1 / (4 * A)) (1 / C2))))), by positivity,
    fun E _ _ _ _ _ t K z e t0 ht hn h0 hz hV0 hK => ?_⟩
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ : t ≤ t₀ ∧ t ≤ 1 / 2 ∧ t ≤ 2 * ϑ / ℓ ∧ t ≤ ℓ / (4 * C * ϑ) ∧ t ≤ 1 / (4 * A) ∧
      t ≤ 1 / C2 := by simpa only [le_min_iff] using ht
  have tt : t ^ 2 ≤ t := by nlinarith
  have tl1 : t ≤ 1 := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 ‖VV ℓ t z‖ := ⟨_, rfl⟩
  have M1 : 1 ≤ M := hM ▸ le_max_left _ _
  have MV : ‖VV ℓ t z‖ ≤ M := hM ▸ le_max_right _ _
  have MU : M ≤ 1 + ‖VV ℓ t z‖ := by
    rw [hM]; exact max_le (by linarith [norm_nonneg (VV ℓ t z)]) (by linarith)
  have M2 : 2 * M * t ≤ 1 := by
    have a : ‖VV ℓ t z‖ * (2 * t) ≤ 1 := by
      calc ‖VV ℓ t z‖ * (2 * t) ≤ 1 / t / 2 * (2 * t) := mul_le_mul_of_nonneg_right hV0 (by positivity)
        _ = 1 := by field_simp
    rw [hM]; rcases max_choice 1 ‖VV ℓ t z‖ with h | h <;> rw [h] <;> linarith
  have hs : 4 * C * ϑ / ℓ * t ^ 2 ≤ 1 := by
    have a : t ^ 2 ≤ ℓ / (4 * C * ϑ) := tt.trans ht4
    calc 4 * C * ϑ / ℓ * t ^ 2 ≤ 4 * C * ϑ / ℓ * (ℓ / (4 * C * ϑ)) :=
          mul_le_mul_of_nonneg_left a (by positivity)
      _ = 1 := by field_simp
  have hK2 : (K : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ := by
    have a : ℓ * t ^ 2 ≤ 2 * ϑ := by
      have := mul_le_mul_of_nonneg_left (tt.trans ht3) hℓ.le
      rwa [mul_div_cancel₀ _ hℓ.ne'] at this
    linarith [(abs_le.mp hK).2]
  have p2 : 0 < ℓ * t ^ 2 := by positivity
  have t2 : 0 < t ^ 2 := by positivity
  have it := VV_iter hℓ t0 hn h0 hz
  have orb := fun k hk => orbit hloc hℓ hC t0 ht1 M1 M2 hs (V := fun k => (Phi ℓ t)^[k] (VV ℓ t z))
    (fun k => Function.iterate_succ_apply' _ _ _) MV k hk
  have t8 : t ^ 8 ≤ 1 / 2 := (pow_le_of_le_one t0.le tl1 (by norm_num)).trans ht2
  have r2 : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  constructor
  · -- the radial plane
    obtain ⟨o1, o2, -⟩ := orb K hK2
    rw [(it K).1]
    have a := norm_sub_le_norm_sub_add_norm_sub ((Phi ℓ t)^[K] (VV ℓ t z)) (rot (K * (√2 * (ℓ * t ^ 2))) (VV ℓ t z))
      (rot (√2 * ϑ) (VV ℓ t z))
    have b := norm_rot_sub_le (K * (√2 * (ℓ * t ^ 2))) (√2 * ϑ) (VV ℓ t z)
    have c : |(K : ℝ) * (√2 * (ℓ * t ^ 2)) - √2 * ϑ| ≤ ℓ * t ^ 2 := by
      rw [show (K : ℝ) * (√2 * (ℓ * t ^ 2)) - √2 * ϑ = √2 * (K * (ℓ * t ^ 2) - ϑ) by ring, abs_mul,
        abs_of_nonneg (sqrt_nonneg 2)]
      nlinarith [mul_le_mul r2 hK (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    have d := mul_le_mul c MV (norm_nonneg _) p2.le
    have o1' : ‖(Phi ℓ t)^[K] (VV ℓ t z) - rot (K * (√2 * (ℓ * t ^ 2))) (VV ℓ t z)‖ ≤ 4 * C * ϑ / ℓ * (M * t ^ 2) :=
      o1.trans o2
    have f1 : 4 * C * ϑ / ℓ * (M * t ^ 2) + ℓ * t ^ 2 * M ≤ (4 * C * ϑ / ℓ + ℓ + 2 * C2) * M * t ^ 2 := by
      have : 0 ≤ 2 * C2 * M * t ^ 2 := by positivity
      nlinarith
    have f2 : (4 * C * ϑ / ℓ + ℓ + 2 * C2) * M * t ^ 2 ≤ (4 * C * ϑ / ℓ + ℓ + 2 * C2) * (1 + ‖VV ℓ t z‖) * t ^ 2 := by
      gcongr
    linarith
  · -- the tagged coordinate
    obtain ⟨a, ha⟩ : ∃ a, a = A * t ^ 2 := ⟨_, rfl⟩
    have a4 : a ≤ 1 / 4 := by
      rw [ha]
      calc A * t ^ 2 ≤ A * (1 / (4 * A)) := mul_le_mul_of_nonneg_left (tt.trans ht5) A0.le
        _ = 1 / 4 := by field_simp
    have a8 : t ^ 8 ≤ a ^ 2 := by
      have A1 : 1 ≤ A := by rw [hA]; linarith
      have : t ^ 2 ≤ a := by rw [ha]; exact le_mul_of_one_le_left t2.le A1
      calc t ^ 8 ≤ t ^ 4 := pow_le_pow_of_le_one t0.le tl1 (by norm_num)
        _ = (t ^ 2) ^ 2 := by ring
        _ ≤ a ^ 2 := pow_le_pow_left₀ t2.le this 2
    have a3 : ℓ * t ^ 2 ≤ a := by rw [ha, hA]; nlinarith
    have each : ∀ k < K, ‖tag t e ((stp (hh ℓ t))^[k + 1] z) - rot (ℓ * t ^ 2) (tag t e ((stp (hh ℓ t))^[k] z))‖ ≤
        40 * a ^ 2 * ‖tag t e ((stp (hh ℓ t))^[k] z)‖ := fun k hk => by
      have hkK : (k : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) p2.le).trans hK2
      have o3 := (orb k hkK).2.2
      rw [← (it k).1] at o3
      obtain ⟨-, ⟨d0, d1, -, b1, -⟩, -⟩ := hloc t (2 * M) _ t0 ht1 (by linarith) M2 o3
      rw [Function.iterate_succ_apply']
      have bt : C * (2 * M * t ^ 4) ≤ C * t ^ 2 := by
        have : 2 * M * t ^ 4 ≤ t ^ 2 := by
          calc 2 * M * t ^ 4 = 2 * M * t * t ^ 3 := by ring
            _ ≤ 1 * t ^ 3 := mul_le_mul_of_nonneg_right M2 (by positivity)
            _ ≤ t ^ 2 := by rw [one_mul]; exact pow_le_pow_of_le_one t0.le tl1 (by norm_num)
        exact mul_le_mul_of_nonneg_left this hC.le
      refine tag_step hℓ t0 t8 hn h0 (it k).2 e (d1.trans ?_) ?_ a3 a8 a4
      · rw [ha, hA]; nlinarith [mul_pos hC t2]
      · rw [ha, hA]; nlinarith [mul_pos hC t2]
    have g := gron (P := fun k => tag t e ((stp (hh ℓ t))^[k] z)) (by positivity : 0 ≤ 40 * a ^ 2) each K le_rfl
    simp only [Function.iterate_zero, id] at g
    obtain ⟨N, hN⟩ : ∃ N, N = ‖tag t e z‖ := ⟨_, rfl⟩
    have N0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
    have b := norm_rot_sub_le (K * (ℓ * t ^ 2)) ϑ (tag t e z)
    have s := norm_sub_le_norm_sub_add_norm_sub (tag t e ((stp (hh ℓ t))^[K] z)) (rot (K * (ℓ * t ^ 2)) (tag t e z))
      (rot ϑ (tag t e z))
    rw [← hN] at g b ⊢
    have pw : (1 + 40 * a ^ 2) ^ K - 1 ≤ 2 * C2 * t ^ 2 := by
      have e1 : (1 + 40 * a ^ 2) ^ K ≤ exp (K * (40 * a ^ 2)) := by
        rw [exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (40 * a ^ 2)]) K
      have e2 : (K : ℝ) * (40 * a ^ 2) ≤ C2 * t ^ 2 := by
        have : (K : ℝ) * (40 * a ^ 2) = 40 * A ^ 2 / ℓ * t ^ 2 * (K * (ℓ * t ^ 2)) := by rw [ha]; field_simp
        rw [this]
        calc 40 * A ^ 2 / ℓ * t ^ 2 * (K * (ℓ * t ^ 2)) ≤ 40 * A ^ 2 / ℓ * t ^ 2 * (2 * ϑ) :=
              mul_le_mul_of_nonneg_left hK2 (by positivity)
          _ = C2 * t ^ 2 := by rw [hC2]; ring
      have e3 : C2 * t ^ 2 ≤ 1 := by
        calc C2 * t ^ 2 ≤ C2 * (1 / C2) := mul_le_mul_of_nonneg_left (tt.trans ht6) C20.le
          _ = 1 := by field_simp
      have e4 := (abs_le.mp (abs_exp_sub_one_le (x := C2 * t ^ 2) (by rwa [abs_of_nonneg (by positivity)]))).2
      rw [abs_of_nonneg (by positivity)] at e4
      have e5 := exp_le_exp.mpr e2
      linarith
    have q1 := mul_le_mul_of_nonneg_right pw N0
    have q2 := mul_le_mul_of_nonneg_right hK N0
    have q3 : 0 ≤ 4 * C * ϑ / ℓ * N * t ^ 2 := by positivity
    have q4 : 0 ≤ ℓ * t ^ 2 * N := by positivity
    nlinarith

end RTS.LargeTag
