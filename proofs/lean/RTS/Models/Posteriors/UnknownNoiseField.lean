import RTS.Models.Posteriors.NormalPriorBlocks

/-!
# A descent field for unknown noise levels

A statistical model has the parameters `x` and the field `F`. We add the logarithms `s h` of unknown noise levels as further parameters. If `s h` tends
to `-∞`, the potential changes with `x` at rates of the order `exp (-2 s h)`. Therefore the field for the pair `(x, s)` contains the factor
`damp s = ∏ h, min(1, exp (2 s h))`. This product is Lipschitz only if the other factor is bounded, so `F` is divided by `1 + |F|`. The field is
`nfld F (x, s) = (d F(x), lo(s) + (d / 2) hi(s))` with `d = damp s / (1 + |F(x)|)`, `lo t = max(-1, min(0, t))` and `hi t = max(0, min(1, t))`.
* `lip`, `size`, `grow`: if `F` is Lipschitz with `|F x|² ≤ ⟪x, F x⟫` and `⟪x, F x⟫` tends to infinity, then `nfld F` has these properties, too.
-/

open Real Finset WithLp
open scoped RealInnerProductSpace

namespace RTS.MdlNetSigmaField

open MdlNetBlock MdlNetPrior

section bounded
variable {X Y G : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Lipschitz maps that are bounded by one. -/
def BL (f : X → G) : Prop := (∀ x, ‖f x‖ ≤ 1) ∧ ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ x y, ‖f x - f y‖ ≤ ℓ * ‖x - y‖

theorem BL.smul {f : X → ℝ} {g : X → G} (hf : BL f) (hg : BL g) : BL fun x => f x • g x := by
  obtain ⟨f1, a, a0, ha⟩ := hf
  obtain ⟨g1, b, b0, hb⟩ := hg
  refine ⟨fun x => ?_, a + b, by positivity, fun x y => ?_⟩
  · rw [norm_smul]; exact mul_le_one₀ (f1 x) (norm_nonneg _) (g1 x)
  · have e : f x • g x - f y • g y = (f x - f y) • g x + f y • (g x - g y) := by module
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) (g1 x)).trans (ha x y)
    · rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (f1 y)).trans (hb x y)

theorem BL.comp {f : X → G} (hf : BL f) {p : Y → X} {a : ℝ} (hp : ∀ x y, ‖p x - p y‖ ≤ a * ‖x - y‖) : BL fun y => f (p y) := by
  obtain ⟨f1, b, b0, hb⟩ := hf
  refine ⟨fun y => f1 _, b * |a|, by positivity, fun x y => (hb _ _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hp x y).trans (mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _))) b0

theorem BL.prod {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i ∈ s, BL (f i)) : BL fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun x => by simp, 0, le_rfl, fun x y => by simp⟩
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).smul (ih fun i hi => h i (mem_insert_of_mem hi))

end bounded

section line

/-- The part of `t` below zero, limited to the interval from `-1` to `0`. -/
noncomputable def lo (t : ℝ) : ℝ := max (-1) (min 0 t)

/-- The part of `t` above zero, limited to the interval from `0` to `1`. -/
noncomputable def hi (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The factor `min(1, exp (2 t))`. -/
noncomputable def dmp (t : ℝ) : ℝ := min 1 (exp (2 * t))

theorem lo_of_nonpos {t : ℝ} (h : t ≤ 0) : lo t = max (-1) t := by rw [lo, min_eq_right h]

theorem lo_of_nonneg {t : ℝ} (h : 0 ≤ t) : lo t = 0 := by rw [lo, min_eq_left h, max_eq_right (by norm_num)]

theorem hi_of_nonpos {t : ℝ} (h : t ≤ 0) : hi t = 0 := by rw [hi, min_eq_right (by linarith), max_eq_left h]

theorem hi_of_nonneg {t : ℝ} (h : 0 ≤ t) : hi t = min 1 t := by rw [hi, max_eq_right (le_min zero_le_one h)]

theorem bl_lo : BL lo := by
  refine ⟨fun t => ?_, 1, zero_le_one, fun s t => ?_⟩
  · rw [norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left _ _).trans zero_le_one)⟩
  · rw [norm_eq_abs, norm_eq_abs, one_mul]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem bl_hi : BL hi := by
  refine ⟨fun t => ?_, 1, zero_le_one, fun s t => ?_⟩
  · rw [norm_eq_abs, abs_le]
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _), max_le zero_le_one (min_le_left _ _)⟩
  · rw [norm_eq_abs, norm_eq_abs, one_mul]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem dmp_pos (t : ℝ) : 0 < dmp t := lt_min one_pos (exp_pos _)

theorem bl_dmp : BL dmp := by
  refine ⟨fun t => ?_, 2, zero_le_two, fun s t => ?_⟩
  · rw [norm_eq_abs, abs_of_pos (dmp_pos t)]; exact min_le_left _ _
  · have key : ∀ s t : ℝ, s ≤ t → |dmp s - dmp t| ≤ 2 * |s - t| := fun s t h => by
      have h1 : dmp s ≤ dmp t := min_le_min_left _ (exp_le_exp.2 (by linarith))
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      have b1 : dmp t ≤ 1 := min_le_left _ _
      have b2 : dmp t * exp (2 * s - 2 * t) ≤ exp (2 * s) := by
        have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 (exp (2 * t))) (exp_pos (2 * s - 2 * t)).le
        rwa [← exp_add, show 2 * t + (2 * s - 2 * t) = 2 * s by ring] at h2
      have b3 := add_one_le_exp (2 * s - 2 * t)
      have b4 := dmp_pos t
      rcases le_total 1 (exp (2 * s)) with h3 | h3
      · have : dmp s = 1 := min_eq_left h3
        linarith
      · have : dmp s = exp (2 * s) := min_eq_right h3
        nlinarith
    rw [norm_eq_abs, norm_eq_abs]
    rcases le_total s t with h | h
    · exact key s t h
    · rw [abs_sub_comm, abs_sub_comm s t]; exact key t s h

/-- The component of the field for the logarithm `t` of a noise level. It is a multiple of `t` with a factor between `0` and `1`. -/
theorem part_mul {t θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) : ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ lo t + θ * hi t = a * t := by
  have m1 : 1 ≤ max 1 |t| := le_max_left _ _
  have m0 : 0 < max 1 |t| := one_pos.trans_le m1
  have i1 : (max 1 |t|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ m1
  rcases le_total t 0 with h | h
  · refine ⟨(max 1 |t|)⁻¹, ⟨(inv_pos.2 m0).le, i1⟩, ?_⟩
    rw [lo_of_nonpos h, hi_of_nonpos h, mul_zero, add_zero, abs_of_nonpos h]
    rcases le_total (-1) t with h' | h'
    · rw [max_eq_right h', max_eq_left (by linarith), inv_one, one_mul]
    · rw [max_eq_left h', max_eq_right (by linarith), inv_mul_eq_div, div_neg, div_self (by linarith)]
  · refine ⟨θ * (max 1 |t|)⁻¹, ⟨mul_nonneg θ0 (inv_pos.2 m0).le, mul_le_one₀ θ1 (inv_pos.2 m0).le i1⟩, ?_⟩
    rw [lo_of_nonneg h, hi_of_nonneg h, zero_add, abs_of_nonneg h, mul_assoc]
    congr 1
    rcases le_total 1 t with h' | h'
    · rw [min_eq_left h', max_eq_right h', inv_mul_cancel₀ (by linarith)]
    · rw [min_eq_right h', max_eq_left h', inv_one, one_mul]

theorem part_low {t θ : ℝ} (θ0 : 0 ≤ θ) (h : t ≤ 0) : -t - 1 ≤ (lo t + θ * hi t) * t := by
  rw [lo_of_nonpos h, hi_of_nonpos h, mul_zero, add_zero]
  rcases le_total (-1) t with h' | h'
  · rw [max_eq_right h']; nlinarith
  · rw [max_eq_left h']; linarith

theorem part_high {t θ : ℝ} (θ0 : 0 ≤ θ) (h : 0 ≤ t) : θ * (t - 1) ≤ (lo t + θ * hi t) * t := by
  rw [lo_of_nonneg h, hi_of_nonneg h, zero_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ θ0
  rcases le_total 1 t with h' | h'
  · rw [min_eq_left h']; linarith
  · rw [min_eq_right h']; nlinarith

end line

section damp
variable {H : Type*} [Fintype H]

/-- **The damping factor** `∏ h, min(1, exp (2 s h))`. -/
noncomputable def damp (s : EuclideanSpace ℝ H) : ℝ := ∏ h, dmp (s h)

theorem damp_pos (s : EuclideanSpace ℝ H) : 0 < damp s := prod_pos fun h _ => dmp_pos (s h)

theorem bl_damp : BL (damp : EuclideanSpace ℝ H → ℝ) :=
  BL.prod univ fun h _ => bl_dmp.comp (a := 1) fun x y => by rw [one_mul]; exact coord_le (x - y) h

theorem damp_le_one (s : EuclideanSpace ℝ H) : damp s ≤ 1 := (le_abs_self _).trans (bl_damp.1 s)

theorem damp_le (s : EuclideanSpace ℝ H) (h : H) : damp s ≤ exp (2 * s h) := by
  classical
  rw [damp, ← mul_prod_erase univ (fun h => dmp (s h)) (mem_univ h)]
  refine (mul_le_of_le_one_right (dmp_pos _).le ?_).trans (min_le_right _ _)
  exact prod_le_one₀ (fun i _ => (dmp_pos _).le) fun i _ => min_le_left _ _

theorem le_damp {B : ℝ} (B0 : 0 ≤ B) (s : EuclideanSpace ℝ H) (h : ∀ i, -B ≤ s i) : exp (-(2 * B)) ^ Fintype.card H ≤ damp s := by
  rw [damp, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => le_min (exp_le_one_iff.2 (by linarith)) (exp_le_exp.2 (by linarith [h i]))

end damp

section field
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Type*} [Fintype H]

/-- The factor of the field `F`. It lies between `0` and `1`. -/
noncomputable def fac (F : E → E) (z : WithLp 2 (E × EuclideanSpace ℝ H)) : ℝ := damp z.snd * (1 + ‖F z.fst‖)⁻¹

/-- **The field for the pair of the parameters and the logarithms of the noise levels.** -/
noncomputable def nfld (F : E → E) (z : WithLp 2 (E × EuclideanSpace ℝ H)) : WithLp 2 (E × EuclideanSpace ℝ H) :=
  toLp 2 (fac F z • F z.fst, toLp 2 fun h => lo (z.snd h) + fac F z / 2 * hi (z.snd h))

variable {F : E → E}

theorem fac_pos (z : WithLp 2 (E × EuclideanSpace ℝ H)) : 0 < fac F z := mul_pos (damp_pos _) (by positivity)

theorem fac_le_damp (z : WithLp 2 (E × EuclideanSpace ℝ H)) : fac F z ≤ damp z.snd :=
  mul_le_of_le_one_right (damp_pos _).le (inv_le_one_of_one_le₀ (by linarith [norm_nonneg (F z.fst)]))

theorem fac_le_one (z : WithLp 2 (E × EuclideanSpace ℝ H)) : fac F z ≤ 1 := (fac_le_damp z).trans (damp_le_one _)

theorem fst_le (z : WithLp 2 (E × EuclideanSpace ℝ H)) : ‖z.fst‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [prod_norm_sq_eq_of_L2 z]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem snd_le (z : WithLp 2 (E × EuclideanSpace ℝ H)) : ‖z.snd‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [prod_norm_sq_eq_of_L2 z]; exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_le_add (z : WithLp 2 (E × EuclideanSpace ℝ H)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [prod_norm_sq_eq_of_L2 z]; nlinarith [norm_nonneg z.fst, norm_nonneg z.snd]

/-- **The field is Lipschitz.** -/
theorem lip (hF : ∃ ℓ : ℝ, ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖) :
    ∃ ℓ : ℝ, ∀ x y : WithLp 2 (E × EuclideanSpace ℝ H), ‖nfld F x - nfld F y‖ ≤ ℓ * ‖x - y‖ := by
  obtain ⟨ℓ, hℓ⟩ := hF
  have p1 : ∀ x y : WithLp 2 (E × EuclideanSpace ℝ H), ‖x.fst - y.fst‖ ≤ 1 * ‖x - y‖ := fun x y => by
    rw [one_mul]; exact fst_le (x - y)
  have p2 : ∀ x y : WithLp 2 (E × EuclideanSpace ℝ H), ‖x.snd - y.snd‖ ≤ 1 * ‖x - y‖ := fun x y => by
    rw [one_mul]; exact snd_le (x - y)
  have b1 : BL fun x : E => (1 + ‖F x‖)⁻¹ • F x := by
    refine ⟨fun x => ?_, 2 * |ℓ|, by positivity, fun x y => ?_⟩
    · rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]; linarith
    · have h1 := cap_lip one_pos one_pos (F x) (F y)
      rw [one_div, one_div, sub_self, abs_zero, add_zero] at h1
      have h2 := (hℓ x y).trans (mul_le_mul_of_nonneg_right (le_abs_self ℓ) (norm_nonneg _))
      linarith
  have b2 : BL fun x : E => (1 + ‖F x‖)⁻¹ := by
    refine ⟨fun x => ?_, |ℓ|, abs_nonneg _, fun x y => ?_⟩
    · rw [norm_inv, norm_eq_abs, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg (F x)])
    · have q1 : 0 < 1 + ‖F x‖ := by positivity
      have q2 : 0 < 1 + ‖F y‖ := by positivity
      rw [inv_sub_inv q1.ne' q2.ne', norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos (mul_pos q1 q2), div_le_iff₀ (mul_pos q1 q2)]
      have h1 := (abs_norm_sub_norm_le (F y) (F x)).trans_eq (norm_sub_rev _ _)
      have h2 := (hℓ x y).trans (mul_le_mul_of_nonneg_right (le_abs_self ℓ) (norm_nonneg _))
      rw [show 1 + ‖F y‖ - (1 + ‖F x‖) = ‖F y‖ - ‖F x‖ by ring]
      refine (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) ?_)
      exact one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg (F x)]) (by linarith [norm_nonneg (F y)])
  have d1 : BL fun z : WithLp 2 (E × EuclideanSpace ℝ H) => damp z.snd := bl_damp.comp p2
  obtain ⟨-, a, a0, ha⟩ := d1.smul (b1.comp p1)
  have c1 : ∀ h : H, ∃ b : ℝ, 0 ≤ b ∧ ∀ x y : WithLp 2 (E × EuclideanSpace ℝ H),
      |(lo (x.snd h) + fac F x / 2 * hi (x.snd h)) - (lo (y.snd h) + fac F y / 2 * hi (y.snd h))| ≤ b * ‖x - y‖ := fun h => by
    have p3 : ∀ x y : WithLp 2 (E × EuclideanSpace ℝ H), ‖x.snd h - y.snd h‖ ≤ 1 * ‖x - y‖ := fun x y =>
      (coord_le (x.snd - y.snd) h).trans (p2 x y)
    obtain ⟨-, b, b0, hb⟩ := bl_lo.comp p3
    obtain ⟨-, b', b0', hb'⟩ := (d1.smul (b2.comp p1)).smul (bl_hi.comp p3)
    refine ⟨b + b', by positivity, fun x y => ?_⟩
    have h1 := hb x y
    have h2 := hb' x y
    simp only [norm_eq_abs, smul_eq_mul] at h1 h2
    have e : (lo (x.snd h) + fac F x / 2 * hi (x.snd h)) - (lo (y.snd h) + fac F y / 2 * hi (y.snd h)) =
        (lo (x.snd h) - lo (y.snd h)) + (damp x.snd * (1 + ‖F x.fst‖)⁻¹ * hi (x.snd h) -
          damp y.snd * (1 + ‖F y.fst‖)⁻¹ * hi (y.snd h)) / 2 := by unfold fac; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have := abs_nonneg (damp x.snd * (1 + ‖F x.fst‖)⁻¹ * hi (x.snd h) - damp y.snd * (1 + ‖F y.fst‖)⁻¹ * hi (y.snd h))
    linarith
  choose b b0 hb using c1
  refine ⟨a + ∑ h, b h, fun x y => (norm_le_add _).trans ?_⟩
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have h1 := ha x y
    simp only [smul_smul] at h1
    exact h1
  · refine (norm_le_sum _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun h _ => hb h x y

/-- The components for the noise levels are multiples of the logarithms with factors between `0` and `1`. -/
theorem snd_mul (z : WithLp 2 (E × EuclideanSpace ℝ H)) : ∃ a : H → ℝ, (∀ h, 0 ≤ a h ∧ a h ≤ 1) ∧ ∀ h, (nfld F z).snd h = a h * z.snd h := by
  have h1 := fac_pos (F := F) z
  have h2 := fac_le_one (F := F) z
  choose a ha he using fun h : H => part_mul (t := z.snd h) (θ := fac F z / 2) (by linarith) (by linarith)
  exact ⟨a, ha, he⟩

theorem inner_nfld (z : WithLp 2 (E × EuclideanSpace ℝ H)) :
    ⟪z, nfld F z⟫ = fac F z * ⟪z.fst, F z.fst⟫ + ∑ h, (nfld F z).snd h * z.snd h := by
  rw [prod_inner_apply]
  congr 1
  · exact inner_smul_right _ _ _

theorem size (hF : ∀ x, ‖F x‖ ^ 2 ≤ ⟪x, F x⟫) (z : WithLp 2 (E × EuclideanSpace ℝ H)) : ‖nfld F z‖ ^ 2 ≤ ⟪z, nfld F z⟫ := by
  obtain ⟨a, ha, he⟩ := snd_mul (F := F) z
  have h1 := fac_pos (F := F) z
  have h2 := fac_le_one (F := F) z
  rw [inner_nfld, prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
  refine add_le_add ?_ (sum_le_sum fun h _ => ?_)
  · change ‖fac F z • F z.fst‖ ^ 2 ≤ _
    rw [norm_smul, norm_eq_abs, abs_of_pos h1, mul_pow]
    nlinarith [hF z.fst, sq_nonneg ‖F z.fst‖, mul_le_mul_of_nonneg_left (hF z.fst) h1.le, mul_nonneg h1.le (sq_nonneg ‖F z.fst‖)]
  · obtain ⟨a0, a1⟩ := ha h
    rw [he]
    nlinarith [mul_nonneg a0 (sq_nonneg (z.snd h))]

/-- **The product with the field tends to infinity.** -/
theorem grow (sF : ∀ x, ‖F x‖ ^ 2 ≤ ⟪x, F x⟫) (gF : ∀ K, ∃ B, ∀ x, ⟪x, F x⟫ ≤ K → ‖x‖ ≤ B) :
    ∀ K, ∃ B, ∀ z : WithLp 2 (E × EuclideanSpace ℝ H), ⟪z, nfld F z⟫ ≤ K → ‖z‖ ≤ B := by
  intro K
  set d := exp (-(2 * (|K| + 1))) ^ Fintype.card H with hd
  have d0 : 0 < d := by positivity
  obtain ⟨B, hB⟩ := gF ((|K| / d + 1) ^ 2)
  set q := |K| / d + 1 with hq
  have q1 : 1 ≤ q := by rw [hq]; have : 0 ≤ |K| / d := by positivity
                        linarith
  refine ⟨B + Fintype.card H * (|K| + 1 + 2 * |K| * (1 + q) / d + 1), fun z hz => (norm_le_add z).trans ?_⟩
  obtain ⟨a, ha, he⟩ := snd_mul (F := F) z
  have f0 := fac_pos (F := F) z
  have t0 : ∀ h ∈ (univ : Finset H), 0 ≤ (nfld F z).snd h * z.snd h := fun h _ => by
    rw [he, mul_assoc]; exact mul_nonneg (ha h).1 (mul_self_nonneg _)
  have i0 : 0 ≤ ⟪z.fst, F z.fst⟫ := (sq_nonneg _).trans (sF _)
  rw [inner_nfld] at hz
  have K1 := hz.trans (le_abs_self K)
  have s0 := sum_nonneg t0
  have one : ∀ h, (nfld F z).snd h * z.snd h ≤ |K| := fun h =>
    (single_le_sum t0 (mem_univ h)).trans (by nlinarith [mul_nonneg f0.le i0])
  have low : ∀ h, -(|K| + 1) ≤ z.snd h := fun h => by
    rcases le_total (z.snd h) 0 with h1 | h1
    · have h2 := part_low (θ := fac F z / 2) (by linarith) h1
      have h3 := one h
      change (lo (z.snd h) + fac F z / 2 * hi (z.snd h)) * z.snd h ≤ |K| at h3
      linarith
    · linarith [abs_nonneg K]
  have dz : d ≤ damp z.snd := le_damp (by positivity) _ low
  -- the size of the first component
  have n0 := norm_nonneg (F z.fst)
  have h1 : ⟪z.fst, F z.fst⟫ ≤ |K| / d * (1 + ‖F z.fst‖) := by
    have h2 : fac F z * ⟪z.fst, F z.fst⟫ ≤ |K| := by linarith
    have h3 : d * (1 + ‖F z.fst‖)⁻¹ ≤ fac F z := mul_le_mul_of_nonneg_right dz (by positivity)
    have h4 := (mul_le_mul_of_nonneg_right h3 i0).trans h2
    rw [mul_assoc, ← le_div_iff₀' d0, inv_mul_le_iff₀ (by positivity)] at h4
    linarith
  have h2 : ‖F z.fst‖ ≤ q := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (sF z.fst).trans h1
    have h4 : 0 ≤ |K| / d := by positivity
    nlinarith
  have h3 : ⟪z.fst, F z.fst⟫ ≤ q ^ 2 := by
    refine h1.trans ?_
    have h4 : 0 ≤ |K| / d := by positivity
    nlinarith
  refine add_le_add (hB _ h3) ((norm_le_sum _).trans ?_)
  have hc : ∀ h ∈ (univ : Finset H), |z.snd h| ≤ |K| + 1 + 2 * |K| * (1 + q) / d + 1 := fun h _ => by
    have p : 0 ≤ 2 * |K| * (1 + q) / d := by positivity
    rcases le_total (z.snd h) 0 with h4 | h4
    · rw [abs_of_nonpos h4]; linarith [low h]
    · rw [abs_of_nonneg h4]
      have h5 := (part_high (θ := fac F z / 2) (by linarith) h4).trans (one h)
      have h6 : d * (1 + q)⁻¹ ≤ fac F z :=
        mul_le_mul dz (inv_anti₀ (by positivity) (by linarith)) (by positivity) (damp_pos _).le
      rcases le_total (z.snd h) 1 with h7 | h7
      · linarith [abs_nonneg K]
      · have h8 : d * (1 + q)⁻¹ / 2 * (z.snd h - 1) ≤ |K| := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans h5
        have h9 : z.snd h - 1 ≤ 2 * |K| * (1 + q) / d := by
          rw [le_div_iff₀ d0]
          have e : d * (1 + q)⁻¹ / 2 * (z.snd h - 1) * (2 * (1 + q)) = (z.snd h - 1) * d := by field_simp
          have := mul_le_mul_of_nonneg_right h8 (show 0 ≤ 2 * (1 + q) by positivity)
          linarith
        linarith [abs_nonneg K]
  refine (sum_le_sum hc).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

end field

end RTS.MdlNetSigmaField
