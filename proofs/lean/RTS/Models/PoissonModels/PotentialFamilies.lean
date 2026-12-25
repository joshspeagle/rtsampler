import RTS.Models.PoissonModels.TruncatedPotentials
import RTS.Models.PoissonModels.PotentialEnergyStep

/-!
# Families of potentials (family `MdlCut*`, see `MdlCutTrunc`)

`Fam U F P α` collects what the potentials `U j` have in common: the growth of their derivatives relative to `U j`, and one Lipschitz
field `F` with `F · ∇U j ≥ α ‖F‖² + P`, where `P` tends to infinity. `member` shows that the forces `-∇U j` with the energies `En a (U j) F`
are members of one family in the sense of `MdlDefs.Mem`. Its constants do not depend on `j`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.MdlCutMem

open DerivNorm KineticChain ChainBounds MdlDefs MdlCutTrunc MdlCutPot MdlCutDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section one
variable {U P : E → ℝ} {s F : E → E} {l ℓ a α C : ℝ}

/-- The energy is comparable to `U + ‖v‖²`. -/
theorem En_bounds (a0 : 0 ≤ a) (hF : ∀ x, ‖F x‖ ^ 2 ≤ C * U x) (U0 : ∀ x, 0 ≤ U x) (aC : a ^ 2 * C ≤ 1 / 4) (z : E × E) :
    3 / 4 * U z.1 + 1 / 4 * ‖z.2‖ ^ 2 ≤ En a U F z ∧ En a U F z ≤ 2 * (U z.1 + ‖z.2‖ ^ 2) := by
  have h1 := abs_le.mp (abs_real_inner_le_norm (F z.1) z.2)
  have h2 : a * (‖F z.1‖ * ‖z.2‖) ≤ 1 / 4 * U z.1 + 1 / 4 * ‖z.2‖ ^ 2 := by
    have b1 := mul_le_mul_of_nonneg_left (hF z.1) (sq_nonneg a)
    have b2 := mul_le_mul_of_nonneg_right aC (U0 z.1)
    nlinarith [sq_nonneg (a * ‖F z.1‖ - 1 / 2 * ‖z.2‖)]
  have h3 := mul_le_mul_of_nonneg_left h1.1 a0
  have h4 := mul_le_mul_of_nonneg_left h1.2 a0
  have := U0 z.1
  have := sq_nonneg ‖z.2‖
  unfold En
  constructor <;> linarith

/-- A nonnegative potential bounds the square of its gradient. -/
theorem grad_sq (H : Desc U P s F l ℓ α) (U0 : ∀ x, 0 ≤ U x) (x : E) : ‖s x‖ ^ 2 ≤ 4 * (l + 1) * U x := by
  have l0 := H.l0
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (2 * (l + 1)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t * (l + 1) = 1 / 2 := by rw [ht]; field_simp
  have a := (U0 _).trans (H.step x (t • s x))
  rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at a
  have b : l * (t ^ 2 * ‖s x‖ ^ 2) ≤ 1 / 2 * t * ‖s x‖ ^ 2 := by
    have : l * t ≤ 1 / 2 := by linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ t * ‖s x‖ ^ 2)
    linarith
  have c : 1 / 2 * t * ‖s x‖ ^ 2 ≤ U x := by linarith
  have d := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 4 * (l + 1))
  calc _ = 4 * (t * (l + 1)) * (1 / 2) * ‖s x‖ ^ 2 := by rw [t1]; ring
    _ = 4 * (l + 1) * (1 / 2 * t * ‖s x‖ ^ 2) := by ring
    _ ≤ _ := d

/-- The energy at a shifted point. -/
theorem En_shift (H : Desc U P s F l ℓ α) (a0 : 0 ≤ a) (hF : ∀ x, ‖F x‖ ^ 2 ≤ C * U x) (U0 : ∀ x, 0 ≤ U x)
    (aC : a ^ 2 * C ≤ 1 / 4) : ∃ A : ℝ, ∀ z w : E × E, En a U F (z + w) ≤ 2 * En a U F z + A * (1 + ‖w‖ ^ 2) := by
  have l0 := H.l0
  have ℓ0 := H.ℓ0
  obtain ⟨B, hB⟩ : ∃ B, B = l + 8 * (l + 1) + 5 * (a * ℓ) ^ 2 + 6 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨2 * B, fun z w => ?_⟩
  obtain ⟨x, v⟩ := z
  obtain ⟨y, u⟩ := w
  have lo := (En_bounds a0 hF U0 aC (x, v)).1
  have ny : ‖y‖ ^ 2 ≤ ‖(y, u)‖ ^ 2 := by gcongr; exact norm_fst_le (y, u)
  have nu : ‖u‖ ^ 2 ≤ ‖(y, u)‖ ^ 2 := by gcongr; exact norm_snd_le (y, u)
  have s1 : U (x + y) ≤ U x + 1 / 8 * U x + (l + 8 * (l + 1)) * ‖y‖ ^ 2 := by
    have b1 := H.step x y
    have b2 := neg_le_of_abs_le (abs_real_inner_le_norm y (s x))
    have b3 := grad_sq H U0 x
    have b4 : ‖y‖ * ‖s x‖ ≤ 1 / (32 * (l + 1)) * ‖s x‖ ^ 2 + 8 * (l + 1) * ‖y‖ ^ 2 := by
      have : 1 / (32 * (l + 1)) * ‖s x‖ ^ 2 + 8 * (l + 1) * ‖y‖ ^ 2 - ‖y‖ * ‖s x‖ =
          (‖s x‖ - 16 * (l + 1) * ‖y‖) ^ 2 / (32 * (l + 1)) := by field_simp; ring
      have := this ▸ (by positivity : 0 ≤ (‖s x‖ - 16 * (l + 1) * ‖y‖) ^ 2 / (32 * (l + 1)))
      linarith
    have b5 : 1 / (32 * (l + 1)) * ‖s x‖ ^ 2 ≤ 1 / 8 * U x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have s2 : ‖v + u‖ ^ 2 ≤ ‖v‖ ^ 2 + 1 / 8 * ‖v‖ ^ 2 + 9 * ‖u‖ ^ 2 := by
    have : ‖v + u‖ ^ 2 ≤ (‖v‖ + ‖u‖) ^ 2 := by gcongr; exact norm_add_le _ _
    nlinarith [sq_nonneg (‖v‖ - 8 * ‖u‖)]
  have s3 : a * ⟪F (x + y), v + u⟫ ≤ a * ⟪F x, v⟫ + 1 / 8 * U x + 1 / 16 * ‖v‖ ^ 2 + 5 * (a * ℓ) ^ 2 * ‖y‖ ^ 2 + ‖u‖ ^ 2 := by
    have b1 : ⟪F (x + y), v + u⟫ = ⟪F x, v⟫ + ⟪F x, u⟫ + ⟪F (x + y) - F x, v + u⟫ := by
      rw [inner_sub_left, inner_add_right (F x)]; ring
    have b2 := real_inner_le_norm (F x) u
    have b3 := real_inner_le_norm (F (x + y) - F x) (v + u)
    have b4 := H.lip (x + y) x
    rw [add_sub_cancel_left] at b4
    have b5 : ‖F (x + y) - F x‖ * ‖v + u‖ ≤ ℓ * ‖y‖ * (‖v‖ + ‖u‖) := by gcongr; exact norm_add_le _ _
    have b6 : a * (‖F x‖ * ‖u‖) ≤ 1 / 8 * U x + 1 / 2 * ‖u‖ ^ 2 := by
      have c1 := mul_le_mul_of_nonneg_left (hF x) (sq_nonneg a)
      have c2 := mul_le_mul_of_nonneg_right aC (U0 x)
      nlinarith [sq_nonneg (a * ‖F x‖ - ‖u‖)]
    have b7 : a * (ℓ * ‖y‖ * (‖v‖ + ‖u‖)) ≤ 1 / 16 * ‖v‖ ^ 2 + 5 * (a * ℓ) ^ 2 * ‖y‖ ^ 2 + 1 / 2 * ‖u‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v‖ - 8 * (a * ℓ * ‖y‖)), sq_nonneg (‖u‖ - a * ℓ * ‖y‖), sq_nonneg (a * ℓ * ‖y‖)]
    have b8 := mul_le_mul_of_nonneg_left (b2.trans le_rfl) a0
    have b9 := mul_le_mul_of_nonneg_left (b3.trans b5) a0
    rw [b1]; linarith
  have Ux := U0 x
  have e : En a U F ((x, v) + (y, u)) = U (x + y) + ‖v + u‖ ^ 2 / 2 + a * ⟪F (x + y), v + u⟫ := rfl
  have e' : En a U F (x, v) = U x + ‖v‖ ^ 2 / 2 + a * ⟪F x, v⟫ := rfl
  have t : (l + 8 * (l + 1) + 5 * (a * ℓ) ^ 2) * ‖y‖ ^ 2 + 6 * ‖u‖ ^ 2 ≤ B * ‖y‖ ^ 2 + B * ‖u‖ ^ 2 := by
    have c1 : 0 ≤ 6 * ‖y‖ ^ 2 := by positivity
    have c2 : 0 ≤ (l + 8 * (l + 1) + 5 * (a * ℓ) ^ 2) * ‖u‖ ^ 2 := by positivity
    rw [hB]; linarith
  have t1 := mul_le_mul_of_nonneg_left ny B0
  have t2 := mul_le_mul_of_nonneg_left nu B0
  have t3 := sq_nonneg ‖u‖
  have t4 := sq_nonneg ‖v‖
  simp only at lo
  rw [e]
  linarith

end one

/-- **Potentials with common growth** and a common field `F` along which they increase. -/
structure Fam [FiniteDimensional ℝ E] {J : Type*} (U : J → E → ℝ) (F : E → E) (P : E → ℝ) (α : ℝ) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (U j)
  one : ∀ j x, 1 ≤ U j x
  slow : ∀ k, Sub (fun p : J × E => U p.1 p.2) fun p => dn k (U p.1) p.2
  pos : Sub (fun p : J × E => U p.1 p.2) fun p => ‖p.2‖
  low : ∀ R : ℝ, ∃ b, ∀ j x, ‖x‖ ≤ R → U j x ≤ b
  force : ∀ j, ∃ S', Force (grd (U j)) S'
  lip : ∃ ℓ : ℝ, ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖
  size : ∃ C : ℝ, ∀ j x, ‖F x‖ ^ 2 ≤ C * U j x
  α0 : 0 < α
  inw : ∀ j x, α * ‖F x‖ ^ 2 + P x ≤ fderiv ℝ (U j) x (F x)
  cont : Continuous P
  top : Tendsto P (cocompact E) atTop

variable [FiniteDimensional ℝ E]

/-- A continuous function that tends to infinity is bounded below, and large outside a ball. -/
theorem coercive {P : E → ℝ} (cP : Continuous P) (tP : Tendsto P (cocompact E) atTop) (t : ℝ) :
    ∃ ρ p : ℝ, 0 ≤ p ∧ (∀ x, -p ≤ P x) ∧ ∀ x, ρ < ‖x‖ → t ≤ P x := by
  have e := tP.eventually_ge_atTop (max t 0)
  rw [← Metric.cobounded_eq_cocompact, (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff] at e
  obtain ⟨ρ, -, hρ⟩ := e
  have far : ∀ x, ρ < ‖x‖ → max t 0 ≤ P x := fun x hx => hρ (by simpa using hx)
  obtain ⟨p, hp⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn cP.continuousOn
  refine ⟨ρ, |p|, abs_nonneg p, fun x => ?_, fun x hx => (le_max_left _ _).trans (far x hx)⟩
  rcases le_or_gt ‖x‖ ρ with c | c
  · have := (hp x (by simpa using c)).trans (le_abs_self p)
    exact (abs_le.mp this).1
  · linarith [far x c, le_max_right t 0, abs_nonneg p]

variable [MeasurableSpace E] [BorelSpace E] {J : Type*} {U : J → E → ℝ} {F : E → E} {P : E → ℝ} {α γ : ℝ}

/-- **The members.** -/
theorem member (H : Fam U F P α) (hγ : 0 < γ) : ∃ (c : Con) (a : ℝ), c.Ok ∧ (∀ j, Mem c γ (grd (U j)) (En a (U j) F)) ∧
    ∀ j z, U j z.1 + ‖z.2‖ ^ 2 ≤ 4 * En a (U j) F z ∧ En a (U j) F z ≤ 2 * (U j z.1 + ‖z.2‖ ^ 2) := by
  obtain ⟨ℓ', hℓ'⟩ := H.lip
  obtain ⟨C', hC'⟩ := H.size
  obtain ⟨ℓ, eℓ⟩ : ∃ ℓ, ℓ = |ℓ'| := ⟨_, rfl⟩
  obtain ⟨C, eC⟩ : ∃ C, C = |C'| := ⟨_, rfl⟩
  have ℓ0 : 0 ≤ ℓ := eℓ ▸ abs_nonneg _
  have C0 : 0 ≤ C := eC ▸ abs_nonneg _
  have α0 := H.α0
  have U0 : ∀ j x, 0 ≤ U j x := fun j x => by linarith [H.one j x]
  have hℓ : ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖ := fun x y => (hℓ' x y).trans (by rw [eℓ]; gcongr; exact le_abs_self _)
  have hC : ∀ j x, ‖F x‖ ^ 2 ≤ C * U j x := fun j x => (hC' j x).trans (by
    rw [eC]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (U0 j x))
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  -- the coefficient of the mixed term
  obtain ⟨a, ha⟩ : ∃ a, a = min (γ / (16 * (ℓ + 1))) (min (α / (8 * γ)) (1 / (2 * (C + 1)))) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : 16 * a * ℓ ≤ γ := by
    have := (le_div_iff₀ (by positivity)).mp (ha ▸ min_le_left _ _ : a ≤ γ / (16 * (ℓ + 1)))
    linarith
  have a2 : 8 * a * γ ≤ α := by
    have := (le_div_iff₀ (by positivity)).mp (ha ▸ (min_le_right _ _).trans (min_le_left _ _) : a ≤ α / (8 * γ))
    linarith
  have aC : a ^ 2 * C ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity)).mp (ha ▸ (min_le_right _ _).trans (min_le_right _ _) : a ≤ 1 / (2 * (C + 1)))
    have b1 : a * C ≤ 1 / 2 := by linarith
    have b2 : a ≤ 1 / 2 := by nlinarith [mul_nonneg a0.le C0]
    nlinarith [mul_nonneg a0.le C0]
  have bd := fun j => En_bounds a0.le (hC j) (U0 j) aC
  have up : ∀ j z, U j z.1 + ‖z.2‖ ^ 2 ≤ 4 * En a (U j) F z := fun j z => by linarith [(bd j z).1, U0 j z.1]
  have V0 : ∀ q : J × (E × E), 0 ≤ En a (U q.1) F q.2 := fun q => by
    linarith [(bd q.1 q.2).1, U0 q.1 q.2.1, sq_nonneg ‖q.2.2‖]
  have U4 : ∀ q : J × (E × E), U q.1 q.2.1 ≤ 4 * En a (U q.1) F q.2 := fun q => by
    linarith [up q.1 q.2, sq_nonneg ‖q.2.2‖]
  -- growth
  have slow : ∀ (i : ℕ) (θ : ℝ), 0 < θ → ∃ A, ∀ (j : J) (z : E × E),
      ‖iteratedFDeriv ℝ i (grd (U j)) z.1‖ ≤ A * exp (θ * En a (U j) F z) := fun i θ hθ => by
    obtain ⟨A, -, hA⟩ := (H.slow (i + 1)).swap (W := fun q : J × (E × E) => En a (U q.1) F q.2) (fun q => (q.1, q.2.1))
      four_pos V0 U4 θ hθ
    refine ⟨A, fun j z => ?_⟩
    rw [norm_grd (H.smooth j)]
    exact ((le_dn le_rfl _ _).trans (le_abs_self _)).trans (hA (j, z))
  have pos : Sub (fun q : J × (E × E) => En a (U q.1) F q.2) fun q => ‖q.2‖ := by
    have b1 := H.pos.swap (W := fun q : J × (E × E) => En a (U q.1) F q.2) (fun q => (q.1, q.2.1)) four_pos V0 U4
    have b2 : Sub (fun q : J × (E × E) => En a (U q.1) F q.2) fun q => ‖q.2.2‖ := Sub.lin four_pos V0 fun q => by
      rw [abs_norm]; nlinarith [up q.1 q.2, U0 q.1 q.2.1, sq_nonneg (‖q.2.2‖ - 1)]
    refine (b1.add b2).mono fun q => ?_
    rw [abs_norm, abs_of_nonneg (by positivity), Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have low : ∀ R : ℝ, ∃ b, ∀ (j : J) (z : E × E), ‖z‖ ≤ R → En a (U j) F z ≤ b := fun R => by
    obtain ⟨b, hb⟩ := H.low R
    refine ⟨2 * (b + R ^ 2), fun j z hz => (bd j z).2.trans ?_⟩
    have c1 := hb j z.1 ((norm_fst_le z).trans hz)
    have c2 : ‖z.2‖ ^ 2 ≤ R ^ 2 := by gcongr; exact (norm_snd_le z).trans hz
    linarith
  -- the drift is negative outside a bounded set
  obtain ⟨ρ, p, p0, hp, hρ⟩ := coercive H.cont H.top ((1 + 4 * γ * D) / a)
  obtain ⟨b, hb⟩ := H.low ρ
  obtain ⟨C₁, eC₁⟩ : ∃ C₁, C₁ = a * p + 4 * γ * D := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = 2 * (b + 4 / γ * (1 + C₁)) := ⟨_, rfl⟩
  have C₁0 : 0 ≤ C₁ := by rw [eC₁]; positivity
  have alt : ∀ (j : J) (z : E × E), 1 ≤ γ / 4 * ‖z.2‖ ^ 2 + a * P z.1 - 4 * γ * D ∨
      (En a (U j) F z ≤ B ∧ -C₁ ≤ γ / 4 * ‖z.2‖ ^ 2 + a * P z.1 - 4 * γ * D) := fun j z => by
    have v0 : 0 ≤ γ / 4 * ‖z.2‖ ^ 2 := by positivity
    have q := mul_le_mul_of_nonneg_left (hp z.1) a0.le
    rcases lt_or_ge ρ ‖z.1‖ with c | c
    · have := mul_le_mul_of_nonneg_left (hρ z.1 c) a0.le
      rw [mul_div_cancel₀ _ a0.ne'] at this
      exact .inl (by linarith)
    · rcases le_or_gt (1 + C₁) (γ / 4 * ‖z.2‖ ^ 2) with d | d
      · exact .inl (by linarith)
      · refine .inr ⟨(bd j z).2.trans ?_, by linarith⟩
        have e1 : ‖z.2‖ ^ 2 ≤ 4 / γ * (1 + C₁) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith
        rw [eB]; linarith [hb j z.1 c]
  choose! S hS using slow
  choose X X0 hX using pos
  choose b' hb' using low
  let K : ℝ → ℝ := fun θ => (1 + θ * C₁ * exp (θ * C₁)) * exp (θ * B)
  refine ⟨⟨1 / 32, fun θ => θ / 2, K, S, fun θ => if h : 0 < θ then X θ h else 0, b', fun R => X 1 one_pos * exp R⟩, a,
    ⟨by norm_num, fun θ h0 h1 => ⟨by positivity, by simp only at h1; linarith⟩, fun θ h0 _ => by simp only [K]; positivity⟩,
    fun j => ?_, fun j z => ⟨up j z, (bd j z).2⟩⟩
  obtain ⟨S', hS'⟩ := H.force j
  obtain ⟨l, el⟩ : ∃ l, l = S' 1 := ⟨_, rfl⟩
  have l0 : 0 ≤ l := el ▸ (norm_nonneg _).trans (hS'.bound 1 le_rfl 0)
  have De : Desc (U j) P (grd (U j)) F l ℓ α := by
    refine ⟨l0, ℓ0, α0, MinibatchInstances.descent (H.smooth j) (grd_eq (U j)) l0
      (el ▸ MinibatchTheorem.lip_of hS'.smooth (hS'.bound 1 le_rfl)), hℓ, fun x => ?_⟩
    have := H.inw j x
    rw [grd_eq] at this; linarith
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun x =>
    (LipschitzWith.of_dist_le_mul (K := ⟨ℓ, ℓ0⟩) fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hℓ x y).continuous.continuousAt
  refine ⟨?_, fun z => V0 (j, z), fun i θ h z => hS i θ h j z, fun θ h z => ?_, fun R z h => hb' R j z h, fun R z h => ?_,
    fun θ h0 h1 => ?_, ⟨S', hS'⟩, En_shift De a0.le (hC j) (U0 j) aC⟩
  · have := (H.smooth j).continuous
    unfold En; fun_prop
  · simp only [h, dif_pos]
    exact (le_abs_self _).trans (hX θ h (j, z))
  · have := (le_abs_self _).trans (hX 1 one_pos (j, z))
    refine this.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (X0 1 one_pos))
    rw [one_mul]; exact h
  · simp only at h1 ⊢
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (1 + 4 * γ + 32 * l / γ)
    refine ⟨n₀, fun n hn z => ?_⟩
    have n1 : 1 + 4 * γ + 32 * l / γ ≤ n := hn₀.trans (by exact_mod_cast hn)
    have q0 : 0 ≤ 32 * l / γ := by positivity
    have n0 : (0 : ℝ) < n := by linarith
    have s1 : 4 * γ * (1 / n) ≤ 1 := by rw [mul_one_div, div_le_one n0]; linarith
    have s2 : 32 * l * (1 / n) ≤ γ := by
      rw [mul_one_div, div_le_iff₀ n0]
      have := (div_le_iff₀ hγ).mp (by linarith : 32 * l / γ ≤ n)
      linarith
    have s3 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one n0]; linarith
    refine (step_exp De hγ a0.le a1 a2 h0.le h1 (by positivity : (0 : ℝ) < 1 / n) s1 s2 z).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hD]
    refine (foster h0 (by linarith) (by positivity) s3 C₁0 (alt j z)).trans (le_of_eq ?_)
    simp only [K]; ring

end RTS.MdlCutMem
