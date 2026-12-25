import RTS.Models.PoissonModels.FamilyHarris

/-!
# Derivatives of the normalized sums, uniform over a family (fourth part of `MdlDec`)

`deriv_decay`: all derivatives of the centered expectations decay geometrically in the time `m / n`. For `m ≥ n` this is `Merge` applied to
the expectation after `m - n` steps, which is small by `MdlDecHarris.decay`, and for `m < n` it is `Keep`.
`pot_bound`: the derivatives of the normalized sums `ChainPoisson.pot` are bounded with constants from the family.
`pot_step`: one step changes `pot` by about `-(g - avg g) / n`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlDecPot

open ShiftedNoise KineticChain Schedules MdlDefs MdlDecFoster MdlDecHarris ChainPoisson DerivNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : E → E} {γ : ℝ} {V : E × E → ℝ} {θ κ K : ℝ} {n₀ : ℕ} {G : ℕ → ℝ → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rated_le {g : E × E → ℝ} (hg : Rated V G g) (k : ℕ) (h0 : 0 < θ) (z : E × E) :
    dn k g z ≤ |G k θ| * exp (θ * V z) :=
  (hg.2 k θ h0 z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)

theorem rated_gr {g : E × E → ℝ} (hg : Rated V G g) (h0 : 0 < θ) : Gr V θ |G 0 θ| g :=
  ⟨hg.1.continuous.measurable, fun z => (norm_le_dn 0 g z).trans (rated_le hg 0 h0 z)⟩

variable (E) in
/-- The limits of the expectations are bounded over the family. -/
theorem avg_bound {c : Con} (hc : c.Ok) (hγ : 0 < γ) (G : ℕ → ℝ → ℝ) (h0 : 0 < θ) (h1 : θ ≤ c.θ₀) : ∃ M, 0 ≤ M ∧
    ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∀ n₀, Foster s γ V θ (c.κ θ) (c.K θ) n₀ → ∀ n ≥ n₀, ∀ g, Rated V G g →
      |avg s γ n g| ≤ M := by
  obtain ⟨C, ρ, C0, ρ0, ρ1, hD⟩ := decay E hc hγ h0 h1
  refine ⟨(1 + C) * |G 0 θ| * exp (θ * c.b 0), by positivity, fun s V h n₀ F n hn g hg => ?_⟩
  have gr := rated_gr hg h0
  have q := hD s V h n₀ F n hn _ g gr 0 0
  rw [Foster.Ex_zero, Nat.zero_div, pow_zero, mul_one] at q
  have a1 := gr.2 0
  have a2 : exp (θ * V 0) ≤ exp (θ * c.b 0) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.low 0 0 (by simp)) h0.le)
  have t := abs_sub_abs_le_abs_sub (avg s γ n g) (g 0)
  rw [abs_sub_comm] at t
  have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ (1 + C) * |G 0 θ|)
  linarith

variable (E) in
/-- All derivatives of the centered expectations decay, with constants from the family. -/
theorem deriv_decay (hM : Merge E) (hK : Keep E) {c : Con} (hc : c.Ok) (hγ : 0 < γ) (G : ℕ → ℝ → ℝ) (k : ℕ) (h0 : 0 < θ)
    (h1 : 4 * θ ≤ c.θ₀) : ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      ∀ n ≥ n₁, ∀ g, Rated V G g → ∀ m, ContDiff ℝ ∞ (Ex s γ n g m) ∧
        ∀ z, dn k (fun z => Ex s γ n g m z - avg s γ n g) z ≤ C * ρ ^ (m / n) * exp (2 * θ * V z) := by
  have h1' : θ ≤ c.θ₀ := by linarith
  obtain ⟨C, ρ, C0, ρ0, ρ1, hD⟩ := decay E hc hγ h0 h1'
  obtain ⟨M, M0, hav⟩ := avg_bound E hc hγ G h0 h1'
  obtain ⟨C₁, C10, hm⟩ := hM c hc γ hγ k θ h0 h1
  obtain ⟨C₂, C20, hk⟩ := hK c hc γ hγ k θ h0 h1
  refine ⟨C₂ * |G k θ| + M + C₁ * (C * |G 0 θ|) / ρ, ρ, by positivity, ρ0, ρ1, ?_⟩
  intro s V h
  obtain ⟨n₀, F⟩ := Foster.of_mem hc h h0 h1'
  obtain ⟨n₁, hm⟩ := hm s V h
  obtain ⟨n₂, hk⟩ := hk s V h
  refine ⟨max n₀ (max n₁ n₂), (by have := F.n2; omega : 1 ≤ n₀).trans (le_max_left _ _), fun n hn g hg m => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have n0 : 0 < n := by have := F.n2; omega
  have gr := rated_gr hg h0
  have av := hav s V h n₀ F n hn0 g hg
  have W1 : ∀ z, 1 ≤ exp (2 * θ * V z) := fun z => one_le_exp (mul_nonneg (by positivity) (F.V0 z))
  rcases lt_or_ge m n with hmn | hmn
  · obtain ⟨c1, c2⟩ := hk n hn2 m hmn.le |G k θ| g hg.1 (fun i => ⟨G i θ, hg.2 i θ h0⟩) (rated_le hg k h0)
    refine ⟨c1, fun z => (dn_sub c1 contDiff_const k z).trans ?_⟩
    rw [dn_const, Nat.div_eq_of_lt hmn, pow_zero, mul_one]
    have a1 := c2 z
    have a3 : 0 ≤ C₁ * (C * |G 0 θ|) / ρ * exp (2 * θ * V z) := by positivity
    have a4 := mul_le_mul_of_nonneg_left (W1 z) M0
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have gm := F.Ex_le hn0 gr m
    have Gm : Gr V θ (C * |G 0 θ| * ρ ^ (m / n)) fun z => Ex s γ n g m z - avg s γ n g :=
      ⟨gm.1.sub_const _, fun z => hD s V h n₀ F n hn0 _ g gr m z⟩
    obtain ⟨c1, c2⟩ := hm n hn1 _ _ Gm
    have e : Ex s γ n (fun z => Ex s γ n g m z - avg s γ n g) n = fun z => Ex s γ n g (n + m) z - avg s γ n g := by
      funext z
      rw [F.Ex_sub hn0 gm (F.gr_const (avg s γ n g)), ChainDecay.Ex_const, ← F.semigroup hn0 gr]
    rw [e] at c1 c2
    refine ⟨by simpa using c1.add (contDiff_const (c := avg s γ n g)), fun z => (c2 z).trans ?_⟩
    rw [Nat.add_div_left m n0, pow_succ]
    have a1 : 0 ≤ (C₂ * |G k θ| + M) * (ρ ^ (m / n) * ρ) * exp (2 * θ * V z) := by positivity
    have e2 : C₁ * (C * |G 0 θ|) / ρ * (ρ ^ (m / n) * ρ) * exp (2 * θ * V z) =
        C₁ * (C * |G 0 θ| * ρ ^ (m / n)) * exp (2 * θ * V z) := by field_simp
    rw [add_mul, add_mul, e2]
    linarith

variable (E) in
/-- **The derivatives of the normalized sums** are bounded with constants from the family, for every exponent. -/
theorem pot_bound (hM : Merge E) (hK : Keep E) {c : Con} (hc : c.Ok) (hγ : 0 < γ) (G : ℕ → ℝ → ℝ) (k : ℕ) (h0 : 0 < θ) :
    ∃ C, 0 ≤ C ∧ ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ g, Rated V G g →
      ContDiff ℝ ∞ (pot s γ n g) ∧ ∀ z, dn k (pot s γ n g) z ≤ C * exp (θ * V z) := by
  obtain ⟨η, hη⟩ : ∃ η, η = min (θ / 2) (c.θ₀ / 4) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact lt_min (by linarith) (by linarith [hc.θ0])
  have η1 : 2 * η ≤ θ := by have := min_le_left (θ / 2) (c.θ₀ / 4); rw [hη]; linarith
  have η2 : 4 * η ≤ c.θ₀ := by have := min_le_right (θ / 2) (c.θ₀ / 4); rw [hη]; linarith
  obtain ⟨C, ρ, C0, ρ0, ρ1, hC⟩ := deriv_decay E hM hK hc hγ G k η0 η2
  have p : 0 < 1 - ρ := by linarith
  refine ⟨C * (1 / (1 - ρ)), by positivity, fun s V h => ?_⟩
  obtain ⟨n₁, n1, hC⟩ := hC s V h
  refine ⟨n₁, n1, fun n hn g hg => ?_⟩
  have n0 : 0 < n := by omega
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have c1 : ∀ m, ContDiff ℝ ∞ fun z => Ex s γ n g m z - avg s γ n g := fun m => (hC n hn g hg m).1.sub contDiff_const
  have c2 : ∀ m, ContDiff ℝ ∞ fun z => (1 / (n : ℝ)) • (Ex s γ n g m z - avg s γ n g) := fun m => (c1 m).const_smul (1 / (n : ℝ))
  refine ⟨ContDiff.sum fun m _ => c2 m, fun z => ?_⟩
  refine (dn_sum (range (n * n)) (fun m _ => c2 m) k z).trans ?_
  calc _ ≤ ∑ m ∈ range (n * n), 1 / (n : ℝ) * (C * ρ ^ (m / n) * exp (2 * η * V z)) := by
        refine sum_le_sum fun m _ => ?_
        rw [dn_smul (c1 m), abs_of_pos (by positivity)]
        gcongr; exact (hC n hn g hg m).2 z
    _ = 1 / n * C * exp (2 * η * V z) * ∑ m ∈ range (n * n), ρ ^ (m / n) := by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    _ ≤ 1 / n * C * exp (2 * η * V z) * (n * (1 / (1 - ρ))) := by
        gcongr; exact geom_blocks ρ0 ρ1 n0 n
    _ = C * (1 / (1 - ρ)) * exp (2 * η * V z) := by field_simp
    _ ≤ _ := by
        have := h.nonneg z
        gcongr

/-- One step changes `pot` by minus the centered test function, up to a geometrically small term. -/
theorem pot_step (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) {A D ρ : ℝ} {g : E × E → ℝ} (hg : Gr V θ A g)
    (hd : ∀ m z, |Ex s γ n g m z - avg s γ n g| ≤ D * ρ ^ (m / n) * exp (θ * V z)) (z : E × E) :
    |n * (Ex s γ n (pot s γ n g) 1 z - pot s γ n g z) + (g z - avg s γ n g)| ≤ D * ρ ^ n * exp (θ * V z) := by
  have n0 : 0 < n := by have := F.n2; omega
  have n0' : (n : ℝ) ≠ 0 := (F.pos hn).ne'
  have i1 : ∀ m, Integrable (fun o => Ex s γ n g m (pth s γ (1 / n) z 1 o)) (PN E) := fun m =>
    F.integrable hn (F.Ex_le hn hg m) z 1
  have e1 : Ex s γ n (pot s γ n g) 1 z =
      ∑ m ∈ range (n * n), (1 / (n : ℝ)) • (Ex s γ n g (m + 1) z - avg s γ n g) := by
    have q := integral_finsetSum (μ := PN E) (range (n * n))
      (f := fun m o => (1 / (n : ℝ)) • (Ex s γ n g m (pth s γ (1 / n) z 1 o) - avg s γ n g))
      fun m _ => ((i1 m).sub (integrable_const _)).smul (1 / (n : ℝ))
    refine Eq.trans q (sum_congr rfl fun m _ => ?_)
    have a : Ex s γ n g (m + 1) z = ∫ o, Ex s γ n g m (pth s γ (1 / n) z 1 o) ∂PN E := by
      rw [add_comm]; exact F.semigroup hn hg 1 m z
    change ∫ o, (1 / (n : ℝ)) • (Ex s γ n g m (pth s γ (1 / n) z 1 o) - avg s γ n g) ∂PN E =
      (1 / (n : ℝ)) • (Ex s γ n g (m + 1) z - avg s γ n g)
    rw [integral_smul, integral_sub (i1 m) (integrable_const _), a]
    simp
  have e2 : Ex s γ n (pot s γ n g) 1 z - pot s γ n g z = (1 / (n : ℝ)) * (Ex s γ n g (n * n) z - g z) := by
    rw [e1, pot, ← sum_sub_distrib]
    have : ∀ m, (1 / (n : ℝ)) • (Ex s γ n g (m + 1) z - avg s γ n g) -
        (1 / (n : ℝ)) • (Ex s γ n g m z - avg s γ n g) =
        (1 / (n : ℝ)) * Ex s γ n g (m + 1) z - (1 / (n : ℝ)) * Ex s γ n g m z := fun m => by
      simp only [smul_eq_mul]; ring
    simp only [this]
    rw [sum_range_sub fun m => (1 / (n : ℝ)) * Ex s γ n g m z, Foster.Ex_zero]
    ring
  have := hd (n * n) z
  rw [Nat.mul_div_cancel _ n0] at this
  rw [e2]
  convert this using 2
  field_simp; ring

end RTS.MdlDecPot
