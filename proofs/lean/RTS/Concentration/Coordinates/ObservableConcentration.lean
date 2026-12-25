import RTS.Basics.LinearChains.StationaryChainLimits
import RTS.Concentration.FixedStep.ConcentrationMomentRate

/-!
# Concentration of an observable that follows an attracting map (paper: `ass:C`(ii), (iii))

`rate` is the concentration argument for a general stationary chain `s ↦ Φ(s, ω)`. An observable `obs s = (R, Q)` follows a map
`F a` up to an error of size `ε + O(1/d)`, where the control `a` belongs to a finite set and may depend on the noise. The maps
halve the distance to `c` after `n` steps for every sequence of controls. Then `obs` concentrates at `c`. The part `ε` of the
error is deterministic and only shifts the bound, so the moments of the excess over `C ε` are of order `d^{-p}`.
-/

open MeasureTheory Measure Real
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.CoordRate

open CoordPath AdaptedDistance

section maps
variable {A : Type*} [Fintype A] [Nonempty A]

/-- `sup d(F_{a_k} ∘ ⋯ ∘ F_{a_1} z, c)` over the controls. -/
noncomputable def W (F : A → ℝ × ℝ → ℝ × ℝ) (c : ℝ × ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0, z => dist z c
  | k + 1, z => Finset.univ.sup' Finset.univ_nonempty fun a => W F c k (F a z)

variable {F : A → ℝ × ℝ → ℝ × ℝ} {c : ℝ × ℝ} {g : ℝ}

theorem W_step (k : ℕ) (a : A) (z : ℝ × ℝ) : W F c k (F a z) ≤ W F c (k + 1) z :=
  Finset.le_sup' (f := fun a => W F c k (F a z)) (Finset.mem_univ a)

theorem W_nonneg (k : ℕ) (z : ℝ × ℝ) : 0 ≤ W F c k z := by
  induction k generalizing z with
  | zero => exact dist_nonneg
  | succ k ih => exact (ih _).trans (W_step k (Classical.arbitrary A) z)

theorem W_le {k : ℕ} {z : ℝ × ℝ} {x : ℝ} (h : ∀ a, W F c k (F a z) ≤ x) : W F c (k + 1) z ≤ x :=
  Finset.sup'_le _ _ fun a _ => h a

theorem measurable_W (mF : ∀ a, Measurable (F a)) (k : ℕ) : Measurable (W F c k) := by
  induction k with
  | zero => exact measurable_id.dist measurable_const
  | succ k ih =>
    have := Finset.measurable_sup' (s := (Finset.univ : Finset A)) Finset.univ_nonempty (f := fun a z => W F c k (F a z))
      fun a _ => ih.comp (mF a)
    convert this using 1
    funext z
    rw [Finset.sup'_apply]; rfl

/-- The controlled maps preserve `{Q² ≤ R}` and increase `√R` by at most `g`. -/
def Grow (F : A → ℝ × ℝ → ℝ × ℝ) (g : ℝ) : Prop :=
  ∀ a z, z.2 ^ 2 ≤ z.1 → (F a z).2 ^ 2 ≤ (F a z).1 ∧ √(F a z).1 ≤ √z.1 + g

/-- The controlled maps are Lipschitz on bounded sets. -/
def Lip (F : A → ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ M, ∃ L, 0 ≤ L ∧ ∀ a, ∀ z ∈ XM M, ∀ w ∈ XM M, dist (F a z) (F a w) ≤ L * dist z w

theorem Grow.mem (hF : Grow F g) (g0 : 0 ≤ g) {M : ℝ} (a : A) {z : ℝ × ℝ} (hz : z ∈ XM M) : F a z ∈ XM ((√M + g) ^ 2) := by
  obtain ⟨m, r⟩ := hF a z hz.1
  refine ⟨m, ?_⟩
  exact (sqrt_le_left (by positivity)).mp (r.trans (add_le_add_left (sqrt_le_sqrt hz.2) g))

theorem W_lip (hF : Grow F g) (g0 : 0 ≤ g) (hL : Lip F) (k : ℕ) :
    ∀ M, ∃ L, 0 ≤ L ∧ ∀ z ∈ XM M, ∀ w ∈ XM M, W F c k z ≤ W F c k w + L * dist z w := by
  induction k with
  | zero =>
    refine fun M => ⟨1, zero_le_one, fun z _ w _ => ?_⟩
    have := dist_triangle z w c
    simp only [W]; linarith
  | succ k ih =>
    intro M
    obtain ⟨L1, h1, H1⟩ := ih ((√M + g) ^ 2)
    obtain ⟨L2, h2, H2⟩ := hL M
    refine ⟨L1 * L2, by positivity, fun z hz w hw => W_le fun a => ?_⟩
    have a1 := H1 _ (hF.mem g0 a hz) _ (hF.mem g0 a hw)
    have a2 := mul_le_mul_of_nonneg_left (H2 a z hz w hw) h1
    have a3 := W_step (F := F) (c := c) k a w
    linarith

theorem W_growth (hF : Grow F g) (g0 : 0 ≤ g) (k : ℕ) (z : ℝ × ℝ) (hz : z.2 ^ 2 ≤ z.1) :
    W F c k z ≤ 1 + ‖c‖ + (√z.1 + k * g) ^ 2 := by
  induction k generalizing z with
  | zero =>
    have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz
    have n1 : ‖z‖ ≤ 1 + z.1 := by
      rw [Prod.norm_def, norm_eq_abs, norm_eq_abs, abs_of_nonneg z0]
      refine max_le (by linarith) (abs_le_of_sq_le_sq (by nlinarith) (by linarith))
    have := dist_le_norm_add_norm z c
    simp only [W, Nat.cast_zero, zero_mul, add_zero, sq_sqrt z0]; linarith
  | succ k ih =>
    refine W_le fun a => ?_
    obtain ⟨m, r⟩ := hF a z hz
    refine (ih _ m).trans ?_
    have : (√(F a z).1 + k * g) ^ 2 ≤ (√z.1 + (k + 1 : ℕ) * g) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      push_cast; linarith
    linarith

/-- The adapted distance `∑_{k<n} r^k W_k` with `r^n = 2`. -/
noncomputable def V (F : A → ℝ × ℝ → ℝ × ℝ) (c : ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k * W F c k z

theorem V_nonneg (n : ℕ) (z : ℝ × ℝ) : 0 ≤ V F c n z :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (W_nonneg k z)

theorem dist_le_V {n : ℕ} (hn : n ≠ 0) (z : ℝ × ℝ) : dist z c ≤ V F c n z := by
  have := Finset.single_le_sum (f := fun k => ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k * W F c k z)
    (fun k _ => mul_nonneg (by positivity) (W_nonneg k z)) (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
  simpa [V, W] using this

theorem V_step {n : ℕ} (hn : n ≠ 0) (a : A) {z : ℝ × ℝ} (h : W F c n z ≤ 2⁻¹ * dist z c) :
    V F c n (F a z) ≤ ((2 : ℝ) ^ (1 / (n : ℝ)))⁻¹ * V F c n z := by
  have rn : ((2 : ℝ) ^ (1 / (n : ℝ))) ^ n = 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), one_div_mul_cancel (by exact_mod_cast hn), rpow_one]
  have r0 : 0 < (2 : ℝ) ^ (1 / (n : ℝ)) := by positivity
  unfold V
  generalize (2 : ℝ) ^ (1 / (n : ℝ)) = r at *
  have s1 := Finset.sum_range_succ (fun k => r ^ k * W F c k z) n
  have s2 := Finset.sum_range_succ' (fun k => r ^ k * W F c k z) n
  rw [s1, rn] at s2
  simp only [pow_zero, one_mul] at s2
  have w0 : W F c 0 z = dist z c := rfl
  rw [w0] at s2
  rw [inv_mul_eq_div, le_div_iff₀ r0, Finset.sum_mul]
  have e : ∀ k ∈ Finset.range n, r ^ k * W F c k (F a z) * r ≤ r ^ (k + 1) * W F c (k + 1) z := by
    intro k _
    have := mul_le_mul_of_nonneg_left (W_step (F := F) (c := c) k a z) (by positivity : 0 ≤ r ^ (k + 1))
    calc _ = r ^ (k + 1) * W F c k (F a z) := by ring
      _ ≤ _ := this
  refine (Finset.sum_le_sum e).trans ?_
  linarith

theorem measurable_V (mF : ∀ a, Measurable (F a)) (n : ℕ) : Measurable (V F c n) :=
  Finset.measurable_fun_sum _ fun k _ => (measurable_W mF k).const_mul _

theorem V_lip (hF : Grow F g) (g0 : 0 ≤ g) (hL : Lip F) (n : ℕ) (M : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ z ∈ XM M, ∀ w ∈ XM M, V F c n z ≤ V F c n w + L * dist z w := by
  choose L L0 H using fun k => W_lip (c := c) hF g0 hL k M
  refine ⟨∑ k ∈ Finset.range n, ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k * L k,
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (L0 k), fun z hz w hw => ?_⟩
  unfold V
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have r0 : 0 ≤ ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (H k z hz w hw) r0]

theorem V_growth (hF : Grow F g) (g0 : 0 ≤ g) (n : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → V F c n z ≤ B * (1 + z.1) := by
  refine ⟨∑ k ∈ Finset.range n, ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k * (3 + 2 * (k * g) ^ 2 + ‖c‖), by positivity, fun z hz => ?_⟩
  unfold V
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((W_growth hF g0 k z hz).trans ?_) (by positivity)
  have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz
  have s := sq_sqrt z0
  nlinarith [sq_nonneg (√z.1 - k * g), mul_nonneg z0 (by positivity : 0 ≤ 1 + 2 * (k * g) ^ 2 + ‖c‖)]

end maps

set_option maxHeartbeats 2000000 in
/-- **Concentration.** The conclusion bounds the moments of the excess of the distance to `c` over `Cp ε`. -/
theorem rate {A : Type} [Fintype A] [Nonempty A] {F : A → ℝ × ℝ → ℝ × ℝ} {c : ℝ × ℝ} {g : ℝ} (g0 : 0 ≤ g)
    (mF : ∀ a, Measurable (F a)) (hF : Grow F g) (hL : Lip F)
    (half : ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M, W F c n z ≤ 2⁻¹ * dist z c) {rs η C : ℝ} (rs0 : 0 ≤ rs) (η0 : 0 < η) (C0 : 0 ≤ C)
    {p : ℕ} (hp : p ≠ 0) : ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (S Ω : Type) [MeasurableSpace S] [MeasurableSpace Ω] (Φ : S × Ω → S)
    (N : Measure Ω) [IsProbabilityMeasure N] (obs : S → ℝ × ℝ) (ctrl : Ω → A) (d ε : ℝ) (μ : Measure S) [IsProbabilityMeasure μ],
      Measurable Φ → Measurable obs → (∀ s, (obs s).2 ^ 2 ≤ (obs s).1) →
      (∀ s ω, √(obs (Φ (s, ω))).1 ≤ √(obs s).1 + g) →
      (∀ s, √(obs s).1 ≤ rs + 1 → ∫⁻ ω, ENNReal.ofReal ((max (dist (obs (Φ (s, ω))) (F (ctrl ω) (obs s)) - C * ε) 0) ^ p) ∂N ≤
        ENNReal.ofReal (C * (1 / d) ^ p)) → 0 ≤ ε → D₀ ≤ d → Stat Φ N μ →
      ∫⁻ s, ENNReal.ofReal (exp (η * d * √(obs s).1)) ∂μ ≤ ENNReal.ofReal (2 * exp (η * d * rs)) →
      ∫⁻ s, ENNReal.ofReal ((max (dist (obs s) c - Cp * ε) 0) ^ p) ∂μ ≤ ENNReal.ofReal (Cp * (1 / d) ^ p) := by
  obtain ⟨M, hM⟩ : ∃ M, M = rs + 1 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨n, hn, Hn⟩ := half (M ^ 2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ((2 : ℝ) ^ (1 / (n : ℝ)))⁻¹ := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ρ1 : ρ < 1 := by rw [hρ]; exact rate_lt hn
  have ρ2 : 0 < 1 - ρ := by linarith
  obtain ⟨U, hU⟩ : ∃ U, U = V F c n := ⟨_, rfl⟩
  have U0 : ∀ z, 0 ≤ U z := by rw [hU]; exact V_nonneg n
  obtain ⟨L, L0, HL⟩ := V_lip (c := c) hF g0 hL n ((M + g) ^ 2)
  obtain ⟨B, B0, HB⟩ := V_growth (c := c) hF g0 n
  rw [← hU] at HL HB
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = ((1 - ρ)⁻¹) ^ p * L ^ p := ⟨_, rfl⟩
  have A10 : 0 ≤ A1 := by rw [hA1]; positivity
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = B ^ p * (2 ^ p * exp (p * g)) := ⟨_, rfl⟩
  have A20 : 0 ≤ A2 := by rw [hA2]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = A1 * C + A2 * exp (p * M) * 2 * (p ! * (1 / η) ^ p) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = K / (1 - ρ) + L * C / (1 - ρ) := ⟨_, rfl⟩
  have q1 : 0 ≤ K / (1 - ρ) := by positivity
  have q2 : 0 ≤ L * C / (1 - ρ) := by positivity
  refine ⟨Cp, by rw [hCp]; positivity, max 1 (p / η), ?_⟩
  intro S Ω _ _ Φ N _ obs ctrl d ε μ _ mΦ mobs om og err ε0 hd hμ em
  have d1 : 1 ≤ d := (le_max_left _ _).trans hd
  have d0 : 0 < d := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = η * d := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have pt : (p : ℝ) ≤ t := by
    have := (le_max_right _ _).trans hd
    rw [div_le_iff₀ η0] at this; rw [ht]; linarith
  rw [← ht] at em
  obtain ⟨r, hr⟩ : ∃ r : S → ℝ, r = fun s => √(obs s).1 := ⟨_, rfl⟩
  have r0 : ∀ s, 0 ≤ r s := fun s => by rw [hr]; exact sqrt_nonneg _
  have rsq : ∀ s, (obs s).1 = r s ^ 2 := fun s => by rw [hr]; exact (sq_sqrt ((sq_nonneg _).trans (om s))).symm
  have rg : ∀ s ω, r (Φ (s, ω)) ≤ r s + g := fun s ω => by rw [hr]; exact og s ω
  have er : ∀ s, √(obs s).1 = r s := fun s => by rw [hr]
  simp only [er] at em err
  have mr : Measurable r := by rw [hr]; fun_prop
  obtain ⟨v, hv⟩ : ∃ v, v = L * C / (1 - ρ) * ε := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have vρ : v * (1 - ρ) = L * (C * ε) := by rw [hv]; field_simp
  obtain ⟨X, hX⟩ : ∃ X : S → ℝ, X = fun s => max (U (obs s) - v) 0 := ⟨_, rfl⟩
  have X0 : ∀ s, 0 ≤ X s := fun s => by rw [hX]; exact le_max_right _ _
  have XU : ∀ s, X s ≤ U (obs s) := fun s => by rw [hX]; exact max_le (by linarith) (U0 _)
  have Um : Measurable U := by rw [hU]; exact measurable_V mF n
  have mX : Measurable X := by rw [hX]; exact ((Um.comp mobs).sub_const v).max measurable_const
  have mXp : Measurable fun s => ENNReal.ofReal (X s ^ p) := (mX.pow_const p).ennreal_ofReal
  have mE : Measurable fun s => ENNReal.ofReal (exp (t * r s)) := by fun_prop
  -- growth of `X` along one step
  have gr : ∀ s ω, X (Φ (s, ω)) ^ p ≤ A2 * exp (p * r s) := by
    intro s ω
    calc _ ≤ (B * (1 + (r s + g) ^ 2)) ^ p := by
          refine pow_le_pow_left₀ (X0 _) (((XU _).trans (HB _ (om _))).trans ?_) p
          rw [rsq]
          have := pow_le_pow_left₀ (r0 _) (rg s ω) 2
          gcongr
      _ ≤ B ^ p * (2 ^ p * exp (p * (r s + g))) := by
          rw [mul_pow]; gcongr; exact ConcentrationRate.poly_exp (add_nonneg (r0 s) g0) p
      _ = _ := by rw [hA2, mul_add, exp_add]; ring
  -- finiteness
  have fin : ∫⁻ s, ENNReal.ofReal (X s ^ p) ∂μ ≠ ∞ := by
    rw [hμ.lint mΦ mXp]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal A2 * ENNReal.ofReal (2 * exp (t * rs)))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    refine le_trans ?_ (mul_le_mul_right em _)
    rw [← lintegral_const_mul _ mE]
    refine lintegral_mono fun s => Op_le fun ω => ?_
    rw [← ENNReal.ofReal_mul A20]
    refine ENNReal.ofReal_le_ofReal ((gr s ω).trans ?_)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right pt (r0 s))) A20
  -- one step
  have stp : ∀ s, Op Φ N (fun s => ENNReal.ofReal (X s ^ p)) s ≤
      ENNReal.ofReal ρ * ENNReal.ofReal (X s ^ p) + ENNReal.ofReal (A1 * C * (1 / d) ^ p) +
        ENNReal.ofReal (A2 * exp (p * M) * exp (-(t * M))) * ENNReal.ofReal (exp (t * r s)) := by
    intro s
    rcases le_or_gt (r s) M with hs | hs
    · refine le_trans ?_ le_self_add
      have os : obs s ∈ XM (M ^ 2) := ⟨om s, by rw [rsq]; exact pow_le_pow_left₀ (r0 s) hs 2⟩
      have ptw : ∀ ω, ENNReal.ofReal (X (Φ (s, ω)) ^ p) ≤ ENNReal.ofReal (ρ * X s ^ p) + ENNReal.ofReal A1 *
          ENNReal.ofReal ((max (dist (obs (Φ (s, ω))) (F (ctrl ω) (obs s)) - C * ε) 0) ^ p) := by
        intro ω
        have Fs : F (ctrl ω) (obs s) ∈ XM ((M + g) ^ 2) := by
          have := hF.mem g0 (ctrl ω) os; rwa [sqrt_sq M0] at this
        have Vs : U (F (ctrl ω) (obs s)) ≤ ρ * U (obs s) := by rw [hU, hρ]; exact V_step hn _ (Hn _ os)
        have o1 : obs (Φ (s, ω)) ∈ XM ((M + g) ^ 2) := ⟨om _, by
          rw [rsq]; exact pow_le_pow_left₀ (r0 _) ((rg s ω).trans (by linarith)) 2⟩
        have l := HL _ o1 _ Fs
        obtain ⟨E, hE⟩ : ∃ E, E = max (dist (obs (Φ (s, ω))) (F (ctrl ω) (obs s)) - C * ε) 0 := ⟨_, rfl⟩
        have E0 : 0 ≤ E := by rw [hE]; exact le_max_right _ _
        have E1 : dist (obs (Φ (s, ω))) (F (ctrl ω) (obs s)) ≤ E + C * ε := by
          have := le_max_left (dist (obs (Φ (s, ω))) (F (ctrl ω) (obs s)) - C * ε) 0
          rw [← hE] at this; linarith
        rw [← hE, ← ENNReal.ofReal_mul A10, ← ENNReal.ofReal_add (mul_nonneg ρ0 (pow_nonneg (X0 _) p))
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have x1 : X (Φ (s, ω)) ≤ ρ * X s + L * E := by
          have a : U (obs s) - v ≤ X s := by rw [hX]; exact le_max_left _ _
          have b := mul_le_mul_of_nonneg_left a ρ0
          have b2 := mul_le_mul_of_nonneg_left E1 L0
          have h0 : 0 ≤ ρ * X s + L * E := add_nonneg (mul_nonneg ρ0 (X0 _)) (mul_nonneg L0 E0)
          have : X (Φ (s, ω)) = max (U (obs (Φ (s, ω))) - v) 0 := by rw [hX]
          rw [this]
          refine max_le ?_ h0
          nlinarith
        calc _ ≤ (ρ * X s + L * E) ^ p := pow_le_pow_left₀ (X0 _) x1 p
          _ ≤ _ := ConcentrationRate.conv_pow ρ0 ρ1 (X0 _) (mul_nonneg L0 E0) p
          _ = _ := by rw [hA1, mul_pow L]; ring
      calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (ρ * X s ^ p) + ENNReal.ofReal A1 *
              ENNReal.ofReal ((max (dist (obs (Φ (s, ω))) (F (ctrl ω) (obs s)) - C * ε) 0) ^ p)) ∂N := lintegral_mono ptw
        _ = ENNReal.ofReal (ρ * X s ^ p) + ENNReal.ofReal A1 *
              ∫⁻ ω, ENNReal.ofReal ((max (dist (obs (Φ (s, ω))) (F (ctrl ω) (obs s)) - C * ε) 0) ^ p) ∂N := by
            rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp
        _ ≤ ENNReal.ofReal (ρ * X s ^ p) + ENNReal.ofReal A1 * ENNReal.ofReal (C * (1 / d) ^ p) := by
            gcongr; exact err s (by rw [← hM]; exact hs)
        _ = _ := by
            rw [ENNReal.ofReal_mul ρ0, ← ENNReal.ofReal_mul A10]; congr 2; ring
    · refine le_add_left (Op_le fun ω => ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((gr s ω).trans ?_)
      rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) A20
      nlinarith
  -- the tail term
  have tl : ENNReal.ofReal (A2 * exp (p * M) * exp (-(t * M))) * ∫⁻ s, ENNReal.ofReal (exp (t * r s)) ∂μ ≤
      ENNReal.ofReal (A2 * exp (p * M) * 2 * (p ! * (1 / η) ^ p) * (1 / d) ^ p) := by
    refine (mul_le_mul_right em _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : exp (-(t * M)) * exp (t * rs) = exp (-t) := by rw [← exp_add, hM]; congr 1; ring
    have e2 : exp (-t) ≤ p ! * (1 / η) ^ p * (1 / d) ^ p := by
      have k := pow_div_factorial_le_exp t t0.le p
      calc exp (-t) = 1 / exp t := by rw [exp_neg, one_div]
        _ ≤ 1 / (t ^ p / p !) := one_div_le_one_div_of_le (by positivity) k
        _ = _ := by rw [ht, one_div_div, mul_pow, div_pow, div_pow, one_pow]; field_simp
    calc _ = A2 * exp (p * M) * 2 * (exp (-(t * M)) * exp (t * rs)) := by ring
      _ ≤ A2 * exp (p * M) * 2 * (p ! * (1 / η) ^ p * (1 / d) ^ p) := by rw [e1]; gcongr
      _ = _ := by ring
  -- conclusion
  have main : ∫⁻ s, ENNReal.ofReal (X s ^ p) ∂μ ≤ ENNReal.ofReal (K * (1 / d) ^ p / (1 - ρ)) := by
    have k : ∫⁻ s, ENNReal.ofReal (X s ^ p) ∂μ ≤
        ENNReal.ofReal ρ * ∫⁻ s, ENNReal.ofReal (X s ^ p) ∂μ + ENNReal.ofReal (K * (1 / d) ^ p) := by
      conv_lhs => rw [hμ.lint mΦ mXp]
      refine (lintegral_mono stp).trans ?_
      rw [lintegral_add_right _ (mE.const_mul _), lintegral_add_right _ measurable_const,
        lintegral_const_mul _ mXp, lintegral_const_mul _ mE, lintegral_const, measure_univ, mul_one, add_assoc]
      refine add_le_add_right ((add_le_add_right tl _).trans_eq ?_) _
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; rw [hK]; ring
    rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_sub _ ρ0, ENNReal.ofReal_one]
    generalize ∫⁻ s, ENNReal.ofReal (X s ^ p) ∂μ = I at *
    have r1 : ENNReal.ofReal ρ < 1 := by rwa [ENNReal.ofReal_lt_one]
    rw [ENNReal.le_div_iff_mul_le (.inl (tsub_pos_of_lt r1).ne') (.inl (by simp)),
      ENNReal.mul_sub (fun _ _ => fin), mul_one, tsub_le_iff_left, mul_comm I]
    exact k
  calc _ ≤ ∫⁻ s, ENNReal.ofReal (X s ^ p) ∂μ := by
        refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ p)
        rw [hX]
        refine max_le_max ?_ le_rfl
        have a : dist (obs s) c ≤ U (obs s) := by rw [hU]; exact dist_le_V hn _
        have b : v ≤ Cp * ε := by rw [hv, hCp]; exact mul_le_mul_of_nonneg_right (by linarith) ε0
        linarith
    _ ≤ _ := main.trans (ENNReal.ofReal_le_ofReal (by
        rw [mul_div_right_comm, hCp]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

end RTS.CoordRate
