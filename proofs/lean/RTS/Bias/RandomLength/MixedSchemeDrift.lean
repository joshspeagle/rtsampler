import RTS.Bias.RandomLength.MixedSchemeTrajectories

/-!
# A drift condition for steps with different schemes (paper: `prop:random-scheme`, compare `lem:gc-drift`(i))

`track_mix` follows a trajectory in which every step uses its own scheme: far from the origin the velocity turns towards the
score within a path length `O(1/|s(x)|)`, because `BiasDrift.pass` holds for every scheme with the same constants. So `|x|`
decreases by a fixed amount for every choice of the schemes unless the velocity starts close to the outward direction
(`inward_mix`), and `e^{λ|x|}` has a drift condition with constants that do not depend on the number of steps (`drift_mix`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.MixtDrift

open Sampler FlowSteps AvgKick BiasHarris BiasKernel BiasMain BiasRun BiasTame BiasDrift ShadowThm ShadowDensity MixtWord

section det

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type*} {l : J → List Sub}

/-- A trajectory with a different scheme in every step. -/
theorem track_mix {F : E → E} {e x₀ : E} (he : ‖e‖ = 1) {c σ₀ κ S h G : ℝ} (c0 : 0 < c) (s0 : 0 < σ₀) (κ0 : 0 < κ) (h0 : 0 < h)
    (hF : ∀ y, ‖y - x₀‖ ≤ S → ∃ d, ‖d‖ ≤ G ∧ F y = c • (σ₀ • e + d)) (hl : ∀ j, Pos (l j)) (hd : ∀ j, dsum (l j) = 1)
        (hk : ∀ j, ksum (l j) = 1)
    {A : ℝ} (hA : A = h / (1 - exp (-(h * c * σ₀ * κ / 2)))) :
    ∀ (w : List J) (z : Phase E), ‖z.1 - x₀‖ + w.length * h ≤ S → dv e z.2 + w.length * (h * c * G ^ 2 / (2 * σ₀)) ≤ 2 - κ →
      w.length * h - ⟪(st F (mw l h w) z).1 - z.1, e⟫ ≤ A * dv e z.2 + (A + h) * (w.length * (h * c * G ^ 2 / (2 * σ₀))) := by
  obtain ⟨q, hq⟩ : ∃ q, q = exp (-(h * c * σ₀ * κ / 2)) := ⟨_, rfl⟩
  have q1 : q < 1 := by rw [hq, ← exp_zero]; exact exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  have q0 : 0 < q := by rw [hq]; exact exp_pos _
  rw [← hq] at hA
  have A0 : 0 < A := by rw [hA]; exact div_pos h0 (by linarith)
  have Aq : h + A * q = A := by rw [hA]; have : 1 - q ≠ 0 := by linarith
                                field_simp; ring
  obtain ⟨ε, hε⟩ : ∃ ε, ε = h * c * G ^ 2 / (2 * σ₀) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  rw [← hε]
  intro w
  induction w with
  | nil => intro z _ _; simp only [mw_nil, st, List.map_nil, run]; simp; exact mul_nonneg A0.le (dv_nonneg he _)
  | cons j w ih =>
    intro z h1 h2
    rw [List.length_cons] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    have da : darc (l j) = 1 := by rw [(hl j).dsum, hd]
    have Q0 : 0 ≤ (w.length : ℝ) * ε := by positivity
    have z0 := dv_nonneg he z.2
    have K0 : 0 ≤ (w.length : ℝ) * h := by positivity
    obtain ⟨p1, p2⟩ := pass he c0.le s0 κ0.le h0.le hF (l j) (hl j) z (by rw [da]; linarith) (by rw [hk, ← hε]; linarith)
    rw [hk, ← hε, mul_one, mul_one, ← hq] at p1
    rw [hk, da, ← hε, mul_one, mul_one] at p2
    obtain ⟨z', hz'⟩ : ∃ z', z' = st F ((l j).map (scale h)) z := ⟨_, rfl⟩
    rw [← hz'] at p1 p2
    have dz : ‖z'.1 - z.1‖ ≤ h := by
      have := st_disp (F := F) (l j) h0.le z
      rw [da, mul_one, ← hz'] at this; exact this
    have qz : q * dv e z.2 ≤ dv e z.2 := mul_le_of_le_one_left z0 q1.le
    have i := ih z' (by
      have : z'.1 - x₀ = (z'.1 - z.1) + (z.1 - x₀) := by abel
      rw [this]; have := norm_add_le (z'.1 - z.1) (z.1 - x₀); linarith) (by linarith)
    rw [mw_cons, st_append, ← hz']
    have e3 : (st F (mw l h w) z').1 - z.1 = ((st F (mw l h w) z').1 - z'.1) + (z'.1 - z.1) := by abel
    rw [e3, inner_add_left]
    have x1 := mul_le_mul_of_nonneg_left p1 A0.le
    have x2 : A * (q * dv e z.2 + ε) + h * (dv e z.2 + ε) = A * dv e z.2 + (A + h) * ε := by linear_combination dv e z.2 * Aq
    linarith

end det

section prob

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} {l : J → List Sub} {L : E → ℝ} {m b M Γ γ : ℝ}

/-- Far from the origin the trajectory ends closer to the origin for every choice of the schemes, unless the velocity starts
close to the outward direction. -/
theorem inward_mix (h : Tame L m b M Γ γ) (hl : ∀ j, Pos (l j)) (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1)
    (hD : 2 ≤ Module.finrank ℝ E)
    {S : ℝ} (S0 : 0 < S) : ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ K₀ : ℕ, 0 < K₀ ∧
      ∀ K ≥ K₀, ∀ (x : E), R₀ ≤ ‖x‖ → ‖(‖scr L x‖)⁻¹ • scr L x‖ = 1 ∧
        ∀ (u : Dir E) (ω : Fin K → J), dv ((‖scr L x‖)⁻¹ • scr L x) u ≤ 2 - 2 * κ → ‖mF L l S K (x, (u, ω))‖ ≤ ‖x‖ - δ := by
  have m0 := h.m0
  have M0 := h.M0
  have b0 := h.b0
  have cn := ShadowThm.cod_ne hD
  obtain ⟨c, hc⟩ : ∃ c, c = (cod E : ℝ)⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (m / (4 * M)) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; exact lt_min one_pos (by positivity)
  have μ1 : μ ≤ 1 := by rw [hμ]; exact min_le_left _ _
  have μ2 : μ ≤ m / (4 * M) := by rw [hμ]; exact min_le_right _ _
  refine ⟨S * μ / 4, by positivity, fun κ κ0 κ1 => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = S * (M * S) ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = c * Q / κ := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = 768 / (c * κ * (S * μ ^ 2)) := ⟨_, rfl⟩
  have X10 : 0 < X1 := by rw [hX1]; positivity
  have X20 : 0 < X2 := by rw [hX2]; positivity
  have s0 := norm_nonneg (scr L 0)
  have y1 : 0 ≤ 4 * b / m := by positivity
  have y2 : 0 ≤ ‖scr L 0‖ / M := by positivity
  have y3 : 0 ≤ S / μ := by positivity
  have y4 : 0 ≤ 2 * (X1 + X2) / m := by positivity
  refine ⟨1 + 4 * b / m + ‖scr L 0‖ / M + S / μ + 2 * (X1 + X2) / m, by linarith, ⌈256 / μ ^ 2⌉₊ + 1, by
      omega, fun K hK x hx => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have Kb : 256 / μ ^ 2 ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈256 / μ ^ 2⌉₊ ≤ K))
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tb : t ≤ S * μ ^ 2 / 256 := by
    rw [ht, div_le_iff₀ K0]
    rw [div_le_iff₀ (by positivity)] at Kb
    have := mul_le_mul_of_nonneg_left Kb S0.le
    linarith
  have r1 : 1 ≤ ‖x‖ := by linarith
  have r2 : 4 * b / m ≤ ‖x‖ := by linarith
  have r3 : ‖scr L 0‖ / M ≤ ‖x‖ := by linarith
  have r4 : S / μ ≤ ‖x‖ := by linarith
  have r5 : 2 * (X1 + X2) / m ≤ ‖x‖ := by linarith
  rw [div_le_iff₀ m0] at r2 r5
  rw [div_le_iff₀ M0] at r3
  obtain ⟨g3, xe⟩ := far h r1 r2 r3 μ0 μ2
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = ‖scr L x‖ := ⟨_, rfl⟩
  rw [← hσ₀] at g3 xe ⊢
  have mr : 0 ≤ m * ‖x‖ := by positivity
  have g4 : X1 + X2 ≤ σ₀ := by linarith
  have σp : 0 < σ₀ := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = σ₀⁻¹ • scr L x := ⟨_, rfl⟩
  have ne : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, Real.norm_of_nonneg σp.le, ← hσ₀, inv_mul_cancel₀ σp.ne']
  have es : scr L x = σ₀ • e := by rw [he, smul_smul, mul_inv_cancel₀ σp.ne', one_smul]
  rw [← he] at xe ⊢
  refine ⟨ne, fun u ω hu => ?_⟩
  -- the field near `x`
  have hF : ∀ y : E, ‖y - x‖ ≤ S → ∃ d, ‖d‖ ≤ M * S ∧ fld (scr L) y = c • (σ₀ • e + d) := fun y hy => by
    refine ⟨scr L y - scr L x, (h.lip y x).trans (mul_le_mul_of_nonneg_left hy M0.le), ?_⟩
    rw [← es, fld, ← hc]; congr 1; abel
  have len : ((List.ofFn ω).length : ℝ) * t = S := by rw [List.length_ofFn, ht]; field_simp
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((List.ofFn ω).length : ℝ) * (t * c * (M * S) ^ 2 / (2 * σ₀)) := ⟨_, rfl⟩
  have Ye : Y = c * Q / (2 * σ₀) := by
    calc Y = ((List.ofFn ω).length * t) * (c * (M * S) ^ 2 / (2 * σ₀)) := by rw [hY]; ring
      _ = _ := by rw [len, hQ]; ring
  have Y1 : Y ≤ κ := by
    rw [Ye, div_le_iff₀ (by positivity)]
    have h1 : c * Q / κ ≤ σ₀ := by linarith
    rw [div_le_iff₀ κ0] at h1
    have : 0 ≤ κ * σ₀ := by positivity
    linarith
  have Y0 : 0 ≤ Y := by rw [Ye]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = t / (1 - exp (-(t * c * σ₀ * κ / 2))) := ⟨_, rfl⟩
  have tr := track_mix ne (S := S) c0 σp κ0 t0 hF hl hd hk hA (List.ofFn ω) (x, u)
    (by simp only [sub_self, norm_zero, zero_add]; exact len.le) (by rw [← hY]; simp only; linarith)
  rw [← hY, len] at tr
  simp only at tr
  have β0 : 0 < t * c * σ₀ * κ / 2 := by positivity
  obtain ⟨A0, A1⟩ := geom_bd t0 β0
  rw [← hA] at A0 A1
  have A2 : t / (t * c * σ₀ * κ / 2) ≤ S * μ ^ 2 / 192 := by
    have h1 : 768 / (c * κ * (S * μ ^ 2)) ≤ σ₀ := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e1 : t / (t * c * σ₀ * κ / 2) = 2 / (c * σ₀ * κ) := by field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have h2 : 0 ≤ S * μ ^ 2 * (σ₀ * κ) := by positivity
    linarith
  have def' : S - ⟪(st (fld (scr L)) (mw l t (List.ofFn ω)) (x, u)).1 - x, e⟫ ≤ S * μ ^ 2 / 32 := by
    refine tr.trans ?_
    have h1 : A * dv e u ≤ A * 2 := mul_le_mul_of_nonneg_left (dv_le ne u) A0
    have h2 : (A + t) * Y ≤ (A + t) * 1 := mul_le_mul_of_nonneg_left (Y1.trans κ1) (by linarith)
    have : 0 ≤ S * μ ^ 2 := by positivity
    linarith
  have disp := (path_mix (L := L) (fun j => by rw [(hl j).dsum, hd]) S0.le K (x, (u, ω))).1
  have eF : mF L l S K (x, (u, ω)) = (st (fld (scr L)) (mw l t (List.ofFn ω)) (x, u)).1 := by rw [ht]; rfl
  rw [eF] at disp ⊢
  have fin := shorten (x := x) ne S0 μ0 μ1 r4 xe disp def'
  rw [add_sub_cancel] at fin
  exact fin

variable [Nontrivial E] [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]

/-- The weight `e^{λ|x|}` decreases in the mean outside a ball, with constants that do not depend on the number of steps. -/
theorem drift_mix (h : Tame L m b M Γ γ) (hl : ∀ j, Pos (l j)) (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1)
    (hD : 2 ≤ Module.finrank ℝ E)
    {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) : ∃ q K₁ : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < K₁ ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀,
      Drift (ker ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mF L l S K)) (wt lam) q K₁ := by
  obtain ⟨δ, δ0, H⟩ := inward_mix h hl hd hk hD S0
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = exp (-(lam * δ)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact exp_pos _
  have θ1 : θ < 1 := by rw [hθ, ← exp_zero]; exact exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨η, hη⟩ : ∃ η, η = (1 - θ) / (2 * exp (lam * S)) := ⟨_, rfl⟩
  have eS := exp_pos (lam * S)
  have η0 : 0 < η := by rw [hη]; exact div_pos (by linarith) (by positivity)
  obtain ⟨κ, κ0, κ1, hκ⟩ := cap_small (E := E) hD η0
  obtain ⟨R₀, R0, K₀, hK₀, H⟩ := H κ κ0 κ1
  have q1 : θ + exp (lam * S) * η = (1 + θ) / 2 := by rw [hη]; field_simp; ring
  refine ⟨(1 + θ) / 2, exp (lam * (R₀ + S)), by linarith, by linarith, exp_pos _, K₀, fun K hK => ?_⟩
  have mm := (meas_mix h l S K).1
  refine ⟨meas_wt lam, one_le_wt l0.le, by linarith, by linarith, exp_pos _, fun x => ?_⟩
  rw [lintegral_ker mm (meas_wt lam).ennreal_ofReal]
  have path : ∀ θ', ‖mF L l S K (x, θ')‖ ≤ ‖x‖ + S := fun θ' => (path_mix (fun j => by rw [(hl j).dsum, hd]) S0.le K (x, θ')).2
  have up : ∀ θ', wt lam (mF L l S K (x, θ')) ≤ exp (lam * S) * wt lam x := fun θ' => by
    simp only [wt]; rw [← exp_add]
    exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left (path θ') l0.le; linarith)
  rcases lt_or_ge ‖x‖ R₀ with hx | hx
  · have : ∀ θ', ENNReal.ofReal (wt lam (mF L l S K (x, θ'))) ≤ ENNReal.ofReal
        ((1 + θ) / 2 * wt lam x + exp (lam * (R₀ + S))) := fun θ' => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : wt lam (mF L l S K (x, θ')) ≤ exp (lam * (R₀ + S)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((path θ').trans (by linarith)) l0.le)
      have h2 : 0 ≤ (1 + θ) / 2 * wt lam x := mul_nonneg (by linarith) (wt_pos _ _).le
      linarith
    refine (lintegral_mono this).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  · obtain ⟨ne, H⟩ := H K hK x hx
    obtain ⟨e, he⟩ : ∃ e, e = (‖scr L x‖)⁻¹ • scr L x := ⟨_, rfl⟩
    rw [← he] at ne H
    let B₁ : Set (Dir E) := {u | 2 - 2 * κ < dv e u}
    have m1 : MeasurableSet B₁ := by
      refine measurableSet_lt measurable_const ?_
      exact measurable_const.sub (RadialLaw.measurable_cosine e)
    have mB : MeasurableSet (B₁ ×ˢ (univ : Set (Fin K → J))) := m1.prod MeasurableSet.univ
    have pB : ((unif E).prod (Measure.pi fun _ : Fin K => P)) (B₁ ×ˢ univ) ≤ ENNReal.ofReal η := by
      rw [Measure.prod_prod, measure_univ, mul_one]
      exact hκ e ne
    have := lint_split (P := (unif E).prod (Measure.pi fun _ : Fin K => P)) (f := fun θ' => wt lam (mF L l S K (x, θ')))
        (a := θ) (b := exp (lam * S))
      (v := wt lam x) (η := η) θ0.le eS.le (wt_pos _ _).le η0.le mB pB (fun θ' hθ' => ?_) up
    · rw [q1] at this
      exact this.trans (ENNReal.ofReal_le_ofReal (by linarith [exp_pos (lam * (R₀ + S))]))
    · obtain ⟨u, ω⟩ := θ'
      simp only [mem_prod, mem_univ, and_true, B₁, mem_setOf_eq, not_lt] at hθ'
      have := H u ω hθ'
      simp only [wt]
      rw [hθ, ← exp_add]
      exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left this l0.le; linarith)

end prob

end RTS.MixtDrift
