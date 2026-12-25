import RTS.LargeData.DataSets.DataNearMode
import RTS.LargeData.DataSets.MeanDampingShare

/-!
# From the data set to the comparison of the chains (paper: `thm:large-data`)

`BigDefs.Cmp` lists what the comparison with the reference chain uses. This module derives it from `BigDefs.Data` for the gradients `near g m ρ`, which are the
gradients at the projection onto the ball of radius `ρ` around the mode. The constants `C`, `α` and `ρ` depend on the bounds in `Data`, on the range of `N h`, on
the largest friction, on the distance of `q₀` from the mode and on the batch size. They do not depend on the data set, in particular not on the number `N` of data.
-/

open Finset Real
open scoped RealInnerProductSpace

namespace RTS.BigDataCmp

open BigDefs BigDataBall RateAlgo RateBatch
open BatchVar (pr)
open CutSharp (pp)
open RefreshExpansion (ca cs)

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradients at the projection onto the ball of radius `ρ` around `m`. -/
noncomputable def near {ι : Type*} (g : ι → E → E) (m : E) (ρ : ℝ) (i : ι) (x : E) : E := g i (proj m ρ x)

section local_facts

variable {ι : Type*} [Fintype ι] {g : ι → E → E} {m : E} {H : E →L[ℝ] E} {κ l ς r ρ : ℝ}

theorem near_eq (ρ0 : 0 < ρ) (i : ι) {x : E} (h : ‖x - m‖ ≤ ρ) : near g m ρ i x = g i x := by rw [near, proj_eq ρ0 h]

theorem score_near (x : E) : score (near g m ρ) x = score g (proj m ρ x) := rfl

theorem err_near (i : ι) (x : E) : err (near g m ρ) i x = err g i (proj m ρ x) := rfl

theorem score_cont (cg : ∀ i, Continuous (g i)) : Continuous (score g) := (continuous_finsetSum _ fun i _ => cg i).neg

theorem err_cont (cg : ∀ i, Continuous (g i)) (i : ι) : Continuous (err g i) := ((cg i).const_smul _).sub (score_cont cg)

/-- The score of `near` differs from the linear score by a quadratic term, also outside of the ball. -/
theorem near_lin (D : Data g m H κ l ς r) (ρ0 : 0 < ρ) (ρr : ρ ≤ r) (y : E) :
    ‖score (near g m ρ) y + ((Fintype.card ι : ℝ) • H) (y - m)‖ ≤ Fintype.card ι * ((κ + 2 * κ / ρ) * ‖y - m‖ ^ 2) := by
  have N0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have κ0 : 0 ≤ κ := zero_le_one.trans D.κ1
  have e0 : ((Fintype.card ι : ℝ) • H) (y - m) = (Fintype.card ι : ℝ) • H (y - m) := rfl
  rw [e0]
  rcases le_or_gt ‖y - m‖ ρ with h | h
  · have e : score (near g m ρ) y + (Fintype.card ι : ℝ) • H (y - m) = -(∑ i, g i y - (Fintype.card ι : ℝ) • H (y - m)) := by
      rw [score_near, proj_eq ρ0 h, score]; abel
    rw [e, norm_neg]
    refine (D.lin y (h.trans ρr)).trans (mul_le_mul_of_nonneg_left ?_ N0)
    have : 0 ≤ 2 * κ / ρ * ‖y - m‖ ^ 2 := by positivity
    linarith
  · have a : ‖score (near g m ρ) y‖ ≤ Fintype.card ι * (κ * ρ) := by
      have k := score_lip D ((proj_mem ρ0 y).trans ρr) (show ‖m - m‖ ≤ r by rw [sub_self, norm_zero]; exact D.r0.le)
      rw [score_mode D, sub_zero] at k
      exact k.trans (by gcongr; exact proj_mem ρ0 y)
    have b : ‖(Fintype.card ι : ℝ) • H (y - m)‖ ≤ Fintype.card ι * (κ * ‖y - m‖) := by
      rw [norm_smul, norm_of_nonneg N0]; exact mul_le_mul_of_nonneg_left (D.top _) N0
    refine (norm_add_le _ _).trans ((add_le_add a b).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ N0
    have c : κ * ‖y - m‖ ≤ κ / ρ * ‖y - m‖ ^ 2 := by
      calc _ = κ / ρ * (ρ * ‖y - m‖) := by field_simp
        _ ≤ κ / ρ * (‖y - m‖ * ‖y - m‖) := by gcongr
        _ = _ := by ring
    have d : κ * ρ ≤ κ * ‖y - m‖ := by gcongr
    have f : 0 ≤ κ * ‖y - m‖ ^ 2 := by positivity
    have e : (κ + 2 * κ / ρ) * ‖y - m‖ ^ 2 = κ * ‖y - m‖ ^ 2 + 2 * (κ / ρ * ‖y - m‖ ^ 2) := by ring
    linarith

end local_facts

variable [FiniteDimensional ℝ E] {J : Type v} [Fintype J] [DecidableEq J]

/-- **From the data set to the comparison.** The constants come before the data set. -/
theorem cmp (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₁ C₀ : ℝ} (κ1 : 1 ≤ κ) (ς0 : 0 < ς) (r0 : 0 < r) (β0 : 0 < β₀) (β01 : β₀ ≤ β₁) (γ10 : 0 < γ₁)
    (C00 : 0 ≤ C₀) : ∃ C α ρ : ℝ, 0 < α ∧ 0 < ρ ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {ι : Type u} [Fintype ι], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
      {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → 0 < γ →
      γ ≤ γ₁ → ‖q₀ - m‖ ≤ ρ ∧ Cmp (pp (pr (J := J) (unif ι))) ((Fintype.card ι : ℝ) • H) (score (near g m ρ)) (nb (err (near g m ρ)))
        (Kb (err (near g m ρ)) h) m q₀ h (ca γ h) (cs γ h) (√(Fintype.card ι))⁻¹ C α := by
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have β10 : 0 < β₁ := β0.trans_le β01
  have q2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min r (√ς / (4 * κ)) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρr : ρ ≤ r := hρ ▸ min_le_left _ _
  have ρς : 16 * (κ * ρ) ^ 2 ≤ ς := by
    have a : ρ ≤ √ς / (4 * κ) := hρ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at a
    calc 16 * (κ * ρ) ^ 2 = (ρ * (4 * κ)) ^ 2 := by ring
      _ ≤ √ς ^ 2 := by gcongr
      _ = ς := Real.sq_sqrt ς0.le
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (κ * (1 + r)) * β₁ := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + β₁ + γ₁ * β₁ + C₀ + B + 2 * κ * β₁ * B + 2 * κ * β₁ + β₁ * (κ * r) + β₁ * (κ + 2 * κ / ρ) := ⟨_, rfl⟩
  have t1 : 0 < γ₁ * β₁ := by positivity
  have t2 : 0 < 2 * κ * β₁ * B := by positivity
  have t3 : 0 < 2 * κ * β₁ := by positivity
  have t4 : 0 < β₁ * (κ * r) := by positivity
  have t5 : 0 < β₁ * (κ + 2 * κ / ρ) := by positivity
  have t6 : β₁ * κ ≤ β₁ * (κ + 2 * κ / ρ) := by
    refine mul_le_mul_of_nonneg_left ?_ β10.le
    have : 0 < 2 * κ / ρ := by positivity
    linarith
  obtain ⟨α, hα⟩ : ∃ α, α = min 1 (min 1 (3 / B ^ 2) * (β₀ ^ 2 * (ς / 4) / (4 * Fintype.card J))) := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; positivity
  refine ⟨C, α, ρ, α0, ρ0, ⌈1 + 2 * (γ₁ * β₁) + (C₀ / ρ) ^ 2⌉₊, Nat.ceil_pos.mpr (by positivity), ?_⟩
  intro ι _ hcard g m H D q₀ hq₀ h γ hb0 hb1 γ0 γ1
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have big : 1 + 2 * (γ₁ * β₁) + (C₀ / ρ) ^ 2 ≤ N := by rw [hNN]; exact (Nat.le_ceil _).trans (by exact_mod_cast hcard)
  have sqn := sq_nonneg (C₀ / ρ)
  have N1 : 1 ≤ N := by linarith
  have N0 : 0 < N := by linarith
  have Nn : 0 < Fintype.card ι := by rw [hNN] at N0; exact_mod_cast N0
  rw [← hNN] at hq₀ hb0 hb1 ⊢
  have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le hb0)
  have s0 : 0 < √N := Real.sqrt_pos.mpr N0
  have hh : h ≤ β₁ / N := by rw [le_div_iff₀ N0]; linarith
  have e2 : (√N)⁻¹ ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt N0.le]
  have gh : γ * h ≤ γ₁ * β₁ / N := by
    calc _ ≤ γ₁ * (β₁ / N) := by gcongr
      _ = _ := by ring
  have hca := one_sub_ca γ h
  have gh2 : γ₁ * β₁ / N ≤ 1 / 2 := by rw [div_le_iff₀ N0]; linarith
  have qm : ‖q₀ - m‖ ≤ ρ := by
    have a : C₀ / ρ ≤ √N := Real.le_sqrt_of_sq_le (by linarith)
    have b : √N * ‖q₀ - m‖ ≤ √N * ρ := hq₀.trans (by rwa [div_le_iff₀ ρ0] at a)
    exact le_of_mul_le_mul_left b s0
  refine ⟨qm, ?_⟩
  -- the errors
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = err (near g m ρ) := ⟨_, rfl⟩
  have mem : ∀ x, ‖proj m ρ x - m‖ ≤ r := fun x => (proj_mem ρ0 x).trans ρr
  have cg : ∀ i, Continuous (near g m ρ i) := fun i => (D.cg i).comp (proj_cont ρ0)
  have cξ : ∀ i, Continuous (ξ i) := fun i => hξ ▸ err_cont cg i
  have w0 : ∀ i, 0 ≤ unif ι i := unif_nonneg
  have w1 := unif_sum Nn
  have m0 : ∀ x, ∑ i, unif ι i • ξ i x = 0 := fun x => hξ ▸ err_mean Nn _ x
  have hn : ∀ i x, ‖ξ i x‖ ≤ 2 * N * (κ * (1 + r)) := fun i x => by rw [hξ, err_near, hNN]; exact err_le D i (mem x)
  have hl : ∀ i x y, ‖ξ i x - ξ i y‖ ≤ 2 * N * κ * ‖x - y‖ := fun i x y => by
    rw [hξ, err_near, err_near, hNN]
    exact (err_lip D i (mem x) (mem y)).trans (by gcongr; exact proj_lip ρ0 x y)
  have low : ∀ y v, N ^ 2 * (ς / 4 * ‖v‖ ^ 2) ≤ ∑ i, unif ι i * ⟪ξ i y, v⟫ ^ 2 := fun y v => by
    rw [hξ, hNN]; exact err_low D Nn ρr ρς (proj_mem ρ0 y) v
  have hB1 : h * (2 * N * (κ * (1 + r))) ≤ B := by
    calc _ = 2 * (κ * (1 + r)) * (N * h) := by ring
      _ ≤ _ := by rw [hB]; gcongr
  have hl2 : ∀ x y, ∑ i, unif ι i * ‖ξ i x - ξ i y‖ ^ 2 ≤ (2 * N * κ * ‖x - y‖) ^ 2 := fun x y => by
    calc _ ≤ ∑ i, unif ι i * (2 * N * κ * ‖x - y‖) ^ 2 := by gcongr with i _; exacts [w0 i, hl i x y]
      _ = _ := by rw [← sum_mul, w1, one_mul]
  have T := halves (J := J) w0 w1 m0 hN
  rw [← hξ]
  exact
    { p0 := fun b => mul_nonneg (BatchVar.pr_nonneg w0 _) (BatchVar.pr_nonneg w0 _)
      p1 := ((RateCut.half_scale (T 0) 1).pair (ω := 1) one_pos).p1
      cs := score_cont cg
      cn := fun b => ((av_cont cξ b.1).add (av_cont cξ b.2)).const_smul (1 / 2 : ℝ)
      cK := fun b => Kx_cont T (by norm_num) (fun a => Rb_cont cξ a) h b
      e0 := by positivity
      e1 := by rw [inv_le_one₀ s0]; exact Real.one_le_sqrt.mpr N1
      C1 := by linarith
      α0 := α0
      α1 := hα ▸ min_le_left _ _
      h0 := h0
      hh := by rw [e2, ← div_eq_mul_inv]; exact hh.trans (by gcongr; linarith)
      c0 := by linarith
      c1 := (ca_lt γ0 h0).2.le
      hc := by rw [e2, ← div_eq_mul_inv]; exact (hca.trans gh).trans (by gcongr; linarith)
      σ0 := (RefreshExpansion.cs_mem γ h).1
      hσ := RefreshExpansion.cs_sq γ0 h0.le
      hq := by rw [← div_eq_mul_inv, le_div_iff₀ s0]; linarith
      mean := fun y => (T y).noise_mean
      firm := fun b y v => BigDataGap.firm w0 w1 (m0 y) hN h b v
      gap := fun y v => by
        have k := BigDataGap.gap (J := J) (h := h) (s := β₀ ^ 2 * (ς / 4)) w0 w1 (m0 y) hN B0
          (fun i => by rw [abs_of_pos h0]; exact (mul_le_mul_of_nonneg_left (hn i y) h0.le).trans hB1)
          (fun v => by
            calc β₀ ^ 2 * (ς / 4) * ‖v‖ ^ 2 ≤ (N * h) ^ 2 * (ς / 4) * ‖v‖ ^ 2 := by gcongr
              _ = h ^ 2 * (N ^ 2 * (ς / 4 * ‖v‖ ^ 2)) := by ring
              _ ≤ _ := by gcongr; exact low y v) v
        exact (mul_le_mul_of_nonneg_right (hα ▸ min_le_right _ _) (sq_nonneg _)).trans k
      lipK := fun x y v => by
        refine (GsrBatch.pair_K w0 w1 m0 hN (by positivity) hn h x y v).trans ?_
        have q1 : (1 : ℝ) ≤ Fintype.card J - 1 := by linarith
        calc _ ≤ (11 / 16 * h ^ 2 * (2 * N * (κ * (1 + r)) / (Fintype.card J - 1)) * ‖v‖) ^ 2 * (2 * N * κ * ‖x - y‖) ^ 2 := by gcongr; exact hl2 x y
          _ = (11 / 16 * (h * (2 * N * (κ * (1 + r)))) * (2 * κ * (N * h)) * ‖v‖ * ‖x - y‖ / (Fintype.card J - 1)) ^ 2 := by ring
          _ ≤ (1 * B * (2 * κ * β₁) * ‖v‖ * ‖x - y‖ / 1) ^ 2 := by gcongr; norm_num
          _ = (2 * κ * β₁ * B * ‖v‖ * ‖x - y‖) ^ 2 := by ring
          _ ≤ _ := by gcongr; linarith
      lipn := fun x y => by
        have k : ∀ b : (J → ι) × (J → ι), pp (pr (unif ι)) b * (h * ‖nb ξ b x - nb ξ b y‖) ^ 2 =
            h ^ 2 * (pp (pr (unif ι)) b * ‖nb ξ b x - nb ξ b y‖ ^ 2) := fun b => by ring
        simp only [k]
        rw [← mul_sum, GsrBatch.pair_n w0 w1 m0 hN]
        calc _ ≤ h ^ 2 * ((2 * N * κ * ‖x - y‖) ^ 2 / 1) := by gcongr; exacts [hl2 x y, by linarith]
          _ = (2 * κ * (N * h) * ‖x - y‖) ^ 2 := by ring
          _ ≤ (2 * κ * β₁ * ‖x - y‖) ^ 2 := by gcongr
          _ ≤ _ := by gcongr; linarith
      bdn := fun b y => ((mul_le_mul_of_nonneg_left (nb_le hN hn b y) h0.le).trans hB1).trans (by linarith)
      bds := fun y => by
        have k := score_lip D (mem y) (show ‖m - m‖ ≤ r by rw [sub_self, norm_zero]; exact r0.le)
        rw [score_mode D, sub_zero, ← hNN] at k
        calc _ ≤ h * (N * (κ * r)) := by gcongr; exact k.trans (by gcongr; exact mem y)
          _ = N * h * (κ * r) := by ring
          _ ≤ β₁ * (κ * r) := by gcongr
          _ ≤ _ := by linarith
      lips := fun x y => by
        have k := score_lip D (mem x) (mem y)
        rw [← hNN] at k
        calc _ ≤ h * (N * (κ * ‖x - y‖)) := by gcongr; exact k.trans (by gcongr; exact proj_lip ρ0 x y)
          _ = N * h * κ * ‖x - y‖ := by ring
          _ ≤ β₁ * κ * ‖x - y‖ := by gcongr
          _ ≤ _ := by gcongr; linarith
      lin := fun y => by
        have k := near_lin D ρ0 ρr y
        rw [← hNN] at k
        calc _ ≤ h * (N * ((κ + 2 * κ / ρ) * ‖y - m‖ ^ 2)) := by gcongr
          _ = N * h * (κ + 2 * κ / ρ) * ‖y - m‖ ^ 2 := by ring
          _ ≤ β₁ * (κ + 2 * κ / ρ) * ‖y - m‖ ^ 2 := by gcongr
          _ ≤ _ := by gcongr; linarith
      nH := fun x => by
        have e : ‖(N • H) x‖ = N * ‖H x‖ := by
          change ‖N • H x‖ = _
          rw [norm_smul, norm_of_nonneg N0.le]
        rw [e]
        calc _ = N * h * ‖H x‖ := by ring
          _ ≤ β₁ * (κ * ‖x‖) := by gcongr; exact D.top x
          _ = β₁ * κ * ‖x‖ := by ring
          _ ≤ _ := by gcongr; linarith }

end RTS.BigDataCmp
