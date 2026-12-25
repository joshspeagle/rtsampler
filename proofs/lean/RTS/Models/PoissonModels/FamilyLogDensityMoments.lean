import RTS.Models.PoissonModels.FamilyNoiseShift

/-!
# Moments of the derivatives of the log-density at `w = 0` (paper: `lem:poisson`)

Third module for `MdlDrv`. `Lam_moment`: for at most `1/h` steps, the moment of order `2p + 2` of `1 + ∑_{i ≤ k} ‖Dⁱ Lam(0)‖` is
bounded by a moment of a function `g ≥ 1` along the path, if `g` bounds the derivatives of the force. The constant depends on the
space, the friction, the schedule, `k` and `p`, and not on the force. The martingale part is treated in `Mar_moment` and the
quadratic part in `Qua_moment`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.MdlDrvLam

open ShiftedNoise KineticChain ChainBounds DerivNorm MdlDrvMoment MdlDrvEta

/-- The power of a finite sum. -/
theorem sum_pow_le {ι : Type*} (u : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ u, 0 ≤ f i) (r : ℕ) :
    (∑ i ∈ u, f i) ^ (r + 1) ≤ (u.card : ℝ) ^ r * ∑ i ∈ u, f i ^ (r + 1) := by
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp
  · have := pow_sum_div_card_le_sum_pow hf r
    rwa [div_le_iff₀' (by positivity)] at this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {γ : ℝ}

/-- A time average over at most `1/h` steps has no larger moments than its terms. -/
theorem Qua_moment (r : ℕ) {n : ℕ} {h Y : ℝ} (h0 : 0 ≤ h) (hn : n * h ≤ 1) (Y0 : 0 ≤ Y) {y : ℕ → (ℕ → E) → ℝ}
    (my : ∀ j, Measurable (y j)) (y0 : ∀ j o, 0 ≤ y j o)
    (hy : ∀ j < n, ∫⁻ o, ENNReal.ofReal (y j o ^ (r + 1)) ∂PN E ≤ ENNReal.ofReal Y) :
    ∫⁻ o, ENNReal.ofReal ((h * ∑ j ∈ range n, y j o) ^ (r + 1)) ∂PN E ≤ ENNReal.ofReal Y := by
  have yp : ∀ j o, 0 ≤ y j o ^ (r + 1) := fun j o => pow_nonneg (y0 j o) _
  calc _ ≤ ∫⁻ o, ∑ j ∈ range n, ENNReal.ofReal h * ENNReal.ofReal (y j o ^ (r + 1)) ∂PN E := by
        refine lintegral_mono fun o => ?_
        rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun j _ => yp j o, ← ENNReal.ofReal_mul h0]
        refine ENNReal.ofReal_le_ofReal ?_
        have b := sum_pow_le (range n) (fun j _ => y0 j o) r
        rw [card_range] at b
        have S0 : 0 ≤ ∑ j ∈ range n, y j o ^ (r + 1) := sum_nonneg fun j _ => yp j o
        calc _ = h * (h ^ r * (∑ j ∈ range n, y j o) ^ (r + 1)) := by ring
          _ ≤ h * (h ^ r * ((n : ℝ) ^ r * ∑ j ∈ range n, y j o ^ (r + 1))) := by gcongr
          _ = h * ((n * h) ^ r * ∑ j ∈ range n, y j o ^ (r + 1)) := by ring
          _ ≤ h * (1 * ∑ j ∈ range n, y j o ^ (r + 1)) := by gcongr; exact pow_le_one₀ (by positivity) hn
          _ = _ := by ring
    _ = ∑ j ∈ range n, ENNReal.ofReal h * ∫⁻ o, ENNReal.ofReal (y j o ^ (r + 1)) ∂PN E := by
        rw [lintegral_finsetSum _ fun j _ => ((my j).pow_const _).ennreal_ofReal.const_mul _]
        exact sum_congr rfl fun j _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑ j ∈ range n, ENNReal.ofReal h * ENNReal.ofReal Y := by
        gcongr with j hj; exact hy j (mem_range.mp hj)
    _ = ENNReal.ofReal (n * h * Y) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_mul h0, mul_assoc,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left Y0 hn)

variable (E) in
/-- Even moments of the derivatives of the martingale part at `w = 0`. -/
theorem Mar_moment (hγ : 0 < γ) {M : ℝ} (hM : 0 ≤ M) (k p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : E → E) (S : ℕ → ℝ), Force s S →
    ∀ (n : ℕ) (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E), 0 < h → h ≤ 1 → n * h ≤ 1 → Good n h M a c →
    ∀ (g : E × E → ℝ) (Y : ℝ), (∀ z', 1 ≤ g z') →
      (∀ i, 1 ≤ i → i ≤ k → ∀ z' : E × E, ‖iteratedFDeriv ℝ i s z'.1‖ ≤ g z') → 0 ≤ Y →
      (∀ j < n, ∫⁻ o, ENNReal.ofReal (g (pth s γ h z j o) ^ (2 * p + 2)) ∂PN E ≤ ENNReal.ofReal Y) →
      ∫⁻ o, ENNReal.ofReal (dn k (Mar s γ h a c z n o) 0 ^ (2 * p + 2)) ∂PN E ≤ ENNReal.ofReal (C * Y) := by
  have ev : Even (2 * p + 2) := ⟨p + 1, by ring⟩
  choose B B0 hB using fun i => multilinear_basis (Z := E × E) i
  obtain ⟨C₁, C10, hC₁⟩ := pow_martingale E p
  let b := Module.finBasis ℝ (E × E)
  let I : Finset (Σ i : ℕ, (Fin i → Fin (Module.finrank ℝ (E × E)))) := (range (k + 1)).sigma fun _ => univ
  let R : (Σ i : ℕ, (Fin i → Fin (Module.finrank ℝ (E × E)))) → ℝ := fun σ => Cz γ M k * ∏ l, ‖b (σ.2 l)‖
  let D : (Σ i : ℕ, (Fin i → Fin (Module.finrank ℝ (E × E)))) → ℝ := fun σ =>
    (I.card : ℝ) ^ (2 * p + 1) * B σ.1 ^ (2 * p + 2)
  have R0 : ∀ σ, 0 ≤ R σ := fun σ => mul_nonneg (Cz_nonneg hγ hM k) (prod_nonneg fun _ _ => norm_nonneg _)
  have D0 : ∀ σ, 0 ≤ D σ := fun σ => by have := B0 σ.1; simp only [D]; positivity
  have T0 : ∀ σ, 0 ≤ D σ * (C₁ * R σ ^ (2 * p + 2)) := fun σ =>
    mul_nonneg (D0 σ) (mul_nonneg C10 (pow_nonneg (R0 σ) _))
  refine ⟨∑ σ ∈ I, D σ * (C₁ * R σ ^ (2 * p + 2)), sum_nonneg fun σ _ => T0 σ, ?_⟩
  intro s S hs n h a c z h0 h1 hn hG g Y g1 hg Y0 hY
  choose! ξ mξ eξ bξ using fun (σ : Σ i : ℕ, (Fin i → Fin (Module.finrank ℝ (E × E)))) (hσ : σ.1 ≤ k) =>
    Mar_entry (γ := γ) hs hγ h0 hM hG z hσ (fun l => b (σ.2 l)) g1 hg
  have hI : ∀ σ ∈ I, σ.1 ≤ k := fun σ hσ => by
    have := (mem_sigma.mp hσ).1; exact Nat.lt_succ_iff.mp (mem_range.mp this)
  have one : ∀ σ ∈ I, ∫⁻ o, ENNReal.ofReal ((iteratedFDeriv ℝ σ.1 (Mar s γ h a c z n o) 0 fun l => b (σ.2 l)) ^
      (2 * p + 2)) ∂PN E ≤ ENNReal.ofReal (C₁ * (R σ ^ (2 * p + 2) * Y)) := by
    intro σ hσ
    have hk := hI σ hσ
    have R0 := R0 σ
    simp only [eξ σ hk]
    refine hC₁ h (R σ ^ (2 * p + 2) * Y) n (ξ σ) (fun j o => R σ * g (pth s γ h z j o)) h0.le h1 hn (by positivity)
      (mξ σ hk) (fun j hj o => ⟨mul_nonneg R0 (zero_le_one.trans (g1 _)), bξ σ hk j hj o⟩) (fun j hj => ?_)
    simp only [mul_pow, ENNReal.ofReal_mul (pow_nonneg R0 _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr; exact hY j hj
  calc _ ≤ ∫⁻ o, ∑ σ ∈ I, ENNReal.ofReal (D σ) * ENNReal.ofReal
        ((iteratedFDeriv ℝ σ.1 (Mar s γ h a c z n o) 0 fun l => b (σ.2 l)) ^ (2 * p + 2)) ∂PN E := by
        refine lintegral_mono fun o => ?_
        have q : dn k (Mar s γ h a c z n o) 0 ≤ ∑ σ ∈ I, B σ.1 *
            |iteratedFDeriv ℝ σ.1 (Mar s γ h a c z n o) 0 fun l => b (σ.2 l)| := by
          rw [sum_sigma]
          refine sum_le_sum fun i _ => ?_
          simp only [← mul_sum]; exact hB i _
        have q2 := (pow_le_pow_left₀ (dn_nonneg k (Mar s γ h a c z n o) 0) q (2 * p + 2)).trans
          (sum_pow_le I (fun σ _ => mul_nonneg (B0 σ.1).le (abs_nonneg _)) (2 * p + 1))
        simp only [← ENNReal.ofReal_mul (D0 _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => mul_nonneg (D0 σ) (ev.pow_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (q2.trans (le_of_eq ?_))
        rw [mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_pow, ev.pow_abs]; simp only [D]; ring
    _ = ∑ σ ∈ I, ENNReal.ofReal (D σ) * ∫⁻ o, ENNReal.ofReal
        ((iteratedFDeriv ℝ σ.1 (Mar s γ h a c z n o) 0 fun l => b (σ.2 l)) ^ (2 * p + 2)) ∂PN E := by
        rw [lintegral_finsetSum _ fun σ hσ => ?_]
        · exact sum_congr rfl fun σ _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · have hk := hI σ hσ
          simp only [eξ σ hk]
          exact ((Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).inner
            ((mξ σ hk j).mono (past_le j) le_rfl)).pow_const _).ennreal_ofReal.const_mul _
    _ ≤ ∑ σ ∈ I, ENNReal.ofReal (D σ) * ENNReal.ofReal (C₁ * (R σ ^ (2 * p + 2) * Y)) := by
        gcongr with σ hσ; exact one σ hσ
    _ = _ := by
        simp only [← ENNReal.ofReal_mul (D0 _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => mul_nonneg (D0 σ) (mul_nonneg C10
          (mul_nonneg (pow_nonneg (R0 σ) _) Y0)), sum_mul]
        congr 1; exact sum_congr rfl fun σ _ => by ring

variable (E) in
/-- **Moments of the derivatives of the log-density at `w = 0`.** The function `g` bounds the derivatives of the force up to the order
`k`, and `Y` bounds a moment of `g` along the path. -/
theorem Lam_moment (hγ : 0 < γ) {M : ℝ} (hM : 0 ≤ M) (k p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : E → E) (S : ℕ → ℝ), Force s S →
    ∀ (n : ℕ) (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E), 0 < h → h ≤ 1 → n * h ≤ 1 → Good n h M a c →
    ∀ (g : E × E → ℝ) (Y : ℝ), Measurable g → (∀ z', 1 ≤ g z') →
      (∀ i, 1 ≤ i → i ≤ k → ∀ z' : E × E, ‖iteratedFDeriv ℝ i s z'.1‖ ≤ g z') → 1 ≤ Y →
      (∀ j < n, ∫⁻ o, ENNReal.ofReal (g (pth s γ h z j o) ^ (2 * (2 * p + 2))) ∂PN E ≤ ENNReal.ofReal Y) →
      ∫⁻ o, ENNReal.ofReal ((1 + dn k (fun w => Lam s γ h a c z w n o) 0) ^ (2 * p + 2)) ∂PN E ≤
        ENNReal.ofReal (C * Y) := by
  obtain ⟨C₁, C10, hC₁⟩ := Mar_moment E hγ hM k p
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (k + 1) * 2 ^ k * Cz γ M k ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have Qp : 0 ≤ Q ^ (2 * p + 2) := by positivity
  refine ⟨3 ^ (2 * p + 1) * (1 + C₁ + Q ^ (2 * p + 2)), by positivity, ?_⟩
  intro s S hs n h a c z h0 h1 hn hG g Y mg g1 hg Y1 hY
  have Y0 : 0 ≤ Y := by linarith
  have g0 : ∀ z', 0 ≤ g z' := fun z' => zero_le_one.trans (g1 z')
  have mp : ∀ j, Measurable (pth s γ h z j) := fun j =>
    (measurable_pth hs.smooth.continuous z j).mono (past_le j) le_rfl
  have mar := hC₁ s S hs n h a c z h0 h1 hn hG g Y g1 hg Y0 fun j hj => by
    refine (lintegral_mono fun o => ENNReal.ofReal_le_ofReal ?_).trans (hY j hj)
    exact pow_le_pow_right₀ (g1 _) (by omega)
  have qua := Qua_moment (E := E) (2 * p + 1) h0.le hn Y0 (y := fun j o => g (pth s γ h z j o) ^ 2)
    (fun j => (mg.comp (mp j)).pow_const 2) (fun j o => sq_nonneg _) (fun j hj => by
      simp only [← pow_mul]; exact hY j hj)
  have mq : Measurable fun o : ℕ → E => ENNReal.ofReal ((h * ∑ j ∈ range n, g (pth s γ h z j o) ^ 2) ^ (2 * p + 2)) :=
    (((Finset.measurable_fun_sum _ fun j _ => (mg.comp (mp j)).pow_const 2).const_mul h).pow_const _).ennreal_ofReal
  calc _ ≤ ∫⁻ o, ENNReal.ofReal (3 ^ (2 * p + 1)) * (1 + ENNReal.ofReal (dn k (Mar s γ h a c z n o) 0 ^ (2 * p + 2)) +
        ENNReal.ofReal (Q ^ (2 * p + 2)) *
          ENNReal.ofReal ((h * ∑ j ∈ range n, g (pth s γ h z j o) ^ 2) ^ (2 * p + 2))) ∂PN E := by
        refine lintegral_mono fun o => ?_
        have m0 := dn_nonneg k (Mar s γ h a c z n o) 0
        have l0 := dn_nonneg k (fun w => Lam s γ h a c z w n o) 0
        have q := Qua_zero hs hγ h0 hM hG z o k g1 hg
        rw [← hQ] at q
        have l := (dn_Lam (γ := γ) hs h a c z n o k 0).trans (add_le_add le_rfl q)
        have x0 : 0 ≤ h * ∑ j ∈ range n, g (pth s γ h z j o) ^ 2 :=
          mul_nonneg h0.le (sum_nonneg fun _ _ => sq_nonneg _)
        generalize h * ∑ j ∈ range n, g (pth s γ h z j o) ^ 2 = x at l x0 ⊢
        generalize dn k (Mar s γ h a c z n o) 0 = m at l m0 ⊢
        have t := sum_pow_le (univ : Finset (Fin 3)) (f := ![1, m, Q * x]) (fun i _ => by
          fin_cases i
          · exact zero_le_one
          · exact m0
          · exact mul_nonneg Q0 x0) (2 * p + 1)
        simp only [Fin.sum_univ_three, card_univ, Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at t
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul Qp, ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ (1 + m + Q * x) ^ (2 * p + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := t
          _ = _ := by rw [one_pow, mul_pow]; norm_num
    _ = ENNReal.ofReal (3 ^ (2 * p + 1)) * (1 + ∫⁻ o, ENNReal.ofReal (dn k (Mar s γ h a c z n o) 0 ^ (2 * p + 2)) ∂PN E +
        ENNReal.ofReal (Q ^ (2 * p + 2)) *
          ∫⁻ o, ENNReal.ofReal ((h * ∑ j ∈ range n, g (pth s γ h z j o) ^ 2) ^ (2 * p + 2)) ∂PN E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (mq.const_mul _),
          lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp
    _ ≤ ENNReal.ofReal (3 ^ (2 * p + 1)) * (ENNReal.ofReal Y + ENNReal.ofReal (C₁ * Y) +
        ENNReal.ofReal (Q ^ (2 * p + 2)) * ENNReal.ofReal Y) := by
        gcongr
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Y1
    _ = _ := by
        rw [← ENNReal.ofReal_mul Qp, ← ENNReal.ofReal_add Y0 (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end RTS.MdlDrvLam
