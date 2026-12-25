import RTS.Langevin.FixedDimension.PairLocalBoxes
import RTS.Langevin.FixedDimension.GoodNoise
import RTS.Langevin.FixedDimension.NearIdentityPlaneMaps
/-!
# Local lower bound for the law of the pair (part of `res:finiteD`(i))

After `N` steps with `N h = θ²` the law of the pair, started at angle `ψ` and squared radius `R` in a box away from the poles,
dominates a multiple `ε/θ²` of Lebesgue measure on a ball of radius `θ` in the coordinates `(ψ, R/θ²)`, centred at
`(ψ, R/θ² + 2 √R sin ψ)`. The constants do not depend on `h` (`local_min`).
-/
open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDLocal
open Sampler AvgKick FinDBase FinDCoord FinDPath FinDLoc FinDCtrl ShiftedNoise FinDShift FinDGood TextNoiseSym

/-- The pair with angle `q.1` and squared radius `θ² q.2`. -/
noncomputable def chs (θ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := ch (q.1, θ ^ 2 * q.2)
/-- Where the chain goes in the time `θ²`, to leading order. -/
noncomputable def tg (θ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2 + 2 * √(θ ^ 2 * q.2) * sin q.1)

theorem measurable_chs (θ : ℝ) : Measurable (chs θ) := by unfold chs ch; fun_prop

theorem vol_ball (x : ℝ × ℝ) {r : ℝ} (r0 : 0 ≤ r) : volume (closedBall x r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [show x = (x.1, x.2) from rfl, ← closedBall_prod_same, volume_eq_prod, prod_prod, Real.volume_closedBall,
      Real.volume_closedBall,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The shifts as functions of the control parameters. -/
noncomputable def bs (n : Dir E) (τ : ℝ) (N : ℕ) (p₀ z : ℝ × ℝ) (k : ℕ) : E := shf n τ N z.1 (bb p₀ z) k

theorem measurable_bs (n : Dir E) (τ : ℝ) (N : ℕ) (p₀ : ℝ × ℝ) (k : ℕ) : Measurable fun z => bs n τ N p₀ z k := by
  have : Continuous fun z : ℝ × ℝ => bs n τ N p₀ z k := by unfold bs shf Bq bb; fun_prop
  exact this.measurable

variable {u n : Dir E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The path of the pair in coordinates. -/
theorem path_coord (hun : ⟪(u : E), (n : E)⟫ = 0) {κ c C δ h τ ψ₂ Ra Rb : ℝ} (h2 : ψ₂ < π / 2) (c0 : 0 < c) (cR : c ≤ Ra)
    (h0 : 0 ≤ h) (hd : h ≤ δ)
    (τ0 : 0 < τ) (_L : Loc (box ψ₂ Ra Rb) (Fc c κ u n) (Hc c κ u n) C δ)
    (hG : ∀ h, 0 ≤ h → h ≤ δ → ∀ p ∈ box ψ₂ Ra Rb, ∀ η : E, ‖η‖ ≤ δ → c ≤ Gc c κ u n (h, p, η)) {N : ℕ} {p₀ z : ℝ × ℝ} {ω : ℕ → E}
    (hp : ∀ k ≤ N, pz (Fc c κ u n) (Hc c κ u n) (n : E) h N p₀ (fun k => τ • ω k) z k ∈ box ψ₂ Ra Rb ∧
      (k < N → ‖ee (n : E) (fun k => τ • ω k) (Bq N z.1 (bb p₀ z)) k‖ ≤ δ)) :
    ∀ k ≤ N, zp u n h τ (κ * h) (bs n τ N p₀ z) (ch p₀) k ω =
        ch (pz (Fc c κ u n) (Hc c κ u n) (n : E) h N p₀ (fun k => τ • ω k) z k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    obtain ⟨m, me⟩ := hp k (by omega)
    have me := me (by omega)
    have e : τ • (ω k + bs n τ N p₀ z k) = ee (n : E) (fun k => τ • ω k) (Bq N z.1 (bb p₀ z)) k := by
      rw [smul_add, bs, shf, smul_smul, mul_div_cancel₀ _ τ0.ne', ee]
    have s : zp u n h τ (κ * h) (bs n τ N p₀ z) (ch p₀) (k + 1) ω =
        ps u n h τ (κ * h) (zp u n h τ (κ * h) (bs n τ N p₀ z) (ch p₀) k ω) (ω k + bs n τ N p₀ z k) := rfl
    rw [s, ih (by omega), ps]
    set p := pz (Fc c κ u n) (Hc c κ u n) (n : E) h N p₀ (fun k => τ • ω k) z k with hp'
    have hc := cos_box h2 m.1
    have key := step_coord (κ := κ) hun c0 (ψ := p.1) (R := p.2) (cR.trans m.2.1) (hc.2.1.le.trans hc.1) h τ
        (ω k + bs n τ N p₀ z k)
      (by rw [e]; exact hG h h0 hd _ m _ me)
    rw [e] at key
    exact key

/-- **Local lower bound.** -/
theorem local_min (hun : ⟪(u : E), (n : E)⟫ = 0) (hE : 0 < Module.finrank ℝ E) {g : ℝ} (g0 : 0 < g) (κ : ℝ) {ψ₂ Ra Rb : ℝ}
    (h1 : 0 ≤ ψ₂)
    (h2 : ψ₂ < π / 2) (Ra0 : 0 < Ra) (hab : Ra ≤ Rb) {μ : ℝ} (μ0 : 0 < μ) : ∃ ε θ₀ : ℝ, 0 < ε ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ ∀ θ, 0 < θ →
        θ ≤ θ₀ →
      ∀ (N : ℕ) (h : ℝ), 0 < h → N * h = θ ^ 2 → h ≤ θ ^ 4 → ∀ q : ℝ × ℝ, (∀ p, ‖p - (q.1, θ ^ 2 * q.2)‖ ≤ μ → p ∈ box ψ₂ Ra Rb) →
        ENNReal.ofReal (ε / θ ^ 2) • ((volume.restrict (closedBall (tg θ q) θ)).map (chs θ)) ≤ (QK u n h √(g * h) (κ * h) ^ N)
            (chs θ q) := by
  obtain ⟨c, C, δ, c0, cR, L, hG⟩ := loc_coord hun κ h1 h2 Ra0 hab
  have C0 : 0 < C := zero_lt_one.trans_le L.C1
  have Dr : (0 : ℝ) < Module.finrank ℝ E := by positivity
  obtain ⟨K₆, K60, H⟩ := path_main L (norm_dir n) μ0 (c₁ := 2 * √g) (by positivity) (S := 1 + 4 * (g * Module.finrank ℝ E)) (by
    have : 0 < g * Module.finrank ℝ E := by positivity
    linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * (K₆ + 1) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨θ₀, t0, t1, H⟩ := H ρ ρ0
  obtain ⟨W, hW⟩ : ∃ W, W = 10 * C * ρ := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; positivity
  obtain ⟨cd, hcd⟩ : ∃ cd, cd = exp (-(8 * W / √g + W ^ 2 / (2 * g))) := ⟨_, rfl⟩
  have cd0 : 0 < cd := by rw [hcd]; exact exp_pos _
  refine ⟨cd / (32 * ρ ^ 2), min θ₀ δ,
      by positivity, lt_min t0 L.d0, (min_le_left _ _).trans t1, fun θ θ0 hθ' N h h0 hN h4 q hq => ?_⟩
  have hθ : θ ≤ θ₀ := hθ'.trans (min_le_left _ _)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ × ℝ, p₀ = (q.1, θ ^ 2 * q.2) := ⟨_, rfl⟩
  rw [← hp₀] at hq
  have cq : chs θ q = ch p₀ := by rw [chs, hp₀]
  have H := H θ θ0 hθ N h h0 hN h4 p₀ hq
  have θ1 : θ ≤ 1 := hθ.trans t1
  have t2 : 0 < θ ^ 2 := by positivity
  have hd : h ≤ δ := by
    refine h4.trans (le_trans ?_ (hθ'.trans (min_le_right _ _)))
    calc θ ^ 4 = θ * θ ^ 3 := by ring
      _ ≤ θ * 1 := by gcongr; exact pow_le_one₀ θ0.le θ1
      _ = θ := mul_one θ
  have N0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hz | hz
    · rw [hz] at hN; simp at hN; exact absurd hN.symm t2.ne'
    · exact hz
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = √(g * h) := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; exact sqrt_pos.mpr (by positivity)
  have τ2 : τ ^ 2 = g * h := by rw [hτ, sq_sqrt (by positivity)]
  have Nτ : N * τ ^ 2 = g * θ ^ 2 := by rw [τ2, ← hN]; ring
  have cb := (L.c1 p₀ (hq p₀ (by simpa using μ0.le))).1
  rw [← hτ, cq]
  -- the path on the good noise
  have good : ∀ ω ∈ (Good n N : Set (ℕ → E)),
      (∀ z : ℝ × ℝ, ‖z‖ ≤ ρ * θ → zp u n h τ (κ * h) (bs n τ N p₀ z) (ch p₀) N ω =
        chs θ (fin (Fc c κ u n) (Hc c κ u n) (n : E) h θ N p₀ (fun k => τ • ω k) z)) ∧
      (∀ z, ‖z‖ ≤ ρ * θ → ∀ z', ‖z'‖ ≤ ρ * θ → ‖fin (Fc c κ u n) (Hc c κ u n) (n : E) h θ N p₀ (fun k => τ • ω k) z -
        fin (Fc c κ u n) (Hc c κ u n) (n : E) h θ N p₀ (fun k => τ • ω k) z' - (z - z')‖ ≤ 1 / 2 * ‖z - z'‖) ∧
      ‖fin (Fc c κ u n) (Hc c κ u n) (n : E) h θ N p₀ (fun k => τ • ω k) 0 - tg θ q‖ ≤ K₆ * θ := by
    intro ω hω
    have a1 : ∑ k ∈ Finset.range N, (h + ‖τ • ω k‖ ^ 2) ≤ (1 + 4 * (g * Module.finrank ℝ E)) * θ ^ 2 := by
      have e : ∀ k, h + ‖τ • ω k‖ ^ 2 = h + τ ^ 2 * ‖ω k‖ ^ 2 := fun k => by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
      simp only [e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN]
      have := mul_le_mul_of_nonneg_left hω.1 (sq_nonneg τ)
      have e2 : τ ^ 2 * (4 * (N * Module.finrank ℝ E)) = 4 * (N * τ ^ 2) * Module.finrank ℝ E := by ring
      rw [e2, Nτ] at this
      linarith
    have a2 : ∀ k ≤ N, |∑ i ∈ Finset.range k, ⟪τ • ω i, (n : E)⟫| ≤ 2 * √g * θ := by
      intro k hk
      have e : ∑ i ∈ Finset.range k, ⟪τ • ω i, (n : E)⟫ = τ * Wk n k ω := by
        rw [Wk, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left]; simp
      have e2 : τ * √N = √g * θ := by
        rw [hτ, ← sqrt_mul (by positivity), show g * h * N = g * θ ^ 2 by rw [← hN]; ring, sqrt_mul g0.le, sqrt_sq θ0.le]
      rw [e, abs_mul, abs_of_pos τ0]
      calc _ ≤ τ * (2 * √N) := mul_le_mul_of_nonneg_left (hω.2 k hk) τ0.le
        _ = 2 * (τ * √N) := by ring
        _ = _ := by rw [e2]; ring
    obtain ⟨b1, b2, b3⟩ := H (fun k => τ • ω k) a1 a2
    refine ⟨fun z hz => ?_, b2, ?_⟩
    · rw [path_coord hun h2 c0 cR h0.le hd τ0 L hG (b1 z hz) N le_rfl, chs, fin]
      simp only
      rw [mul_div_cancel₀ _ t2.ne']
    · refine le_trans (le_of_eq ?_) b3
      rw [tg, hp₀]
      simp only
      rw [mul_div_cancel_left₀ _ t2.ne']
  have r0 : 0 < ρ * θ := by positivity
  refine Measure.le_iff.mpr fun A hA => ?_
  have mS : MeasurableSet (chs θ ⁻¹' A) := measurable_chs θ hA
  rw [Measure.smul_apply, Measure.map_apply (measurable_chs θ) hA, Measure.restrict_apply mS, smul_eq_mul]
  obtain ⟨V, hV⟩ : ∃ V, V = volume (chs θ ⁻¹' A ∩ closedBall (tg θ q) θ) := ⟨_, rfl⟩
  rw [← hV]
  obtain ⟨G, hGd⟩ : ∃ G : (ℝ × ℝ) → (ℕ → E) → ℝ × ℝ, G = fun z ω => zp u n h τ (κ * h) (bs n τ N p₀ z) (ch p₀) N ω := ⟨_, rfl⟩
  have mG : Measurable fun p : (ℝ × ℝ) × (ℕ → E) => G p.1 p.2 := by
    rw [hGd]; exact measurable_zp (fun k => measurable_bs n τ N p₀ k) (ch p₀) N
  obtain ⟨J, hJ⟩ : ∃ J : (ℝ × ℝ) → (ℕ → E) → ℝ≥0∞, J = fun z ω => ENNReal.ofReal cd * A.indicator 1 (G z ω) := ⟨_, rfl⟩
  have mI : Measurable (A.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hA
  have mJ : Measurable (Function.uncurry J) := by rw [hJ]; exact measurable_const.mul (mI.comp mG)
  have s1 : ∀ z ∈ closedBall (0 : ℝ × ℝ) (ρ * θ), ∫⁻ ω in Good n N, J z ω ∂PN E ≤ (QK u n h τ (κ * h) ^ N) (ch p₀) A := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ * θ := by simpa using hz
    rw [← lintegral_indicator_one hA, shift (bs n τ N p₀ z) (ch p₀) N mI]
    refine le_trans ?_ (setLIntegral_le_lintegral (Good n N) _)
    refine setLIntegral_mono' (measurableSet_Good N) fun ω hω => ?_
    rw [hJ, hGd]
    refine mul_le_mul_left ?_ _
    rw [hcd]
    refine dens_low N0 g0 θ0 τ0 Nτ W0.le ?_ hω.2
    refine (size L.C1 cb).trans ?_
    rw [hW]
    calc _ ≤ 10 * C * (ρ * θ) := by gcongr
      _ = _ := by ring
  have s2 : ∀ ω ∈ (Good n N : Set (ℕ → E)), ENNReal.ofReal cd * (V / 4) ≤ ∫⁻ z in closedBall (0 : ℝ × ℝ) (ρ * θ), J z ω := by
    intro ω hω
    obtain ⟨b1, b2, b3⟩ := good ω hω
    have mz : Measurable fun z => G z ω := mG.comp measurable_prodMk_right
    have ar := FinDArea.area b2 (chs θ ⁻¹' A)
    have sub : chs θ ⁻¹' A ∩ closedBall (tg θ q) θ ⊆ chs θ ⁻¹' A ∩
        closedBall (fin (Fc c κ u n) (Hc c κ u n) (n : E) h θ N p₀ (fun k => τ • ω k) 0) (ρ * θ / 2) := by
      refine Set.inter_subset_inter_right _ (closedBall_subset_closedBall' ?_)
      rw [dist_comm, dist_eq_norm, hρ]; linarith
    have e : ∫⁻ z in closedBall (0 : ℝ × ℝ) (ρ * θ), J z ω = ENNReal.ofReal cd * volume {z | ‖z‖ ≤ ρ * θ ∧
        fin (Fc c κ u n) (Hc c κ u n) (n : E) h θ N p₀ (fun k => τ • ω k) z ∈ chs θ ⁻¹' A} := by
      rw [hJ]
      simp only
      have m1 : Measurable fun z => A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (G z ω) := mI.comp mz
      rw [lintegral_const_mul _ m1]
      congr 1
      have e1 : (fun z => A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (G z ω)) = ((fun z => G z ω) ⁻¹' A).indicator 1 := by
        funext z
        by_cases hz : G z ω ∈ A
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (by exact hz)]; rfl
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (by exact hz)]
      rw [e1, lintegral_indicator_one (mz hA), Measure.restrict_apply (mz hA)]
      congr 1
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, mem_closedBall, dist_zero_right, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x1, x2⟩; refine ⟨x2, ?_⟩; rw [← b1 z x2]; rw [hGd] at x1; exact x1
      · rintro ⟨x1, x2⟩; refine ⟨?_, x1⟩; rw [hGd]; simp only; rw [b1 z x1]; exact x2
    rw [e]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num), hV, mul_comm]
    exact (measure_mono sub).trans ar
  -- average over the control
  have key : ENNReal.ofReal (4 * (ρ * θ) ^ 2) * (ENNReal.ofReal (cd / (32 * ρ ^ 2) / θ ^ 2) * V) ≤
      ENNReal.ofReal (4 * (ρ * θ) ^ 2) * (QK u n h τ (κ * h) ^ N) (ch p₀) A := by
    calc _ = ENNReal.ofReal cd * (V / 4) * (1 / 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show 4 * (ρ * θ) ^ 2 * (cd / (32 * ρ ^ 2) / θ ^ 2) =
              cd * (1 / 8) by
            field_simp; norm_num, ENNReal.ofReal_mul cd0.le, mul_assoc, mul_assoc]
          congr 1
          have e8 : ENNReal.ofReal (1 / 8) = 4⁻¹ * 2⁻¹ := by
            rw [show (1 / 8 : ℝ) = 4⁻¹ * 2⁻¹ by norm_num, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_inv_of_pos (by norm_num),
              ENNReal.ofReal_inv_of_pos (by norm_num)]
            simp
          rw [e8, ENNReal.div_eq_inv_mul, one_div]; ring
      _ ≤ ENNReal.ofReal cd * (V / 4) * PN E (Good n N) := by gcongr; exact good_half N0 hE
      _ = ∫⁻ _ω in Good n N, ENNReal.ofReal cd * (V / 4) ∂PN E := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in Good n N, (∫⁻ z in closedBall (0 : ℝ × ℝ) (ρ * θ), J z ω) ∂PN E := setLIntegral_mono' (measurableSet_Good N) s2
      _ = ∫⁻ z in closedBall (0 : ℝ × ℝ) (ρ * θ), (∫⁻ ω in Good n N, J z ω ∂PN E) :=
          (lintegral_lintegral_swap mJ.aemeasurable).symm
      _ ≤ ∫⁻ _z in closedBall (0 : ℝ × ℝ) (ρ * θ), (QK u n h τ (κ * h) ^ N) (ch p₀) A :=
          setLIntegral_mono' measurableSet_closedBall s1
      _ = _ := by rw [setLIntegral_const, vol_ball _ r0.le, mul_comm]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp key

end RTS.FinDLocal
