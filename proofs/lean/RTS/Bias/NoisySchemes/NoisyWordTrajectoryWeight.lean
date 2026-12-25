import RTS.Bias.NoisySchemes.NoisyWordsNearFlow
import RTS.Bias.NoisyChain.NoisyBiasSource

/-!
# The mean weight of a trajectory to second order (paper: `prop:noisy-scheme`(ii), (iii))

The changes of the mean weight by the steps add up to a Riemann sum along the flow (`step_sum`). The mean over the choices of
the steps gives the mean of the coefficients of the steps without noise and the noise constant `kb` (`mean_sum`). So the mean
weight is `1 + h² (Σ p_j (φ_j(z_S) - φ_j(z)) + (c σ²/12) κ̄ (L(x) - L(x_S))) + o(h²)`, uniformly for `σ ≤ σ̄` (`dens_lim`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixSum

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
  MixtLimit NmixWord NmixGrow NmixMerge NmixLocal NmixNear BiasGauss GapWord AvgSource
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (Gr gr_one along pw along_one)

/-! ### Means over the choices -/

section choices

variable {J : Type*} [MeasurableSpace J]

/-- Functions of the first members of the sequence are measurable. -/
theorem meas_ch [Finite J] [MeasurableSingletonClass J] {Y β : Type*} [MeasurableSpace Y] [MeasurableSpace β] (K : ℕ)
    {g : List J → Y → β} (hg : ∀ l, Measurable (g l)) : Measurable fun p : (ℕ → J) × Y => g (ch K p.1) p.2 := by
  have h1 : Measurable fun q : Y × (Fin K → J) => g (List.ofFn q.2) q.1 := measurable_from_prod_countable_left fun w =>
      hg (List.ofFn w)
  have e : ∀ c : ℕ → J, ch K c = List.ofFn fun i : Fin K => c i := fun c =>
    List.ext_getElem (by simp [ch]) fun i h1 h2 => by simp [ch]
  simp only [e]
  exact h1.comp (f := fun p : (ℕ → J) × Y => (p.2, fun i : Fin K => p.1 i)) (by fun_prop)

theorem sh_law {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] :
    MeasurePreserving (sh (Ω := Ω)) (seqL N) (seqL N) := by
  refine ⟨meas_sh, ?_⟩
  calc (seqL N).map sh = ((N.prod (seqL N)).map cons).map sh := by rw [(cons_mp (N := N)).map_eq]
    _ = (N.prod (seqL N)).map Prod.snd := by rw [Measure.map_map meas_sh measurable_cons]; rfl
    _ = seqL N := measurePreserving_snd.map_eq

theorem int_sh {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {F : (ℕ → Ω) → ℝ} (mF : Measurable F) :
    ∫ c, F (sh c) ∂seqL N = ∫ c, F c ∂seqL N := by
  have := integral_map (μ := seqL N) (φ := sh) meas_sh.aemeasurable (f := F) mF.aestronglyMeasurable
  rw [sh_law.map_eq] at this; exact this.symm

variable [Fintype J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]

theorem fin_bd {A : Type*} [Fintype A] (f : A → ℝ) (a : A) : |f a| ≤ ∑ b, |f b| :=
  Finset.single_le_sum (f := fun b => |f b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)

theorem int_one (f : J → ℝ) (i : ℕ) : Integrable (fun c : ℕ → J => f (c i)) (seqL P) :=
  Integrable.of_bound ((measurable_of_finite f).comp (measurable_pi_apply i)).aestronglyMeasurable _
      (.of_forall fun c => fin_bd f (c i))

theorem meas_two (f : J → J → ℝ) (i k : ℕ) : Measurable fun c : ℕ → J => f (c i) (c k) :=
  (measurable_of_finite fun p : J × J => f p.1 p.2).comp (f := fun c : ℕ → J => (c i, c k))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply k))

theorem int_two (f : J → J → ℝ) (i k : ℕ) : Integrable (fun c : ℕ → J => f (c i) (c k)) (seqL P) :=
  Integrable.of_bound (meas_two f i k).aestronglyMeasurable _
      (.of_forall fun c => fin_bd (fun p : J × J => f p.1 p.2) (c i, c k))

theorem mean_fin (f : J → ℝ) : ∫ j, f j ∂P = ∑ j, P.real {j} * f j := by
  rw [integral_fintype (Integrable.of_finite)]; rfl

/-- The mean of a function of one choice. -/
theorem mean_one (f : J → ℝ) (i : ℕ) : ∫ c : ℕ → J, f (c i) ∂seqL P = ∑ j, P.real {j} * f j := by
  induction i with
  | zero =>
    rw [int_cons (int_one P f 0), ← mean_fin]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    change ∫ _, f ζ ∂seqL P = f ζ
    rw [integral_const, probReal_univ, one_smul]
  | succ i ih => rw [← ih]; exact int_sh ((measurable_of_finite f).comp (measurable_pi_apply i))

/-- The mean of a function of two successive choices. -/
theorem mean_two (f : J → J → ℝ) (i : ℕ) : ∫ c : ℕ → J, f (c i) (c (i + 1)) ∂seqL P = ∑ j, P.real {j} * ∑ k,
    P.real {k} * f j k := by
  induction i with
  | zero =>
    rw [int_cons (int_two P f 0 1), ← mean_fin]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    exact mean_one P (f ζ) 0
  | succ i ih => rw [← ih]; exact int_sh (meas_two f i (i + 1))

end choices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-! ### Growth of the coefficients -/

theorem sg_cont (h : Tame L m b M Γ γ) : Continuous (sg L) :=
  (h.contScr.continuous.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)

theorem sg_gr (h : Tame L m b M Γ γ) : Gr (sg L) := by
  have M0 := h.M0
  refine ⟨(sg_cont h).measurable, ‖scr L 0‖ + 2 * M, 1, by positivity, zero_le_one, fun z => ?_⟩
  rw [one_mul]
  refine le_trans ?_ (h.size z.1 z.1 (by simp)).1
  simpa [sg, norm_dir] using abs_real_inner_le_norm (scr L z.1) (z.2 : E)

theorem Fc_gr (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Scheme L l) : Gr (Fc L l) := by
  obtain ⟨A, B, A0, B0, H⟩ := hl.bd
  refine ⟨(Fc_cont h l).measurable, A, B, A0, B0, fun z => le_of_forall_pos_le_add fun ε ε0 => ?_⟩
  obtain ⟨C, C0, HC⟩ := one_third h hD hl ‖z.1‖
  obtain ⟨t, ht⟩ : ∃ t, t = min 1 (ε / (C + 1)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact lt_min zero_lt_one (by positivity)
  have t1 : t ≤ 1 := by rw [ht]; exact min_le_left _ _
  have t2 : C * t ≤ ε := by
    have h1 : t ≤ ε / (C + 1) := by rw [ht]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have a1 := HC t t0.le t1 z le_rfl
  have a2 : |en L (l.map (scale t)) z| ≤ t ^ 3 * (A * exp (B * ‖z.1‖)) := H t t0.le t1 z
  have t3 : 0 < t ^ 3 := by positivity
  have a3 : t ^ 3 * |Fc L l z| ≤ t ^ 3 * (A * exp (B * ‖z.1‖) + ε) := by
    have e : t ^ 3 * |Fc L l z| = |t ^ 3 * Fc L l z| := by rw [abs_mul, abs_of_pos t3]
    have e2 : t ^ 3 * Fc L l z = en L (l.map (scale t)) z - (en L (l.map (scale t)) z - t ^ 3 * Fc L l z) := by ring
    rw [e, e2]
    refine (abs_sub _ _).trans ((add_le_add a2 a1).trans ?_)
    have : C * t ^ 4 ≤ t ^ 3 * ε := by
      calc C * t ^ 4 = t ^ 3 * (C * t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left t2 t3.le
    linarith
  exact le_of_mul_le_mul_left a3 t3

section steps

variable {J : Type*} {α : J → ℝ} {T : J → List Sub}

theorem Gl_eq (σ : ℝ) (o : Option J) (j : J) : Gl α T L σ o j =
    fun z => nn⁻¹ * σ ^ 2 / 12 * lam α T o j * sg L z - Fc L (fw (α j) (T j)) z := by funext z; rw [Gl]; ring

theorem Gl_gr (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) (o : Option J) (j : J) :
    Gr (Gl α T L σ o j) := by
  rw [Gl_eq]; exact ((sg_gr h).smul _).sub (Fc_gr h hD (stp_scheme h hD (hT j)))

/-- Weighted means along the trajectories converge to values along the flow, uniformly in the number of steps, in their
choices and in the noise level. -/
theorem avg_traj [Finite J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S R Sg : ℝ}
    (S0 : 0 ≤ S)
    (R0 : 0 ≤ R) (Sg0 : 0 ≤ Sg) {f : Phase E → ℝ} (cf : Continuous f) (gf : Gr f) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (c : ℕ → J), n * t ≤ S → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |Ew L σ ((wx α T none (ch n c) none).map (scale t)) f z - f (fl L (n * t) z)| ≤ ε ∧
      |Ew L σ ((bw α T none (ch n c)).map (scale t)) f z - f (fl L (n * t) z)| ≤ ε := by
  obtain ⟨δ, δ0, H⟩ := avg_close h (S := S + 1) (R := R) (Sg := Sg) (by positivity) cf gf ε0
  obtain ⟨C, C0, H₁⟩ := near_traj h hD hT R0 S0 Sg0
  obtain ⟨C', C'0, H₂⟩ := mass_near h hD hT R0 S0 Sg0
  filter_upwards [ev_unit, ev_mul C δ0, ev_mul C' δ0] with t ht h1 h2 σ σ0 σ1 n c hn z hz
  obtain ⟨t0, t1⟩ := ht
  have σ' : |σ| ≤ Sg := by rwa [abs_of_nonneg σ0]
  have hc : (ch n c).length * t ≤ S := by rw [ch_len]; exact hn
  obtain ⟨a1, a2⟩ := H₁ σ σ' t t0.le t1 (ch n c) hc z hz
  obtain ⟨b1, b2⟩ := H₂ σ σ0 σ1 t t0.le t1 n c hn z hz
  rw [ch_len] at a1 a2
  have q : ‖(fl L (n * t) z).1‖ ≤ R + (S + 1) := by
    have := norm_flow_le (fld_lip h) (n * t) z
    rw [abs_of_nonneg (by positivity)] at this
    change ‖(flow (fld (scr L)) (n * t) z).1‖ ≤ _; linarith
  have l1 := ENNReal.ofReal_le_ofReal h1
  exact ⟨H σ σ' _ (wx_ad hT t0.le t1 hc none none) z _ hz q (a1.trans l1) (b1.trans h2),
    H σ σ' _ (bw_ad hT t0.le t1 hc none) z _ hz q (a2.trans l1) (b2.trans h2)⟩

/-- **The mean weight as a sum along the flow.** -/
theorem step_sum [Finite J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S R Sg : ℝ}
    (S0 : 0 ≤ S)
    (R0 : 0 ≤ R) (Sg0 : 0 ≤ Sg) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (c : ℕ → J), n * t ≤ S → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |Ew L σ ((wx α T none (ch n c) none).map (scale t)) (fun _ => 1) z - 1 -
        t ^ 3 * ∑ i ∈ Finset.range n, Gl α T L σ (pe none (ch i c)) (c i) (fl L (i * t) z)| ≤ ε * t ^ 2 := by
  haveI := Fintype.ofFinite J
  obtain ⟨P, P0, HP⟩ := mass_bd h (R := R) (S := S + 1) (Sg := Sg) (by positivity)
  obtain ⟨W, hW⟩ : ∃ W, W = nn⁻¹ * Sg ^ 2 / 12 * ∑ p : Option J × J, |lam α T p.1 p.2| := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => abs_nonneg _)
  have hlam : ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (o : Option J) (j : J), |nn⁻¹ * σ ^ 2 / 12 * lam α T o j| ≤ W := fun σ σ0 σ1 o j => by
    rw [abs_mul, abs_of_nonneg (by positivity), hW]
    have : σ ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ σ0 σ1 2
    exact mul_le_mul (by gcongr) (fin_bd (fun p : Option J × J => lam α T p.1 p.2) (o, j)) (abs_nonneg _) (by positivity)
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = ε / (4 * (S + 1)) := ⟨_, rfl⟩
  have e₁0 : 0 < e₁ := by rw [he₁]; positivity
  have F : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (j : J) (σ : ℝ), 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (c : ℕ → J), n * t ≤ S → ∀ z : Phase E,
      ‖z.1‖ ≤ R →
      |Ew L σ ((wx α T none (ch n c) none).map (scale t)) (Fc L (fw (α j) (T j))) z - Fc L (fw (α j) (T j))
          (fl L (n * t) z)| ≤ e₁ ∧
      |Ew L σ ((bw α T none (ch n c)).map (scale t)) (Fc L (fw (α j) (T j))) z - Fc L (fw (α j) (T j))
          (fl L (n * t) z)| ≤ e₁ := by
    rw [Filter.eventually_all]; intro j
    exact avg_traj h hD hT S0 R0 Sg0 (Fc_cont h _) (Fc_gr h hD (stp_scheme h hD (hT j))) e₁0
  filter_upwards [ev_unit, dg_local h hD hT (R := R + (S + 1)) (by positivity) Sg0 (ε := e₁ / (P + 1)) (by positivity), F,
    avg_traj h hD hT S0 R0 Sg0 (sg_cont h) (sg_gr h) (ε := e₁ / (W + 1)) (by positivity)] with t ht h1 h2 h3 σ σ0 σ1 n c hn z
        hz
  obtain ⟨t0, t1⟩ := ht
  have σ' : |σ| ≤ Sg := by rwa [abs_of_nonneg σ0]
  have t3 : 0 ≤ t ^ 3 := by positivity
  rw [tele h hT σ t0.le t1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => t ^ 3 * (3 * e₁)) fun i hi => ?_).trans ?_)
  · have hi' : (i : ℝ) * t ≤ S := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ t0.le) hn
      exact_mod_cast (Finset.mem_range.mp hi).le
    obtain ⟨o, ho⟩ : ∃ o, o = pe none (ch i c) := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = c i := ⟨_, rfl⟩
    rw [← ho, ← hj]
    have a := bw_ad hT t0.le t1 (c := ch i c) (S := S) (by rw [ch_len]; exact hi') none
    obtain ⟨l, hl⟩ : ∃ l, l = (bw α T none (ch i c)).map (scale t) := ⟨_, rfl⟩
    have b2 := (h2 j σ σ0 σ1 i c hi' z hz).2
    have b3 := (h3 σ σ0 σ1 i c hi' z hz).2
    rw [← hl] at a b2 b3 ⊢
    have gG := Gl_gr h hD hT σ o j (L := L)
    have g := Ew_loc h σ a (f := fun y => dg α T L σ t o j y - t ^ 3 * Gl α T L σ o j y) z (c := e₁ / (P + 1) * t ^ 3) fun y
        hy =>
      h1 o j σ σ0 σ1 y (by linarith)
    rw [Ew_sub h σ a (dg_gr h hT σ t0.le t1 o j) (gG.smul _) z, Ew_smul] at g
    have g2 : e₁ / (P + 1) * t ^ 3 * Ew L σ l (fun _ => 1) z ≤ t ^ 3 * e₁ := by
      have p1 := (HP σ σ' _ a z hz).2
      calc _ ≤ e₁ / (P + 1) * t ^ 3 * (P + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by field_simp
    have e : Ew L σ l (Gl α T L σ o j) z = nn⁻¹ * σ ^ 2 / 12 * lam α T o j * Ew L σ l (sg L) z - Ew L σ l
        (Fc L (fw (α j) (T j))) z := by
      rw [Gl_eq, Ew_sub h σ a ((sg_gr h).smul _) (Fc_gr h hD (stp_scheme h hD (hT j))) z, Ew_smul]
    have k : |Ew L σ l (Gl α T L σ o j) z - Gl α T L σ o j (fl L (i * t) z)| ≤ 2 * e₁ := by
      have e2 : Ew L σ l (Gl α T L σ o j) z - Gl α T L σ o j (fl L (i * t) z) =
          nn⁻¹ * σ ^ 2 / 12 * lam α T o j * (Ew L σ l (sg L) z - sg L (fl L (i * t) z)) -
            (Ew L σ l (Fc L (fw (α j) (T j))) z - Fc L (fw (α j) (T j)) (fl L (i * t) z)) := by rw [e, Gl_eq]; ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      have k1 : |nn⁻¹ * σ ^ 2 / 12 * lam α T o j * (Ew L σ l (sg L) z - sg L (fl L (i * t) z))| ≤ e₁ := by
        rw [abs_mul]
        calc _ ≤ W * (e₁ / (W + 1)) := mul_le_mul (hlam σ σ0 σ1 o j) b3 (abs_nonneg _) W0
          _ = e₁ * (W / (W + 1)) := by ring
          _ ≤ _ := mul_le_of_le_one_right e₁0.le ((div_le_one (by positivity)).mpr (by linarith))
      linarith
    have e3 : Ew L σ l (dg α T L σ t o j) z - t ^ 3 * Gl α T L σ o j (fl L (i * t) z) =
        (Ew L σ l (dg α T L σ t o j) z - t ^ 3 * Ew L σ l (Gl α T L σ o j) z) +
          t ^ 3 * (Ew L σ l (Gl α T L σ o j) z - Gl α T L σ o j (fl L (i * t) z)) := by ring
    have k' : |t ^ 3 * (Ew L σ l (Gl α T L σ o j) z - Gl α T L σ o j (fl L (i * t) z))| ≤ t ^ 3 * (2 * e₁) := by
      rw [abs_mul, abs_of_nonneg t3]; exact mul_le_mul_of_nonneg_left k t3
    change |Ew L σ l (dg α T L σ t o j) z - t ^ 3 * Gl α T L σ o j (fl L (i * t) z)| ≤ _
    rw [e3]
    refine (abs_add_le _ _).trans ((add_le_add (g.trans g2) k').trans (le_of_eq ?_))
    ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (n : ℝ) * (t ^ 3 * (3 * e₁)) = (n * t) * (3 * e₁) * t ^ 2 := by ring
      _ ≤ S * (3 * e₁) * t ^ 2 := by gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
        have : (S + 1) * (4 * e₁) = ε := by rw [he₁]; field_simp
        nlinarith

/-- The growth of the mean weights. -/
theorem dens_grow [Finite J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg : ℝ}
    (S0 : 0 ≤ S)
    (Sg0 : 0 ≤ Sg) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ (n : ℕ) (c : ℕ → J),
        n * t ≤ S → ∀ z : Phase E,
      |Ew L σ ((wx α T none (ch n c) none).map (scale t)) (fun _ => 1) z - 1| ≤ t ^ 2 * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨A, B, A0, B0, H⟩ := dg_grow h hD hT Sg0
  obtain ⟨A', B', A'0, B'0, H'⟩ := Ew_bd h (Sg := Sg) (S := S + 1) (by positivity) B0
  refine ⟨S * (A * A'), B', by positivity, B'0, fun σ σ0 σ1 t t0 t1 n c hn z => ?_⟩
  have σ' : |σ| ≤ Sg := by rwa [abs_of_nonneg σ0]
  rw [tele h hT σ t0 t1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ => t ^ 3 * A * (A' * exp (B' * ‖z.1‖))) fun i hi => ?_).trans ?_)
  · have hi' : (i : ℝ) * t ≤ S := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ t0) hn
      exact_mod_cast (Finset.mem_range.mp hi).le
    have a := bw_ad hT t0 t1 (c := ch i c) (S := S) (by rw [ch_len]; exact hi') none
    exact (H' σ σ' _ a _ (dg_gr h hT σ t0 t1 _ _).1 (t ^ 3 * A) (fun y => (H _ _ σ σ0 σ1 t t0 t1 y).trans (le_of_eq (by ring)))
        z).2
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (n : ℝ) * (t ^ 3 * A * (A' * exp (B' * ‖z.1‖))) = (n * t) * (t ^ 2 * (A * (A' * exp (B' * ‖z.1‖)))) := by ring
      _ ≤ S * (t ^ 2 * (A * (A' * exp (B' * ‖z.1‖)))) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by ring

section mean

variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]

/-- **The noise constant per step** of a long trajectory. -/
noncomputable def kb (α : J → ℝ) (T : J → List Sub) (P : Measure J) : ℝ :=
  ∑ j, P.real {j} * kap 0 (rat (fw (α j) (T j))) + 6 * (∑ j, P.real {j} * α j ^ 2) * ∑ j, P.real {j} * α j

/-- The mean of the source over the choices. -/
noncomputable def Gb (α : J → ℝ) (T : J → List Sub) (P : Measure J) (L : E → ℝ) (σ : ℝ) (y : Phase E) : ℝ :=
  nn⁻¹ * σ ^ 2 / 12 * kb α T P * sg L y - ∑ j, P.real {j} * Fc L (fw (α j) (T j)) y

theorem sum_p : ∑ j, P.real {j} = 1 := by
  have := mean_fin P fun _ => 1
  simpa using this.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lam_mean : ∑ j, P.real {j} * ∑ k, P.real {k} * lam α T (some j) k = kb α T P := by
  have e : ∀ j, ∑ k, P.real {k} * lam α T (some j) k = ∑ k, P.real {k} * kap 0 (rat (fw (α k) (T k))) + 6 * α j ^ 2 * ∑ k,
      P.real {k} * α k := fun j => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [lam, av]; ring
  simp only [e, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_p, one_mul, kb]
  congr 1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ k, P.real {k} * α k := ⟨_, rfl⟩
  rw [← hQ]
  calc _ = ∑ j, 6 * Q * (P.real {j} * α j ^ 2) := Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem Gl_int (σ : ℝ) (i : ℕ) (y : Phase E) : Integrable (fun c : ℕ → J => Gl α T L σ (pe none (ch i c)) (c i) y)
    (seqL P) := by
  cases i with
  | zero => exact int_one P (fun j => Gl α T L σ none j y) 0
  | succ i =>
    simp only [ch_pe]
    exact int_two P (fun j k => Gl α T L σ (some j) k y) i (i + 1)

/-- **The mean over the choices** of the sum along the flow. The first step has no step before it. -/
theorem mean_sum (σ : ℝ) (n : ℕ) (y : ℕ → Phase E) :
    ∫ c : ℕ → J, ∑ i ∈ Finset.range (n + 1), Gl α T L σ (pe none (ch i c)) (c i) (y i) ∂seqL P =
      ∑ i ∈ Finset.range (n + 1), Gb α T P L σ (y i) +
        nn⁻¹ * σ ^ 2 / 12 * (∑ j, P.real {j} * lam α T none j - kb α T P) * sg L (y 0) := by
  rw [integral_finsetSum _ fun i _ => Gl_int P σ i (y i), Finset.sum_range_succ',
      Finset.sum_range_succ' (fun i => Gb α T P L σ (y i)), add_assoc]
  have lin : ∀ (g : J → ℝ) (x : Phase E), ∑ j, P.real {j} * (-Fc L (fw (α j) (T j)) x + nn⁻¹ * σ ^ 2 / 12 * g j * sg L x) =
      nn⁻¹ * σ ^ 2 / 12 * (∑ j, P.real {j} * g j) * sg L x - ∑ j, P.real {j} * Fc L (fw (α j) (T j)) x := fun g x => by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ch_pe]
    rw [mean_two P (fun j k => Gl α T L σ (some j) k (y (i + 1))) i]
    simp only [Gl, lin]
    rw [Gb, ← lam_mean]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_p, one_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have := mean_one P (fun j => Gl α T L σ none j (y 0)) 0
    change ∫ c : ℕ → J, Gl α T L σ none (c 0) (y 0) ∂seqL P = _
    rw [this]
    simp only [Gl, lin]
    rw [Gb]; ring

/-- The coefficient of `h²` in the mean weight of a trajectory. -/
noncomputable def Vt (α : J → ℝ) (T : J → List Sub) (P : Measure J) (L : E → ℝ) (S σ : ℝ) (z : Phase E) : ℝ :=
  ∑ j, P.real {j} * (ph L (fw (α j) (T j)) (fl L S z) - ph L (fw (α j) (T j)) z) + nn⁻¹ * σ ^ 2 / 12 * kb α T
      P * (L z.1 - L (fl L S z).1)

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- The integral of the source of a scheme along the flow. -/
theorem int_Fc (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Scheme L l) {S : ℝ} (S0 : 0 ≤ S)
    (z : Phase E) :
    ∫ r in (0 : ℝ)..S, Fc L l (fl L r z) = -(ph L l (fl L S z) - ph L l z) := by
  rcases S0.eq_or_lt with rfl | S0
  · have : fl L 0 z = z := flow_zero (fld_lip h) z
    simp [this]
  · have l1 := sum_tendsto (J := Unit) (l := fun _ => l) h hD (fun _ => hl) S0 () z
    refine tendsto_nhds_unique ?_ l1
    rw [Metric.tendsto_atTop]
    intro ε ε0
    obtain ⟨K₀, k0, H⟩ := BiasExp.riemann h S0 ‖z.1‖ (Fc_cont h l) (half_pos ε0)
    refine ⟨K₀, fun K hK => ?_⟩
    have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h1 := H K hK K le_rfl z le_rfl
    have e0 : (K : ℝ) * (S / K) = S := by field_simp
    rw [e0, Finset.mul_sum, Finset.sum_range] at h1
    rw [Real.dist_eq]
    exact h1.trans_lt (half_lt_self ε0)

/-- **The Riemann sums of the mean source**, uniformly in the number of steps, on bounded sets, and for bounded noise levels.
-/
theorem Gb_lim (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg : ℝ} (S0 : 0 < S)
    (R : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ n ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |S / K * ∑ i ∈ Finset.range n, Gb α T P L σ (fl L (i * (S / K)) z) - Vt α T P L (n * (S / K)) σ z| ≤ ε := by
  obtain ⟨X, hX⟩ : ∃ X, X = nn⁻¹ * Sg ^ 2 / 12 * |kb α T P| := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨K₀, k0, H⟩ := BiasExp.riemann h S0 R (sg_cont h) (ε := ε / (2 * (X + 1))) (by positivity)
  have l2 : ∀ᶠ K : ℕ in atTop, ∀ j, ∀ n ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R → |S / K * ∑ k ∈ Finset.range n,
      Fc L (fw (α j) (T j)) (fl L (k * (S / K)) z) -
      ∫ r in (0 : ℝ)..(n * (S / K)), Fc L (fw (α j) (T j)) (fl L r z)| ≤ ε / 2 := by
    refine Filter.eventually_all.mpr fun j => ?_
    obtain ⟨K₁, -, H1⟩ := BiasExp.riemann h S0 R (Fc_cont h (fw (α j) (T j))) (half_pos ε0)
    filter_upwards [eventually_ge_atTop K₁] with K hK
    exact H1 K hK
  filter_upwards [l2, eventually_ge_atTop K₀] with K h1 hK σ σ0 σ1 n hn z hz
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h2 := H K hK n hn z hz
  have T0 : 0 ≤ (n : ℝ) * (S / K) := by positivity
  have h1' := fun j => h1 j n hn z hz
  simp only [fun j => int_Fc h hD (stp_scheme h hD (hT j)) T0 z] at h1'
  obtain ⟨S', hS'⟩ : ∃ S', S' = (n : ℝ) * (S / K) := ⟨_, rfl⟩
  have e1 : ∫ r in (0 : ℝ)..S', sg L (fl L r z) = L z.1 - L (fl L S' z).1 := by
    rw [← along_one h S' z, along]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp [pw, sg]
  rw [← hS'] at h2 h1' ⊢
  rw [e1] at h2
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = nn⁻¹ * σ ^ 2 / 12 * kb α T P := ⟨_, rfl⟩
  have θ1 : |θ| ≤ X := by
    rw [hθ, abs_mul, abs_of_nonneg (by positivity), hX]
    have : σ ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ σ0 σ1 2
    gcongr
  have e3 : S / K * ∑ i ∈ Finset.range n, Gb α T P L σ (fl L (i * (S / K)) z) =
      θ * (S / K * ∑ i ∈ Finset.range n, sg L (fl L (i * (S / K)) z)) -
        ∑ j, P.real {j} * (S / K * ∑ i ∈ Finset.range n, Fc L (fw (α j) (T j)) (fl L (i * (S / K)) z)) := by
    simp only [Gb, ← hθ, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [← Finset.mul_sum]; ring
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]; ring
  have e4 : Vt α T P L S' σ z = θ * (L z.1 - L (fl L S' z).1) -
      ∑ j, P.real {j} * (-(ph L (fw (α j) (T j)) (fl L S' z) - ph L (fw (α j) (T j)) z)) := by
    simp only [Vt, ← hθ, mul_neg, Finset.sum_neg_distrib]; ring
  rw [e3, e4]
  have e5 : ∀ a b c d : ℝ, θ * a - b - (θ * c - d) = θ * (a - c) - (b - d) := fun a b c d => by ring
  rw [e5]
  refine (abs_sub _ _).trans ?_
  have k1 : |θ * (S / K * ∑ i ∈ Finset.range n, sg L (fl L (i * (S / K)) z) - (L z.1 - L (fl L S' z).1))| ≤ ε / 2 := by
    rw [abs_mul]
    calc _ ≤ X * (ε / (2 * (X + 1))) := mul_le_mul θ1 h2 (abs_nonneg _) X0
      _ = ε / 2 * (X / (X + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have k2 : |∑ j, P.real {j} * (S / K * ∑ i ∈ Finset.range n, Fc L (fw (α j) (T j)) (fl L (i * (S / K)) z)) -
      ∑ j, P.real {j} * (-(ph L (fw (α j) (T j)) (fl L S' z) - ph L (fw (α j) (T j)) z))| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j, P.real {j} * (ε / 2) := Finset.sum_le_sum fun j _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (h1' j) measureReal_nonneg
      _ = ε / 2 := by rw [← Finset.sum_mul, sum_p, one_mul]
  linarith

theorem tend_step {S : ℝ} (S0 : 0 < S) : Tendsto (fun K : ℕ => S / (K : ℝ)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with K hK
  have : (0 : ℝ) < K := by exact_mod_cast hK
  exact div_pos S0 this

/-- The trajectory of `K` steps. -/
noncomputable def xw (α : J → ℝ) (T : J → List Sub) (S : ℝ) (K : ℕ) (c : ℕ → J) : List Sub :=
    (wx α T none (ch K c) none).map (scale (S / K))

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem xw_ad (hT : ∀ j, Stp (α j) (T j)) {S : ℝ} {K : ℕ} (K0 : 0 < K) (S0 : 0 ≤ S) (KS : S ≤ K) (c : ℕ → J) :
    Ad (S + 1) (xw α T S K c) := by
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  exact wx_ad hT (by positivity) ((div_le_one K0').mpr KS) (by rw [ch_len]; field_simp; exact le_rfl) none none

/-- `n` steps of size `t`. -/
noncomputable def xn (α : J → ℝ) (T : J → List Sub) (t : ℝ) (n : ℕ) (c : ℕ → J) : List Sub :=
    (wx α T none (ch n c) none).map (scale t)

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem xn_ad (hT : ∀ j, Stp (α j) (T j)) {S t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {n : ℕ} (nt : n * t ≤ S) (c : ℕ → J) :
    Ad (S + 1) (xn α T t n c) :=
  wx_ad hT t0 t1 (by rw [ch_len]; exact nt) none none

theorem Ew_meas (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {S t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {n : ℕ}
    (nt : n * t ≤ S)
    {f : Phase E → ℝ} (gf : Gr f) : Measurable fun p : (ℕ → J) × Phase E => Ew L σ (xn α T t n p.1) f p.2 := by
  classical
  have h1 :=
      meas_ch (J := J) n (g := fun l (z : Phase E) => if l.length = n then Ew L σ ((wx α T none l none).map (scale t)) f z else
          0)
    fun l => by
      by_cases hl : l.length = n
      · simp only [hl, if_true]
        exact (Ew_gr h σ (wx_ad hT t0 t1 (S := S) (by rw [hl]; exact nt) none none) gf).1
      · simp only [hl, if_false]; exact measurable_const
  simp only [ch_len, if_true] at h1
  exact h1

/-- **The mean weight of a trajectory** to second order in the step size, uniformly in the number of steps, on bounded sets,
and for bounded noise levels. -/
theorem dens_lim (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg R : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) (R0 : 0 ≤ R) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ n ≤ K, ∀ z : Phase E,
        ‖z.1‖ ≤ R →
      |(∫ c, (Ew L σ (xn α T (S / K) n c) (fun _ => 1) z - 1) ∂seqL P) / (S / K) ^ 2 - Vt α T P L (n * (S / K)) σ z| ≤ ε := by
  obtain ⟨X', X0', hX'⟩ := BiasOne.phase_bdd (sg_cont h) R
  obtain ⟨X, hX⟩ : ∃ X, X = nn⁻¹ * Sg ^ 2 / 12 * |∑ j, P.real {j} * lam α T none j - kb α T P| * X' := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  filter_upwards
      [(tend_step S0).eventually ev_unit, (tend_step S0).eventually
          (step_sum h hD hT S0.le R0 Sg0 (ε := ε / 3) (by positivity)),
    Gb_lim P h hD hT S0 R (Sg := Sg) (ε := ε / 3) (by positivity),
        (tend_step S0).eventually (ev_mul X (ε := ε / 3) (by positivity)),
    eventually_gt_atTop 0] with K ht h1 h2 h3 K0 σ σ0 σ1 n' hn' z hz
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  obtain ⟨t, htt⟩ : ∃ t, t = S / (K : ℝ) := ⟨_, rfl⟩
  have Kt : (K : ℝ) * t = S := by rw [htt]; field_simp
  rw [← htt] at ht h1 h2 h3 ⊢
  obtain ⟨t0, t1⟩ := ht
  have nt : (n' : ℝ) * t ≤ S := by
    rw [← Kt]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn') t0.le
  have fz : fl L 0 z = z := flow_zero (fld_lip h) z
  rcases Nat.eq_zero_or_pos n' with rfl | n0
  · have e : ∀ c : ℕ → J, Ew L σ (xn α T t 0 c) (fun _ => 1) z = 1 := fun c => by
      have : xn α T t 0 c = [Sub.kick 0] := by simp [xn, ch_zero, wx_nil, av, scale]
      rw [this]; exact Ew_zero h σ z
    simp only [e, sub_self, integral_zero, zero_div, Nat.cast_zero, zero_mul, zero_sub, abs_neg]
    simp only [Vt, fz, sub_self, mul_zero, Finset.sum_const_zero, add_zero, abs_zero]
    exact ε0.le
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  have mE := (Ew_meas h hT σ t0.le t1 nt gr_one (L := L)).comp (measurable_prodMk_right (y := z))
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → J) → ℝ, G = fun c => ∑ i ∈ Finset.range (n + 1),
      Gl α T L σ (pe none (ch i c)) (c i) (fl L (i * t) z) := ⟨_, rfl⟩
  have iG : Integrable G (seqL P) := by rw [hG]; exact integrable_finsetSum _ fun i _ => Gl_int P σ i _
  have b : ∀ c : ℕ → J, |Ew L σ (xn α T t (n + 1) c) (fun _ => 1) z - 1 - t ^ 3 * G c| ≤ ε / 3 * t ^ 2 := fun c => by
    rw [hG]
    exact h1 σ σ0 σ1 (n + 1) c nt z hz
  have iD : Integrable (fun c => Ew L σ (xn α T t (n + 1) c) (fun _ => 1) z - 1 - t ^ 3 * G c) (seqL P) :=
    Integrable.of_bound ((mE.sub_const 1).aestronglyMeasurable.sub (iG.const_mul _).aestronglyMeasurable) _ (.of_forall b)
  have e1 : ∫ c, (Ew L σ (xn α T t (n + 1) c) (fun _ => 1) z - 1) ∂seqL P =
      ∫ c, (Ew L σ (xn α T t (n + 1) c) (fun _ => 1) z - 1 - t ^ 3 * G c) ∂seqL P + t ^ 3 * ∫ c, G c ∂seqL P := by
    rw [← integral_const_mul, ← integral_add iD (iG.const_mul _)]
    exact integral_congr_ae (.of_forall fun c => by simp only []; ring)
  have b2 : |∫ c, (Ew L σ (xn α T t (n + 1) c) (fun _ => 1) z - 1 - t ^ 3 * G c) ∂seqL P| ≤ ε / 3 * t ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := seqL P) (C := ε / 3 * t ^ 2)
      (f := fun c => Ew L σ (xn α T t (n + 1) c) (fun _ => 1) z - 1 - t ^ 3 * G c) (.of_forall b)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have e2 : ∫ c, G c ∂seqL P = ∑ i ∈ Finset.range (n + 1), Gb α T P L σ (fl L (i * t) z) +
      nn⁻¹ * σ ^ 2 / 12 * (∑ j, P.real {j} * lam α T none j - kb α T P) * sg L z := by
    rw [hG, mean_sum P σ n fun i => fl L (i * t) z]
    have : fl L (((0 : ℕ) : ℝ) * t) z = z := by rw [Nat.cast_zero, zero_mul]; exact fz
    rw [this]
  obtain ⟨D, hD'⟩ : ∃ D, D = ∫ c, (Ew L σ (xn α T t (n + 1) c) (fun _ => 1) z - 1 - t ^ 3 * G c) ∂seqL P := ⟨_, rfl⟩
  rw [← hD'] at e1 b2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i ∈ Finset.range (n + 1), Gb α T P L σ (fl L (i * t) z) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = nn⁻¹ * σ ^ 2 / 12 * (∑ j, P.real {j} * lam α T none j - kb α T P) * sg L z := ⟨_, rfl⟩
  rw [← hQ, ← hY] at e2
  have h2' := h2 σ σ0 σ1 (n + 1) hn' z hz
  rw [← hQ] at h2'
  have Y1 : |Y| ≤ X := by
    rw [hY, hX, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ * σ ^ 2 / 12)]
    have h4 : σ ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ σ0 σ1 2
    have h5 := hX' z hz
    gcongr
  obtain ⟨V, hV⟩ : ∃ V, V = Vt α T P L ((n + 1 : ℕ) * t) σ z := ⟨_, rfl⟩
  rw [← hV] at h2' ⊢
  have e3 : (∫ c, (Ew L σ (xn α T t (n + 1) c) (fun _ => 1) z - 1) ∂seqL P) / t ^ 2 - V = D / t ^ 2 + (t * Q - V) + t * Y := by
    rw [e1, e2]; field_simp; ring
  rw [e3]
  have k1 : |D / t ^ 2| ≤ ε / 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity)]; exact b2
  have k2 : |t * Y| ≤ ε / 3 := by
    rw [abs_mul, abs_of_pos t0]
    calc t * |Y| ≤ t * X := mul_le_mul_of_nonneg_left Y1 t0.le
      _ = X * t := mul_comm _ _
      _ ≤ _ := h3
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

end mean

end steps

end RTS.NmixSum
