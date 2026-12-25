import RTS.Bias.AveragedStep.NoisyKickMeanContinued

/-!
# Mean effect of isotropic noise in one kick, the three expansions
(paper: `thm:averaged`, `lem:onestep-noise`, `lem:g4`)

With `n = D - 1`, `a = u·W`, `m = σ·W`, `β = σ·u`, uniformly for bounded `W`, `t`, `σ`, `M`:

* `mean_Q`: `E jac - jac = ½ t² (2n²/3 a + n(2n+1)/3 (|W|² - (n+1) a²)) + O(t² (|W| + t)³)`,
* `mean_V`: `E (σ·K) jac - (σ·K) jac = ½ t² (-n β - (5n+3)/3 (m - (n+1) a β)) + O(t² (|W| + t)²)`,
* `mean_G`: `E M[K,K] jac - M[K,K] jac = ½ t² (2 tr M - 2 (n+1) M[u,u]) + O(t² (|W| + t))`.
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgKickMean

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nn" => (cod E : ℝ)

/-! ### Smooth extensions -/

/-- The Jacobian, extended to all vectors. -/
noncomputable def Jt (w u : E) : ℝ := (Zt w u ^ cod E)⁻¹

theorem Jt_dir (w : E) (u : Dir E) : Jt w u = jac w u := by
  rw [Jt, Zt_dir, jac, exp_neg, Real.exp_nat_mul, exp_log (ZK_pos w u)]

theorem contDiff_Jt {k : WithTop ℕ∞} : ContDiff ℝ k fun p : E × E => Jt p.1 p.2 :=
  (contDiff_Zt.pow _).inv fun p => (pow_pos (Zt_pos p.1 p.2) _).ne'

section smooth
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : WithTop ℕ∞}

theorem comp2 {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {F : A → B → C} {a : P → A} {b : P → B}
    (h : ContDiff ℝ k fun p : A × B => F p.1 p.2) (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) :
    ContDiff ℝ k fun x => F (a x) (b x) := h.comp (ha.prodMk hb)

theorem comp5 {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {a b c d e : P → ℝ}
    (h : ContDiff ℝ k fun x : ℝ × ℝ × ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) (hc : ContDiff ℝ k c) (hd : ContDiff ℝ k d)
    (he : ContDiff ℝ k e) : ContDiff ℝ k fun x => F (a x) (b x) (c x) (d x) (e x) :=
  h.comp (ha.prodMk (hb.prodMk (hc.prodMk (hd.prodMk he))))

theorem cd_pp {w u : P → E} (hw : ContDiff ℝ k w) (hu : ContDiff ℝ k u) :
    ContDiff ℝ k fun x => pp (w x) (u x) := by
  have h1 : ContDiff ℝ k fun x => ‖w x‖ ^ 2 := hw.norm_sq ℝ
  have h2 : ContDiff ℝ k fun x => ⟪u x, w x⟫ := hu.inner ℝ hw
  exact h1.sub (h2.pow 2)

theorem cd_PQ {w u : P → E} (hw : ContDiff ℝ k w) (hu : ContDiff ℝ k u) :
    ContDiff ℝ k fun x => PQ (w x) (u x) :=
  comp5 (F := fun a p _ _ _ => 1 + cQ nn 1 a p + 1 / 2 * cQ nn 2 a p + 1 / 6 * cQ nn 3 a p +
    1 / 24 * cQ nn 4 a p) (by simp only [cQ]; fun_prop) (hu.inner ℝ hw) (cd_pp hw hu)
    (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ)))

theorem cd_PV {w u σ : P → E} (hw : ContDiff ℝ k w) (hu : ContDiff ℝ k u) (hs : ContDiff ℝ k σ) :
    ContDiff ℝ k fun x => PV (w x) (u x) (σ x) :=
  comp5 (F := fun a p g m _ => g + cV nn 1 a p g m + 1 / 2 * cV nn 2 a p g m + 1 / 6 * cV nn 3 a p g m)
    (by simp only [cV]; fun_prop) (hu.inner ℝ hw) (cd_pp hw hu) (hs.inner ℝ hu) (hs.inner ℝ hw)
    (contDiff_const (c := (0 : ℝ)))

theorem cd_bil {M : P → E →L[ℝ] E →L[ℝ] ℝ} {a b : P → E} (hM : ContDiff ℝ k M) (ha : ContDiff ℝ k a)
    (hb : ContDiff ℝ k b) : ContDiff ℝ k fun x => M x (a x) (b x) := (hM.clm_apply ha).clm_apply hb

theorem cd_PG {w u : P → E} {M : P → E →L[ℝ] E →L[ℝ] ℝ} (hw : ContDiff ℝ k w) (hu : ContDiff ℝ k u)
    (hM : ContDiff ℝ k M) : ContDiff ℝ k fun x => PG (w x) (u x) (M x) :=
  comp5 (F := fun a p g j m => g + cG nn 1 a p g j m + 1 / 2 * cG nn 2 a p g j m)
    (by simp only [cG]; fun_prop) (hu.inner ℝ hw) (cd_pp hw hu) (cd_bil hM hu hu) (cd_bil hM hu hw)
    (cd_bil hM hw hw)

theorem cd_Ut {w u : P → E} (hw : ContDiff ℝ k w) (hu : ContDiff ℝ k u) :
    ContDiff ℝ k fun x => Ut (w x) (u x) := comp2 contDiff_Ut hw hu

theorem cd_Jt {w u : P → E} (hw : ContDiff ℝ k w) (hu : ContDiff ℝ k u) :
    ContDiff ℝ k fun x => Jt (w x) (u x) := comp2 contDiff_Jt hw hu

theorem cd_FV {w u σ : P → E} (hw : ContDiff ℝ k w) (hu : ContDiff ℝ k u) (hs : ContDiff ℝ k σ) :
    ContDiff ℝ k fun x => ⟪σ x, Ut (w x) (u x)⟫ * Jt (w x) (u x) :=
  (hs.inner ℝ (cd_Ut hw hu)).mul (cd_Jt hw hu)

theorem cd_FG {w u : P → E} {M : P → E →L[ℝ] E →L[ℝ] ℝ} (hw : ContDiff ℝ k w) (hu : ContDiff ℝ k u)
    (hM : ContDiff ℝ k M) : ContDiff ℝ k fun x => M x (Ut (w x) (u x)) (Ut (w x) (u x)) * Jt (w x) (u x) :=
  (cd_bil hM (cd_Ut hw hu) (cd_Ut hw hu)).mul (cd_Jt hw hu)

end smooth

/-! ### Means of the second differences -/

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem dim_eq : (Module.finrank ℝ E : ℝ) = nn + 1 := by
  have : 0 < Module.finrank ℝ E := Module.finrank_pos
  rw [cod]; push_cast [Nat.cast_sub this]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem nsq (t : ℝ) (ζ : E) : ‖t • ζ‖ ^ 2 = t ^ 2 * ‖ζ‖ ^ 2 ∧ ‖t • ζ‖ ^ 4 = t ^ 4 * ‖ζ‖ ^ 4 := by
  have h : ‖t • ζ‖ ^ 2 = t ^ 2 * ‖ζ‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨h, ?_⟩
  calc ‖t • ζ‖ ^ 4 = (‖t • ζ‖ ^ 2) ^ 2 := by ring
    _ = _ := by rw [h]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem uu (u : Dir E) : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num

theorem mean_SDQ (W : E) (u : Dir E) (t : ℝ) : HasMean (fun ζ => SD (fun w => PQ w (u : E)) W (t • ζ))
    (t ^ 2 * (2 * nn ^ 2 / 3 * ⟪(u : E), W⟫ +
      nn * (2 * nn + 1) / 3 * (‖W‖ ^ 2 - (nn + 1) * ⟪(u : E), W⟫ ^ 2))) := by
  set a := ⟪(u : E), W⟫ with ha
  set c₁ := 6 * nn ^ 3 + 8 * nn ^ 2 + 4 * nn with hc₁
  set c₂ := 3 * nn ^ 2 + 2 * nn with hc₂
  have b2 := (m_pair (u : E) (u : E)).mul (t ^ 2 * (nn ^ 2 + nn - nn ^ 3 * a - c₂ * a +
    1 / 24 * (12 * (nn ^ 4 + c₁ + c₂) * a ^ 2 - 2 * (c₁ + 2 * c₂) * ‖W‖ ^ 2)))
  have N := (m_norm (E := E)).mul (t ^ 2 * (-nn + c₂ / 3 * a +
    1 / 24 * (-(2 * (c₁ + 2 * c₂) * a ^ 2) + 4 * c₂ * ‖W‖ ^ 2)))
  have be := (m_pair (u : E) W).mul (t ^ 2 * (4 * c₂ / 6 - 1 / 3 * (c₁ + 2 * c₂) * a))
  have e2 := (m_pair W W).mul (t ^ 2 * (1 / 3 * c₂))
  have b4 := (m_four u).mul (t ^ 4 * (1 / 12 * (nn ^ 4 + c₁ + c₂)))
  have bN := (m_sqn u).mul (-(t ^ 4 * (1 / 12 * (c₁ + 2 * c₂))))
  have N2 := (m_norm4 (E := E)).mul (t ^ 4 * (1 / 12 * c₂))
  refine ((((((b2.add N).add be).add e2).add b4).add bN).add N2).congr (fun ζ => ?_) ?_
  · rw [SD_PQ, (nsq t ζ).1, (nsq t ζ).2]
    simp only [real_inner_smul_right, ← ha]
    ring
  · rw [uu, real_inner_self_eq_norm_sq, dim_eq, ← ha, hc₁, hc₂]
    ring

theorem mean_SDV (W σ : E) (u : Dir E) (t : ℝ) : HasMean (fun ζ => SD (fun w => PV w (u : E) σ) W (t • ζ))
    (t ^ 2 * (-(nn * ⟪σ, (u : E)⟫) -
      (5 * nn + 3) / 3 * (⟪σ, W⟫ - (nn + 1) * ⟪(u : E), W⟫ * ⟪σ, (u : E)⟫))) := by
  set a := ⟪(u : E), W⟫ with ha
  set β := ⟪σ, (u : E)⟫ with hβ
  set m := ⟪σ, W⟫ with hm
  have b2 := (m_pair (u : E) (u : E)).mul (t ^ 2 * ((nn + 1) * β + (nn + 1) ^ 2 * β -
    (nn + 1) * (3 * nn + 5) * β * a + (3 * nn + 2) * m / 3 + (3 * nn ^ 2 + 3 * nn + 1) * m / 3 -
    (nn + 1) ^ 3 * β * a))
  have N := (m_norm (E := E)).mul (t ^ 2 * (-((nn + 1) * β) + (nn + 1) * (3 * nn + 5) * β * a / 3 -
    (3 * nn + 2) * m / 3))
  have be := (m_pair (u : E) W).mul (t ^ 2 * (2 / 3 * ((nn + 1) * (3 * nn + 5) * β)))
  have bs := (m_pair σ (u : E)).mul (t ^ 2 * (-(2 * nn + 1) + 2 / 3 * (3 * nn + 2) * a +
    2 / 3 * (3 * nn ^ 2 + 3 * nn + 1) * a))
  have es := (m_pair σ W).mul (t ^ 2 * (-(2 / 3 * (3 * nn + 2))))
  refine ((((b2.add N).add be).add bs).add es).congr (fun ζ => ?_) ?_
  · rw [SD_PV, (nsq t ζ).1]
    simp only [real_inner_smul_right, ← ha, ← hβ, ← hm]
    ring
  · rw [uu, dim_eq, ← ha, ← hβ, ← hm]
    ring

theorem mean_SDG (W : E) (M : E →L[ℝ] E →L[ℝ] ℝ) (u : Dir E) (t : ℝ) :
    HasMean (fun ζ => SD (fun w => PG w (u : E) M) W (t • ζ))
    (t ^ 2 * (2 * tr M - 2 * (nn + 1) * M u u)) := by
  have b2 := (m_pair (u : E) (u : E)).mul (t ^ 2 * ((nn + 2) * M u u + (nn + 2) ^ 2 * M u u))
  have N := (m_norm (E := E)).mul (t ^ 2 * (-((nn + 2) * M u u)))
  have mm := (m_bil M).mul (t ^ 2 * 2)
  have bm := (m_mix M (u : E)).mul (t ^ 2 * (-(4 * nn + 6)))
  refine (((b2.add N).add mm).add bm).congr (fun ζ => ?_) ?_
  · rw [SD_PG, (nsq t ζ).1]
    simp only [real_inner_smul_right, map_smul, smul_eq_mul]
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  · rw [uu, dim_eq]
    ring

/-! ### The three expansions -/

theorem mean_Q (R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (u : Dir E) (W : E) (t : ℝ), ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
    |∫ ζ, jac (W + t • ζ) u ∂stdGaussian E - jac W u - 1 / 2 * (t ^ 2 * (2 * nn ^ 2 / 3 * ⟪(u : E), W⟫ +
      nn * (2 * nn + 1) / 3 * (‖W‖ ^ 2 - (nn + 1) * ⟪(u : E), W⟫ ^ 2)))| ≤ C * t ^ 2 * (‖W‖ + t) ^ 3 := by
  obtain ⟨A, A0, hA⟩ := taylor_Q (E := E)
  have dir : ∀ p : E, p ∈ {p : E | ‖p‖ = 1} → ∃ u : Dir E, (u : E) = p := fun p hp =>
    ⟨⟨p, by simpa using hp⟩, rfl⟩
  obtain ⟨C, C0, hC⟩ := ray_mean (m := 3) (F := fun z : E × E => Jt z.1 z.2) (Q := fun z => PQ z.1 z.2)
    (cd_Jt contDiff_fst contDiff_snd) (cd_PQ contDiff_fst contDiff_snd) (S := {p : E | ‖p‖ = 1}) (RS := 1)
    (fun p hp => le_of_eq hp) le_rfl A0 (Nat.cast_nonneg (cod E)) zero_le_one (fun p hp w => by
      obtain ⟨u, rfl⟩ := dir p hp
      simp only [Jt_dir]
      rw [abs_of_pos (jac_pos _ _), one_mul]; exact jac_le w u) (fun p hp w => by
      obtain ⟨u, rfl⟩ := dir p hp
      simp only [Jt_dir]
      exact hA w u) R T
  refine ⟨C, C0, fun u W t hW t0 tT => ?_⟩
  have h := hC u (norm_dir u) W t hW t0 tT
  simp only [Jt_dir] at h
  rwa [(mean_SDQ W u t).eq] at h

theorem mean_V (B R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (σ : E) (u : Dir E) (W : E) (t : ℝ), ‖σ‖ ≤ B → ‖W‖ ≤ R →
    0 ≤ t → t ≤ T →
    |∫ ζ, ⟪σ, (KK (W + t • ζ) u : E)⟫ * jac (W + t • ζ) u ∂stdGaussian E - ⟪σ, (KK W u : E)⟫ * jac W u -
      1 / 2 * (t ^ 2 * (-(nn * ⟪σ, (u : E)⟫) - (5 * nn + 3) / 3 *
        (⟪σ, W⟫ - (nn + 1) * ⟪(u : E), W⟫ * ⟪σ, (u : E)⟫)))| ≤ C * t ^ 2 * (‖W‖ + t) ^ 2 := by
  obtain ⟨A, A0, hA⟩ := taylor_V (E := E) B
  have dir : ∀ p : E × E, p ∈ {p : E × E | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ B} → ∃ u : Dir E, (u : E) = p.1 := fun p hp =>
    ⟨⟨p.1, by simpa using hp.1⟩, rfl⟩
  obtain ⟨C, C0, hC⟩ := ray_mean (m := 2) (F := fun z : E × (E × E) => ⟪z.2.2, Ut z.1 z.2.1⟫ * Jt z.1 z.2.1)
    (Q := fun z => PV z.1 z.2.1 z.2.2) (cd_FV contDiff_fst contDiff_snd.fst contDiff_snd.snd)
    (cd_PV contDiff_fst contDiff_snd.fst contDiff_snd.snd) (S := {p : E × E | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ B})
    (RS := max 1 B) (fun p hp => by
      rw [Prod.norm_def]; exact max_le_max hp.1.le hp.2) (by norm_num) A0 (Nat.cast_nonneg (cod E))
    (abs_nonneg B) (fun p hp w => by
      obtain ⟨u, hu⟩ := dir p hp
      simp only [← hu, Jt_dir, Ut_dir]
      rw [abs_mul, abs_of_pos (jac_pos _ _)]
      have h1 : |⟪p.2, (KK w u : E)⟫| ≤ |B| := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_dir, mul_one]; exact hp.2.trans (le_abs_self B)
      exact mul_le_mul h1 (jac_le w u) (jac_pos _ _).le (abs_nonneg _)) (fun p hp w => by
      obtain ⟨u, hu⟩ := dir p hp
      simp only [← hu, Jt_dir, Ut_dir]
      exact hA w u p.2 hp.2) R T
  refine ⟨C, C0, fun σ u W t hσ hW t0 tT => ?_⟩
  have h := hC ((u : E), σ) ⟨norm_dir u, hσ⟩ W t hW t0 tT
  simp only [Jt_dir, Ut_dir] at h
  rwa [(mean_SDV W σ u t).eq] at h

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem finite_bil : FiniteDimensional ℝ (E →L[ℝ] E →L[ℝ] ℝ) := by
  haveI i1 : FiniteDimensional ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  exact ContinuousLinearMap.finiteDimensional

/-- `ray_mean` for two parameters. -/
theorem ray_mean2 {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {F Q : E → A → B → ℝ}
    (hF : ContDiff ℝ 5 fun z : E × (A × B) => F z.1 z.2.1 z.2.2)
    (hQ : ContDiff ℝ 5 fun z : E × (A × B) => Q z.1 z.2.1 z.2.2) {S : A → B → Prop} {RS : ℝ}
    (hS : ∀ a b, S a b → ‖a‖ ≤ RS ∧ ‖b‖ ≤ RS) {m : ℕ} (hm : m ≤ 3) {A' c G : ℝ} (A0 : 0 ≤ A') (c0 : 0 ≤ c)
    (G0 : 0 ≤ G) (h1 : ∀ a b, S a b → ∀ w, |F w a b| ≤ G * exp (c * ‖w‖))
    (h2 : ∀ a b, S a b → ∀ w, |F w a b - Q w a b| ≤ A' * ‖w‖ ^ (m + 2) * exp (c * ‖w‖)) (R T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ a b, S a b → ∀ w t, ‖w‖ ≤ R → 0 ≤ t → t ≤ T →
      |∫ ζ, F (w + t • ζ) a b ∂stdGaussian E - F w a b -
        1 / 2 * ∫ ζ, SD (fun w => Q w a b) w (t • ζ) ∂stdGaussian E| ≤ C * t ^ 2 * (‖w‖ + t) ^ m := by
  obtain ⟨C, C0, hC⟩ := ray_mean hF hQ (S := {p | S p.1 p.2}) (RS := RS)
    (fun p hp => by rw [Prod.norm_def]; exact max_le (hS _ _ hp).1 (hS _ _ hp).2) hm A0 c0 G0
    (fun p hp => h1 _ _ hp) (fun p hp => h2 _ _ hp) R T
  exact ⟨C, C0, fun a b hab => hC (a, b) hab⟩

theorem mean_G (B R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (M : E →L[ℝ] E →L[ℝ] ℝ) (u : Dir E) (W : E) (t : ℝ),
    (∀ a b, M a b = M b a) → ‖M‖ ≤ B → ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
    |∫ ζ, M (KK (W + t • ζ) u : E) (KK (W + t • ζ) u : E) * jac (W + t • ζ) u ∂stdGaussian E -
      M (KK W u : E) (KK W u : E) * jac W u - 1 / 2 * (t ^ 2 * (2 * tr M - 2 * (nn + 1) * M u u))| ≤
      C * t ^ 2 * (‖W‖ + t) ^ 1 := by
  obtain ⟨A, A0, hA⟩ := taylor_G (E := E) B
  haveI := finite_bil (E := E)
  let S : E → (E →L[ℝ] E →L[ℝ] ℝ) → Prop := fun p M => ‖p‖ = 1 ∧ ‖M‖ ≤ B ∧ ∀ a b, M a b = M b a
  have dir : ∀ p M, S p M → ∃ u : Dir E, (u : E) = p := fun p M hp => ⟨⟨p, by simpa using hp.1⟩, rfl⟩
  obtain ⟨C, C0, hC⟩ := ray_mean2 (m := 1)
    (F := fun w u (M : E →L[ℝ] E →L[ℝ] ℝ) => M (Ut w u) (Ut w u) * Jt w u)
    (Q := fun w u M => PG w u M) (cd_FG contDiff_fst contDiff_snd.fst contDiff_snd.snd)
    (cd_PG contDiff_fst contDiff_snd.fst contDiff_snd.snd) (S := S)
    (RS := max 1 B) (fun p M hp => ⟨hp.1.le.trans (le_max_left _ _), hp.2.1.trans (le_max_right _ _)⟩)
    (by norm_num) A0 (Nat.cast_nonneg (cod E))
    (abs_nonneg B) (fun p M hp w => by
      obtain ⟨u, rfl⟩ := dir p M hp
      simp only [Jt_dir, Ut_dir]
      rw [abs_mul, abs_of_pos (jac_pos _ _)]
      have h1 : |M (KK w u : E) (KK w u : E)| ≤ |B| := by
        refine (M.le_opNorm₂ _ _).trans ?_
        rw [norm_dir, mul_one, mul_one]; exact hp.2.1.trans (le_abs_self B)
      exact mul_le_mul h1 (jac_le w u) (jac_pos _ _).le (abs_nonneg _)) (fun p M hp w => by
      obtain ⟨u, rfl⟩ := dir p M hp
      simp only [Jt_dir, Ut_dir]
      exact hA w u M hp.2.2 hp.2.1) R T
  refine ⟨C, C0, fun M u W t hs hM hW t0 tT => ?_⟩
  have h := hC (u : E) M ⟨norm_dir u, hM, hs⟩ W t hW t0 tT
  simp only [Jt_dir, Ut_dir] at h
  rwa [(mean_SDG W M u t).eq] at h

end RTS.AvgKickMean
