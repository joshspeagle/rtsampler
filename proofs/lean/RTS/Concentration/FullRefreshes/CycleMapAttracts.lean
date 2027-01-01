import RTS.Concentration.FullRefreshes.CycleLocalContraction
import RTS.Concentration.Coordinates.ObservableConcentration

/-!
# The refreshed limit map is attracting (paper: `ass:C`(ii) with full refreshes)

`cyc h σ K (R, Q) = ((F_h^K (R, 0))₁, 0)` is the limit map of one trajectory of `K` steps between full refreshes. The number of
steps may change from cycle to cycle within a finite set with `ϑ₀ ≤ K h ≤ ϑ₁`. For `h ≤ h₀(γₙ, ϑ₀, ϑ₁)` every sequence of such
cycles halves the distance to `(R_σ, 0)` after a number of cycles that is uniform on bounded sets.
-/

open Real

namespace RTS.CoordCycleMap

open LyapunovStep Attraction AdaptedDistance CoordCycleLarge CoordCycleLyap CoordRate
open NoisyStep (Fl)
open LimitMap (Fl_m)

/-- One refreshed cycle of the limit map. -/
noncomputable def cyc (h σ : ℝ) (K : ℕ) (z : ℝ × ℝ) : ℝ × ℝ := (((Fl h σ 0)^[K] (z.1, 0)).1, 0)

variable {h σ : ℝ}

theorem mem_zero {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) : ((z.1, (0 : ℝ)) : ℝ × ℝ).2 ^ 2 ≤ ((z.1, (0 : ℝ)) : ℝ × ℝ).1 := by
  have := (sq_nonneg z.2).trans hz
  simpa using this

theorem cyc_grow (h0 : 0 < h) (hσ : 0 < σ) (K : ℕ) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    (cyc h σ K z).2 ^ 2 ≤ (cyc h σ K z).1 ∧ √(cyc h σ K z).1 ≤ √z.1 + K * h := by
  obtain ⟨a, b⟩ := iter_mem h0 hσ (le_refl (0 : ℝ)) (mem_zero hz) K
  refine ⟨?_, b⟩
  have := (sq_nonneg _).trans a
  simpa [cyc] using this

theorem measurable_cyc (K : ℕ) : Measurable (cyc h σ K) :=
  (measurable_fst.comp ((ConcentrationRate.measurable_Fl.iterate K).comp
    (measurable_fst.prodMk measurable_const))).prodMk measurable_const

theorem dist_zero (z w : ℝ × ℝ) : dist ((z.1, (0 : ℝ)) : ℝ × ℝ) (w.1, 0) ≤ dist z w := by
  rw [Prod.dist_eq, Prod.dist_eq]; simp

theorem cyc_lip (h0 : 0 < h) (hσ : 0 < σ) (K : ℕ) (M : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ z ∈ XM M, ∀ w ∈ XM M, dist (cyc h σ K z) (cyc h σ K w) ≤ L * dist z w := by
  obtain ⟨L, hL⟩ := iter_lip h0 hσ (le_refl (0 : ℝ)) K M
  refine ⟨L, L.2, fun z hz w hw => ?_⟩
  have := hL.dist_le_mul (z.1, 0) ⟨mem_zero hz.1, hz.2⟩ (w.1, 0) ⟨mem_zero hw.1, hw.2⟩
  refine (dist_zero ((Fl h σ 0)^[K] (z.1, 0)) ((Fl h σ 0)^[K] (w.1, 0))).trans (this.trans ?_)
  exact mul_le_mul_of_nonneg_left (dist_zero z w) L.2

section controlled
variable {A : Type} [Fintype A] [Nonempty A]

theorem grow (h0 : 0 < h) (hσ : 0 < σ) {k : A → ℕ} {b : ℝ} (hk : ∀ i, k i * h ≤ b) : Grow (fun i => cyc h σ (k i)) b :=
  fun i _ hz => ⟨(cyc_grow h0 hσ (k i) hz).1, (cyc_grow h0 hσ (k i) hz).2.trans (by linarith [hk i])⟩

theorem lip (h0 : 0 < h) (hσ : 0 < σ) (k : A → ℕ) : Lip fun i => cyc h σ (k i) := by
  intro M
  choose L L0 hL using fun i => cyc_lip h0 hσ (k i) M
  refine ⟨∑ i, L i, Finset.sum_nonneg fun i _ => L0 i, fun i z hz w hw => (hL i z hz w hw).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := L) (fun i _ => L0 i) (Finset.mem_univ i)) dist_nonneg

/-- Reaching a set at a rate, uniformly in the controls. -/
theorem reach {F : A → ℝ × ℝ → ℝ × ℝ} {c : ℝ × ℝ} {S T : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ} {δ x : ℝ} (δ0 : 0 < δ) {m₀ : ℕ}
    (hT : ∀ z ∈ T, ∀ m, m₀ ≤ m → W F c m z ≤ x) (hS : ∀ z ∈ S, z ∉ T → ∀ a, F a z ∈ S ∧ ψ (F a z) ≤ ψ z - δ)
    (pos : ∀ z ∈ S, 0 ≤ ψ z) (n : ℕ) : ∀ z ∈ S, ψ z ≤ n * δ → ∀ m, m₀ + n ≤ m → W F c m z ≤ x := by
  induction n with
  | zero =>
    intro z hz hψ m hm
    by_cases t : z ∈ T
    · exact hT z t m hm
    · obtain ⟨a1, a2⟩ := hS z hz t (Classical.arbitrary A)
      have := pos _ a1
      simp only [Nat.cast_zero, zero_mul] at hψ
      linarith
  | succ n ih =>
    intro z hz hψ m hm
    by_cases t : z ∈ T
    · exact hT z t m (by omega)
    · obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      refine W_le fun a => ?_
      obtain ⟨a1, a2⟩ := hS z hz t a
      refine ih _ a1 ?_ m (by omega)
      push_cast at hψ; linarith

theorem pos_iter (h0 : 0 < h) (hσ : 0 < σ) {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : 0 < mz ((Fl h σ 0)^[j + 1] (R, 0)) := by
  have hs : 0 < σ ^ 2 * h ^ 2 := by positivity
  have st : ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → (z.2 ^ 2 < z.1 ∨ pp h z.2 ≠ 0) → 0 < mz (Fl h σ 0 z) := fun z hz hp => by
    have := LimitMap.ee_sq_lt h0 hs hz hp
    have := Fl_m (h := h) (σ := σ) le_rfl z
    simp only [mz]; linarith
  induction j with
  | zero => exact st (R, 0) (by simpa using hR) (.inr (by simp only [pp]; positivity))
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have : ((Fl h σ 0)^[j + 1] (R, 0)).2 ^ 2 < ((Fl h σ 0)^[j + 1] (R, 0)).1 := by simp only [mz] at ih; linarith
    exact st _ this.le (.inl this)

/-- For fixed `h` the refreshed endpoints of all cycles from a bounded set have bounded `𝓗`. -/
theorem floor (h0 : 0 < h) (hσ : 0 < σ) {k : A → ℕ} (hk : ∀ i, k i ≠ 0) (M : ℝ) :
    ∃ B, ∀ R, 0 ≤ R → R ≤ M → ∀ i, 0 < ((Fl h σ 0)^[k i] (R, 0)).1 ∧ HH ((Fl h σ 0)^[k i] (R, 0)).1 0 ≤ B := by
  have ps : ∀ i R, 0 ≤ R → 0 < ((Fl h σ 0)^[k i] (R, 0)).1 := fun i R hR => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (hk i)
    have := pos_iter h0 hσ hR j
    rw [hj]; simp only [mz] at this; nlinarith [sq_nonneg ((Fl h σ 0)^[j + 1] (R, 0)).2]
  have ex : ∀ i, ∃ B, ∀ R, 0 ≤ R → R ≤ M → HH ((Fl h σ 0)^[k i] (R, 0)).1 0 ≤ B := fun i => by
    obtain ⟨L, hL⟩ := iter_lip h0 hσ (le_refl (0 : ℝ)) (k i) M
    have c1 : ContinuousOn (fun R : ℝ => ((Fl h σ 0)^[k i] (R, 0)).1) (Set.Icc 0 M) := by
      refine continuous_fst.comp_continuousOn (hL.continuousOn.comp (f := fun R : ℝ => ((R, 0) : ℝ × ℝ)) (by fun_prop) ?_)
      intro R hR
      exact ⟨by simpa using hR.1, hR.2⟩
    have c2 : ContinuousOn (fun R : ℝ => HH ((Fl h σ 0)^[k i] (R, 0)).1 0) (Set.Icc 0 M) := by
      unfold HH
      refine c1.sub (ContinuousOn.log (by simpa using c1) fun R hR => ?_)
      have := ps i R hR.1
      norm_num; exact this.ne'
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image c2
    exact ⟨B, fun R h1 h2 => hB ⟨R, ⟨h1, h2⟩, rfl⟩⟩
  choose B hB using ex
  refine ⟨∑ i, |B i|, fun R h1 h2 i => ⟨ps i R h1, (hB i R h1 h2).trans ((le_abs_self _).trans ?_)⟩⟩
  exact Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

end controlled

set_option maxHeartbeats 800000 in
/-- **The refreshed limit map is attracting**, uniformly over all sequences of cycle lengths in a finite set. -/
theorem halving {γn : ℝ} (hγ : 0 < γn) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : ∃ h0, 0 < h0 ∧ h0 ≤ 1 ∧ ∃ C, 0 ≤ C ∧
    ∀ h σ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn →
      ∃ Rs, 0 < Rs ∧ |Rs - 1| ≤ C * h ∧ Fl h σ 0 (Rs, 0) = (Rs, 0) ∧
        ∀ (A : Type) [Fintype A] [Nonempty A] (k : A → ℕ), (∀ i, a ≤ k i * h) → (∀ i, k i * h ≤ b) →
          ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M, W (fun i => cyc h σ (k i)) (Rs, 0) n z ≤ 2⁻¹ * dist z (Rs, 0) := by
  obtain ⟨u1, u10, C, C0, H1⟩ := AdaptedDistance.halving hγ (le_refl (0 : ℝ))
  obtain ⟨r, r0, u2, u20, q, q0, q1, H2⟩ := CoordCycleLocal.contract hγ C0 ha
  obtain ⟨ρ5, hρ5⟩ : ∃ ρ5, ρ5 = 256 + 8 * γn + b + 1 := ⟨_, rfl⟩
  obtain ⟨u3, u30, u31, c, c0, C3, C30, H3⟩ := cycle_drop hγ ρ5 ha hb
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min 1 ((r / 2) ^ 2) := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  obtain ⟨δ1, hδ1⟩ : ∃ δ1, δ1 = min a 2 ^ 2 / 16 := ⟨_, rfl⟩
  have δ10 : 0 < δ1 := by rw [hδ1]; positivity
  refine ⟨min (min (min u1 u2) (min u3 (1 / 384))) (min (min (1 / (2 * γn)) δ1) (min (r / (2 * (C + 1)))
    (c * τ / (2 * (C3 + 1))))),
    by positivity, (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans u31)), C, C0,
    fun h σ hh hh0 hσ hσγ => ?_⟩
  have v1 : h ≤ u1 := hh0.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have v2 : h ≤ u2 := hh0.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have v3 : h ≤ u3 := hh0.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have v4 : h ≤ 1 / 384 := hh0.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have v5 : 2 * γn * h ≤ 1 := by
    have := hh0.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have v6 : h ≤ δ1 := hh0.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have v7 : C * h ≤ r / 2 := by
    have := hh0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have v8 : C3 * h ≤ c * τ / 2 := by
    have := hh0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  obtain ⟨Rs, Rs0, Rs1, fix, -⟩ := H1 h σ 0 hh v1 hσ hσγ le_rfl (.of_eq (by simp))
  have eF : F γn 0 h = Fl h σ 0 := by
    funext z
    have : σ ^ 2 * h ^ 2 = 2 * γn * h := by rw [← hσγ]; ring
    simp only [Attraction.F, Fl, this]; norm_num
  refine ⟨Rs, Rs0, Rs1, fix, fun A _ _ k hka hkb M => ?_⟩
  have k0 : ∀ i, k i ≠ 0 := fun i hi => by have := hka i; rw [hi] at this; simp at this; linarith
  obtain ⟨P, hP⟩ : ∃ P, P = max ρ5 (√M + b + 1) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact le_max_of_le_right (by positivity)
  obtain ⟨B, hB⟩ := floor hh hσ k0 (max M (P ^ 2))
  have fst_rad : ∀ R, 0 ≤ R → rad h (R, 0) ≤ P → R ≤ P ^ 2 := fun R hR hr => by
    have := (sqrt_le_left P0).mp hr
    simp only [rr] at this; nlinarith [sq_nonneg h]
  have ep : ∀ R, 0 < R → ∀ i, rad h (((Fl h σ 0)^[k i] (R, 0)).1, 0) ≤ max ρ5 (rad h (R, 0) - δ1) := fun R hR i => by
    have := endpoint hγ hh v5 v4 hR ha (hka i) (hkb i)
    rw [eF] at this
    refine this.trans (max_le_max (by rw [hρ5]; linarith) ?_)
    rw [hδ1] at v6 ⊢; linarith
  let G : A → ℝ × ℝ → ℝ × ℝ := fun i => cyc h σ (k i)
  -- the neighbourhood
  let U : Set (ℝ × ℝ) := {z | z.2 = 0 ∧ |z.1 - Rs| ≤ r}
  have near : ∀ m, ∀ z ∈ U, W G (Rs, 0) m z ≤ q ^ m * |z.1 - Rs| := by
    intro m
    induction m with
    | zero =>
      rintro z ⟨z1, z2⟩
      simp only [W, pow_zero, one_mul]
      rw [Prod.dist_eq, z1, dist_self, dist_eq]
      exact max_le le_rfl (abs_nonneg _)
    | succ m ih =>
      rintro z ⟨z1, z2⟩
      refine W_le fun i => ?_
      have con := H2 h Rs z.1 (k i) hh v2 Rs1 (by rw [eF]; exact fix) z2 (hka i)
      rw [eF] at con
      have mem : G i z ∈ U := ⟨rfl, con.trans (by nlinarith [abs_nonneg (z.1 - Rs)])⟩
      refine (ih _ mem).trans ?_
      calc _ ≤ q ^ m * (q * |z.1 - Rs|) := mul_le_mul_of_nonneg_left con (by positivity)
        _ = _ := by ring
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ m, m₀ ≤ m → q ^ m ≤ 2⁻¹ := by
    obtain ⟨m₀, h⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 2⁻¹) q1
    exact ⟨m₀, fun m hm => (pow_le_pow_of_le_one q0 q1.le hm).trans h.le⟩
  have hU : ∀ z ∈ U, ∀ m, m₀ ≤ m → W G (Rs, 0) m z ≤ r / 2 := fun z hz m hm => by
    refine (near m z hz).trans ?_
    calc _ ≤ 2⁻¹ * r := mul_le_mul (hm₀ m hm) hz.2 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  -- bounded region
  let S2 : Set (ℝ × ℝ) := {z | z.2 = 0 ∧ 0 < z.1 ∧ rad h (z.1, 0) ≤ ρ5 ∧ HH z.1 0 ≤ B}
  have hS2 : ∀ z ∈ S2, z ∉ U → ∀ i, G i z ∈ S2 ∧ HH (G i z).1 0 - 1 ≤ HH z.1 0 - 1 - c * τ / 2 := by
    rintro z ⟨z1, z2, z3, z4⟩ hzU i
    have hP' : rad h (z.1, 0) ≤ P := by rw [hP]; exact le_max_of_le_left z3
    obtain ⟨b1, b2⟩ := hB z.1 z2.le ((fst_rad z.1 z2.le hP').trans (le_max_right _ _)) i
    refine ⟨⟨rfl, b1, ?_, b2⟩, ?_⟩
    · refine (ep z.1 z2 i).trans (max_le le_rfl ?_); linarith
    · have far : r < |z.1 - Rs| := by
        by_contra hc
        exact hzU ⟨z1, not_lt.mp hc⟩
      have d := H3 h z.1 (k i) hh v3 z2 z3 (hka i) (hkb i)
      rw [eF] at d
      have m1 : τ ≤ mn z.1 0 := by
        rw [hτ, mn]
        refine min_le_min_left _ ?_
        have t := abs_sub_le z.1 1 Rs
        rw [abs_sub_comm 1 Rs] at t
        have : r / 2 ≤ |z.1 - 1| := by linarith
        have := pow_le_pow_left₀ (by positivity) this 2
        rw [sq_abs] at this; linarith
      have m2 := mul_le_mul_of_nonneg_left m1 c0.le
      show HH ((Fl h σ 0)^[k i] (z.1, 0)).1 0 - 1 ≤ _
      linarith
  have HH1 : ∀ R, 0 < R → 0 ≤ HH R 0 - 1 := fun R hR => by
    have := log_le_sub_one_of_pos hR
    unfold HH; norm_num; linarith
  obtain ⟨n2, hn2⟩ := exists_nat_ge ((B - 1) / (c * τ / 2))
  rw [div_le_iff₀ (by positivity)] at hn2
  have R2 : ∀ z ∈ S2, ∀ m, m₀ + n2 ≤ m → W G (Rs, 0) m z ≤ r / 2 := fun z hz =>
    reach (S := S2) (T := U) (ψ := fun z => HH z.1 0 - 1) (δ := c * τ / 2) (by positivity) hU hS2
      (fun z hz => HH1 _ hz.2.1) n2 z hz
      (by have := hz.2.2.2; beta_reduce; linarith)
  -- large radius
  let S1 : Set (ℝ × ℝ) := {z | z.2 = 0 ∧ 0 < z.1 ∧ rad h (z.1, 0) ≤ P ∧ HH z.1 0 ≤ B}
  have hS1 : ∀ z ∈ S1, z ∉ S2 → ∀ i, G i z ∈ S1 ∧ rad h ((G i z).1, 0) ≤ rad h (z.1, 0) - δ1 ∨ G i z ∈ S2 := by
    rintro z ⟨z1, z2, z3, z4⟩ hzU i
    obtain ⟨b1, b2⟩ := hB z.1 z2.le ((fst_rad z.1 z2.le z3).trans (le_max_right _ _)) i
    rcases le_max_iff.mp (ep z.1 z2 i) with e | e
    · right; exact ⟨rfl, b1, e, b2⟩
    · left; exact ⟨⟨rfl, b1, by show rad h (((Fl h σ 0)^[k i] (z.1, 0)).1, 0) ≤ P; linarith, b2⟩, e⟩
  obtain ⟨n1, hn1⟩ := exists_nat_ge (P / δ1)
  rw [div_le_iff₀ δ10] at hn1
  have R1 : ∀ n : ℕ, ∀ z ∈ S1, rad h (z.1, 0) ≤ n * δ1 → ∀ m, m₀ + n2 + n ≤ m → W G (Rs, 0) m z ≤ r / 2 := by
    intro n
    induction n with
    | zero =>
      intro z hz hr m hm
      simp only [Nat.cast_zero, zero_mul] at hr
      have : 0 ≤ rad h (z.1, 0) := sqrt_nonneg _
      refine R2 z ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩ m hm
      rw [hρ5]; linarith
    | succ n ih =>
      intro z hz hr m hm
      by_cases t : z ∈ S2
      · exact R2 z t m (by omega)
      · obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        refine W_le fun i => ?_
        rcases hS1 z hz t i with ⟨e1, e2⟩ | e
        · refine ih _ e1 ?_ m (by omega)
          push_cast at hr; linarith
        · exact R2 _ e m (by omega)
  refine ⟨m₀ + n2 + n1 + 1, by omega, fun z hz => ?_⟩
  have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz.1
  have dz : |z.1 - Rs| ≤ dist z (Rs, 0) := by rw [Prod.dist_eq, dist_eq]; exact le_max_left _ _
  refine W_le fun i => ?_
  by_cases c1 : |z.1 - Rs| ≤ r
  · have con := H2 h Rs z.1 (k i) hh v2 Rs1 (by rw [eF]; exact fix) c1 (hka i)
    rw [eF] at con
    have con' : |((Fl h σ 0)^[k i] (z.1, 0)).1 - Rs| ≤ |z.1 - Rs| := con.trans (by nlinarith [abs_nonneg (z.1 - Rs)])
    refine (near _ (cyc h σ (k i) z) ⟨rfl, con'.trans c1⟩).trans ?_
    exact mul_le_mul (hm₀ _ (by omega)) (con'.trans dz) (abs_nonneg _) (by norm_num)
  · push Not at c1
    obtain ⟨b1, b2⟩ := hB z.1 z0 (hz.2.trans (le_max_left _ _)) i
    have g1 := (cyc_grow hh hσ (k i) hz.1).2
    have rP : rad h ((cyc h σ (k i) z).1, 0) ≤ P := by
      have h1 : √(cyc h σ (k i) z).1 ≤ √M + b := g1.trans (add_le_add (sqrt_le_sqrt hz.2) (hkb i))
      rw [hP]
      refine le_max_of_le_right ?_
      rw [rad, sqrt_le_left (by positivity)]
      have h2 := (sqrt_le_left (by positivity)).mp h1
      have h3 : h ≤ 1 := v3.trans u31
      have : 0 ≤ √M + b := by positivity
      simp only [rr]; nlinarith
    have : W G (Rs, 0) (m₀ + n2 + n1) (cyc h σ (k i) z) ≤ r / 2 :=
      R1 n1 (cyc h σ (k i) z) ⟨rfl, b1, rP, b2⟩ (rP.trans hn1) _ le_rfl
    refine this.trans ?_
    linarith

end RTS.CoordCycleMap
