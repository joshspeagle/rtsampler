import RTS.HighDim.ExactGradients.LimitMapAllNoise
import RTS.Concentration.LimitMap.LargeRadiusKick

/-!
# A trajectory from a large radius ends at a smaller one (paper: `hyp:L`, `ass:C`)

From a state with `Q ≤ √R/2` and `R ≥ M₀` a trajectory of `K` steps with `ϑ₀ ≤ K h ≤ ϑ₁` lowers `√R` by at least `ϑ₀/8`
(`far`). The direction first turns inward, which takes an orbital time of order `1/ρ`, and from then on every step lowers the
radius by at least `h/4`. The bounds are uniform in the noise as long as `σ² h` stays bounded.
-/

open Real Set Filter Topology

namespace RTS.RadiusFar

open LyapunovStep RadiusStep LargeRadius

variable {h v : ℝ} {z : ℝ × ℝ}

/-- The radius at the midpoint. -/
noncomputable def ra (h : ℝ) (z : ℝ × ℝ) : ℝ := √(rr h z.1 z.2)
/-- The cosine at the midpoint. -/
noncomputable def co (h : ℝ) (z : ℝ × ℝ) : ℝ := pp h z.2 / ra h z

theorem ra_near (h0 : 0 < h) (hz : z.2 ^ 2 ≤ z.1) : ra h z ≤ √z.1 + h / 2 ∧ √z.1 ≤ ra h z + h / 2 := by
  have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz
  have q := abs_le.mp (abs_le_sqrt hz)
  have s := sq_sqrt z0
  have n := sqrt_nonneg z.1
  constructor
  · rw [ra, sqrt_le_left (by positivity)]; unfold rr; nlinarith
  · rcases le_total (√z.1) (h / 2) with g | g
    · linarith [sqrt_nonneg (rr h z.1 z.2), show ra h z = √(rr h z.1 z.2) from rfl]
    · have : √z.1 - h / 2 ≤ ra h z := by
        refine le_sqrt_of_sq_le ?_
        unfold rr; nlinarith
      linarith

theorem spec (hz : z.2 ^ 2 ≤ z.1) (hr : 0 < ra h z) : rr h z.1 z.2 = ra h z ^ 2 ∧ pp h z.2 = ra h z * co h z ∧
    -1 ≤ co h z ∧ co h z ≤ 1 := by
  have r0 := rr_nonneg (h := h) hz
  have e1 : rr h z.1 z.2 = ra h z ^ 2 := (sq_sqrt r0).symm
  have p : pp h z.2 ^ 2 ≤ ra h z ^ 2 := by rw [← e1]; linarith [rr_sub h z.1 z.2]
  have q := abs_le.mp (abs_le_of_sq_le_sq p hr.le)
  refine ⟨e1, by unfold co; field_simp, ?_, ?_⟩
  · rw [co, le_div_iff₀ hr]; linarith [q.1]
  · rw [co, div_le_iff₀ hr]; linarith [q.2]

theorem next (h0 : 0 < h) (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) :
    rr h (FF h v z).1 (FF h v z).2 = rr h z.1 z.2 + 2 * h * ee h (v * h ^ 2) z.1 z.2 + h ^ 2 ∧
      pp h (FF h v z).2 = ee h (v * h ^ 2) z.1 z.2 + h := by
  rw [FF_eq h0 v0 hz]
  simp only [F1, F2, rr, pp]
  constructor <;> ring

/-- One step at a midpoint radius of at least `ρs`. -/
theorem one {ρs : ℝ} (h0 : 0 < h) (v0 : 0 < v) (hρ : 256 ≤ ρs) (hh : h * ρs ≤ 1) (hv : 4 * (v * h) ≤ ρs) (hz : z.2 ^ 2 ≤ z.1)
    (hr : ρs ≤ ra h z) (hr' : ρs ≤ ra h (FF h v z)) :
    (co h z ≤ -(1 / 2) → ra h (FF h v z) ≤ ra h z - h / 4 ∧ co h (FF h v z) ≤ -(1 / 2)) ∧
      (-(1 / 2) ≤ co h z → co h z ≤ 3 / 4 → ra h (FF h v z) ≤ ra h z + h ∧ co h (FF h v z) ≤ co h z - h * ρs / 320) := by
  have ρ0 : 0 < ra h z := by linarith
  have ρ0' : 0 < ra h (FF h v z) := by linarith
  have h1 : h ≤ 1 / 256 := by nlinarith
  have hz' := FF_mem h0 v0.le hz
  obtain ⟨e1, e2, t1, t2⟩ := spec hz ρ0
  obtain ⟨e1', e2', t1', t2'⟩ := spec hz' ρ0'
  obtain ⟨n1, n2⟩ := next h0 v0.le hz
  have γ0 : 0 < v * h / 2 := by positivity
  have es : v * h ^ 2 = 2 * (v * h / 2) * h := by ring
  have c1 : 2 * (v * h / 2) * h ≤ 1 := by nlinarith
  have c2 : 8 * (v * h / 2) ≤ ra h z := by linarith
  generalize ra h (FF h v z) = ρ' at *
  generalize co h (FF h v z) = t' at *
  constructor
  · intro ht
    have I := inward_step (γr := 0) γ0 le_rfl h0 (by linarith) c1 (by norm_num) (by linarith) (by linarith) c2 e1 e2 t1 ht
    rw [← es, show (1 : ℝ) - 0 * h = 1 by ring] at I
    have E := FF_eq h0 v0.le hz
    have a1 : (FF h v z).1 = F1 h (v * h ^ 2) z.1 z.2 := by rw [E]
    have a2 : (FF h v z).2 = F2 h (v * h ^ 2) 1 z.1 z.2 := by rw [E]
    rw [← a1, ← a2, e1', e2'] at I
    have r1 : ρ' ≤ ra h z - h / 4 := le_of_sq_le_sq I.1 (by linarith)
    refine ⟨r1, ?_⟩
    have := I.2
    nlinarith
  · intro ht ht'
    obtain ⟨b, b0, -, K⟩ := turn_kick (γr := 0) γ0 le_rfl h0 (by linarith) c1 (by norm_num) (by linarith) (by linarith) c2 ht t2
    have k := kick_eq (s := v * h ^ 2) ρ0 e1 e2
    rw [← es] at K
    generalize (h * ra h z * a1 (h ^ 2 * ra h z ^ 2 + v * h ^ 2) * (1 - co h z ^ 2) + v * h ^ 2 *
      a2 (h ^ 2 * ra h z ^ 2 + v * h ^ 2) * co h z) / (cosh √(h ^ 2 * ra h z ^ 2 + v * h ^ 2) - h * ra h z *
      a1 (h ^ 2 * ra h z ^ 2 + v * h ^ 2) * co h z) = L at K k
    obtain ⟨w, hw⟩ : ∃ w, w = co h z - L := ⟨_, rfl⟩
    rw [← hw] at k
    have sq := ee_sq h0 v0.le hz
    rw [k, e1] at sq
    have w1 := abs_le.mp (abs_le_of_sq_le_sq sq ρ0.le)
    have w2 : -1 ≤ w := by nlinarith
    have w3 : w ≤ 1 := by nlinarith
    rw [e1', e1, k] at n1
    rw [e2', k] at n2
    have B := between (κ := 1) (γr := 0) (ρ := ra h z) (w := w) (ρ' := ρ') (t' := t') h0 (by linarith) le_rfl (by ring)
        (by norm_num) (by linarith) w2 w3 ρ0'
      (by rw [n1]; ring) (by rw [n2]; ring)
    refine ⟨B.1, ?_⟩
    -- the rate of the turn
    have y0 : 0 < h * ra h z := by positivity
    have y1 : h * ρs ≤ h * ra h z := by gcongr
    have r1 : h * ρs / 40 ≤ h * ra h z / (8 * (2 + 3 * (h * ra h z))) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) y0.le, mul_pos h0 (by linarith : 0 < ρs)]
    have r2 : h * ρs / 160 ≤ L := by
      have := mul_le_mul_of_nonneg_left (by linarith : 1 / 4 ≤ 1 - co h z) (by positivity : 0 ≤ h * ρs / 40)
      have := mul_le_mul_of_nonneg_right r1 (by linarith : 0 ≤ 1 - co h z)
      linarith
    have r3 : 6 / ra h z ≤ ρs / 320 := by
      rw [div_le_div_iff₀ ρ0 (by norm_num)]; nlinarith
    have r4 := mul_le_mul_of_nonneg_right r3 h0.le
    have := B.2.1
    linarith

/-- The statement of `far` for `σ > 0`. -/
theorem far_pos {ϑ₀ ϑ₁ Γ : ℝ} (hϑ : 0 < ϑ₀) (hϑ₁ : 0 ≤ ϑ₁) (hΓ : 0 ≤ Γ) {ρs : ℝ} (hs : ρs = 256 + 4 * Γ + 8000 / ϑ₀)
    (h0 : 0 < h) (hh : h * ρs ≤ 1) (hh' : h ≤ ϑ₀ / 40) (v0 : 0 < v) (hv : v * h ≤ Γ) {K : ℕ} (k0 : ϑ₀ ≤ K * h) (k1 : K * h ≤ ϑ₁)
    (hz : z.2 ^ 2 ≤ z.1) (hM : ρs + ϑ₁ + 1 ≤ √z.1) (hQ : z.2 ≤ √z.1 / 2) :
    √((FF h v)^[K] z).1 ≤ √z.1 - ϑ₀ / 8 := by
  have p1 : 0 < 8000 / ϑ₀ := by positivity
  have ρ1 : 256 ≤ ρs := by linarith
  have h1 : h ≤ 1 / 256 := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = 400 / ρs := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : c * ρs = 400 := by rw [hc]; field_simp
  have c2 : 5 / 4 * c ≤ ϑ₀ / 16 := by
    have : 8000 ≤ ρs * ϑ₀ := by
      have e : 8000 / ϑ₀ * ϑ₀ = 8000 := by field_simp
      nlinarith [mul_pos (by linarith : 0 < 256 + 4 * Γ) hϑ]
    rw [hc, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- all midpoint radii stay above `ρs`
  have big : ∀ j ≤ K, ((FF h v)^[j] z).2 ^ 2 ≤ ((FF h v)^[j] z).1 ∧ ρs ≤ ra h ((FF h v)^[j] z) := fun j hj => by
    obtain ⟨a, -, b⟩ := RadiusStep.iter_mem h0 v0.le hz j
    refine ⟨a, ?_⟩
    have jk : (j : ℝ) * h ≤ K * h := by have : (j : ℝ) ≤ K := by exact_mod_cast hj
                                        gcongr
    have := (ra_near h0 a).2
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = ra h z + 5 / 4 * c + 5 / 4 * h := ⟨_, rfl⟩
  have inv : ∀ j ≤ K, (co h ((FF h v)^[j] z) ≤ -(1 / 2) ∧ ra h ((FF h v)^[j] z) ≤ A - j * (h / 4)) ∨
      (-(1 / 2) < co h ((FF h v)^[j] z) ∧ co h ((FF h v)^[j] z) ≤ 3 / 4 ∧
        ra h ((FF h v)^[j] z) + c * (co h ((FF h v)^[j] z) + 1 / 2) + 5 / 4 * h ≤ A - j * (h / 4)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have b := (big 0 (Nat.zero_le _)).2
      simp only [Function.iterate_zero, id] at b ⊢
      have r0 : 0 < ra h z := by linarith
      have t : co h z ≤ 3 / 4 := by
        rw [co, div_le_iff₀ r0, pp]
        have := (ra_near h0 hz).2
        linarith
      rcases le_or_gt (co h z) (-(1 / 2)) with q | q
      · left; refine ⟨q, ?_⟩; rw [hA]; push_cast; linarith
      · right; refine ⟨q, t, ?_⟩
        rw [hA]; push_cast; nlinarith
    | succ j ih =>
      intro hj
      obtain ⟨m, b⟩ := big j (by omega)
      have b' := (big (j + 1) hj).2
      have i := ih (by omega)
      rw [Function.iterate_succ_apply'] at b' ⊢
      obtain ⟨s1, s2⟩ := one h0 v0 ρ1 hh (by linarith) m b b'
      generalize (FF h v)^[j] z = w at *
      push_cast
      rcases i with ⟨i1, i2⟩ | ⟨i1, i2, i3⟩
      · obtain ⟨a1, a2⟩ := s1 i1
        left; exact ⟨a2, by linarith⟩
      · obtain ⟨a1, a2⟩ := s2 i1.le i2
        have pos : 0 < h * ρs := by positivity
        rcases le_or_gt (co h (FF h v w)) (-(1 / 2)) with q | q
        · left; refine ⟨q, ?_⟩
          nlinarith [mul_pos c0 (by linarith : 0 < co h w + 1 / 2)]
        · right; refine ⟨q, by linarith, ?_⟩
          have := mul_le_mul_of_nonneg_left a2 c0.le
          have e : c * (h * ρs / 320) = 5 / 4 * h := by
            calc c * (h * ρs / 320) = c * ρs * h / 320 := by ring
              _ = _ := by rw [c1]; ring
          linarith
  have fin : ra h ((FF h v)^[K] z) ≤ A - K * (h / 4) := by
    rcases inv K le_rfl with i | i
    · exact i.2
    · have := mul_pos c0 (by linarith [i.1] : 0 < co h ((FF h v)^[K] z) + 1 / 2)
      linarith [i.2.2]
  have a1 := (ra_near h0 (big K le_rfl).1).2
  have a2 := (ra_near h0 hz).1
  linarith

/-- **From a large radius a trajectory comes back**, uniformly in the noise. -/
theorem far {ϑ₀ ϑ₁ Γ : ℝ} (hϑ : 0 < ϑ₀) (hϑ₁ : 0 ≤ ϑ₁) (hΓ : 0 ≤ Γ) : ∃ M₀, 1 ≤ M₀ ∧ ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ (h v : ℝ) (K : ℕ) (z : ℝ × ℝ), 0 < h → h ≤ h₀ → 0 ≤ v → v * h ≤ Γ → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → z.2 ^ 2 ≤ z.1 →
      M₀ ≤ z.1 → z.2 ≤ √z.1 / 2 → √((FF h v)^[K] z).1 ≤ √z.1 - ϑ₀ / 8 := by
  obtain ⟨ρs, hs⟩ : ∃ ρs, ρs = 256 + 4 * (Γ + 1) + 8000 / ϑ₀ := ⟨_, rfl⟩
  have p1 : 0 < 8000 / ϑ₀ := by positivity
  have ρ1 : 256 ≤ ρs := by linarith
  refine ⟨(ρs + ϑ₁ + 1) ^ 2, by nlinarith, min (1 / ρs) (ϑ₀ / 40), by positivity,
    (min_le_left _ _).trans (by rw [div_le_one (by linarith)]; linarith), fun h v K z h0 hh v0 hv k0 k1 hz hM hQ => ?_⟩
  have hh1 : h * ρs ≤ 1 := by
    have := hh.trans (min_le_left _ _); rwa [le_div_iff₀ (by linarith)] at this
  have hh2 : h ≤ ϑ₀ / 40 := hh.trans (min_le_right _ _)
  have M1 : ρs + ϑ₁ + 1 ≤ √z.1 := le_sqrt_of_sq_le hM
  have pos : ∀ v, 0 < v → v * h ≤ Γ + 1 → √((FF h v)^[K] z).1 ≤ √z.1 - ϑ₀ / 8 := fun v v0 hv =>
    far_pos hϑ hϑ₁ (by linarith) hs h0 hh1 hh2 v0 hv k0 k1 hz M1 hQ
  rcases v0.eq_or_lt with rfl | v0
  · have c : Tendsto (fun v => √((FF h v)^[K] z).1) (𝓝[>] 0) (𝓝 √((FF h 0)^[K] z).1) :=
      ((continuous_sqrt.comp continuous_fst).tendsto _).comp (iter_limit h0 hz K)
    refine le_of_tendsto c ?_
    have h1 : h ≤ 1 := by nlinarith
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with v hv
    exact pos v hv.1 (by nlinarith [hv.1, hv.2])
  · exact pos v v0 (by linarith)

end RTS.RadiusFar
