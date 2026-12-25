import RTS.Concentration.GeneralCovariance.CovLocalPowers
import RTS.Concentration.FixedStep.OrbitRadiusExpansion

/-!
# One step near the fixed point with the printed weight and rate
(paper on constant-speed samplers, online appendix, `lem:s-fixed-point`)

`q(a, b) = a²/2 + b² + θ a b` with the weight `θ = γ_n / (2 + γ²/2)` of the cross term, where `γ = γ_n + Γ`. `StepULocal.local_powK` has the same inequality for forms
that also contain the age of a trajectory, and it needs a smaller `θ` for that. Without the ages the printed `θ` is small enough.

* `limit_map`: the fixed point `(Rs h, 0)`, its series, and `q(F_h(z) - z*) ≤ (1 - θ h/16) q(z - z*)` near `(1, 0)`.
* `fixed_point`: the noisy step, `E q(z₁ - z*)^k ≤ (1 - θ h/32) q(z - z*)^k + C h/D^k` for all `k ≥ 1`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.FixedPointRate

open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarQuad DstarLocal
open StepUNoise StepUObs StepUQuad CoordDrift

/-- The weight of the cross term, `θ = γ_n / (2 + γ²/2)` with `γ = γ_n + Γ`. -/
noncomputable def weight (γn Γ : ℝ) : ℝ := γn / (2 + (γn + Γ) ^ 2 / 2)

theorem weight_ok {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) :
    0 < weight γn Γ ∧ weight γn Γ ≤ 1 / 2 ∧ weight γn Γ * (2 + (γn + Γ) ^ 2 / 2) ≤ γn := by
  have p : 0 < 2 + (γn + Γ) ^ 2 / 2 := by positivity
  refine ⟨by unfold weight; positivity, ?_, by unfold weight; rw [div_mul_cancel₀ _ p.ne']⟩
  unfold weight
  rw [div_le_iff₀ p]
  nlinarith [sq_nonneg (γn - 2), mul_nonneg hγ.le hΓ, sq_nonneg Γ]

theorem half (θ a b : ℝ) : qp (1 / 2) θ a b = qf θ a b := by rw [qp_eq]; ring

/-- `q ≤ 2 (a² + b²)`, so a decrease by `h θ/4 (a² + b²)` is one by the factor `1 - θ h/16`. -/
theorem fall {θ h u v x y : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (h0 : 0 < h)
    (h1 : qf θ x y ≤ qf θ u v - h * (θ / 4) * (u ^ 2 + v ^ 2)) : qf θ x y ≤ (1 - θ / 16 * h) * qf θ u v := by
  have a := qp_le θ0.le θ1 (by norm_num : (1 / 2 : ℝ) ≤ 1) u v
  rw [half] at a
  have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ θ / 16 * h)
  have c : 0 ≤ h * θ * (u ^ 2 + v ^ 2) := by positivity
  rw [sub_mul, one_mul]
  linarith

/-- **The step without noise near its fixed point.** The number `Rs h` does not depend on the refresh. -/
theorem limit_map {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (r h₁ C : ℝ) (Rs : ℝ → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ 0 ≤ C ∧
    C * h₁ ≤ r ∧ ∀ h, 0 < h → h ≤ h₁ → |Rs h - 1| ≤ C * h ∧ |Rs h - (1 + γn * h / 6)| ≤ C * h ^ 2 ∧ ∀ σ T, σ ^ 2 * h = 2 * γn →
      Fl h σ T (Rs h, 0) = (Rs h, 0) ∧ (0 ≤ T → 1 - Γ * h ≤ 1 / √(1 + T) → ∀ z : ℝ × ℝ, |z.1 - 1| ≤ r → |z.2| ≤ r →
        qf (weight γn Γ) ((Fl h σ T z).1 - Rs h) (Fl h σ T z).2 ≤
          (1 - weight γn Γ / 16 * h) * qf (weight γn Γ) (z.1 - Rs h) z.2) := by
  obtain ⟨θ0, θ1, θ2⟩ := weight_ok hγ hΓ
  obtain ⟨r, h₁, C₁, Rs, r0, r1, h10, h11, C10, Cr, H⟩ := local_map hγ hΓ θ0 θ1 θ2
  obtain ⟨h₂, h20, C₂, C20, ser⟩ := NfxRadius.series hγ.le
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + C₂ := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨h₃, hh3⟩ : ∃ h₃, h₃ = min (min h₁ h₂) (min (r / (C + 1)) (1 / (4 * (C + 1)))) := ⟨_, rfl⟩
  have h30 : 0 < h₃ := by rw [hh3]; positivity
  have k1 : h₃ ≤ h₁ := by rw [hh3]; exact (min_le_left _ _).trans (min_le_left _ _)
  have k2 : h₃ ≤ h₂ := by rw [hh3]; exact (min_le_left _ _).trans (min_le_right _ _)
  have k3 : C * h₃ ≤ r := by
    have : h₃ ≤ r / (C + 1) := by rw [hh3]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have k4 : C * h₃ ≤ 1 / 4 := by
    have : h₃ ≤ 1 / (4 * (C + 1)) := by rw [hh3]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  refine ⟨r, h₃, C, Rs, r0, r1, h30, k1.trans h11, C0, k3, fun h h0 hh => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := H h h0 (hh.trans k1)
  have b1 : |Rs h - 1| ≤ C * h := a1.trans (mul_le_mul_of_nonneg_right (by linarith) h0.le)
  have b2 : C * h ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hh C0).trans k4
  have S := (ser h (Rs h) h0 (hh.trans k2) (b1.trans b2) a2).1
  refine ⟨b1, S.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)), fun σ T hs => ?_⟩
  have e : σ ^ 2 * h ^ 2 = 2 * γn * h := by rw [← hs]; ring
  refine ⟨by simp only [Fl, e, a2, a3], fun T0 hT z hR hQ => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - 1 / √(1 + T)) / h := ⟨_, rfl⟩
  have s1 : 1 / √(1 + T) ≤ 1 := by
    rw [div_le_one (sqrt_pos.mpr (by linarith))]; exact one_le_sqrt.mpr (by linarith)
  have g0 : 0 ≤ g := by rw [hg]; exact div_nonneg (by linarith) h0.le
  have g1 : g ≤ Γ := by rw [hg, div_le_iff₀ h0]; linarith
  have eg : 1 / √(1 + T) = 1 - g * h := by rw [hg, div_mul_cancel₀ _ h0.ne']; ring
  have F := fall θ0 θ1 h0 (a4 g z.1 z.2 g0 g1 hR hQ).1
  simpa only [Fl, e, eg] using F

set_option maxHeartbeats 1000000 in
/-- **One noisy step near the fixed point**, for all powers of the form with the printed weight `θ`. The rate is `θ/32`. The fixed point, the radius `r` of the
neighbourhood and the largest step depend neither on the noise matrix `K` nor on the power. -/
theorem fixed_point {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (r h₁ C : ℝ) (Rs : ℝ → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧
    weight γn Γ / 32 * h₁ ≤ 1 ∧ 0 ≤ C ∧ C * h₁ ≤ r ∧
    (∀ h, 0 < h → h ≤ h₁ → |Rs h - 1| ≤ C * h ∧ |Rs h - (1 + γn * h / 6)| ≤ C * h ^ 2 ∧
      ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    ∀ (c' : ℝ) (k : ℕ), ∃ Ck, 0 ≤ Ck ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ s : E × Dir E, |(obs s).1 - 1| ≤ r → |(obs s).2| ≤ r →
      ∫ ω, qf (weight γn Γ) ((obs (stepK h σ d κ ν K (s, ω))).1 - Rs h) (obs (stepK h σ d κ ν K (s, ω))).2 ^ (k + 1) ∂NL E ≤
        (1 - weight γn Γ / 32 * h) * qf (weight γn Γ) ((obs s).1 - Rs h) (obs s).2 ^ (k + 1) +
          Ck * (h / (d ^ 2) ^ (k + 1)) := by
  obtain ⟨θ0, θ1, -⟩ := weight_ok hγ hΓ
  obtain ⟨r, h₁, C, Rs, r0, r1, h10, h11, C0, Cr, H⟩ := limit_map hγ hΓ
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = weight γn Γ := ⟨_, rfl⟩
  rw [← hθ] at θ0 θ1 ⊢
  simp only [← hθ] at H
  obtain ⟨c, hc⟩ : ∃ c, c = θ / 16 := ⟨_, rfl⟩
  rw [show θ / 32 = c / 2 by rw [hc]; ring]
  have c0 : 0 < c := by rw [hc]; positivity
  have ch : c * h₁ ≤ 1 := by rw [hc]; nlinarith
  obtain ⟨h₂, h20, h21, N'⟩ := near_obsK hγ hΓ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨r', hr'⟩ : ∃ r', r' = min r (1 / 7) := ⟨_, rfl⟩
  have r'0 : 0 < r' := by rw [hr']; positivity
  have r'r : r' ≤ r := by rw [hr']; exact min_le_left _ _
  have r'7 : r' ≤ 1 / 7 := by rw [hr']; exact min_le_right _ _
  obtain ⟨h₃, hh3⟩ : ∃ h₃, h₃ = min (min h₁ h₂) (r' / (C + 1)) := ⟨_, rfl⟩
  have h30 : 0 < h₃ := by rw [hh3]; positivity
  have h31 : h₃ ≤ h₁ := by rw [hh3]; exact (min_le_left _ _).trans (min_le_left _ _)
  have h32 : h₃ ≤ h₂ := by rw [hh3]; exact (min_le_left _ _).trans (min_le_right _ _)
  have h33 : C * h₃ ≤ r' := by
    have : h₃ ≤ r' / (C + 1) := by rw [hh3]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  refine ⟨r', h₃, C, Rs, r'0, r'r.trans r1, h30, h31.trans h11, by nlinarith [mul_le_mul_of_nonneg_left h31 c0.le], C0, h33,
    fun h h0 hh => ?_, fun c' k => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := H h h0 (hh.trans h31)
    exact ⟨a1, a2, fun σ T hs => (a3 σ T hs).1⟩
  obtain ⟨M, M', N⟩ := N' c'
  obtain ⟨B, B0, HB⟩ := near_qp θ0.le θ1 (Kc 1 M) M' k
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = c / (2 * (B + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δB : B * δ ≤ c / 2 := by
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨B * (1 / δ ^ k + 1), by positivity, fun E _ _ _ _ _ K h σ d κ ν P NK hh s hR hQ => ?_⟩
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans h31).trans h11
  have d16 := P.d16
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  obtain ⟨a1, -, a3⟩ := H h h0 (hh.trans h31)
  have ct := (a3 σ (ν ^ 2 * d ^ 2) P.hs).2 (by positivity) P.href (obs s) (hR.trans r'r) (hQ.trans r'r)
  rw [← hc] at ct
  have hC : |Rs h - 1| ≤ r' := a1.trans ((mul_le_mul_of_nonneg_left hh C0).trans h33)
  have hmid : ‖mid h s.1 s.2‖ ≤ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [norm_mid_sq, rr]
    have b1 := abs_le.mp hR
    have b2 := abs_le.mp hQ
    have : h * (obs s).2 ≤ 1 * (1 / 7) := by
      calc h * (obs s).2 ≤ h * r' := mul_le_mul_of_nonneg_left b2.2 h0.le
        _ ≤ 1 * (1 / 7) := mul_le_mul h1 r'7 r'0.le zero_le_one
    change (obs s).1 + h * (obs s).2 + h ^ 2 / 4 ≤ 2 ^ 2
    nlinarith
  obtain ⟨N1, N2⟩ := N E K h σ d κ ν P NK (hh.trans h32) s hmid
  have N1' := Near.affine N1 (-Rs h) (c := 1) (C := 1) (by simp)
  have ef : (fun ω => -Rs h + 1 * (obs (stepK h σ d κ ν K (s, ω))).1) = fun ω =>
      (obs (stepK h σ d κ ν K (s, ω))).1 - Rs h := by
    funext ω; ring
  have ec : -Rs h + 1 * (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 = (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 - Rs h := by ring
  rw [ef, ec] at N1'
  simp only [← half] at ct ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = qp (1 / 2) θ ((obs s).1 - Rs h) (obs s).2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 - Rs h := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 := ⟨_, rfl⟩
  rw [← hx] at N1' ct
  rw [← hy] at N2 ct
  rw [← hq] at ct ⊢
  have pb : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have q0 : 0 ≤ q := by rw [hq]; exact qp_nonneg θ0.le θ1 le_rfl _ _
  have A0 := qp_nonneg θ0.le θ1 le_rfl x y
  have ch0 : 0 ≤ c * h := by positivity
  have ch1 : c * h ≤ 1 := (mul_le_mul_of_nonneg_left (hh.trans h31) c0.le).trans ch
  have q1 : q ≤ 1 / 4 := by
    rw [hq]
    refine (qp_le θ0.le θ1 pb _ _).trans ?_
    have b1 : |(obs s).1 - Rs h| ≤ 2 / 7 := by
      have := abs_sub_le (obs s).1 1 (Rs h)
      rw [abs_sub_comm 1] at this; linarith
    have b2 : |(obs s).2| ≤ 1 / 7 := hQ.trans r'7
    have c1 := pow_le_pow_left₀ (abs_nonneg _) b1 2
    have c2 := pow_le_pow_left₀ (abs_nonneg _) b2 2
    rw [sq_abs] at c1 c2
    norm_num at c1 c2 ⊢; linarith
  have Aq : qp (1 / 2) θ x y ≤ q := ct.trans (mul_le_of_le_one_left q0 (by linarith))
  have xy := qp_ge θ0.le θ1 le_rfl x y
  have x1 : |x| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) zero_le_one
  have y1 : |y| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) zero_le_one
  refine (HB (E × E) (NL E) _ _ (1 / 2) x y (h / d ^ 2) le_rfl pb ε0 x1 y1 N1' N2).trans ?_
  have t1 : qp (1 / 2) θ x y ^ (k + 1) ≤ (1 - c * h) * q ^ (k + 1) := by
    calc qp (1 / 2) θ x y ^ (k + 1) ≤ ((1 - c * h) * q) ^ (k + 1) := pow_le_pow_left₀ A0 ct _
      _ = (1 - c * h) ^ (k + 1) * q ^ (k + 1) := mul_pow _ _ _
      _ ≤ (1 - c * h) * q ^ (k + 1) := by
        gcongr; exact pow_le_of_le_one (by linarith) (by linarith) (by omega)
  have t2 : qp (1 / 2) θ x y ^ k ≤ q ^ k := pow_le_pow_left₀ A0 Aq k
  have D0 : 0 < d ^ 2 := by linarith
  have t3 : h / d ^ 2 * qp (1 / 2) θ x y ^ k ≤ h * (δ * q ^ (k + 1)) + 1 / δ ^ k * (h / (d ^ 2) ^ (k + 1)) := by
    have yg := young q0 (by positivity : 0 ≤ 1 / d ^ 2) δ0 k
    calc h / d ^ 2 * qp (1 / 2) θ x y ^ k ≤ h / d ^ 2 * q ^ k := by gcongr
      _ = h * (q ^ k * (1 / d ^ 2)) := by ring
      _ ≤ h * (δ * q ^ (k + 1) + (1 / d ^ 2) ^ (k + 1) / δ ^ k) := by gcongr
      _ = _ := by rw [one_div_pow]; field_simp
  have t4 : (h / d ^ 2) ^ (k + 1) ≤ h / (d ^ 2) ^ (k + 1) := by
    rw [div_pow]; gcongr
    exact pow_le_of_le_one h0.le h1 (by omega)
  have t5 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) B0
  have t6 := mul_le_mul_of_nonneg_right δB (by positivity : 0 ≤ h * q ^ (k + 1))
  linarith

end RTS.FixedPointRate
