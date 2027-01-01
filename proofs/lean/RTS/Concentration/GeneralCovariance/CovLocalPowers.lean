import RTS.Concentration.GeneralCovariance.CovObservables
import RTS.Concentration.GeneralCovariance.CovQuadraticForm
import RTS.Concentration.UniformStep.UniformLocalPowers

/-!
# Powers of the local quadratic form after one step, with a weight that grows along a trajectory
(`ass:C`, constants that do not depend on the step)

Near the fixed point of the limit map, `E q'(z₁ - z*)^k ≤ (1 - c h) q(z - z*)^k + C_k h / D^k`, where the weight of `(R - Rs)²`
in `q'` may exceed the one in `q` by `θ²/4 · h/a₀`. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.StepULocal

open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarQuad DstarLocal
open StepUNoise StepUObs StepUQuad CoordDrift

/-- The deterministic part: `θ²/4 · τ (R - Rs)²` is added to the form, and `τ` grows by at most `h/a₀` in one step. -/
theorem contract {θ a₀ h u v x y τ τ' : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (θ3 : θ * (1 / a₀ + 30) ≤ 1 / 2) (h0 : 0 < h)
    (t0 : 0 ≤ τ) (t1 : τ ≤ τ') (t2 : τ' ≤ 1) (t3 : τ' - τ ≤ h / a₀)
    (h1 : qf θ x y ≤ qf θ u v - h * (θ / 4) * (u ^ 2 + v ^ 2)) (h2 : x ^ 2 ≤ u ^ 2 + 30 * h * (u ^ 2 + v ^ 2)) :
    qp (1 / 2 + τ' * (θ ^ 2 / 4)) θ x y ≤ (1 - θ / 16 * h) * qp (1 / 2 + τ * (θ ^ 2 / 4)) θ u v := by
  obtain ⟨n, hn⟩ : ∃ n, n = u ^ 2 + v ^ 2 := ⟨_, rfl⟩
  rw [← hn] at h1 h2
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have un : u ^ 2 ≤ n := by rw [hn]; linarith [sq_nonneg v]
  have t'0 : 0 ≤ τ' := t0.trans t1
  have q0 : 0 ≤ θ ^ 2 / 4 := by positivity
  have a1 : τ' * x ^ 2 ≤ τ * u ^ 2 + h / a₀ * n + 30 * h * n := by
    have b1 : τ' * x ^ 2 ≤ τ' * (u ^ 2 + 30 * h * n) := mul_le_mul_of_nonneg_left h2 t'0
    have b2 : τ' * (30 * h * n) ≤ 1 * (30 * h * n) := mul_le_mul_of_nonneg_right t2 (by positivity)
    have b3 : (τ' - τ) * u ^ 2 ≤ h / a₀ * n := mul_le_mul t3 un (sq_nonneg _) (le_trans (by linarith) t3)
    linarith
  have a2 := mul_le_mul_of_nonneg_left a1 q0
  have a3 : θ ^ 2 / 4 * (h / a₀ * n + 30 * h * n) ≤ h * (θ / 8) * n := by
    have e : θ ^ 2 / 4 * (h / a₀ * n + 30 * h * n) = θ * (1 / a₀ + 30) * (h * (θ / 4) * n) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right θ3 (by positivity : 0 ≤ h * (θ / 4) * n); linarith
  have p1 : 1 / 2 + τ * (θ ^ 2 / 4) ≤ 1 := by
    have : τ * (θ ^ 2 / 4) ≤ 1 * (θ ^ 2 / 4) := mul_le_mul_of_nonneg_right (t1.trans t2) q0
    nlinarith
  have a4 := mul_le_mul_of_nonneg_left (qp_le θ0.le θ1 p1 u v) (by positivity : 0 ≤ θ / 16 * h)
  rw [← hn] at a4
  rw [sub_mul, one_mul]
  have e1 := qp_eq (1 / 2 + τ' * (θ ^ 2 / 4)) θ x y
  have e2 := qp_eq (1 / 2 + τ * (θ ^ 2 / 4)) θ u v
  rw [add_sub_cancel_left] at e1 e2
  linarith

set_option maxHeartbeats 1000000 in
/-- Powers of the form over one step, with the rate `θ/32`. The rate, the largest step and the fixed point depend neither on the noise
nor on the power. -/
theorem local_powK {γn Γ θ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2)
    (θ2 : θ * (2 + (γn + Γ) ^ 2 / 2) ≤ γn) (θ3 : θ * (1 / a₀ + 30) ≤ 1 / 2) :
    ∃ (r h₁ C : ℝ) (Rs : ℝ → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < h₁ ∧
    h₁ ≤ 1 ∧ θ / 32 * h₁ ≤ 1 ∧ 0 ≤ C ∧ C * h₁ ≤ r ∧ (∀ h, 0 < h → h ≤ h₁ → |Rs h - 1| ≤ C * h ∧
      ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧ ∀ (c' : ℝ) (k : ℕ), ∃ Ck, 0 ≤ Ck ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ →
    ∀ s : E × Dir E, |(obs s).1 - 1| ≤ r → |(obs s).2| ≤ r →
      ∫ ω, qp (1 / 2 + τ' * (θ ^ 2 / 4)) θ ((obs (stepK h σ d κ ν K (s, ω))).1 - Rs h)
          (obs (stepK h σ d κ ν K (s, ω))).2 ^ (k + 1) ∂NL E ≤
        (1 - θ / 32 * h) * qp (1 / 2 + τ * (θ ^ 2 / 4)) θ ((obs s).1 - Rs h) (obs s).2 ^ (k + 1) +
          Ck * (h / (d ^ 2) ^ (k + 1)) := by
  obtain ⟨r, h₁, C, Rs, r0, r1, h10, h11, C0, Cr, H⟩ := local_map hγ hΓ θ0 θ1 θ2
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
  refine ⟨r', h₃, C, Rs, r'0, r'r.trans r1, h30, h31.trans h11,
    by nlinarith [mul_le_mul_of_nonneg_left h31 c0.le], C0, h33, fun h h0 hh => ?_, fun c' k => ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := H h h0 (hh.trans h31)
    refine ⟨a1, fun σ T hs => ?_⟩
    have e : σ ^ 2 * h ^ 2 = 2 * γn * h := by rw [← hs]; ring
    simp only [Fl, e, a2, a3]
  obtain ⟨M, M', N⟩ := N' c'
  obtain ⟨B, B0, HB⟩ := near_qp θ0.le θ1 (Kc 1 M) M' k
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = c / (2 * (B + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δB : B * δ ≤ c / 2 := by
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨B * (1 / δ ^ k + 1), by positivity, fun E _ _ _ _ _ K h σ d κ ν P NK hh τ τ' t0 tt t2 t3' s hR hQ => ?_⟩
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans h31).trans h11
  have d16 := P.d16
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  obtain ⟨g, g0, g1, hg⟩ := Reg.refresh P
  obtain ⟨a1, -, -, a4⟩ := H h h0 (hh.trans h31)
  obtain ⟨ct1, ct2⟩ := a4 g _ _ g0 g1 (hR.trans r'r) (hQ.trans r'r)
  have ct := contract θ0 θ1 θ3 h0 t0 tt t2 t3' ct1 ct2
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
  have ec : -Rs h + 1 * (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 = F1 h (2 * γn * h) (obs s).1 (obs s).2 - Rs h := by
    simp only [Fl, P.s_eq]; ring
  have ec2 : (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 = F2 h (2 * γn * h) (1 - g * h) (obs s).1 (obs s).2 := by
    simp only [Fl, P.s_eq, hg]
  rw [ef, ec] at N1'
  rw [ec2] at N2
  obtain ⟨p, hp⟩ : ∃ p, p = 1 / 2 + τ * (θ ^ 2 / 4) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = 1 / 2 + τ' * (θ ^ 2 / 4) := ⟨_, rfl⟩
  have wt : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 / 2 ≤ 1 / 2 + x * (θ ^ 2 / 4) ∧ 1 / 2 + x * (θ ^ 2 / 4) ≤ 1 := fun x x0 x1 => by
    have k1 : 0 ≤ x * (θ ^ 2 / 4) := by positivity
    have k2 : x * (θ ^ 2 / 4) ≤ 1 * (θ ^ 2 / 4) := mul_le_mul_of_nonneg_right x1 (by positivity)
    constructor <;> nlinarith
  obtain ⟨pa, pb⟩ := wt τ t0 (tt.trans t2)
  obtain ⟨pa', pb'⟩ := wt τ' (t0.trans tt) t2
  rw [← hp] at pa pb
  rw [← hp'] at pa' pb'
  rw [← hp, ← hp'] at ct
  rw [← hp, ← hp']
  obtain ⟨q, hq⟩ : ∃ q, q = qp p θ ((obs s).1 - Rs h) (obs s).2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = F1 h (2 * γn * h) (obs s).1 (obs s).2 - Rs h := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = F2 h (2 * γn * h) (1 - g * h) (obs s).1 (obs s).2 := ⟨_, rfl⟩
  rw [← hx] at N1' ct
  rw [← hy] at N2 ct
  rw [← hq] at ct ⊢
  have q0 : 0 ≤ q := by rw [hq]; exact qp_nonneg θ0.le θ1 pa _ _
  have A0 := qp_nonneg θ0.le θ1 pa' x y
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
  have Aq : qp p' θ x y ≤ q := ct.trans (mul_le_of_le_one_left q0 (by linarith))
  have xy := qp_ge θ0.le θ1 pa' x y
  have x1 : |x| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) zero_le_one
  have y1 : |y| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) zero_le_one
  refine (HB (E × E) (NL E) _ _ p' x y (h / d ^ 2) pa' pb' ε0 x1 y1 N1' N2).trans ?_
  have t1 : qp p' θ x y ^ (k + 1) ≤ (1 - c * h) * q ^ (k + 1) := by
    calc qp p' θ x y ^ (k + 1) ≤ ((1 - c * h) * q) ^ (k + 1) := pow_le_pow_left₀ A0 ct _
      _ = (1 - c * h) ^ (k + 1) * q ^ (k + 1) := mul_pow _ _ _
      _ ≤ (1 - c * h) * q ^ (k + 1) := by
        gcongr; exact pow_le_of_le_one (by linarith) (by linarith) (by omega)
  have t2 : qp p' θ x y ^ k ≤ q ^ k := pow_le_pow_left₀ A0 Aq k
  have D0 : 0 < d ^ 2 := by linarith
  have t3 : h / d ^ 2 * qp p' θ x y ^ k ≤ h * (δ * q ^ (k + 1)) + 1 / δ ^ k * (h / (d ^ 2) ^ (k + 1)) := by
    have yg := young q0 (by positivity : 0 ≤ 1 / d ^ 2) δ0 k
    calc h / d ^ 2 * qp p' θ x y ^ k ≤ h / d ^ 2 * q ^ k := by gcongr
      _ = h * (q ^ k * (1 / d ^ 2)) := by ring
      _ ≤ h * (δ * q ^ (k + 1) + (1 / d ^ 2) ^ (k + 1) / δ ^ k) := by gcongr
      _ = _ := by rw [one_div_pow]; field_simp
  have t4 : (h / d ^ 2) ^ (k + 1) ≤ h / (d ^ 2) ^ (k + 1) := by
    rw [div_pow]; gcongr
    exact pow_le_of_le_one h0.le h1 (by omega)
  have t5 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) B0
  have t6 := mul_le_mul_of_nonneg_right δB (by positivity : 0 ≤ h * q ^ (k + 1))
  linarith

end RTS.StepULocal
