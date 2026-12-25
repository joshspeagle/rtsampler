import RTS.Concentration.GeneralCovariance.CovCoreDecrease
import RTS.Concentration.GeneralCovariance.CovLocalPowers
import RTS.Concentration.GeneralCovariance.CovFarDrift

/-!
# The constants of three lemmas on the noisy chain, as printed (paper: `lem:unif-local`, `lem:unif-core`, `lem:unif-far`)

`StepULocal.local_powK` says that some rate `c > 0` exists, and `StepUFarDrift.far_drift` says that some weight `A ≥ 0` exists. The
paper prints the rate `θ/32` and the weight `C₂ = 72/γn`. The theorems below have these numbers in their statements. The proofs are
those of the two modules.

* `local_rate`: the power of the quadratic form near the fixed point falls by the factor `1 - θ h/32` up to the noise.
* `th_ok`, `local_printed`: the printed `θ` satisfies the conditions, and the bound holds with it.
* `ep_ok`, `core_printed`: the printed `ε` of `lem:unif-core` satisfies the conditions of `StepUCore.core_drift`.
* `kick_const`, `far_const`: the kick and the drift at large radius with the weight `72/γn`.
* `far_printed`: the drift with `C₂ = 72/γn`, `C₃ = min 1 (a₀/16)`, `L = 3 (C₂ + C₃)` and the age term `C₃ τ/2`.
* `refresh_printed`: the full refresh with the same constants.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RevMConst

section near
open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarQuad DstarLocal
open StepUNoise StepUObs StepUQuad CoordDrift StepULocal

set_option maxHeartbeats 1000000 in
/-- `StepULocal.local_powK` with the rate `θ/32`. -/
theorem local_rate {γn Γ θ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2)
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

/-- The number `θ` of `lem:unif-local`. -/
noncomputable def th (γn Γ a₀ : ℝ) : ℝ := min (γn / (2 + (γn + Γ) ^ 2 / 2)) (a₀ / (2 + 60 * a₀))

theorem th_ok {γn Γ a₀ : ℝ} (hγ : 0 < γn) (ha : 0 < a₀) : 0 < th γn Γ a₀ ∧ th γn Γ a₀ ≤ 1 / 2 ∧
    th γn Γ a₀ * (2 + (γn + Γ) ^ 2 / 2) ≤ γn ∧ th γn Γ a₀ * (1 / a₀ + 30) ≤ 1 / 2 := by
  have a1 : th γn Γ a₀ ≤ γn / (2 + (γn + Γ) ^ 2 / 2) := min_le_left _ _
  have a2 : th γn Γ a₀ ≤ a₀ / (2 + 60 * a₀) := min_le_right _ _
  have a0 : 0 < th γn Γ a₀ := by unfold th; positivity
  rw [le_div_iff₀ (by positivity)] at a1 a2
  refine ⟨a0, by nlinarith, a1, ?_⟩
  have e : th γn Γ a₀ * (1 / a₀ + 30) = th γn Γ a₀ * (2 + 60 * a₀) / (2 * a₀) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]; linarith

/-- **`lem:unif-local`** with the printed `θ` and the printed rate. -/
theorem local_printed {γn Γ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) :
    ∃ (r h₁ C : ℝ) (Rs : ℝ → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < h₁ ∧
    h₁ ≤ 1 ∧ (th γn Γ a₀) / 32 * h₁ ≤ 1 ∧ 0 ≤ C ∧ C * h₁ ≤ r ∧ (∀ h, 0 < h → h ≤ h₁ → |Rs h - 1| ≤ C * h ∧
      ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧ ∀ (c' : ℝ) (k : ℕ), ∃ Ck, 0 ≤ Ck ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ →
    ∀ s : E × Dir E, |(obs s).1 - 1| ≤ r → |(obs s).2| ≤ r →
      ∫ ω, qp (1 / 2 + τ' * ((th γn Γ a₀) ^ 2 / 4)) (th γn Γ a₀) ((obs (stepK h σ d κ ν K (s, ω))).1 - Rs h)
          (obs (stepK h σ d κ ν K (s, ω))).2 ^ (k + 1) ∂NL E ≤
        (1 - (th γn Γ a₀) / 32 * h) * qp (1 / 2 + τ * ((th γn Γ a₀) ^ 2 / 4)) (th γn Γ a₀) ((obs s).1 - Rs h) (obs s).2 ^ (k + 1) +
          Ck * (h / (d ^ 2) ^ (k + 1)) :=
  have H := th_ok (Γ := Γ) hγ ha
  local_rate hγ hΓ H.1 H.2.1 H.2.2.1 H.2.2.2

end near

section core
open Sampler NoisyStep DstarNear DstarState DstarObs StepMoments LyapunovStep DstarCore StepUNoise StepUObs StepUCore CoordDrift
open DstarFlow (Db)

/-- The number `ε` of `lem:unif-core`. -/
noncomputable def ep (γn Γ a₀ : ℝ) : ℝ := min (γn / (5 + (γn + Γ) ^ 2 / 2)) (a₀ / (1 + 4 * a₀))

theorem ep_ok {γn Γ a₀ : ℝ} (hγ : 0 < γn) (ha : 0 < a₀) : 0 < ep γn Γ a₀ ∧ ep γn Γ a₀ * (5 + (γn + Γ) ^ 2 / 2) ≤ γn ∧
    ep γn Γ a₀ ^ 2 ≤ γn / 2 ∧ ep γn Γ a₀ * (1 + 1 / (4 * a₀)) ≤ 1 / 4 := by
  have a1 : ep γn Γ a₀ ≤ γn / (5 + (γn + Γ) ^ 2 / 2) := min_le_left _ _
  have a2 : ep γn Γ a₀ ≤ a₀ / (1 + 4 * a₀) := min_le_right _ _
  have a0 : 0 < ep γn Γ a₀ := by unfold ep; positivity
  rw [le_div_iff₀ (by positivity)] at a1 a2
  have a4 : ep γn Γ a₀ ≤ 1 / 4 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos ha (sub_pos.2 hc)]
  refine ⟨a0, a1, by nlinarith [mul_nonneg a0.le (sq_nonneg (γn + Γ)), mul_nonneg a0.le (sub_nonneg.2 a4)], ?_⟩
  have e : ep γn Γ a₀ * (1 + 1 / (4 * a₀)) = ep γn Γ a₀ * (1 + 4 * a₀) / (4 * a₀) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]; linarith

/-- **`lem:unif-core`(ii)** with the printed `ε`. -/
theorem core_printed {γn Γ M₂ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) (hM₂ : 0 ≤ M₂) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s : E × Dir E,
      ∫ ω, Vt (ep γn Γ a₀) M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤ Vt (ep γn Γ a₀) M₂ τ (obs s) + C * h + C' * (h / d ^ 2) ∧
      ((obs s).1 < M₂ - 1 → ∫ ω, Vt (ep γn Γ a₀) M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
        Vt (ep γn Γ a₀) M₂ τ (obs s) - h / 2 * Db γn (ep γn Γ a₀) (obs s) + C * h ^ 2 + C' * (h / d ^ 2)) :=
  have H := ep_ok (Γ := Γ) hγ ha
  core_drift (e := ep γn Γ a₀) hγ hΓ ha hM₂ H.1 H.2.1 H.2.2.1 H.2.2.2

end core

section far
open Sampler NoisyStep DstarNear DstarState DstarTurn DstarRadial DstarIncr StepMoments
open DstarKick (CK skel inner_dir_le)
open DstarFar (turn_down turn_mid kick_arg unit_of)
open StepUNoise StepUKick StepURadial StepUFar
open StepURadial (near_incr)

/-- `StepUFar.kick_incr` with the weight `72/γn`. -/
theorem kick_const {γn Γ B : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (B0 : 0 < B) : ∃ C ρ₃ h₁ : ℝ, 0 ≤ C ∧ 4 ≤ ρ₃ ∧
    16 * (6 * (72 / γn + B) + 1) ≤ ρ₃ ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ 6 * (Γ * h₁) ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν →
    Ns K c' d → h ≤ h₁ → ∀ (Y : E) (u : Dir E), ρ₃ < ‖Y‖ → ∃ X : E → ℝ,
      (∀ ζ, Bv h (1 / √(1 + ν ^ 2 * d ^ 2)) (Ph (72 / γn) B) ⟪‖Y‖⁻¹ • Y, (u : E)⟫ (h / 16)
        ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • K ζ)) u : E)⟫ ≤ X ζ) ∧
      Bd (stdGaussian E) X (-(h / 8) + (C * h ^ 2 + C' * (h / d ^ 2))) (C * h ^ 2 + C' * (h / d ^ 2)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = 72 / γn := ⟨_, rfl⟩
  rw [← hA]
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = A + B := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 2 * Γ + 6 / B := ⟨_, rfl⟩
  have μ1 : 2 * Γ ≤ μ := by rw [hμ]; linarith [(by positivity : 0 ≤ 6 / B)]
  have μ0 : 0 ≤ μ := by linarith
  have μ2 : 6 ≤ B * μ := by
    have : B * (6 / B) = 6 := by field_simp
    rw [hμ, mul_add, this]; linarith [(by positivity : 0 ≤ B * (2 * Γ))]
  obtain ⟨B₁, hB⟩ : ∃ B₁, B₁ = L * (6 * 10 ^ 7) + 2 ^ 20 * (3 + 3 * L) + 128 * L := ⟨_, rfl⟩
  have B10 : 0 ≤ B₁ := by rw [hB]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = 9 / 4 * (2 * γn) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨c₃, hc3⟩ : ∃ c₃, c₃ = B₁ * 4 * G ^ 2 := ⟨_, rfl⟩
  have c30 : 0 ≤ c₃ := by rw [hc3]; positivity
  obtain ⟨c₄, hc4⟩ : ∃ c₄, c₄ = 4 * (4 + (L ^ 2 + (15000 * L) ^ 2) * 4 * G ^ 2 + B₁ ^ 2 * 16 * ((9 / 4) ^ 2 * G ^ 2)) :=
    ⟨_, rfl⟩
  have c40 : 0 ≤ c₄ := by rw [hc4]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + 2 * γn + 9 * μ + 6 * Γ + 4 * (B * Γ ^ 2) := ⟨_, rfl⟩
  have T1 : 1 ≤ T := by rw [hT]; linarith [(by positivity : 0 ≤ 2 * γn + 9 * μ + 6 * Γ + 4 * (B * Γ ^ 2))]
  have T0 : 0 < T := by linarith
  refine ⟨1 + c₃ + c₄, 4 + 16 * (6 * (A + B) + 1) + 72 * γn + 5 * μ, 1 / T, by positivity,
    by linarith [(by positivity : 0 ≤ 16 * (6 * (A + B) + 1) + 72 * γn + 5 * μ)],
    by linarith [(by positivity : 0 ≤ 72 * γn + 5 * μ)], by positivity, (div_le_one T0).mpr T1, ?_, fun c' => ?_⟩
  · rw [mul_one_div, mul_div_assoc', div_le_one T0, hT]
    linarith [(by positivity : 0 ≤ 2 * γn + 9 * μ + 4 * (B * Γ ^ 2))]
  have M1 := Mc_nonneg c' 1
  obtain ⟨c₁, hc1⟩ : ∃ c₁, c₁ = Cl (3 * L) (Ks (2 * γn) (Kb CK (Gc c'))) := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc1]; exact Cl_nonneg (by positivity) _
  obtain ⟨c₂, hc2⟩ : ∃ c₂, c₂ = (L + 15000 * L) * Mc c' 1 * G := ⟨_, rfl⟩
  have c20 : 0 ≤ c₂ := by rw [hc2]; positivity
  refine ⟨2 * c₁ + c₂, by positivity, ?_⟩
  intro E _ _ _ _ _ K h σ d κ ν P NK hh Y u hY
  have h0 := P.par.h0
  rw [le_div_iff₀ T0, hT] at hh
  have p1 : 0 ≤ h * γn := by positivity
  have p2 : 0 ≤ h * μ := by positivity
  have p3 : 0 ≤ h * Γ := by positivity
  have p4 : 0 ≤ h * (B * Γ ^ 2) := by positivity
  have h1 : h ≤ 1 := by linarith
  have hs : 2 * γn * h ≤ 1 := by linarith
  have q1 : 6 * (Γ * h) ≤ 1 := by linarith
  have q2 : 9 * (μ * h) ≤ 1 := by linarith
  have q3 : 4 * (B * Γ ^ 2) * h ≤ 1 := by linarith
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have e0 : 0 ≤ h ^ 2 := sq_nonneg h
  have pp : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * h ^ 2 ∧ 0 ≤ x * (h / d ^ 2) := fun x hx => ⟨by positivity, mul_nonneg hx ε0⟩
  obtain ⟨u1, v1⟩ := pp c₁ c10
  obtain ⟨u2, v2⟩ := pp c₂ c20
  obtain ⟨u3, v3⟩ := pp c₃ c30
  obtain ⟨u4, v4⟩ := pp c₄ c40
  rcases le_total (κ * h * ‖Y‖) 1 with hR | hR
  · obtain ⟨X, x1, x2⟩ := regionI P NK hΓ h1 hs q1 hA B0.le q3 q2 μ1 μ2 u (by linarith) hR
    rw [← hL, ← hc1] at x2
    refine ⟨X, x1, x2.mono ?_ ?_⟩ <;> nlinarith
  · obtain ⟨X, x1, α, β, δ, β0, δ0, hα, hαβ, hβ, hδ, x2⟩ := regionII P NK hΓ h1 hs q1 hA B0.le q3 q2 μ1 μ2 hL hB u hR
    obtain ⟨w, hw⟩ : ∃ w, w = κ ^ 2 * (2 * γn * h) := ⟨_, rfl⟩
    rw [← hw] at x2
    obtain ⟨k1, k2, k3⟩ := P.kap
    have κ2 : 1 ≤ κ ^ 2 ∧ κ ^ 2 ≤ 9 / 4 := ⟨one_le_pow₀ k1, by nlinarith⟩
    have s0 : 0 ≤ 2 * γn * h := by positivity
    have w1 : 2 * γn * h ≤ w := by rw [hw]; exact le_mul_of_one_le_left s0 κ2.1
    have w2 : w ≤ G * h := by
      rw [hw, hG]
      calc κ ^ 2 * (2 * γn * h) ≤ 9 / 4 * (2 * γn * h) := by gcongr; exact κ2.2
        _ = _ := by ring
    have w0 : 0 ≤ w := s0.trans w1
    have w3 : w ≤ 9 / 4 := by
      rw [hw]
      calc κ ^ 2 * (2 * γn * h) ≤ 9 / 4 * 1 := mul_le_mul κ2.2 hs s0 (by norm_num)
        _ = _ := by ring
    have w4 : w ^ 2 ≤ G ^ 2 * h ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ w0 w2 2
    have w5 : w ^ 4 ≤ (9 / 4) ^ 2 * (G ^ 2 * h ^ 2) := by
      calc w ^ 4 = w ^ 2 * w ^ 2 := by ring
        _ ≤ (9 / 4) ^ 2 * (G ^ 2 * h ^ 2) := by gcongr
    have D0 : 0 < d ^ 2 := by linarith [P.d16]
    have w6 : w / d ^ 2 ≤ G * (h / d ^ 2) := by rw [← mul_div_assoc]; gcongr
    have wD0 : 0 ≤ w / d ^ 2 := by positivity
    have F1 := combine_mean β0 δ0 hαβ hβ hδ L0 M1 B10 w1 wD0 w6 w4
    have F2 := combine_sq (B₁ := B₁) β0 δ0 hα hβ hδ w4 w5
    rw [← hc2, ← hc3] at F1
    rw [← hc4] at F2
    refine ⟨X, x1, x2.mono (F1.trans ?_) (F2.trans ?_)⟩ <;> linarith

end far

section drift
open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState StepMoments CoordDrift
open DstarRadial (ph ph_mono ph_zero ph_of_nonneg cosh_step cosh_add_le cos_le)
open DstarIncr hiding near_incr
open DstarFar (unit_of)
open DstarFarDrift (mid_norm)
open StepUNoise StepURadial StepUFar StepUFarDrift

set_option maxHeartbeats 1000000 in
/-- `StepUFarDrift.far_drift` with the weight `72/γn`. -/
theorem far_const {γn Γ B δ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (B0 : 0 < B) (δ0 : 0 ≤ δ) (hδ : δ / a₀ ≤ 1 / 32) :
    ∃ l C h₁ : ℝ, 6 + 3 * (72 / γn + B) + δ ≤ l ∧ 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s : E × Dir E,
      Integrable (fun ω => fq (72 / γn) B l δ h τ' (stepK h σ d κ ν K (s, ω))) (NL E) ∧
      ∫ ω, fq (72 / γn) B l δ h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E ≤ fq (72 / γn) B l δ h τ s - h / 16 * sinh (yq (72 / γn) B l δ h τ s) +
        (C * h ^ 2 + C' * (h / d ^ 2)) * fq (72 / γn) B l δ h τ s := by
  obtain ⟨C, ρ₃, h₁, C0, ρ4, ρC, h10, h11, hΓ1, H⟩ := kick_const hγ hΓ B0
  obtain ⟨A, hA⟩ : ∃ A, A = 72 / γn := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  rw [← hA] at ρC H ⊢
  obtain ⟨L, hL⟩ : ∃ L, L = 3 * (A + B) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have hΦ := rd_Ph A0 B0.le
  rw [← hL] at hΦ
  obtain ⟨c₁, hc1⟩ : ∃ c₁, c₁ = Cl L (Ks (6 * Γ) (Kb CR MG)) := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc1]; exact Cl_nonneg L0 _
  obtain ⟨T, hT'⟩ : ∃ T, T = 3 + L := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT']; positivity
  refine ⟨ρ₃ + 2 + L + δ, C + 2 * exp T * (2 * (1 + 2 * C)), h₁, by linarith, by positivity, h10, h11, fun c' => ?_⟩
  obtain ⟨C', C'0, H⟩ := H c'
  refine ⟨C' + c₁ + 2 * exp T * (4 * (C' + c₁)), by positivity, ?_⟩
  intro E _ _ _ _ _ K h σ d κ ν P NK hh τ τ' t0 tt t1 t3 s
  obtain ⟨l, hl⟩ : ∃ l, l = ρ₃ + 2 + L + δ := ⟨_, rfl⟩
  rw [← hl]
  have h0 := P.par.h0
  have h1 : h ≤ 1 := hh.trans h11
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have e0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hΓh : 6 * (Γ * h) ≤ 1 := by have := mul_le_mul_of_nonneg_left hh hΓ; linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = mid h s.1 s.2 := ⟨_, rfl⟩
  have mstep : Measurable fun ω : E × E => stepK h σ d κ ν K (s, ω) := measurable_stepK.comp measurable_prodMk_left
  have mf : Measurable fun ω : E × E => fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) := (measurable_fq A B l δ h τ').comp mstep
  have hmid : ∀ ω : E × E, mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2 =
      Y + (h / 2) • (dirK h σ d κ s.1 s.2 (K ω.1) : E) + (h / 2) • ((stepK h σ d κ ν K (s, ω)).2 : E) :=
    fun ω => by rw [hY]; rfl
  have t1' : τ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (tt.trans t1) δ0
  have t2' : τ' * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right t1 δ0
  rcases le_or_gt ‖Y‖ ρ₃ with c | c
  · -- the function is constant near the origin
    have k1 : yq A B l δ h τ s = 0 := by
      refine max_eq_right ?_
      have := LL_le hΦ Y s.2
      rw [← hY]; linarith
    have k2 : ∀ ω : E × E, fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) = 1 := fun ω => by
      have : yq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) = 0 := by
        refine max_eq_right ?_
        have a1 := LL_le hΦ (mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2) (stepK h σ d κ ν K (s, ω)).2
        have a2 : ‖mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2‖ ≤ ‖Y‖ + h := by
          rw [hmid]
          have b1 := norm_add_le (Y + (h / 2) • (dirK h σ d κ s.1 s.2 (K ω.1) : E))
            ((h / 2) • ((stepK h σ d κ ν K (s, ω)).2 : E))
          have b2 := norm_add_le Y ((h / 2) • (dirK h σ d κ s.1 s.2 (K ω.1) : E))
          rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)] at b1 b2
          linarith
        linarith
      rw [fq, this, cosh_zero]
    simp only [k2]
    refine ⟨integrable_const _, ?_⟩
    rw [fq, k1, cosh_zero, sinh_zero]
    have a1 : 0 ≤ (C + 2 * exp T * (2 * (1 + 2 * C))) * h ^ 2 := by positivity
    have a2 : 0 ≤ (C' + c₁ + 2 * exp T * (4 * (C' + c₁))) * (h / d ^ 2) := by positivity
    simp; linarith
  have Y4 : 4 ≤ ‖Y‖ := by linarith
  have ρpos : 0 < ‖Y‖ := by linarith
  have Yn : Y ≠ 0 := norm_pos_iff.mp ρpos
  have na := unit_of Yn
  obtain ⟨X, x1, x2⟩ := H E K h σ d κ ν P NK hh Y s.2 c
  have hT := P.T_le (by linarith)
  have hν := P.nu_le (by linarith)
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have eq0 : ∀ x : ℝ, x / √(1 + ν ^ 2 * d ^ 2) = 1 / √(1 + ν ^ 2 * d ^ 2) * x := fun x => by ring
  obtain ⟨a, ha⟩ : ∃ a, a = ‖Y‖⁻¹ • Y := ⟨_, rfl⟩
  have hdir : ∀ ζ : E, dirK h σ d κ s.1 s.2 (K ζ) = KK ((κ * h) • (-Y + (σ / d) • K ζ)) s.2 := fun ζ => by rw [hY]; rfl
  -- the part of the increment decided by the refresh
  obtain ⟨Φ, hP⟩ : ∃ Φ, Φ = Ph A B := ⟨_, rfl⟩
  rw [← hP] at hΦ x1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E × E → ℝ, ξ = fun ω => h / 2 * (⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫ -
      ⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ / √(1 + ν ^ 2 * d ^ 2)) +
      (Φ (1 * ⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫) -
        Φ (1 * (⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ / √(1 + ν ^ 2 * d ^ 2)))) := ⟨_, rfl⟩
  have na' : ‖a‖ ≤ 1 := by rw [ha]; exact na.le
  have Bξ : Bd (NL E) ξ (c₁ * (h / d ^ 2)) (c₁ * (h / d ^ 2)) := by
    rw [hξ, hc1]; exact refresh_bd hΦ K P h1 hΓh s na'
  have dτ : (τ' - τ) * δ ≤ h / 32 := by
    calc (τ' - τ) * δ ≤ h / a₀ * δ := mul_le_mul_of_nonneg_right t3 δ0
      _ = h * (δ / a₀) := by ring
      _ ≤ h * (1 / 32) := mul_le_mul_of_nonneg_left hδ h0.le
      _ = _ := by ring
  have BB := (Bd.const (P := NL E) (h / 32)).add ((DstarFarDrift.Bd.fst (P' := stdGaussian E) x2).add Bξ)
  -- the pointwise bound of the increment
  obtain ⟨y, hy⟩ : ∃ y, y = LL Φ Y s.2 + τ * δ - l := ⟨_, rfl⟩
  have hyp : yq A B l δ h τ s = max y 0 := by rw [hy, hY, hP]; rfl
  have qY : (2 * L + 1) * (h / ‖Y‖) ≤ h / 16 := by
    rw [← mul_div_assoc, div_le_div_iff₀ ρpos (by norm_num), hL]
    have := mul_le_mul_of_nonneg_left (ρC.trans c.le) h0.le; linarith
  have tY : ⟪Y, (s.2 : E)⟫ / ‖Y‖ = ⟪a, (s.2 : E)⟫ := by rw [ha, real_inner_smul_left, div_eq_inv_mul]
  have stepx : ∀ ω : E × E, LL Φ (mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2)
        (stepK h σ d κ ν K (s, ω)).2 + τ' * δ - (LL Φ Y s.2 + τ * δ) ≤ h / 32 + (X ω.1 + ξ ω) ∧
      LL Φ (mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2) (stepK h σ d κ ν K (s, ω)).2 + τ' * δ -
        (LL Φ Y s.2 + τ * δ) ≤ T := fun ω => by
    have Ls := LL_step hΦ (e₁ := dirK h σ d κ s.1 s.2 (K ω.1)) (e₂ := (stepK h σ d κ ν K (s, ω)).2) Y4 h0 h1
    rw [← hmid, ← ha] at Ls
    have Lz : LL Φ Y s.2 = ‖Y‖ + Φ ⟪a, (s.2 : E)⟫ := by rw [LL, tY]
    have X1 := x1 ω.1
    rw [← hdir, ← ha] at X1
    have b1 := (le_abs_self _).trans (inner_dir_le na' (stepK h σ d κ ν K (s, ω)).2)
    have b2 := (le_abs_self _).trans (inner_dir_le na' (dirK h σ d κ s.1 s.2 (K ω.1)))
    constructor
    · rw [hξ, Lz]
      unfold Bv at X1
      simp only [one_mul]
      rw [eq0]
      linarith
    · have b3 := hΦ.le _ b1
      have b4 := hΦ.nn ⟪a, (s.2 : E)⟫
      have b5 : h / 2 * (⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ + ⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫) ≤ h / 2 * 2 := by
        gcongr; linarith
      rw [Lz, hT']; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : E × E → ℝ, Z = fun ω => h / 32 + (X ω.1 + ξ ω) := ⟨_, rfl⟩
  have BZ : Bd (NL E) Z (h / 32 + (-(h / 8) + (C * h ^ 2 + C' * (h / d ^ 2)) + c₁ * (h / d ^ 2)))
      (2 * ((h / 32) ^ 2 + 2 * ((C * h ^ 2 + C' * (h / d ^ 2)) + c₁ * (h / d ^ 2)))) := by rw [hZ]; exact BB
  have ptw : ∀ ω : E × E, fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) ≤ cosh (max y 0) + sinh (max y 0) * Z ω +
      2 * exp T * cosh (max y 0) * Z ω ^ 2 := fun ω => by
    obtain ⟨p1, p2⟩ := stepx ω
    have := cosh_step (y := y) p1 p2 T0
    rw [hZ]
    refine le_trans (le_of_eq ?_) this
    rw [fq, yq, hy, hP]; congr 2; ring
  have ir : Integrable (fun ω : E × E => cosh (max y 0) + sinh (max y 0) * Z ω) (NL E) :=
    (integrable_const _).add (BZ.i1.const_mul _)
  have ir' : Integrable (fun ω : E × E => cosh (max y 0) + sinh (max y 0) * Z ω +
      2 * exp T * cosh (max y 0) * Z ω ^ 2) (NL E) := ir.add (BZ.i2.const_mul _)
  have fi : Integrable (fun ω => fq A B l δ h τ' (stepK h σ d κ ν K (s, ω))) (NL E) := by
    refine ir'.mono' mf.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) from (cosh_pos _).le)]; exact ptw ω
  refine ⟨fi, (integral_mono fi ir' ptw).trans ?_⟩
  have hf : fq A B l δ h τ s = cosh (max y 0) := by rw [fq, hyp]
  have e1 : ∫ ω, (cosh (max y 0) + sinh (max y 0) * Z ω) ∂NL E = cosh (max y 0) + sinh (max y 0) * ∫ ω, Z ω ∂NL E := by
    have := integral_add (μ := NL E) (integrable_const (cosh (max y 0))) (BZ.i1.const_mul (sinh (max y 0)))
    rw [integral_const_mul (sinh (max y 0))] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    exact this
  rw [integral_add ir (BZ.i2.const_mul _), e1, integral_const_mul (2 * exp T * cosh (max y 0)), hf, hyp]
  have M1 := BZ.mean
  have M2 := BZ.sq
  obtain ⟨I₁, hI1⟩ : ∃ I₁, I₁ = ∫ ω, Z ω ∂NL E := ⟨_, rfl⟩
  obtain ⟨I₂, hI2⟩ : ∃ I₂, I₂ = ∫ ω, Z ω ^ 2 ∂NL E := ⟨_, rfl⟩
  rw [← hI1] at M1 ⊢
  rw [← hI2] at M2 ⊢
  have co : 0 < cosh (max y 0) := cosh_pos _
  have sc : sinh (max y 0) ≤ cosh (max y 0) := (sinh_lt_cosh _).le
  have s0 : 0 ≤ sinh (max y 0) := sinh_nonneg_iff.mpr (le_max_right _ _)
  generalize cosh (max y 0) = co' at *
  generalize sinh (max y 0) = si at *
  have eB := exp_pos T
  generalize exp T = eb at *
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * h ^ 2 + (C' + c₁) * (h / d ^ 2) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have t1 := mul_le_mul_of_nonneg_left (show I₁ ≤ -(h / 16) + Q by rw [hQ]; linarith) s0
  have t2 := mul_le_mul_of_nonneg_left (show I₂ ≤ 2 * h ^ 2 + 4 * Q by rw [hQ]; linarith) (by positivity : 0 ≤ 2 * eb * co')
  have t3 := mul_le_mul_of_nonneg_right sc Q0
  have e2 : (C + 2 * eb * (2 * (1 + 2 * C))) * h ^ 2 + (C' + c₁ + 2 * eb * (4 * (C' + c₁))) * (h / d ^ 2) =
      Q + 2 * eb * (2 * h ^ 2 + 4 * Q) := by rw [hQ]; ring
  rw [e2]
  linarith

/-- **`lem:unif-far`(i)** with the printed constants. -/
theorem far_printed {γn Γ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) :
    ∃ l C h₁ : ℝ, 6 + 3 * (72 / γn + min 1 (a₀ / 16)) + min 1 (a₀ / 16) / 2 ≤ l ∧ 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s : E × Dir E,
      Integrable (fun ω => fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ' (stepK h σ d κ ν K (s, ω))) (NL E) ∧
      ∫ ω, fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E ≤ fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ s - h / 16 * sinh (yq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ s) +
        (C * h ^ 2 + C' * (h / d ^ 2)) * fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ s :=
  far_const hγ hΓ (by positivity) (by positivity) (by
    rw [div_le_iff₀ ha]; linarith [min_le_right (1 : ℝ) (a₀ / 16)])

/-- **`lem:unif-far`(ii)** with the printed constants, for every `ℓ₀` of `far_printed`. -/
theorem refresh_printed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γn a₀ l h : ℝ} (hγ : 0 < γn) (ha : 0 < a₀)
    (hl : 6 + 3 * (72 / γn + min 1 (a₀ / 16)) + min 1 (a₀ / 16) / 2 ≤ l) (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (hB : h ≤ min 1 (a₀ / 16) / 16) (X : E) (u e : Dir E) :
    fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h 0 (X, e) ≤
      fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h 1 (X, u) *
        (1 + exp (1 + 3 * (72 / γn + min 1 (a₀ / 16))) * 1024 * ⟪(e : E), ‖X‖⁻¹ • X⟫ ^ 2) :=
  full_refresh (by positivity) (by positivity) rfl hl h0 h1 hB X u e

end drift

end RTS.RevMConst
