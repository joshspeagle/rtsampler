import RTS.Concentration.UniformStep.UniformObservables
import RTS.Concentration.UniformStep.UniformQuadraticForm

/-!
# Powers of the local quadratic form after one step (`lem:unif-local`, used for `thm:uniform`)

Near the fixed point of the limit map, `E q(z₁ - z*)^k ≤ (1 - c h) q(z - z*)^k + C_k h / D^k`, with constants that do not
depend on the step `h` or the dimension `D`. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarLocal

open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarQuad

theorem Reg.refresh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γn Γ h σ d κ ν : ℝ}
    (P : Reg E γn Γ h σ d κ ν) : ∃ g, 0 ≤ g ∧ g ≤ Γ ∧ 1 / √(1 + ν ^ 2 * d ^ 2) = 1 - g * h := by
  have h0 := P.par.h0
  have r := P.rho.2
  have H := P.href
  refine ⟨(1 - 1 / √(1 + ν ^ 2 * d ^ 2)) / h, div_nonneg (by linarith) h0.le, ?_, by field_simp; ring⟩
  rw [div_le_iff₀ h0]; linarith

theorem young {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) (k : ℕ) :
    a ^ k * b ≤ δ * a ^ (k + 1) + b ^ (k + 1) / δ ^ k := by
  have h1 : 0 ≤ δ * a ^ (k + 1) := by positivity
  have h2 : 0 ≤ b ^ (k + 1) / δ ^ k := by positivity
  rcases le_total b (δ * a) with h | h
  · have : a ^ k * b ≤ a ^ k * (δ * a) := by gcongr
    have e : a ^ k * (δ * a) = δ * a ^ (k + 1) := by ring
    linarith
  · have h3 : a ≤ b / δ := by rw [le_div_iff₀ hδ]; linarith
    have : a ^ k * b ≤ (b / δ) ^ k * b := by gcongr
    have e : (b / δ) ^ k * b = b ^ (k + 1) / δ ^ k := by rw [div_pow, pow_succ]; ring
    linarith

theorem local_pow {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (r c h₁ C : ℝ) (Rs : ℝ → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < c ∧ 0 < h₁ ∧
    h₁ ≤ 1 ∧ c * h₁ ≤ 1 ∧ 0 ≤ C ∧ C * h₁ ≤ r ∧ (∀ h, 0 < h → h ≤ h₁ → |Rs h - 1| ≤ C * h ∧
      ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧ ∀ k : ℕ, ∃ Ck, 0 ≤ Ck ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₁ → ∀ s : E × Dir E, |(obs s).1 - 1| ≤ r → |(obs s).2| ≤ r →
      ∫ ω, qf (th γn Γ) ((obs (step h σ d κ ν s ω)).1 - Rs h) (obs (step h σ d κ ν s ω)).2 ^ (k + 1) ∂NL E ≤
        (1 - c * h) * qf (th γn Γ) ((obs s).1 - Rs h) (obs s).2 ^ (k + 1) + Ck * (h / (d ^ 2) ^ (k + 1)) := by
  obtain ⟨r, c, h₁, C, Rs, r0, r1, c0, h10, h11, ch, C0, Cr, H⟩ := local_map hγ hΓ
  obtain ⟨K, K', h₂, h20, h21, N⟩ := near_obs hγ hΓ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨θ0, θ1, -⟩ := th_spec (Γ := Γ) hγ
  generalize th γn Γ = θ at *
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
  refine ⟨r', c / 2, h₃, C, Rs, r'0, r'r.trans r1, by positivity, h30, h31.trans h11,
    by nlinarith [mul_le_mul_of_nonneg_left h31 c0.le], C0, h33, fun h h0 hh => ?_, fun k => ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := H h h0 (hh.trans h31)
    refine ⟨a1, fun σ T hs => ?_⟩
    have e : σ ^ 2 * h ^ 2 = 2 * γn * h := by rw [← hs]; ring
    simp only [Fl, e, a2, a3]
  obtain ⟨B, B0, HB⟩ := near_qf θ0.le θ1 (Kc 1 K) K' k
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = c / (2 * (B + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δB : B * δ ≤ c / 2 := by
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨B * (1 / δ ^ k + 1), by positivity, fun E _ _ _ _ _ h σ d κ ν P hh s hR hQ => ?_⟩
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans h31).trans h11
  have d16 := P.d16
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  obtain ⟨g, g0, g1, hg⟩ := Reg.refresh P
  obtain ⟨a1, -, -, a4⟩ := H h h0 (hh.trans h31)
  have ct := a4 g _ _ g0 g1 (hR.trans r'r) (hQ.trans r'r)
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
  obtain ⟨N1, N2⟩ := N E h σ d κ ν P (hh.trans h32) s hmid
  have N1' := Near.affine N1 (-Rs h) (c := 1) (C := 1) (by simp)
  have ef : (fun ω => -Rs h + 1 * (obs (step h σ d κ ν s ω)).1) = fun ω => (obs (step h σ d κ ν s ω)).1 - Rs h := by
    funext ω; ring
  have ec : -Rs h + 1 * (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 = F1 h (2 * γn * h) (obs s).1 (obs s).2 - Rs h := by
    simp only [Fl, P.s_eq]; ring
  have ec2 : (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 = F2 h (2 * γn * h) (1 - g * h) (obs s).1 (obs s).2 := by
    simp only [Fl, P.s_eq, hg]
  rw [ef, ec] at N1'
  rw [ec2] at N2
  obtain ⟨q, hq⟩ : ∃ q, q = qf θ ((obs s).1 - Rs h) (obs s).2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = F1 h (2 * γn * h) (obs s).1 (obs s).2 - Rs h := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = F2 h (2 * γn * h) (1 - g * h) (obs s).1 (obs s).2 := ⟨_, rfl⟩
  rw [← hx] at N1' ct
  rw [← hy] at N2 ct
  rw [← hq] at ct ⊢
  have q0 : 0 ≤ q := by rw [hq]; exact qf_nonneg θ0.le θ1 _ _
  have A0 := qf_nonneg θ0.le θ1 x y
  have ch0 : 0 ≤ c * h := by positivity
  have ch1 : c * h ≤ 1 := (mul_le_mul_of_nonneg_left (hh.trans h31) c0.le).trans ch
  have q1 : q ≤ 1 / 4 := by
    rw [hq]
    refine (qf_le θ0.le θ1 _ _).trans ?_
    have b1 : |(obs s).1 - Rs h| ≤ 2 / 7 := by
      have := abs_sub_le (obs s).1 1 (Rs h)
      rw [abs_sub_comm 1] at this; linarith
    have b2 : |(obs s).2| ≤ 1 / 7 := hQ.trans r'7
    have c1 := pow_le_pow_left₀ (abs_nonneg _) b1 2
    have c2 := pow_le_pow_left₀ (abs_nonneg _) b2 2
    rw [sq_abs] at c1 c2
    norm_num at c1 c2 ⊢; linarith
  have Aq : qf θ x y ≤ q := ct.trans (mul_le_of_le_one_left q0 (by linarith))
  have xy := qf_ge θ0.le θ1 x y
  have x1 : |x| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) zero_le_one
  have y1 : |y| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) zero_le_one
  refine (HB (E × E) (NL E) _ _ x y (h / d ^ 2) ε0 x1 y1 N1' N2).trans ?_
  have t1 : qf θ x y ^ (k + 1) ≤ (1 - c * h) * q ^ (k + 1) := by
    calc qf θ x y ^ (k + 1) ≤ ((1 - c * h) * q) ^ (k + 1) := pow_le_pow_left₀ A0 ct _
      _ = (1 - c * h) ^ (k + 1) * q ^ (k + 1) := mul_pow _ _ _
      _ ≤ (1 - c * h) * q ^ (k + 1) := by
        gcongr; exact pow_le_of_le_one (by linarith) (by linarith) (by omega)
  have t2 : qf θ x y ^ k ≤ q ^ k := pow_le_pow_left₀ A0 Aq k
  have D0 : 0 < d ^ 2 := by linarith
  have t3 : h / d ^ 2 * qf θ x y ^ k ≤ h * (δ * q ^ (k + 1)) + 1 / δ ^ k * (h / (d ^ 2) ^ (k + 1)) := by
    have yg := young q0 (by positivity : 0 ≤ 1 / d ^ 2) δ0 k
    calc h / d ^ 2 * qf θ x y ^ k ≤ h / d ^ 2 * q ^ k := by gcongr
      _ = h * (q ^ k * (1 / d ^ 2)) := by ring
      _ ≤ h * (δ * q ^ (k + 1) + (1 / d ^ 2) ^ (k + 1) / δ ^ k) := by gcongr
      _ = _ := by rw [one_div_pow]; field_simp
  have t4 : (h / d ^ 2) ^ (k + 1) ≤ h / (d ^ 2) ^ (k + 1) := by
    rw [div_pow]; gcongr
    exact pow_le_of_le_one h0.le h1 (by omega)
  have t5 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) B0
  have t6 := mul_le_mul_of_nonneg_right δB (by positivity : 0 ≤ h * q ^ (k + 1))
  linarith

end RTS.DstarLocal
