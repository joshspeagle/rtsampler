import RTS.Langevin.GeneralTargets.PartialRefreshCoupledStep
/-!
# One step with a partial refresh, the inequality (paper: `thm:langevin-general`)

`w_pt` puts the friction of the refresh and the friction of the kick together, for a fixed normal vector `ζ` of the kick. `one_step` bounds the mean
of the squared distance after one step of the ray tracer with a partial refresh and one step of the reference chain with the full friction.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelPrStep
open Sampler AnisoKick GelKick GelNoise GelVel GelStep GelOne NoisyStep GelPrKick GelPrMean GelPrOne
open ConstFrictionMoments (HI)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem norm_five (a b c d e : E) : ‖a - b + c - d + e‖ ^ 2 ≤ 5 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
  have h : ‖a - b + c - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
    (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) _)) _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_five _ _ _ _ _)

theorem nsm (c : ℝ) (x : E) : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The two noise vectors together are not longer than the pair. -/
theorem comb_le {c₁ c₂ : ℝ} (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (ζ ξ : E) : ‖c₁ • ζ + c₂ • ξ‖ ^ 2 ≤ ‖ζ‖ ^ 2 + ‖ξ‖ ^ 2 := by
  have a := sq_nonneg ‖c₂ • ζ - c₁ • ξ‖
  rw [norm_sub_sq_real, nsm, nsm, real_inner_smul_left, real_inner_smul_right] at a
  rw [norm_add_sq_real, nsm, nsm, real_inner_smul_left, real_inner_smul_right]
  have e : ‖ζ‖ ^ 2 + ‖ξ‖ ^ 2 = (c₁ ^ 2 + c₂ ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2) := by rw [hs, one_mul]
  rw [e]
  linarith

theorem parts {c₁ c₂ γ Λ : ℝ} (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    (c₁ ^ 2 ≤ 1 ∧ 0 ≤ c₁ ^ 2 * γ ∧ c₁ ^ 2 * γ ≤ Λ) ∧ (c₂ ^ 2 ≤ 1 ∧ 0 ≤ c₂ ^ 2 * γ ∧ c₂ ^ 2 * γ ≤ Λ) := by
  have a := sq_nonneg c₁
  have b := sq_nonneg c₂
  refine ⟨⟨by linarith, by positivity, ?_⟩, ⟨by linarith, by positivity, ?_⟩⟩
  · exact (mul_le_of_le_one_left g0 (by linarith)).trans gL
  · exact (mul_le_of_le_one_left g0 (by linarith)).trans gL

/-- **The frictions of the kick and of the refresh together.** -/
theorem w_pt {D γ h Λ c₁ c₂ g : ℝ} (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1) (hs : c₁ ^ 2 + c₂ ^ 2 = 1)
    (hg : g = c₂ ^ 2 * γ * h * (1 - 1 / D)) {v : E} (hv : ‖v‖ = 1) (p T ζ : E) :
    ‖(1 - g) • v - (p + h • T - (γ * h) • p + (c₁ * alp D γ h) • ζ)‖ ^ 2 ≤
      (1 + 16 * (Λ ^ 2 * h)) * ‖v - (p + h • T - (c₁ ^ 2 * γ * h) • p + ((1 + c₂ ^ 2 * γ * h) * (c₁ * alp D γ h)) • ζ)‖ ^ 2 +
        15 * (Λ ^ 4 * h ^ 3 * (‖T‖ ^ 2 + ‖p‖ ^ 2 + ‖ζ‖ ^ 2 / D)) + 15 * (Λ ^ 2 * h / D ^ 2) := by
  have d0 : 0 < D := by linarith
  have L0 : 0 ≤ Λ := by linarith
  obtain ⟨⟨c1, n0, nL⟩, ⟨-, r0, rL⟩⟩ := parts g0 gL hs
  have al := (alp_sq d0 g0 h0.le).1
  obtain ⟨A, hA⟩ : ∃ A, A = alp D γ h := ⟨_, rfl⟩
  rw [← hA] at al ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = c₁ * A := ⟨_, rfl⟩
  have a2 : a ^ 2 * ‖ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 / D := by
    rw [ha, mul_pow]
    calc _ ≤ 1 * A ^ 2 * ‖ζ‖ ^ 2 := by gcongr
      _ = A ^ 2 * D * (‖ζ‖ ^ 2 / D) := by field_simp
      _ ≤ 1 * (‖ζ‖ ^ 2 / D) := by gcongr
      _ = _ := one_mul _
  have gs : γ * h = c₁ ^ 2 * γ * h + c₂ ^ 2 * γ * h := by linear_combination (-(γ * h)) * hs
  rw [← ha, hg, gs]
  obtain ⟨n, hn⟩ : ∃ n, n = c₁ ^ 2 * γ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c₂ ^ 2 * γ := ⟨_, rfl⟩
  rw [← hn] at n0 nL ⊢
  rw [← hr] at r0 rL ⊢
  obtain ⟨d, hd⟩ : ∃ d, d = v - (p + h • T - (n * h) • p + ((1 + r * h) * a) • ζ) := ⟨_, rfl⟩
  rw [← hd]
  have e : (1 - r * h * (1 - 1 / D)) • v - (p + h • T - (n * h + r * h) • p + a • ζ) =
      d + 0 + (-((r * h) • d) - (r * h * h) • T + (r * h * (n * h)) • p - ((r * h) ^ 2 * a) • ζ + (r * h / D) • v) := by rw [hd]; module
  rw [e]
  have y := young h0 h1 d 0 (-((r * h) • d) - (r * h * h) • T + (r * h * (n * h)) • p - ((r * h) ^ 2 * a) • ζ + (r * h / D) • v)
  rw [inner_zero_right, norm_zero] at y
  have f := norm_five (-((r * h) • d)) ((r * h * h) • T) ((r * h * (n * h)) • p) (((r * h) ^ 2 * a) • ζ) ((r * h / D) • v)
  have rh : r * h ≤ Λ * h := by gcongr
  have L24 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  have t1 : ‖-((r * h) • d)‖ ^ 2 ≤ Λ ^ 2 * h ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_neg, nsm]
    calc _ ≤ (Λ * h) ^ 2 * ‖d‖ ^ 2 := by gcongr
      _ = _ := by ring
  have t2 : ‖(r * h * h) • T‖ ^ 2 ≤ Λ ^ 4 * h ^ 4 * ‖T‖ ^ 2 := by
    rw [nsm]
    calc _ ≤ (Λ * h * h) ^ 2 * ‖T‖ ^ 2 := by gcongr
      _ = Λ ^ 2 * h ^ 4 * ‖T‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t3 : ‖(r * h * (n * h)) • p‖ ^ 2 ≤ Λ ^ 4 * h ^ 4 * ‖p‖ ^ 2 := by
    rw [nsm]
    calc _ ≤ (Λ * h * (Λ * h)) ^ 2 * ‖p‖ ^ 2 := by gcongr
      _ = _ := by ring
  have t4 : ‖((r * h) ^ 2 * a) • ζ‖ ^ 2 ≤ Λ ^ 4 * h ^ 4 * (‖ζ‖ ^ 2 / D) := by
    rw [nsm]
    calc _ = (r * h) ^ 4 * (a ^ 2 * ‖ζ‖ ^ 2) := by ring
      _ ≤ (Λ * h) ^ 4 * (‖ζ‖ ^ 2 / D) := by gcongr
      _ = _ := by ring
  have t5 : ‖(r * h / D) • v‖ ^ 2 ≤ Λ ^ 2 * h ^ 2 / D ^ 2 := by
    rw [nsm, hv, one_pow, mul_one, div_pow]
    calc _ ≤ (Λ * h) ^ 2 / D ^ 2 := by gcongr
      _ = _ := by ring
  have F := mul_le_mul_of_nonneg_left (f.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5)
    (by norm_num))) (by positivity : 0 ≤ 3 / h)
  have id : 3 / h * (5 * (Λ ^ 2 * h ^ 2 * ‖d‖ ^ 2 + Λ ^ 4 * h ^ 4 * ‖T‖ ^ 2 + Λ ^ 4 * h ^ 4 * ‖p‖ ^ 2 + Λ ^ 4 * h ^ 4 * (‖ζ‖ ^ 2 / D) +
      Λ ^ 2 * h ^ 2 / D ^ 2)) = 15 * (Λ ^ 2 * h * ‖d‖ ^ 2) + 15 * (Λ ^ 4 * h ^ 3 * (‖T‖ ^ 2 + ‖p‖ ^ 2 + ‖ζ‖ ^ 2 / D)) + 15 * (Λ ^ 2 * h / D ^ 2) := by
    field_simp; ring
  rw [id] at F
  have hL : h * ‖d‖ ^ 2 ≤ Λ ^ 2 * h * ‖d‖ ^ 2 := by
    have := le_mul_of_one_le_left h0.le (one_le_pow₀ (n := 2) L1)
    gcongr
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem hi_lin (a : E) : HI (stdGaussian E) (fun ξ => ⟪a, ξ⟫) 0 := by
  refine ⟨AvgGauss.integrable_poly (by fun_prop) (B := ‖a‖) (k := 1) fun x => ?_, odd_mean fun ξ => inner_neg_right a ξ⟩
  have := abs_real_inner_le_norm a x
  rw [pow_one]
  nlinarith [norm_nonneg a]

/-- **One step of the ray tracer with a partial refresh and of the reference chain.** `X, u` is the state of the ray tracer and `Y, p` the one of the
reference chain, divided by `√D`. `S` and `T` are their scores divided by `√D`. The kick has the friction `c₁² γ`, the refresh has the
friction `c₂² γ`, and the reference chain has the friction `γ`. -/
theorem one_step {γ h Λ M c₁ c₂ : ℝ} (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (ML : M ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (X Y p S T : E) (u : Dir E) (X' : E → E) (u₁ : E → Dir E) (u₂ : E → E → Dir E) (Y' p' : E → E → E)
    (hS : ‖S - T‖ ≤ Λ * (‖X - Y‖ + h / 2)) (hu : ∀ ζ, u₁ ζ = KK ((dd / (dd - 1) * h) • S + bet dd (c₁ ^ 2 * γ) h • ζ) u)
    (hu2 : ∀ ζ ξ, u₂ ζ ξ = nrm (u₁ ζ) ((u₁ ζ : E) + (c₂ * (√(2 * γ * h) / √dd)) • ξ)) (hX : ∀ ζ, X' ζ = X + (h / 2) • ((u : E) + u₁ ζ))
    (hp : ∀ ζ ξ, ‖p' ζ ξ - (p + h • T - (γ * h) • p + alp dd γ h • (c₁ • ζ + c₂ • ξ))‖ ≤
      Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖c₁ • ζ + c₂ • ξ‖ ^ 2 / dd)))
    (hY : ∀ ζ ξ, ‖Y' ζ ξ - (Y + (h / 2) • (p + p' ζ ξ))‖ ≤ Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖c₁ • ζ + c₂ • ξ‖ ^ 2 / dd))) :
    ∫⁻ ζ, ∫⁻ ξ, ENNReal.ofReal (‖X' ζ - Y' ζ ξ‖ ^ 2 + ‖(u₂ ζ ξ : E) - p' ζ ξ‖ ^ 2) ∂stdGaussian E ∂stdGaussian E ≤
      ENNReal.ofReal ((1 + c2 Λ * h) * (‖X - Y‖ ^ 2 + ‖(u : E) - p‖ ^ 2) +
        c2 Λ * h * (⟪p, T⟫ ^ 2 + (1 + ‖p‖ ^ 2) * big M (‖T‖ ^ 2) + (1 / dd + h ^ 2) * (1 + ‖S‖ ^ 8 + ‖p‖ ^ 2 + ‖T‖ ^ 2))) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have d0 : (0 : ℝ) < dd := by linarith
  have L0 : 0 ≤ Λ := by linarith
  have hu1 := norm_dir u
  obtain ⟨⟨-, n0, nL⟩, ⟨c21, r0, rL⟩⟩ := parts g0 gL hs
  have al := (alp_sq d0 g0 h0.le).2
  obtain ⟨ns1, ns2⟩ := GelPrVel.nu_sq (h := h) d2 g0 gL h0.le hs
  have na := GelPrVel.nu_alp (h := h) d2 g0 gL h0.le hs
  have b2 := GelPrVel.bet_hat (h := h) d2 g0 gL h0.le hc hs
  obtain ⟨A, hA⟩ : ∃ A, A = alp dd γ h := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = c₂ * (√(2 * γ * h) / √dd) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 1 / dd + h ^ 2 := ⟨_, rfl⟩
  have he2 : h ^ 2 ≤ e := by rw [he]; linarith [(by positivity : 0 < 1 / dd)]
  have e0 : 0 ≤ e := (sq_nonneg h).trans he2
  rw [← hν] at ns1 ns2
  simp only [← hν] at hu2
  rw [← hν, ← hA] at na
  obtain ⟨g, pg, G⟩ := GelPrVel.vel_mean hD n0 nL L1 h0 h1 b2 p S T u
    (fun ζ => p + h • T - (c₁ ^ 2 * γ * h) • p + ((1 + c₂ ^ 2 * γ * h) * (c₁ * alp dd γ h)) • ζ)
    fun ζ => by rw [sub_self, norm_zero]; positivity
  simp only [← hu, ← hA] at pg
  rw [← he] at G ⊢
  simp only [← hA] at hp
  -- the mean over the refresh
  have inner : ∀ ζ, ∫⁻ ξ, ENNReal.ofReal (‖X' ζ - Y' ζ ξ‖ ^ 2 + ‖(u₂ ζ ξ : E) - p' ζ ξ‖ ^ 2) ∂stdGaussian E ≤ ENNReal.ofReal
      ((1 + h) * ‖X - Y‖ ^ 2 + 3 * h * ‖(u : E) - p‖ ^ 2 + (1 + 169 * (Λ ^ 2 * h)) * g ζ +
        10 ^ 11 * (Λ ^ 4 * h * e * (1 + ‖p‖ ^ 2 + ‖T‖ ^ 2 + ‖ζ‖ ^ 2 / dd))) := fun ζ => by
    obtain ⟨q, hq⟩ : ∃ q, q = p + h • T - (γ * h) • p + (c₁ * A) • ζ := ⟨_, rfl⟩
    obtain ⟨f, pf, F⟩ := pr_mean hD (α := c₂ * A) L1 h0 h1 ns2 na (u₁ ζ) q
    rw [← he] at F
    have hv := norm_dir (u₁ ζ)
    have hg : ν ^ 2 * ((dd - 1) / 2) = c₂ ^ 2 * γ * h * (1 - 1 / dd) := by
      have : ν ^ 2 * ((dd - 1) / 2) = ν ^ 2 * dd * ((dd - 1) / (2 * dd)) := by field_simp
      rw [this, ns1]; field_simp
    have W := w_pt d2 g0 gL L1 h0 h1 hs hg hv p T ζ
    rw [← hA, ← hq] at W
    have g1 : 0 ≤ ν ^ 2 * ((dd - 1) / 2) ∧ ν ^ 2 * ((dd - 1) / 2) ≤ Λ * h := by
      have i0 : 0 ≤ 1 / dd := by positivity
      have i1 : 1 / dd ≤ 1 := by rw [div_le_one d0]; linarith
      have rh : 0 ≤ c₂ ^ 2 * γ * h := by positivity
      rw [hg]
      exact ⟨mul_nonneg rh (by linarith), (mul_le_of_le_one_right rh (by linarith)).trans (by gcongr)⟩
    have Q : ‖(u₁ ζ : E) - q‖ ^ 2 ≤ 2 * ‖(1 - ν ^ 2 * ((dd - 1) / 2)) • (u₁ ζ : E) - q‖ ^ 2 + 2 * (Λ ^ 2 * h ^ 2) := by
      have e1 : (u₁ ζ : E) - q = ((1 - ν ^ 2 * ((dd - 1) / 2)) • (u₁ ζ : E) - q) + (ν ^ 2 * ((dd - 1) / 2)) • (u₁ ζ : E) := by module
      have t := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((1 - ν ^ 2 * ((dd - 1) / 2)) • (u₁ ζ : E) - q) ((ν ^ 2 * ((dd - 1) / 2)) • (u₁ ζ : E))) 2
      rw [← e1] at t
      have t2 : ‖(ν ^ 2 * ((dd - 1) / 2)) • (u₁ ζ : E)‖ ^ 2 ≤ Λ ^ 2 * h ^ 2 := by
        rw [nsm, hv, one_pow, mul_one, ← mul_pow]; exact pow_le_pow_left₀ g1.1 g1.2 2
      linarith [add_sq_le (a := ‖(1 - ν ^ 2 * ((dd - 1) / 2)) • (u₁ ζ : E) - q‖) (b := ‖(ν ^ 2 * ((dd - 1) / 2)) • (u₁ ζ : E)‖)]
    have B := HB.add (HB.add (HB.add (HB.const ((1 + h) * ‖X - Y‖ ^ 2 + 3 * h * (‖(u : E) - p‖ ^ 2 + ‖(u₁ ζ : E) - q‖ ^ 2) +
      54 * (Λ ^ 2 * h ^ 3 * (‖p‖ ^ 2 + ‖T‖ ^ 2 + ‖ζ‖ ^ 2 / dd)))) (.of (hi_lin ((-(h * (c₂ * A))) • (X - Y)))))
        (HB.mul (z_one hD) (by positivity : 0 ≤ Λ * h ^ 3 + 54 * (Λ ^ 2 * h ^ 3)))) (HB.mul F (by positivity : 0 ≤ 1 + h))
    have z0 : 0 ≤ ‖ζ‖ ^ 2 / dd := by positivity
    have N := num_in (Xd := ‖X - Y‖ ^ 2) (V := ‖(u : E) - p‖ ^ 2) d0 L1 h0 h1 he (sq_nonneg ‖p‖) (sq_nonneg ‖T‖) z0 (sq_nonneg _) (sq_nonneg _) Q W
      (by linarith)
    refine B.lint (fun ξ => by positivity) (fun ξ => ?_) (N.trans ?_)
    · -- the bound for fixed vectors
      obtain ⟨z, hz⟩ : ∃ z, z = ‖p‖ ^ 2 + ‖T‖ ^ 2 + (‖ζ‖ ^ 2 / dd + ‖ξ‖ ^ 2 / dd) := ⟨_, rfl⟩
      have sq : ∀ {x : E}, ‖x‖ ≤ Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖c₁ • ζ + c₂ • ξ‖ ^ 2 / dd)) → ‖x‖ ^ 2 ≤ 3 * (Λ ^ 2 * h ^ 4 * z) := fun {x} hx => by
        have s := sq_three ‖p‖ ‖T‖ (√(‖c₁ • ζ + c₂ • ξ‖ ^ 2 / dd))
        rw [sq_sqrt (by positivity)] at s
        have c : ‖c₁ • ζ + c₂ • ξ‖ ^ 2 / dd ≤ ‖ζ‖ ^ 2 / dd + ‖ξ‖ ^ 2 / dd := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (comb_le hs ζ ξ) d0.le
        calc _ ≤ (Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖c₁ • ζ + c₂ • ξ‖ ^ 2 / dd))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
          _ = Λ ^ 2 * h ^ 4 * (‖p‖ + ‖T‖ + √(‖c₁ • ζ + c₂ • ξ‖ ^ 2 / dd)) ^ 2 := by ring
          _ ≤ Λ ^ 2 * h ^ 4 * (3 * z) := by rw [hz]; gcongr; linarith
          _ = _ := by ring
      have R1 := sq (hp ζ ξ)
      have R2 := sq (hY ζ ξ)
      obtain ⟨ρ₁, h₁⟩ : ∃ ρ, ρ = p' ζ ξ - (p + h • T - (γ * h) • p + A • (c₁ • ζ + c₂ • ξ)) := ⟨_, rfl⟩
      obtain ⟨ρ₂, h₂⟩ : ∃ ρ, ρ = Y' ζ ξ - (Y + (h / 2) • (p + p' ζ ξ)) := ⟨_, rfl⟩
      rw [← h₁] at R1
      rw [← h₂] at R2
      have ep : p' ζ ξ = q + (c₂ * A) • ξ + ρ₁ := by rw [h₁, hq]; module
      have eY : Y' ζ ξ = Y + (h / 2) • (p + p' ζ ξ) + ρ₂ := by rw [h₂]; abel
      have ev : (u₂ ζ ξ : E) - p' ζ ξ = ((u₂ ζ ξ : E) - (q + (c₂ * A) • ξ)) + 0 + (-ρ₁) := by rw [ep]; module
      have ex : X' ζ - Y' ζ ξ = (X - Y) + (-(h / 2 * (c₂ * A))) • ξ +
          ((h / 2) • ((u : E) - p) + (h / 2) • ((u₁ ζ : E) - q) + (-(h / 2)) • ρ₁ + (-ρ₂)) := by rw [eY, ep, hX]; module
      have y1 := young h0 h1 ((u₂ ζ ξ : E) - (q + (c₂ * A) • ξ)) 0 (-ρ₁)
      have y2 := young h0 h1 (X - Y) ((-(h / 2 * (c₂ * A))) • ξ)
        ((h / 2) • ((u : E) - p) + (h / 2) • ((u₁ ζ : E) - q) + (-(h / 2)) • ρ₁ + (-ρ₂))
      have n4 := norm_four ((h / 2) • ((u : E) - p)) ((h / 2) • ((u₁ ζ : E) - q)) ((-(h / 2)) • ρ₁) (-ρ₂)
      rw [← ev, inner_zero_right, norm_zero, norm_neg] at y1
      rw [← ex, real_inner_smul_right, nsm] at y2
      rw [nsm, nsm, nsm, norm_neg] at n4
      have pf1 := pf ξ
      rw [← hu2] at pf1
      have k1 : 3 / h * ‖ρ₁‖ ^ 2 ≤ 9 * (Λ ^ 2 * h ^ 3 * z) := by
        calc _ ≤ 3 / h * (3 * (Λ ^ 2 * h ^ 4 * z)) := by gcongr
          _ = _ := by field_simp; ring
      have z1 : 0 ≤ z := by rw [hz]; positivity
      have k2 : 3 / h * ‖(h / 2) • ((u : E) - p) + (h / 2) • ((u₁ ζ : E) - q) + (-(h / 2)) • ρ₁ + (-ρ₂)‖ ^ 2 ≤
          3 * h * (‖(u : E) - p‖ ^ 2 + ‖(u₁ ζ : E) - q‖ ^ 2) + 45 * (Λ ^ 2 * h ^ 3 * z) := by
        have j : h ^ 2 * (3 * (Λ ^ 2 * h ^ 4 * z)) ≤ 1 * (3 * (Λ ^ 2 * h ^ 4 * z)) := by
          have : h ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
          gcongr
        have j1 := mul_le_mul_of_nonneg_left R1 (sq_nonneg h)
        calc _ ≤ 3 / h * (h ^ 2 * (‖(u : E) - p‖ ^ 2 + ‖(u₁ ζ : E) - q‖ ^ 2) + 15 * (Λ ^ 2 * h ^ 4 * z)) := by
              refine mul_le_mul_of_nonneg_left (n4.trans ?_) (by positivity)
              linarith
          _ = _ := by field_simp; ring
      have k3 : 2 * ((-(h / 2 * (c₂ * A))) ^ 2 * ‖ξ‖ ^ 2) ≤ Λ * h ^ 3 * (‖ξ‖ ^ 2 / dd) := by
        have m1 : c₂ ^ 2 * (A ^ 2 * dd) ≤ 1 * (2 * (Λ * h)) :=
          mul_le_mul c21 ((by rw [hA]; exact al : A ^ 2 * dd ≤ 2 * (γ * h)).trans (by gcongr)) (by positivity) zero_le_one
        calc _ = h ^ 2 / 2 * (c₂ ^ 2 * (A ^ 2 * dd)) * (‖ξ‖ ^ 2 / dd) := by field_simp
          _ ≤ h ^ 2 / 2 * (1 * (2 * (Λ * h))) * (‖ξ‖ ^ 2 / dd) := by gcongr
          _ = _ := by ring
      have k4 := mul_le_mul_of_nonneg_left pf1 (by positivity : 0 ≤ 1 + h)
      have k5 : ⟪(-(h * (c₂ * A))) • (X - Y), ξ⟫ = 2 * (-(h / 2 * (c₂ * A)) * ⟪X - Y, ξ⟫) := by rw [real_inner_smul_left]; ring
      beta_reduce
      rw [k5]
      rw [hz] at k1 k2
      linarith
    · have := mul_le_mul_of_nonneg_left (pg ζ) (by positivity : 0 ≤ 1 + 169 * (Λ ^ 2 * h))
      linarith
  refine (lintegral_mono inner).trans ?_
  -- the mean over the kick
  have hsq : ‖S - T‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖X - Y‖ ^ 2 + Λ ^ 2 * h ^ 2 / 2 := by
    calc _ ≤ (Λ * (‖X - Y‖ + h / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Λ ^ 2 * (‖X - Y‖ + h / 2) ^ 2 := by ring
      _ ≤ Λ ^ 2 * (2 * (‖X - Y‖ ^ 2 + (h / 2) ^ 2)) := by gcongr; exact add_sq_le
      _ = _ := by ring
  have hq : ⟪(u : E), S⟫ ^ 2 ≤ 3 * (‖S - T‖ ^ 2 + ‖(u : E) - p‖ ^ 2 * ‖T‖ ^ 2 + ⟪p, T⟫ ^ 2) := by
    have e1 : ⟪(u : E), S⟫ = ⟪(u : E), S - T⟫ + ⟪(u : E) - p, T⟫ + ⟪p, T⟫ := by rw [inner_sub_right, inner_sub_left]; ring
    have i1 := sq_le hu1 (S - T)
    have i2 : ⟪(u : E) - p, T⟫ ^ 2 ≤ ‖(u : E) - p‖ ^ 2 * ‖T‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    rw [e1]
    exact (sq_three _ _ _).trans (by gcongr)
  have dV : ‖(u : E) - p‖ ^ 2 ≤ 2 + 2 * ‖p‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u : E) p) 2
    rw [hu1] at this
    nlinarith [sq_nonneg (1 - ‖p‖)]
  have hT : ‖(u : E) - p‖ ^ 2 * ‖T‖ ^ 2 ≤ 4 * Λ * ‖(u : E) - p‖ ^ 2 + (2 + 2 * ‖p‖ ^ 2) * big M (‖T‖ ^ 2) := by
    unfold big
    split_ifs with c
    · have := mul_le_mul_of_nonneg_right dV (sq_nonneg ‖T‖)
      have : 0 ≤ 4 * Λ * ‖(u : E) - p‖ ^ 2 := by positivity
      linarith
    · have : ‖T‖ ^ 2 ≤ 4 * Λ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖(u : E) - p‖)]
  have O := HB.add (HB.add (HB.const ((1 + h) * ‖X - Y‖ ^ 2 + 3 * h * ‖(u : E) - p‖ ^ 2)) (HB.mul G (by positivity : 0 ≤ 1 + 169 * (Λ ^ 2 * h))))
    (HB.mul (HB.add (HB.const (1 + ‖p‖ ^ 2 + ‖T‖ ^ 2)) (z_one hD)) (by positivity : 0 ≤ 10 ^ 11 * (Λ ^ 4 * h * e)))
  have g00 : ∀ ζ, 0 ≤ g ζ := fun ζ => (sq_nonneg _).trans (pg ζ)
  refine O.lint (fun ζ => by have := g00 ζ; positivity) (fun ζ => le_of_eq (by ring)) (le_trans (le_of_eq (by ring))
    (num_out (P := ‖p‖ ^ 2) (T := ‖T‖ ^ 2) (S8 := ‖S‖ ^ 8) L1 h0 h1 he2 (sq_nonneg ‖p‖) (sq_nonneg ‖T‖) (by positivity) (sq_nonneg ‖X - Y‖) (sq_nonneg ‖(u : E) - p‖)
      (sq_nonneg ‖S - T‖) (sq_nonneg _) (big_nonneg (sq_nonneg _)) hsq hq hT))

end RTS.GelPrStep
