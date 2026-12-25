import RTS.LargeData.AllTimes.LongLangevinDefinitions
import RTS.LargeData.AllTimes.EquilibriumSmallTerms
/-!
# The error of one step in equilibrium (paper: `thm:long-langevin`)

`J_mean`: under the law `π ⊗ N(0, I)`, which the reference chain keeps, the error term `LngDefs.J` of the order `q` has a mean of at most
`mJ M q r (1/D + h²)^q`. The constant contains only `M` and the two exponents.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.LngMean
open GelScore LngDefs LngMom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem two_pow {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (n : ℕ) : (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ n ≤ (2 * b) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * b ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · calc (a + b) ^ n ≤ (2 * a) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * a ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

theorem four_pow {a b c d : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (n : ℕ) :
    (a + b + c + d) ^ n ≤ 4 ^ n * (a ^ n + b ^ n + c ^ n + d ^ n) := by
  have h1 := two_pow (add_nonneg a0 b0) (add_nonneg c0 d0) n
  have h2 := two_pow a0 b0 n
  have h3 := two_pow c0 d0 n
  have e : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  calc (a + b + c + d) ^ n = (a + b + (c + d)) ^ n := by rw [add_assoc (a + b)]
    _ ≤ 2 ^ n * ((a + b) ^ n + (c + d) ^ n) := h1
    _ ≤ 2 ^ n * (2 ^ n * (a ^ n + b ^ n) + 2 ^ n * (c ^ n + d ^ n)) := by gcongr
    _ = _ := by rw [e]; ring

/-- The constant of `J_mean`. -/
noncomputable def mJ (M : ℝ) (q r : ℕ) : ℝ :=
  4 ^ (2 * q) * (1 + 8 * (2 * (2 * q))! * (2 * q)! * (2 * M) ^ (2 * q) + 4 * (2 * (2 * q))! * 16 ^ (2 * q) + 2 * (2 * q)! * (4 * M) ^ (2 * q)) +
    4 ^ (2 * r) * (2 + 2 * ((2 * r)! * (2 * M) ^ (2 * r)) + 2 * ((2 * r)! * 2 ^ (2 * r)))

theorem mJ_pos (M0 : 0 ≤ M) (q r : ℕ) : 0 < mJ M q r := by unfold mJ; positivity

/-- **The error of one step in equilibrium** is of the order `(1/D + h²)^q`. -/
theorem J_mean (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (q r : ℕ) :
    ∫⁻ w, ENNReal.ofReal (J s M h q r w) ∂(law U).prod (stdGaussian E) ≤ ENNReal.ofReal (mJ M q r * (1 / dd + h ^ 2) ^ q) := by
  have M0 := T.M0
  have cs := T.cont
  haveI := T.prob
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨e, he⟩ : ∃ e, e = 1 / dd + h ^ 2 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have de : ∀ k : ℕ, 1 / dd ^ k ≤ e ^ k := fun k => by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) (by rw [he]; nlinarith [sq_nonneg h]) k
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ (2 * q) / e ^ q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 4 ^ (2 * r) * e ^ q := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  -- the parts
  obtain ⟨f1, hf1⟩ : ∃ f : E × E → ℝ, f = fun w => (⟪w.2, s w.1⟫ / dd) ^ (2 * (2 * q)) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f : E → ℝ, f = fun v => (1 - ‖v‖ ^ 2 / dd) ^ (2 * (2 * q)) := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f : E → ℝ, f = fun x => max (‖s x‖ ^ 2 / dd - 2 * M) 0 ^ (2 * q) := ⟨_, rfl⟩
  obtain ⟨f4, hf4⟩ : ∃ f : E → ℝ, f = fun x => (‖s x‖ ^ 2 / dd) ^ (2 * r) := ⟨_, rfl⟩
  obtain ⟨f5, hf5⟩ : ∃ f : E → ℝ, f = fun v => (‖v‖ ^ 2 / dd) ^ (2 * r) := ⟨_, rfl⟩
  have m1 : Measurable f1 := by rw [hf1]; fun_prop
  have m2 : Measurable f2 := by rw [hf2]; fun_prop
  have m3 : Measurable f3 := by rw [hf3]; fun_prop
  have m4 : Measurable f4 := by rw [hf4]; fun_prop
  have m5 : Measurable f5 := by rw [hf5]; fun_prop
  have p1 : ∀ w, 0 ≤ f1 w := fun w => by rw [hf1]; exact (even_two_mul _).pow_nonneg _
  have p2 : ∀ w, 0 ≤ f2 w := fun w => by rw [hf2]; exact (even_two_mul _).pow_nonneg _
  have p3 : ∀ w, 0 ≤ f3 w := fun w => by rw [hf3]; positivity
  have p4 : ∀ w, 0 ≤ f4 w := fun w => by rw [hf4]; positivity
  have p5 : ∀ w, 0 ≤ f5 w := fun w => by rw [hf5]; positivity
  have pt : ∀ w, J s M h q r w ≤ A * (e ^ (2 * q) + f1 w + f2 w.2 + f3 w.1) + B * (2 + f4 w.1 + f5 w.2) := fun w => by
    have a : err s M h w ^ (2 * q) ≤ 4 ^ (2 * q) * (e ^ (2 * q) + f1 w + f2 w.2 + f3 w.1) := by
      have := four_pow e0.le (sq_nonneg (⟪w.2, s w.1⟫ / dd)) (sq_nonneg (1 - ‖w.2‖ ^ 2 / dd)) (le_max_right (‖s w.1‖ ^ 2 / dd - 2 * M) 0) (2 * q)
      rw [← pow_mul, ← pow_mul] at this
      have ee : err s M h w = e + (⟪w.2, s w.1⟫ / dd) ^ 2 + (1 - ‖w.2‖ ^ 2 / dd) ^ 2 + max (‖s w.1‖ ^ 2 / dd - 2 * M) 0 := by rw [err, he]; ring
      rw [ee, hf1, hf2, hf3]; exact this
    have b : siz s w ^ (2 * r) ≤ 4 ^ (2 * r) * (2 + f4 w.1 + f5 w.2) := by
      have := four_pow zero_le_one (by positivity : 0 ≤ ‖s w.1‖ ^ 2 / dd) (by positivity : 0 ≤ ‖w.2‖ ^ 2 / dd) zero_le_one (2 * r)
      have s0 := zero_le_one.trans (siz_one s w)
      refine (pow_le_pow_left₀ s0 (by unfold siz; linarith : siz s w ≤ 1 + ‖s w.1‖ ^ 2 / dd + ‖w.2‖ ^ 2 / dd + 1) _).trans (this.trans (le_of_eq ?_))
      rw [hf4, hf5, one_pow]; ring
    have c : J s M h q r w ≤ err s M h w ^ (2 * q) / e ^ q + e ^ q * siz s w ^ (2 * r) := by
      obtain ⟨x, hx⟩ : ∃ x, x = err s M h w ^ q := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = siz s w ^ r := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, t = e ^ q := ⟨_, rfl⟩
      have t0 : 0 < t := by rw [ht]; positivity
      rw [J, mul_comm 2 q, mul_comm 2 r, pow_mul, pow_mul, ← hx, ← hy, ← ht]
      have x0 : 0 ≤ x := by rw [hx]; exact pow_nonneg (err_nonneg s M h w) _
      have y0 : 0 ≤ y := by rw [hy]; exact pow_nonneg (zero_le_one.trans (siz_one s w)) _
      have k : x ^ 2 / t + t * y ^ 2 - x * y = ((x - t * y) ^ 2 + t * (x * y)) / t := by field_simp; ring
      have : 0 ≤ x ^ 2 / t + t * y ^ 2 - x * y := by rw [k]; positivity
      linarith
    calc _ ≤ _ := c
      _ ≤ 4 ^ (2 * q) * (e ^ (2 * q) + f1 w + f2 w.2 + f3 w.1) / e ^ q + e ^ q * (4 ^ (2 * r) * (2 + f4 w.1 + f5 w.2)) := by gcongr
      _ = _ := by rw [hA, hB]; ring
  have g1 := cross_mom T hD (2 * q)
  have g2 := chi_mom hD (2 * q)
  have g3 := over_mom T hD (2 * q)
  have g4 := mom T hD (2 * r)
  have g5 := gauss_mom hD (2 * r)
  rw [show (fun w : E × E => ENNReal.ofReal ((⟪w.2, s w.1⟫ / dd) ^ (2 * (2 * q)))) = fun w => ENNReal.ofReal (f1 w) by rw [hf1]] at g1
  rw [show (fun v : E => ENNReal.ofReal ((1 - ‖v‖ ^ 2 / dd) ^ (2 * (2 * q)))) = fun v => ENNReal.ofReal (f2 v) by rw [hf2]] at g2
  rw [show (fun x : E => ENNReal.ofReal (max (‖s x‖ ^ 2 / dd - 2 * M) 0 ^ (2 * q))) = fun x => ENNReal.ofReal (f3 x) by rw [hf3]] at g3
  rw [show (fun x : E => ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ (2 * r))) = fun x => ENNReal.ofReal (f4 x) by rw [hf4]] at g4
  rw [show (fun v : E => ENNReal.ofReal ((‖v‖ ^ 2 / dd) ^ (2 * r))) = fun v => ENNReal.ofReal (f5 v) by rw [hf5]] at g5
  have mf : MeasurePreserving Prod.fst ((law U).prod (stdGaussian E)) (law U) := measurePreserving_fst
  have ms : MeasurePreserving Prod.snd ((law U).prod (stdGaussian E)) (stdGaussian E) := measurePreserving_snd
  have i2 : ∫⁻ w : E × E, ENNReal.ofReal (f2 w.2) ∂(law U).prod (stdGaussian E) = ∫⁻ v, ENNReal.ofReal (f2 v) ∂stdGaussian E :=
    ms.lintegral_comp m2.ennreal_ofReal
  have i3 : ∫⁻ w : E × E, ENNReal.ofReal (f3 w.1) ∂(law U).prod (stdGaussian E) = ∫⁻ x, ENNReal.ofReal (f3 x) ∂law U :=
    mf.lintegral_comp m3.ennreal_ofReal
  have i4 : ∫⁻ w : E × E, ENNReal.ofReal (f4 w.1) ∂(law U).prod (stdGaussian E) = ∫⁻ x, ENNReal.ofReal (f4 x) ∂law U :=
    mf.lintegral_comp m4.ennreal_ofReal
  have i5 : ∫⁻ w : E × E, ENNReal.ofReal (f5 w.2) ∂(law U).prod (stdGaussian E) = ∫⁻ v, ENNReal.ofReal (f5 v) ∂stdGaussian E :=
    ms.lintegral_comp m5.ennreal_ofReal
  have n1 := m1.ennreal_ofReal
  have n2 : Measurable fun w : E × E => ENNReal.ofReal (f2 w.2) := (m2.comp measurable_snd).ennreal_ofReal
  have n3 : Measurable fun w : E × E => ENNReal.ofReal (f3 w.1) := (m3.comp measurable_fst).ennreal_ofReal
  have n4 : Measurable fun w : E × E => ENNReal.ofReal (f4 w.1) := (m4.comp measurable_fst).ennreal_ofReal
  have n5 : Measurable fun w : E × E => ENNReal.ofReal (f5 w.2) := (m5.comp measurable_snd).ennreal_ofReal
  have k1 : Measurable fun w : E × E => ENNReal.ofReal (e ^ (2 * q)) + ENNReal.ofReal (f1 w) := measurable_const.add n1
  have k2 : Measurable fun w : E × E => ENNReal.ofReal (e ^ (2 * q)) + ENNReal.ofReal (f1 w) + ENNReal.ofReal (f2 w.2) := k1.add n2
  have k3 : Measurable fun w : E × E => ENNReal.ofReal (e ^ (2 * q)) + ENNReal.ofReal (f1 w) + ENNReal.ofReal (f2 w.2) + ENNReal.ofReal (f3 w.1) :=
    k2.add n3
  have k4 : Measurable fun w : E × E => ENNReal.ofReal 2 + ENNReal.ofReal (f4 w.1) := measurable_const.add n4
  have k5 : Measurable fun w : E × E => ENNReal.ofReal 2 + ENNReal.ofReal (f4 w.1) + ENNReal.ofReal (f5 w.2) := k4.add n5
  have pt' : ∀ w, ENNReal.ofReal (J s M h q r w) ≤
      ENNReal.ofReal A * (ENNReal.ofReal (e ^ (2 * q)) + ENNReal.ofReal (f1 w) + ENNReal.ofReal (f2 w.2) + ENNReal.ofReal (f3 w.1)) +
        ENNReal.ofReal B * (ENNReal.ofReal 2 + ENNReal.ofReal (f4 w.1) + ENNReal.ofReal (f5 w.2)) := fun w => by
    have a1 := p1 w
    have a2 := p2 w.2
    have a3 := p3 w.1
    have a4 := p4 w.1
    have a5 := p5 w.2
    rw [← ENNReal.ofReal_add (by positivity) a1, ← ENNReal.ofReal_add (by positivity) a2, ← ENNReal.ofReal_add (by positivity) a3,
      ← ENNReal.ofReal_add zero_le_two a4, ← ENNReal.ofReal_add (by positivity) a5, ← ENNReal.ofReal_mul A0, ← ENNReal.ofReal_mul B0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pt w)
  refine (lintegral_mono pt').trans ?_
  rw [lintegral_add_left (k3.const_mul _), lintegral_const_mul _ k3, lintegral_const_mul _ k5, lintegral_add_left k2, lintegral_add_left k1,
    lintegral_add_left measurable_const, lintegral_add_left k4, lintegral_add_left measurable_const, i2, i3, i4, i5, lintegral_const, lintegral_const,
    measure_univ, mul_one, mul_one]
  refine (add_le_add (mul_le_mul_right (add_le_add (add_le_add (add_le_add le_rfl g1) g2) g3) _)
    (mul_le_mul_right (add_le_add (add_le_add le_rfl g4) g5) _)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul A0, ← ENNReal.ofReal_mul B0,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← he]
  refine ENNReal.ofReal_le_ofReal ?_
  have dq := de (2 * q)
  have c1 : 8 * (2 * (2 * q))! * (2 * q)! * (2 * M) ^ (2 * q) / dd ^ (2 * q) ≤ 8 * (2 * (2 * q))! * (2 * q)! * (2 * M) ^ (2 * q) * e ^ (2 * q) := by
    rw [div_eq_mul_one_div]; gcongr
  have c2 : 4 * (2 * (2 * q))! * 16 ^ (2 * q) / dd ^ (2 * q) ≤ 4 * (2 * (2 * q))! * 16 ^ (2 * q) * e ^ (2 * q) := by
    rw [div_eq_mul_one_div]; gcongr
  have c3 : 2 * (2 * q)! * (4 * M) ^ (2 * q) / dd ^ (2 * q) ≤ 2 * (2 * q)! * (4 * M) ^ (2 * q) * e ^ (2 * q) := by
    rw [div_eq_mul_one_div]; gcongr
  calc _ ≤ A * (e ^ (2 * q) + 8 * (2 * (2 * q))! * (2 * q)! * (2 * M) ^ (2 * q) * e ^ (2 * q) + 4 * (2 * (2 * q))! * 16 ^ (2 * q) * e ^ (2 * q) +
        2 * (2 * q)! * (4 * M) ^ (2 * q) * e ^ (2 * q)) + B * (2 + 2 * ((2 * r)! * (2 * M) ^ (2 * r)) + 2 * ((2 * r)! * 2 ^ (2 * r))) := by gcongr
    _ = _ := by
      rw [hA, hB, mJ, show e ^ (2 * q) = e ^ q * e ^ q by rw [← pow_add]; congr 1; ring]
      field_simp

end RTS.LngMean
