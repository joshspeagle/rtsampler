import RTS.Collapse.LimitProcess.EulerSchemes

/-!
# Euler schemes with different step sizes (tool for `thm:aniso`)

`fro_iter`: `m` steps of size `δ` with frozen coefficients have the law of one step of size `m δ`.
`cauchy`: for Lipschitz test functions the averages of two Euler schemes with steps `h` and `h'` differ by at most
`C (√h + √h' + √|n h - n' h'|)`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

set_option linter.unusedSectionVars false

namespace RTS.AnisoCauchy

open AnisoCompare AnisoEuler Reference

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  {g : H → E →L[ℝ] H} {b : H → H} {Λ : ℝ}

/-- The averaged Euler step. -/
noncomputable def Eu (g : H → E →L[ℝ] H) (b : H → H) (h : ℝ) : (H → ℝ) → H → ℝ := Op (stdGaussian E) (eul g b h)

/-- `m` steps with frozen coefficients have the law of one step of size `m δ`. -/
theorem fro_iter (C : Coef g b Λ) {δ : ℝ} (δ0 : 0 ≤ δ) {φ : H → ℝ} {B : ℝ} (hφ : Bd φ B) (m : ℕ) (x x₀ : H) :
    (Op (stdGaussian E) (fro g b δ))^[m] (fun p => φ p.1) (x, x₀) =
      ∫ ζ, φ (x + (m * δ) • b x₀ + √(m * δ) • g x₀ ζ) ∂stdGaussian E := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have e1 : Op (stdGaussian E) (fro g b δ) ((Op (stdGaussian E) (fro g b δ))^[m] fun p => φ p.1) (x, x₀) =
        ∫ ω, ∫ ζ, φ ((x + δ • b x₀ + √δ • g x₀ ω) + (m * δ) • b x₀ + √(m * δ) • g x₀ ζ) ∂stdGaussian E ∂stdGaussian E := by
      unfold Op at ih ⊢
      exact integral_congr_ae (.of_forall fun ω => ih _)
    set G : E → ℝ := fun ξ => φ (x + ((m + 1 : ℕ) * δ) • b x₀ + g x₀ ξ) with hG
    have mG : Measurable G := hφ.meas.comp (by fun_prop)
    have e2 : ∀ ω ζ : E, φ ((x + δ • b x₀ + √δ • g x₀ ω) + (m * δ) • b x₀ + √(m * δ) • g x₀ ζ) =
        G (√δ • ω + √(m * δ) • ζ) := fun ω ζ => by
      simp only [hG]
      congr 1
      rw [map_add, map_smul, map_smul]
      push_cast
      module
    have mF : Measurable fun p : E × E => G (√δ • p.1 + √(m * δ) • p.2) := mG.comp (by fun_prop)
    have iF : Integrable (fun p : E × E => G (√δ • p.1 + √(m * δ) • p.2)) ((stdGaussian E).prod (stdGaussian E)) :=
      Integrable.of_bound mF.aestronglyMeasurable B (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hφ.bd _)
    have hc : √((m + 1 : ℕ) * δ) ^ 2 = √δ ^ 2 + √(m * δ) ^ 2 := by
      rw [sq_sqrt (by positivity), sq_sqrt δ0, sq_sqrt (by positivity)]; push_cast; ring
    rw [e1]
    simp only [e2]
    rw [← integral_prod (fun p : E × E => G (√δ • p.1 + √(m * δ) • p.2)) iF,
      ← integral_map (φ := fun p : E × E => √δ • p.1 + √(m * δ) • p.2) (by fun_prop) mG.aestronglyMeasurable,
      gauss_add hc, gauss, integral_map (by fun_prop) mG.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [hG, map_smul]

/-- One step of size `h` against `m` steps of size `h / m`. -/
theorem coarse (C : Coef g b Λ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {m : ℕ} (hm : 0 < m) {φ ψ : H → ℝ} {B B' : ℝ}
    (hφ : Bd φ B) (hψ : Bd ψ B') {α β : ℝ} (α0 : 0 ≤ α) (hd : ∀ x y, |φ x - ψ y| ≤ α * ‖x - y‖ ^ 2 + β) (x y : H) :
    |Eu g b h φ x - (Eu g b (h / m))^[m] ψ y| ≤
      α * ((1 + cst (Module.finrank ℝ E) Λ * (h / m)) ^ m * (‖x - y‖ ^ 2 + cst (Module.finrank ℝ E) Λ ^ 2 * h ^ 2)) + β := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  generalize hκ : cst (Module.finrank ℝ E) Λ = κ at *
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = h / m := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1 := by rw [hδ, div_le_one m0]; linarith
  have mδ : (m : ℝ) * δ = h := by rw [hδ]; field_simp
  have κδ : 0 ≤ κ * δ := by positivity
  have hφ' : Bd (fun p : H × H => φ p.1) B := ⟨hφ.meas.comp measurable_fst, fun p => hφ.bd _⟩
  have key := compare_seq (ν := stdGaussian E) (C.meas_fro δ) (C.meas_eul δ) hφ' hψ (S := fun _ => Set.univ)
    (fun _ _ _ _ => Set.mem_univ _)
    (W := fun n p y => (1 + κ * δ) ^ n * (‖p.1 - y‖ ^ 2 + n * (κ * δ) * ‖p.1 - p.2‖ ^ 2 + n ^ 2 * (κ * δ) ^ 2)) α0
    (fun n p y _ => by
      obtain ⟨i1, b1⟩ := C.fine1 δ0 δ1 p y
      obtain ⟨i2, b2⟩ := Coef.still (E := E) C.nn (C.bb p.2) (C.gb p.2) δ0 δ1 p.1 p.2
      rw [hκ] at b1 b2
      have i2' : Integrable (fun ζ => n * (κ * δ) * ‖(fro g b δ p ζ).1 - (fro g b δ p ζ).2‖ ^ 2) (stdGaussian E) :=
        i2.const_mul _
      have i3 : Integrable (fun ζ => ‖(fro g b δ p ζ).1 - eul g b δ y ζ‖ ^ 2 +
          n * (κ * δ) * ‖(fro g b δ p ζ).1 - (fro g b δ p ζ).2‖ ^ 2) (stdGaussian E) := i1.add i2'
      refine ⟨(i3.add (integrable_const _)).const_mul _, ?_⟩
      rw [integral_const_mul, integral_add i3 (integrable_const _), integral_add i1 i2', integral_const_mul,
        integral_const, probReal_univ, one_smul]
      have b2' : ∫ ζ, ‖(fro g b δ p ζ).1 - (fro g b δ p ζ).2‖ ^ 2 ∂stdGaussian E ≤ _ := b2
      have a1 : 0 ≤ ‖p.1 - y‖ ^ 2 := by positivity
      have a2 : 0 ≤ ‖p.1 - p.2‖ ^ 2 := by positivity
      have n0 : (0 : ℝ) ≤ n := by positivity
      have t1 := mul_le_mul_of_nonneg_left b2' (by positivity : 0 ≤ (n : ℝ) * (κ * δ))
      have t2 : ∫ ζ, ‖(fro g b δ p ζ).1 - eul g b δ y ζ‖ ^ 2 ∂stdGaussian E +
          n * (κ * δ) * ∫ ζ, ‖(fro g b δ p ζ).1 - (fro g b δ p ζ).2‖ ^ 2 ∂stdGaussian E + n ^ 2 * (κ * δ) ^ 2 ≤
          (1 + κ * δ) * (‖p.1 - y‖ ^ 2 + (n + 1) * (κ * δ) * ‖p.1 - p.2‖ ^ 2 + (n + 1) ^ 2 * (κ * δ) ^ 2) := by
        have s1 : 0 ≤ κ * δ * (κ * δ) * ‖p.1 - p.2‖ ^ 2 := by positivity
        have s2 : 0 ≤ κ * δ * ((n + 1) ^ 2 * (κ * δ) ^ 2) := by positivity
        have s3 : 0 ≤ (n + 1 : ℝ) * (κ * δ) ^ 2 := by positivity
        nlinarith
      have t3 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ (1 + κ * δ) ^ n)
      push_cast
      rw [pow_succ (1 + κ * δ) n]
      linarith) (β := β) (fun p _ y => by simpa using hd p.1 y) m (x, x) trivial y
  rw [fro_iter C δ0.le hφ m x x, mδ] at key
  rw [← hδ]
  have e : (m : ℝ) ^ 2 * (κ * δ) ^ 2 = κ ^ 2 * h ^ 2 := by rw [← mδ]; ring
  simp only [sub_self, norm_zero] at key
  rw [e] at key
  have e2 : (‖x - y‖ ^ 2 + m * (κ * δ) * 0 ^ 2 + κ ^ 2 * h ^ 2) = ‖x - y‖ ^ 2 + κ ^ 2 * h ^ 2 := by ring
  rw [e2] at key
  exact key

theorem Eu_bd (C : Coef g b Λ) (h : ℝ) {φ : H → ℝ} {B : ℝ} (hφ : Bd φ B) (n : ℕ) : Bd ((Eu g b h)^[n] φ) B :=
  hφ.iter (C.meas_eul h) n

/-- `n` steps of size `h` against `m n` steps of size `h / m`. -/
theorem nested (C : Coef g b Λ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {m : ℕ} (hm : 0 < m) {φ ψ : H → ℝ} {B B' : ℝ}
    (hφ : Bd φ B) (hψ : Bd ψ B') {α β : ℝ} (α0 : 0 ≤ α) (hd : ∀ x y, |φ x - ψ y| ≤ α * ‖x - y‖ ^ 2 + β) (n : ℕ) :
    ∀ x y, |(Eu g b h)^[n] φ x - (Eu g b (h / m))^[m * n] ψ y| ≤
      α * (((1 + cst (Module.finrank ℝ E) Λ * (h / m)) ^ m) ^ n *
        (‖x - y‖ ^ 2 + n * (cst (Module.finrank ℝ E) Λ ^ 2 * h ^ 2))) + β := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have q1 : 1 ≤ (1 + cst (Module.finrank ℝ E) Λ * (h / m)) ^ m := one_le_pow₀ (by
    have : 0 ≤ cst (Module.finrank ℝ E) Λ * (h / m) := by positivity
    linarith)
  induction n with
  | zero => intro x y; simpa using hd x y
  | succ n ih =>
    intro x y
    have key := coarse C h0 h1 hm (Eu_bd C h hφ n) (Eu_bd C (h / m) hψ (m * n))
      (α := α * ((1 + cst (Module.finrank ℝ E) Λ * (h / m)) ^ m) ^ n)
      (β := α * (((1 + cst (Module.finrank ℝ E) Λ * (h / m)) ^ m) ^ n * (n * (cst (Module.finrank ℝ E) Λ ^ 2 * h ^ 2))) + β)
      (by positivity) (fun x y => (ih x y).trans (le_of_eq (by ring))) x y
    rw [Function.iterate_succ_apply', show m * (n + 1) = m + m * n by ring, Function.iterate_add_apply]
    refine key.trans ?_
    generalize (1 + cst (Module.finrank ℝ E) Λ * (h / m)) ^ m = q at *
    have s0 : 0 ≤ α * q ^ n * (n * (cst (Module.finrank ℝ E) Λ ^ 2 * h ^ 2)) := by positivity
    have s1 : α * q ^ n * (n * (cst (Module.finrank ℝ E) Λ ^ 2 * h ^ 2)) ≤
        α * q ^ n * (n * (cst (Module.finrank ℝ E) Λ ^ 2 * h ^ 2)) * q := le_mul_of_one_le_right s0 q1
    push_cast
    rw [show q ^ (n + 1) = q ^ n * q from pow_succ q n]
    linarith

/-- The same number of steps of two sizes `k ≤ h`. -/
theorem change_iter (C : Coef g b Λ) {h k : ℝ} (k0 : 0 < k) (kh : k ≤ h) (h1 : h ≤ 1) {φ ψ : H → ℝ} {B B' : ℝ}
    (hφ : Bd φ B) (hψ : Bd ψ B') {α β : ℝ} (α0 : 0 ≤ α) (hd : ∀ x y, |φ x - ψ y| ≤ α * ‖x - y‖ ^ 2 + β) (n : ℕ) (x y : H) :
    |(Eu g b h)^[n] φ x - (Eu g b k)^[n] ψ y| ≤ α * (1 + cst (Module.finrank ℝ E) Λ * h) ^ n *
      (‖x - y‖ ^ 2 + n * (cst (Module.finrank ℝ E) Λ * h * (1 - k / h) ^ 2)) + β := by
  have h0 := k0.trans_le kh
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  exact compare (ν := stdGaussian E) (C.meas_eul h) (C.meas_eul k) hφ hψ (S := fun _ => Set.univ)
    (fun _ _ _ _ => Set.mem_univ _) (V := fun x y => ‖x - y‖ ^ 2) (fun _ _ => by positivity)
    (by positivity) (by positivity) α0 (fun _ x y _ => C.change k0 kh h1 x y) (fun x _ y => hd x y) n x trivial y

/-- The distance from the start after `n` steps. -/
theorem still_iter (C : Coef g b Λ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {φ ψ : H → ℝ} {B B' : ℝ} (hφ : Bd φ B) (hψ : Bd ψ B')
    {α β : ℝ} (α0 : 0 ≤ α) (hd : ∀ x y, |φ x - ψ y| ≤ α * ‖x - y‖ ^ 2 + β) (n : ℕ) (x y : H) :
    |(Eu g b h)^[n] φ x - ψ y| ≤ α * (1 + cst (Module.finrank ℝ E) Λ * h) ^ n *
      (‖x - y‖ ^ 2 + n * (cst (Module.finrank ℝ E) Λ * h)) + β := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  have key := compare (ν := stdGaussian E) (C.meas_eul h) (Ψ := fun (y : H) (_ : E) => y) (by exact measurable_fst) hφ hψ
    (S := fun _ => Set.univ)
    (fun _ _ _ _ => Set.mem_univ _) (V := fun x y => ‖x - y‖ ^ 2) (fun _ _ => by positivity)
    (by positivity) (by positivity) α0 (fun _ x y _ => Coef.still (E := E) C.nn (C.bb x) (C.gb x) h0 h1 x y)
    (fun x _ y => hd x y) n x trivial y
  have e : ∀ n, (Op (stdGaussian E) (fun (y : H) (_ : E) => y))^[n] ψ y = ψ y := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have e1 : ∀ F : H → ℝ, Op (stdGaussian E) (fun (y : H) (_ : E) => y) F y = F y := fun F => by simp [Op]
      rw [e1, ih]
  rwa [e] at key

/-! ### The Cauchy estimate -/

theorem sqrt_le_mul {c x W : ℝ} (c0 : 0 ≤ c) (h : W ≤ c ^ 2 * x) : √W ≤ c * √x := by
  calc √W ≤ √(c ^ 2 * x) := Real.sqrt_le_sqrt h
    _ = c * √x := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq c0]

theorem sqrt_add3 {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) : √(a + b + c) ≤ √a + √b + √c := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt a0
  have h2 := Real.sq_sqrt b0
  have h3 := Real.sq_sqrt c0
  have p1 : 0 ≤ √a * √b := by positivity
  have p2 : 0 ≤ √a * √c := by positivity
  have p3 : 0 ≤ √b * √c := by positivity
  nlinarith

theorem pow_le_exp {κ δ T : ℝ} (h0 : 0 ≤ κ * δ) {n : ℕ} (hn : κ * (n * δ) ≤ T) : (1 + κ * δ) ^ n ≤ exp T := by
  calc (1 + κ * δ) ^ n ≤ (exp (κ * δ)) ^ n := by gcongr; linarith [add_one_le_exp (κ * δ)]
    _ = exp (κ * (n * δ)) := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ exp T := exp_le_exp.mpr hn

/-- Lipschitz functions with constant `L`, in the form used below. -/
theorem lip_ab {φ : H → ℝ} {L α β : ℝ} (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (h : ∀ d, 0 ≤ d → L * d ≤ α * d ^ 2 + β) (x y : H) : |φ x - φ y| ≤ α * ‖x - y‖ ^ 2 + β :=
  (hL x y).trans (h _ (norm_nonneg _))

/-- The averages are Lipschitz in the starting point. -/
theorem lip_start (C : Coef g b Λ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {φ : H → ℝ} {B L : ℝ} (hφ : Bd φ B) (L0 : 0 ≤ L)
    (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) {T : ℝ} {n : ℕ} (hn : n * h ≤ T) (x y : H) :
    |(Eu g b h)^[n] φ x - (Eu g b h)^[n] φ y| ≤ exp (cst (Module.finrank ℝ E) Λ * T) * L * ‖x - y‖ := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  have key := lip_of_sq (L := L) (W := (1 + cst (Module.finrank ℝ E) Λ * h) ^ n * ‖x - y‖ ^ 2)
    (Z := |(Eu g b h)^[n] φ x - (Eu g b h)^[n] φ y|) L0 (by positivity) fun α β α0 hd => by
      have := change_iter C h0 le_rfl h1 hφ hφ α0 (lip_ab hL hd) n x y
      rw [div_self h0.ne', sub_self] at this
      linarith
  refine key.trans ?_
  have q1 : (1 + cst (Module.finrank ℝ E) Λ * h) ^ n ≤ exp (cst (Module.finrank ℝ E) Λ * T) :=
    pow_le_exp (by positivity) (by gcongr)
  have q2 : 1 ≤ exp (cst (Module.finrank ℝ E) Λ * T) := one_le_exp (by
    have : (0 : ℝ) ≤ n * h := by positivity
    have : 0 ≤ T := by linarith
    positivity)
  have q3 : √((1 + cst (Module.finrank ℝ E) Λ * h) ^ n * ‖x - y‖ ^ 2) ≤ exp (cst (Module.finrank ℝ E) Λ * T) * √(‖x - y‖ ^ 2) := by
    refine sqrt_le_mul (exp_nonneg _) ?_
    gcongr
    nlinarith
  rw [Real.sqrt_sq (norm_nonneg _)] at q3
  calc _ ≤ L * (exp (cst (Module.finrank ℝ E) Λ * T) * ‖x - y‖) := by gcongr
    _ = _ := by ring

/-- Dividing the step by `m`. -/
theorem refine_le (C : Coef g b Λ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {m : ℕ} (hm : 0 < m) {φ : H → ℝ} {B L : ℝ} (hφ : Bd φ B)
    (L0 : 0 ≤ L) (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) {T : ℝ} {n : ℕ} (hn : n * h ≤ T) (x : H) :
    |(Eu g b h)^[n] φ x - (Eu g b (h / m))^[m * n] φ x| ≤
      L * (cst (Module.finrank ℝ E) Λ * (1 + T) * exp (cst (Module.finrank ℝ E) Λ * T) * √h) := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have T0 : 0 ≤ T := le_trans (by positivity) hn
  generalize hκ : cst (Module.finrank ℝ E) Λ = κ at *
  have key := lip_of_sq (L := L) (W := ((1 + κ * (h / m)) ^ m) ^ n * (n * (κ ^ 2 * h ^ 2)))
    (Z := |(Eu g b h)^[n] φ x - (Eu g b (h / m))^[m * n] φ x|) L0 (by positivity) fun α β α0 hd => by
      have := nested C h0 h1 hm hφ hφ α0 (lip_ab hL hd) n x x
      rw [hκ, sub_self, norm_zero] at this
      linarith
  refine key.trans (mul_le_mul_of_nonneg_left (sqrt_le_mul (by positivity) ?_) L0)
  have q1 : ((1 + κ * (h / m)) ^ m) ^ n ≤ exp (κ * T) := by
    rw [← pow_mul]
    refine pow_le_exp (by positivity) ?_
    have e : ((m * n : ℕ) : ℝ) * (h / m) = n * h := by push_cast; field_simp
    rw [e]; gcongr
  have q2 : 1 ≤ exp (κ * T) := one_le_exp (by positivity)
  have q3 : n * (κ ^ 2 * h ^ 2) ≤ κ ^ 2 * (1 + T) ^ 2 * h := by
    calc n * (κ ^ 2 * h ^ 2) = κ ^ 2 * (n * h) * h := by ring
      _ ≤ κ ^ 2 * (1 + T) ^ 2 * h := by gcongr; nlinarith
  calc _ ≤ exp (κ * T) * (κ ^ 2 * (1 + T) ^ 2 * h) := by gcongr
    _ ≤ exp (κ * T) * (κ ^ 2 * (1 + T) ^ 2 * h) * exp (κ * T) := le_mul_of_one_le_right (by positivity) q2
    _ = _ := by ring

/-- A small change of the step. -/
theorem resize_le (C : Coef g b Λ) {h δ : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (δ0 : 0 < δ) (δh : δ ≤ h ^ 2) {φ : H → ℝ} {B L : ℝ}
    (hφ : Bd φ B) (L0 : 0 ≤ L) (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) {T : ℝ} {n : ℕ} (hn : n * h ≤ T) (x : H) :
    |(Eu g b (h / ⌈h / δ⌉₊))^[⌈h / δ⌉₊ * n] φ x - (Eu g b δ)^[⌈h / δ⌉₊ * n] φ x| ≤
      L * (cst (Module.finrank ℝ E) Λ * (1 + T) * exp (cst (Module.finrank ℝ E) Λ * (2 * T)) * √h) ∧
      n * h ≤ (⌈h / δ⌉₊ * n : ℕ) * δ ∧ (⌈h / δ⌉₊ * n : ℕ) * δ ≤ n * h + T * h := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  have T0 : 0 ≤ T := le_trans (by positivity) hn
  generalize hκ : cst (Module.finrank ℝ E) Λ = κ at *
  have m1 := Nat.le_ceil (h / δ)
  have m2 := Nat.ceil_lt_add_one (a := h / δ) (by positivity)
  have mp : 0 < ⌈h / δ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have m0 : (0 : ℝ) < ⌈h / δ⌉₊ := by exact_mod_cast mp
  generalize ⌈h / δ⌉₊ = m at *
  have a1 : h ≤ m * δ := (div_le_iff₀ δ0).mp m1
  have a2 : m * δ ≤ h + δ := by
    have := mul_lt_mul_of_pos_right m2 δ0
    rw [add_mul, div_mul_cancel₀ _ δ0.ne'] at this
    linarith
  have hh : h ^ 2 ≤ h := by nlinarith
  have δ1 : δ ≤ 1 := by linarith
  have nδ : n * δ ≤ T * h := by
    calc (n : ℝ) * δ ≤ n * h ^ 2 := by gcongr
      _ = n * h * h := by ring
      _ ≤ T * h := by gcongr
  have b1 : n * h ≤ (m * n : ℕ) * δ := by push_cast; nlinarith [(by positivity : (0 : ℝ) ≤ n)]
  have b2 : (m * n : ℕ) * δ ≤ n * h + T * h := by push_cast; nlinarith [(by positivity : (0 : ℝ) ≤ n)]
  refine ⟨?_, b1, b2⟩
  have Th : T * h ≤ T := by nlinarith
  have b3 : (m * n : ℕ) * δ ≤ 2 * T := by linarith
  have kh : h / m ≤ δ := (div_le_iff₀ m0).mpr (by linarith)
  have r0 : 0 ≤ 1 - h / m / δ := by
    have : h / m / δ ≤ 1 := (div_le_one δ0).mpr kh
    linarith
  have r1 : 1 - h / m / δ ≤ h := by
    rw [div_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith
  have key := lip_of_sq (L := L) (W := (1 + κ * δ) ^ (m * n) * ((m * n : ℕ) * (κ * δ * (1 - h / m / δ) ^ 2)))
    (Z := |(Eu g b (h / m))^[m * n] φ x - (Eu g b δ)^[m * n] φ x|) L0 (by positivity) fun α β α0 hd => by
      have := change_iter C (by positivity : 0 < h / m) kh δ1 hφ hφ α0 (lip_ab hL hd) (m * n) x x
      rw [hκ, sub_self, norm_zero, abs_sub_comm] at this
      linarith
  refine key.trans (mul_le_mul_of_nonneg_left (sqrt_le_mul (by positivity) ?_) L0)
  have q1 : (1 + κ * δ) ^ (m * n) ≤ exp (κ * (2 * T)) := pow_le_exp (by positivity) (by gcongr)
  have q2 : 1 ≤ exp (κ * (2 * T)) := one_le_exp (by positivity)
  have q3 : (m * n : ℕ) * (κ * δ * (1 - h / m / δ) ^ 2) ≤ κ ^ 2 * (1 + T) ^ 2 * h := by
    calc (m * n : ℕ) * (κ * δ * (1 - h / m / δ) ^ 2) = κ * ((m * n : ℕ) * δ) * (1 - h / m / δ) ^ 2 := by ring
      _ ≤ κ * (2 * T) * h ^ 2 := by gcongr
      _ ≤ κ * (2 * T) * h := by gcongr
      _ ≤ κ ^ 2 * (1 + T) ^ 2 * h := by
          gcongr
          · nlinarith
          · nlinarith [sq_nonneg T]
  calc _ ≤ exp (κ * (2 * T)) * (κ ^ 2 * (1 + T) ^ 2 * h) := by gcongr
    _ ≤ exp (κ * (2 * T)) * (κ ^ 2 * (1 + T) ^ 2 * h) * exp (κ * (2 * T)) := le_mul_of_one_le_right (by positivity) q2
    _ = _ := by ring

/-- Two numbers of steps of the same size. -/
theorem time_le (C : Coef g b Λ) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) {φ : H → ℝ} {B L : ℝ} (hφ : Bd φ B) (L0 : 0 ≤ L)
    (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) {T : ℝ} (N k : ℕ) (hk : k * δ ≤ T) (x : H) :
    |(Eu g b δ)^[N + k] φ x - (Eu g b δ)^[N] φ x| ≤
      L * (cst (Module.finrank ℝ E) Λ * exp (cst (Module.finrank ℝ E) Λ * T) * √(k * δ)) := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  have T0 : 0 ≤ T := le_trans (by positivity) hk
  rw [Function.iterate_add_apply]
  refine iter_close (C.meas_eul δ) (Eu_bd C δ hφ k) hφ (fun y => ?_) N x
  generalize hκ : cst (Module.finrank ℝ E) Λ = κ at *
  have key := lip_of_sq (L := L) (W := (1 + κ * δ) ^ k * (k * (κ * δ)))
    (Z := |(Eu g b δ)^[k] φ y - φ y|) L0 (by positivity) fun α β α0 hd => by
      have := still_iter C δ0 δ1 hφ hφ α0 (lip_ab hL hd) k y y
      rw [hκ, sub_self, norm_zero] at this
      linarith
  refine key.trans (mul_le_mul_of_nonneg_left (sqrt_le_mul (by positivity) ?_) L0)
  have q1 : (1 + κ * δ) ^ k ≤ exp (κ * T) := pow_le_exp (by positivity) (by gcongr)
  have q2 : 1 ≤ exp (κ * T) := one_le_exp (by positivity)
  calc _ ≤ exp (κ * T) * (k * (κ * δ)) := by gcongr
    _ ≤ exp (κ * T) * (k * (κ * δ)) * exp (κ * T) := le_mul_of_one_le_right (by positivity) q2
    _ = κ * (exp (κ * T) ^ 2 * (k * δ)) := by ring
    _ ≤ κ * κ * (exp (κ * T) ^ 2 * (k * δ)) := by
        have : 0 ≤ exp (κ * T) ^ 2 * (k * δ) := by positivity
        have : κ ≤ κ * κ := by nlinarith
        gcongr
    _ = _ := by ring

/-- **The averages of two Euler schemes are close.** -/
theorem cauchy (C : Coef g b Λ) {T : ℝ} (T0 : 0 ≤ T) : ∃ c, 0 ≤ c ∧ ∀ (φ : H → ℝ) (B L : ℝ), Bd φ B → 0 ≤ L →
    (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) → ∀ (h h' : ℝ) (n n' : ℕ), 0 < h → h ≤ 1 → 0 < h' → h' ≤ 1 → n * h ≤ T → n' * h' ≤ T →
    ∀ x, |(Eu g b h)^[n] φ x - (Eu g b h')^[n'] φ x| ≤ c * L * (√h + √h' + √|n * h - n' * h'|) := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨-, -, -, c4⟩ := cst_ge D0 Λ
  generalize hκ : cst (Module.finrank ℝ E) Λ = κ at *
  set Q := κ * (1 + T) * exp (κ * (2 * T)) with hQ
  have Q0 : 0 ≤ Q := by positivity
  refine ⟨3 * Q, by positivity, fun φ B L hφ L0 hL h h' n n' h0 h1 h0' h1' hn hn' x => ?_⟩
  obtain ⟨δ, δ0, δh, δh'⟩ : ∃ δ, 0 < δ ∧ δ ≤ h ^ 2 ∧ δ ≤ h' ^ 2 :=
    ⟨min (h ^ 2) (h' ^ 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have δ1 : δ ≤ 1 := δh.trans (by nlinarith)
  obtain ⟨b1, b2, b3⟩ := resize_le C h0 h1 δ0 δh hφ L0 hL hn x
  obtain ⟨b1', b2', b3'⟩ := resize_le C h0' h1' δ0 δh' hφ L0 hL hn' x
  have a1 := refine_le C h0 h1 (Nat.ceil_pos.mpr (by positivity) : 0 < ⌈h / δ⌉₊) hφ L0 hL hn x
  have a1' := refine_le C h0' h1' (Nat.ceil_pos.mpr (by positivity) : 0 < ⌈h' / δ⌉₊) hφ L0 hL hn' x
  rw [hκ] at b1 b1' a1 a1'
  have e1 : exp (κ * T) ≤ exp (κ * (2 * T)) := exp_le_exp.mpr (by nlinarith)
  have a2 : |(Eu g b h)^[n] φ x - (Eu g b (h / ⌈h / δ⌉₊))^[⌈h / δ⌉₊ * n] φ x| ≤ L * (Q * √h) := a1.trans (by rw [hQ]; gcongr)
  have a2' : |(Eu g b h')^[n'] φ x - (Eu g b (h' / ⌈h' / δ⌉₊))^[⌈h' / δ⌉₊ * n'] φ x| ≤ L * (Q * √h') :=
    a1'.trans (by rw [hQ]; gcongr)
  generalize ⌈h / δ⌉₊ * n = N at *
  generalize ⌈h' / δ⌉₊ * n' = N' at *
  have t : |(Eu g b δ)^[N] φ x - (Eu g b δ)^[N'] φ x| ≤ L * (Q * (√|n * h - n' * h'| + √h + √h')) := by
    have Th : T * h ≤ T := by nlinarith
    have Th' : T * h' ≤ T := by nlinarith
    have hh0 : 0 ≤ n * h := by positivity
    have hh0' : 0 ≤ n' * h' := by positivity
    have main : ∀ d, 0 ≤ d → d ≤ |n * h - n' * h'| + T * h + T * h' →
        κ * exp (κ * (2 * T)) * √d ≤ Q * (√|n * h - n' * h'| + √h + √h') := fun d d0 hd => by
      have s1 : √d ≤ (1 + T) * √(|n * h - n' * h'| + h + h') := by
        refine sqrt_le_mul (by linarith) (hd.trans ?_)
        have p1 : 1 ≤ (1 + T) ^ 2 := by nlinarith
        have p2 : T ≤ (1 + T) ^ 2 := by nlinarith
        have := abs_nonneg ((n : ℝ) * h - n' * h')
        nlinarith [mul_le_mul_of_nonneg_right p2 h0.le, mul_le_mul_of_nonneg_right p2 h0'.le]
      have s2 := sqrt_add3 (abs_nonneg ((n : ℝ) * h - n' * h')) h0.le h0'.le
      calc κ * exp (κ * (2 * T)) * √d ≤ κ * exp (κ * (2 * T)) * ((1 + T) * (√|n * h - n' * h'| + √h + √h')) := by
            gcongr; exact s1.trans (by gcongr)
        _ = _ := by rw [hQ]; ring
    rcases le_total N' N with hNN | hNN
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN
      have hk : (k : ℝ) * δ ≤ |n * h - n' * h'| + T * h + T * h' := by
        have := le_abs_self ((n : ℝ) * h - n' * h')
        push_cast at b3
        have : 0 ≤ T * h' := by positivity
        linarith
      have hk2 : (k : ℝ) * δ ≤ 2 * T := by
        push_cast at b3
        have : (0 : ℝ) ≤ N' * δ := by positivity
        linarith
      have := time_le C δ0 δ1 hφ L0 hL N' k hk2 x
      rw [hκ] at this
      exact this.trans (mul_le_mul_of_nonneg_left (main _ (by positivity) hk) L0)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN
      have hk : (k : ℝ) * δ ≤ |n * h - n' * h'| + T * h + T * h' := by
        have := neg_abs_le ((n : ℝ) * h - n' * h')
        push_cast at b3'
        have : 0 ≤ T * h := by positivity
        linarith
      have hk2 : (k : ℝ) * δ ≤ 2 * T := by
        push_cast at b3'
        have : (0 : ℝ) ≤ N * δ := by positivity
        linarith
      have := time_le C δ0 δ1 hφ L0 hL N k hk2 x
      rw [hκ] at this
      rw [abs_sub_comm]
      exact this.trans (mul_le_mul_of_nonneg_left (main _ (by positivity) hk) L0)
  have tri : ∀ a b c d e f : ℝ, |a - f| ≤ |a - b| + |b - c| + |c - d| + |f - e| + |e - d| := fun a b c d e f => by
    have := abs_sub_le a b f
    have := abs_sub_le b c f
    have := abs_sub_le c d f
    have := abs_sub_le d e f
    rw [abs_sub_comm d e, abs_sub_comm e f] at this
    linarith
  refine (tri _ _ _ _ _ _).trans ((add_le_add (add_le_add (add_le_add (add_le_add a2 b1) t) a2') b1').trans ?_)
  have r1 : 0 ≤ L * Q * √|n * h - n' * h'| := by positivity
  rw [← hQ]
  linarith

end RTS.AnisoCauchy
