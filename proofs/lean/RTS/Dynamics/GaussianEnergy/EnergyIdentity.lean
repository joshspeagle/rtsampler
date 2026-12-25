import RTS.Dynamics.GaussianEnergy.RapidityStep

/-!
# Energy identity of one step (paper: `lem:beskos-gamma`)

With `s = δ/2` and `f(t) = tanh (β + t)`, the remainder `Γ_r` is the error of the trapezoid rule
with its first end correction. Differentiating it in `s` gives a bound that holds for all
`δ ≥ 0` and all `β`: `|Γ_r| ≤ δ⁵ |β| / 45`.
-/

open Real Set

namespace RTS.EnergyIdentity

/-! Derivatives of `tanh` as polynomials in `y = tanh x`. -/

def p1 (y : ℝ) : ℝ := 1 - y ^ 2
def p2 (y : ℝ) : ℝ := -2 * y * (1 - y ^ 2)
def p3 (y : ℝ) : ℝ := (1 - y ^ 2) * (6 * y ^ 2 - 2)
def p4 (y : ℝ) : ℝ := (1 - y ^ 2) * (16 * y - 24 * y ^ 3)
def p5 (y : ℝ) : ℝ := (1 - y ^ 2) * (16 - 120 * y ^ 2 + 120 * y ^ 4)

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (p1 (tanh x)) x := by
  have h := (cosh_pos x).ne'
  have e : tanh = fun x => sinh x / cosh x := funext tanh_eq_sinh_div_cosh
  rw [e]
  convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) h using 1
  simp only [p1]; field_simp

theorem comp_tanh {p : ℝ → ℝ} {p' : ℝ} {x : ℝ} (h : HasDerivAt p p' (tanh x)) :
    HasDerivAt (fun x => p (tanh x)) (p' * p1 (tanh x)) x := h.comp x (hasDerivAt_tanh x)

theorem hasDerivAt_poly (a b c d e f y : ℝ) :
    HasDerivAt (fun y : ℝ => a + b * y + c * y ^ 2 + d * y ^ 3 + e * y ^ 4 + f * y ^ 5)
      (b + 2 * c * y + 3 * d * y ^ 2 + 4 * e * y ^ 3 + 5 * f * y ^ 4) y := by
  have h := ((((((hasDerivAt_id' y).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 y).const_mul c)).add ((hasDerivAt_pow 3 y).const_mul d)).add
    ((hasDerivAt_pow 4 y).const_mul e)).add ((hasDerivAt_pow 5 y).const_mul f)
  convert h using 1
  push_cast; ring

theorem d1 (x : ℝ) : HasDerivAt (fun x => p1 (tanh x)) (p2 (tanh x)) x := by
  have h := hasDerivAt_poly 1 0 (-1) 0 0 0 (tanh x)
  have e : p1 = fun y => 1 + 0 * y + -1 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 + 0 * y ^ 5 := by
    funext y; simp only [p1]; ring
  rw [← e] at h
  convert comp_tanh h using 1; simp only [p1, p2]; ring

theorem d2 (x : ℝ) : HasDerivAt (fun x => p2 (tanh x)) (p3 (tanh x)) x := by
  have h := hasDerivAt_poly 0 (-2) 0 2 0 0 (tanh x)
  have e : p2 = fun y => 0 + -2 * y + 0 * y ^ 2 + 2 * y ^ 3 + 0 * y ^ 4 + 0 * y ^ 5 := by
    funext y; simp only [p2]; ring
  rw [← e] at h
  convert comp_tanh h using 1; simp only [p1, p3]; ring

theorem d3 (x : ℝ) : HasDerivAt (fun x => p3 (tanh x)) (p4 (tanh x)) x := by
  have h := hasDerivAt_poly (-2) 0 8 0 (-6) 0 (tanh x)
  have e : p3 = fun y => -2 + 0 * y + 8 * y ^ 2 + 0 * y ^ 3 + -6 * y ^ 4 + 0 * y ^ 5 := by
    funext y; simp only [p3]; ring
  rw [← e] at h
  convert comp_tanh h using 1; simp only [p1, p4]; ring

theorem d4 (x : ℝ) : HasDerivAt (fun x => p4 (tanh x)) (p5 (tanh x)) x := by
  have h := hasDerivAt_poly 0 16 0 (-40) 0 24 (tanh x)
  have e : p4 = fun y => 0 + 16 * y + 0 * y ^ 2 + -40 * y ^ 3 + 0 * y ^ 4 + 24 * y ^ 5 := by
    funext y; simp only [p4]; ring
  rw [← e] at h
  convert comp_tanh h using 1; simp only [p1, p5]; ring

/-- `|tanh⁽⁵⁾| ≤ 16`. -/
theorem abs_p5_le (x : ℝ) : |p5 (tanh x)| ≤ 16 := by
  have h1 : tanh x ^ 2 ≤ 1 := by
    rw [tanh_eq_sinh_div_cosh, div_pow, div_le_one (by have := cosh_pos x; positivity), cosh_sq]
    linarith
  have h0 := sq_nonneg (tanh x)
  set z := tanh x ^ 2 with hz
  have e : p5 (tanh x) = (1 - z) * (16 - 120 * z + 120 * z ^ 2) := by simp only [p5, hz]; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - z)]
  have h2 : |16 - 120 * z + 120 * z ^ 2| ≤ 16 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (2 * z - 1)], by nlinarith⟩
  nlinarith [abs_nonneg (16 - 120 * z + 120 * z ^ 2)]

/-- `tanh⁽⁴⁾` is odd with slope at most 16. -/
theorem abs_p4_add_le (β t : ℝ) : |p4 (tanh (β + t)) + p4 (tanh (β - t))| ≤ 32 * |β| := by
  have hodd : p4 (tanh (β - t)) = -p4 (tanh (t - β)) := by
    rw [show β - t = -(t - β) by ring, tanh_neg]; simp only [p4]; ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := 16)
    (f := fun x => p4 (tanh x)) (fun x _ => (d4 x).hasDerivWithinAt) (fun x _ => abs_p5_le x)
    convex_univ (mem_univ (t - β)) (mem_univ (β + t))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show β + t - (t - β) = 2 * β by ring, abs_mul,
    abs_two] at h
  rw [hodd, ← sub_eq_add_neg]; linarith

/-- If `g 0 = 0` and `|g' s| ≤ C sᵏ` for `s ≥ 0`, then `|g s| ≤ C sᵏ⁺¹ / (k + 1)`. -/
theorem abs_le_of_deriv {g g' : ℝ → ℝ} (h0 : g 0 = 0) (hg : ∀ s, HasDerivAt g (g' s) s) {C : ℝ}
    {k : ℕ} (hb : ∀ s, 0 ≤ s → |g' s| ≤ C * s ^ k) {s : ℝ} (hs : 0 ≤ s) :
    |g s| ≤ C * s ^ (k + 1) / (k + 1) := by
  have hB : ∀ x : ℝ, HasDerivAt (fun x => C * x ^ (k + 1) / (k + 1)) (C * x ^ k) x := fun x => by
    convert ((hasDerivAt_pow (k + 1) x).const_mul C).div_const ((k : ℝ) + 1) using 1
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g') (a := 0) (b := s)
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => (hg x).hasDerivWithinAt)
    (B := fun x => C * x ^ (k + 1) / (k + 1)) (by simp [h0]) hB (fun x hx => hb x hx.1)
    (right_mem_Icc.mpr hs)
  exact this

/-- `f (β + s) ± f (β - s)`. -/
theorem shift {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (β s : ℝ) :
    HasDerivAt (fun s => f (β + s)) (f' (β + s)) s ∧
      HasDerivAt (fun s => f (β - s)) (-f' (β - s)) s := by
  constructor
  · simpa [Function.comp_def] using (h (β + s)).comp s ((hasDerivAt_id' s).const_add β)
  · simpa [Function.comp_def] using (h (β - s)).comp s ((hasDerivAt_id' s).const_sub β)

/-- `Γ_r` with `s = δ/2`. -/
noncomputable def E (β s : ℝ) : ℝ :=
  s * (tanh (β + s) + tanh (β - s)) - (log (cosh (β + s)) - log (cosh (β - s))) -
    s ^ 2 / 3 * (p1 (tanh (β + s)) - p1 (tanh (β - s)))

theorem abs_E_le (β : ℝ) {s : ℝ} (hs : 0 ≤ s) : |E β s| ≤ 32 * |β| * s ^ 5 / 45 := by
  have hlog : ∀ x, HasDerivAt (fun x => log (cosh x)) (tanh x) x := fun x => by
    rw [tanh_eq_sinh_div_cosh]; exact (hasDerivAt_cosh x).log (cosh_pos x).ne'
  -- J = f‴(β + s) - f‴(β - s)
  have hJ : ∀ s, 0 ≤ s → |p3 (tanh (β + s)) - p3 (tanh (β - s))| ≤ 32 * |β| * s := fun s hs => by
    have := abs_le_of_deriv (g := fun s => p3 (tanh (β + s)) - p3 (tanh (β - s)))
      (g' := fun s => p4 (tanh (β + s)) + p4 (tanh (β - s))) (k := 0) (C := 32 * |β|) (by simp)
      (fun s => by exact ((shift d3 β s).1.fun_sub (shift d3 β s).2).congr_deriv (by ring))
      (fun s _ => by simpa using abs_p4_add_le β s) hs
    simpa using this
  -- H = f′(β + s) - f′(β - s) - s (f″(β + s) + f″(β - s))
  have hH : ∀ s, 0 ≤ s → |p1 (tanh (β + s)) - p1 (tanh (β - s)) -
      s * (p2 (tanh (β + s)) + p2 (tanh (β - s)))| ≤ 32 * |β| * s ^ 3 / 3 := fun s hs => by
    have := abs_le_of_deriv (g := fun s => p1 (tanh (β + s)) - p1 (tanh (β - s)) -
        s * (p2 (tanh (β + s)) + p2 (tanh (β - s))))
      (g' := fun s => -s * (p3 (tanh (β + s)) - p3 (tanh (β - s)))) (k := 2) (C := 32 * |β|)
      (by simp)
      (fun s => (((shift d1 β s).1.fun_sub (shift d1 β s).2).fun_sub
          ((hasDerivAt_id' s).fun_mul ((shift d2 β s).1.fun_add (shift d2 β s).2))).congr_deriv
          (by ring))
      (fun s hs => by
        rw [abs_mul, abs_neg, abs_of_nonneg hs]
        nlinarith [mul_le_mul_of_nonneg_left (hJ s hs) hs]) hs
    norm_num at this ⊢; exact this
  have := abs_le_of_deriv (g := E β) (k := 4) (C := 32 * |β| / 9)
    (g' := fun s => s / 3 * (p1 (tanh (β + s)) - p1 (tanh (β - s)) -
      s * (p2 (tanh (β + s)) + p2 (tanh (β - s))))) (by simp [E])
    (fun s => by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 3) (2 * s / 3) s := by
        simpa using (hasDerivAt_pow 2 s).div_const 3
      exact ((((hasDerivAt_id' s).fun_mul ((shift hasDerivAt_tanh β s).1.fun_add
        (shift hasDerivAt_tanh β s).2)).fun_sub ((shift hlog β s).1.fun_sub
        (shift hlog β s).2)).fun_sub
        (hsq.fun_mul ((shift d1 β s).1.fun_sub (shift d1 β s).2))).congr_deriv (by ring))
    (fun s hs => by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s / 3)]
      nlinarith [mul_le_mul_of_nonneg_left (hH s hs) (by positivity : 0 ≤ s / 3)]) hs
  norm_num at this
  linarith

/-- The paper's `Γ(δ, β)`, the energy error of one step times `c`. -/
noncomputable def Gam (δ β : ℝ) : ℝ :=
  δ / 2 * (tanh (β + δ / 2) + tanh (β - δ / 2)) - (log (cosh (β + δ / 2)) - log (cosh (β - δ / 2)))

/-- The paper's `Γ_r(δ, β)`. -/
noncomputable def GamR (δ β : ℝ) : ℝ :=
  Gam δ β + δ ^ 2 / 12 * (sinh δ * sinh (2 * β) / (cosh (δ / 2) ^ 2 + sinh β ^ 2) ^ 2)

/-- `lem:beskos-gamma`, bound, for all `δ ≥ 0` and all `β`. The leading coefficient shows that
the constant `1/45` is optimal. -/
theorem abs_GamR_le {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) : |GamR δ β| ≤ δ ^ 5 * |β| / 45 := by
  have h := rapidity_dm zero_le_one δ β
  rw [sqrt_one, one_mul, one_mul, one_mul] at h
  have e : GamR δ β = E β (δ / 2) := by
    rw [GamR, ← h]; simp only [Gam, E, p1]; ring
  rw [e]
  refine (abs_E_le β (by positivity)).trans_eq ?_
  ring

/-- `eq:beskos-gamma`, with `δ = h c √P` and `m' - m` from `rapidity_dm`. -/
theorem energy_identity {P h c : ℝ} (hP : 0 ≤ P) (hc : c ≠ 0) (β : ℝ) :
    let δ := h * c * √P
    1 / c * Gam δ β = -(c * h ^ 2 / 12) *
        ((√P * tanh (β + δ / 2)) ^ 2 - (√P * tanh (β - δ / 2)) ^ 2) + 1 / c * GamR δ β := by
  intro δ
  rw [rapidity_dm hP, GamR]
  have : δ ^ 2 = h ^ 2 * c ^ 2 * P := by simp only [δ]; rw [mul_pow, sq_sqrt hP]; ring
  rw [this]; field_simp; ring

end RTS.EnergyIdentity
