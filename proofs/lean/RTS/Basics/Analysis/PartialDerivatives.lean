import Mathlib

/-!
# Derivatives of functions of two real variables by their partial derivatives
-/

namespace RTS

/-- `f` is differentiable at `z` with partial derivatives `a` and `b`. -/
def D2 (f : ℝ × ℝ → ℝ) (a b : ℝ) (z : ℝ × ℝ) : Prop :=
  HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) z

namespace D2

variable {f g : ℝ × ℝ → ℝ} {a b c d : ℝ} {z : ℝ × ℝ}

theorem cg (h : D2 f a b z) {a' b' : ℝ} (ha : a = a') (hb : b = b') : D2 f a' b' z := by
  subst ha hb; exact h

theorem fst : D2 (fun w => w.1) 1 0 z := by simpa [D2] using hasFDerivAt_fst (p := z)
theorem snd : D2 (fun w => w.2) 0 1 z := by simpa [D2] using hasFDerivAt_snd (p := z)
theorem const (k : ℝ) : D2 (fun _ => k) 0 0 z := by simpa [D2] using hasFDerivAt_const k z

theorem add (hf : D2 f a b z) (hg : D2 g c d z) : D2 (fun w => f w + g w) (a + c) (b + d) z :=
  (HasFDerivAt.add hf hg).congr_fderiv (by ext <;> simp)

theorem sub (hf : D2 f a b z) (hg : D2 g c d z) : D2 (fun w => f w - g w) (a - c) (b - d) z :=
  (HasFDerivAt.sub hf hg).congr_fderiv (by ext <;> simp)

theorem mul (hf : D2 f a b z) (hg : D2 g c d z) :
    D2 (fun w => f w * g w) (a * g z + f z * c) (b * g z + f z * d) z :=
  (HasFDerivAt.mul hf hg).congr_fderiv (by ext <;> simp <;> ring)

theorem comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f z)) (hf : D2 f a b z) :
    D2 (fun w => φ (f w)) (φ' * a) (φ' * b) z :=
  (hφ.comp_hasFDerivAt z hf).congr_fderiv (by ext <;> simp)

theorem div (hf : D2 f a b z) (hg : D2 g c d z) (h : g z ≠ 0) :
    D2 (fun w => f w / g w) ((a * g z - f z * c) / g z ^ 2) ((b * g z - f z * d) / g z ^ 2) z := by
  simp only [div_eq_mul_inv]
  refine (hf.mul (comp (hasDerivAt_inv h) hg)).cg ?_ ?_ <;> field_simp <;> ring

/-- Substitution of two functions into a function of two variables. -/
theorem subst {F : ℝ × ℝ → ℝ} {A B : ℝ} (hF : D2 F A B (f z, g z)) (hf : D2 f a b z)
    (hg : D2 g c d z) : D2 (fun w => F (f w, g w)) (A * a + B * c) (A * b + B * d) z :=
  (HasFDerivAt.comp (g := F) (f := fun w => (f w, g w)) z hF (HasFDerivAt.prodMk hf hg)).congr_fderiv
    (by ext <;> simp)

end D2

end RTS
