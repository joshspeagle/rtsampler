import RTS.Langevin.GeneralTargets.PartialRefreshRayTracer
/-!
# Long runs on strongly log-concave targets: the definitions (paper: `thm:long-langevin`)

The ray tracer `GelPrRay.rayP` and the reference chain `GelPrRay.refP` use the same normal vectors. On a strongly log-concave target and with enough
friction their distance does not grow with time. This group of modules proves it.

* `CTar U s m M`: the target of `GelScore.Tar` whose Hessian has its eigenvalues between `m > 0` and `M`, in the form that the proof uses.
* `thr m M`: the friction that is enough.
* `lyap β ε η z w`: the Lyapunov function. With `X = (x - x')/√D`, `Z = u - v'/√D` and `P = u·X` it is `β/2 |X|² + 1/2 |Z|² + ε X·Z + η/2 P²`.
  It is equivalent to `GelRay.gap` (`LngForm`).
* `J s M h q r w`: the error of one step as a function of the state `w` of the reference chain. In equilibrium its mean is of the order
  `(1/D + h²)^q`.
* `Num`: the numbers in the inequality for one step, `Num.Ok`: their properties, `Num.Step`: the inequality itself. The numbers depend only on `m`,
  `M` and the friction `γ`, so `Num.Step` speaks about all spaces `E` and all targets.

`LngStep.one_step` proves that such numbers exist if `thr m M ≤ γ`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LngDefs
open Sampler GelScore GelRay GelPrRay

section defs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **A strongly log-concave target.** The map `s + (M + m)/2` has the Lipschitz constant `(M - m)/2`. This holds if the eigenvalues of the Hessian
`-Ds` of the potential lie between `m` and `M`. -/
structure CTar [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (U : E → ℝ) (s : E → E) (m M : ℝ) : Prop extends Tar U s M where
  m0 : 0 < m
  mM : m ≤ M
  conv : ∀ x y, ‖s x - s y + ((M + m) / 2) • (x - y)‖ ≤ (M - m) / 2 * ‖x - y‖

/-- **The Lyapunov function** of the state `z = (x, u)` of the ray tracer and the state `w = (x', v')` of the reference chain. -/
noncomputable def lyap (β ε η : ℝ) (z : Phase E) (w : E × E) : ℝ :=
  (β / 2 * ‖z.1 - w.1‖ ^ 2 + 1 / 2 * ‖√dd • (z.2 : E) - w.2‖ ^ 2 + ε * ⟪z.1 - w.1, √dd • (z.2 : E) - w.2⟫ +
    η / 2 * ⟪(z.2 : E), z.1 - w.1⟫ ^ 2) / dd

/-- The size of the error of one step. All five terms are of the order `1/D + h²` in the mean, if `w = (x', v')` has the law `π ⊗ N(0, I)`. -/
noncomputable def err (s : E → E) (M h : ℝ) (w : E × E) : ℝ :=
  h ^ 2 + 1 / dd + (⟪w.2, s w.1⟫ / dd) ^ 2 + (1 - ‖w.2‖ ^ 2 / dd) ^ 2 + max (‖s w.1‖ ^ 2 / dd - 2 * M) 0

/-- The size of the state of the reference chain, a number of order one. -/
noncomputable def siz (s : E → E) (w : E × E) : ℝ := 1 + ‖s w.1‖ ^ 2 / dd + ‖w.2‖ ^ 2 / dd

/-- **The error term** of the order `q`. -/
noncomputable def J (s : E → E) (M h : ℝ) (q r : ℕ) (w : E × E) : ℝ := err s M h w ^ q * siz s w ^ r

end defs

/-- A friction that is enough, `3 √M max{(M/m - 1)^{1/3}, M/m - 1}`. It is zero for `m = M` and the smaller one of the two numbers in `thr` for `M/m`
close to one. -/
noncomputable def thrL (m M : ℝ) : ℝ := 3 * √M * max ((M / m - 1) ^ (1 / 3 : ℝ)) (M / m - 1)

/-- **The friction that is enough**, `min{3 √M max{(M/m - 1)^{1/3}, M/m - 1}, 2 M/√m}`. For `m = M` every positive friction is enough. -/
noncomputable def thr (m M : ℝ) : ℝ := min (thrL m M) (2 * M / √m)

/-- The numbers in the inequality for one step: the coefficients of the Lyapunov function, the coefficient `b` of the quadratic form for two copies of
the reference chain, the rate `c`, the size `δ` of the region, the constants `C q` and the exponents `r q` for the powers `q`. -/
structure Num where
  β : ℝ
  b : ℝ
  ε : ℝ
  η : ℝ
  c : ℝ
  δ : ℝ
  C : ℕ → ℝ
  r : ℕ → ℕ

/-- The properties of the numbers. `hb` and `ref` are the conditions under which two copies of the reference chain approach each other. -/
structure Num.Ok (k : Num) (m M γ : ℝ) : Prop where
  β0 : 0 < k.β
  e2 : k.ε ^ 2 ≤ k.β / 2
  hb : k.b = (M + m) / 2 + k.ε * γ
  ε0 : 0 < k.ε
  ε1 : k.ε ≤ γ / 2
  η0 : 0 < k.η
  ref : (M - m) ^ 2 ≤ 8 * ((γ - k.ε) * (k.ε * m))
  c0 : 0 < k.c
  c1 : k.c ≤ 1
  δ0 : 0 < k.δ
  C0 : ∀ q, 0 ≤ k.C q

/-- The factor in `lo * gap ≤ lyap`. -/
noncomputable def Num.lo (k : Num) : ℝ := min k.β 1 / 8

/-- The factor in `lyap ≤ hi * gap`. -/
noncomputable def Num.hi (k : Num) : ℝ := k.β + k.η + 1

/-- **The inequality for one step.** If the Lyapunov function is at most `δ`, its power of the order `q ≥ 1` decreases in the mean by the factor
`1 - c h`, up to the error `C_q h J`. The score noise has the friction `c₁² γ` and the partial refresh has the friction `c₂² γ`. -/
def Num.Step.{u} (k : Num) (m M γ : ℝ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : E → ℝ) (s : E → E),
    CTar U s m M → 2 ≤ Module.finrank ℝ E → ∀ h c₁ c₂ : ℝ, 0 < h → h ≤ 1 → 0 ≤ c₁ → c₁ ^ 2 + c₂ ^ 2 = 1 → ∀ (z : Phase E) (w : E × E),
      lyap k.β k.ε k.η z w ≤ k.δ → ∀ q : ℕ, 1 ≤ q →
        ∫⁻ ω, ENNReal.ofReal (lyap k.β k.ε k.η (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √(Module.finrank ℝ E : ℝ))) z ω)
          (refP s γ h c₁ c₂ w ω) ^ q) ∂(stdGaussian E).prod (stdGaussian E) ≤
            ENNReal.ofReal ((1 - k.c * h) * lyap k.β k.ε k.η z w ^ q + k.C q * h * J s M h q (k.r q) w)

section meas
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lyap_meas (β ε η : ℝ) : Measurable fun q : Phase E × (E × E) => lyap β ε η q.1 q.2 := by unfold lyap; fun_prop

theorem err_meas {s : E → E} (cs : Continuous s) (M h : ℝ) : Measurable (err s M h) := by unfold err; fun_prop

theorem siz_meas {s : E → E} (cs : Continuous s) : Measurable (siz s) := by unfold siz; fun_prop

theorem J_meas {s : E → E} (cs : Continuous s) (M h : ℝ) (q r : ℕ) : Measurable (J s M h q r) :=
  ((err_meas cs M h).pow_const q).mul ((siz_meas cs).pow_const r)

end meas

section sizes
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem err_nonneg (s : E → E) (M h : ℝ) (w : E × E) : 0 ≤ err s M h w := by unfold err; positivity

theorem siz_one (s : E → E) (w : E × E) : 1 ≤ siz s w := by
  have a : 0 ≤ ‖s w.1‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by positivity
  have b : 0 ≤ ‖w.2‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by positivity
  unfold siz; linarith

theorem J_nonneg (s : E → E) (M h : ℝ) (q r : ℕ) (w : E × E) : 0 ≤ J s M h q r w :=
  mul_nonneg (pow_nonneg (err_nonneg s M h w) q) (pow_nonneg (zero_le_one.trans (siz_one s w)) r)

end sizes

end RTS.LngDefs
