import RTS.Langevin.RadialOscillator.RadialLimitFixedStep
import RTS.Concentration.Coordinates.CoordinatesToLangevin
import RTS.Dynamics.LinearLangevin.LinearChainCorrelations
import RTS.HighDim.ExactGradients.CorrelationLimits

/-!
# The limit chain of the radial fluctuations as a linear chain (paper: `res:radial`)

* `atS`: the law of the stationary chain `z' = A z + N g`, `g ~ N(0, I₂)`, at chosen steps, and `atS_eq`: the same law in terms
  of `LinChain.run`.
* `corr_lin`: the autocorrelation of the first component at lag `n` is `(A^n S)₀₀ / S₀₀` for the stationary covariance `S`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusLinPath

open CoordPath CoordNoisy RadiusOscLaw RadiusProcess RadiusCorr
open CoordChain (γ2)
open CoordLangevin (wseq noise_seq)
open Langevin (corr)

variable {r m : ℕ}

/-- The chain in the Euclidean plane follows the chain of `LinChain`. -/
theorem run_G (A N : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) (t : ℕ → Fin 2 → ℝ) (k : ℕ) :
    CoordPath.run (G (opL A)) (WithLp.toLp 2 z) (fun j => WithLp.toLp 2 (N *ᵥ t j)) k =
      WithLp.toLp 2 (LinChain.run A N wseq z t k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G (opL A) (CoordPath.run (G (opL A)) (WithLp.toLp 2 z) (fun j => WithLp.toLp 2 (N *ᵥ t j)) k,
        WithLp.toLp 2 (N *ᵥ t k)) =
      WithLp.toLp 2 (A *ᵥ LinChain.run A N wseq z t k + N *ᵥ fun a => wseq (k, a) t)
    rw [ih]; rfl

theorem noise_meas (N : Matrix (Fin 2) (Fin 2) ℝ) : Measurable fun x : Fin 2 → ℝ => (WithLp.toLp 2 (N *ᵥ x) : F2) :=
  toLp_meas.comp (by fun_prop)

theorem gk_eq (N : Matrix (Fin 2) (Fin 2) ℝ) : γ2.map (fun x => (WithLp.toLp 2 (N *ᵥ x) : F2)) = gk N := by
  rw [gk, LinearLaw.block, Measure.map_map toLp_meas (by fun_prop), γ2, CoordNoise.std_real]
  rfl

/-- Start and noise of the chain as images of standard normal variables. -/
theorem start_noise (N : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin r) ℝ) :
    ((LinearLaw.block ℝ b).prod (seqL γ2)).map
      (Prod.map (WithLp.toLp 2 : (Fin 2 → ℝ) → F2) fun (t : ℕ → Fin 2 → ℝ) j => (WithLp.toLp 2 (N *ᵥ t j) : F2)) =
      (gk b).prod (seqL (gk N)) := by
  have m2 : Measurable fun (t : ℕ → Fin 2 → ℝ) j => (WithLp.toLp 2 (N *ᵥ t j) : F2) :=
    measurable_pi_iff.mpr fun j => (noise_meas N).comp (measurable_pi_apply j)
  rw [← Measure.map_prod_map _ _ toLp_meas m2]
  congr 1
  rw [seqL, seqL, infinitePi_map_pi (fun _ : ℕ => γ2) (f := fun _ x => (WithLp.toLp 2 (N *ᵥ x) : F2)) fun _ => noise_meas N]
  simp only [gk_eq]

/-- The law of the stationary limit chain at the steps `k`. -/
noncomputable def atS (A N : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin r) ℝ) (k : Fin m → ℕ) : ProbabilityMeasure
    (Fin m → F2) :=
  ⟨((gk b).prod (seqL (gk N))).map fun p q => run (G (opL A)) p.1 p.2 (k q),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun q => measurable_run (G_meas (opL A)) (k q)).aemeasurable).mpr inferInstance⟩

theorem atS_eq (A N : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin r) ℝ) (k : Fin m → ℕ) :
    (atS A N b k : Measure (Fin m → F2)) = ((LinearLaw.block ℝ b).prod (seqL γ2)).map fun p q =>
      WithLp.toLp 2 (LinChain.run A N wseq p.1 p.2 (k q)) := by
  have m1 : Measurable fun (p : F2 × (ℕ → F2)) (q : Fin m) => run (G (opL A)) p.1 p.2 (k q) :=
    measurable_pi_iff.mpr fun q => measurable_run (G_meas (opL A)) (k q)
  have m2 : Measurable (Prod.map (WithLp.toLp 2 : (Fin 2 → ℝ) → F2) fun (t : ℕ → Fin 2 → ℝ) j =>
      (WithLp.toLp 2 (N *ᵥ t j) : F2)) :=
    toLp_meas.prodMap (measurable_pi_iff.mpr fun j => (noise_meas N).comp (measurable_pi_apply j))
  change ((gk b).prod (seqL (gk N))).map _ = _
  rw [← start_noise, Measure.map_map m1 m2]
  congr 1
  funext p q
  exact run_G A N p.1 p.2 (k q)

/-- The autocorrelation of the first component of the stationary chain with matrix `A` and covariance `S` at lag `n`. -/
noncomputable def rho (A S : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) : ℝ := (A ^ n * S) 0 0 / S 0 0

theorem two_cf {A N : Matrix (Fin 2) (Fin 2) ℝ} {b : Matrix (Fin 2) (Fin r) ℝ} (st : A * (b * bᵀ) * Aᵀ + N * Nᵀ = b * bᵀ)
    (n : ℕ) (x y : ℝ) :
    ∫ p, Complex.exp (((x * LinChain.run A N wseq p.1 p.2 0 0 + y * LinChain.run A N wseq p.1 p.2 n 0 : ℝ) : ℂ) * Complex.I)
      ∂((LinearLaw.block ℝ b).prod (seqL γ2)) =
      Complex.exp ((-(x * x * (b * bᵀ) 0 0 + 2 * (x * y * (A ^ n * (b * bᵀ)) 0 0) + y * y * (b * bᵀ) 0 0) / 2 : ℝ)) := by
  have h := LinChain.stationary_fdd A N noise_seq b st ![0, n] (fun k i => if i = 0 then ![x, y] k else 0)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, one_ne_zero, if_false, zero_mul, mul_zero,
      add_zero,
    zero_add] at h
  rw [h]
  congr 3
  have sy : (b * bᵀ)ᵀ = b * bᵀ := by rw [transpose_mul, transpose_transpose]
  have k1 : LinChain.K A (b * bᵀ) 0 0 = b * bᵀ := by simp [LinChain.K]
  have k2 : LinChain.K A (b * bᵀ) n n = b * bᵀ := by simp [LinChain.K]
  have k3 : LinChain.K A (b * bᵀ) n 0 = A ^ n * (b * bᵀ) := by simp [LinChain.K]
  have k4 : LinChain.K A (b * bᵀ) 0 n 0 0 = (A ^ n * (b * bᵀ)) 0 0 := by
    have : LinChain.K A (b * bᵀ) 0 n = (A ^ n * (b * bᵀ))ᵀ := by rw [transpose_mul, sy]; simp [LinChain.K]
    rw [this, transpose_apply]
  rw [k1, k2, k3, k4]; ring

/-- **The autocorrelations of the first component of the stationary limit chain.** -/
theorem corr_lin {A N : Matrix (Fin 2) (Fin 2) ℝ} {b : Matrix (Fin 2) (Fin r) ℝ} (st : A * (b * bᵀ) * Aᵀ + N * Nᵀ = b * bᵀ)
    (hS : 0 < (b * bᵀ) 0 0) (n : ℕ) :
    corr ((gk b).prod (seqL (gk N))) (fun p => p.1 0) (fun p => run (G (opL A)) p.1 p.2 n 0) = rho A (b * bᵀ) n := by
  have m2 : Measurable (Prod.map (WithLp.toLp 2 : (Fin 2 → ℝ) → F2) fun (t : ℕ → Fin 2 → ℝ) j =>
      (WithLp.toLp 2 (N *ᵥ t j) : F2)) :=
    toLp_meas.prodMap (measurable_pi_iff.mpr fun j => (noise_meas N).comp (measurable_pi_apply j))
  have c0 : ∀ i : Fin 2, Measurable fun z : F2 => z i := fun i => by fun_prop
  have mX : Measurable fun p : F2 × (ℕ → F2) => p.1 0 := (c0 0).comp measurable_fst
  have mY : Measurable fun p : F2 × (ℕ → F2) => run (G (opL A)) p.1 p.2 n 0 := (c0 0).comp (measurable_run (G_meas (opL A)) n)
  obtain ⟨g, hg⟩ : ∃ g, g = Prod.map (WithLp.toLp 2 : (Fin 2 → ℝ) → F2) fun (t : ℕ → Fin 2 → ℝ) j =>
      (WithLp.toLp 2 (N *ᵥ t j) : F2) :=
    ⟨_, rfl⟩
  rw [← hg] at m2
  have mX' : Measurable fun p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ) => LinChain.run A N wseq p.1 p.2 0 0 := by
    have : (fun p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ) => LinChain.run A N wseq p.1 p.2 0 0) = (fun p => p.1 0) ∘ g := by rw [hg]; rfl
    rw [this]; exact mX.comp m2
  have eY : (fun p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ) => LinChain.run A N wseq p.1 p.2 n 0) =
      (fun p => run (G (opL A)) p.1 p.2 n 0) ∘ g := by
    funext p; rw [hg]
    have := congrArg (fun z : F2 => z 0) (run_G A N p.1 p.2 n)
    exact this.symm
  have mY' : Measurable fun p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ) => LinChain.run A N wseq p.1 p.2 n 0 :=
      by rw [eY]; exact mY.comp m2
  have e1 : corr ((gk b).prod (seqL (gk N))) (fun p => p.1 0) (fun p => run (G (opL A)) p.1 p.2 n 0) =
      corr ((LinearLaw.block ℝ b).prod (seqL γ2)) (fun p => LinChain.run A N wseq p.1 p.2 0 0) fun p =>
          LinChain.run A N wseq p.1 p.2 n 0 := by
    have a1 := corr_map (Q := (gk b).prod (seqL (gk N))) mX mY
    have a2 := corr_map (Q := (LinearLaw.block ℝ b).prod (seqL γ2)) mX' mY'
    have : pairL ((gk b).prod (seqL (gk N))) (fun p => p.1 0) (fun p => run (G (opL A)) p.1 p.2 n 0) =
        pairL ((LinearLaw.block ℝ b).prod (seqL γ2)) (fun p => LinChain.run A N wseq p.1 p.2 0 0) fun p =>
            LinChain.run A N wseq p.1 p.2 n 0 := by
      refine Subtype.ext ?_
      change ((gk b).prod (seqL (gk N))).map (fun p => (p.1 0, run (G (opL A)) p.1 p.2 n 0)) = _
      rw [← start_noise, ← hg, Measure.map_map (mX.prodMk mY) m2]
      refine congrArg (fun f => ((LinearLaw.block ℝ b).prod (seqL γ2)).map f) ?_
      funext p
      exact Prod.ext (by rw [hg]; rfl) (congrFun eY p).symm
    have k := congrArg (fun ζ : ProbabilityMeasure (ℝ × ℝ) => corr (ζ : Measure (ℝ × ℝ)) Prod.fst Prod.snd) this
    exact a1.symm.trans (k.trans a2)
  rw [e1]
  obtain ⟨S, hSS⟩ : ∃ S, S = b * bᵀ := ⟨_, rfl⟩
  have cf := two_cf st n
  rw [← hSS] at cf hS ⊢
  have pos : ∀ x y : ℝ, 0 ≤ x * x * S 0 0 + 2 * (x * y * (A ^ n * S) 0 0) + y * y * S 0 0 := fun x y => by
    have h1 : ‖∫ p, Complex.exp (((x * LinChain.run A N wseq p.1 p.2 0 0 + y * LinChain.run A N wseq p.1 p.2 n 0 : ℝ) : ℂ)
        * Complex.I)
        ∂((LinearLaw.block ℝ b).prod (seqL γ2))‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun p => ?_)).trans (by simp)
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [cf, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le] at h1
    have := (Real.exp_le_one_iff).mp h1
    linarith
  have hr : (rho A S n) ^ 2 ≤ 1 := by
    have p1 := pos 1 1
    have p2 := pos 1 (-1)
    rw [rho, div_pow, div_le_one (by positivity)]
    exact sq_le_sq' (by linarith) (by linarith)
  refine (LinChainCorr.corr_of_cf mX'.aemeasurable mY'.aemeasurable hS hr fun x y => ?_).1
  rw [cf]
  congr 3
  rw [rho]; field_simp

end RTS.RadiusLinPath
