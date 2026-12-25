import RTS.HighDim.MeanField.LinearResponse
import RTS.Dynamics.Flow.FlowInvariance

/-!
# The ray in coordinates and the Duhamel identity (paper: `res:mean-field`)

`fl l n θ` is the exact flow of the ray tracer on `ℝᴰ`, `D = n + 1`, at time `√D θ`. In the variables `v = √D u` every coordinate
follows the free motion with a forcing along the velocity (`coord_deriv`), which depends on the other coordinates only through
`m = Av (v L₁')`. `duhamel_avg`: averages along the ray are averages along the free motion plus the response to the forcing.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanDuhamel

open Sampler MartsLimit ProductStart MeanStart MeanResponse
open SamplerRun (sv LD co)
open KickStep (avg)
open Coarse (avg_nonneg avg_mono)
open PairLaw (mu En)
open FlowMap (flow isRay_flow tang continuous_flow measurable_flow_right flow_zero)
open MeanFree (Po X phi phi_zero)

variable {L l l1 : ℝ → ℝ} {n : ℕ}

/-- The field of the ray tracer for the product target with score `-l`. -/
noncomputable def Fl (l : ℝ → ℝ) (n : ℕ) (x : Sp n) : Sp n := (cod (Sp n) : ℝ)⁻¹ • sv (fun y => -l y) x

/-- The flow at orbital angle `θ`, that is at time `√D θ`. -/
noncomputable def fl (l : ℝ → ℝ) (n : ℕ) (θ : ℝ) (z : Phase (Sp n)) : Phase (Sp n) := flow (Fl l n) (√((n : ℝ) + 1) * θ) z

theorem score (P : Po L l l1) (b : ℝ) : FlowInvariance.Score (LD (n := n) L b) (sv fun y => -l y) where
  lip := by
    refine ContDiff.locallyLipschitz (𝕂 := ℝ) ?_
    refine contDiff_euclidean.mpr fun i => ?_
    exact ((P.Cl.of_le (by norm_num)).neg).comp (contDiff_euclidean.mp contDiff_id i)
  grad := fun x => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have a : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), HasFDerivAt (fun x : Sp n => L (x i) + b)
        (l (x i) • (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ)) x := fun i _ =>
      ((P.d0 (x i)).comp_hasFDerivAt x (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ).hasFDerivAt).add_const b
    refine (HasFDerivAt.fun_sum a).congr_fderiv ?_
    ext v
    simp [SamplerRun.inner_sum, sv, mul_comm]

theorem Fl_lip (P : Po L l l1) : LocallyLipschitz (Fl l n) := FlowInvariance.lip_smul _ (score P 0).lip

theorem fl_zero (P : Po L l l1) (z : Phase (Sp n)) : fl l n 0 z = z := by rw [fl, mul_zero, flow_zero (Fl_lip P)]

/-- **The stationary law is preserved.** -/
theorem fl_mp (P : Po L l l1) (hn : 1 ≤ n) (θ : ℝ) : MeasurePreserving (fl l n θ) (rh L n) (rh L n) :=
  FlowInvariance.flow_target (score P (lz1 L)) (by simp; omega) _

theorem fl_cont (P : Po L l l1) : Continuous fun p : ℝ × Phase (Sp n) => fl l n p.1 p.2 :=
  (continuous_flow (Fl_lip P)).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)

/-- The forcing `v L₁'`. -/
def pw (l : ℝ → ℝ) (y : LeapMap.Z) : ℝ := y.2 * l y.1

/-- The forcing of one coordinate. -/
noncomputable def qq (l : ℝ → ℝ) (n : ℕ) (w : Phase (Sp n)) (y : LeapMap.Z) : ℝ :=
  ((n : ℝ) + 1) / n * Av (pw l) w * y.2 - (n : ℝ)⁻¹ * l y.1

theorem algebra (hn : 1 ≤ n) (w : Phase (Sp n)) (i : Fin (n + 1)) :
    ((√((n : ℝ) + 1) • (w.2 : Sp n) i, √((n : ℝ) + 1) * (√((n : ℝ) + 1) • (tang (Fl l n w.1) (w.2 : Sp n)) i)) : LeapMap.Z) =
      X l (co w i) + (0, qq l n w (co w i)) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have D0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have sq := mul_self_sqrt D0
  have m : Av (pw l) w = √((n : ℝ) + 1) * (∑ j, (w.2 : Sp n) j * l (w.1 j)) / ((n : ℝ) + 1) := by
    rw [Av_eq, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [pw, co]; ring
  have inn : ⟪(w.2 : Sp n), Fl l n w.1⟫ = -((n : ℝ)⁻¹ * ∑ j, (w.2 : Sp n) j * l (w.1 j)) := by
    rw [Fl, inner_smul_right, SamplerRun.inner_sum, cod_Sp, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ => by simp only [sv]; ring
  have t : (tang (Fl l n w.1) (w.2 : Sp n)) i = (n : ℝ)⁻¹ * -l (w.1 i) + ((n : ℝ)⁻¹ * ∑ j, (w.2 : Sp n) j * l (w.1 j))
    * (w.2 : Sp n) i := by
    simp only [tang, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inn]
    simp only [Fl, PiLp.smul_apply, sv, smul_eq_mul, cod_Sp]; ring
  refine Prod.ext ?_ ?_
  · simp [X, co]
  · simp only [X, co, qq, Prod.mk_add_mk, smul_eq_mul, m, t]
    generalize ∑ j, (w.2 : Sp n) j * l (w.1 j) = S
    generalize (w.2 : Sp n) i = y
    generalize l (w.1 i) = y'
    rw [← mul_assoc, sq]
    have e2 : ((n : ℝ) + 1) / n * (√((n : ℝ) + 1) * S / ((n : ℝ) + 1)) * (√((n : ℝ) + 1) * y) =
        (√((n : ℝ) + 1) * √((n : ℝ) + 1)) / n * S * y := by field_simp
    rw [e2, sq]
    field_simp; ring

/-- **The motion of one coordinate**: the free motion and a forcing along the velocity. -/
theorem coord_deriv (P : Po L l l1) (hn : 1 ≤ n) (z : Phase (Sp n)) (i : Fin (n + 1)) (τ : ℝ) :
    HasDerivAt (fun τ => co (fl l n τ z) i) (X l (co (fl l n τ z) i) + (0, qq l n (fl l n τ z) (co (fl l n τ z) i))) τ := by
  obtain ⟨a, b⟩ := isRay_flow (Fl_lip P) z (√((n : ℝ) + 1) * τ)
  have s : HasDerivAt (fun τ : ℝ => √((n : ℝ) + 1) * τ) (√((n : ℝ) + 1)) τ :=
    by simpa using (hasDerivAt_id τ).const_mul (√((n : ℝ) + 1))
  have pr : ∀ {γ : ℝ → Sp n} {w : Sp n} {t : ℝ}, HasDerivAt γ w t → HasDerivAt (fun t => γ t i) (w i) t := fun h =>
    ((EuclideanSpace.proj i : Sp n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h)
  exact (((pr a).scomp τ s).prodMk (((pr b).scomp τ s).const_mul (√((n : ℝ) + 1)))).congr_deriv (algebra hn _ i)

/-! ### Averages along the ray -/

variable {h g : LeapMap.Z → ℝ}

/-- The response of an average at lag `σ` to the forcing at the state `w`. -/
noncomputable def M (l l1 : ℝ → ℝ) (h : LeapMap.Z → ℝ) (σ : ℝ) (w : Phase (Sp n)) : ℝ :=
  ((n : ℝ) + 1) / n * Av (pw l) w * Av (fun y => y.2 * Q l l1 h σ y) w - (n : ℝ)⁻¹ * Av (fun y => l y.1 * Q l l1 h σ y) w

theorem M_eq (σ : ℝ) (w : Phase (Sp n)) : avg (fun i => qq l n w (co w i) * Q l l1 h σ (co w i)) = M l l1 h σ w := by
  rw [M, Av_eq (fun y => y.2 * Q l l1 h σ y), Av_eq (fun y => l y.1 * Q l l1 h σ y), SamplerRun.avg_eq, mul_div_assoc',
    mul_div_assoc',
    div_sub_div_same]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [qq]; ring

theorem chain (P : Po L l l1) (O : Obs L h) {ζ : ℝ → LeapMap.Z} {τ r q : ℝ} (hr : τ ≤ r)
    (hz : HasDerivAt ζ (X l (ζ τ) + (0, q)) τ) :
    HasDerivAt (fun s => h (phi l (r - s) (ζ s))) (q * Q l l1 h (r - τ) (ζ τ)) τ := by
  have b := MeanFree.duhamel P hr hz
  have c := ((O.d.differentiable one_ne_zero (phi l (r - τ) (ζ τ))).hasFDerivAt).comp_hasDerivAt τ b
  rw [ContinuousLinearMap.map_smul, smul_eq_mul] at c
  exact c

theorem avg_deriv (P : Po L l l1) (O : Obs L h) (hn : 1 ≤ n) (z : Phase (Sp n)) {r τ : ℝ} (hr : τ ≤ r) :
    HasDerivAt (fun s => Av (fun y => h (phi l (r - s) y)) (fl l n s z)) (M l l1 h (r - τ) (fl l n τ z)) τ := by
  have a : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), HasDerivAt (fun s => h (phi l (r - s) (co (fl l n s z) i)))
      (qq l n (fl l n τ z) (co (fl l n τ z) i) * Q l l1 h (r - τ) (co (fl l n τ z) i)) τ := fun i _ =>
    chain P O hr (coord_deriv P hn z i τ)
  rw [← M_eq]
  exact (HasDerivAt.fun_sum a).div_const _

theorem Av_fam_cont {F : ℝ → LeapMap.Z → ℝ} (hF : Fam L F) : Continuous fun p : ℝ × Phase (Sp n) => Av (F p.1) p.2 := by
  unfold Av avg
  exact (continuous_finsetSum _ fun i _ => hF.c.comp (continuous_fst.prodMk ((co_cont i).comp continuous_snd))).div_const _

theorem pw_fam (P : Po L l l1) : Fam L fun _ => pw l := (Fam.vel P).mul (Fam.force P).1

theorem M_cont (P : Po L l l1) (O : Obs L h) : Continuous fun p : ℝ × Phase (Sp n) => M l l1 h p.1 p.2 := by
  have a := Av_fam_cont (n := n) (pw_fam P)
  have b := Av_fam_cont (n := n) ((Fam.vel P).mul (Q_fam P O))
  have c := Av_fam_cont (n := n) ((Fam.force P).1.mul (Q_fam P O))
  exact ((continuous_const.mul a).mul b).sub (continuous_const.mul c)

/-- **The Duhamel identity for averages.** -/
theorem duhamel_avg (P : Po L l l1) (O : Obs L h) (hn : 1 ≤ n) (z : Phase (Sp n)) {r : ℝ} (hr : 0 ≤ r) :
    Av h (fl l n r z) = Av (fun y => h (phi l r y)) z + ∫ τ in (0 : ℝ)..r, M l l1 h (r - τ) (fl l n τ z) := by
  have c1 : Continuous fun τ : ℝ => fl l n τ z := (fl_cont (n := n) P).comp (Continuous.prodMk_left z)
  have c2 : Continuous fun τ : ℝ => (r - τ, fl l n τ z) := (continuous_const.sub continuous_id).prodMk c1
  have c := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => M l l1 h p.1 p.2) (M_cont P O) c2
  simp only [Function.comp_def] at c
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
    (f := fun s => Av (fun y => h (phi l (r - s) y)) (fl l n s z)) (f' := fun τ => M l l1 h (r - τ) (fl l n τ z)) (fun τ hτ => by
      rw [uIcc_of_le hr] at hτ
      exact avg_deriv P O hn z hτ.2) (c.intervalIntegrable _ _)
  rw [this]
  simp only [sub_self, sub_zero, phi_zero P, fl_zero P]; ring

end RTS.MeanDuhamel
