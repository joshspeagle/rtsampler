import RTS.Adjusted.FarStarts.KdkAdjustedErgodic
import RTS.Adjusted.FarStarts.CommonPartShort
import RTS.Adjusted.FarStarts.CommonPartRadial
import RTS.Adjusted.FarStarts.CommonPartEveryLength

/-!
# The cases in which the adjusted chain is geometrically ergodic (paper: `prop:kdk-ergodic`)

In every iteration the chain draws a word of at most `K` palindromic schemes, each scaled by the step size `h = S/K`. The law of
the word does not change when the word is reversed. With probability at least `p` the first scheme starts with a kick and the
length of the trajectory is at least `s₁`.

* `case_any`: regular target, every `S`, `K ≥ K₀`. The laws of the length converge to a law other than the point mass at zero.
* `case_short`: words of `K` schemes, regular target, `S ≤ S₀`. If all words start with a kick, every `K ≥ 1` is allowed.
* `radial_all`: a fixed palindromic word that starts with a kick, radial target, `D ≥ 3`, every `S` and every number of steps.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.KergCase

open Sampler FlowSteps ShadowThm ShadowDensity BiasAbstract BiasTame BiasDrift BiasKernel BiasMain MixtWord NmixErg KergFar
  KergRev
  KergErg

section words

/-- A family of palindromic schemes with nonnegative arcs. The schemes in `G` start with a kick of an arc of at least `b`. -/
structure Fam {J : Type} (l : J → List Sub) (G : Set J) (b : ℝ) : Prop where
  pos : ∀ j, Pos (l j)
  sum : ∀ j, dsum (l j) = 1
  sumk : ∀ j, ksum (l j) = 1
  rev : ∀ j, (l j).reverse = l j
  b0 : 0 < b
  kick : ∀ j ∈ G, ∃ (a : ℝ) (R : List Sub), b ≤ a ∧ l j = .kick a :: R

/-- A random word of at most `K` letters. Its law does not change when the word is reversed. -/
structure Rnd {ι J : Type} [MeasurableSpace ι] (K : ℕ) (P : Measure ι) (w : ι → List J) (σ : ι → ι) : Prop where
  len : ∀ i, (w i).length ≤ K
  rev : ∀ i, w (σ i) = (w i).reverse
  inv : ∀ i, σ (σ i) = i
  pres : MeasurePreserving σ P P

/-- The first letter of the word lies in `G`. -/
def Fst {J : Type} (G : Set J) (w : List J) : Prop := ∃ j ∈ G, ∃ w' : List J, w = j :: w'

variable {ι J : Type} [MeasurableSpace ι] {P : Measure ι} {w : ι → List J} {σ : ι → ι} {l : J → List Sub} {G : Set J} {b : ℝ}

theorem sym {K : ℕ} (hl : Fam l G b) (hw : Rnd K P w σ) (t : ℝ) : Sym P (fun i => mw l t (w i)) σ where
  rev i := by rw [hw.rev, mw_rev hl.rev]
  inv := hw.inv
  pres := hw.pres

theorem lag_fst (hl : Fam l G b) {t β : ℝ} (t0 : 0 ≤ t) (β0 : 0 < β) {v : List J} (hv : Fst G v) :
    lag β (mw l t v) ≤ (1 + 1 / b) / β := by
  obtain ⟨j, hj, v', rfl⟩ := hv
  obtain ⟨a, R, ha, e⟩ := hl.kick j hj
  refine (lag_kick hl.pos hl.sum hl.sumk β0 t0 e (hl.b0.trans_le ha) v').trans ?_
  have := hl.b0
  gcongr

/-- The trajectories with the random words satisfy the conditions of `KergErg.erg_words`. -/
theorem lists {K : ℕ} (K1 : 1 ≤ K) (hl : Fam l G b) (hw : Rnd K P w σ) {S h₀ p s₁ : ℝ} (S0 : 0 < S) (h0 : 0 ≤ h₀)
    (hh : S / K ≤ h₀ ∨ ∀ i, Fst G (w i)) (hp : ENNReal.ofReal p ≤ P {i | s₁ ≤ (w i).length * (S / K) ∧ Fst G (w i)}) :
    Lists S h₀ (1 + 1 / b) p s₁ P fun i => mw l (S / K) (w i) := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  have t0 : 0 ≤ S / K := by positivity
  have b0 := hl.b0
  refine ⟨fun i => ?_, fun i β β0 => ?_, hp.trans (measure_mono fun i hi => ⟨?_, fun β β0 => lag_fst hl t0 β0 hi.2⟩)⟩
  · obtain ⟨a1, a2, a3⟩ := traj_word hl.pos hl.sum hl.sumk t0 (w i)
    refine ⟨a1, by rw [a2, a3], ?_⟩
    rw [a2]
    have : ((w i).length : ℝ) ≤ K := by exact_mod_cast hw.len i
    calc ((w i).length : ℝ) * (S / K) ≤ K * (S / K) := by gcongr
      _ = S := by field_simp
  · rcases hh with hh | hh
    · refine (lag_word hl.pos hl.sum hl.sumk β0 t0 (w i)).trans (add_le_add hh ?_)
      gcongr
      have : 0 < 1 / b := by positivity
      linarith
    · exact (lag_fst hl t0 β0 (hh i)).trans (by linarith)
  · rw [(traj_word hl.pos hl.sum hl.sumk t0 (w i)).2.1]; exact hi.1

end words

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ}

/-- **Short trajectories, regular target.** The bound `S₀` depends on the target only. The constants do not depend on the
schemes, on the law of the word and on the number `K` of steps, if the step size is at most `h₀` or if all words start with a
kick. -/
theorem case_short (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S lam β p : ℝ, 0 < S → S ≤ S₀ →
    0 < lam → 0 < β → 0 < p → ∃ h₀ C ρ M' : ℝ, 0 < h₀ ∧ ∀ (J : Type) (l : J → List Sub) (G : Set J), Fam l G β → ∀ K : ℕ, 1 ≤ K →
      ∀ (ι : Type) [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P]
        (w : ι → List J) (σ : ι → ι), Rnd K P w σ → (∀ i, (w i).length = K) → ENNReal.ofReal p ≤ P {i | Fst G (w i)} →
          (S / K ≤ h₀ ∨ ∀ i, Fst G (w i)) → Erg (Ka h P fun i => mw l (S / K) (w i)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨κ, S₀, κ0, κ1, S0', H⟩ := KergShort.minor_len h hD
  refine ⟨S₀, S0', fun S lam β p S0 hS l0 β0 p0 => ?_⟩
  obtain ⟨h₀, r, h00, r2, B⟩ := erg_words h hD S0 l0 S0 (show 0 ≤ 1 + 1 / β by positivity) p0
  obtain ⟨n₀, ε, n1, ε0, Mi⟩ := H S S0 hS (max r (5 / 4 * S)) 1 (le_max_right _ _) one_pos
  obtain ⟨C, ρ, M', er⟩ := B n₀ ε n1 ε0
  refine ⟨h₀, C, ρ, M', h00, fun J l G hl K K1 ι _ _ _ P _ w σ hw hK hp hh => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  have t0 : 0 ≤ S / K := by positivity
  have len : ∀ i, ((w i).length : ℝ) * (S / K) = S := fun i => by rw [hK]; field_simp
  refine er ι P _ σ (sym hl hw _) (lists K1 hl hw S0 h00.le hh (hp.trans (measure_mono fun i hi => ⟨(len i).ge, hi⟩))) ?_
  obtain ⟨ν, ν1, hν⟩ := Mi ι P (fun i => mw l (S / K) (w i)) (fun i => by
    obtain ⟨a1, a2, a3⟩ := traj_word hl.pos hl.sum hl.sumk t0 (w i)
    exact ⟨a1, by rw [a2, a3]⟩) (by
      have e : {i | S ≤ dsum (mw l (S / K) (w i)) ∧ dsum (mw l (S / K) (w i)) ≤ (1 + κ / 4) * S} = univ :=
        eq_univ_of_forall fun i => by
        rw [mem_setOf_eq, (traj_word hl.pos hl.sum hl.sumk t0 (w i)).2.1, len]
        exact ⟨le_rfl, le_mul_of_one_le_left S0.le (by linarith)⟩
      rw [e, measure_univ, ENNReal.ofReal_one])
  exact ⟨ν, ν1, fun x hx => hν x (hx.trans (le_max_left _ _))⟩

/-- **Radial targets, one word that starts with a kick**: every length and every number of steps, with common constants. -/
theorem radial_all (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) {β S lam : ℝ}
    (β0 : 0 < β) (S0 : 0 < S) (l0 : 0 < lam) : ∃ C ρ M' : ℝ, ∀ (J : Type) (l : J → List Sub) (G : Set J), Fam l G β →
      ∀ v : List J, Fst G v → v.reverse = v →
        Erg (Ka h (dirac ()) fun _ : Unit => mw l (S / v.length) v) (wt lam) C ρ M' (pos L) := by
  obtain ⟨h₀, r, h00, r2, B⟩ := erg_words h (by omega) S0 l0 S0 (show 0 ≤ 1 + 1 / β by positivity) one_pos
  obtain ⟨n₀, ε, n1, ε0, Mi⟩ := KergRad.minor_one hrot h hD S0 (show 0 ≤ r by linarith)
  obtain ⟨C, ρ, M', er⟩ := B n₀ ε n1 ε0
  refine ⟨C, ρ, M', fun J l G hl v hv rv => ?_⟩
  have K1 : 1 ≤ v.length := by obtain ⟨j, -, v', rfl⟩ := hv; simp
  have K0 : (0 : ℝ) < v.length := by exact_mod_cast K1
  have t0 : 0 ≤ S / v.length := by positivity
  have len : (v.length : ℝ) * (S / v.length) = S := by field_simp
  have hw : Rnd v.length (dirac ()) (fun _ : Unit => v) id := ⟨fun _ => le_rfl, fun _ => rv.symm, fun _ => rfl,
    MeasurePreserving.id _⟩
  have ls := lists (p := 1) (s₁ := S) K1 hl hw S0 h00.le (.inr fun _ => hv) (by
    have : {i : Unit | S ≤ ((v.length : ℝ)) * (S / v.length) ∧ Fst G v} = univ := eq_univ_of_forall fun _ => ⟨len.ge, hv⟩
    rw [this, measure_univ, ENNReal.ofReal_one])
  refine er Unit _ _ id (sym hl hw _) ls (Mi Unit _ _ (mw l (S / v.length) v) (fun _ => rfl) (ls.traj ()) ?_ ?_)
  · rw [(traj_word hl.pos hl.sum hl.sumk t0 v).2.1, len]
  · rw [mw_rev hl.rev, rv]

/-- **Every limit law of the length other than the point mass at zero, regular targets.** -/
theorem case_any {J : Type} [Fintype J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : J → List Sub} {G : Set J}
    {β S lam p s₁ : ℝ} (hl : Fam l G β) (S0 : 0 < S) (l0 : 0 < lam) (p0 : 0 < p) (s0 : 0 < s₁) {pr : ℕ → ℕ → ℝ} {ν : Measure ℝ}
    (H : ZigErg.Law S pr ν) {T : ℝ} (Ts : T ∈ ν.support) (T0 : 0 < T) : ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ (ι : Type) [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P]
        (w : ι → List J) (σ : ι → ι), Rnd K P w σ → (∀ k, k ≤ K → P {i | (w i).length = k} = ENNReal.ofReal (pr K k)) →
          ENNReal.ofReal p ≤ P {i | s₁ ≤ (w i).length * (S / K) ∧ Fst G (w i)} →
            Erg (Ka h P fun i => mw l (S / K) (w i)) (wt lam) C ρ M' (pos L) := by
  have β0 := hl.b0
  obtain ⟨h₀, r, h00, r2, B⟩ := erg_words h hD S0 l0 s0 (show 0 ≤ 1 + 1 / β by positivity) p0
  obtain ⟨K₁, n₀, ε, k1, n1, ε0, Mi⟩ := KergPair.minor_any h hD hl.pos hl.sum hl.sumk S0 H Ts T0 r
  obtain ⟨C, ρ, M', er⟩ := B n₀ ε n1 ε0
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge (S / h₀)
  refine ⟨max K₁ K₂, C, ρ, M', k1.trans (le_max_left _ _), fun K hK ι _ _ _ P _ w σ hw hlen hp => ?_⟩
  have K1 : 1 ≤ K := k1.trans ((le_max_left _ _).trans hK)
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  have hh : S / K ≤ h₀ := by
    have : (K₂ : ℝ) ≤ K := by exact_mod_cast (le_max_right _ _).trans hK
    rw [div_le_iff₀ K0]
    rw [div_le_iff₀ h00] at hK₂
    have := mul_le_mul_of_nonneg_right this h00.le
    linarith
  exact er ι P _ σ (sym hl hw _) (lists K1 hl hw S0 h00.le (.inl hh) hp) (Mi K ((le_max_left _ _).trans hK) ι P w hw.len hlen)

end RTS.KergCase
