import RTS.Bias.NoisySchemes.NoiseShiftEveryTarget

/-!
# A random choice of the version of the step, for every probability

Paper on constant-speed samplers, Online Appendix 2, Theorem "Random choice of the version" (`thm:f-versions`).

Every step of a trajectory has the version A (drift, turn, drift) with probability `p` and the version B (half turn, drift, half turn)
otherwise. Half turns of neighboring steps that meet at a position share one evaluation of the score. `NanyScheme.noisy_any` gives the
stationary distribution of the trajectory ends for every `p`. This file adds the evaluations of the score for every `p` in `[0, 1]`.

* `mean_first`, `mean_next`, `mean_last`: the mean of the sum of `f` over all evaluations is a combination of means of `f` at positions
  inside the trajectory. The weights depend only on `p`.
* `reads_one`: the expected number of evaluations of a trajectory is `(1 + p (1 - p)) K + (1 - p)²`, from every start.
* `random_versions`: the theorem of the paper. The noise adds `κ η Cov(f, L)` with `κ = 1 - 3 p (1 - p)/4` to the mean of `f` at the
  trajectory ends and to the mean of `f` over all evaluations, up to `o(h²)`.

In the units of the archive the arc of a step is `S/K = h √D`, and `(S/K)² σ²/(12 (D - 1))` is the number `η` of the paper.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.RandomVersions

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord BiasKernel BiasMain BiasTame BiasSource BiasRun
open BiasDrift MixtWord BiasPot BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit BiasGauss
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixRecord NmixScheme NmixConst NmixMain NanyErg NanyMix NanyScheme
open NmixReads (last_nu evs evs_end int_ite Fr ev Xs mFr bFr mev bev Xs_succ rec_some Nr Nr.add Nr.smul rd)
open BiasNoise (Pot covL)
open GaussianStart (L0)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {m b M Γ γ σ : ℝ} {f : E → ℝ}

theorem ra_true : ra true = 0 := by simp [ra]

theorem ra_false : ra false = 1 / 2 := by simp [ra]

/-! ### The means of the sum over the evaluations -/

section means

variable [Nontrivial E] (P : Measure Bool) [IsProbabilityMeasure P] {S lam p : ℝ} {K : ℕ}

/-- The evaluations of a step after `n + 1` steps in the mean. -/
theorem mean_ev (h : Tame L m b M Γ γ) (p1 : P.real {true} = p) (p2 : P.real {false} = 1 - p) (t0 : 0 ≤ S / K)
    (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S) (x : E) (j : Bool) :
    ∫ θ, ev L σ (S / K) f x (ch (n + 1) θ.2.1) j (θ.1, θ.2.2) ∂nu E P =
      p * ((if ra true + ra j = 0 then 0 else rc L ra rT P S K σ n (some true) 0 f x) +
        if j = true then rc L ra rT P S K σ n (some true) (1 / 2) f x else 0) +
      (1 - p) * ((if ra false + ra j = 0 then 0 else rc L ra rT P S K σ n (some false) 0 f x) +
        if j = true then rc L ra rT P S K σ n (some false) (1 / 2) f x else 0) := by
  have a := (last_nu P n (g := fun l i q => ev L σ (S / K) f x (l ++ [i]) j q) (fun l i => mev h σ _ mf x _ _)
    (C := 2 * (exp (lam * (S + 2)) * wt lam x)) fun c i q =>
      bev t0 t1 l0 hf (by rw [List.length_append, ch_len]; exact hn) x j q).2.2
  have b : ∀ i, ∫ θ, ev L σ (S / K) f x (ch n θ.2.1 ++ [i]) j (θ.1, θ.2.2) ∂nu E P =
      (if ra i + ra j = 0 then 0 else rc L ra rT P S K σ n (some i) 0 f x) +
        if j = true then rc L ra rT P S K σ n (some i) (1 / 2) f x else 0 := fun i => by
    obtain ⟨i1, e1⟩ := rec_some (σ := σ) P h t0 t1 l0 mf hf hn x i le_rfl zero_le_one
    obtain ⟨i2, e2⟩ := rec_some (σ := σ) P h t0 t1 l0 mf hf hn x i (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← e1, ← e2, ← int_ite i1 i2]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [ev, pe_snoc, av, mul_zero, mul_one_div]
  simp only [ch_succ]
  rw [a, Fintype.sum_bool, p1, p2, b, b]

/-- **The first step** has one evaluation: in its middle for the version A and at the start for the version B. -/
theorem mean_first (h : Tame L m b M Γ γ) (p1 : P.real {true} = p) (p2 : P.real {false} = 1 - p) (t0 : 0 < S / K)
    (t1 : S / K ≤ 1) (S0 : 0 ≤ S) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) (x : E) :
    Integrable (Xs L σ (S / K) f x 1) (nu E P) ∧ ∫ θ, Xs L σ (S / K) f x 1 θ ∂nu E P =
      p * rc L ra rT P S K σ 0 none (1 / 2) f x + (1 - p) * rc L ra rT P S K σ 0 none 0 f x := by
  have z : ∀ θ, Xs L σ (S / K) f x 0 θ = 0 := fun θ => rfl
  have hl : ∀ c : ℕ → Bool, ((ch 0 c).length : ℝ) * (S / K) ≤ S := fun c => by rw [ch_len]; simpa using S0
  obtain ⟨i1, i2, e⟩ := last_nu (E := E) P 0 (g := fun l j q => ev L σ (S / K) f x l j q) (fun l i => mev h σ _ mf x _ _)
    (C := 2 * (exp (lam * (S + 2)) * wt lam x)) fun c i q => bev t0.le t1 l0 hf (hl c) x i q
  have s : ∀ θ, Xs L σ (S / K) f x 1 θ = ev L σ (S / K) f x (ch 0 θ.2.1) (θ.2.1 0) (θ.1, θ.2.2) := fun θ => by
    rw [Xs_succ t0, z, zero_add]
  have F0 : ∀ r, ∫ θ, Fr L σ (S / K) f x (S / K * r) (ch 0 θ.2.1) (θ.1, θ.2.2) ∂nu E P = rc L ra rT P S K σ 0 none r f x :=
    fun r => rfl
  refine ⟨i1.congr (.of_forall fun θ => (s θ).symm), ?_⟩
  simp only [s]
  rw [e, Fintype.sum_bool, p1, p2, ← F0, ← F0]
  congr 2 <;> refine integral_congr_ae (.of_forall fun θ => ?_)
  · simp [ev, ch_zero, pe, av, ra, div_eq_mul_inv]
  · simp [ev, ch_zero, pe, av, ra]

/-- **The next steps.** The step after a step `i` has an evaluation at the common position unless both steps have the version A, and a
step with the version A has an evaluation in its middle. -/
theorem mean_next (h : Tame L m b M Γ γ) (p1 : P.real {true} = p) (p2 : P.real {false} = 1 - p) (t0 : 0 < S / K)
    (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S) (x : E) (iX : Integrable (Xs L σ (S / K) f x (n + 1)) (nu E P)) :
    Integrable (Xs L σ (S / K) f x (n + 2)) (nu E P) ∧ ∫ θ, Xs L σ (S / K) f x (n + 2) θ ∂nu E P =
      ∫ θ, Xs L σ (S / K) f x (n + 1) θ ∂nu E P + (p * (1 - p) * rc L ra rT P S K σ n (some true) 0 f x +
        (1 - p) * rc L ra rT P S K σ n (some false) 0 f x + p * p * rc L ra rT P S K σ n (some true) (1 / 2) f x +
          p * (1 - p) * rc L ra rT P S K σ n (some false) (1 / 2) f x) := by
  obtain ⟨i1, i2, e⟩ := last_nu (E := E) P (n + 1) (g := fun l j q => ev L σ (S / K) f x l j q) (fun l i => mev h σ _ mf x _ _)
    (C := 2 * (exp (lam * (S + 2)) * wt lam x)) fun c i q => bev t0.le t1 l0 hf (by rw [ch_len]; exact hn) x i q
  have s : ∀ θ, Xs L σ (S / K) f x (n + 2) θ = Xs L σ (S / K) f x (n + 1) θ +
      ev L σ (S / K) f x (ch (n + 1) θ.2.1) (θ.2.1 (n + 1)) (θ.1, θ.2.2) := fun θ => Xs_succ t0 x (n + 1) θ
  refine ⟨(iX.add i1).congr (.of_forall fun θ => (s θ).symm), ?_⟩
  simp only [s]
  rw [integral_add iX i1, e, Fintype.sum_bool, p1, p2, mean_ev P h p1 p2 t0.le t1 l0 mf hf hn,
    mean_ev P h p1 p2 t0.le t1 l0 mf hf hn, ra_true, ra_false]
  generalize rc L ra rT P S K σ n (some true) 0 f x = A
  generalize rc L ra rT P S K σ n (some false) 0 f x = B
  generalize rc L ra rT P S K σ n (some true) (1 / 2) f x = C'
  generalize rc L ra rT P S K σ n (some false) (1 / 2) f x = D'
  rw [ite_eq_left (by norm_num : (0 : ℝ) + 0 = 0), ite_eq_right (by norm_num : ¬ (0 : ℝ) + 1 / 2 = 0), ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) + 0 = 0),
    ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) + 1 / 2 = 0), ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by simp : ¬ (false = true)),
    ite_eq_right (by simp : ¬ (false = true))]
  ring

/-- **The end of the trajectory.** A last step with the version B has one more evaluation at the end. -/
theorem mean_last (h : Tame L m b M Γ γ) (p1 : P.real {true} = p) (p2 : P.real {false} = 1 - p) (t0 : 0 < S / K)
    (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S) (x : E) (iX : Integrable (Xs L σ (S / K) f x (n + 1)) (nu E P)) :
    ∫ θ, evs L σ f ((wx ra rT none (ch (n + 1) θ.2.1) none).map (scale (S / K))) θ.2.2 (x, θ.1) ∂nu E P =
      ∫ θ, Xs L σ (S / K) f x (n + 1) θ ∂nu E P + (1 - p) * rc L ra rT P S K σ n (some false) 0 f x := by
  obtain ⟨i1, i2, e⟩ := last_nu (E := E) P n
    (g := fun l i q => (if ra i = 0 then 0 else Fr L σ (S / K) f x (S / K * 0) (l ++ [i]) q))
    (fun l i => by
      by_cases hi : ra i = 0
      · simp only [ite_eq_left hi]; exact measurable_const
      · simp only [ite_eq_right hi]; exact mFr h σ _ mf x _ _)
    (C := exp (lam * (S + 2)) * wt lam x) fun c i q => by
      have a := bFr (L := L) (σ := σ) t0.le t1 (le_of_eq (mul_zero (S / K)).symm) (by rw [mul_zero]; exact zero_le_one) l0 hf
        (l := ch n c ++ [i]) (S := S) (by rw [List.length_append, ch_len]; exact hn) x q
      split_ifs
      · rw [abs_zero]; exact (abs_nonneg _).trans a
      · exact a
  have s : ∀ θ : Dir E × ((ℕ → Bool) × (ℕ → E)),
      evs L σ f ((wx ra rT none (ch (n + 1) θ.2.1) none).map (scale (S / K))) θ.2.2 (x, θ.1) = Xs L σ (S / K) f x (n + 1) θ +
        if ra (θ.2.1 n) = 0 then 0 else Fr L σ (S / K) f x (S / K * 0) (ch n θ.2.1 ++ [θ.2.1 n]) (θ.1, θ.2.2) := fun θ => by
    rw [evs_end t0, mul_zero, Xs, ch_succ, pe_snoc]; rfl
  simp only [s]
  rw [integral_add iX i1, e, Fintype.sum_bool, p1, p2,
    ← (rec_some (σ := σ) P h t0.le t1 l0 mf hf hn x false le_rfl zero_le_one).2]
  simp [ra]

end means

/-! ### The noise shift of the sum over the evaluations -/

section shift

variable [Nontrivial E] (P : Measure Bool) [IsProbabilityMeasure P] {S lam p σ' D δ : ℝ} {K : ℕ} {μ₁ μ₀ : Measure E}

/-- The expected number of evaluations of a trajectory of `K` steps. -/
noncomputable def number (p : ℝ) (K : ℕ) : ℝ := (1 + p * (1 - p)) * K + (1 - p) ^ 2

theorem number_pos (p0 : 0 ≤ p) (p1 : p ≤ 1) (K0 : 0 < K) : 0 < number p K := by
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have q : 0 ≤ p * (1 - p) := mul_nonneg p0 (by linarith)
  unfold number; positivity

/-- The noise shift of the sum over all evaluations, from the noise shift of `f` at the positions inside the trajectory. -/
theorem reads_shift (h : Tame L m b M Γ γ) (p0 : 0 ≤ p) (p3 : p ≤ 1) (p1 : P.real {true} = p) (p2 : P.real {false} = 1 - p)
    (S0 : 0 < S) (K0 : 0 < K) (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x)
    (H : ∀ (n : ℕ) (o : Option Bool), n + o.toList.length ≤ K → ∀ r, 0 ≤ r → r ≤ 1 →
      Nr μ₁ μ₀ D δ (rc L ra rT P S K σ n o r f) (rc L ra rT P S K σ' n o r f) 1) :
    Nr μ₁ μ₀ D δ (rd L P S K σ f) (rd L P S K σ' f) (number p K) := by
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have t0 : 0 < S / K := by positivity
  have q0 : 0 ≤ 1 - p := by linarith
  have hl : ∀ n : ℕ, n + 1 ≤ K → ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S := fun n hn => by
    have : ((n + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hn
    calc ((n + 1 : ℕ) : ℝ) * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right this t0.le
      _ = S := by field_simp
  have A : ∀ n : ℕ, n + 1 ≤ K → (∀ x, Integrable (Xs L σ (S / K) f x (n + 1)) (nu E P)) ∧
      (∀ x, Integrable (Xs L σ' (S / K) f x (n + 1)) (nu E P)) ∧
      Nr μ₁ μ₀ D δ (fun x => ∫ θ, Xs L σ (S / K) f x (n + 1) θ ∂nu E P) (fun x => ∫ θ, Xs L σ' (S / K) f x (n + 1) θ ∂nu E P)
        (1 + (1 + p * (1 - p)) * n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have a := fun x => mean_first (σ := σ) P h p1 p2 t0 t1 S0.le l0 mf hf x
      have b := fun x => mean_first (σ := σ') P h p1 p2 t0 t1 S0.le l0 mf hf x
      refine ⟨fun x => (a x).1, fun x => (b x).1, ?_⟩
      have c := ((H 0 none (by simp) (1 / 2) (by norm_num) (by norm_num)).smul p0).add
        ((H 0 none (by simp) 0 le_rfl zero_le_one).smul q0)
      have e : (1 : ℝ) + (1 + p * (1 - p)) * ((0 : ℕ) : ℝ) = p * 1 + (1 - p) * 1 := by push_cast; ring
      rw [e]
      simp only [zero_add, (a _).2, (b _).2]
      exact c
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have a := fun x => mean_next (σ := σ) P h p1 p2 t0 t1 l0 mf hf (hl n (by omega)) x (i1 x)
      have b := fun x => mean_next (σ := σ') P h p1 p2 t0 t1 l0 mf hf (hl n (by omega)) x (i2 x)
      refine ⟨fun x => (a x).1, fun x => (b x).1, ?_⟩
      have q : 0 ≤ p * (1 - p) := mul_nonneg p0 q0
      have g := fun i => H n (some i) (by simpa using (by omega : n + 1 ≤ K))
      have c := i3.add (((((g true 0 le_rfl zero_le_one).smul q).add ((g false 0 le_rfl zero_le_one).smul q0)).add
        ((g true (1 / 2) (by norm_num) (by norm_num)).smul (mul_nonneg p0 p0))).add
          ((g false (1 / 2) (by norm_num) (by norm_num)).smul q))
      have e : (1 : ℝ) + (1 + p * (1 - p)) * ((n + 1 : ℕ) : ℝ) = 1 + (1 + p * (1 - p)) * n +
          (p * (1 - p) * 1 + (1 - p) * 1 + p * p * 1 + p * (1 - p) * 1) := by push_cast; ring
      rw [e]
      simp only [(a _).2, (b _).2]
      exact c
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  obtain ⟨i1, i2, i3⟩ := A n le_rfl
  have a := fun x => mean_last (σ := σ) P h p1 p2 t0 t1 l0 mf hf (hl n le_rfl) x (i1 x)
  have b := fun x => mean_last (σ := σ') P h p1 p2 t0 t1 l0 mf hf (hl n le_rfl) x (i2 x)
  have c := i3.add ((H n (some false) (by simp) 0 le_rfl zero_le_one).smul q0)
  have e : number p (n + 1) = 1 + (1 + p * (1 - p)) * n + (1 - p) * 1 := by unfold number; push_cast; ring
  rw [e]
  have r1 : rd L P S (n + 1) σ f = fun x => ∫ θ, Xs L σ (S / (n + 1 : ℕ)) f x (n + 1) θ ∂nu E P +
      (1 - p) * rc L ra rT P S (n + 1) σ n (some false) 0 f x := funext a
  have r2 : rd L P S (n + 1) σ' f = fun x => ∫ θ, Xs L σ' (S / (n + 1 : ℕ)) f x (n + 1) θ ∂nu E P +
      (1 - p) * rc L ra rT P S (n + 1) σ' n (some false) 0 f x := funext b
  rw [r1, r2]
  exact c

/-- The expected number of evaluations of a trajectory is `(1 + p (1 - p)) K + (1 - p)²`, from every start. -/
theorem reads_one (h : Tame L m b M Γ γ) (p0 : 0 ≤ p) (p3 : p ≤ 1) (p1 : P.real {true} = p) (p2 : P.real {false} = 1 - p)
    (S0 : 0 < S) (K0 : 0 < K) (t1 : S / K ≤ 1) (σ : ℝ) (x : E) : rd L P S K σ (fun _ => 1) x = number p K := by
  have r1 : ∀ n o r, rc L ra rT P S K σ n o r (fun _ => 1) = fun _ => 1 := fun n o r => by
    funext y
    rw [rc, integral_const, probReal_univ, one_smul]
  have a := (reads_shift (μ₁ := Measure.dirac x) (μ₀ := 0) (D := 1) (δ := 0) (σ := σ) (σ' := σ) (lam := 0) P h p0 p3 p1 p2 S0 K0 t1
    le_rfl measurable_const (fun x => by rw [wt, zero_mul, exp_zero, abs_one]) fun n o _ r _ _ => by
      rw [r1]; exact ⟨integrable_const _, integrable_zero_measure, by simp⟩).2.2
  rw [integral_dirac, integral_zero_measure, mul_zero, sub_zero, mul_one] at a
  exact sub_eq_zero.mp (abs_nonpos_iff.mp a)

end shift

/-! ### The theorem -/

local notation "nn" => (cod E : ℝ)

/-- The noise constant `κ = 1 - 3 p (1 - p)/4`. -/
theorem kappa {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : haveI := coin_prob p0 p1
    kb ra rT (coin p) = 1 - 3 / 4 * (p * (1 - p)) := by
  have := coin_prob p0 p1
  have h1 := (coin_true p0).1
  have h2 := (coin_true p0).2 p1
  rw [kb_eq _ stp_rdkd]
  simp only [Fintype.sum_bool, h1, h2, ra, rT, ite_true, Bool.false_eq_true, ite_false, cub_dkd, cub]
  ring

variable {S Sg lam p : ℝ}

/-- **Random choice of the version** (`thm:f-versions`), for every regular target in dimension `D ≥ 2`, every trajectory length `S > 0`
and every probability `p` of the version A. The chain is geometrically ergodic uniformly in the number `K` of steps and in the noise
level `σ ≤ Sg`. With `κ = 1 - 3 p (1 - p)/4` the following holds uniformly in `σ` and in `|f| ≤ V`.

* The stationary mean of `f` is `E_π f + (S/K)² (p ⟨a, f⟩ + (1 - p) ⟨a', f⟩) + κ η Cov(f, L) + o((S/K)²)`, where `a` and `a'` are the
  functions of the versions A and B.
* The expected number of evaluations of a trajectory is `(1 + p (1 - p)) K + (1 - p)²`.
* The expected sum of `f` over all evaluations, divided by this number, has the same term `κ η Cov(f, L)`. -/
theorem random_versions (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p0 : 0 ≤ p) (p1 : p ≤ 1) (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := coin_prob p0 p1
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a a' : E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L ra rT S K σ (coin p)) (wt lam) C ρ M' (μ K σ) ∧
        ∀ x, rd L (coin p) S K σ (fun _ => 1) x = (1 + p * (1 - p)) * K + (1 - p) ^ 2) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (src L (KDK 1) S) a' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (p * ∫ x, a x * f x ∂pos L + (1 - p) * ∫ x, a' x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * (1 - 3 / 4 * (p * (1 - p))) * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |(∫ x, rd L (coin p) S K σ f x ∂μ K σ) / ((1 + p * (1 - p)) * K + (1 - p) ^ 2) -
            (∫ x, rd L (coin p) S K 0 f x ∂μ K 0) / ((1 + p * (1 - p)) * K + (1 - p) ^ 2) -
          (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (1 - 3 / 4 * (p * (1 - p))) * covL L f)| ≤ ε * (S / K) ^ 2 := by
  have := coin_prob p0 p1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, h4, -⟩ := noisy_any (coin p) h hD stp_rdkd S0 Sg0 l0
  have q1 := (coin_true p0).1
  have q2 := (coin_true p0).2 p1
  have e1 : src L (fw (ra true) (rT true)) S = src L (DKD 1) S := funext fun x => src_rdkd L true S x
  have e2 : src L (fw (ra false) (rT false)) S = src L (KDK 1) S := funext fun x => src_rdkd L false S x
  have b1 := h2 true
  have b2 := h2 false
  rw [e1] at b1
  rw [e2] at b2
  rw [kappa p0 p1] at h3 h4
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge S
  have T1 : ∀ K : ℕ, max K₂ 1 ≤ K → 0 < K ∧ S / K ≤ 1 := fun K hK => by
    have k2 : K₂ ≤ K := (le_max_left _ _).trans hK
    have k0 : 0 < K := (le_max_right _ _).trans hK
    refine ⟨k0, ?_⟩
    rw [div_le_one (by exact_mod_cast k0)]
    exact hK₂.trans (by exact_mod_cast k2)
  refine ⟨C, ρ, M', max K₀ (max K₂ 1), μ, a true, a false, fun K hK σ σ0 σ1 =>
    ⟨h1 K ((le_max_left _ _).trans hK) σ σ0 σ1, fun x => ?_⟩, b1, b2, fun ε ε0 => ?_, fun ε ε0 => ?_⟩
  · obtain ⟨K0, t1⟩ := T1 K ((le_max_right _ _).trans hK)
    exact reads_one _ h p0 p1 q1 q2 S0 K0 t1 σ x
  · obtain ⟨K₁, H⟩ := h3 ε ε0
    refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
    have := H K hK σ σ0 σ1 f mf hf
    rwa [Fintype.sum_bool, q1, q2] at this
  obtain ⟨K₁, H⟩ := h4 ε ε0
  refine ⟨max (max K₁ K₀) (max K₂ 1), fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have k1 : K₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have k0 : K₀ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  obtain ⟨K0, t1⟩ := T1 K ((le_max_right _ _).trans hK)
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have t0 : 0 ≤ S / K := by positivity
  have I : ∀ σ', 0 ≤ σ' → σ' ≤ Sg → ∀ (n : ℕ) (o : Option Bool), n + o.toList.length ≤ K → ∀ r, 0 ≤ r → r ≤ 1 →
      Integrable (rc L ra rT (coin p) S K σ' n o r f) (μ K σ') := by
    intro σ' s0 s1 n o hn r r0 r1
    have hn' : ((n + o.toList.length : ℕ) : ℝ) * (S / K) ≤ S := by
      have q : ((n + o.toList.length : ℕ) : ℝ) ≤ K := by exact_mod_cast hn
      calc ((n + o.toList.length : ℕ) : ℝ) * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right q t0
        _ = S := by field_simp
    obtain ⟨b1, b2⟩ := rc_bd (α := ra) (T := rT) (P := coin p) h stp_rdkd σ' t0 t1 (mul_nonneg t0 r0)
      ((mul_le_mul t1 r1 r0 zero_le_one).trans_eq (one_mul 1)) hn' l0.le mf hf
    exact ((h1 K k0 σ' s0 s1).int.const_mul (exp (lam * (S + 2)))).mono' b1.aestronglyMeasurable
      (.of_forall fun x => (b2 x).2)
  have R := (reads_shift (μ₁ := μ K σ) (μ₀ := μ K 0) (D := (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (1 - 3 / 4 * (p * (1 - p))) * covL L f))
    (δ := ε * (S / K) ^ 2) (σ := σ) (σ' := 0) _ h p0 p1 q1 q2 S0 K0 t1 l0.le mf hf fun n o hn r r0 r1 =>
      ⟨I σ σ0 σ1 n o hn r r0 r1, I 0 le_rfl Sg0 n o hn r r0 r1, by
        rw [one_mul, one_mul]; exact H K k1 σ σ0 σ1 n o hn r r0 r1 f mf hf⟩).2.2
  have N0 := number_pos p0 p1 K0
  change |_ / number p K - _ / number p K - _| ≤ _
  generalize number p K = N at R N0 ⊢
  generalize (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (1 - 3 / 4 * (p * (1 - p))) * covL L f) = D at R ⊢
  generalize ∫ x, rd L (coin p) S K σ f x ∂μ K σ = A at R ⊢
  generalize ∫ x, rd L (coin p) S K 0 f x ∂μ K 0 = B at R ⊢
  have e : A / N - B / N - D = (A - B - N * D) / N := by field_simp
  rw [e, abs_div, abs_of_pos N0, div_le_iff₀ N0]
  exact R.trans (le_of_eq (mul_comm _ _))

/-- **The standard normal target.** The function of the version B is `-1/2` times the function of the version A. The hypotheses of
`random_versions` hold for this target. -/
theorem normal_target (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {a a' : E → ℝ}
    (ha : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a) (ha' : Pot (L0 : E → ℝ) S lam (src L0 (KDK 1) S) a') :
    (∃ m b M Γ γ : ℝ, Tame (L0 : E → ℝ) m b M Γ γ) ∧ a' = fun x => -(1 / 2) * a x := by
  refine ⟨⟨_, _, _, _, _, tame_L0⟩, ?_⟩
  have := pot_gauss hD S0 l0 ha ha'
  rwa [const_KDK.2, show (12 : ℝ) * -(1 / 24) = -(1 / 2) by norm_num] at this

end RTS.RandomVersions
