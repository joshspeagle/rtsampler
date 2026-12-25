import RTS.Bias.ShortTrajectories.ShortExpansions

/-!
# The Poisson equation for a short length (paper: `res:poisson`, `thm:clean-general`)

* `Sol L l S a`: `a` is continuous, grows at most exponentially, has mean zero and solves `a - P_S a = E_u [φ(z_S) - φ(z_0)]`.
* `balance`: with `w = a + φ` the equation says `E [w(z_0) V(x_S)] = E [w(z_0) V(x_0)]` for every test function `V`.
* `sol_norm`: `κ ‖a‖ ≤ 2 ‖φ‖` when the refreshed chain has the gap `κ`.
* `even_two`, `even_four`: the expansions of `E [w(z_0) g(z_S)]` for even functions, where the odd orders vanish.

The consequences for the pairing of `a` with a test function are in `GapSecond`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.GapFirst

open Sampler FlowMap BiasTame BiasSource BiasKernel BiasMain BiasPot BiasErgodic GapGrow GapSmall GapExp ShadowWord
open FlowOmega (lieN)
open ShadowDensity (fld)
open ShadowThm (scr Hess)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {l : List Sub} {S : ℝ}

/-! ### The correction as a function on `E × E` -/

/-- The correction `φ` for all velocities. -/
noncomputable def phE (L : E → ℝ) (l : List Sub) (p : E × E) : ℝ :=
  alpha l * ⟪p.2, Hess L p.1 p.2⟫ + beta l * ((cod E : ℝ)⁻¹ * (⟪scr L p.1, scr L p.1⟫ - ⟪scr L p.1, p.2⟫ * ⟪scr L p.1, p.2⟫))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem emb_flip (z : Phase E) : emb (Sampler.flip z) = ((emb z).1, -(emb z).2) := by simp [emb, Sampler.flip]

omit [MeasurableSpace E] [BorelSpace E] in
theorem phE_emb (z : Phase E) : phE L l (emb z) = ph L l z := by
  simp only [phE, ph, ShadowMain.phiW, emb, ShadowMain.perp_eq, real_inner_self_eq_norm_sq]; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem phE_even (p : E × E) : phE L l (p.1, -p.2) = phE L l p := by simp [phE]

omit [MeasurableSpace E] [BorelSpace E] in
theorem phi_even : Ev (ph L l) := fun z => by rw [← phE_emb, ← phE_emb, emb_flip, phE_even]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The correction has `n` derivatives with at most exponential growth when the potential has `n + 2`. -/
theorem phE_growth {n : ℕ} (hL : Gx (n + 2) L) : Gr n (phE L l) := by
  have s1 : Gx (n + 1) (scr L) := score_of hL
  have s0 : Gr n fun p : E × E => scr L p.1 := (s1.mono (Nat.le_succ n)).fst
  have e : Hess L = fun x => (-1 : ℝ) • fderiv ℝ (scr L) x := by
    funext x
    have : scr L = -gradient L := rfl
    rw [this, fderiv_neg, neg_smul, one_smul, neg_neg]; rfl
  have H : Gr n fun p : E × E => Hess L p.1 := by rw [e]; exact (s1.fder.smul_const (-1)).fst
  have a1 := ((Gr.snd (E := E) n).inner (H.app (Gr.snd n))).smul_const (alpha l)
  have a2 := (((s0.inner s0).sub ((s0.inner (Gr.snd n)).smul (s0.inner (Gr.snd n)))).smul_const (cod E : ℝ)⁻¹).smul_const (beta l)
  exact a1.add a2

/-! ### The Poisson equation in weak form -/

/-- The solution of the Poisson equation of the refreshed chain. -/
structure Sol (L : E → ℝ) (l : List Sub) (S : ℝ) (a : E → ℝ) : Prop where
  eg : Eg a
  eq : ∀ x, a x - ∫ y, a y ∂Pk L S x = src L l S x
  mean : ∫ x, a x ∂pos L = 0

variable [Nontrivial E]

omit [Nontrivial E] in
theorem ev_fst (V : E → ℝ) : Ev fun z : Phase E => V z.1 := fun _ => rfl

/-- **The Poisson equation in weak form.** The function `w = a + φ` satisfies `E [w(z_0) V(x_S)] = E [w(z_0) V(x_0)]`. -/
theorem balance (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {a : E → ℝ} (s : Sol L l S a) {V : E → ℝ} (hV : Eg V) :
    ∫ z, (a z.1 + ph L l z) * V (fl L S z).1 ∂rho L = ∫ z, (a z.1 + ph L l z) * V z.1 ∂rho L := by
  have ea := s.eg.fst
  have eV := hV.fst
  have ep := ex_phi h l
  have eaS := ea.comp_fl h S
  have eVS := eV.comp_fl h S
  have epS := ep.comp_fl h S
  have key : ∫ z, V z.1 * ((a z.1 - a (fl L S z).1) - (ph L l (fl L S z) - ph L l z)) ∂rho L = 0 := by
    rw [int_split h ((eV.mul ((ea.sub eaS).sub (epS.sub ep))).int h)]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have cx : Continuous fun u : Dir E => ((x, u) : Phase E) := by fun_prop
    have i1 : Integrable (fun u : Dir E => a (fl L S (x, u)).1) (unif E) := SphereMoments.integrable_dir (eaS.1.comp cx)
    have i2 : Integrable (fun u : Dir E => ph L l (fl L S (x, u)) - ph L l (x, u)) (unif E) := SphereMoments.integrable_dir ((epS.1.comp cx).sub (ep.1.comp cx))
    have e := s.eq x
    rw [int_Pk h S s.eg.1.measurable] at e
    change ∫ u : Dir E, V x * ((a x - a (fl L S (x, u)).1) - (ph L l (fl L S (x, u)) - ph L l (x, u))) ∂unif E = 0
    rw [integral_const_mul]
    have s1 : ∫ u : Dir E, ((a x - a (fl L S (x, u)).1) - (ph L l (fl L S (x, u)) - ph L l (x, u))) ∂unif E =
        ∫ u : Dir E, (a x - a (fl L S (x, u)).1) ∂unif E - ∫ u : Dir E, (ph L l (fl L S (x, u)) - ph L l (x, u)) ∂unif E :=
      integral_sub ((integrable_const _).sub i1) i2
    have s2 : ∫ u : Dir E, (a x - a (fl L S (x, u)).1) ∂unif E = a x - ∫ u : Dir E, a (fl L S (x, u)).1 ∂unif E := by
      rw [integral_sub (integrable_const _) i1, integral_const, probReal_univ, one_smul]
    rw [s1, s2, e]; unfold src; rw [sub_self, mul_zero]
  have r1 := rev_id h hD S ea eV (ev_fst a) (ev_fst V)
  have r2 := rev_id h hD S ep eV phi_even (ev_fst V)
  have j1 := (ea.mul eV).int h
  have j2 := (eaS.mul eV).int h
  have j3 := (epS.mul eV).int h
  have j4 := (ep.mul eV).int h
  have j5 := (ea.mul eVS).int h
  have j6 := (ep.mul eVS).int h
  have x1 : ∫ z, V z.1 * ((a z.1 - a (fl L S z).1) - (ph L l (fl L S z) - ph L l z)) ∂rho L =
      (∫ z, a z.1 * V z.1 ∂rho L - ∫ z, a (fl L S z).1 * V z.1 ∂rho L) - (∫ z, ph L l (fl L S z) * V z.1 ∂rho L - ∫ z, ph L l z * V z.1 ∂rho L) := by
    have y1 : ∫ z, (a z.1 * V z.1 - a (fl L S z).1 * V z.1) ∂rho L = ∫ z, a z.1 * V z.1 ∂rho L - ∫ z, a (fl L S z).1 * V z.1 ∂rho L := integral_sub j1 j2
    have y2 : ∫ z, (ph L l (fl L S z) * V z.1 - ph L l z * V z.1) ∂rho L = ∫ z, ph L l (fl L S z) * V z.1 ∂rho L - ∫ z, ph L l z * V z.1 ∂rho L :=
      integral_sub j3 j4
    have y3 : ∫ z, ((a z.1 * V z.1 - a (fl L S z).1 * V z.1) - (ph L l (fl L S z) * V z.1 - ph L l z * V z.1)) ∂rho L =
        ∫ z, (a z.1 * V z.1 - a (fl L S z).1 * V z.1) ∂rho L - ∫ z, (ph L l (fl L S z) * V z.1 - ph L l z * V z.1) ∂rho L := integral_sub (j1.sub j2) (j3.sub j4)
    rw [← y1, ← y2, ← y3]
    exact integral_congr_ae (.of_forall fun z => by ring)
  have x2 : ∫ z, (a z.1 + ph L l z) * V (fl L S z).1 ∂rho L = ∫ z, a z.1 * V (fl L S z).1 ∂rho L + ∫ z, ph L l z * V (fl L S z).1 ∂rho L := by
    rw [← integral_add j5 j6]; exact integral_congr_ae (.of_forall fun z => by ring)
  have x3 : ∫ z, (a z.1 + ph L l z) * V z.1 ∂rho L = ∫ z, a z.1 * V z.1 ∂rho L + ∫ z, ph L l z * V z.1 ∂rho L := by
    rw [← integral_add j1 j4]; exact integral_congr_ae (.of_forall fun z => by ring)
  rw [x1] at key
  rw [x2, x3, ← r1, ← r2]; linarith

/-- The norm in `L²(ρ₀)`. -/
noncomputable def nr (L : E → ℝ) (F : Phase E → ℝ) : ℝ := √(∫ z, F z ^ 2 ∂rho L)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem ex_const (c : ℝ) : Ex fun _ : Phase E => c := ⟨continuous_const, |c|, 0, abs_nonneg _, le_rfl, fun z => by simp⟩

theorem nr_fst {a : E → ℝ} (ha : Eg a) : nr L (fun z => a z.1) = √(∫ x, a x ^ 2 ∂pos L) := by
  unfold nr; rw [int_fst (g := fun x => a x ^ 2) (ha.1.pow 2).aestronglyMeasurable]

theorem nr_add (h : Tame L m b M Γ γ) {F G : Phase E → ℝ} (hF : Ex F) (hG : Ex G) : nr L (fun z => F z + G z) ≤ nr L F + nr L G := tri (hF.mem h) (hG.mem h)

theorem nr_pair (h : Tame L m b M Γ γ) {F G : Phase E → ℝ} (hF : Ex F) (hG : Ex G) : |∫ z, F z * G z ∂rho L| ≤ nr L F * nr L G := (cs (hF.mem h) (hG.mem h)).2

/-- `osc² = 2 E [a(z_0) (a(x_0) - a(x_S))]`. -/
theorem osc_pair (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {a : E → ℝ} (ha : Eg a) :
    osc L S a ^ 2 = 2 * (∫ z, a z.1 * a z.1 ∂rho L - ∫ z, a z.1 * a (fl L S z).1 ∂rho L) := by
  rw [osc_sq h hD S (ha.mem h), ← int_fst (g := fun x => a x ^ 2) (ha.1.pow 2).aestronglyMeasurable]
  simp only [sq]

/-- **The bound for the solution.** `osc(a) ≤ 2 ‖φ‖`, hence `κ ‖a‖ ≤ 2 ‖φ‖`. -/
theorem sol_norm (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {a : E → ℝ} (s : Sol L l S a) {κ : ℝ} (g : Gp L S κ) :
    κ * nr L (fun z => a z.1) ≤ 2 * nr L (ph L l) := by
  have ea := s.eg.fst
  have ep := ex_phi h l
  have eaS := ea.comp_fl h S
  have b := balance h hD s s.eg
  have x2 : ∫ z, (a z.1 + ph L l z) * a (fl L S z).1 ∂rho L = ∫ z, a z.1 * a (fl L S z).1 ∂rho L + ∫ z, ph L l z * a (fl L S z).1 ∂rho L := by
    rw [← integral_add ((ea.mul eaS).int h) ((ep.mul eaS).int h)]; exact integral_congr_ae (.of_forall fun z => by ring)
  have x3 : ∫ z, (a z.1 + ph L l z) * a z.1 ∂rho L = ∫ z, a z.1 * a z.1 ∂rho L + ∫ z, ph L l z * a z.1 ∂rho L := by
    rw [← integral_add ((ea.mul ea).int h) ((ep.mul ea).int h)]; exact integral_congr_ae (.of_forall fun z => by ring)
  have x4 : ∫ z, ph L l z * (a (fl L S z).1 - a z.1) ∂rho L = ∫ z, ph L l z * a (fl L S z).1 ∂rho L - ∫ z, ph L l z * a z.1 ∂rho L := by
    rw [← integral_sub ((ep.mul eaS).int h) ((ep.mul ea).int h)]; exact integral_congr_ae (.of_forall fun z => by ring)
  have o := osc_pair (S := S) h hD s.eg
  have c := nr_pair h ep (eaS.sub ea)
  have e : nr L (fun z => a (fl L S z).1 - a z.1) = osc L S a := rfl
  rw [e] at c
  have o0 := osc_nonneg (L := L) S a
  have p0 : 0 ≤ nr L (ph L l) := sqrt_nonneg _
  have q : osc L S a ^ 2 ≤ 2 * nr L (ph L l) * osc L S a := by
    have := (abs_le.mp c).2
    rw [o]; nlinarith
  have q' : osc L S a ≤ 2 * nr L (ph L l) := by
    rcases o0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  have g' := g a (s.eg.mem h) s.mean
  rw [← nr_fst s.eg] at g'
  exact g'.trans q'

/-! ### The expansions for even functions -/

/-- `X^k g` as a function on the phase space. -/
noncomputable def Xk (L : E → ℝ) (g : E × E → ℝ) (k : ℕ) (z : Phase E) : ℝ := lieN (fld (scr L)) g k (emb z)

theorem odd_term (h : Tame L m b M Γ γ) {n : ℕ} (hn : n ≤ 5) {g : E × E → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) (eg : ∀ p : E × E, g (p.1, -p.2) = g p)
    (hk : ∀ k ≤ n + 1, Gr 0 (lieN (fld (scr L)) g k)) {w : Phase E → ℝ} (hw : Ex w) (ew : Ev w) {k : ℕ} (hk' : k ≤ n + 1) (ho : Odd k) :
    ∫ z, w z * lieN (fld (scr L)) g k (emb z) ∂rho L = 0 := by
  have hF : ContDiff ℝ n (fld (scr L)) := (h.contScr.const_smul _).of_le (by exact_mod_cast hn)
  refine odd_zero h (hw.mul (ex_of (hk k hk'))).1 fun z => ?_
  rw [ew z, emb_flip, lie_parity hF hg eg k hk', ho.neg_one_pow]; ring

/-- `E [w(z_0) g(z_S)] = E [w g] + S²/2 E [w X²g] + O(S⁴) ‖w‖` for even functions. -/
theorem even_two (h : Tame L m b M Γ γ) {g : E × E → ℝ} (hg : ContDiff ℝ (4 : ℕ) g) (eg : ∀ p : E × E, g (p.1, -p.2) = g p)
    (hk : ∀ k ≤ 4, Gr 0 (lieN (fld (scr L)) g k)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 ≤ S → S ≤ 1 → ∀ w : Phase E → ℝ, Ex w → Ev w →
      |∫ z, w z * g (emb (fl L S z)) ∂rho L - ∫ z, w z * g (emb z) ∂rho L - S ^ 2 / 2 * ∫ z, w z * Xk L g 2 z ∂rho L| ≤ C * S ^ 4 * nr L w := by
  obtain ⟨C, C0, H⟩ := wexp h (n := 3) (by norm_num) hg hk
  refine ⟨C, C0, fun S S0 S1 w hw ew => ?_⟩
  have := H S S0 S1 w hw
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  rw [odd_term h (n := 3) (by norm_num) hg eg hk hw ew (k := 1) (by norm_num) odd_one, odd_term h (n := 3) (by norm_num) hg eg hk hw ew (k := 3) (by norm_num) (by decide)] at this
  refine (le_of_eq (congrArg _ ?_)).trans this
  simp [Nat.factorial, lieN, Xk]; ring

/-- `E [w(z_0) g(z_S)] = E [w g] + S²/2 E [w X²g] + S⁴/24 E [w X⁴g] + O(S⁶) ‖w‖` for even functions. -/
theorem even_four (h : Tame L m b M Γ γ) {g : E × E → ℝ} (hg : ContDiff ℝ (6 : ℕ) g) (eg : ∀ p : E × E, g (p.1, -p.2) = g p)
    (hk : ∀ k ≤ 6, Gr 0 (lieN (fld (scr L)) g k)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 ≤ S → S ≤ 1 → ∀ w : Phase E → ℝ, Ex w → Ev w →
      |∫ z, w z * g (emb (fl L S z)) ∂rho L - ∫ z, w z * g (emb z) ∂rho L - S ^ 2 / 2 * ∫ z, w z * Xk L g 2 z ∂rho L -
        S ^ 4 / 24 * ∫ z, w z * Xk L g 4 z ∂rho L| ≤ C * S ^ 6 * nr L w := by
  obtain ⟨C, C0, H⟩ := wexp h (n := 5) le_rfl hg hk
  refine ⟨C, C0, fun S S0 S1 w hw ew => ?_⟩
  have := H S S0 S1 w hw
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  rw [odd_term h (n := 5) le_rfl hg eg hk hw ew (k := 1) (by norm_num) odd_one, odd_term h (n := 5) le_rfl hg eg hk hw ew (k := 3) (by norm_num) (by decide),
    odd_term h (n := 5) le_rfl hg eg hk hw ew (k := 5) (by norm_num) (by decide)] at this
  refine (le_of_eq (congrArg _ ?_)).trans this
  simp [Nat.factorial, lieN, Xk]; ring

end RTS.GapFirst
