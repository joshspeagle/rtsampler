import RTS.Bias.Shadow.PalindromicBrackets
import RTS.Bias.Shadow.ShadowStatements
import RTS.Directional.DirectionalLimit.InvarianceCriterion

/-!
# The modified field of the ray tracer (paper: `prop:palindromic`, `lem:splitting`)

On `E × E` the drift generator is `opA g (x, u) = u · ∇_x g` and the kick generator is `opB g (x, u) = c (P_u s) · ∇_u g`.
`modified_field` identifies the `h²` term `X₂ = α₂ [A, [A, B]] + β₂ [B, [B, A]]` of the modified field of a palindromic
composition through its local error relative to the flow of `A + B`, for functions of class `C³`. `div_X2` shows that the
divergence of `X₂` with the weight `ρ₀` is the derivative of `φ = α₂ uᵀHu + β₂ c |P_u s|²` along the flow.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open RTS.ShadowWord RTS.ShadowDensity RTS.ShadowMain RTS.ShadowThm RTS.BracketSplit RTS.Sampler RTS.FlowSteps RTS.AvgKick
open RTS.FlowMap (flow emb isRay_flow continuous_flow flow_zero)

namespace RTS.BracketSplitRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The drift generator `u · ∇_x`. -/
noncomputable def opA (g : E × E → ℝ) (p : E × E) : ℝ := fderiv ℝ g p (p.2, 0)

/-- The kick generator `c (P_u s) · ∇_u` with `c = 1/(D-1)`. -/
noncomputable def opB (s : E → E) (g : E × E → ℝ) (p : E × E) : ℝ :=
  fderiv ℝ g p (0, (cod E : ℝ)⁻¹ • (s p.1 - ⟪p.2, s p.1⟫ • p.2))

/-- The commutator of two operators. -/
def br (S T : (E × E → ℝ) → E × E → ℝ) (g : E × E → ℝ) (p : E × E) : ℝ := S (T g) p - T (S g) p

/-- Iterated derivatives. The head of the word is the derivative that is taken last. -/
noncomputable def it (s : E → E) (f : E × E → ℝ) : List Bool → E × E → ℝ
  | [] => f
  | true :: w => opA (it s f w)
  | false :: w => opB s (it s f w)

theorem cd_opA {n : ℕ} {g : E × E → ℝ} (hg : ContDiff ℝ (n + 1) g) : ContDiff ℝ n (opA g) :=
  (hg.fderiv_right le_rfl).clm_apply (contDiff_snd.prodMk contDiff_const)

theorem cd_opB {n : ℕ} {s : E → E} (hs : ContDiff ℝ n s) {g : E × E → ℝ} (hg : ContDiff ℝ (n + 1) g) :
    ContDiff ℝ n (opB s g) := by
  have h1 : ContDiff ℝ n fun p : E × E => s p.1 := hs.comp contDiff_fst
  exact (hg.fderiv_right le_rfl).clm_apply (contDiff_const.prodMk
    (contDiff_const.smul (h1.sub ((contDiff_snd.inner ℝ h1).smul contDiff_snd))))

theorem cd_it {s : E → E} (hs : ContDiff ℝ 2 s) {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) :
    ∀ (w : List Bool) (n : ℕ), w.length + n ≤ 3 → ContDiff ℝ n (it s f w) := by
  intro w
  induction w with
  | nil => exact fun n hn => hf.of_le (by simp only [List.length_nil, zero_add] at hn; exact_mod_cast hn)
  | cons a w ih =>
    intro n hn
    rw [List.length_cons] at hn
    have h1 : ContDiff ℝ (n + 1 : ℕ) (it s f w) := ih (n + 1) (by omega)
    push_cast at h1
    cases a with
    | true => exact cd_opA h1
    | false => exact cd_opB (hs.of_le (by exact_mod_cast (by omega : n ≤ 2))) h1

theorem d_it {s : E → E} (hs : ContDiff ℝ 2 s) {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) {w : List Bool}
    (hw : w.length < 3) : ContDiff ℝ 1 (it s f w) := by exact_mod_cast cd_it hs hf w 1 (by omega)

/-! ### Derivatives along the drift, the kick and the flow -/

theorem along_A {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => g (x + t • v, v)) (opA g (x + t • v, v)) t :=
  ((hg.differentiable one_ne_zero) (x + t • v, v)).hasFDerivAt.comp_hasDerivAt t
    ((line x v t).prodMk (hasDerivAt_const t v))

section flows
variable [FiniteDimensional ℝ E] {L : E → ℝ} {s : E → E}

theorem along_B {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) (x : E) (u : Dir E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => g (x, (KK (t • fld s x) u : E))) (opB s g (x, (KK (t • fld s x) u : E))) t := by
  refine (((hg.differentiable one_ne_zero) (x, (KK (t • fld s x) u : E))).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (kick_arc s x u t))).congr_deriv ?_
  rw [opB, real_inner_comm]

theorem along_flow (hF : LocallyLipschitz (fld s)) {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => g (emb (flow (fld s) t z)))
      (opA g (emb (flow (fld s) t z)) + opB s g (emb (flow (fld s) t z))) t := by
  obtain ⟨h1, h2⟩ := isRay_flow hF z t
  refine (((hg.differentiable one_ne_zero) (emb (flow (fld s) t z))).hasFDerivAt.comp_hasDerivAt t
    (h1.prodMk h2)).congr_deriv ?_
  rw [opA, opB, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  congr 2
  simp only [FlowMap.tang, fld, emb, inner_smul_right, smul_sub, smul_smul]

theorem lip_fld (hs : ContDiff ℝ 2 s) : LocallyLipschitz (fld s) :=
  ((hs.of_le one_le_two).const_smul (cod E : ℝ)⁻¹).locallyLipschitz

theorem go_eq (P : Pair (Phase E)) (h : ℝ) (l : List Sub) (z : Phase E) : go P.A P.B h l z = P.run h l z := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih => cases m <;> exact ih _

theorem tower (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) :
    Tower (pr h hc).A (pr h hc).B fun w z => it s f w (emb z) where
  contA := (pr h hc).contA
  contB := (pr h hc).contB
  A0 := (pr h hc).A0
  B0 := (pr h hc).B0
  cont w hw := (cd_it h.cd hf w 0 (by omega)).continuous.comp FlowMap.isometry_emb.continuous
  dA w hw z t := along_A (d_it h.cd hf hw) z.1 z.2 t
  dB w hw z t := along_B (d_it h.cd hf hw) z.1 z.2 t

theorem sumFlow (h : Tgt L s) {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) :
    SumFlow (flow (fld s)) fun w z => it s f w (emb z) where
  cont := continuous_flow (lip_fld h.cd)
  zero := flow_zero (lip_fld h.cd)
  deriv w hw z t := along_flow (lip_fld h.cd) (d_it h.cd hf hw) z t

end flows

/-! ### The double commutators -/

theorem opA_sub {g k : E × E → ℝ} (hg : ContDiff ℝ 1 g) (hk : ContDiff ℝ 1 k) (p : E × E) :
    opA (fun p => g p - k p) p = opA g p - opA k p := by
  have := ((hg.differentiable one_ne_zero) p).hasFDerivAt.fun_sub ((hk.differentiable one_ne_zero) p).hasFDerivAt
  rw [opA, this.fderiv]; rfl

theorem opB_sub {s : E → E} {g k : E × E → ℝ} (hg : ContDiff ℝ 1 g) (hk : ContDiff ℝ 1 k) (p : E × E) :
    opB s (fun p => g p - k p) p = opB s g p - opB s k p := by
  have := ((hg.differentiable one_ne_zero) p).hasFDerivAt.fun_sub ((hk.differentiable one_ne_zero) p).hasFDerivAt
  rw [opB, this.fderiv]; rfl

variable {s : E → E} {f : E × E → ℝ}

theorem br_A (hs : ContDiff ℝ 2 s) (hf : ContDiff ℝ 3 f) (p : E × E) : br opA (br opA (opB s)) f p =
    it s f [true, true, false] p - 2 * it s f [true, false, true] p + it s f [false, true, true] p := by
  have h1 : ContDiff ℝ 1 (opA (opB s f)) := d_it hs hf (w := [true, false]) (by simp)
  have h2 : ContDiff ℝ 1 (opB s (opA f)) := d_it hs hf (w := [false, true]) (by simp)
  have := opA_sub h1 h2 p
  change opA (fun p => opA (opB s f) p - opB s (opA f) p) p - (opA (opB s (opA f)) p - opB s (opA (opA f)) p) = _
  rw [this]
  simp only [it]; ring

theorem br_B (hs : ContDiff ℝ 2 s) (hf : ContDiff ℝ 3 f) (p : E × E) : br (opB s) (br (opB s) opA) f p =
    it s f [false, false, true] p - 2 * it s f [false, true, false] p + it s f [true, false, false] p := by
  have h1 : ContDiff ℝ 1 (opA (opB s f)) := d_it hs hf (w := [true, false]) (by simp)
  have h2 : ContDiff ℝ 1 (opB s (opA f)) := d_it hs hf (w := [false, true]) (by simp)
  have := opB_sub (s := s) h2 h1 p
  change opB s (fun p => opB s (opA f) p - opA (opB s f) p) p - (opB s (opA (opB s f)) p - opA (opB s (opB s f)) p) = _
  rw [this]
  simp only [it]; ring

/-- The `h²` term of the modified field, `X₂ = α [A, [A, B]] + β [B, [B, A]]`. -/
noncomputable def X2 (s : E → E) (α β : ℝ) (f : E × E → ℝ) (p : E × E) : ℝ :=
  α * br opA (br opA (opB s)) f p + β * br (opB s) (br (opB s) opA) f p

/-- `prop:palindromic`, the modified field: let `L ∈ C³` and `D ≥ 2`. For a palindromic composition of drifts and exact kicks
with arcs of sum `1`, the step `Φ_h` and the flow `φ_h` of the ray tracer satisfy
`f(Φ_h z) - f(φ_h z) = h³ X₂ f(z) + o(h³)` for every `f ∈ C³`, where `X₂ = α₂ [A, [A, B]] + β₂ [B, [B, A]]`. -/
theorem modified_field [FiniteDimensional ℝ E] {L : E → ℝ} (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E)
    {l : List Sub} (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1) (hf : ContDiff ℝ 3 f) (z : Phase E) :
    Tendsto (fun h : ℝ => (f (emb (st (fld (scr L)) (l.map (scale h)) z)) - f (emb (flow (fld (scr L)) h z))) / h ^ 3)
      (𝓝[≠] 0) (𝓝 (X2 (scr L) (alpha l) (beta l) f (emb z))) := by
  have h : Tgt L (scr L) := Tgt.of_contDiff hL
  have hc := cod_ne hD
  obtain ⟨ε, t, e⟩ := local_error (tower h hc hf) (sumFlow h hf) hl ((path_sums l).1.trans hd)
    ((path_sums l).2.trans hk) z
  have h1 := (tendsto_const_nhds (x := X2 (scr L) (alpha l) (beta l) f (emb z))).add t
  rw [add_zero] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have h0 : η ^ 3 ≠ 0 := pow_ne_zero 3 hη
  have h2 := e η
  rw [go_eq, (run_eq h hc η l z).1] at h2
  rw [eq_div_iff h0, X2, br_A h.cd hf, br_B h.cd hf, mul_comm]
  exact h2.symm

/-! ### The functions `𝔮 = u·s`, `A𝔮`, `B𝔮` -/

section functions

/-- `𝔮 = u · s`. -/
noncomputable def Q (s : E → E) (p : E × E) : ℝ := q0 s p.1 p.2
/-- `A𝔮`. -/
noncomputable def QA (s : E → E) (p : E × E) : ℝ := q1 s p.1 p.2
/-- `B𝔮`. -/
noncomputable def QB (s : E → E) (p : E × E) : ℝ := q2 s p.1 p.2

theorem cd_Q (hs : ContDiff ℝ 2 s) : ContDiff ℝ 1 (Q s) :=
  ((hs.of_le one_le_two).comp contDiff_fst).inner ℝ contDiff_snd

theorem cd_QA (hs : ContDiff ℝ 2 s) : ContDiff ℝ 1 (QA s) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ s) := hs.fderiv_right (by norm_num)
  exact ((h1.comp contDiff_fst).clm_apply contDiff_snd).inner ℝ contDiff_snd

theorem cd_QB (hs : ContDiff ℝ 2 s) : ContDiff ℝ 1 (QB s) := by
  have h1 : ContDiff ℝ 1 fun p : E × E => s p.1 := (hs.of_le one_le_two).comp contDiff_fst
  exact contDiff_const.mul ((h1.norm_sq ℝ).sub ((h1.inner ℝ contDiff_snd).pow 2))

theorem opA_of {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) {x v : E} {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => g (x + t • v, v)) d 0) : opA g (x, v) = d := by
  have := (along_A hg x v 0).unique h
  rwa [zero_smul, add_zero] at this

theorem opB_of {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) {x v : E} {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => g (x, v + t • ((cod E : ℝ)⁻¹ • (s x - ⟪v, s x⟫ • v)))) d 0) : opB s g (x, v) = d := by
  set w := (cod E : ℝ)⁻¹ • (s x - ⟪v, s x⟫ • v) with hw
  have h1 := ((hg.differentiable one_ne_zero) (x, v + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) x).prodMk (line v w 0))
  have := h1.unique h
  rwa [zero_smul, add_zero] at this

theorem A_Q (hs : ContDiff ℝ 2 s) : opA (Q s) = QA s := by
  funext ⟨x, v⟩
  have := A_q0 hs x v 0
  rw [zero_smul, add_zero] at this
  exact opA_of (cd_Q hs) this

theorem A_QA (hs : ContDiff ℝ 2 s) : opA (QA s) = fun p => q11 s p.1 p.2 := by
  funext ⟨x, v⟩
  have := A_q1 hs x v 0
  rw [zero_smul, add_zero] at this
  exact opA_of (cd_QA hs) this

theorem B_Q (hs : ContDiff ℝ 2 s) : opB s (Q s) = QB s := by
  funext ⟨x, v⟩
  refine opB_of (cd_Q hs) (((hasDerivAt_const (0 : ℝ) (s x)).inner ℝ (line v _ 0)).congr_deriv ?_)
  rw [QB, q2, inner_zero_left, add_zero, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm]
  ring

theorem B_QA (hs : ContDiff ℝ 2 s) (hS : ∀ x v w, ⟪fderiv ℝ s x v, w⟫ = ⟪v, fderiv ℝ s x w⟫) :
    opB s (QA s) = fun p => q12 s p.1 p.2 := by
  funext ⟨x, v⟩
  have h1 := line v ((cod E : ℝ)⁻¹ • (s x - ⟪v, s x⟫ • v)) 0
  refine opB_of (cd_QA hs) ((((fderiv ℝ s x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).inner ℝ h1).congr_deriv ?_)
  simp only [Function.comp_apply, zero_smul, add_zero]
  rw [hS x _ v, real_inner_comm _ (fderiv ℝ s x v), real_inner_smul_left, inner_sub_left, real_inner_smul_left, q12,
    real_inner_comm (s x) v, real_inner_comm (fderiv ℝ s x v) (s x), real_inner_comm (fderiv ℝ s x v) v]
  ring

end functions

section functions2
variable [FiniteDimensional ℝ E]

theorem A_QB (hs : ContDiff ℝ 2 s) : opA (QB s) = fun p => q12 s p.1 p.2 := by
  funext ⟨x, v⟩
  have := A_q2 hs x v 0
  rw [zero_smul, add_zero] at this
  exact opA_of (cd_QB hs) this

theorem B_QB (hs : ContDiff ℝ 2 s) : opB s (QB s) = fun p => q22 s p.1 p.2 := by
  funext ⟨x, v⟩
  have h1 := (hasDerivAt_const (0 : ℝ) (s x)).inner ℝ (line v ((cod E : ℝ)⁻¹ • (s x - ⟪v, s x⟫ • v)) 0)
  refine opB_of (cd_QB hs) ((((h1.fun_pow 2).const_sub (‖s x‖ ^ 2)).const_mul (cod E : ℝ)⁻¹).congr_deriv ?_)
  rw [zero_smul, add_zero, inner_zero_left, add_zero, inner_smul_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, q22, real_inner_comm (s x) v]
  push_cast; ring

end functions2

/-! ### The adjoint operators and integration by parts -/

/-- The derivative along the drift (`true`) or the kick (`false`). -/
noncomputable def op (s : E → E) : Bool → (E × E → ℝ) → E × E → ℝ
  | true => opA
  | false => opB s

/-- `∫ op a g · k dρ₀ = -∫ g · ad a k dρ₀`. -/
noncomputable def ad (s : E → E) : Bool → (E × E → ℝ) → E × E → ℝ
  | true => fun k p => opA k p + Q s p * k p
  | false => fun k p => opB s k p - Q s p * k p

theorem it_cons (a : Bool) (w : List Bool) : it s f (a :: w) = op s a (it s f w) := by cases a <;> rfl

theorem op_mul (a : Bool) {g k : E × E → ℝ} (hg : ContDiff ℝ 1 g) (hk : ContDiff ℝ 1 k) (p : E × E) :
    op s a (fun p => g p * k p) p = op s a g p * k p + g p * op s a k p := by
  have e : ∀ w, fderiv ℝ (fun p => g p * k p) p w = g p * fderiv ℝ k p w + k p * fderiv ℝ g p w := fun w => by
    have h : fderiv ℝ (fun p => g p * k p) p = _ :=
      (((hg.differentiable one_ne_zero) p).hasFDerivAt.mul ((hk.differentiable one_ne_zero) p).hasFDerivAt).fderiv
    rw [h]; rfl
  cases a <;> simp only [op, opA, opB, e] <;> ring

theorem ad_neg (a : Bool) (k : E × E → ℝ) : (ad s a fun p => -k p) = fun p => -ad s a k p := by
  funext p
  have e : ∀ w, fderiv ℝ (fun p => -k p) p w = -fderiv ℝ k p w := fun w => by rw [fderiv_fun_neg]; rfl
  cases a <;> simp only [ad, opA, opB, e] <;> ring

theorem ad_one (a : Bool) : (ad s a fun _ => 1) = fun p => cond a (Q s p) (-Q s p) := by
  funext p
  cases a <;> simp [ad, opA, opB]

theorem support_op (a : Bool) (g : E × E → ℝ) (p : E × E) (hp : p ∉ tsupport g) : op s a g p = 0 := by
  cases a <;> simp only [op, opA, opB, fderiv_of_notMem_tsupport ℝ hp] <;> rfl

theorem cpt_op (a : Bool) {g : E × E → ℝ} (cg : HasCompactSupport g) : HasCompactSupport (op s a g) :=
  HasCompactSupport.intro cg.isCompact fun p hp => support_op a g p hp

theorem cont_op (hs : ContDiff ℝ 2 s) (a : Bool) {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (op s a g) := by
  have h1 : ContDiff ℝ ((0 : ℕ) + 1) g := by simpa using hg
  cases a with
  | true => exact (cd_opA h1).continuous
  | false => exact (cd_opB (n := 0) (hs.of_le (by simp)) h1).continuous

theorem cont_ad (hs : ContDiff ℝ 2 s) (a : Bool) {k : E × E → ℝ} (hk : ContDiff ℝ 1 k) : Continuous (ad s a k) := by
  have h1 := cont_op hs a hk
  have h2 := (cd_Q hs).continuous.mul hk.continuous
  cases a with
  | true => exact h1.add h2
  | false => exact h1.sub h2

/-! ### Integrals against `ρ₀` -/

section integrals
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : E → ℝ}

/-- A continuous function on the phase space that vanishes outside the support of a compactly supported `g` is integrable. -/
theorem int_rho (hL : Continuous L) {F : E × E → ℝ} (cF : Continuous F) {g : E × E → ℝ} (cg : HasCompactSupport g)
    (hF : ∀ p, p ∉ tsupport g → F p = 0) : Integrable (fun z : Phase E => F (emb z)) (rho L) := by
  have h : Measurable fun x => ENNReal.ofReal (exp (-L x)) := by fun_prop
  have h' : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) := h.comp measurable_fst
  rw [rho, prod_withDensity_left h, integrable_withDensity_iff_integrable_smul' h'
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : Continuous fun z : Phase E => exp (-L z.1) * F (emb z) :=
    (by fun_prop : Continuous fun z : Phase E => exp (-L z.1)).mul (cF.comp FlowMap.isometry_emb.continuous)
  refine (h1.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (AnisoInvariance.closed_up.isCompact_preimage cg.isCompact) fun z hz => ?_)).congr (.of_forall fun z => ?_)
  · have h0 : F (emb z) = 0 := hF _ hz
    rw [h0, mul_zero]
  · simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

theorem fderiv_L (h : Tgt L s) (x w : E) : fderiv ℝ L x w = -⟪s x, w⟫ := by
  rw [(h.grad x).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply, inner_neg_left]

/-- `div_{ρ₀} B = -𝔮` in weak form. -/
theorem ibp_B (h : Tgt L s) (hL : ContDiff ℝ 1 L) (hD : 2 ≤ Module.finrank ℝ E) {g : E × E → ℝ} (hg : ContDiff ℝ 1 g)
    (cg : HasCompactSupport g) : ∫ z : Phase E, opB s g (emb z) ∂rho L = ∫ z : Phase E, g (emb z) * Q s (emb z) ∂rho L := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have i1 : Integrable (fun z : Phase E => opB s g (emb z)) (rho L) :=
    int_rho hL.continuous (cont_op h.cd false hg) cg (support_op false g)
  have i2 : Integrable (fun z : Phase E => g (emb z) * Q s (emb z)) (rho L) :=
    int_rho hL.continuous (hg.continuous.mul (cd_Q h.cd).continuous) cg fun p hp => by
      change g p * Q s p = 0
      rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  rw [rho] at i1 i2 ⊢
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 := AnisoInvariance.integral_turn (s x) hg x
  have e1 : ∀ u : Dir E, opB s g (emb (x, u)) = (cod E : ℝ)⁻¹ * fderiv ℝ g (x, (u : E)) (0, AnisoKick.proj (u : E) (s x)) :=
    fun u => by
      rw [opB, show ((0 : E), (cod E : ℝ)⁻¹ • (s (emb (x, u)).1 - ⟪(emb (x, u)).2, s (emb (x, u)).1⟫ • (emb (x, u)).2)) =
        (cod E : ℝ)⁻¹ • ((0 : E), AnisoKick.proj (u : E) (s x)) by simp [emb, AnisoKick.proj], map_smul, smul_eq_mul]
      rfl
  have e2 : ∀ u : Dir E, g (emb (x, u)) * Q s (emb (x, u)) = ⟪(u : E), s x⟫ * g (x, (u : E)) := fun u => by
    rw [real_inner_comm]; exact mul_comm _ _
  simp only [e1, e2]
  rw [integral_const_mul, h1, ← mul_assoc]
  have : (cod E : ℝ)⁻¹ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (cod_ne hD)
  rw [this, one_mul]

/-- `div_{ρ₀} A = 𝔮` in weak form. -/
theorem ibp_A (h : Tgt L s) (hL : ContDiff ℝ 1 L) (hD : 2 ≤ Module.finrank ℝ E) {g : E × E → ℝ} (hg : ContDiff ℝ 1 g)
    (cg : HasCompactSupport g) : ∫ z : Phase E, opA g (emb z) ∂rho L = -∫ z : Phase E, g (emb z) * Q s (emb z) ∂rho L := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have i1 : Integrable (fun z : Phase E => opB s g (emb z)) (rho L) :=
    int_rho hL.continuous (cont_op h.cd false hg) cg (support_op false g)
  have i2 : Integrable (fun z : Phase E => opA g (emb z)) (rho L) :=
    int_rho hL.continuous (cont_op h.cd true hg) cg (support_op (s := s) true g)
  have h1 := (AnisoInvariance.integral_transport (cod E : ℝ)⁻¹ hL (fderiv_L h) hg cg (β := 1)
    (inv_mul_cancel₀ (cod_ne hD)).symm).2
  have h2 : ∫ z : Phase E, (opA g (emb z) + opB s g (emb z)) ∂rho L = 0 := by
    rw [AnisoInvariance.integral_rho hL.continuous.measurable, ← h1]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [one_mul, opA, opB, show ((0 : E), (cod E : ℝ)⁻¹ • (s (emb z).1 - ⟪(emb z).2, s (emb z).1⟫ • (emb z).2)) =
      (cod E : ℝ)⁻¹ • ((0 : E), AnisoKick.proj (z.2 : E) (s z.1)) by simp [emb, AnisoKick.proj], map_smul, smul_eq_mul]
    rfl
  rw [integral_add i2 i1, ibp_B h hL hD hg cg] at h2
  linarith

/-- Integration by parts for both generators. -/
theorem ibp (h : Tgt L s) (hL : ContDiff ℝ 1 L) (hD : 2 ≤ Module.finrank ℝ E) (a : Bool) {g k : E × E → ℝ}
    (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) (hk : ContDiff ℝ 1 k) :
    ∫ z : Phase E, op s a g (emb z) * k (emb z) ∂rho L = -∫ z : Phase E, g (emb z) * ad s a k (emb z) ∂rho L := by
  have cgk : HasCompactSupport fun p => g p * k p := cg.mul_right (f' := k)
  have v : ∀ p, p ∉ tsupport g → g p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have i1 : Integrable (fun z : Phase E => op s a g (emb z) * k (emb z)) (rho L) :=
    int_rho hL.continuous ((cont_op h.cd a hg).mul hk.continuous) cg fun p hp => by
      change op s a g p * k p = 0
      rw [support_op a g p hp, zero_mul]
  have i2 : Integrable (fun z : Phase E => g (emb z) * op s a k (emb z)) (rho L) :=
    int_rho hL.continuous (hg.continuous.mul (cont_op h.cd a hk)) cg fun p hp => by
      change g p * op s a k p = 0
      rw [v p hp, zero_mul]
  have i3 : Integrable (fun z : Phase E => g (emb z) * k (emb z) * Q s (emb z)) (rho L) :=
    int_rho hL.continuous ((hg.continuous.mul hk.continuous).mul (cd_Q h.cd).continuous) cg fun p hp => by
      change g p * k p * Q s p = 0
      rw [v p hp, zero_mul, zero_mul]
  have h1 : ∫ z : Phase E, op s a (fun p => g p * k p) (emb z) ∂rho L =
      cond a (-1) 1 * ∫ z : Phase E, g (emb z) * k (emb z) * Q s (emb z) ∂rho L := by
    cases a with
    | true => rw [cond_true, neg_one_mul]; exact ibp_A h hL hD (hg.mul hk) cgk
    | false => rw [cond_false, one_mul]; exact ibp_B h hL hD (hg.mul hk) cgk
  simp only [op_mul a hg hk] at h1
  rw [integral_add i1 i2] at h1
  have h2 : ∫ z : Phase E, g (emb z) * ad s a k (emb z) ∂rho L = ∫ z : Phase E, g (emb z) * op s a k (emb z) ∂rho L +
      cond a 1 (-1) * ∫ z : Phase E, g (emb z) * k (emb z) * Q s (emb z) ∂rho L := by
    rw [← integral_const_mul, ← integral_add i2 (i3.const_mul _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    cases a <;> simp only [ad, op, cond_true, cond_false] <;> ring
  rw [h2]
  cases a <;> simp only [cond_true, cond_false] at h1 ⊢ <;> linarith

/-- Three integrations by parts. -/
theorem ibp3 (h : Tgt L s) (hL : ContDiff ℝ 1 L) (hD : 2 ≤ Module.finrank ℝ E) (hf : ContDiff ℝ 3 f)
    (cf : HasCompactSupport f) (a b c : Bool) {k1 k2 k3 : E × E → ℝ} (e1 : (ad s a fun _ => 1) = k1) (e2 : ad s b k1 = k2)
    (e3 : ad s c k2 = k3) (r1 : ContDiff ℝ 1 k1) (r2 : ContDiff ℝ 1 k2) :
    ∫ z : Phase E, it s f [a, b, c] (emb z) ∂rho L = -∫ z : Phase E, f (emb z) * k3 (emb z) ∂rho L := by
  have c0 : ContDiff ℝ 1 (it s f [c]) := d_it h.cd hf (by simp)
  have c1 : ContDiff ℝ 1 (it s f [b, c]) := d_it h.cd hf (by simp)
  have s0 : HasCompactSupport (it s f [c]) := by rw [it_cons]; exact cpt_op c cf
  have s1 : HasCompactSupport (it s f [b, c]) := by rw [it_cons]; exact cpt_op b s0
  have h1 := ibp h hL hD a c1 s1 (k := fun _ => 1) contDiff_const
  have h2 := ibp h hL hD b c0 s0 r1
  have h3 := ibp h hL hD c (hf.of_le (by norm_num)) cf r2
  simp only [mul_one] at h1
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [it_cons, h1, it_cons, h2, neg_neg, it_cons]
  exact h3

end integrals

/-! ### The divergence of the double commutators -/

theorem ad_Q (hs : ContDiff ℝ 2 s) : ad s true (Q s) = fun p => QA s p + Q s p ^ 2 := by
  funext p; simp only [ad, A_Q hs]; ring

theorem ad_Q' (hs : ContDiff ℝ 2 s) : ad s false (Q s) = fun p => QB s p - Q s p ^ 2 := by
  funext p; simp only [ad, B_Q hs]; ring

theorem op_comb (a : Bool) {g k : E × E → ℝ} (hg : ContDiff ℝ 1 g) (hk : ContDiff ℝ 1 k) (σ : ℝ) (p : E × E) :
    op s a (fun p => g p + σ * k p ^ 2) p = op s a g p + σ * (2 * k p * op s a k p) := by
  have h1 := ((hk.differentiable one_ne_zero) p).hasFDerivAt
  have e : ∀ w, fderiv ℝ (fun p => g p + σ * (k p * k p)) p w = fderiv ℝ g p w + σ * (2 * k p * fderiv ℝ k p w) := fun w => by
    have h : fderiv ℝ (fun p => g p + σ * (k p * k p)) p = _ :=
      (((hg.differentiable one_ne_zero) p).hasFDerivAt.add ((h1.mul h1).const_mul σ)).fderiv
    rw [h]
    change fderiv ℝ g p w + σ * (k p * fderiv ℝ k p w + k p * fderiv ℝ k p w) = _
    ring
  simp only [pow_two]
  cases a <;> simp only [op, opA, opB, e]

/-- The second step of the integrations by parts, `ad a (QA + Q²)`. -/
theorem ad_PA (hs : ContDiff ℝ 2 s) (a : Bool) : (ad s a fun p => QA s p + Q s p ^ 2) = fun p =>
    op s a (QA s) p + 2 * Q s p * op s a (Q s) p + cond a 1 (-1) * (Q s p * QA s p + Q s p ^ 3) := by
  funext p
  have := op_comb (s := s) a (cd_QA hs) (cd_Q hs) 1 p
  simp only [one_mul] at this
  cases a <;> simp only [op] at this <;> simp only [ad, this, op, cond_true, cond_false] <;> ring

theorem ad_PB (hs : ContDiff ℝ 2 s) (a : Bool) : (ad s a fun p => QB s p - Q s p ^ 2) = fun p =>
    op s a (QB s) p - 2 * Q s p * op s a (Q s) p + cond a 1 (-1) * (Q s p * QB s p - Q s p ^ 3) := by
  funext p
  have := op_comb (s := s) a (cd_QB hs) (cd_Q hs) (-1) p
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  cases a <;> simp only [op] at this <;> simp only [ad, this, op, cond_true, cond_false] <;> ring

theorem lin2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (r t : ℝ) : Integrable (fun z => r * a z + t * b z) μ ∧
      ∫ z, (r * a z + t * b z) ∂μ = r * ∫ z, a z ∂μ + t * ∫ z, b z ∂μ :=
  ⟨(ha.const_mul r).add (hb.const_mul t), by
    rw [integral_add (ha.const_mul r) (hb.const_mul t), integral_const_mul, integral_const_mul]⟩

section final
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : E → ℝ}

/-- `∫ X₂ f dρ₀ = -∫ f (-α (AA𝔮 + BA𝔮) + β (AB𝔮 + BB𝔮)) dρ₀`. -/
theorem weak_X2 (h : Tgt L s) (hL : ContDiff ℝ 1 L) (hD : 2 ≤ Module.finrank ℝ E) (α β : ℝ) (hf : ContDiff ℝ 3 f)
    (cf : HasCompactSupport f) : ∫ z : Phase E, X2 s α β f (emb z) ∂rho L = -∫ z : Phase E, f (emb z) *
      (-α * (opA (QA s) (emb z) + opB s (QA s) (emb z)) + β * (opA (QB s) (emb z) + opB s (QB s) (emb z))) ∂rho L := by
  have hs := h.cd
  have rQ := cd_Q hs
  have rA : ContDiff ℝ 1 fun p => QA s p + Q s p ^ 2 := (cd_QA hs).add (rQ.pow 2)
  have rB : ContDiff ℝ 1 fun p => QB s p - Q s p ^ 2 := (cd_QB hs).sub (rQ.pow 2)
  have o1 : (ad s true fun _ => 1) = Q s := ad_one true
  have o2 : (ad s false fun _ => 1) = fun p => -Q s p := ad_one false
  have n1 : ad s true (fun p => -Q s p) = fun p => -(QA s p + Q s p ^ 2) := by rw [ad_neg, ad_Q hs]
  have n2 : ad s false (fun p => -Q s p) = fun p => -(QB s p - Q s p ^ 2) := by rw [ad_neg, ad_Q' hs]
  have I1 := ibp3 h hL hD hf cf true true false o1 (ad_Q hs) (ad_PA hs false) rQ rA
  have I2 := ibp3 h hL hD hf cf true false true o1 (ad_Q' hs) (ad_PB hs true) rQ rB
  have I3 := ibp3 h hL hD hf cf false true true o2 n1 ((ad_neg true _).trans (by rw [ad_PA hs true])) rQ.neg rA.neg
  have I4 := ibp3 h hL hD hf cf false false true o2 n2 ((ad_neg true _).trans (by rw [ad_PB hs true])) rQ.neg rB.neg
  have I5 := ibp3 h hL hD hf cf false true false o2 n1 ((ad_neg false _).trans (by rw [ad_PA hs false])) rQ.neg rA.neg
  have I6 := ibp3 h hL hD hf cf true false false o1 (ad_Q' hs) (ad_PB hs false) rQ rB
  have ci : ∀ w : List Bool, w.length ≤ 3 → Continuous (it s f w) := fun w hw => (cd_it hs hf w 0 (by omega)).continuous
  have si : ∀ w : List Bool, ∀ p, p ∉ tsupport f → it s f w p = 0 := by
    intro w
    have : ∀ w : List Bool, tsupport (it s f w) ⊆ tsupport f := by
      intro w
      induction w with
      | nil => exact subset_rfl
      | cons a w ih =>
        have h1 : Function.support (op s a (it s f w)) ⊆ tsupport (it s f w) := fun p hp =>
          by_contra fun hn => hp (support_op a _ p hn)
        rw [it_cons]
        exact (closure_minimal h1 (isClosed_tsupport _)).trans ih
    exact fun p hp => image_eq_zero_of_notMem_tsupport fun hn => hp (this w hn)
  have ii : ∀ w : List Bool, w.length ≤ 3 → Integrable (fun z : Phase E => it s f w (emb z)) (rho L) := fun w hw =>
    int_rho hL.continuous (ci w hw) cf (si w)
  have jj : ∀ (a : Bool) (k : E × E → ℝ), ContDiff ℝ 1 k →
      Integrable (fun z : Phase E => f (emb z) * ad s a k (emb z)) (rho L) :=
    fun a k hk => int_rho hL.continuous (hf.continuous.mul (cont_ad hs a hk)) cf fun p hp => by
      change f p * _ = 0
      rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  have J1 := jj true _ rA
  have J2 := jj false _ rA
  have J3 := jj true _ rB
  have J4 := jj false _ rB
  rw [ad_PA hs] at J1 J2
  rw [ad_PB hs] at J3 J4
  have k1 := ii [true, true, false] (by simp)
  have k2 := ii [true, false, true] (by simp)
  have k3 := ii [false, true, true] (by simp)
  have k4 := ii [false, false, true] (by simp)
  have k5 := ii [false, true, false] (by simp)
  have k6 := ii [true, false, false] (by simp)
  have l1 := lin2 k1 k2 1 (-2)
  have l2 := lin2 l1.1 k3 1 1
  have l3 := lin2 k4 k5 1 (-2)
  have l4 := lin2 l3.1 k6 1 1
  have l5 := lin2 l2.1 l4.1 α β
  have m1 := lin2 J1 J2 α (-α - 2 * β)
  have m2 := lin2 J3 J4 (2 * α + β) (-β)
  have m3 := lin2 m1.1 m2.1 (-1) (-1)
  have eL : ∫ z : Phase E, X2 s α β f (emb z) ∂rho L = _ := (integral_congr_ae (.of_forall fun z => by
    simp only [X2, br_A hs hf, br_B hs hf]; ring)).trans l5.2
  have eR : ∫ z : Phase E, f (emb z) * (-α * (opA (QA s) (emb z) + opB s (QA s) (emb z)) +
      β * (opA (QB s) (emb z) + opB s (QB s) (emb z))) ∂rho L = _ := (integral_congr_ae (.of_forall fun z => by
    simp only [op, A_Q hs, B_Q hs, A_QB hs, B_QA hs h.symm, cond_true, cond_false]; ring)).trans m3.2
  simp only [mul_neg, integral_neg] at I3 I4 I5
  rw [eL, eR, l2.2, l1.2, l4.2, l3.2, m1.2, m2.2, I1, I2, I3, I4, I5, I6]
  ring

end final

/-! ### The statements of the paper -/

section paper
variable [FiniteDimensional ℝ E] {L : E → ℝ}

/-- `[A, B] 𝔮 = 0`: both orders give `2 c (u·∇s s - (u·s) (u·∇s u))`, which is `-2 c (P_u s)ᵀ H u`. -/
theorem br_Q (h : Tgt L s) : br opA (opB s) (Q s) = 0 ∧
    opA (opB s (Q s)) = (fun p => q12 s p.1 p.2) ∧ opB s (opA (Q s)) = fun p => q12 s p.1 p.2 := by
  have a : opA (opB s (Q s)) = fun p => q12 s p.1 p.2 := by rw [B_Q h.cd, A_QB h.cd]
  have b : opB s (opA (Q s)) = fun p => q12 s p.1 p.2 := by rw [A_Q h.cd, B_QA h.cd h.symm]
  refine ⟨?_, a, b⟩
  funext p
  rw [br, a, b, sub_self]; rfl

theorem phi_Q (h : Tgt L (scr L)) (hD : 2 ≤ Module.finrank ℝ E) (α β : ℝ) (z : Phase E) :
    phiW α β (Hess L) (scr L) z = -α * QA (scr L) (emb z) + β * QB (scr L) (emb z) := by
  rw [← hess_eq, ← phi_eq h (cod_ne hD)]; rfl

/-- The derivative of `φ = α uᵀHu + β c |P_u s|²` along the flow is `(A + B) φ`. -/
theorem phi_dot (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) (α β : ℝ) (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t => phiW α β (Hess L) (scr L) (flow (fld (scr L)) t z))
      (-α * (opA (QA (scr L)) (emb (flow (fld (scr L)) t z)) + opB (scr L) (QA (scr L)) (emb (flow (fld (scr L)) t z))) +
        β * (opA (QB (scr L)) (emb (flow (fld (scr L)) t z)) + opB (scr L) (QB (scr L)) (emb (flow (fld (scr L)) t z)))) t := by
  have h : Tgt L (scr L) := Tgt.of_contDiff hL
  simp only [phi_Q h hD]
  exact ((along_flow (lip_fld h.cd) (cd_QA h.cd) z t).const_mul (-α)).add
    ((along_flow (lip_fld h.cd) (cd_QB h.cd) z t).const_mul β)

variable [MeasurableSpace E] [BorelSpace E]

/-- The weighted divergences of the generators, `div_{ρ₀} A = 𝔮 = -div_{ρ₀} B` with `𝔮 = u · s`. -/
theorem div_generators (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) :
    ∫ z : Phase E, opA f (emb z) ∂rho L = -∫ z : Phase E, f (emb z) * ⟪scr L z.1, (z.2 : E)⟫ ∂rho L ∧
      ∫ z : Phase E, opB (scr L) f (emb z) ∂rho L = ∫ z : Phase E, f (emb z) * ⟪scr L z.1, (z.2 : E)⟫ ∂rho L :=
  ⟨ibp_A (Tgt.of_contDiff hL) (hL.of_le (by norm_num)) hD hf cf, ibp_B (Tgt.of_contDiff hL) (hL.of_le (by norm_num)) hD hf cf⟩

/-- `prop:palindromic`, `lem:splitting` for the ray tracer: the divergence of `X₂ = α [A, [A, B]] + β [B, [B, A]]` with the
weight `ρ₀` is the derivative of `φ = α uᵀHu + β c |P_u s|²` along the flow, `∫ X₂ f dρ₀ = -∫ f φ' dρ₀` for every
`f ∈ C³` with compact support. -/
theorem div_X2 (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) (α β : ℝ) (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) :
    ∫ z : Phase E, X2 (scr L) α β f (emb z) ∂rho L =
      -∫ z : Phase E, f (emb z) * deriv (fun t => phiW α β (Hess L) (scr L) (flow (fld (scr L)) t z)) 0 ∂rho L := by
  have h : Tgt L (scr L) := Tgt.of_contDiff hL
  rw [weak_X2 h (hL.of_le (by norm_num)) hD α β hf cf]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  have := (phi_dot hL hD α β z 0).deriv
  rw [flow_zero (lip_fld h.cd)] at this
  beta_reduce
  rw [this]

end paper

section schemes
variable [FiniteDimensional ℝ E] {L : E → ℝ}

/-- `prop:palindromic`: the `h²` term of the modified field of DKD has `(α₂, β₂) = (-1/24, 1/12)`. -/
theorem modified_DKD (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) (hf : ContDiff ℝ 3 f) (z : Phase E) :
    Tendsto (fun h : ℝ => (f (emb (st (fld (scr L)) (DKD h) z)) - f (emb (flow (fld (scr L)) h z))) / h ^ 3)
      (𝓝[≠] 0) (𝓝 (X2 (scr L) (-(1 / 24)) (1 / 12) f (emb z))) := by
  have := modified_field hL hD (l := DKD 1) rfl DKD_sums.1 DKD_sums.2 hf z
  rw [const_DKD.1, const_DKD.2] at this
  simpa only [← DKD_scale] using this

/-- `prop:palindromic`: the `h²` term of the modified field of KDK has `(α₂, β₂) = (1/12, -1/24)`. -/
theorem modified_KDK (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) (hf : ContDiff ℝ 3 f) (z : Phase E) :
    Tendsto (fun h : ℝ => (f (emb (st (fld (scr L)) (KDK h) z)) - f (emb (flow (fld (scr L)) h z))) / h ^ 3)
      (𝓝[≠] 0) (𝓝 (X2 (scr L) (1 / 12) (-(1 / 24)) f (emb z))) := by
  have := modified_field hL hD (l := KDK 1) rfl KDK_sums.1 KDK_sums.2 hf z
  rw [const_KDK.1, const_KDK.2] at this
  simpa only [← KDK_scale] using this

end schemes

end RTS.BracketSplitRay
