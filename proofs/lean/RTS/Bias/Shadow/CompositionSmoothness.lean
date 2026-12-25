import RTS.Bias.Shadow.RayTracerFlows

/-!
# Smoothness of a composition and uniform expansions (paper: `thm:shadow`, `prop:palindromic`)

`runT`, `engT` extend the composition and its energy to all of `E × E`, through the smooth kick of `AvgKick`.
They are `C^n` jointly in the start and the step when `L` and `s` are. Therefore the energy error and the
defect have Taylor expansions in `h` that are uniform on compact sets.
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open RTS.ShadowTaylor RTS.ShadowWord RTS.ShadowDensity RTS.Sampler RTS.AvgKick RTS.FlowMap

namespace RTS.ShadowSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One sub-move on `E × E`. -/
noncomputable def actT (s : E → E) (h : ℝ) : Sub → E × E → E × E
  | .drift a, p => (p.1 + (h * a) • p.2, p.2)
  | .kick a, p => (p.1, Ut ((h * a) • fld s p.1) p.2)

/-- Its energy. -/
noncomputable def enT (L : E → ℝ) (s : E → E) (h : ℝ) : Sub → E × E → ℝ
  | .drift a, p => L (p.1 + (h * a) • p.2) - L p.1
  | .kick a, p => cod E * log (Zt ((h * a) • fld s p.1) p.2)

noncomputable def runT (s : E → E) (h : ℝ) : List Sub → E × E → E × E
  | [], p => p
  | m :: l, p => runT s h l (actT s h m p)

noncomputable def engT (L : E → ℝ) (s : E → E) (h : ℝ) : List Sub → E × E → ℝ
  | [], _ => 0
  | m :: l, p => enT L s h m p + engT L s h l (actT s h m p)

variable {L : E → ℝ} {s : E → E}

theorem actT_emb (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) (t : ℝ) (m : Sub) (z : Phase E) :
    actT s t m (emb z) = emb ((pr h hc).act t m z) ∧ enT L s t m (emb z) = (pr h hc).en t m z := by
  cases m with
  | drift a => exact ⟨rfl, rfl⟩
  | kick a =>
    refine ⟨?_, ?_⟩
    · change (z.1, Ut ((t * a) • fld s z.1) (z.2 : E)) = (z.1, (KK ((t * a) • fld s z.1) z.2 : E))
      rw [Ut_dir]
    · change (cod E : ℝ) * log (Zt ((t * a) • fld s z.1) (z.2 : E)) = cod E * log (ZK ((t * a) • fld s z.1) z.2)
      rw [Zt_dir]

theorem runT_emb (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) (t : ℝ) (l : List Sub) (z : Phase E) :
    runT s t l (emb z) = emb ((pr h hc).run t l z) ∧ engT L s t l (emb z) = (pr h hc).eng t l z := by
  induction l generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons m l ih =>
    obtain ⟨a, b⟩ := actT_emb h hc t m z
    obtain ⟨c, d⟩ := ih ((pr h hc).act t m z)
    exact ⟨by simp only [runT, a, c, Pair.run], by simp only [engT, a, b, d, Pair.eng]⟩

section smooth
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞}

theorem contDiff_arc (hs : ContDiff ℝ n s) (a : ℝ) {τ : G → ℝ} {Z : G → E × E} (hτ : ContDiff ℝ n τ)
    (hZ : ContDiff ℝ n Z) : ContDiff ℝ n fun w => ((τ w * a) • fld s (Z w).1, (Z w).2) := by
  have h1 : ContDiff ℝ n fun w => s (Z w).1 := hs.comp hZ.fst
  exact ((hτ.mul contDiff_const).smul (contDiff_const.smul h1)).prodMk hZ.snd

theorem contDiff_actT (hs : ContDiff ℝ n s) (m : Sub) {τ : G → ℝ} {Z : G → E × E} (hτ : ContDiff ℝ n τ)
    (hZ : ContDiff ℝ n Z) : ContDiff ℝ n fun w => actT s (τ w) m (Z w) := by
  cases m with
  | drift a => exact (hZ.fst.add ((hτ.mul contDiff_const).smul hZ.snd)).prodMk hZ.snd
  | kick a =>
    have h1 := (contDiff_Ut (E := E) (n := n)).comp (contDiff_arc hs a hτ hZ)
    simp only [Function.comp_def] at h1
    exact hZ.fst.prodMk h1

theorem contDiff_enT (hL : ContDiff ℝ n L) (hs : ContDiff ℝ n s) (m : Sub) {τ : G → ℝ} {Z : G → E × E}
    (hτ : ContDiff ℝ n τ) (hZ : ContDiff ℝ n Z) : ContDiff ℝ n fun w => enT L s (τ w) m (Z w) := by
  cases m with
  | drift a => exact (hL.comp (hZ.fst.add ((hτ.mul contDiff_const).smul hZ.snd))).sub (hL.comp hZ.fst)
  | kick a =>
    have h1 := (contDiff_Zt (E := E) (n := n)).comp (contDiff_arc hs a hτ hZ)
    simp only [Function.comp_def] at h1
    exact contDiff_const.mul (h1.log fun w => (Zt_pos _ _).ne')

theorem contDiff_runT (hL : ContDiff ℝ n L) (hs : ContDiff ℝ n s) (l : List Sub) {τ : G → ℝ} (hτ : ContDiff ℝ n τ) :
    ∀ {Z : G → E × E}, ContDiff ℝ n Z → ContDiff ℝ n (fun w => runT s (τ w) l (Z w)) ∧
      ContDiff ℝ n fun w => engT L s (τ w) l (Z w) := by
  induction l with
  | nil => exact fun hZ => ⟨hZ, contDiff_const⟩
  | cons m l ih =>
    intro Z hZ
    obtain ⟨a, b⟩ := ih (contDiff_actT hs m hτ hZ)
    exact ⟨a, (contDiff_enT hL hs m hτ hZ).add b⟩

end smooth

/-! ### Uniform expansions -/

theorem continuous_emb : Continuous (emb : Phase E → E × E) := isometry_emb.continuous

/-- The energy error of a composition has a uniform Taylor expansion. -/
theorem exp_eng (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) {n : ℕ} (hL : ContDiff ℝ n L) (hs : ContDiff ℝ n s) (l : List Sub)
    {K : Set (Phase E)} (hK : IsCompact K) : Exp K n fun z t => (pr h hc).eng t l z := by
  have h1 := (contDiff_runT hL hs l (contDiff_snd (E := E × E) (F := ℝ)) contDiff_fst).2
  have h2 := exists_exp (hK.image continuous_emb) n (fun p : (E × E) × ℝ => engT L s p.2 l p.1)
    fun p _ t _ => h1.contDiffAt
  exact (h2.comp continuous_emb fun z hz => mem_image_of_mem _ hz).congr fun z _ t _ => (runT_emb h hc t l z).2

/-- `φ` as a function on `E × E`. -/
noncomputable def phiT (s : E → E) (α β : ℝ) (p : E × E) : ℝ := -α * q1 s p.1 p.2 + β * q2 s p.1 p.2

theorem contDiff_phiT {n : WithTop ℕ∞} (hs : ContDiff ℝ (n + 1) s) (α β : ℝ) : ContDiff ℝ n (phiT s α β) := by
  have h0 : ContDiff ℝ n fun p : E × E => s p.1 := (hs.of_le le_self_add).comp contDiff_fst
  have h1 : ContDiff ℝ n fun p : E × E => fderiv ℝ s p.1 := (hs.fderiv_right le_rfl).comp contDiff_fst
  have h2 : ContDiff ℝ n fun p : E × E => q1 s p.1 p.2 := (h1.clm_apply contDiff_snd).inner ℝ contDiff_snd
  have h3 : ContDiff ℝ n fun p : E × E => q2 s p.1 p.2 :=
    contDiff_const.mul ((h0.norm_sq ℝ).sub ((h0.inner ℝ contDiff_snd).pow 2))
  exact (contDiff_const.mul h2).add (contDiff_const.mul h3)

theorem exp_phi (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) {n : ℕ} (hL : ContDiff ℝ n L) (hs : ContDiff ℝ (n + 1) s)
    (α β : ℝ) (l : List Sub) {K : Set (Phase E)} (hK : IsCompact K) :
    Exp K n fun z t => (pr h hc).phi α β ((pr h hc).run t l z) - (pr h hc).phi α β z := by
  have h1 := (contDiff_runT hL (hs.of_le le_self_add) l (contDiff_snd (E := E × E) (F := ℝ)) contDiff_fst).1
  have h3 : ContDiff ℝ n fun p : (E × E) × ℝ => phiT s α β (runT s p.2 l p.1) - phiT s α β p.1 :=
    ((contDiff_phiT hs α β).comp h1).sub ((contDiff_phiT hs α β).comp contDiff_fst)
  have h2 := exists_exp (hK.image continuous_emb) n
    (fun p : (E × E) × ℝ => phiT s α β (runT s p.2 l p.1) - phiT s α β p.1) fun p _ t _ => h3.contDiffAt
  refine (h2.comp continuous_emb fun z hz => mem_image_of_mem _ hz).congr fun z _ t _ => ?_
  change phiT s α β (runT s t l (emb z)) - phiT s α β (emb z) = _
  rw [(runT_emb h hc t l z).1]; rfl

/-- The defect of `e^{-h² φ} ρ₀` has a uniform Taylor expansion of the order `n + 2` when `L` and `s` are `C^(n+2)`. -/
theorem exp_dfc (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) {n : ℕ} (hL : ContDiff ℝ (n + 2 : ℕ) L)
    (hs : ContDiff ℝ (n + 2 : ℕ) s) (α β : ℝ) (l : List Sub) {K : Set (Phase E)} (hK : IsCompact K) :
    Exp K (n + 2) fun z t => (pr h hc).dfc α β l t z := by
  have h1 := exp_eng h hc hL hs l hK
  have h2 := exp_phi h hc (n := n) (hL.of_le (by exact_mod_cast Nat.le_add_right n 2))
    (hs.of_le (by exact_mod_cast Nat.le_succ (n + 1))) α β l hK
  refine (h1.add h2.mul_var.mul_var).congr fun z _ t _ => ?_
  simp only [Pair.dfc]; ring

end RTS.ShadowSmooth
