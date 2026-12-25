import RTS.Bias.NoisySchemes.NoisyWordWeight
import RTS.Bias.RandomLength.MixedSchemeBias

/-!
# Trajectories in which the end kicks of adjacent steps merge (paper: `prop:noisy-scheme`)

One step is a kick of arc `α j`, an inner word `T j` and a kick of arc `α j`. In a trajectory the last kick of a step and the
first kick of the next step merge into one kick with one noise vector (`wx`). With `α j = 0` every kick has its own noise
vector. So the two versions of the evaluations are cases of the same words. The mean weight of a trajectory is a sum over its
steps (`tele`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixMerge

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
  NmixWord NmixGrow AvgKick AvgStep AvgExpand
open BiasExp (Gr gr_one)

/-! ### Kicks along one axis -/

section axis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem KK_axis {e : E} (he : ‖e‖ = 1) {r : ℝ} (r0 : 0 ≤ r) (u : Dir E) :
    (KK (r • e) u : E) = kick r e (u : E) ∧ ZK (r • e) u = Z r e (u : E) := by
  rcases eq_or_lt_of_le r0 with rfl | hr
  · rw [zero_smul, KK_zero]; simp [ZK, Z]
  · have n : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg r0]
    have i : ‖r • e‖⁻¹ • (r • e) = e := by rw [n, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    constructor
    · change kick ‖r • e‖ (‖r • e‖⁻¹ • (r • e)) (u : E) = _
      rw [i, n]
    · rw [ZK, i, n]

/-- Two kicks by the same field vector are one kick of the summed arc. -/
theorem KK_add (v : E) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (u : Dir E) : KK ((a + b) • v) u = KK (b • v) (KK (a • v) u) ∧
    ZK ((a + b) • v) u = ZK (b • v) (KK (a • v) u) * ZK (a • v) u := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [KK_zero, ZK, Z]
  obtain ⟨e, r, he, r0, rfl⟩ : ∃ (e : E) (r : ℝ), ‖e‖ = 1 ∧ 0 ≤ r ∧ v = r • e := by
    have n := norm_ne_zero_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, ‖v‖, ?_, norm_nonneg v, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n]
    · rw [smul_smul, mul_inv_cancel₀ n, one_smul]
  have A := KK_axis he (mul_nonneg a0 r0) u
  have B := KK_axis he (mul_nonneg b0 r0) (KK ((a * r) • e) u)
  have C := KK_axis he (mul_nonneg (add_nonneg a0 b0) r0) u
  simp only [smul_smul]
  constructor
  · ext
    rw [C.1, B.1, A.1, kick_kick _ _ he (norm_dir u), add_mul]
  · rw [C.2, B.2, A.2, A.1, add_mul, Z_add _ _ he (norm_dir u)]

variable (F : E → E)

/-- Without noise a kick can be split. -/
theorem merge {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (R : List Sub) (z : Phase E) :
    st F (.kick (a + b) :: R) z = st F (.kick b :: R) (st F [.kick a] z) ∧
      lt F (.kick (a + b) :: R) z = lt F [.kick a] z + lt F (.kick b :: R) (st F [.kick a] z) := by
  obtain ⟨k1, k2⟩ := KK_add (F z.1) a0 b0 z.2
  constructor
  · simp only [st, List.map, run, act, k1]
  · simp only [lt, st, List.map, run, tot, act, lz, k1, k2]
    rw [Real.log_mul (ZK_pos _ _).ne' (ZK_pos _ _).ne']; ring

theorem en_merge [FiniteDimensional ℝ E] (L : E → ℝ) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (R : List Sub) (z : Phase E) :
    en L (.kick (a + b) :: R) z = en L [.kick a] z + en L (.kick b :: R) (st (fld (scr L)) [.kick a] z) := by
  obtain ⟨k1, k2⟩ := merge (fld (scr L)) a0 b0 R z
  have e : (st (fld (scr L)) [.kick a] z).1 = z.1 := rfl
  simp only [en]; rw [k1, k2, e]; ring

end axis

/-! ### Steps and trajectories -/

/-- One step: a kick of arc `α`, a palindromic inner word `T`, and a kick of arc `α`. -/
structure Stp (α : ℝ) (T : List Sub) : Prop where
  a0 : 0 ≤ α
  pos : Pos T
  pal : T.reverse = T
  ds : dsum T = 1
  ks : ksum T + 2 * α = 1

/-- The step as a word of its own. -/
def fw (α : ℝ) (T : List Sub) : List Sub := .kick α :: (T ++ [.kick α])

theorem pos_app {l l' : List Sub} : Pos (l ++ l') ↔ Pos l ∧ Pos l' := by
  induction l with
  | nil => simp [Pos]
  | cons m l ih => cases m <;> simp only [List.cons_append, Pos, ih, and_assoc]

theorem darc_pos {l : List Sub} (hl : Pos l) : darc l = dsum l := by
  induction l with
  | nil => rfl
  | cons m l ih => cases m <;> simp only [darc, dsum] <;> [rw [ih hl.2, abs_of_nonneg hl.1]; exact ih hl.2]

theorem karc_mem {m : Sub} {l : List Sub} (hm : m ∈ l) : karc [m] ≤ karc l := by
  induction l with
  | nil => simp at hm
  | cons s l ih =>
    rw [karc_cons s l]
    rcases List.mem_cons.mp hm with rfl | hm
    · linarith [karc_nonneg l]
    · linarith [ih hm, karc_nonneg [s]]

section stp

variable {a : ℝ} {W : List Sub} (s : Stp a W)
include s

theorem Stp.a1 : a ≤ 1 / 2 := by
  have h := karc_nonneg W
  rw [karc_pos s.pos] at h; linarith [s.ks]

theorem Stp.kk : ∀ m ∈ W, karc [m] ≤ 1 := fun m hm => by
  have h := karc_mem hm
  rw [karc_pos s.pos] at h; linarith [s.ks, s.a0]

theorem Stp.fwd : Pos (fw a W) ∧ (fw a W).reverse = fw a W ∧ dsum (fw a W) = 1 ∧ ksum (fw a W) = 1 := by
  refine ⟨⟨s.a0, pos_app.mpr ⟨s.pos, s.a0, trivial⟩⟩, by simp [fw, s.pal], ?_, ?_⟩
  · simp only [fw, dsum, AvgSchemes.dsum_append, s.ds, add_zero]
  · simp only [fw, ksum, AvgSchemes.ksum_append, add_zero]; linarith [s.ks]

end stp

section words

variable {J : Type*} (α : J → ℝ) (T : J → List Sub)

/-- The arc of a kick that waits for the next step. -/
noncomputable def av : Option J → ℝ
  | none => 0
  | some j => α j

/-- The steps without the last kick. The first kick contains the kick that was left by the step before. -/
noncomputable def bw : Option J → List J → List Sub
  | _, [] => []
  | o, j :: c => .kick (av α o + α j) :: (T j ++ bw (some j) c)

/-- The step that leaves a kick. -/
def pe {J : Type*} : Option J → List J → Option J
  | o, [] => o
  | _, j :: c => pe (some j) c

/-- The trajectory with merged end kicks. -/
noncomputable def wx (o : Option J) (c : List J) (o' : Option J) : List Sub := bw α T o c ++ [.kick (av α (pe o c) + av α o')]

/-- The next step after a kick that was left. -/
noncomputable def nw (o : Option J) (j : J) : List Sub := .kick (av α o + α j) :: (T j ++ [.kick (α j)])

variable {α T}

theorem wx_nil (o o' : Option J) : wx α T o [] o' = [.kick (av α o + av α o')] := rfl

theorem wx_cons (o o' : Option J) (j : J) (c : List J) :
    wx α T o (j :: c) o' = .kick (av α o + α j) :: (T j ++ wx α T (some j) c o') := by
  simp [wx, bw, pe]

theorem pe_snoc (o : Option J) (c : List J) (j : J) : pe o (c ++ [j]) = some j := by
  induction c generalizing o with
  | nil => rfl
  | cons i c ih => exact ih (some i)

theorem bw_snoc (o : Option J) (c : List J) (j : J) :
    bw α T o (c ++ [j]) = bw α T o c ++ (.kick (av α (pe o c) + α j) :: T j) := by
  induction c generalizing o with
  | nil => simp [bw, pe]
  | cons i c ih => simp only [List.cons_append, bw, ih, pe, List.append_assoc]

theorem wx_none (o : Option J) (c : List J) : wx α T o c none = bw α T o c ++ [.kick (av α (pe o c))] := by
  simp [wx, av]

theorem wx_next (o : Option J) (c : List J) (j : J) : wx α T o (c ++ [j]) none = bw α T o c ++ nw α T (pe o c) j := by
  rw [wx_none, bw_snoc, pe_snoc]; simp [nw, av]

theorem wx_snoc (o o' : Option J) (c : List J) (j : J) :
    wx α T o (c ++ [j]) o' = wx α T o c (some j) ++ (T j ++ [.kick (α j + av α o')]) := by
  simp only [wx, bw_snoc, pe_snoc, av, List.append_assoc, List.cons_append, List.nil_append]

/-- The reversed trajectory uses the steps in reverse order. -/
theorem wx_rev (hT : ∀ j, (T j).reverse = T j) (o o' : Option J) (c : List J) :
    (wx α T o c o').reverse = wx α T o' c.reverse o := by
  induction c generalizing o with
  | nil => simp [wx_nil, add_comm]
  | cons j c ih =>
    rw [wx_cons, List.reverse_cons, List.reverse_append, ih, hT, List.reverse_cons, wx_snoc, add_comm (α j)]
    simp

variable (hT : ∀ j, Stp (α j) (T j))
include hT

theorem av_bd (o : Option J) : 0 ≤ av α o ∧ av α o ≤ 1 / 2 := by
  cases o with
  | none => exact ⟨le_rfl, by norm_num [av]⟩
  | some j => exact ⟨(hT j).a0, (hT j).a1⟩

theorem wx_arc (o o' : Option J) (c : List J) : Pos (wx α T o c o') ∧ dsum (wx α T o c o') = c.length ∧
    ksum (wx α T o c o') = av α o + c.length + av α o' ∧ ∀ m ∈ wx α T o c o', karc [m] ≤ 1 := by
  have k : ∀ o₁ o₂ : Option J, karc [.kick (av α o₁ + av α o₂)] ≤ 1 := fun o₁ o₂ => by
    obtain ⟨a1, a2⟩ := av_bd hT o₁
    obtain ⟨b1, b2⟩ := av_bd hT o₂
    simp only [karc, add_zero]; rw [abs_of_nonneg (by linarith)]; linarith
  induction c generalizing o with
  | nil =>
    rw [wx_nil]
    refine ⟨⟨add_nonneg (av_bd hT o).1 (av_bd hT o').1, trivial⟩, by simp [dsum], by simp [ksum], fun m hm => ?_⟩
    rw [List.mem_singleton.mp hm]; exact k o o'
  | cons j c ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (some j)
    rw [wx_cons]
    refine ⟨⟨add_nonneg (av_bd hT o).1 (hT j).a0, pos_app.mpr ⟨(hT j).pos, i1⟩⟩, ?_, ?_, fun m hm => ?_⟩
    · simp only [dsum, AvgSchemes.dsum_append, i2, (hT j).ds, List.length_cons]; push_cast; ring
    · simp only [ksum, AvgSchemes.ksum_append, i3, List.length_cons, av]; push_cast; linarith [(hT j).ks]
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact k o (some j)
      · rcases List.mem_append.mp hm with hm | hm
        · exact (hT j).kk m hm
        · exact i4 m hm

theorem wx_ad {t S : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {c : List J} (hc : c.length * t ≤ S) (o o' : Option J) :
    Ad (S + 1) ((wx α T o c o').map (scale t)) := by
  obtain ⟨p, d, k, s⟩ := wx_arc hT o o' c
  obtain ⟨a1, a2⟩ := av_bd hT o
  obtain ⟨b1, b2⟩ := av_bd hT o'
  have e := Ad.scale (S := (c.length : ℝ) + 1) t0 t1 (l := wx α T o c o')
      ⟨by rw [darc_pos p, d]; linarith, by rw [karc_pos p, k]; linarith, s⟩
  refine ⟨?_, ?_, e.s⟩
  · rw [darc_scale t0, darc_pos p, d]; linarith
  · rw [karc_scale t0, karc_pos p, k]
    have : t * (av α o + av α o') ≤ 1 := by nlinarith
    linarith

theorem bw_ad {t S : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {c : List J} (hc : c.length * t ≤ S) (o : Option J) :
    Ad (S + 1) ((bw α T o c).map (scale t)) := by
  have := wx_ad hT t0 t1 hc o none
  rw [wx_none, List.map_append] at this
  exact this.left

omit hT in
theorem nw_eq (o : Option J) (j : J) : nw α T o j = wx α T o [j] none := by simp [wx_cons, wx_nil, nw, av]

theorem nw_ad {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (o : Option J) (j : J) : Ad 2 ((nw α T o j).map (scale t)) := by
  have := wx_ad hT t0 t1 (c := [j]) (S := 1) (by simpa using t1) o none
  rw [nw_eq]; norm_num at this; exact this

/-- Without noise the merged trajectory is the composition of the steps. -/
theorem wx_clean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → E) {t : ℝ} (t0 : 0 ≤ t) (c : List J)
    (o : Option J) (z : Phase E) : st F ((wx α T o c none).map (scale t)) z =
      st F (mw (fun j => fw (α j) (T j)) t c) (st F [.kick (t * av α o)] z) := by
  induction c generalizing o z with
  | nil => simp [wx_nil, av, mw_nil, scale]; rfl
  | cons j c ih =>
    rw [wx_cons, List.map_cons, List.map_append]
    have e : scale t (.kick (av α o + α j)) = .kick (t * av α o + t * α j) := by simp [scale, mul_add]
    rw [e, (merge F (mul_nonneg t0 (av_bd hT o).1) (mul_nonneg t0 (hT j).a0) _ z).1, ← List.cons_append, st_append, ih,
        mw_cons, st_append]
    congr 1
    rw [← st_append]; simp [fw, scale, av]

end words

/-! ### Sequences of choices -/

section choices

variable {J : Type*}

/-- The first `n` members of a sequence. -/
def ch (n : ℕ) (ω : ℕ → J) : List J := (List.range n).map ω

theorem ch_len (n : ℕ) (ω : ℕ → J) : (ch n ω).length = n := by simp [ch]

theorem ch_zero (ω : ℕ → J) : ch 0 ω = [] := rfl

theorem ch_succ (n : ℕ) (ω : ℕ → J) : ch (n + 1) ω = ch n ω ++ [ω n] := by simp [ch, List.range_succ]

theorem ch_rev (n : ℕ) (ω : ℕ → J) : (ch n ω).reverse = ch n (rv n ω) := by
  refine List.ext_getElem (by simp [ch]) fun i h1 h2 => ?_
  have hi : i < n := by simpa [ch] using h2
  simp only [ch, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range, rv, hi,
      if_true]

theorem ch_pe (n : ℕ) (ω : ℕ → J) : pe none (ch (n + 1) ω) = some (ω n) := by rw [ch_succ, pe_snoc]

end choices

/-! ### The weight as a sum over the steps -/

section tele

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {J : Type*} {α : J → ℝ} {T : J → List Sub}

/-- The change of the mean weight by one more step. -/
noncomputable def dg (α : J → ℝ) (T : J → List Sub) (L : E → ℝ) (σ t : ℝ) (o : Option J) (j : J) (y : Phase E) : ℝ :=
  Ew L σ ((nw α T o j).map (scale t)) (fun _ => 1) y - Ew L σ [.kick (t * av α o)] (fun _ => 1) y

theorem Ew_zero (h : Tame L m b M Γ γ) (σ : ℝ) (z : Phase E) : Ew L σ [.kick 0] (fun _ => 1) z = 1 := by
  rw [Ew_kick h σ (by norm_num) gr_one]
  simp [mkD, jac, ZK, Z]

theorem kick_ad (hT : ∀ j, Stp (α j) (T j)) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (o : Option J) : Ad 1 [.kick (t * av α o)] := by
  obtain ⟨a1, a2⟩ := av_bd hT o
  have : |t * av α o| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  exact ⟨by simp [darc], by simpa [karc] using this, by simpa [karc] using this⟩

theorem dg_gr (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (o : Option J)
    (j : J) :
    Gr (dg α T L σ t o j) := (Ew_gr h σ (nw_ad hT t0 t1 o j) gr_one).sub (Ew_gr h σ (kick_ad hT t0 t1 o) gr_one)

/-- **The mean weight of a trajectory** is one plus the sum of the changes by its steps. -/
theorem tele (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (n : ℕ) (ω : ℕ → J)
    (z : Phase E) : Ew L σ ((wx α T none (ch n ω) none).map (scale t)) (fun _ => 1) z - 1 =
      ∑ i ∈ Finset.range n, Ew L σ ((bw α T none (ch i ω)).map (scale t)) (dg α T L σ t (pe none (ch i ω)) (ω i)) z := by
  induction n with
  | zero =>
    have e : (wx α T none (ch 0 ω) none).map (scale t) = [.kick 0] := by simp [ch_zero, wx_nil, av, scale]
    rw [e, Ew_zero h]; simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have a1 := wx_ad hT t0 t1 (c := ch (n + 1) ω) (S := ((n + 1 : ℕ) : ℝ) * t) (by rw [ch_len]) none none
    have a2 := wx_ad hT t0 t1 (c := ch n ω) (S := (n : ℝ) * t) (by rw [ch_len]) none none
    have e : (wx α T none (ch n ω) none).map (scale t) = (bw α T none (ch n ω)).map (scale t) ++
        [.kick (t * av α (pe none (ch n ω)))] := by
      rw [wx_none, List.map_append]; rfl
    rw [ch_succ, wx_next, List.map_append] at a1
    rw [e] at a2
    have a3 := bw_ad hT t0 t1 (c := ch n ω) (S := (n : ℝ) * t) (by rw [ch_len]) none
    rw [ch_succ, wx_next, List.map_append, Ew_append h σ a1 gr_one, e, Ew_append h σ a2 gr_one]
    have := Ew_sub h σ a3 (Ew_gr h σ a1.right gr_one) (Ew_gr h σ a2.right gr_one) z
    change _ = _ + Ew L σ ((bw α T none (ch n ω)).map (scale t)) (fun y => _ - _) z
    rw [this]; ring

end tele

end RTS.NmixMerge
