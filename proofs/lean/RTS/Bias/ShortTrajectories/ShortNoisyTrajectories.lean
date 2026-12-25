import RTS.Bias.ShortTrajectories.ShortDoeblin
import RTS.Bias.RadialTargets.RadialTargetSymmetry

/-!
# Short trajectories with noise (paper: `res:tempering`, `res:state-noise`, `thm:gauss`)

On the event that the mean size of the noise vectors is at most `N` the discrete trajectory with noise has the properties `Short` of `GapSteer`, with constants that do not
depend on the number of steps, on the noise level in its class, and on the factor of the kick in `[1/2, 2]`.

* `straight`: the trajectory stays close to a straight line. * `steer`: a kick field that is almost a nonnegative multiple of a unit vector `e` keeps directions close to `e`.
* `noisy_short`: the properties `Short` on the event.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapNoisePath

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasPath BiasDrift BiasRadial GapSteer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section moves

variable {B : Type*}

/-- All coefficients are nonnegative. -/
def PosT : List (Sub × B) → Prop
  | [] => True
  | (.drift a, _) :: T => 0 ≤ a ∧ PosT T
  | (.kick a, _) :: T => 0 ≤ a ∧ PosT T

theorem PosT.append {T T' : List (Sub × B)} (h : PosT T) (h' : PosT T') : PosT (T ++ T') := by
  induction T with
  | nil => exact h'
  | cons m T ih => obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m <;> exact ⟨h.1, ih h.2⟩

theorem PosT.net {T : List (Sub × B)} (h : PosT T) : 0 ≤ net T := by
  induction T with
  | nil => exact le_rfl
  | cons m T ih =>
    obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m
    · exact add_nonneg h.1 (ih h.2)
    · exact ih h.2

theorem posT_word {l : List Sub} (hl : Pos l) {h : ℝ} (h0 : 0 ≤ h) (b : B) : PosT ((l.map (scale h)).map fun s => (s, b)) := by
  induction l with
  | nil => trivial
  | cons s l ih => rcases s with ⟨a⟩ | ⟨a⟩ <;> exact ⟨mul_nonneg h0 hl.1, ih hl.2⟩

theorem posT_moves {l : List Sub} (hl : Pos l) {h : ℝ} (h0 : 0 ≤ h) : ∀ (K : ℕ) (ω : Fin K → B), PosT (moves (l.map (scale h)) ω)
  | 0, ω => by rw [moves_zero]; trivial
  | K + 1, ω => by rw [moves_succ]; exact (posT_word hl h0 (ω 0)).append (posT_moves hl h0 K _)

variable [FiniteDimensional ℝ E]

/-- The trajectory stays close to a straight line. -/
theorem straight {g : B → E → E} {G : B → ℝ} (G0 : ∀ b, 0 ≤ G b) {x₀ : E} {ρ : ℝ} (hG : ∀ b y, ‖y - x₀‖ ≤ ρ → ‖g b y‖ ≤ G b) (T : List (Sub × B)) :
    ∀ z : Phase E, ‖z.1 - x₀‖ + arcs T ≤ ρ → ‖((run g T z).2 : E) - z.2‖ ≤ ex G (fun _ => 0) T ∧
      ‖(run g T z).1 - z.1 - net T • (z.2 : E)‖ ≤ arcs T * ex G (fun _ => 0) T := by
  induction T with
  | nil => intro z _; simp [run, ex, arcs, net]
  | cons m T ih =>
    intro z h1
    have X0 := ex_nonneg G0 (fun _ : B => le_refl (0:ℝ)) T
    have A0 := arcs_nonneg T
    obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m
    · simp only [arcs, ex, net] at h1 ⊢
      have r1 : run g ((Sub.drift a, b) :: T) z = run g T (z.1 + a • (z.2 : E), z.2) := rfl
      rw [r1]
      have d : ‖z.1 + a • (z.2 : E) - x₀‖ ≤ ‖z.1 - x₀‖ + |a| := by
        have : z.1 + a • (z.2 : E) - x₀ = (z.1 - x₀) + a • (z.2 : E) := by abel
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
      obtain ⟨i1, i2⟩ := ih (z.1 + a • (z.2 : E), z.2) (by simp only; linarith)
      have a0 := abs_nonneg a
      refine ⟨i1.trans (by linarith), ?_⟩
      have e : (run g T (z.1 + a • (z.2 : E), z.2)).1 - z.1 - (a + net T) • (z.2 : E) = (run g T (z.1 + a • (z.2 : E), z.2)).1 - (z.1 + a • (z.2 : E)) - net T • (z.2 : E) := by
        rw [add_smul]; abel
      rw [e]
      refine i2.trans ?_
      gcongr <;> linarith
    · simp only [arcs, ex, net] at h1 ⊢
      have r1 : run g ((Sub.kick a, b) :: T) z = run g T (z.1, KK (a • g b z.1) z.2) := rfl
      rw [r1]
      obtain ⟨i1, i2⟩ := ih (z.1, KK (a • g b z.1) z.2) h1
      have k := (kick_est (a • g b z.1) z.2).1
      have w : ‖a • g b z.1‖ ≤ |a| * G b := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hG b _ (by linarith)) (abs_nonneg a)
      have q0 : 0 ≤ |a| * G b := mul_nonneg (abs_nonneg a) (G0 b)
      constructor
      · have e : ((run g T (z.1, KK (a • g b z.1) z.2)).2 : E) - z.2 = (((run g T (z.1, KK (a • g b z.1) z.2)).2 : E) - KK (a • g b z.1) z.2) + ((KK (a • g b z.1) z.2 : E) - z.2) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        simp only at i1
        nlinarith
      · have e : (run g T (z.1, KK (a • g b z.1) z.2)).1 - z.1 - net T • (z.2 : E) =
            ((run g T (z.1, KK (a • g b z.1) z.2)).1 - z.1 - net T • (KK (a • g b z.1) z.2 : E)) + net T • ((KK (a • g b z.1) z.2 : E) - z.2) := by rw [smul_sub]; abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have n := net_le T
        have n2 : |net T| * ‖(KK (a • g b z.1) z.2 : E) - z.2‖ ≤ arcs T * (|a| * G b) := by gcongr; exact k.trans w
        simp only at i2
        nlinarith [mul_nonneg A0 q0]

/-- The change of the component along `e` under a kick towards `e`, up to an error. -/
theorem low_rate {e : E} (he : ‖e‖ = 1) {t : ℝ} (t0 : 0 ≤ t) (d : E) (v : Dir E) : -‖d‖ ≤ ⟪tang (t • e + d) (v : E), e⟫ := by
  have n1 : ‖tang d (v : E)‖ ≤ ‖d‖ := norm_tang_le _ (norm_dir v)
  have c1 := (abs_le.mp ((abs_real_inner_le_norm (tang d (v : E)) e).trans (by rw [he, mul_one]))).1
  have c2 : ⟪(v : E), e⟫ ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm (v : E) e
    rw [norm_dir, he, one_mul] at this
    exact (sq_le_one_iff_abs_le_one _).mpr this
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have ex : ⟪tang (t • e + d) (v : E), e⟫ = t * (1 - ⟪(v : E), e⟫ ^ 2) + ⟪tang d (v : E), e⟫ := by
    simp only [tang, inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ee]; ring
  rw [ex]
  have := mul_nonneg t0 (sub_nonneg.mpr c2)
  linarith

/-- A kick towards `e`, up to an error, does not turn the velocity away from `e` by more than the error. -/
theorem kick_dv {e : E} (he : ‖e‖ = 1) {t : ℝ} (t0 : 0 ≤ t) (d : E) (u : Dir E) : dv e (KK (t • e + d) u) ≤ dv e u + ‖d‖ := by
  let f : ℝ → ℝ := fun s => ⟪(KK (s • (t • e + d)) u : E), e⟫ + ‖d‖ * s
  have D : ∀ s, HasDerivAt f (⟪tang (t • e + d) (KK (s • (t • e + d)) u : E), e⟫ + ‖d‖) s := fun s => by
    have h1 := (AvgKick.hasDerivAt_KK (t • e + d) u s).inner ℝ (hasDerivAt_const s e)
    rw [inner_zero_right, zero_add] at h1
    have h2 := (hasDerivAt_id s).const_mul ‖d‖
    rw [mul_one] at h2
    exact h1.add h2
  have mo : Monotone f := monotone_of_deriv_nonneg (fun s => (D s).differentiableAt) fun s => by
    rw [(D s).deriv]
    have := low_rate he t0 d (KK (s • (t • e + d)) u)
    linarith
  have m1 := mo (zero_le_one (α := ℝ))
  simp only [f, zero_smul, one_smul, KK_zero, mul_zero, mul_one, add_zero] at m1
  unfold dv; linarith

/-- The trajectory follows a kick field that is almost a nonnegative multiple of `e`. -/
theorem steer {g : B → E → E} {e : E} (he : ‖e‖ = 1) {ε : B → ℝ} (ε0 : ∀ b, 0 ≤ ε b) {x₀ : E} {ρ : ℝ}
    (hg : ∀ b y, ‖y - x₀‖ ≤ ρ → ∃ n : ℝ, 0 ≤ n ∧ ‖g b y - n • e‖ ≤ ε b) (T : List (Sub × B)) (hT : PosT T) :
    ∀ z : Phase E, ‖z.1 - x₀‖ + arcs T ≤ ρ → dv e (run g T z).2 ≤ dv e z.2 + ex (fun _ => 0) ε T ∧
      net T - ⟪(run g T z).1 - z.1, e⟫ ≤ net T * (dv e z.2 + ex (fun _ => 0) ε T) := by
  induction T with
  | nil => intro z _; simp [run, ex, net]
  | cons m T ih =>
    intro z h1
    have X0 := ex_nonneg (fun _ : B => le_refl (0:ℝ)) ε0 T
    have dz := dv_nonneg he z.2
    obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m
    · obtain ⟨a0, hT⟩ := hT
      have N0 := hT.net
      simp only [arcs, ex, net, abs_of_nonneg a0] at h1 ⊢
      have r1 : run g ((Sub.drift a, b) :: T) z = run g T (z.1 + a • (z.2 : E), z.2) := rfl
      rw [r1]
      have d : ‖z.1 + a • (z.2 : E) - x₀‖ ≤ ‖z.1 - x₀‖ + a := by
        have : z.1 + a • (z.2 : E) - x₀ = (z.1 - x₀) + a • (z.2 : E) := by abel
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg a0]
      obtain ⟨i1, i2⟩ := ih hT (z.1 + a • (z.2 : E), z.2) (by simp only; linarith)
      refine ⟨i1.trans (by simp only; linarith), ?_⟩
      have ei : ⟪(run g T (z.1 + a • (z.2 : E), z.2)).1 - z.1, e⟫ = ⟪(run g T (z.1 + a • (z.2 : E), z.2)).1 - (z.1 + a • (z.2 : E)), e⟫ + a * (1 - dv e z.2) := by
        have : (run g T (z.1 + a • (z.2 : E), z.2)).1 - z.1 = ((run g T (z.1 + a • (z.2 : E), z.2)).1 - (z.1 + a • (z.2 : E))) + a • (z.2 : E) := by abel
        rw [this, inner_add_left, real_inner_smul_left]; unfold dv; ring
      rw [ei]
      simp only at i2
      nlinarith [mul_nonneg a0 X0, mul_nonneg a0 a0, mul_nonneg N0 a0]
    · obtain ⟨a0, hT⟩ := hT
      have N0 := hT.net
      simp only [arcs, ex, net, abs_of_nonneg a0] at h1 ⊢
      have r1 : run g ((Sub.kick a, b) :: T) z = run g T (z.1, KK (a • g b z.1) z.2) := rfl
      rw [r1]
      obtain ⟨n, n0, hn⟩ := hg b z.1 (by have := arcs_nonneg T; linarith)
      have k : dv e (KK (a • g b z.1) z.2) ≤ dv e z.2 + a * ε b := by
        have e1 : a • g b z.1 = (a * n) • e + a • (g b z.1 - n • e) := by rw [smul_sub, smul_smul]; abel
        rw [e1]
        refine (kick_dv he (mul_nonneg a0 n0) _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg a0]; gcongr
      obtain ⟨i1, i2⟩ := ih hT (z.1, KK (a • g b z.1) z.2) h1
      simp only at i1 i2
      exact ⟨by linarith, i2.trans (mul_le_mul_of_nonneg_left (by linarith) N0)⟩

end moves

variable [FiniteDimensional ℝ E]

/-- The size of the kicks along a trajectory with bounded mean noise. -/
theorem ex_good {G Λ : E → ℝ} {C : ℝ} (hG : ∀ ζ, 2 * G ζ + Λ ζ ≤ C * (1 + ‖ζ‖)) (l : List Sub) {S N : ℝ} (S0 : 0 ≤ S) (C0 : 0 ≤ C) {K : ℕ} (K0 : 0 < K)
    {ω : Fin K → E} (hω : ∑ k, ‖ω k‖ ≤ N * K) : ex G Λ (moves (l.map (scale (S / K))) ω) ≤ S * (darc l + karc l * (C * (1 + N))) := by
  have K1 : (0:ℝ) < K := by exact_mod_cast K0
  have t0 : 0 ≤ S / K := by positivity
  have k0 := karc_nonneg l
  rw [(moves_ex G Λ l t0 K ω).1]
  have pt : ∀ k ∈ (Finset.univ : Finset (Fin K)), S / K * (darc l + karc l * (2 * G (ω k) + Λ (ω k))) ≤ S / K * (darc l + karc l * C) + S / K * (karc l * C) * ‖ω k‖ := fun k _ => by
    calc _ ≤ S / K * (darc l + karc l * (C * (1 + ‖ω k‖))) := by gcongr; exact hG _
      _ = _ := by ring
  refine (Finset.sum_le_sum pt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  calc (K:ℝ) * (S / K * (darc l + karc l * C)) + S / K * (karc l * C) * ∑ k, ‖ω k‖ ≤ (K:ℝ) * (S / K * (darc l + karc l * C)) + S / K * (karc l * C) * (N * K) := by gcongr
    _ = _ := by field_simp; ring

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ}

omit [Nontrivial E] in
/-- Near `x` the kick field is a nonnegative multiple of the score at `x`, up to a small term and the noise. -/
theorem near_dir (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls : ℝ} {sg : E → ℝ} (hsg : Lev sg sb Ls) {a : ℝ} (a0 : 0 ≤ a) (a2 : a ≤ 2) {x e : E}
    (se : ‖scr L x‖ • e = scr L x) (ζ y : E) (hy : ‖y - x‖ ≤ 1) :
    ‖gn (scr L) sg a ζ y - (a * (cod E : ℝ)⁻¹ * ‖scr L x‖) • e‖ ≤ 2 * (M + sb) * (1 + ‖ζ‖) := by
  have M0 := h.M0
  have c0 : (0:ℝ) ≤ (cod E : ℝ)⁻¹ := by positivity
  have c1 := cod_inv (E := E) hD
  have sb0 : 0 ≤ sb := (abs_nonneg _).trans (hsg.bd 0)
  have e1 : gn (scr L) sg a ζ y - (a * (cod E : ℝ)⁻¹ * ‖scr L x‖) • e = (a * (cod E : ℝ)⁻¹) • ((scr L y - scr L x) + sg y • ζ) := by
    rw [mul_smul, se, gn, ← smul_sub]; congr 1; abel
  have ac : a * (cod E : ℝ)⁻¹ ≤ 2 := by nlinarith
  have ac0 : 0 ≤ a * (cod E : ℝ)⁻¹ := mul_nonneg a0 c0
  have n1 : ‖(scr L y - scr L x) + sg y • ζ‖ ≤ (M + sb) * (1 + ‖ζ‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have t1 := h.lip y x
    have t2 : M * ‖y - x‖ ≤ M * 1 := by gcongr
    have t3 : |sg y| * ‖ζ‖ ≤ sb * ‖ζ‖ := by gcongr; exact hsg.bd y
    have t4 : 0 ≤ M * ‖ζ‖ := by positivity
    linarith
  rw [e1, norm_smul, Real.norm_of_nonneg ac0, mul_assoc 2]
  gcongr

/-- **Short trajectories with noise.** On the event that the mean size of the noise vectors is at most `N`, the discrete trajectory has the properties
`Short`, for every number of steps, every admissible noise level and every factor `a ∈ [0, 2]`, with common constants. -/
theorem noisy_short (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) {sb Ls N κ : ℝ} (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (N0 : 0 ≤ N) (κ0 : 0 < κ) : ∃ S₀ μ δ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧ 0 < μ ∧ 0 < δ ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ K : ℕ, 0 < K → ∀ sg : E → ℝ, Lev sg sb Ls →
      ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ ω : Fin K → E, ∑ k, ‖ω k‖ ≤ N * K → ∀ r : ℝ, Short (fun x u => nF (scr L) sg a l S K (x, (u, ω))) S κ r (μ * S) δ := by
  have m0 := h.m0
  have M0 := h.M0
  have k0 := karc_nonneg l
  have da : darc l = 1 := by rw [hl.dsum, hd]
  have c0 : (0:ℝ) ≤ (cod E : ℝ)⁻¹ := by positivity
  have c1 := cod_inv (E := E) hD
  obtain ⟨ν, hν⟩ : ∃ ν, ν = min 1 (m / (4 * M)) := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  have ν1 : ν ≤ 1 := by rw [hν]; exact min_le_left _ _
  have ν2 : ν ≤ m / (4 * M) := by rw [hν]; exact min_le_right _ _
  obtain ⟨r₀, hr⟩ : ∃ r₀, r₀ = max (max 1 (4 * b / m)) (max (‖scr L 0‖ / M) (1 / ν)) := ⟨_, rfl⟩
  have r1 : 1 ≤ r₀ := by rw [hr]; exact (le_max_left _ _).trans (le_max_left _ _)
  have r2 : 4 * b / m ≤ r₀ := by rw [hr]; exact (le_max_right _ _).trans (le_max_left _ _)
  have r3 : ‖scr L 0‖ / M ≤ r₀ := by rw [hr]; exact (le_max_left _ _).trans (le_max_right _ _)
  have r4 : 1 / ν ≤ r₀ := by rw [hr]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₁, C10, F₁⟩ := field_bd h hD (R := 5) (by norm_num) sb0 Ls0
  obtain ⟨C₂, C20, F₂⟩ := field_bd h hD (R := r₀ + 1) (by linarith) sb0 Ls0
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = darc l + karc l * (3 * C₁ * (1 + N)) := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂, Q₂ = darc l + karc l * (2 * C₂ * (1 + N)) := ⟨_, rfl⟩
  obtain ⟨Q₃, hQ₃⟩ : ∃ Q₃, Q₃ = darc l + karc l * (2 * (M + sb) * (1 + N)) := ⟨_, rfl⟩
  have Q10 : 0 < Q₁ := by rw [hQ₁, da]; positivity
  have Q20 : 0 < Q₂ := by rw [hQ₂, da]; positivity
  have Q30 : 0 < Q₃ := by rw [hQ₃, da]; positivity
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = min (min 1 (κ / (Q₁ * exp Q₁))) (min (1 / (16 * Q₂)) (ν ^ 2 / (64 * Q₃))) := ⟨_, rfl⟩
  have b1 : S₀ ≤ 1 := by rw [hS₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : S₀ ≤ κ / (Q₁ * exp Q₁) := by rw [hS₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have b3 : S₀ ≤ 1 / (16 * Q₂) := by rw [hS₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have b4 : S₀ ≤ ν ^ 2 / (64 * Q₃) := by rw [hS₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨S₀, ν / 4, min (1 / 16) (ν / 8), by rw [hS₀]; positivity, b1, by positivity, by positivity, fun S S0 hS K hK sg hsg a a0 a2 ω hω r => ?_⟩
  have S1 : S ≤ 1 := hS.trans b1
  have K1 : (0:ℝ) < K := by exact_mod_cast hK
  have t0 : 0 ≤ S / K := by positivity
  have q1 : S * (Q₁ * exp Q₁) ≤ κ := by have := hS.trans b2; rwa [le_div_iff₀ (by positivity)] at this
  have q2 : S * Q₂ ≤ 1 / 16 := by have := hS.trans b3; rw [le_div_iff₀ (by positivity)] at this; linarith
  have q3 : S * Q₃ ≤ ν ^ 2 / 64 := by have := hS.trans b4; rw [le_div_iff₀ (by positivity)] at this; linarith
  have Qe : S * Q₁ ≤ S * (Q₁ * exp Q₁) := by gcongr; exact le_mul_of_one_le_right Q10.le (one_le_exp Q10.le)
  -- the trajectory
  obtain ⟨T, hT⟩ : ∃ T, T = moves (l.map (scale (S / K))) ω := ⟨_, rfl⟩
  have PT : PosT T := by rw [hT]; exact posT_moves hl t0 K ω
  have aT : arcs T = S := by rw [hT, (moves_ex (fun _ : E => (0:ℝ)) (fun _ => 0) l t0 K ω).2.1, da]; field_simp
  have nT : net T = S := by rw [hT, (moves_ex (fun _ : E => (0:ℝ)) (fun _ => 0) l t0 K ω).2.2, hd]; field_simp
  have eX : ∀ (x : E) (u : Dir E), nF (scr L) sg a l S K (x, (u, ω)) = (run (gn (scr L) sg a) T (x, u)).1 := fun x u => by rw [hT]; rfl
  have G₁ := fun ζ => F₁ sg hsg.bd hsg.lip a a0 a2 ζ
  have G₂ := fun ζ => F₂ sg hsg.bd hsg.lip a a0 a2 ζ
  have p1 : ∀ ζ : E, 0 ≤ C₁ * (1 + ‖ζ‖) := fun ζ => by positivity
  have p2 : ∀ ζ : E, 0 ≤ C₂ * (1 + ‖ζ‖) := fun ζ => by positivity
  have E₁ : ex (fun ζ : E => C₁ * (1 + ‖ζ‖)) (fun ζ => C₁ * (1 + ‖ζ‖)) T ≤ S * Q₁ := by
    rw [hT, hQ₁]; exact ex_good (fun ζ => by linarith) l S0.le (by positivity) hK hω
  have E₁' : ex (fun ζ : E => C₁ * (1 + ‖ζ‖)) (fun _ => 0) T ≤ S * Q₁ := by
    rw [hT, hQ₁]; exact ex_good (fun ζ => by have := p1 ζ; linarith) l S0.le (by positivity) hK hω
  have E₂ : ex (fun ζ : E => C₂ * (1 + ‖ζ‖)) (fun _ => 0) T ≤ S * Q₂ := by
    rw [hT, hQ₂]; exact ex_good (fun ζ => by linarith) l S0.le (by positivity) hK hω
  have E₃ : ex (fun _ : E => (0:ℝ)) (fun ζ => 2 * (M + sb) * (1 + ‖ζ‖)) T ≤ S * Q₃ := by
    rw [hT, hQ₃]; exact ex_good (fun ζ => by linarith) l S0.le (by positivity) hK hω
  have ms : Measurable (scr L) := h.contScr.continuous.measurable
  refine ⟨(meas_nF ms hsg.meas a l S K).comp (f := fun p : E × Dir E => (p.1, (p.2, ω))) (by fun_prop), fun x u hx => ?_, fun x x' u u' hx hx' => ?_, fun x _ => ?_⟩
  · -- close to a straight line
    rw [eX]
    have s := (straight p1 (x₀ := 0) (ρ := 5) (fun ζ y hy => (G₁ ζ).1 y (by rwa [sub_zero] at hy)) T (x, u) (by rw [sub_zero, aT]; simp only; linarith)).2
    rw [aT, nT] at s
    refine s.trans ?_
    rw [mul_comm]
    gcongr
    exact E₁'.trans (Qe.trans q1)
  · -- differences
    rw [eX, eX]
    have s := (run_dev p1 p1 (x₀ := 0) (ρ := 5) (fun ζ y hy => (G₁ ζ).1 y (by rwa [sub_zero] at hy)) (fun ζ y y' _ _ => (G₁ ζ).2 y y') T (x, u) (x', u')
      (by rw [sub_zero, aT]; simp only; linarith) (by rw [sub_zero, aT]; simp only; linarith)).2.1
    rw [aT, nT] at s
    refine s.trans ?_
    have SQ0 : 0 ≤ S * Q₁ := by positivity
    have ee : exp (ex (fun ζ : E => C₁ * (1 + ‖ζ‖)) (fun ζ => C₁ * (1 + ‖ζ‖)) T) - 1 ≤ κ := by
      have a1 := exp_sub_one (S * Q₁)
      rw [abs_of_nonneg SQ0] at a1
      have a2 : exp (S * Q₁) ≤ exp Q₁ := exp_le_exp.mpr (mul_le_of_le_one_left Q10.le S1)
      calc _ ≤ exp (S * Q₁) - 1 := by linarith [exp_le_exp.mpr E₁]
        _ ≤ S * Q₁ * exp (S * Q₁) := (le_abs_self _).trans a1
        _ ≤ S * Q₁ * exp Q₁ := by gcongr
        _ ≤ κ := by linarith
    have n0 := norm_nonneg (x - x')
    have n1 := norm_nonneg ((u : E) - u')
    have e0 : 0 ≤ exp (ex (fun ζ : E => C₁ * (1 + ‖ζ‖)) (fun ζ => C₁ * (1 + ‖ζ‖)) T) - 1 := by
      have := one_le_exp (ex_nonneg p1 p1 T); linarith
    calc S * ((exp (ex (fun ζ : E => C₁ * (1 + ‖ζ‖)) (fun ζ => C₁ * (1 + ‖ζ‖)) T) - 1) * (‖x - x'‖ + ‖(u : E) - u'‖)) ≤ S * (κ * (‖x - x'‖ + ‖(u : E) - u'‖)) := by gcongr
      _ = κ * (S * ‖x - x'‖ + S * ‖(u : E) - u'‖) := by ring
      _ ≤ κ * (1 * ‖x - x'‖ + S * ‖(u : E) - u'‖) := by gcongr
      _ = _ := by ring
  · -- inwards
    rcases le_total r₀ ‖x‖ with hx0 | hx0
    · have x0 : 0 < ‖x‖ := by linarith
      obtain ⟨f1, f2⟩ := far h (r1.trans hx0) (by have := r2.trans hx0; rwa [div_le_iff₀ m0] at this) (by have := r3.trans hx0; rwa [div_le_iff₀ M0] at this) ν0 ν2
      have sn : 0 < ‖scr L x‖ := lt_of_lt_of_le (by positivity) f1
      let e : Dir E := ⟨‖scr L x‖⁻¹ • scr L x, by simp [norm_smul, inv_mul_cancel₀ sn.ne']⟩
      have he : ‖(e : E)‖ = 1 := norm_dir e
      have se : ‖scr L x‖ • (e : E) = scr L x := by
        change ‖scr L x‖ • (‖scr L x‖⁻¹ • scr L x) = scr L x
        rw [smul_smul, mul_inv_cancel₀ sn.ne', one_smul]
      refine ⟨e, fun u hu => le_max_of_le_right ?_⟩
      have hu8 : ‖(u : E) - e‖ ≤ ν / 8 := hu.trans (min_le_right _ _)
      have dvu : dv (e : E) u ≤ ν ^ 2 / 64 := by
        have : ‖(u : E) - e‖ ^ 2 = 2 * dv (e : E) u := by rw [norm_sub_sq_real, norm_dir, norm_dir]; unfold dv; ring
        have : ‖(u : E) - e‖ ^ 2 ≤ (ν / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu8 2
        nlinarith
      have st := (steer he (g := gn (scr L) sg a) (ε := fun ζ => 2 * (M + sb) * (1 + ‖ζ‖)) (fun ζ => by positivity) (x₀ := x) (ρ := S) (fun ζ y hy =>
        ⟨a * (cod E : ℝ)⁻¹ * ‖scr L x‖, mul_nonneg (mul_nonneg a0 c0) (norm_nonneg _), near_dir h hD hsg a0 a2 se ζ y (hy.trans S1)⟩) T PT (x, u) (by rw [sub_self, norm_zero, zero_add, aT])).2
      rw [nT, ← eX] at st
      have dl : ‖nF (scr L) sg a l S K (x, (u, ω)) - x‖ ≤ S := by
        have := nF_path (s := scr L) (sg := sg) (a := a) l S0.le K (x, (u, ω)); rwa [da, mul_one] at this
      have sh := shorten (x := x) he S0 ν0 ν1 (by
        refine le_trans ?_ (r4.trans hx0); gcongr) f2 dl (st.trans (by
          have : dv (e : E) u + ex (fun _ : E => (0:ℝ)) (fun ζ => 2 * (M + sb) * (1 + ‖ζ‖)) T ≤ ν ^ 2 / 32 := by simp only at *; linarith
          calc _ ≤ S * (ν ^ 2 / 32) := by gcongr
            _ = _ := by ring))
      rw [add_sub_cancel] at sh
      linarith
    · obtain ⟨e, he⟩ := BiasShoot.direction x
      refine ⟨-e, fun u hu => ?_⟩
      have p := (straight p2 (x₀ := 0) (ρ := r₀ + 1) (fun ζ y hy => (G₂ ζ).1 y (by rwa [sub_zero] at hy)) T (x, u) (by rw [sub_zero, aT]; simp only; linarith)).2
      rw [aT, nT, ← eX] at p
      have g : ‖nF (scr L) sg a l S K (x, (u, ω)) - x - S • (u : E)‖ ≤ 1 / 16 * S := by
        refine p.trans ?_
        rw [mul_comm]; gcongr; exact E₂.trans q2
      have w : ‖x - S • (e : E)‖ = |‖x‖ - S| := by
        conv_lhs => rw [he]
        rw [← sub_smul, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
      have hu' : ‖(u : E) + e‖ ≤ 1 / 16 := by
        have : (u : E) - ((-e : Dir E) : E) = u + e := by change (u : E) - (-(e : E)) = _; abel
        rw [this] at hu; exact hu.trans (min_le_left _ _)
      have n : ‖nF (scr L) sg a l S K (x, (u, ω))‖ ≤ ‖nF (scr L) sg a l S K (x, (u, ω)) - x - S • (u : E)‖ + ‖x - S • (e : E)‖ + ‖S • ((u : E) + e)‖ := by
        calc ‖nF (scr L) sg a l S K (x, (u, ω))‖ = ‖(nF (scr L) sg a l S K (x, (u, ω)) - x - S • (u : E)) + (x - S • (e : E)) + S • ((u : E) + e)‖ := by congr 1; module
          _ ≤ _ := norm_add₃_le
      rw [norm_smul, Real.norm_of_nonneg S0.le, w] at n
      have w2 : S * ‖(u : E) + e‖ ≤ S * (1 / 16) := by gcongr
      rcases le_total S ‖x‖ with hs | hs
      · rw [abs_of_nonneg (by linarith)] at n
        refine le_max_of_le_right ?_
        have : ν / 4 * S ≤ 1 / 4 * S := by gcongr
        linarith
      · rw [abs_of_nonpos (by linarith)] at n
        exact le_max_of_le_left (by linarith [norm_nonneg x])

end RTS.GapNoisePath
