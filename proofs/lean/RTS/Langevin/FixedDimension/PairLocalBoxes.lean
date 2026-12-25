import RTS.Langevin.FixedDimension.AngleRadiusCoordinates
import RTS.Langevin.FixedDimension.ControlledPaths
/-!
# The pair chain satisfies the local bounds on boxes away from the poles (part of `res:finiteD`(i))

On `{|ψ| ≤ ψ₂, R_a ≤ R ≤ R_b}` with `ψ₂ < π/2` and `R_a > 0` the functions `F` and `H` of the coordinates `(ψ, R)` satisfy
`FinDPath.Loc`, and the formula for one step holds for all small `h` and all small noises (`loc_coord`).
-/
open Real
open scoped RealInnerProductSpace

namespace RTS.FinDLoc
open Sampler AvgKick FinDCoord FinDPath FinDSmooth

/-- States with bounded angle and squared radius. -/
def box (ψ₂ Ra Rb : ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ ψ₂ ∧ Ra ≤ p.2 ∧ p.2 ≤ Rb}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem cos_box {ψ ψ₂ : ℝ} (h2 : ψ₂ < π / 2) (h : |ψ| ≤ ψ₂) : cos ψ₂ ≤ cos ψ ∧ 0 < cos ψ₂ ∧ -(π / 2) < ψ ∧ ψ < π / 2 := by
  have h0 : 0 ≤ ψ₂ := (abs_nonneg _).trans h
  have := pi_pos
  obtain ⟨a, b⟩ := abs_le.mp h
  refine ⟨?_, cos_pos_of_mem_Ioo ⟨by linarith, h2⟩, by linarith, by linarith⟩
  rw [← cos_abs ψ]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h

theorem loc_coord {u n : Dir E} (hun : ⟪(u : E), (n : E)⟫ = 0) (κ : ℝ) {ψ₂ Ra Rb : ℝ} (h1 : 0 ≤ ψ₂) (h2 : ψ₂ < π / 2)
    (Ra0 : 0 < Ra)
    (hab : Ra ≤ Rb) : ∃ c C δ, 0 < c ∧ c ≤ Ra ∧ Loc (box ψ₂ Ra Rb) (Fc c κ u n) (Hc c κ u n) C δ ∧
      ∀ h, 0 ≤ h → h ≤ δ → ∀ p ∈ box ψ₂ Ra Rb, ∀ η : E, ‖η‖ ≤ δ → c ≤ Gc c κ u n (h, p, η) := by
  have k0 : 0 < cos ψ₂ := (cos_box (ψ := ψ₂) h2 (by rw [abs_of_nonneg h1])).2.1
  obtain ⟨c, hc⟩ : ∃ c, c = Ra * cos ψ₂ ^ 2 / 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have cR : c ≤ Ra := by
    have : cos ψ₂ ^ 2 ≤ 1 := cos_sq_le_one _
    rw [hc]; nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ψ₂ + Rb := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; linarith
  have nK : ∀ p ∈ box ψ₂ Ra Rb, ‖p‖ ≤ ρ := fun p hp => by
    rw [Prod.norm_def, norm_eq_abs, norm_eq_abs]
    refine max_le (hp.1.trans (by rw [hρ]; linarith)) ?_
    rw [abs_of_nonneg (Ra0.le.trans hp.2.1), hρ]; linarith [hp.2.2]
  -- on the box
  have bx : ∀ p ∈ box ψ₂ Ra Rb, c ≤ p.2 ∧ 2 * c ≤ p.2 * cos p.1 ^ 2 ∧ -(π / 2) < p.1 ∧ p.1 < π / 2 ∧ cos ψ₂ ≤ cos p.1 :=
      fun p hp => by
    obtain ⟨a1, a2, a3, a4⟩ := cos_box h2 hp.1
    refine ⟨cR.trans hp.2.1, ?_, a3, a4, a1⟩
    have : cos ψ₂ ^ 2 ≤ cos p.1 ^ 2 := pow_le_pow_left₀ a2.le a1 2
    have hp2 := hp.2.1
    have hp0 := Ra0.le.trans hp2
    calc 2 * c = Ra * cos ψ₂ ^ 2 := by rw [hc]; ring
      _ ≤ _ := by gcongr
  obtain ⟨C1, C10, f1⟩ := small_lip (contDiff_Fc (κ := κ) (u := u) (n := n) c0 (k := 3)) nK
    (fun p hp => F_zero hun c0 (bx p hp).1 (by linarith [(bx p hp).2.1]) (bx p hp).2.2.1 (bx p hp).2.2.2.1)
    (fun p hp η => F_der hun c0 (bx p hp).1 (by linarith [(bx p hp).2.1]) (bx p hp).2.2.1 (bx p hp).2.2.2.1 η)
  obtain ⟨B, B0, b1, -, b3⟩ := lin (contDiff_Hc (κ := κ) (u := u) (n := n) c0 (k := 2)) (ρ + 1)
  obtain ⟨B', B0', b1', b2'⟩ := c1_ball (contDiff_Hc (κ := κ) (u := u) (n := n) c0 (k := 1)) (ρ + 1)
  obtain ⟨A, A0, -, a2⟩ := c1_ball (contDiff_Gc (κ := κ) (u := u) (n := n) c0 (k := 1)) (ρ + 1)
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * √Ra * cos ψ₂ := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; have := sqrt_pos.mpr Ra0; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + C1 + B * (5 + 4 * ρ) + B' + 1 / a + 2 * √Rb := ⟨_, rfl⟩
  have m1 : 0 ≤ B * (5 + 4 * ρ) := by positivity
  have m2 : 0 < 1 / a := by positivity
  have m3 := sqrt_nonneg Rb
  have CC1 : C1 ≤ C := by rw [hC]; linarith
  have CB : B * (5 + 4 * ρ) ≤ C := by rw [hC]; linarith
  have CB' : B' ≤ C := by rw [hC]; linarith
  have CG1 : 1 ≤ C := by rw [hC]; linarith
  have C0 : 0 < C := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (c / (A + 1)) := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; positivity
  have d1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have d2 : A * δ ≤ c := by
    have : δ ≤ c / (A + 1) := by rw [hδ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have ib : ∀ h, 0 ≤ h → h ≤ δ → ∀ p ∈ box ψ₂ Ra Rb, ∀ η : E, ‖η‖ ≤ δ → ‖((h, p, η) : ℝ × (ℝ × ℝ) × E)‖ ≤ ρ + 1 :=
      fun h h0 hd p hp η he =>
    in_ball h0 (hd.trans d1) (nK p hp) (he.trans d1)
  have iz : ∀ p ∈ box ψ₂ Ra Rb, ‖((0, p, 0) : ℝ × (ℝ × ℝ) × E)‖ ≤ ρ + 1 := fun p hp =>
      in_ball le_rfl zero_le_one (nK p hp) (by simp)
  have dz : ∀ h, 0 ≤ h → ∀ (p p₀ : ℝ × ℝ) (η : E), ‖((h, p, η) : ℝ × (ℝ × ℝ) × E) - (0, p₀, 0)‖ ≤ h + ‖η‖ + ‖p - p₀‖ :=
      fun h h0 p p₀ η => by
    have e : ((h, p, η) : ℝ × (ℝ × ℝ) × E) - (0, p₀, 0) = (h, p - p₀, η) := by ext <;> simp
    rw [e, nz, abs_of_nonneg h0]
    have := norm_nonneg η
    have := norm_nonneg (p - p₀)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have dd : ∀ (h : ℝ) (p p' : ℝ × ℝ) (η η' : E), ((h, p, η) : ℝ × (ℝ × ℝ) × E) - (h, p', η') = (0, p - p', η - η') :=
      fun h p p' η η' => by
    ext <;> simp
  have nd : ∀ (p p' : ℝ × ℝ) (η η' : E), ‖((0, p - p', η - η') : ℝ × (ℝ × ℝ) × E)‖ ≤ ‖p - p'‖ + ‖η - η'‖ := fun p p' η η' => by
    have := norm_nonneg (η - η')
    have := norm_nonneg (p - p')
    rw [nz, abs_zero]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have H0 : ∀ p ∈ box ψ₂ Ra Rb, Hc c κ u n (0, p, 0) = 2 * √p.2 * sin p.1 := fun p hp => by
    rw [show p = (p.1, p.2) from rfl, H_zero hun, rt_eq c0 (bx p hp).1]
  refine ⟨c, C, δ, c0, cR, ⟨CG1, d0, d1, fun h h0 hd p hp η he => ?_, fun h h0 hd p hp p' hp' η η' he he' => ?_,
    fun h h0 hd p₀ hp₀ p hp p' hp' η η' he he' => ?_, fun h h0 hd p₀ hp₀ p hp η he => ?_, fun h h0 hd p hp η he => ?_,
    fun h h0 hd p hp p' hp' η η' he he' => ?_, fun p hp => ?_⟩, fun h h0 hd p hp η he => ?_⟩
  · exact (f1 h h0 (hd.trans d1) p hp η (he.trans d1)).1.trans (by gcongr)
  · refine ((f1 h h0 (hd.trans d1) p hp η (he.trans d1)).2 p' hp' η' (he'.trans d1)).trans (by gcongr)
  · have e := b3 (h, p, η) (h, p', η') (0, p₀, 0) (ib h h0 hd p hp η he) (ib h h0 hd p' hp' η' he') (iz p₀ hp₀)
    rw [dd] at e
    have sp : ((0, p - p', η - η') : ℝ × (ℝ × ℝ) × E) = (p.1 - p'.1) • (0, (1, 0), 0) + (p.2 - p'.2) • (0, (0, 1), 0) +
        (0, 0, η - η') := by
      ext <;> simp
    have e1 : fderiv ℝ (Hc c κ u n) (0, p₀, 0) (0, p - p', η - η') = 2 * √p₀.2 * cos p₀.1 * (p.1 - p'.1) +
        (p.2 - p'.2) * fderiv ℝ (Hc c κ u n) (0, p₀, 0) (0, (0, 1), 0) + fderiv ℝ (Hc c κ u n) (0, p₀, 0) (0, 0, η - η') := by
      have : fderiv ℝ (Hc c κ u n) (0, p₀, 0) (0, (1, 0), 0) = 2 * √p₀.2 * cos p₀.1 := by
        rw [show p₀ = (p₀.1, p₀.2) from rfl, H_der hun c0, rt_eq c0 (bx p₀ hp₀).1]
      rw [sp, map_add, map_add, map_smul, map_smul, this, smul_eq_mul, smul_eq_mul]; ring
    have e2 : |fderiv ℝ (Hc c κ u n) (0, p₀, 0) (0, (0, 1), 0)| ≤ B := by
      refine ((fderiv ℝ (Hc c κ u n) (0, p₀, 0)).le_opNorm _).trans ?_
      have : ‖((0, (0, 1), 0) : ℝ × (ℝ × ℝ) × E)‖ = 1 := by rw [nz]; simp [Prod.norm_def]
      rw [this, mul_one]; exact b1 _ (iz p₀ hp₀)
    have e3 : |fderiv ℝ (Hc c κ u n) (0, p₀, 0) (0, 0, η - η')| ≤ B * ‖η - η'‖ := by
      refine ((fderiv ℝ (Hc c κ u n) (0, p₀, 0)).le_opNorm _).trans ?_
      have : ‖((0, 0, η - η') : ℝ × (ℝ × ℝ) × E)‖ = ‖η - η'‖ := by rw [nz]; simp
      rw [this]; gcongr; exact b1 _ (iz p₀ hp₀)
    rw [e1] at e
    have g1 := dz h h0 p p₀ η
    have g2 := dz h h0 p' p₀ η'
    have pp : ‖p - p'‖ ≤ |p.1 - p'.1| + |p.2 - p'.2| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, norm_eq_abs, norm_eq_abs]
      exact max_le (by linarith [abs_nonneg (p.2 - p'.2)]) (by linarith [abs_nonneg (p.1 - p'.1)])
    have g3 := (nd p p' η η').trans (add_le_add pp le_rfl)
    obtain ⟨X, hX⟩ : ∃ X, X = h + ‖η‖ + ‖η'‖ + ‖p - p₀‖ + ‖p' - p₀‖ := ⟨_, rfl⟩
    have q1 : ‖p - p₀‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith [nK p hp, nK p₀ hp₀])
    have q2 : ‖p' - p₀‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith [nK p' hp', nK p₀ hp₀])
    have w0 := norm_nonneg η
    have w1 := norm_nonneg η'
    have w2 := norm_nonneg (p - p₀)
    have w3 := norm_nonneg (p' - p₀)
    have X0 : 0 ≤ X := by rw [hX]; positivity
    have g4 : ‖((h, p, η) : ℝ × (ℝ × ℝ) × E) - (0, p₀, 0)‖ + ‖((h, p', η') : ℝ × (ℝ × ℝ) × E) - (0, p₀, 0)‖ ≤
        min (2 * X) (4 + 4 * ρ) := by
      refine le_min (by rw [hX]; linarith) ?_
      linarith
    have g5 : B * (‖((h, p, η) : ℝ × (ℝ × ℝ) × E) - (0, p₀, 0)‖ + ‖((h, p', η') : ℝ × (ℝ × ℝ) × E) - (0, p₀, 0)‖) *
        ‖((0, p - p', η - η') : ℝ × (ℝ × ℝ) × E)‖ ≤ B * (2 * X * |p.1 - p'.1| + (4 + 4 * ρ) * (|p.2 - p'.2| + ‖η - η'‖)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ B0
      calc _ ≤ min (2 * X) (4 + 4 * ρ) * (|p.1 - p'.1| + |p.2 - p'.2| + ‖η - η'‖) :=
            mul_le_mul g4 g3 (norm_nonneg _) (by positivity)
        _ = min (2 * X) (4 + 4 * ρ) * |p.1 - p'.1| + min (2 * X) (4 + 4 * ρ) * (|p.2 - p'.2| + ‖η - η'‖) := by ring
        _ ≤ _ := by gcongr <;> first | exact min_le_left _ _ | exact min_le_right _ _
    rw [← hX]
    have e4 : |(p.2 - p'.2) * fderiv ℝ (Hc c κ u n) (0, p₀, 0) (0, (0, 1), 0)| ≤ |p.2 - p'.2| * B := by rw [abs_mul]; gcongr
    obtain ⟨u1, u2⟩ := abs_le.mp (e.trans g5)
    obtain ⟨u3, u4⟩ := abs_le.mp e3
    obtain ⟨u5, u6⟩ := abs_le.mp e4
    have v1 : B * (5 + 4 * ρ) * (|p.2 - p'.2| + ‖η - η'‖ + X * |p.1 - p'.1|) ≤ C * (|p.2 - p'.2| + ‖η - η'‖ + X * |p.1 - p'.1|) :=
        by gcongr
    have v2 : 0 ≤ B * (3 + 4 * ρ) * (X * |p.1 - p'.1|) := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have e := b2' (h, p, η) (0, p₀, 0) (ib h h0 hd p hp η he) (iz p₀ hp₀)
    rw [H0 p₀ hp₀, norm_eq_abs] at e
    exact e.trans (mul_le_mul CB' (dz h h0 p p₀ η) (norm_nonneg _) C0.le)
  · exact (b1' _ (ib h h0 hd p hp η he)).trans CB'
  · have e := b2' (h, p, η) (h, p', η') (ib h h0 hd p hp η he) (ib h h0 hd p' hp' η' he')
    rw [dd, norm_eq_abs] at e
    exact e.trans (mul_le_mul CB' (nd p p' η η') (norm_nonneg _) C0.le)
  · obtain ⟨-, -, -, -, k1⟩ := bx p hp
    have s1 : √Ra ≤ √p.2 := sqrt_le_sqrt hp.2.1
    have s2 : √p.2 ≤ √Rb := sqrt_le_sqrt hp.2.2
    have s3 := sqrt_nonneg Ra
    constructor
    · have : a ≤ 2 * √p.2 * cos p.1 := by rw [ha]; gcongr
      refine le_trans ?_ this
      rw [div_le_iff₀ C0]
      have : 1 / a ≤ C := by rw [hC]; linarith
      rwa [div_le_iff₀' a0] at this
    · have k2 := k0.le.trans k1
      have : 2 * √p.2 * cos p.1 ≤ 2 * √Rb * 1 := by gcongr; exact cos_le_one _
      refine this.trans ?_
      rw [hC]; linarith
  · have e := a2 (h, p, η) (0, p, 0) (ib h h0 hd p hp η he) (iz p hp)
    have e0 : Gc c κ u n (0, p, 0) = p.2 * cos p.1 ^ 2 := by
      rw [show p = (p.1, p.2) from rfl, G_zero hun, rt_eq c0 (bx p hp).1, sq_sqrt (Ra0.le.trans hp.2.1)]
    have e1 : ‖((h, p, η) : ℝ × (ℝ × ℝ) × E) - (0, p, 0)‖ ≤ δ := by
      have : ((h, p, η) : ℝ × (ℝ × ℝ) × E) - (0, p, 0) = (h, 0, η) := by ext <;> simp
      rw [this, nz, abs_of_nonneg h0, norm_zero]
      exact max_le hd (max_le d0.le he)
    rw [e0, norm_eq_abs] at e
    have := (abs_le.mp (e.trans ((mul_le_mul_of_nonneg_left e1 A0).trans d2))).1
    linarith [(bx p hp).2.1]

end RTS.FinDLoc
