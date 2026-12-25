import RTS.Concentration.LimitMap.LimitMapFixedPoint
import RTS.Concentration.LimitMap.CircularOrbitContraction
import RTS.Concentration.LimitMap.CleanFixedOrbit

/-!
# The radius of the noisy circular orbit (paper: `res:finiteD`(ii), `res:tempering`(ii), `thm:limit-chain`(ii))

At the fixed point `(R, 0)` of the limit map, `R` solves `R a₁(x) + (s/2) a₂(x) + (h²/2) a₁(x) = cosh √x` with
`x = h²(R + h²/4) + s` and `s = σ²h²` (`fixed_iff`). For small `t = h²` and `s` the solution near `1` exists, is unique, and
equals the polynomial `PP3 t s` up to `C (t + s)⁴` (`radius`).
-/

open Real Set Filter Topology

namespace RTS.RadiusSeries

open LyapunovStep LocalContraction

/-- The argument of `cosh √·` at the state `(R, 0)`, with `t = h²`. -/
noncomputable def xR (t s R : ℝ) : ℝ := t * (R + t / 4) + s

/-- The fixed-point equation of the limit map at `(R, 0)`. -/
noncomputable def EE (t s R : ℝ) : ℝ :=
  R * a1 (xR t s R) + s / 2 * a2 (xR t s R) + t / 2 * a1 (xR t s R) - cosh √(xR t s R)

/-- The expansion of the radius through third order. -/
noncomputable def PP3 (t s : ℝ) : ℝ := 1 - t / 6 + s / 12 + t ^ 2 / 180 + t * s / 240 - s ^ 2 / 720 + t ^ 3 / 3780 -
  s * t ^ 2 / 60480 - s ^ 2 * t / 4032 + s ^ 3 / 30240

noncomputable def q0 (t s : ℝ) : ℝ :=
  1/1028958207782400000*t^11*s^0 + 1/12249502473600000*t^10*s^0 + 11/2333238566400000*t^9*s^0 +
    871/5444223321600000*t^8*s^0 + 1019/259248729600000*t^7*s^0 + 187/2469035520000*t^6*s^0 +
    3509/2880541440000*t^5*s^0 + 601/39191040000*t^4*s^0 + 523/3429216000*t^3*s^0 + 631/571536000*t^2*s^0 +
    11/1360800*t^1*s^0 + 1/56700*t^0*s^0

noncomputable def q1 (t s : ℝ) : ℝ :=
  (-1/4115832831129600000)*t^11*s^0 + 1/21776893286400000*t^10*s^0 + 1199/261322719436800000*t^9*s^0 +
    2333/8710757314560000*t^8*s^0 + 1361/153628876800000*t^7*s^0 + 28589/138265989120000*t^6*s^0 +
    111551/30725775360000*t^5*s^0 + 56963/1097349120000*t^4*s^0 + 124969/219469824000*t^3*s^0 +
    12133/2612736000*t^2*s^0 + 349/14515200*t^1*s^0 + 83/725760*t^0*s^0

noncomputable def q2 (t s : ℝ) : ℝ :=
  (-53/14634072288460800000)*t^11*s^0 + (-817/3135872633241600000)*t^10*s^0 +
    (-15899/1393721170329600000)*t^9*s^0 + (-101287/464573723443200000)*t^8*s^0 +
    (-12193/66367674777600000)*t^7*s^0 + 73/752467968000*t^6*s^0 + 31163/10534551552000*t^5*s^0 +
    16069/292626432000*t^4*s^0 + 39793/54867456000*t^3*s^0 + 31261/4572288000*t^2*s^0 + 7/172800*t^1*s^0 +
    13/86400*t^0*s^0

noncomputable def q3 (t s : ℝ) : ℝ :=
  1231/1053653204769177600000*t^11*s^0 + (-5437/50173962131865600000)*t^10*s^0 +
    (-130771/13379723235164160000)*t^9*s^0 + (-2655337/5574884681318400000)*t^8*s^0 +
    (-423547/37924385587200000)*t^7*s^0 + (-32539/210691031040000)*t^6*s^0 + (-659/752467968000)*t^5*s^0 +
    697/87787929600*t^4*s^0 + 32909/109734912000*t^3*s^0 + 4027/1016064000*t^2*s^0 + 127/4354560*t^1*s^0 +
    139/1814400*t^0*s^0

noncomputable def q4 (t s : ℝ) : ℝ :=
  336577/67433805105227366400000*t^11*s^0 + (-11243/5619483758768947200000)*t^10*s^1 +
    6961/22299538725273600000*t^10*s^0 + (-14071/4816700364659097600000)*t^9*s^2 +
    1037/14335417751961600000*t^9*s^1 + 389899/38227780671897600000*t^9*s^0 +
    8231/5619483758768947200000*t^8*s^3 + (-113/682638940569600000)*t^8*s^2 + 5491/849506237153280000*t^8*s^1 +
    80737/1061882796441600000*t^8*s^0 + 11243/22477935035075788800000*t^7*s^4 + (-1/1858294893772800000)*t^7*s^3 +
    (-53659/12742593557299200000)*t^7*s^2 + 631/2407897497600000*t^7*s^1 + (-31/8599633920000)*t^7*s^0 +
    (-3221/8429225638153420800000)*t^6*s^5 + 2099/66898616175820800000*t^6*s^4 +
    (-14233/12742593557299200000)*t^6*s^3 + (-12059/637129677864960000)*t^6*s^2 + 25883/6320730931200000*t^6*s^1 +
    (-1261/10534551552000)*t^6*s^0 + 671/8429225638153420800000*t^5*s^6 + (-923/100347924263731200000)*t^5*s^5 +
    6673/8919815490109440000*t^5*s^4 + (-945431/22299538725273600000)*t^5*s^3 + 1147/1185137049600000*t^5*s^2 +
    2837/105345515520000*t^5*s^1 + (-31/16257024000)*t^5*s^0 + (-1/140487093969223680000)*t^4*s^7 +
    17/16724654043955200000*t^4*s^6 + (-7523/66898616175820800000)*t^4*s^5 + 1/89616844800000*t^4*s^4 +
    (-17713/29496744345600000)*t^4*s^3 + 103/4938071040000*t^4*s^2 + (-5927/26336378880000)*t^4*s^1 +
    (-3649/219469824000)*t^4*s^0 + 1/4214612819076710400000*t^3*s^8 + (-1/25086981065932800000)*t^3*s^7 +
    179/33449308087910400000*t^3*s^6 + (-5207/5574884681318400000)*t^3*s^5 + 9683/132735349555200000*t^3*s^4 +
    (-641/126414618624000)*t^3*s^3 + 12281/52672757760000*t^3*s^2 + (-3653/731566080000)*t^3*s^1 +
    (-887/15676416000)*t^3*s^0 + 1/46457372344320000*t^2*s^6 + (-1/414797967360000)*t^2*s^5 +
    103/368709304320000*t^2*s^4 + (-487/18435465216000)*t^2*s^3 + 751/627056640000*t^2*s^2 +
    (-641/14631321600)*t^2*s^1 + 727/1524096000*t^2*s^0 + 1/1536288768000*t^1*s^4 + (-1/27433728000)*t^1*s^3 +
    473/109734912000*t^1*s^2 + (-3337/18289152000)*t^1*s^1 + 67/14515200*t^1*s^0 + 1/152409600*t^0*s^2 +
    83/3628800*t^0*s^0

/-- Third-order Taylor polynomials in `x`, with remainder at most `x⁴`. -/
theorem taylor3 {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) : ∃ a b c : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧
    a1 x = 1 + x / 6 + x ^ 2 / 120 + x ^ 3 / 5040 + x ^ 4 * a ∧
    cosh √x = 1 + x / 2 + x ^ 2 / 24 + x ^ 3 / 720 + x ^ 4 * b ∧
    a2 x = 1 / 2 + x / 24 + x ^ 2 / 720 + x ^ 3 / 40320 + x ^ 4 * c := by
  obtain ⟨y, y0, rfl⟩ : ∃ y, 0 < y ∧ y ^ 2 = x := ⟨√x, sqrt_pos.mpr x0, sq_sqrt x0.le⟩
  have y1 : y ≤ 1 := by nlinarith
  have e := sqrt_sq y0.le
  have hx : |y| ≤ 1 := by rwa [abs_of_pos y0]
  have hy : |-y| ≤ 1 := by rwa [abs_neg]
  have p1 := exp_bound hx (n := 9) (by norm_num)
  have p2 := exp_bound hy (n := 9) (by norm_num)
  have p3 := exp_bound hx (n := 8) (by norm_num)
  have p4 := exp_bound hy (n := 8) (by norm_num)
  have p5 := exp_bound hx (n := 10) (by norm_num)
  have p6 := exp_bound hy (n := 10) (by norm_num)
  rw [abs_neg] at p2 p4 p6
  rw [abs_of_pos y0] at p1 p2 p3 p4 p5 p6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at p1 p2 p3 p4 p5 p6
  norm_num at p1 p2 p3 p4 p5 p6
  rw [abs_le] at p1 p2 p3 p4 p5 p6
  have q8 : 0 < y ^ 8 := by positivity
  have q9 : 0 < y ^ 9 := by positivity
  have q10 : 0 < y ^ 10 := by positivity
  refine ⟨(sinh y - y * (1 + y ^ 2 / 6 + (y ^ 2) ^ 2 / 120 + (y ^ 2) ^ 3 / 5040)) / y ^ 9,
    (cosh y - (1 + y ^ 2 / 2 + (y ^ 2) ^ 2 / 24 + (y ^ 2) ^ 3 / 720)) / y ^ 8,
    (cosh y - (1 + y ^ 2 / 2 + (y ^ 2) ^ 2 / 24 + (y ^ 2) ^ 3 / 720 + (y ^ 2) ^ 4 / 40320)) / y ^ 10, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos q9, div_le_one q9, abs_le, sinh_eq]
    constructor <;> nlinarith [p1.1, p1.2, p2.1, p2.2]
  · rw [abs_div, abs_of_pos q8, div_le_one q8, abs_le, cosh_eq]
    constructor <;> nlinarith [p3.1, p3.2, p4.1, p4.2]
  · rw [abs_div, abs_of_pos q10, div_le_one q10, abs_le, cosh_eq]
    constructor <;> nlinarith [p5.1, p5.2, p6.1, p6.2]
  · rw [a1, e]; field_simp; ring
  · rw [e]; field_simp; ring
  · rw [a2, e]; field_simp; ring

set_option maxHeartbeats 4000000 in
/-- The Taylor polynomial of the equation at `PP3` starts at order four. -/
theorem poly_id (t s : ℝ) :
    PP3 t s * (1 + xR t s (PP3 t s) / 6 + xR t s (PP3 t s) ^ 2 / 120 + xR t s (PP3 t s) ^ 3 / 5040) +
      s / 2 * (1 / 2 + xR t s (PP3 t s) / 24 + xR t s (PP3 t s) ^ 2 / 720 + xR t s (PP3 t s) ^ 3 / 40320) +
      t / 2 * (1 + xR t s (PP3 t s) / 6 + xR t s (PP3 t s) ^ 2 / 120 + xR t s (PP3 t s) ^ 3 / 5040) -
      (1 + xR t s (PP3 t s) / 2 + xR t s (PP3 t s) ^ 2 / 24 + xR t s (PP3 t s) ^ 3 / 720) =
    t ^ 4 * q0 t s + t ^ 3 * s * q1 t s + t ^ 2 * s ^ 2 * q2 t s + t * s ^ 3 * q3 t s + s ^ 4 * q4 t s := by
  simp only [xR, PP3, q0, q1, q2, q3, q4]
  ring

theorem PP3_near {t s : ℝ} (t0 : 0 ≤ t) (s0 : 0 ≤ s) (h : t + s ≤ 1 / 4) : |PP3 t s - 1| ≤ 1 / 8 := by
  have t1 : t ≤ 1 / 4 := by linarith
  have s1 : s ≤ 1 / 4 := by linarith
  have a1 : t ^ 2 ≤ t / 4 := by nlinarith
  have a2 : t * s ≤ t / 4 := by nlinarith
  have a3 : s ^ 2 ≤ s / 4 := by nlinarith
  have a4 : t ^ 3 ≤ t / 16 := by nlinarith [mul_nonneg t0 t0]
  have a5 : s * t ^ 2 ≤ t / 16 := by nlinarith [mul_nonneg t0 t0, mul_nonneg t0 s0]
  have a6 : s ^ 2 * t ≤ t / 16 := by nlinarith [mul_nonneg s0 s0, mul_nonneg t0 s0]
  have a7 : s ^ 3 ≤ s / 16 := by nlinarith [mul_nonneg s0 s0]
  have b1 : 0 ≤ t ^ 2 := by positivity
  have b2 : 0 ≤ t * s := by positivity
  have b3 : 0 ≤ s ^ 2 := by positivity
  have b4 : 0 ≤ t ^ 3 := by positivity
  have b5 : 0 ≤ s * t ^ 2 := by positivity
  have b6 : 0 ≤ s ^ 2 * t := by positivity
  have b7 : 0 ≤ s ^ 3 := by positivity
  unfold PP3
  rw [abs_le]; constructor <;> linarith

/-- The polynomial part of the equation at `PP3` is `O((t + s)⁴)`. -/
theorem poly_bound : ∃ C, 0 ≤ C ∧ ∀ t s : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 →
    |t ^ 4 * q0 t s + t ^ 3 * s * q1 t s + t ^ 2 * s ^ 2 * q2 t s + t * s ^ 3 * q3 t s + s ^ 4 * q4 t s| ≤
      C * (t + s) ^ 4 := by
  have K : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have c0 : Continuous fun p : ℝ × ℝ => q0 p.1 p.2 := by unfold q0; fun_prop
  have c1 : Continuous fun p : ℝ × ℝ => q1 p.1 p.2 := by unfold q1; fun_prop
  have c2 : Continuous fun p : ℝ × ℝ => q2 p.1 p.2 := by unfold q2; fun_prop
  have c3 : Continuous fun p : ℝ × ℝ => q3 p.1 p.2 := by unfold q3; fun_prop
  have c4 : Continuous fun p : ℝ × ℝ => q4 p.1 p.2 := by unfold q4; fun_prop
  obtain ⟨C0, h0⟩ := K.exists_bound_of_continuousOn c0.continuousOn
  obtain ⟨C1, h1⟩ := K.exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨C2, h2⟩ := K.exists_bound_of_continuousOn c2.continuousOn
  obtain ⟨C3, h3⟩ := K.exists_bound_of_continuousOn c3.continuousOn
  obtain ⟨C4, h4⟩ := K.exists_bound_of_continuousOn c4.continuousOn
  refine ⟨|C0| + |C1| + |C2| + |C3| + |C4|, by positivity, fun t s t0 t1 s0 s1 => ?_⟩
  have m : (t, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨⟨t0, t1⟩, s0, s1⟩
  have k0 := (h0 _ m).trans (le_abs_self _)
  have k1 := (h1 _ m).trans (le_abs_self _)
  have k2 := (h2 _ m).trans (le_abs_self _)
  have k3 := (h3 _ m).trans (le_abs_self _)
  have k4 := (h4 _ m).trans (le_abs_self _)
  simp only [Real.norm_eq_abs] at k0 k1 k2 k3 k4
  have ts : 0 ≤ t + s := by positivity
  have w : ∀ a q C : ℝ, 0 ≤ a → a ≤ (t + s) ^ 4 → |q| ≤ |C| → |a * q| ≤ |C| * (t + s) ^ 4 := fun a q C a0 a1 hq => by
    rw [abs_mul, abs_of_nonneg a0, mul_comm]
    exact mul_le_mul hq a1 a0 (abs_nonneg _)
  have e : (t + s) ^ 4 = t ^ 4 + 4 * (t ^ 3 * s) + 6 * (t ^ 2 * s ^ 2) + 4 * (t * s ^ 3) + s ^ 4 := by ring
  have p1 : 0 ≤ t ^ 4 := by positivity
  have p2 : 0 ≤ t ^ 3 * s := by positivity
  have p3 : 0 ≤ t ^ 2 * s ^ 2 := by positivity
  have p4 : 0 ≤ t * s ^ 3 := by positivity
  have p5 : 0 ≤ s ^ 4 := by positivity
  have r0 := w _ _ _ p1 (by rw [e]; linarith) k0
  have r1 := w _ _ _ p2 (by rw [e]; linarith) k1
  have r2 := w _ _ _ p3 (by rw [e]; linarith) k2
  have r3 := w _ _ _ p4 (by rw [e]; linarith) k3
  have r4 := w _ _ _ p5 (by rw [e]; linarith) k4
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add r0 r1)) r2)) r3)) r4).trans (le_of_eq (by ring)))

/-- The equation holds at `PP3` up to `O((t + s)⁴)`. -/
theorem EE_PP3 : ∃ C, 0 ≤ C ∧ ∀ t s : ℝ, 0 < t → 0 ≤ s → t + s ≤ 1 / 4 → |EE t s (PP3 t s)| ≤ C * (t + s) ^ 4 := by
  obtain ⟨C, C0, H⟩ := poly_bound
  refine ⟨C + 64, by positivity, fun t s t0 s0 h => ?_⟩
  have P := abs_le.mp (PP3_near t0.le s0 h)
  have hx : 0 < xR t s (PP3 t s) := by unfold xR; nlinarith [mul_pos t0 t0, P.1]
  have hx2 : xR t s (PP3 t s) ≤ 2 * (t + s) := by unfold xR; nlinarith [mul_pos t0 t0, P.2]
  obtain ⟨a, b, c, ha, hb, hc, ea, eb, ec⟩ := taylor3 hx (by linarith)
  have id := poly_id t s
  have k := H t s t0.le (by linarith) s0 (by linarith)
  rw [← id] at k
  have e : EE t s (PP3 t s) = (PP3 t s * (1 + xR t s (PP3 t s) / 6 + xR t s (PP3 t s) ^ 2 / 120 +
      xR t s (PP3 t s) ^ 3 / 5040) + s / 2 * (1 / 2 + xR t s (PP3 t s) / 24 + xR t s (PP3 t s) ^ 2 / 720 +
      xR t s (PP3 t s) ^ 3 / 40320) + t / 2 * (1 + xR t s (PP3 t s) / 6 + xR t s (PP3 t s) ^ 2 / 120 +
      xR t s (PP3 t s) ^ 3 / 5040) - (1 + xR t s (PP3 t s) / 2 + xR t s (PP3 t s) ^ 2 / 24 +
      xR t s (PP3 t s) ^ 3 / 720)) + xR t s (PP3 t s) ^ 4 * (PP3 t s * a + s / 2 * c + t / 2 * a - b) := by
    rw [EE, ea, eb, ec]; ring
  have x4 := pow_le_pow_left₀ hx.le hx2 4
  have t4 : |PP3 t s * a + s / 2 * c + t / 2 * a - b| ≤ 4 := by
    have e1 : |PP3 t s * a| ≤ 9 / 8 * 1 := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith [P.1], by linarith [P.2]⟩) ha (abs_nonneg _) (by norm_num)
    have e2 : |s / 2 * c| ≤ 1 / 8 * 1 := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hc (abs_nonneg _) (by norm_num)
    have e3 : |t / 2 * a| ≤ 1 / 8 * 1 := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) ha (abs_nonneg _) (by norm_num)
    rw [abs_le] at e1 e2 e3 hb ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, hb.1, hb.2]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : |xR t s (PP3 t s) ^ 4 * (PP3 t s * a + s / 2 * c + t / 2 * a - b)| ≤ (2 * (t + s)) ^ 4 * 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul x4 t4 (abs_nonneg _) (by positivity)
  calc _ ≤ C * (t + s) ^ 4 + (2 * (t + s)) ^ 4 * 4 := add_le_add k this
    _ = _ := by ring

/-- The equation is close to `R ↦ R - 1` in slope. -/
theorem EE_slope {t s R R' : ℝ} (t0 : 0 < t) (s0 : 0 ≤ s) (h : t + s ≤ 1 / 16) (h1 : |R - 1| ≤ 1 / 4)
    (h2 : |R' - 1| ≤ 1 / 4) : |EE t s R - EE t s R' - (R - R')| ≤ 1 / 2 * |R - R'| := by
  rw [abs_le] at h1 h2
  have x0 : ∀ R, -(1 / 4) ≤ R - 1 → 0 < xR t s R := fun R h => by unfold xR; nlinarith [mul_pos t0 t0]
  have x1 : ∀ R, R - 1 ≤ 1 / 4 → xR t s R ≤ 1 / 8 := fun R h => by unfold xR; nlinarith [mul_pos t0 t0]
  have a := x0 R h1.1
  have a' := x0 R' h2.1
  have b := x1 R h1.2
  have b' := x1 R' h2.2
  have dx : |xR t s R - xR t s R'| = t * |R - R'| := by
    rw [show xR t s R - xR t s R' = t * (R - R') by unfold xR; ring, abs_mul, abs_of_pos t0]
  have l1 := lip_a1 a (by linarith) a' (by linarith)
  have l2 := lip_a2 a (by linarith) a' (by linarith)
  have l3 := lip_cosh a (by linarith) a' (by linarith)
  rw [dx] at l1 l2 l3
  have k := (series_bounds a (by linarith)).2.1
  rw [one_mul, abs_of_pos a] at k
  have e : EE t s R - EE t s R' - (R - R') = (R - R') * (a1 (xR t s R) - 1) +
      (R' + t / 2) * (a1 (xR t s R) - a1 (xR t s R')) + s / 2 * (a2 (xR t s R) - a2 (xR t s R')) -
      (cosh √(xR t s R) - cosh √(xR t s R')) := by unfold EE; ring
  have d0 := abs_nonneg (R - R')
  have m : ∀ x y X Y : ℝ, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun x y X Y hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have t1 := m _ _ _ _ (le_refl |R - R'|) (k.trans b)
  have t2 := m (R' + t / 2) _ (3 / 2) _ (abs_le.mpr ⟨by linarith, by linarith⟩) l1
  have t3 := m (s / 2) _ (1 / 2) _ (abs_le.mpr ⟨by linarith, by linarith⟩) l2
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add t1 t2)) t3)) l3).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : t ≤ 1 / 16) d0]

/-- **The radius and its expansion.** For small `t > 0` and `s ≥ 0` the equation has exactly one solution within `1/4`
of `1`, and it equals `PP3 t s` up to `C (t + s)⁴`. -/
theorem radius : ∃ r₀, 0 < r₀ ∧ r₀ ≤ 1 / 16 ∧ ∃ C, 0 ≤ C ∧ ∀ t s : ℝ, 0 < t → 0 ≤ s → t + s ≤ r₀ →
    ∃ R, |R - 1| ≤ 1 / 4 ∧ EE t s R = 0 ∧ |R - PP3 t s| ≤ C * (t + s) ^ 4 ∧
      ∀ R', |R' - 1| ≤ 1 / 4 → EE t s R' = 0 → R' = R := by
  obtain ⟨C, C0, H⟩ := EE_PP3
  refine ⟨1 / (16 * (C + 1)), by positivity, ?_, 2 * C, by positivity, fun t s t0 s0 h => ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h16 : t + s ≤ 1 / 16 := h.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have ts : 0 ≤ t + s := by positivity
  have hP := PP3_near t0.le s0 (by linarith)
  have hP' : |PP3 t s - 1| ≤ 1 / 4 := hP.trans (by norm_num)
  have E := H t s t0 s0 (by linarith)
  have small : C * (t + s) ^ 4 ≤ 1 / 32 := by
    have a : (t + s) ^ 4 ≤ (t + s) * (1 / 16) := by
      calc (t + s) ^ 4 = (t + s) * (t + s) ^ 3 := by ring
        _ ≤ (t + s) * (1 / 16) ^ 3 := by gcongr
        _ ≤ (t + s) * (1 / 16) := by gcongr; norm_num
    have b : (C + 1) * (t + s) ≤ 1 / 16 := by
      calc (C + 1) * (t + s) ≤ (C + 1) * (1 / (16 * (C + 1))) := by gcongr
        _ = 1 / 16 := by field_simp
    nlinarith
  have cont : ContinuousOn (EE t s) (Icc (3 / 4) (5 / 4)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun R a R' b => ?_).continuousOn
    have := EE_slope t0 s0 h16 (R := R) (R' := R') (abs_le.mpr ⟨by linarith [a.1], by linarith [a.2]⟩)
      (abs_le.mpr ⟨by linarith [b.1], by linarith [b.2]⟩)
    rw [dist_eq, dist_eq]
    have t := abs_add_le (EE t s R - EE t s R' - (R - R')) (R - R')
    rw [sub_add_cancel] at t
    have := abs_nonneg (R - R')
    push_cast; linarith
  rw [abs_le] at hP E
  have up := abs_le.mp (EE_slope t0 s0 h16 (R := 5 / 4) (by norm_num [abs_le]) hP')
  have dn := abs_le.mp (EE_slope t0 s0 h16 (R := 3 / 4) (by norm_num [abs_le]) hP')
  rw [abs_of_nonneg (by linarith : 0 ≤ 5 / 4 - PP3 t s)] at up
  rw [abs_of_nonpos (by linarith : 3 / 4 - PP3 t s ≤ 0)] at dn
  obtain ⟨R, hR, e⟩ := intermediate_value_Icc (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4) cont
    (show (0 : ℝ) ∈ _ from ⟨by linarith [dn.2, E.2], by linarith [up.1, E.1]⟩)
  have R1 : |R - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hR.1], by linarith [hR.2]⟩
  refine ⟨R, R1, e, ?_, fun R' h1 h2 => ?_⟩
  · have a := EE_slope t0 s0 h16 R1 hP'
    rw [e, zero_sub] at a
    have b := abs_add_le (-EE t s (PP3 t s) - (R - PP3 t s)) (EE t s (PP3 t s))
    rw [show -EE t s (PP3 t s) - (R - PP3 t s) + EE t s (PP3 t s) = -(R - PP3 t s) by ring, abs_neg] at b
    have := abs_le.mpr E
    linarith
  · have a := EE_slope t0 s0 h16 h1 R1
    rw [e, h2, sub_zero, zero_sub, abs_neg] at a
    have := abs_nonneg (R' - R)
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))

/-- The equation says that `(R, 0)` is a fixed point of the limit map. -/
theorem fixed_iff {h s R : ℝ} (h0 : 0 < h) (hZ : ZZ h s R 0 ≠ 0) : F1 h s R 0 = R ↔ EE (h ^ 2) s R = 0 := by
  have ex : xx h s R 0 = xR (h ^ 2) s R := by unfold xx rr xR; ring
  have e1 : F1 h s R 0 = R ↔ ee h s R 0 = -(h / 2) := by
    unfold F1 rr
    constructor
    · intro e
      have : h * (ee h s R 0 + h / 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with a | a
      · exact absurd a h0.ne'
      · linarith
    · intro e; rw [e]; ring
  rw [e1, ee, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hZ]
  unfold ZZ EE pp
  rw [ex]
  constructor
  · intro e
    have : h * (R * a1 (xR (h ^ 2) s R) + s / 2 * a2 (xR (h ^ 2) s R) + h ^ 2 / 2 * a1 (xR (h ^ 2) s R) -
        cosh √(xR (h ^ 2) s R)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h0.ne'
  · intro e
    linear_combination (-h) * e

theorem fixed_ee {h s R : ℝ} (h0 : 0 < h) (e : F1 h s R 0 = R) : ee h s R 0 = -(h / 2) := by
  have : h * (ee h s R 0 + h / 2) = 0 := by unfold F1 rr at e; linarith
  rcases mul_eq_zero.mp this with a | a
  · exact absurd a h0.ne'
  · linarith

end RTS.RadiusSeries
