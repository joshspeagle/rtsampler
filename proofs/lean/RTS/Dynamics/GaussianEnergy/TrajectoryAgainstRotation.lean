import RTS.Dynamics.GaussianEnergy.StepAgainstRotation

/-!
# A trajectory against a rotation, and the limit of the energy error
(paper: `lem:beskos-local`, `lem:beskos-orbit`, `thm:beskos`)

Notation of `RTS.RadialStep`: `t = D^{-1/8}`, so `t⁴ = D^{-1/2}` and `t² = D^{-1/4}`.
-/

open Real Filter Topology

namespace RTS.Trajectory

open RadialStep

/-- One step in the coordinates `V = (m̃ + κ) + i q`. -/
noncomputable def Phi (ℓ t : ℝ) (V : ℂ) : ℂ :=
  ⟨muout ℓ t (V.re - kap ℓ) V.im + kap ℓ, qout ℓ t (V.re - kap ℓ) V.im⟩

/-- The rotation `O_θ`. -/
noncomputable def rot (θ : ℝ) (V : ℂ) : ℂ := ⟨cos θ * V.re + sin θ * V.im, cos θ * V.im - sin θ * V.re⟩

theorem rot_eq (θ : ℝ) (V : ℂ) : rot θ V = Complex.exp ((-θ : ℝ) * Complex.I) * V := by
  apply Complex.ext
  · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
    simp only [rot]; ring
  · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
    simp only [rot]; ring

theorem norm_rot (θ : ℝ) (V : ℂ) : ‖rot θ V‖ = ‖V‖ := by
  rw [rot_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem rot_sub (θ : ℝ) (V W : ℂ) : rot θ (V - W) = rot θ V - rot θ W := by
  simp only [rot_eq, mul_sub]

theorem rot_rot (a b : ℝ) (V : ℂ) : rot a (rot b V) = rot (b + a) V := by
  simp only [rot_eq, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem rot_zero (V : ℂ) : rot 0 V = V := by simp [rot_eq]

theorem norm_rot_sub_le (a b : ℝ) (V : ℂ) : ‖rot a V - rot b V‖ ≤ |a - b| * ‖V‖ := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => rot x V)
      (Complex.exp ((-x : ℝ) * Complex.I) * (-Complex.I) * V) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => ((-x : ℝ) : ℂ) * Complex.I) (-Complex.I) x := by
      have := ((hasDerivAt_id' x).neg.ofReal_comp).mul_const Complex.I
      simpa using this
    have := (h1.cexp).mul_const V
    simp only [rot_eq]; exact this
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := ‖V‖)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I]; simp) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  rw [Real.norm_eq_abs] at this
  linarith

/-- The conclusions of `lem:beskos-local` for all `t = D^{-1/8} ≤ t₀`, with constant `C`. -/
def LocalStep (ℓ C t₀ : ℝ) : Prop :=
  ∀ (t M : ℝ) (V : ℂ), 0 < t → t ≤ t₀ → 1 ≤ M → M * t ≤ 1 → ‖V‖ ≤ M →
    (|PP ℓ t (V.re - kap ℓ) V.im / nn t - 1| ≤ C * (M * t ^ 4) ∧
      |PP ℓ t (V.re - kap ℓ) V.im / nn t - 1| ≤ 1 / 2) ∧
    (0 < del ℓ t (V.re - kap ℓ) V.im ∧ del ℓ t (V.re - kap ℓ) V.im ≤ 2 * ℓ * t ^ 2 ∧
      del ℓ t (V.re - kap ℓ) V.im ≤ 1 ∧ |bet ℓ t (V.re - kap ℓ) V.im| ≤ C * (M * t ^ 4) ∧
      |bet ℓ t (V.re - kap ℓ) V.im| ≤ 1) ∧
    ‖Phi ℓ t V - rot (√2 * (ℓ * t ^ 2)) V‖ ≤ C * (M * t ^ 4) ∧
    (√(PP ℓ t (V.re - kap ℓ) V.im) *
        tanh (bet ℓ t (V.re - kap ℓ) V.im + del ℓ t (V.re - kap ℓ) V.im / 2) =
          V.im + hh ℓ t / 2 ∧ 0 < PP ℓ t (V.re - kap ℓ) V.im)

theorem sin_cos_small {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    |1 - cos x| ≤ 1 * |x ^ 2| ∧ |x - sin x| ≤ 1 * |x ^ 2| := by
  have a := one_sub_sq_div_two_le_cos (x := x)
  have b := cos_le_one x
  have c := sin_gt_sub_cube h0
  have d := sin_lt h0
  have : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  rw [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  constructor <;> nlinarith [sq_nonneg x]

section

variable {ι : Type*} {l : Filter ι} {t M : ι → ℝ} {V : ι → ℂ} {ℓ : ℝ}

theorem om_of_norm (hV : ∀ᶠ i in l, ‖V i‖ ≤ M i) {f : ι → ℝ} (hf : ∀ i, |f i| ≤ ‖V i‖) :
    Om l t M 1 0 f := by
  refine Asymptotics.IsBigO.of_bound 1 (hV.mono fun i h => ?_)
  rw [pow_one, pow_zero, mul_one, one_mul, norm_eq_abs, norm_eq_abs]
  exact ((hf i).trans h).trans (le_abs_self _)

theorem om_rotation (hℓ : 0 < ℓ) (R : Regime l t M) :
    Om l t M 0 4 (fun i => 1 - cos (√2 * (ℓ * t i ^ 2))) ∧
      Om l t M 0 4 (fun i => √2 * (ℓ * t i ^ 2) - sin (√2 * (ℓ * t i ^ 2))) := by
  have oθ : Om l t M 0 2 fun i => √2 * (ℓ * t i ^ 2) :=
    ((Regime.pow 2).smul (√2 * ℓ)).congr (.of_forall fun i => by ring)
  have hθ : ∀ᶠ i in l, 0 < √2 * (ℓ * t i ^ 2) ∧ √2 * (ℓ * t i ^ 2) ≤ 1 := by
    filter_upwards [R.pos, R.eventually_le oθ (by norm_num) one_pos] with i h0 h1
    exact ⟨by positivity, (le_abs_self _).trans h1⟩
  have oθ2 : Om l t M 0 4 fun i => (√2 * (ℓ * t i ^ 2)) ^ 2 :=
    (oθ.mul oθ).congr (.of_forall fun i => by ring)
  exact ⟨oθ2.of_le 1 (hθ.mono fun i h => (sin_cos_small h.1 h.2).1),
    oθ2.of_le 1 (hθ.mono fun i h => (sin_cos_small h.1 h.2).2)⟩

attribute [local irreducible] nn hh kap PP del bet pout qout muout kk ep ww A Om in
/-- `lem:beskos-local` along a filter. -/
theorem local_eventually (hℓ : 0 < ℓ) (R : Regime l t M) (hV : ∀ᶠ i in l, ‖V i‖ ≤ M i) :
    ∃ C, 0 < C ∧ ∀ᶠ i in l,
      (|ep ℓ (t i) ((V i).re - kap ℓ) (V i).im| ≤ C * (M i * t i ^ 4) ∧
        |ep ℓ (t i) ((V i).re - kap ℓ) (V i).im| ≤ 1 / 2) ∧
      (|bet ℓ (t i) ((V i).re - kap ℓ) (V i).im| ≤ C * (M i * t i ^ 4) ∧
        |bet ℓ (t i) ((V i).re - kap ℓ) (V i).im| ≤ 1 ∧
        |del ℓ (t i) ((V i).re - kap ℓ) (V i).im| ≤ 1) ∧
      ‖Phi ℓ (t i) (V i) - rot (√2 * (ℓ * t i ^ 2)) (V i)‖ ≤ C * (M i * t i ^ 4) ∧
      t i ^ 8 < 1 ∧
      (0 < del ℓ (t i) ((V i).re - kap ℓ) (V i).im ∧
        del ℓ (t i) ((V i).re - kap ℓ) (V i).im ≤ 2 * ℓ * t i ^ 2 ∧
        √(PP ℓ (t i) ((V i).re - kap ℓ) (V i).im) *
          tanh (bet ℓ (t i) ((V i).re - kap ℓ) (V i).im +
            del ℓ (t i) ((V i).re - kap ℓ) (V i).im / 2) = (V i).im + hh ℓ (t i) / 2 ∧
        0 < PP ℓ (t i) ((V i).re - kap ℓ) (V i).im) := by
  have hq : Om l t M 1 0 fun i => (V i).im := om_of_norm hV fun i => Complex.abs_im_le_norm _
  have hr : Om l t M 1 0 fun i => (V i).re := om_of_norm hV fun i => Complex.abs_re_le_norm _
  have hμ : Om l t M 1 0 fun i => (V i).re - kap ℓ :=
    hr.sub (R.weaken (Om.const (kap ℓ)) (by norm_num))
  obtain ⟨hbas, od, ob, o1, o2⟩ := estimates hℓ R hq hμ
  have oe := om_ep (ℓ := ℓ) R hq hμ
  obtain ⟨oc, os⟩ := om_rotation hℓ R
  have hre : Om l t M 1 4 fun i => (Phi ℓ (t i) (V i) - rot (√2 * (ℓ * t i ^ 2)) (V i)).re := by
    have a := (o2.add (R.weaken (oc.mul hr) (by norm_num))).add (R.weaken (os.mul hq) (by norm_num))
    refine a.congr (.of_forall fun i => ?_)
    simp only [Phi, rot, Complex.sub_re]; ring
  have him : Om l t M 1 4 fun i => (Phi ℓ (t i) (V i) - rot (√2 * (ℓ * t i ^ 2)) (V i)).im := by
    have a := (o1.add (R.weaken (oc.mul hq) (by norm_num))).sub (R.weaken (os.mul hr) (by norm_num))
    refine a.congr (.of_forall fun i => ?_)
    simp only [Phi, rot, Complex.sub_im]; ring
  obtain ⟨C1, p1, h1⟩ := oe.bound R
  obtain ⟨C2, p2, h2⟩ := ob.bound R
  obtain ⟨C3, p3, h3⟩ := hre.bound R
  obtain ⟨C4, p4, h4⟩ := him.bound R
  refine ⟨C1 + C2 + C3 + C4 + 1, by linarith, ?_⟩
  filter_upwards [h1, h2, h3, h4, hbas, R.pos, R.one_le,
    R.eventually_le (Regime.pow 8) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2),
    R.eventually_le oe (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2),
    R.eventually_le od (by norm_num) one_pos, R.eventually_le ob (by norm_num) one_pos]
    with i g1 g2 g3 g4 g5 t0 M1 g6 g7 g8 g9
  rw [pow_one] at g1 g2 g3 g4
  have X : 0 ≤ M i * t i ^ 4 := mul_nonneg (by linarith) (by positivity)
  refine ⟨⟨g1.trans (mul_le_mul_of_nonneg_right (by linarith) X), g7⟩,
    ⟨g2.trans (mul_le_mul_of_nonneg_right (by linarith) X), g9, g8⟩, ?_,
    by linarith [(abs_le.mp g6).2], g5⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add g3 g4).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) X

end

/-- `lem:beskos-local`. -/
theorem local_step {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ C, 0 < C ∧ ∃ t₀, 0 < t₀ ∧ LocalStep ℓ C t₀ := by
  obtain ⟨l, hl⟩ : ∃ l : Filter (ℝ × ℝ × ℂ), l = comap Prod.fst (𝓝[>] 0) ⊓
    𝓟 {x | 1 ≤ x.2.1 ∧ x.2.1 * x.1 ≤ 1 ∧ ‖x.2.2‖ ≤ x.2.1} := ⟨_, rfl⟩
  have hS : ∀ᶠ x : ℝ × ℝ × ℂ in l, 1 ≤ x.2.1 ∧ x.2.1 * x.1 ≤ 1 ∧ ‖x.2.2‖ ≤ x.2.1 := by
    rw [hl]; exact mem_inf_of_right (mem_principal_self _)
  have hT : Tendsto (Prod.fst : ℝ × ℝ × ℂ → ℝ) l (𝓝[>] 0) := by
    rw [hl]; exact tendsto_comap.mono_left inf_le_left
  have R : Regime l (fun x => x.1) (fun x => x.2.1) :=
    ⟨hT.mono_right nhdsWithin_le_nhds, hT.eventually self_mem_nhdsWithin,
      hS.mono fun x h => h.1, hS.mono fun x h => h.2.1⟩
  obtain ⟨C, hC, key⟩ := local_eventually (V := fun x => x.2.2) hℓ R (hS.mono fun x h => h.2.2)
  rw [hl, eventually_inf_principal, eventually_comap] at key
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp key
  have hu : 0 < u := hu
  refine ⟨C, hC, u / 2, by linarith, fun t M V t0 t1 M1 Mt hV => ?_⟩
  obtain ⟨g1, ⟨g2, g3, g4⟩, g5, g6, g7, g8, g9⟩ :=
    hsub ⟨t0, by linarith⟩ (t, M, V) rfl ⟨M1, Mt, hV⟩
  have eP : PP ℓ t (V.re - kap ℓ) V.im / nn t - 1 = ep ℓ t (V.re - kap ℓ) V.im := by
    have := kk_pos g6
    rw [PP_eq t0 g6, nn_eq t0 g6]; field_simp; ring
  rw [eP]
  exact ⟨g1, ⟨g7, g8, (le_abs_self _).trans g4, g2, g3⟩, g5, g9⟩

/-- `lem:beskos-orbit`: with `h_⊥ = ℓ t²`, for `k h_⊥ ≤ 2 ϑ`. -/
theorem orbit {ℓ C t₀ ϑ t M : ℝ} (h : LocalStep ℓ C t₀) (hℓ : 0 < ℓ) (hC : 0 < C)
    (t0 : 0 < t) (t1 : t ≤ t₀) (h1 : 1 ≤ M) (h2 : 2 * M * t ≤ 1)
    (hsmall : 4 * C * ϑ / ℓ * t ^ 2 ≤ 1) {V : ℕ → ℂ} (hV : ∀ k, V (k + 1) = Phi ℓ t (V k))
    (h0 : ‖V 0‖ ≤ M) (k : ℕ) (hk : k * (ℓ * t ^ 2) ≤ 2 * ϑ) :
    ‖V k - rot (k * (√2 * (ℓ * t ^ 2))) (V 0)‖ ≤ 2 * C * M * k * t ^ 4 ∧
      2 * C * M * k * t ^ 4 ≤ 4 * C * ϑ / ℓ * (M * t ^ 2) ∧ ‖V k‖ ≤ 2 * M := by
  have M0 : 0 < M := by linarith
  have b : ∀ k : ℕ, k * (ℓ * t ^ 2) ≤ 2 * ϑ →
      2 * C * M * k * t ^ 4 ≤ 4 * C * ϑ / ℓ * (M * t ^ 2) := fun k hk => by
    have e1 : 2 * C * M * k * t ^ 4 = 2 * C * M * t ^ 2 / ℓ * (k * (ℓ * t ^ 2)) := by field_simp
    have e2 : 4 * C * ϑ / ℓ * (M * t ^ 2) = 2 * C * M * t ^ 2 / ℓ * (2 * ϑ) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hk (by positivity)
  have n : ∀ k : ℕ, k * (ℓ * t ^ 2) ≤ 2 * ϑ →
      ‖V k - rot (k * (√2 * (ℓ * t ^ 2))) (V 0)‖ ≤ 2 * C * M * k * t ^ 4 → ‖V k‖ ≤ 2 * M :=
    fun k hk he => by
      have a := norm_add_le (V k - rot (k * (√2 * (ℓ * t ^ 2))) (V 0))
        (rot (k * (√2 * (ℓ * t ^ 2))) (V 0))
      rw [sub_add_cancel, norm_rot] at a
      have := mul_le_mul_of_nonneg_left hsmall M0.le
      linarith [b k hk]
  suffices ‖V k - rot (k * (√2 * (ℓ * t ^ 2))) (V 0)‖ ≤ 2 * C * M * k * t ^ 4 from
    ⟨this, b k hk, n k hk this⟩
  induction k with
  | zero => simp [rot_zero]
  | succ k ih =>
    have hk' : (k : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ := by
      push_cast at hk; nlinarith [mul_pos hℓ (pow_pos t0 2)]
    have i := ih hk'
    have s := (h t (2 * M) (V k) t0 t1 (by linarith) h2 (n k hk' i)).2.2.1
    have e : V (k + 1) - rot ((k + 1 : ℕ) * (√2 * (ℓ * t ^ 2))) (V 0) =
        (Phi ℓ t (V k) - rot (√2 * (ℓ * t ^ 2)) (V k)) +
          rot (√2 * (ℓ * t ^ 2)) (V k - rot (k * (√2 * (ℓ * t ^ 2))) (V 0)) := by
      rw [hV, rot_sub, rot_rot]; push_cast; rw [add_mul, one_mul]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rot]
    push_cast; linarith

theorem kk_sub {t : ℝ} (h0 : 0 < t) (h1 : t ^ 8 ≤ 1 / 2) : |kk t - 1| ≤ 2 * t ^ 8 := by
  have r2 : √(1 - t ^ 8) ^ 2 = 1 - t ^ 8 := sq_sqrt (by linarith)
  have p := pow_pos h0 8
  have r1 : √(1 - t ^ 8) ≤ 1 := sqrt_le_one.mpr (by linarith)
  have r0 := sqrt_nonneg (1 - t ^ 8)
  have rh : 1 / 2 ≤ √(1 - t ^ 8) := by nlinarith
  have e : kk t - 1 = (1 - √(1 - t ^ 8)) / √(1 - t ^ 8) := by
    have : √(1 - t ^ 8) ≠ 0 := by linarith
    rw [kk]; field_simp
  rw [e, abs_of_nonneg (div_nonneg (by linarith) r0), div_le_iff₀ (by linarith)]
  nlinarith

/-- The energy error of one step as an increment of `m̃` plus the remainder `Γ_r`. -/
theorem step_energy {ℓ t : ℝ} (t0 : 0 < t) (t8 : t ^ 8 < 1) {V : ℂ}
    (hp : √(PP ℓ t (V.re - kap ℓ) V.im) *
        tanh (bet ℓ t (V.re - kap ℓ) V.im + del ℓ t (V.re - kap ℓ) V.im / 2) =
          V.im + hh ℓ t / 2) (hP : 0 < PP ℓ t (V.re - kap ℓ) V.im) :
    nn t * EnergyIdentity.Gam (del ℓ t (V.re - kap ℓ) V.im) (bet ℓ t (V.re - kap ℓ) V.im) =
      -(kap ℓ * kk t) * ((Phi ℓ t V).re - V.re) +
        nn t * EnergyIdentity.GamR (del ℓ t (V.re - kap ℓ) V.im) (bet ℓ t (V.re - kap ℓ) V.im) := by
  have hn := nn_pos t0 t8
  have k0 := kk_pos t8
  have h := EnergyIdentity.energy_identity (h := hh ℓ t) hP.le (one_div_ne_zero hn.ne')
    (bet ℓ t (V.re - kap ℓ) V.im)
  simp only [one_div_one_div] at h
  change nn t * EnergyIdentity.Gam (del ℓ t (V.re - kap ℓ) V.im) _ = -(1 / nn t * hh ℓ t ^ 2 / 12) *
    ((√(PP ℓ t (V.re - kap ℓ) V.im) * tanh (bet ℓ t (V.re - kap ℓ) V.im +
      del ℓ t (V.re - kap ℓ) V.im / 2)) ^ 2 - pout ℓ t (V.re - kap ℓ) V.im ^ 2) +
      nn t * EnergyIdentity.GamR (del ℓ t (V.re - kap ℓ) V.im) _ at h
  rw [h, hp]
  congr 1
  have sn := sqrt_nn t0 t8
  have sn0 : 0 < √(2 * nn t) := sqrt_pos.mpr (by linarith)
  have e : (V.im + hh ℓ t / 2) ^ 2 - pout ℓ t (V.re - kap ℓ) V.im ^ 2 =
      √(2 * nn t) * ((Phi ℓ t V).re - V.re) := by
    have := PP_def ℓ t (V.re - kap ℓ) V.im
    simp only [Phi, muout]
    field_simp
    linear_combination -4 * this
  rw [e, sn, nn_eq t0 t8, hh, kap]
  field_simp

/-- `eq:beskos-Finf`, with `V₀ = (m̃₀ + κ, q₀)`. -/
noncomputable def Flim (ℓ ϑ : ℝ) (V : ℂ) : ℝ :=
  kap ℓ * (V.re * (1 - cos (√2 * ϑ)) - V.im * sin (√2 * ϑ))

theorem step_remainder {ℓ C t₀ t M : ℝ} (hloc : LocalStep ℓ C t₀) (hℓ : 0 < ℓ) (hC : 0 < C)
    (t0 : 0 < t) (t1 : t ≤ t₀) (h1 : 1 ≤ M) (h2 : 2 * M * t ≤ 1) (t8 : t ^ 8 ≤ 1 / 2) {V : ℂ}
    (hV : ‖V‖ ≤ 2 * M) :
    |nn t * EnergyIdentity.Gam (del ℓ t (V.re - kap ℓ) V.im) (bet ℓ t (V.re - kap ℓ) V.im) -
      -(kap ℓ * kk t) * ((Phi ℓ t V).re - V.re)| ≤ ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6) := by
  have hn := nn_pos t0 (by linarith : t ^ 8 < 1)
  obtain ⟨-, ⟨d0, d1, -, b1, -⟩, -, hp, hP⟩ := hloc t (2 * M) V t0 t1 (by linarith) h2 hV
  rw [step_energy t0 (by linarith) hp hP, add_sub_cancel_left, abs_mul, abs_of_pos hn]
  have g := EnergyIdentity.abs_GamR_le d0.le (bet ℓ t (V.re - kap ℓ) V.im)
  have n8 : nn t ≤ 1 / t ^ 8 := by unfold nn; linarith
  have M0 : 0 < M := by linarith
  have g2 : del ℓ t (V.re - kap ℓ) V.im ^ 5 * |bet ℓ t (V.re - kap ℓ) V.im| ≤
      (2 * ℓ * t ^ 2) ^ 5 * (C * (2 * M * t ^ 4)) :=
    mul_le_mul (pow_le_pow_left₀ d0.le d1 5) b1 (abs_nonneg _) (by positivity)
  calc nn t * |EnergyIdentity.GamR _ _| ≤
        1 / t ^ 8 * ((2 * ℓ * t ^ 2) ^ 5 * (C * (2 * M * t ^ 4)) / 45) :=
        mul_le_mul n8 (g.trans (by linarith)) (abs_nonneg _) (by positivity)
    _ = 64 / 45 * (ℓ ^ 5 * C * (M * t ^ 6)) := by field_simp; ring
    _ ≤ _ := by
      have : 0 ≤ ℓ ^ 5 * C * (M * t ^ 6) := by positivity
      linarith

/-- Combining the three errors: the summed remainder, `√(D/n) - 1`, and the endpoint. -/
theorem combine {W κ k a b c x E₁ E₂ E₃ : ℝ} (hκ : 0 < κ) (h3 : |W - -(κ * k) * (a - b)| ≤ E₃ * x)
    (h1 : |a - c| ≤ E₁ * x) (h2 : |(k - 1) * (a - b)| ≤ E₂ * x) :
    |W - -κ * (c - b)| ≤ (κ * E₂ + κ * E₁ + E₃) * x := by
  have e : W - -κ * (c - b) =
      (W - -(κ * k) * (a - b)) - κ * ((k - 1) * (a - b)) - κ * (a - c) := by ring
  have k1 := mul_le_mul_of_nonneg_left h1 hκ.le
  have k2 := mul_le_mul_of_nonneg_left h2 hκ.le
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul, abs_mul κ, abs_of_pos hκ]
  linarith

set_option maxHeartbeats 800000 in
/-- `thm:beskos`: uniformly over `|V₀| ≤ D^{1/8}/2`, the energy error of a trajectory with
`|K h_⊥ - ϑ| ≤ h_⊥/2` is within `C (1 + |V₀|) D^{-1/4}` of its limit. -/
theorem uniform_limit {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∃ C, 0 < C ∧ ∃ t₀, 0 < t₀ ∧
    ∀ (t : ℝ) (K : ℕ) (V : ℕ → ℂ), 0 < t → t ≤ t₀ → ‖V 0‖ ≤ 1 / t / 2 →
      |K * (ℓ * t ^ 2) - ϑ| ≤ ℓ * t ^ 2 / 2 → (∀ k, V (k + 1) = Phi ℓ t (V k)) →
      |∑ k ∈ Finset.range K, nn t * EnergyIdentity.Gam (del ℓ t ((V k).re - kap ℓ) (V k).im)
        (bet ℓ t ((V k).re - kap ℓ) (V k).im) - Flim ℓ ϑ (V 0)| ≤ C * (1 + ‖V 0‖) * t ^ 2 := by
  obtain ⟨C, hC, t₀, ht₀, hloc⟩ := local_step hℓ
  have hκ : 0 < kap ℓ := by unfold kap; positivity
  refine ⟨kap ℓ * 6 + kap ℓ * (4 * C * ϑ / ℓ + ℓ) + 3 * ℓ ^ 4 * ϑ * C, by positivity,
    min t₀ (min (1 / 2) (min (2 * ϑ / ℓ) (ℓ / (4 * C * ϑ)))), by positivity,
    fun t K V t0 ht hV0 hK hV => ?_⟩
  obtain ⟨ht1, ht2, ht3, ht4⟩ : t ≤ t₀ ∧ t ≤ 1 / 2 ∧ t ≤ 2 * ϑ / ℓ ∧ t ≤ ℓ / (4 * C * ϑ) := by
    simpa [le_min_iff] using ht
  have tt : t ^ 2 ≤ t := by nlinarith
  have tl1 : t ≤ 1 := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 ‖V 0‖ := ⟨_, rfl⟩
  have M1 : 1 ≤ M := hM ▸ le_max_left _ _
  have MV : ‖V 0‖ ≤ M := hM ▸ le_max_right _ _
  have MU : M ≤ 1 + ‖V 0‖ := by rw [hM]; exact max_le (by linarith [norm_nonneg (V 0)]) (by linarith)
  have M2 : 2 * M * t ≤ 1 := by
    have a : ‖V 0‖ * (2 * t) ≤ 1 := by
      calc ‖V 0‖ * (2 * t) ≤ 1 / t / 2 * (2 * t) := mul_le_mul_of_nonneg_right hV0 (by positivity)
        _ = 1 := by field_simp
    rw [hM]; rcases max_choice 1 ‖V 0‖ with h | h <;> rw [h] <;> linarith
  have hs : 4 * C * ϑ / ℓ * t ^ 2 ≤ 1 := by
    have a : t ^ 2 ≤ ℓ / (4 * C * ϑ) := tt.trans ht4
    calc 4 * C * ϑ / ℓ * t ^ 2 ≤ 4 * C * ϑ / ℓ * (ℓ / (4 * C * ϑ)) :=
          mul_le_mul_of_nonneg_left a (by positivity)
      _ = 1 := by field_simp
  have hK2 : (K : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ := by
    have a : ℓ * t ^ 2 ≤ 2 * ϑ := by
      have := mul_le_mul_of_nonneg_left (tt.trans ht3) hℓ.le
      rwa [mul_div_cancel₀ _ hℓ.ne'] at this
    linarith [(abs_le.mp hK).2]
  have p2 : 0 < ℓ * t ^ 2 := by positivity
  have orb := fun k hk => orbit hloc hℓ hC t0 ht1 M1 M2 hs hV MV k hk
  have t8 : t ^ 8 ≤ 1 / 2 := (pow_le_of_le_one t0.le tl1 (by norm_num)).trans ht2
  have each : ∀ k ∈ Finset.range K, |nn t * EnergyIdentity.Gam (del ℓ t ((V k).re - kap ℓ) (V k).im)
      (bet ℓ t ((V k).re - kap ℓ) (V k).im) - -(kap ℓ * kk t) * ((V (k + 1)).re - (V k).re)| ≤
        ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6) := fun k hk => by
    have hkK : (k : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) p2.le).trans hK2
    rw [hV k]
    exact step_remainder hloc hℓ hC t0 ht1 M1 M2 t8 (orb k hkK).2.2
  have S := Finset.abs_sum_le_sum_abs (fun k => nn t * EnergyIdentity.Gam
    (del ℓ t ((V k).re - kap ℓ) (V k).im) (bet ℓ t ((V k).re - kap ℓ) (V k).im) -
      -(kap ℓ * kk t) * ((V (k + 1)).re - (V k).re)) (Finset.range K)
  have S2 := S.trans (Finset.sum_le_sum each)
  have tel : ∑ k ∈ Finset.range K, -(kap ℓ * kk t) * ((V (k + 1)).re - (V k).re) =
      -(kap ℓ * kk t) * ((V K).re - (V 0).re) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => (V k).re)]
  rw [Finset.sum_sub_distrib, tel,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at S2
  have S3 : (K : ℝ) * (ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6)) ≤ 3 * ℓ ^ 4 * ϑ * C * (M * t ^ 2) := by
    have e : (K : ℝ) * (ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6)) =
        ℓ ^ 4 * (3 / 2 * C) * (M * t ^ 2) * t ^ 2 * (K * (ℓ * t ^ 2)) := by ring
    have a : t ^ 2 * (K * (ℓ * t ^ 2)) ≤ 2 * ϑ := by
      have : 0 ≤ (K : ℝ) * (ℓ * t ^ 2) := by positivity
      nlinarith
    rw [e, mul_assoc _ (t ^ 2)]
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by ring)
  -- the endpoint
  obtain ⟨o1, o2, o3⟩ := orb K hK2
  have r2 : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have E1 : ‖V K - rot (√2 * ϑ) (V 0)‖ ≤ (4 * C * ϑ / ℓ + ℓ) * (M * t ^ 2) := by
    have a := norm_sub_le_norm_sub_add_norm_sub (V K) (rot (K * (√2 * (ℓ * t ^ 2))) (V 0))
      (rot (√2 * ϑ) (V 0))
    have b := norm_rot_sub_le (K * (√2 * (ℓ * t ^ 2))) (√2 * ϑ) (V 0)
    have c : |(K : ℝ) * (√2 * (ℓ * t ^ 2)) - √2 * ϑ| ≤ ℓ * t ^ 2 := by
      rw [show (K : ℝ) * (√2 * (ℓ * t ^ 2)) - √2 * ϑ = √2 * (K * (ℓ * t ^ 2) - ϑ) by ring, abs_mul,
        abs_of_nonneg (sqrt_nonneg 2)]
      nlinarith [mul_le_mul r2 hK (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    have d := mul_le_mul c MV (norm_nonneg _) p2.le
    calc _ ≤ _ := a
      _ ≤ 4 * C * ϑ / ℓ * (M * t ^ 2) + ℓ * t ^ 2 * M := by linarith
      _ = _ := by ring
  have E2 : |(V K).re - (rot (√2 * ϑ) (V 0)).re| ≤ (4 * C * ϑ / ℓ + ℓ) * (M * t ^ 2) := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans E1
  have E3 : |(kk t - 1) * ((V K).re - (V 0).re)| ≤ 6 * (M * t ^ 2) := by
    have a : |(V K).re - (V 0).re| ≤ 3 * M := by
      have := abs_sub (V K).re (V 0).re
      linarith [(Complex.abs_re_le_norm (V K)), (Complex.abs_re_le_norm (V 0))]
    have b : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one t0.le tl1 (by norm_num)
    rw [abs_mul]
    calc _ ≤ 2 * t ^ 8 * (3 * M) := mul_le_mul (kk_sub t0 t8) a (abs_nonneg _) (by positivity)
      _ ≤ 2 * t ^ 2 * (3 * M) := by gcongr
      _ = _ := by ring
  have eF : Flim ℓ ϑ (V 0) = -kap ℓ * ((rot (√2 * ϑ) (V 0)).re - (V 0).re) := by
    simp only [Flim, rot]; ring
  have X : 0 ≤ t ^ 2 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left MU (by positivity)) X)
  rw [eF, mul_assoc]
  exact combine hκ (S2.trans S3) E2 E3

/-- The number of steps used in the paper satisfies the hypothesis of `uniform_limit`. -/
theorem floor_steps {ϑ h : ℝ} (hh : 0 < h) (hϑ : 0 < ϑ) :
    |(⌊ϑ / h + 1 / 2⌋₊ : ℝ) * h - ϑ| ≤ h / 2 := by
  have a := Nat.floor_le (by positivity : 0 ≤ ϑ / h + 1 / 2)
  have b := Nat.lt_floor_add_one (ϑ / h + 1 / 2)
  have e : ϑ / h * h = ϑ := by field_simp
  rw [abs_le]
  constructor <;> nlinarith

end RTS.Trajectory
