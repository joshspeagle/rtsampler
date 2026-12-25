import RTS.Dynamics.GaussianEnergy.MartsEnergyError

/-!
# One step and one trajectory of the sampler against a rotation
(paper: `lem:beskos-local`, `lem:beskos-orbit`, `thm:beskos`)

`Trajectory` proves the estimates for the scalar recursion. Here they are stated for the DKD steps on `(x, u)` in `ℝ^D`,
`D = n + 1`, with `h = ℓ D^{1/4}`, that is `h_⊥ = ℓ D^{-1/4}`, and with powers of `D`.
-/

open Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.BeskosSampler

open Sampler GaussianStart RadialStep Trajectory MartsLimit EnergyLaw

/-- One DKD step with the exact kick for `N(0, I_D)`. -/
noncomputable def step (ℓ : ℝ) (n : ℕ) (z : Phase (Sp n)) : Phase (Sp n) :=
  run field ((DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ))).map fun m => (m, ())) z

/-- `V = (m̃ + κ) + i q` with `m̃ = (m - n)/√(2n)`. -/
noncomputable def V (ℓ : ℝ) (n : ℕ) (z : Phase (Sp n)) : ℂ := ⟨(mm z - n) / √(2 * n) + kap ℓ, qq z⟩

/-- The midpoint `y = x + (h/2) u`. -/
noncomputable def mid (ℓ : ℝ) (n : ℕ) (z : Phase (Sp n)) : Sp n := z.1 + (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / 2) • (z.2 : Sp n)

/-- `δ = h |y| / (D-1)`. -/
noncomputable def dl (ℓ : ℝ) (n : ℕ) (z : Phase (Sp n)) : ℝ := ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * (1 / n) * ‖mid ℓ n z‖

/-- `β` with `tanh(β + δ/2) = y·u/|y|`. -/
noncomputable def bt (ℓ : ℝ) (n : ℕ) (z : Phase (Sp n)) : ℝ := artanh (⟪mid ℓ n z, (z.2 : Sp n)⟫ / ‖mid ℓ n z‖) - dl ℓ n z / 2

theorem tt_two (n : ℕ) : tt n ^ 2 = ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
  rw [tt, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem tt_four (n : ℕ) : tt n ^ 4 = ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
  rw [tt, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem tt_inv (n : ℕ) : 1 / tt n = ((n : ℝ) + 1) ^ (1 / 8 : ℝ) := by
  rw [tt, rpow_neg (by positivity), one_div, inv_inv]

theorem hh_tt (ℓ : ℝ) (n : ℕ) : hh ℓ (tt n) = ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  rw [hh, tt_two, rpow_neg (by positivity), div_inv_eq_mul]

theorem V_eq (ℓ : ℝ) (n : ℕ) (z : Phase (Sp n)) : V ℓ n z = VV ℓ (tt n) z := by rw [V, VV, nn_tt]

section scalar

variable {ℓ : ℝ} {n : ℕ} (hn : 0 < n) (z : Phase (Sp n))
include hn

theorem re_eq : √(2 * (n : ℝ)) * ((V ℓ n z).re - kap ℓ) = mm z - n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [V]; simp only [add_sub_cancel_right]
  exact mul_div_cancel₀ _ (sqrt_pos.mpr (by positivity)).ne'

/-- `P = |y|²` in the reduced variables. -/
theorem PP_mid : PP ℓ (tt n) ((V ℓ n z).re - kap ℓ) (V ℓ n z).im = ‖mid ℓ n z‖ ^ 2 := by
  have uu : ⟪(z.2 : Sp n), (z.2 : Sp n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  rw [PP, nn_tt, re_eq hn, hh_tt, mid, norm_add_sq_real, norm_smul, inner_smul_right, Sampler.norm_dir, mul_one, norm_eq_abs, sq_abs]
  simp only [V, mm, qq]; ring

theorem inner_mid : ⟪mid ℓ n z, (z.2 : Sp n)⟫ = (V ℓ n z).im + hh ℓ (tt n) / 2 := by
  have uu : ⟪(z.2 : Sp n), (z.2 : Sp n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  rw [mid, inner_add_left, inner_smul_left, uu, hh_tt]; simp [V, qq]

theorem dl_eq : dl ℓ n z = del ℓ (tt n) ((V ℓ n z).re - kap ℓ) (V ℓ n z).im := by
  rw [dl, del, PP_mid hn, sqrt_sq (norm_nonneg _), hh_tt, nn_tt]

theorem bt_eq : bt ℓ n z = bet ℓ (tt n) ((V ℓ n z).re - kap ℓ) (V ℓ n z).im := by
  rw [bt, bet, PP_mid hn, sqrt_sq (norm_nonneg _), inner_mid hn, dl_eq hn]

theorem step_V (hℓ : 0 < ℓ) (hz : 0 < mm z) : V ℓ n (step ℓ n z) = Phi ℓ (tt n) (V ℓ n z) ∧ 0 < mm (step ℓ n z) := by
  have c : cod (Sp n) = n := cod_Sp n
  obtain ⟨a, b, -⟩ := dkd_step (z := z) hℓ (tt_pos n) (by rw [nn_tt, c]) (by rw [c]; exact hn) hz
  rw [hh_tt] at a b
  rw [V_eq, V_eq]
  exact ⟨a, b⟩

end scalar

/-- `tt n ≤ t₀` for large `D`. -/
theorem large {t₀ : ℝ} (h : 0 < t₀) : ∃ D₁ : ℕ, 2 ≤ D₁ ∧ ∀ n : ℕ, D₁ ≤ n + 1 → tt n ≤ t₀ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tt_tendsto.eventually (ge_mem_nhds h))
  exact ⟨N + 2, by omega, fun n hn => hN n (by omega)⟩

/-- The conclusions of `lem:beskos-local` for one state. -/
structure Close (ℓ C : ℝ) (n : ℕ) (M : ℝ) (z : Phase (Sp n)) : Prop where
  pos : 0 < mm z
  P : |1 / (n : ℝ) * ‖mid ℓ n z‖ ^ 2 - 1| ≤ C * (M * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ))
  P2 : C * (M * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) ≤ 1 / 2
  d0 : 0 < dl ℓ n z
  d : dl ℓ n z ≤ 2 * ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)
  d1 : 2 * ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ) ≤ 1
  b : |bt ℓ n z| ≤ C * (M * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ))
  tanh_eq : ‖mid ℓ n z‖ * tanh (bt ℓ n z + dl ℓ n z / 2) = ⟪mid ℓ n z, (z.2 : Sp n)⟫
  rot : ‖V ℓ n (step ℓ n z) - rot (√2 * (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ))) (V ℓ n z)‖ ≤
    C * (M * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ))

theorem local_strong {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ C, 0 < C ∧ ∃ t₀, 0 < t₀ ∧ LocalStep ℓ C t₀ ∧ ∀ (n : ℕ) (M : ℝ) (z : Phase (Sp n)),
    0 < n → tt n ≤ t₀ → 1 ≤ M → M * tt n ≤ 1 → ‖V ℓ n z‖ ≤ M → Close ℓ C n M z := by
  obtain ⟨C, hC, t₀, h0, H⟩ := local_step hℓ
  refine ⟨C, hC, min t₀ (min 1 (min (1 / (2 * C)) (1 / (2 * ℓ)))), by positivity,
    fun t M V t0 t1 M1 Mt hV => H t M V t0 (t1.trans (min_le_left _ _)) M1 Mt hV, fun n M z hn ht M1 Mt hV => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ : tt n ≤ t₀ ∧ tt n ≤ 1 ∧ tt n ≤ 1 / (2 * C) ∧ tt n ≤ 1 / (2 * ℓ) := by simpa [le_min_iff] using ht
  have t0 := tt_pos n
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨⟨a1, -⟩, ⟨b1, b2, -, b4, -⟩, c1, d1, d2⟩ := H (tt n) M (V ℓ n z) t0 h1 M1 Mt hV
  have e4 := tt_four n
  have e2 := tt_two n
  have y0 : 0 < ‖mid ℓ n z‖ := by
    rw [PP_mid hn] at d2; exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at d2; simp at d2
  have T : ‖mid ℓ n z‖ * tanh (bt ℓ n z + dl ℓ n z / 2) = ⟪mid ℓ n z, (z.2 : Sp n)⟫ := by
    rw [inner_mid hn, bt_eq hn, dl_eq hn, ← d1, PP_mid hn, sqrt_sq (norm_nonneg _)]
  have pz : 0 < mm z := by
    have uu : ⟪(z.2 : Sp n), (z.2 : Sp n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
    have e : mm z = ‖mid ℓ n z‖ ^ 2 - ⟪mid ℓ n z, (z.2 : Sp n)⟫ ^ 2 := by
      have := PP_mid (ℓ := ℓ) hn z
      rw [PP, nn_tt, re_eq hn] at this
      rw [inner_mid hn, ← this]; ring
    rw [e, ← T, mul_pow]
    have := tanh_sq_lt_one (bt ℓ n z + dl ℓ n z / 2)
    nlinarith [pow_pos y0 2]
  refine ⟨pz, ?_, ?_, by rw [dl_eq hn]; exact b1, by rw [dl_eq hn, ← e2]; exact b2, ?_, by rw [bt_eq hn, ← e4]; exact b4, T, ?_⟩
  · rw [← e4, one_div_mul_eq_div, ← PP_mid hn, ← nn_tt n]; rw [nn_tt n] at a1 ⊢; exact a1
  · rw [← e4]
    calc C * (M * tt n ^ 4) = C * tt n * ((M * tt n) * tt n ^ 2) := by ring
      _ ≤ C * tt n * (1 * 1) := by gcongr; exact pow_le_one₀ t0.le h2
      _ ≤ C * (1 / (2 * C)) * (1 * 1) := by gcongr
      _ = 1 / 2 := by field_simp
  · rw [← e2]
    calc 2 * ℓ * tt n ^ 2 = 2 * ℓ * tt n * tt n := by ring
      _ ≤ 2 * ℓ * (1 / (2 * ℓ)) * 1 := by gcongr
      _ = 1 := by field_simp
  · rw [(step_V hn z hℓ pz).1, ← e2, ← e4]; exact c1

/-- `lem:beskos-local` for the sampler: for `D ≥ D₁` and `1 ≤ M ≤ D^{1/8}`, every state with `|V| ≤ M`. -/
theorem local_step {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ (C : ℝ) (D₁ : ℕ), 0 < C ∧ ∀ (n : ℕ) (M : ℝ) (z : Phase (Sp n)), D₁ ≤ n + 1 → 1 ≤ M →
    M ≤ ((n : ℝ) + 1) ^ (1 / 8 : ℝ) → ‖V ℓ n z‖ ≤ M → Close ℓ C n M z := by
  obtain ⟨C, hC, t₀, h0, -, H⟩ := local_strong hℓ
  obtain ⟨D₁, h2, hD⟩ := large h0
  refine ⟨C, D₁, hC, fun n M z hn M1 M2 hV => H n M z (by omega) (hD n hn) M1 ?_ hV⟩
  rw [← tt_inv, le_div_iff₀ (tt_pos n)] at M2; exact M2

/-- `lem:beskos-orbit` for the sampler, `C₂ = 4 C₁ ϑ/ℓ`: for `D ≥ D₂`, `1 ≤ M ≤ D^{1/8}/2` and `|V₀| ≤ M`, and all steps with
`k h_⊥ ≤ 2ϑ`. -/
theorem orbit {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∃ (C : ℝ) (D₂ : ℕ), 0 < C ∧ ∀ (n : ℕ) (M : ℝ) (z : Phase (Sp n)), D₂ ≤ n + 1 →
    1 ≤ M → M ≤ ((n : ℝ) + 1) ^ (1 / 8 : ℝ) / 2 → ‖V ℓ n z‖ ≤ M →
    ∀ k : ℕ, k * (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) ≤ 2 * ϑ →
      ‖V ℓ n ((step ℓ n)^[k] z) - rot (k * (√2 * (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)))) (V ℓ n z)‖ ≤
        2 * C * M * k * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) ∧
      2 * C * M * k * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) ≤ 4 * C * ϑ / ℓ * (M * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) ∧
      4 * C * ϑ / ℓ * (M * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) ≤ M ∧ ‖V ℓ n ((step ℓ n)^[k] z)‖ ≤ 2 * M ∧
      Close ℓ C n (2 * M) ((step ℓ n)^[k] z) := by
  obtain ⟨C, hC, t₀, h0, L, H⟩ := local_strong hℓ
  obtain ⟨D₂, h2, hD⟩ := large (t₀ := min t₀ (min 1 (ℓ / (4 * C * ϑ)))) (by positivity)
  refine ⟨C, D₂, hC, fun n M z hn M1 M2 hV => ?_⟩
  obtain ⟨t1, t2, t3⟩ : tt n ≤ t₀ ∧ tt n ≤ 1 ∧ tt n ≤ ℓ / (4 * C * ϑ) := by simpa [le_min_iff] using hD n hn
  have t0 := tt_pos n
  have n0 : 0 < n := by omega
  have Mt : 2 * M * tt n ≤ 1 := by
    rw [← tt_inv, le_div_iff₀ two_pos, le_div_iff₀ t0] at M2; linarith
  have hs : 4 * C * ϑ / ℓ * tt n ^ 2 ≤ 1 := by
    calc 4 * C * ϑ / ℓ * tt n ^ 2 = 4 * C * ϑ / ℓ * tt n * tt n := by ring
      _ ≤ 4 * C * ϑ / ℓ * (ℓ / (4 * C * ϑ)) * 1 := by gcongr
      _ = 1 := by field_simp
  -- the scalar orbit
  let U : ℕ → ℂ := fun k => (Phi ℓ (tt n))^[k] (V ℓ n z)
  have hU : ∀ k, U (k + 1) = Phi ℓ (tt n) (U k) := fun k => Function.iterate_succ_apply' _ _ _
  have O := fun k hk => Trajectory.orbit L hℓ hC t0 t1 M1 Mt hs hU hV k hk
  rw [← tt_two, ← tt_four]
  have key : ∀ k : ℕ, k * (ℓ * tt n ^ 2) ≤ 2 * ϑ → V ℓ n ((step ℓ n)^[k] z) = U k ∧ 0 < mm ((step ℓ n)^[k] z) := fun k => by
    induction k with
    | zero => intro _; exact ⟨rfl, (H n M z n0 t1 M1 (by nlinarith) hV).pos⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b⟩ := ih (by push_cast at hk; nlinarith [mul_pos hℓ (pow_pos t0 2)])
      obtain ⟨c, d⟩ := step_V n0 ((step ℓ n)^[k] z) hℓ b
      rw [Function.iterate_succ_apply', c, a, hU]; exact ⟨rfl, d⟩
  intro k hk
  obtain ⟨o1, o2, o3⟩ := O k hk
  have e := (key k hk).1
  refine ⟨by rw [e]; exact o1, o2, ?_, by rw [e]; exact o3, H n (2 * M) _ n0 t1 (by linarith) Mt (by rw [e]; exact o3)⟩
  calc 4 * C * ϑ / ℓ * (M * tt n ^ 2) = M * (4 * C * ϑ / ℓ * tt n ^ 2) := by ring
    _ ≤ M * 1 := by gcongr
    _ = M := mul_one M

/-- `thm:beskos` for the sampler, with `K = ⌊ϑ/h_⊥ + 1/2⌋` and `V₀ = (m̃₀ + κ) + i q₀`. -/
theorem uniform {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∃ (C : ℝ) (D₀ : ℕ), 0 < C ∧ ∀ (n : ℕ) (z : Phase (Sp n)), D₀ ≤ n + 1 →
    ‖V ℓ n z‖ ≤ ((n : ℝ) + 1) ^ (1 / 8 : ℝ) / 2 →
    |MartsLimit.W ℓ ϑ n z - Flim ℓ ϑ (V ℓ n z)| ≤ C * (1 + ‖V ℓ n z‖) * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨C, hC, t₀, h0, H⟩ := uniform_limit hℓ hϑ
  obtain ⟨C', hC', t₁, h1, -, H'⟩ := local_strong hℓ
  obtain ⟨D₀, h2, hD⟩ := large (t₀ := min (min t₀ t₁) (1 / 2)) (by positivity)
  refine ⟨C, D₀, hC, fun n z hn hV => ?_⟩
  obtain ⟨⟨t1, t2⟩, t3⟩ : (tt n ≤ t₀ ∧ tt n ≤ t₁) ∧ tt n ≤ 1 / 2 := by simpa [le_min_iff] using hD n hn
  have t0 := tt_pos n
  have n0 : 0 < n := by omega
  have pz : 0 < mm z := by
    refine (H' n (1 / tt n) z n0 t2 ?_ (by field_simp; exact le_rfl) (hV.trans ?_)).pos
    · rw [le_div_iff₀ t0]; linarith
    · rw [← tt_inv]; have : 0 < 1 / tt n := by positivity
      linarith
  have c : cod (Sp n) = n := cod_Sp n
  have E := energy_eq (z := z) hℓ t0 (by rw [nn_tt, c]) (by rw [c]; exact n0) (steps ℓ ϑ (tt n)) pz
  have eW : MartsLimit.W ℓ ϑ n z = WW ℓ (tt n) (steps ℓ ϑ (tt n)) (V ℓ n z) := by
    rw [V_eq, ← E, MartsLimit.W, hh_tt, steps, tt_two]
  rw [eW, ← tt_two]
  refine H (tt n) (steps ℓ ϑ (tt n)) (fun k => (Phi ℓ (tt n))^[k] (V ℓ n z)) t0 t1 (by rw [tt_inv]; exact hV) ?_ fun k =>
    Function.iterate_succ_apply' _ _ _
  exact floor_steps (by positivity) hϑ

end RTS.BeskosSampler
