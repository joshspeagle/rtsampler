import RTS.Langevin.FixedDimension.ControlledPaths
/-!
# Two-parameter controls and the end point of the path (part of `res:finiteD`(i))

The control `B k = x s + b s (1 - s)`, `s = k / N`, with `b = 6 y / c - 3 x` and `c = 2 √R₀ cos ψ₀`. The end point `(ψ, R / θ²)`
as a function of `(x, y)` differs from the identity by a contraction with constant `1/2` on a ball of radius `ρ θ` (`path_main`).
-/
open Real Finset
open scoped RealInnerProductSpace

namespace RTS.FinDCtrl
open FinDPath

/-- The control. -/
noncomputable def Bq (N : ℕ) (x b : ℝ) (k : ℕ) : ℝ := x * (k / N) + b * ((k / N) * (1 - k / N))
/-- The second parameter of the control. -/
noncomputable def bb (p₀ z : ℝ × ℝ) : ℝ := 6 * z.2 / (2 * √p₀.2 * cos p₀.1) - 3 * z.1

variable {N : ℕ} {x x' b b' : ℝ}

theorem Bq_zero : Bq N x b 0 = 0 := by simp [Bq]

theorem Bq_end (hN : 0 < N) : Bq N x b N = x := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [Bq, div_self this]; ring

theorem Bq_sub (k : ℕ) : Bq N x b k - Bq N x' b' k = Bq N (x - x') (b - b') k := by unfold Bq; ring

theorem Bq_abs (hN : 0 < N) {k : ℕ} (hk : k ≤ N) : |Bq N x b k| ≤ |x| + |b| := by
  have N0 : (0 : ℝ) < N := by positivity
  have s0 : (0 : ℝ) ≤ k / N := by positivity
  have s1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one N0]; exact_mod_cast hk
  have s2 : 0 ≤ (k : ℝ) / N * (1 - k / N) := mul_nonneg s0 (by linarith)
  have s3 : (k : ℝ) / N * (1 - k / N) ≤ 1 := by nlinarith
  unfold Bq
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg s0]; exact mul_le_of_le_one_right (abs_nonneg _) s1
  · rw [abs_mul, abs_of_nonneg s2]; exact mul_le_of_le_one_right (abs_nonneg _) s3

theorem Bq_step (hN : 0 < N) {k : ℕ} (hk : k < N) : (N : ℝ) * |Bq N x b (k + 1) - Bq N x b k| ≤ |x| + |b| := by
  have N0 : (0 : ℝ) < N := by positivity
  have e : (N : ℝ) * (Bq N x b (k + 1) - Bq N x b k) = x + b * (1 - (2 * k + 1) / N) := by
    unfold Bq; push_cast; field_simp; ring
  have s1 : |1 - (2 * (k : ℝ) + 1) / N| ≤ 1 := by
    have a : (2 * (k : ℝ) + 1) / N ≤ 2 := by
      rw [div_le_iff₀ N0]
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      linarith
    have b : 0 ≤ (2 * (k : ℝ) + 1) / N := by positivity
    rw [abs_le]; constructor <;> linarith
  have a : ∀ y : ℝ, (N : ℝ) * |y| = |N * y| := fun y => by rw [abs_mul, abs_of_pos N0]
  rw [a, e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) s1

theorem Bq_sum (hN : 0 < N) : ∑ i ∈ range N, Bq N x b i = N * (x / 2 + b / 6) - (x / 2 + b / (6 * N)) := by
  have N0 : (N : ℝ) ≠ 0 := by positivity
  have h : ∀ k : ℕ, ∑ i ∈ range k, Bq N x b i =
      x * (k * (k - 1) / (2 * N)) + b * (k * (k - 1) / (2 * N) - k * (k - 1) * (2 * k - 1) / (6 * N ^ 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; unfold Bq; push_cast; field_simp; ring
  rw [h]; field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Kb : Set (ℝ × ℝ)} {F H : ℝ × (ℝ × ℝ) × E → ℝ} {C δ : ℝ} {n : E}

/-- The path with the control given by `z`. -/
noncomputable def pz (F H : ℝ × (ℝ × ℝ) × E → ℝ) (n : E) (h : ℝ) (N : ℕ) (p₀ : ℝ × ℝ) (ξ : ℕ → E) (z : ℝ × ℝ) : ℕ → ℝ × ℝ :=
  pt F H n h p₀ (ee n ξ (Bq N z.1 (bb p₀ z)))
/-- The scaled end point. -/
noncomputable def fin (F H : ℝ × (ℝ × ℝ) × E → ℝ) (n : E) (h θ : ℝ) (N : ℕ) (p₀ : ℝ × ℝ) (ξ : ℕ → E) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((pz F H n h N p₀ ξ z N).1, (pz F H n h N p₀ ξ z N).2 / θ ^ 2)

theorem zc (z : ℝ × ℝ) : |z.1| ≤ ‖z‖ ∧ |z.2| ≤ ‖z‖ := by
  rw [Prod.norm_def]; exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem size {p₀ z : ℝ × ℝ} (C1 : 1 ≤ C) (hc : 1 / C ≤ 2 * √p₀.2 * cos p₀.1) : |z.1| + |bb p₀ z| ≤ 10 * C * ‖z‖ := by
  obtain ⟨z1, z2⟩ := zc z
  have C0 : 0 < C := by linarith
  have c0 : 0 < 2 * √p₀.2 * cos p₀.1 := (by positivity : 0 < 1 / C).trans_le hc
  have i : (2 * √p₀.2 * cos p₀.1)⁻¹ ≤ C := by
    rw [inv_le_comm₀ c0 C0, ← one_div]; exact hc
  have : |bb p₀ z| ≤ 6 * (‖z‖ * C) + 3 * ‖z‖ := by
    unfold bb
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [mul_div_assoc, abs_mul, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr c0), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      gcongr
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
  have := norm_nonneg z
  nlinarith

/-- **The end point as a function of the control.** -/
theorem path_main (L : Loc Kb F H C δ) (hn : ‖n‖ = 1) {μ c₁ S : ℝ} (μ0 : 0 < μ) (c0 : 0 ≤ c₁) (S1 : 1 ≤ S) : ∃ K₆, 0 ≤ K₆ ∧
    ∀ ρ, 0 < ρ →
    ∃ θ₀, 0 < θ₀ ∧ θ₀ ≤ 1 ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ (N : ℕ) (h : ℝ), 0 < h → N * h = θ ^ 2 → h ≤ θ ^ 4 → ∀ p₀ : ℝ × ℝ,
      (∀ p, ‖p - p₀‖ ≤ μ → p ∈ Kb) → ∀ ξ : ℕ → E, ∑ k ∈ range N, (h + ‖ξ k‖ ^ 2) ≤ S * θ ^ 2 →
      (∀ k ≤ N, |∑ i ∈ range k, ⟪ξ i, n⟫| ≤ c₁ * θ) →
      (∀ z : ℝ × ℝ, ‖z‖ ≤ ρ * θ → ∀ k ≤ N, pz F H n h N p₀ ξ z k ∈ Kb ∧ (k < N → ‖ee n ξ (Bq N z.1 (bb p₀ z)) k‖ ≤ δ)) ∧
      (∀ z, ‖z‖ ≤ ρ * θ → ∀ z', ‖z'‖ ≤ ρ * θ →
        ‖fin F H n h θ N p₀ ξ z - fin F H n h θ N p₀ ξ z' - (z - z')‖ ≤ 1 / 2 * ‖z - z'‖) ∧
      ‖fin F H n h θ N p₀ ξ 0 - (p₀.1, p₀.2 / θ ^ 2 + 2 * √p₀.2 * sin p₀.1)‖ ≤ K₆ * θ := by
  have C1 := L.C1
  have C0 : 0 < C := by linarith
  have S0 : 0 < S := by linarith
  have d0 := L.d0
  refine ⟨(c₁ + 3 * C * S + C) + C * (4 + (c₁ + 3 * C * S + C)) * (1 + S), by positivity, fun ρ ρ0 => ?_⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 10 * C * ρ := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = c₁ + W + 3 * C * S + C := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 10 * C := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K₃, K₃ = C * (C * (2 * A + 1) + A + (2 * K₀ + 4) * (A + 1) + C * (7 * A + 3) * S) := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; positivity
  have K00 : 0 < K₀ := by rw [hK₀]; positivity
  have A0 : 0 < A := by rw [hA]; positivity
  have K30 : 0 < K₃ := by rw [hK₃]; positivity
  have C2 : 0 < C * (7 * A + 3) * S := by positivity
  have C3 : 0 < C * (2 * A + 1) := by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + W + 3 * S / δ ^ 2 + K₀ / μ + 1 / δ + 2 * (C * (7 * A + 3) * S) + C * (2 * A + 1) +
    2 * (K₃ * (1 + S)) + 2 * (C * A) := ⟨_, rfl⟩
  have m1 : 0 < 3 * S / δ ^ 2 := by positivity
  have m2 : 0 < K₀ / μ := by positivity
  have m3 : 0 < 1 / δ := by positivity
  have m4 : 0 < K₃ * (1 + S) := by positivity
  have m5 : 0 < C * A := by positivity
  have M1 : 1 ≤ M := by rw [hM]; linarith
  have M0 : 0 < M := by linarith
  refine ⟨1 / M, by positivity, by rw [div_le_one M0]; exact M1, fun θ θ0 hθ N h h0 hN h4 p₀ hp ξ hg hξ => ?_⟩
  have hMθ : M * θ ≤ 1 := by rwa [le_div_iff₀' M0] at hθ
  have use : ∀ a, 0 ≤ a → a ≤ M → a * θ ≤ 1 := fun a _ ha => (mul_le_mul_of_nonneg_right ha θ0.le).trans hMθ
  have θ1 : θ ≤ 1 := by simpa using use 1 zero_le_one M1
  have sc : Sc θ h N S fun k => h + ‖ξ k‖ ^ 2 := ⟨θ0, θ1, h0, hN, h4, fun k => by linarith [sq_nonneg ‖ξ k‖], hg⟩
  obtain ⟨t1, t2, t3⟩ := sc.h2
  have t0 := pow_pos θ0 2
  have n1 : W * θ ≤ 1 := use W W0.le (by rw [hM]; linarith)
  have n2 : 3 * S * θ ≤ δ ^ 2 := by
    have := use (3 * S / δ ^ 2) m1.le (by rw [hM]; linarith)
    rwa [div_mul_eq_mul_div, div_le_one (by positivity)] at this
  have n3 : K₀ * θ ≤ μ := by
    have := use (K₀ / μ) m2.le (by rw [hM]; linarith)
    rwa [div_mul_eq_mul_div, div_le_one μ0] at this
  have n4 : θ ≤ δ := by
    have := use (1 / δ) m3.le (by rw [hM]; linarith)
    rwa [div_mul_eq_mul_div, div_le_one d0, one_mul] at this
  have n5 : 2 * (C * (7 * A + 3) * S) * θ ≤ 1 := use _ (by positivity) (by rw [hM]; linarith)
  have n6 : C * (2 * A + 1) * θ ≤ 1 := use _ (by positivity) (by rw [hM]; linarith)
  have n7 : (2 * (K₃ * (1 + S)) + 2 * (C * A)) * θ ≤ 1 := use _ (by positivity) (by rw [hM]; linarith)
  have hd : h ≤ δ := (t1.trans t2).trans n4
  have N0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hz | hz
    · rw [hz] at hN; simp at hN; exact absurd hN.symm (pow_pos θ0 2).ne'
    · exact hz
  have Nr : (0 : ℝ) < N := by positivity
  have pK : p₀ ∈ Kb := hp p₀ (by simpa using μ0.le)
  have cb := L.c1 p₀ pK
  -- the noise with a control
  have nz : ∀ z : ℝ × ℝ, ‖z‖ ≤ ρ * θ → ∀ k < N, ‖ee n ξ (Bq N z.1 (bb p₀ z)) k‖ ≤ δ ∧
      h + ‖ee n ξ (Bq N z.1 (bb p₀ z)) k‖ ^ 2 ≤ 3 * (h + ‖ξ k‖ ^ 2) := by
    intro z hz k hk
    have a1 := Bq_step (x := z.1) (b := bb p₀ z) N0 hk
    obtain ⟨db, hdb⟩ : ∃ db, db = Bq N z.1 (bb p₀ z) (k + 1) - Bq N z.1 (bb p₀ z) k := ⟨_, rfl⟩
    rw [← hdb] at a1
    have a2 : (N : ℝ) * |db| ≤ W * θ := by
      refine (a1.trans (size C1 cb.1)).trans ?_
      rw [hW]
      calc _ ≤ 10 * C * (ρ * θ) := by gcongr
        _ = _ := by ring
    have a3 : db ^ 2 ≤ h := by
      have b1 : θ ^ 2 * |db| ≤ h * (W * θ) := by
        rw [← hN]
        calc _ = h * (N * |db|) := by ring
          _ ≤ _ := by gcongr
      have b2 : (θ ^ 2 * |db|) ^ 2 ≤ (h * 1) ^ 2 := pow_le_pow_left₀ (by positivity) (b1.trans (by gcongr)) 2
      rw [mul_pow, sq_abs, mul_one] at b2
      have b3 : h ^ 2 ≤ (θ ^ 2) ^ 2 * h := by
        calc h ^ 2 = h * h := by ring
          _ ≤ θ ^ 4 * h := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left (b2.trans b3) (by positivity)
    have a4 : ‖ee n ξ (Bq N z.1 (bb p₀ z)) k‖ ^ 2 ≤ 2 * ‖ξ k‖ ^ 2 + 2 * db ^ 2 := by
      have c1 : ‖ee n ξ (Bq N z.1 (bb p₀ z)) k‖ ≤ ‖ξ k‖ + |db| := by
        rw [ee, ← hdb]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hn, mul_one, norm_eq_abs]
      have c2 := pow_le_pow_left₀ (norm_nonneg _) c1 2
      have c3 := sq_abs db
      nlinarith [sq_nonneg (‖ξ k‖ - |db|)]
    have a5 : h + ‖ee n ξ (Bq N z.1 (bb p₀ z)) k‖ ^ 2 ≤ 3 * (h + ‖ξ k‖ ^ 2) := by linarith [sq_nonneg ‖ξ k‖]
    refine ⟨?_, a5⟩
    have a6 : h + ‖ξ k‖ ^ 2 ≤ S * θ ^ 2 := le_trans
      (single_le_sum (f := fun k => h + ‖ξ k‖ ^ 2) (fun i _ => by positivity) (mem_range.mpr hk)) hg
    refine le_of_sq_le_sq ?_ d0.le
    calc _ ≤ 3 * (S * θ ^ 2) := by linarith
      _ ≤ 3 * (S * θ) := by gcongr
      _ ≤ δ ^ 2 := by linarith
  -- the path stays in the good set
  have st : ∀ z : ℝ × ℝ, ‖z‖ ≤ ρ * θ → ∀ k ≤ N, ‖pz F H n h N p₀ ξ z k - p₀‖ ≤ K₀ * θ := by
    intro z hz k hk
    have e : c₁ * θ + W * θ + (3 * C * S + C) * θ ^ 2 ≤ K₀ * θ := by
      have : (3 * C * S + C) * θ ^ 2 ≤ (3 * C * S + C) * θ := by gcongr
      rw [hK₀]; linarith
    refine (stay L hn sc hd Bq_zero (β := W * θ) (μ := μ) (nz z hz) (fun j hj => ?_) hξ hp (e.trans n3) k hk).trans e
    refine ((Bq_abs N0 hj).trans (size C1 cb.1)).trans ?_
    rw [hW]
    calc _ ≤ 10 * C * (ρ * θ) := by gcongr
      _ = _ := by ring
  have mem : ∀ z : ℝ × ℝ, ‖z‖ ≤ ρ * θ → ∀ k ≤ N, pz F H n h N p₀ ξ z k ∈ Kb := fun z hz k hk => hp _ ((st z hz k hk).trans n3)
  refine ⟨fun z hz k hk => ⟨mem z hz k hk, fun hk' => (nz z hz k hk').1⟩, fun z hz z' hz' => ?_, ?_⟩
  · -- the difference
    obtain ⟨D, hD⟩ : ∃ D, D = ‖z - z'‖ := ⟨_, rfl⟩
    have D0 : 0 ≤ D := by rw [hD]; exact norm_nonneg _
    have hb : bb p₀ z - bb p₀ z' = bb p₀ (z - z') := by unfold bb; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have sz : |z.1 - z'.1| + |bb p₀ z - bb p₀ z'| ≤ A * D := by
      rw [hb, hA, hD]; exact size (z := z - z') C1 cb.1
    have B1 : ∀ k ≤ N, |Bq N z.1 (bb p₀ z) k - Bq N z'.1 (bb p₀ z') k| ≤ A * D := fun k hk => by
      rw [Bq_sub]; exact (Bq_abs N0 hk).trans sz
    have B2 : ∀ k < N, θ ^ 2 * |Bq N z.1 (bb p₀ z) (k + 1) - Bq N z.1 (bb p₀ z) k -
        (Bq N z'.1 (bb p₀ z') (k + 1) - Bq N z'.1 (bb p₀ z') k)| ≤
        A * D * h := fun k hk => by
      have e : Bq N z.1 (bb p₀ z) (k + 1) - Bq N z.1 (bb p₀ z) k - (Bq N z'.1 (bb p₀ z') (k + 1) - Bq N z'.1 (bb p₀ z') k) =
          Bq N (z.1 - z'.1) (bb p₀ z - bb p₀ z') (k + 1) - Bq N (z.1 - z'.1) (bb p₀ z - bb p₀ z') k := by
        rw [← Bq_sub, ← Bq_sub]; ring
      have := (Bq_step (x := z.1 - z'.1) (b := bb p₀ z - bb p₀ z') N0 hk).trans sz
      rw [e, ← hN]
      calc _ = N * |Bq N (z.1 - z'.1) (bb p₀ z - bb p₀ z') (k + 1) - Bq N (z.1 - z'.1) (bb p₀ z - bb p₀ z') k| * h := by ring
        _ ≤ _ := by gcongr
    have s1 : C * (7 * A + 3) * (S * θ ^ 2) ≤ 1 := by
      calc _ = C * (7 * A + 3) * S * θ ^ 2 := by ring
        _ ≤ C * (7 * A + 3) * S * θ := by gcongr
        _ ≤ 1 := by
          have : 0 ≤ C * (7 * A + 3) * S * θ := by positivity
          linarith
    have s2 : C * (2 * A + 1) * θ ^ 2 ≤ 1 := le_trans (by gcongr) n6
    have d1 := diff L hn sc hd Bq_zero Bq_zero A0.le D0 (nz z hz) (nz z' hz') B1 B2 (mem z hz) (mem z' hz') s1 s2
    have d2 := diffR L sc hd A0.le S0.le D0 (nz z hz) (nz z' hz') hn B1 B2 (mem z hz) (mem z' hz') (st z hz)
        (st z' hz') s1 d1 N le_rfl
    have d3 := (d1 N le_rfl).1
    rw [← hK₃] at d2
    simp only [Bq_sub] at d2 d3
    rw [Bq_sum N0, hN] at d2
    rw [Bq_end N0] at d3
    have ez : ∀ z : ℝ × ℝ, pt F H n h p₀ (ee n ξ (Bq N z.1 (bb p₀ z))) N = pz F H n h N p₀ ξ z N := fun _ => rfl
    rw [ez, ez] at d2 d3
    obtain ⟨c, hc⟩ : ∃ c, c = 2 * √p₀.2 * cos p₀.1 := ⟨_, rfl⟩
    rw [← hc] at d2 cb
    have cp : 0 < c := (by positivity : 0 < 1 / C).trans_le cb.1
    have eb : (z.1 - z'.1) / 2 + (bb p₀ z - bb p₀ z') / 6 = (z.2 - z'.2) / c := by
      rw [hb, bb, ← hc]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [eb] at d2
    have Gs := (sc.part le_rfl).2.1
    have G0 := (sc.part le_rfl).1
    have cs : |c * (h * ((z.1 - z'.1) / 2 + (bb p₀ z - bb p₀ z') / (6 * N)))| ≤ C * A * θ ^ 2 * θ * D := by
      have a1 : |(z.1 - z'.1) / 2 + (bb p₀ z - bb p₀ z') / (6 * N)| ≤ A * D := by
        refine ((abs_add_le _ _).trans (add_le_add ?_ ?_)).trans sz
        · rw [abs_div]; exact div_le_self (abs_nonneg _) (by norm_num)
        · have : (1 : ℝ) ≤ N := by exact_mod_cast N0
          rw [abs_div]
          refine div_le_self (abs_nonneg _) ?_
          rw [abs_of_pos (by positivity)]; linarith
      rw [abs_mul, abs_mul, abs_of_pos cp, abs_of_pos h0]
      have a2 : h ≤ θ ^ 2 * θ := by
        refine h4.trans ?_
        calc θ ^ 4 = θ ^ 2 * θ ^ 2 := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ C * (θ ^ 2 * θ * (A * D)) := by gcongr; exact cb.2
        _ = _ := by ring
    have e2 : |(pz F H n h N p₀ ξ z N).2 - (pz F H n h N p₀ ξ z' N).2 - θ ^ 2 * (z.2 - z'.2)| ≤ θ ^ 2 * (1 / 2 * D) := by
      have ex : (pz F H n h N p₀ ξ z N).2 - (pz F H n h N p₀ ξ z' N).2 - θ ^ 2 * (z.2 - z'.2) =
          ((pz F H n h N p₀ ξ z N).2 - (pz F H n h N p₀ ξ z' N).2 -
            c * (h * (N * ((z.2 - z'.2) / c) - ((z.1 - z'.1) / 2 + (bb p₀ z - bb p₀ z') / (6 * N))))) -
          c * (h * ((z.1 - z'.1) / 2 + (bb p₀ z - bb p₀ z') / (6 * N))) := by
        have : c * (h * (N * ((z.2 - z'.2) / c))) = θ ^ 2 * (z.2 - z'.2) := by rw [← hN]; field_simp
        rw [← this]; ring
      rw [ex]
      refine ((abs_sub _ _).trans (add_le_add d2 cs)).trans ?_
      have : K₃ * θ * D * (θ ^ 2 + ∑ i ∈ range N, (h + ‖ξ i‖ ^ 2)) ≤ K₃ * θ * D * (θ ^ 2 + S * θ ^ 2) := by gcongr
      refine (add_le_add this le_rfl).trans ?_
      have e : K₃ * θ * D * (θ ^ 2 + S * θ ^ 2) + C * A * θ ^ 2 * θ * D =
          θ ^ 2 * (1 / 2 * (((2 * (K₃ * (1 + S)) + 2 * (C * A)) * θ) * D)) := by ring
      rw [e]
      have : ((2 * (K₃ * (1 + S)) + 2 * (C * A)) * θ) * D ≤ 1 * D := by gcongr
      gcongr; linarith
    have e1 : |(pz F H n h N p₀ ξ z N).1 - (pz F H n h N p₀ ξ z' N).1 - (z.1 - z'.1)| ≤ 1 / 2 * D := by
      refine d3.trans ?_
      calc _ ≤ C * (7 * A + 3) * (S * θ ^ 2) * D := by gcongr
        _ ≤ C * (7 * A + 3) * (S * θ) * D := by gcongr
        _ = 1 / 2 * (2 * (C * (7 * A + 3) * S) * θ) * D := by ring
        _ ≤ 1 / 2 * 1 * D := by gcongr
        _ = _ := by ring
    rw [← hD]
    refine pnorm e1 ?_
    have e : (pz F H n h N p₀ ξ z N).2 / θ ^ 2 - (pz F H n h N p₀ ξ z' N).2 / θ ^ 2 - (z.2 - z'.2) =
        ((pz F H n h N p₀ ξ z N).2 - (pz F H n h N p₀ ξ z' N).2 - θ ^ 2 * (z.2 - z'.2)) / θ ^ 2 := by field_simp
    show |(pz F H n h N p₀ ξ z N).2 / θ ^ 2 - (pz F H n h N p₀ ξ z' N).2 / θ ^ 2 - (z.2 - z'.2)| ≤ _
    rw [e, abs_div, abs_of_pos t0, div_le_iff₀ t0]
    linarith
  · -- the path without control
    obtain ⟨K, hK⟩ : ∃ K, K = c₁ + 3 * C * S + C := ⟨_, rfl⟩
    rw [← hK]
    have K0 : 0 ≤ K := by rw [hK]; positivity
    have z0 : ‖(0 : ℝ × ℝ)‖ ≤ ρ * θ := by rw [norm_zero]; positivity
    have bz : ∀ k, Bq N (0 : ℝ × ℝ).1 (bb p₀ 0) k = 0 := fun k => by simp [Bq, bb]
    have e : c₁ * θ + 0 + (3 * C * S + C) * θ ^ 2 ≤ K * θ := by
      have : (3 * C * S + C) * θ ^ 2 ≤ (3 * C * S + C) * θ := by gcongr
      rw [hK]; linarith
    have KK : K * θ ≤ μ := le_trans (by rw [hK, hK₀]; gcongr; linarith) n3
    have s0 : ∀ k ≤ N, ‖pz F H n h N p₀ ξ 0 k - p₀‖ ≤ K * θ := fun k hk =>
      (stay L hn sc hd Bq_zero (β := 0) (μ := μ) (nz 0 z0) (fun j _ => by rw [bz]; simp) hξ hp (e.trans KK) k hk).trans e
    have b0 := base L sc hd (nz 0 z0) (mem 0 z0) s0 N le_rfl
    rw [hN] at b0
    have Gs := (sc.part le_rfl).2.1
    have b1 : |(pz F H n h N p₀ ξ 0 N).2 - p₀.2 - 2 * √p₀.2 * sin p₀.1 * θ ^ 2| ≤ C * (4 + K) * θ * (θ ^ 2 + S * θ ^ 2) :=
      b0.trans (by gcongr)
    have s1 := (zc _).1.trans (s0 N le_rfl)
    have k1 : 0 ≤ C * (4 + K) * (1 + S) * θ := by positivity
    have k2 : 0 ≤ K * θ := by positivity
    refine pnorm ?_ ?_
    · refine le_trans ?_ (s1.trans ?_)
      · exact le_of_eq rfl
      · linarith
    · have ex : (pz F H n h N p₀ ξ 0 N).2 / θ ^ 2 - (p₀.2 / θ ^ 2 + 2 * √p₀.2 * sin p₀.1) =
          ((pz F H n h N p₀ ξ 0 N).2 - p₀.2 - 2 * √p₀.2 * sin p₀.1 * θ ^ 2) / θ ^ 2 := by field_simp; ring
      show |(pz F H n h N p₀ ξ 0 N).2 / θ ^ 2 - (p₀.2 / θ ^ 2 + 2 * √p₀.2 * sin p₀.1)| ≤ _
      rw [ex, abs_div, abs_of_pos t0, div_le_iff₀ t0]
      refine b1.trans ?_
      have e3 : C * (4 + K) * θ * (θ ^ 2 + S * θ ^ 2) = C * (4 + K) * (1 + S) * θ * θ ^ 2 := by ring
      rw [e3]
      gcongr
      linarith

end RTS.FinDCtrl
