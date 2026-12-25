import RTS.Accuracy.Epochs.HeatLimit

/-!
# The price of symmetric epochs, part 5: responses for small steps (paper: `app:epochs`, online appendix: `prop:f-symmetric`)

`resp γ h d` is the response of the position to a unit error, `d` steps after the step of the error. Let `h → 0` and let the time `m h` of an epoch
converge to `T`.

* `response_limit`: `resp γ h d / h` is close to `S γ (d h)`, uniformly over the steps of any fixed number of double epochs.
* `response_bound`: `k` double epochs after the error the response is at most `C r^k h` with `r < 1`, uniformly for small steps. This follows from
  `uniform_decay`: the powers of a convergent sequence of matrices decay uniformly if the powers of the limit converge to zero.
-/

open Filter Topology Finset Matrix

namespace RTS.EpochCost

open EpoHeat Langevin RefreshExpansion

/-! ### Powers of a convergent sequence -/

/-- If `A_j → A₀` and the powers of `A₀` converge to zero, then the powers of `A_j` decay geometrically, uniformly for large `j`. -/
theorem uniform_decay {R : Type*} [NormedRing R] {A : ℕ → R} {A₀ : R} (hA : Tendsto A atTop (𝓝 A₀)) (h0 : Tendsto (fun k => A₀ ^ k) atTop (𝓝 0)) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∃ C, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ k, ‖A j ^ k‖ ≤ C * r ^ k := by
  obtain ⟨n, hn, hn1⟩ : ∃ n, ‖A₀ ^ n‖ < 1 / 2 ∧ 1 ≤ n :=
    ((h0.norm.eventually_lt_const (show ‖(0 : R)‖ < 1 / 2 by rw [norm_zero]; norm_num)).and (eventually_ge_atTop 1)).exists
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have first : ∀ᶠ j in atTop, ∀ s ∈ range n, ‖A j ^ s‖ < ‖A₀ ^ s‖ + 1 :=
    (Filter.eventually_all_finset _).mpr fun s _ => ((hA.pow s).norm).eventually_lt_const (by linarith)
  have half := ((hA.pow n).norm).eventually_lt_const hn
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ s ∈ range n, (‖A₀ ^ s‖ + 1) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 + -(1 / (2 * n)) := ⟨_, rfl⟩
  have q1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have q0 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have r0 : 0 < r := by rw [hr]; linarith
  have r1 : r < 1 := by rw [hr]; linarith
  have rn : 1 / 2 ≤ r ^ n := by
    have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (2 * n)) by linarith) n
    have e : 1 + (n : ℝ) * -(1 / (2 * n)) = 1 / 2 := by field_simp; norm_num
    rwa [e, ← hr] at b
  refine ⟨r, r0, r1, 2 * B, by positivity, ?_⟩
  filter_upwards [first, half] with j h1 h2 k
  have e := Nat.div_add_mod k n
  have s1 : k % n < n := Nat.mod_lt _ hn1
  have key : ∀ q, ‖A j ^ (n * q + k % n)‖ ≤ (1 / 2) ^ q * B := fun q => by
    induction q with
    | zero =>
      rw [mul_zero, zero_add, pow_zero, one_mul, hB]
      exact (h1 _ (mem_range.mpr s1)).le.trans (single_le_sum (f := fun s => ‖A₀ ^ s‖ + 1) (fun _ _ => by positivity) (mem_range.mpr s1))
    | succ q ih =>
      rw [show n * (q + 1) + k % n = n + (n * q + k % n) by ring, pow_add]
      calc ‖A j ^ n * A j ^ (n * q + k % n)‖ ≤ ‖A j ^ n‖ * ‖A j ^ (n * q + k % n)‖ := norm_mul_le _ _
        _ ≤ 1 / 2 * ((1 / 2) ^ q * B) := mul_le_mul h2.le ih (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  have h3 := key (k / n)
  rw [e] at h3
  have h4 : (1 / 2 : ℝ) ^ (k / n) ≤ r ^ (n * (k / n)) := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) rn _
  have h5 : r ^ (n * (k / n)) * (1 / 2) ≤ r ^ k := by
    calc r ^ (n * (k / n)) * (1 / 2) ≤ r ^ (n * (k / n)) * r ^ (k % n) :=
          mul_le_mul_of_nonneg_left (rn.trans (pow_le_pow_of_le_one r0.le r1.le s1.le)) (by positivity)
      _ = r ^ k := by rw [← pow_add, e]
  calc ‖A j ^ k‖ ≤ (1 / 2) ^ (k / n) * B := h3
    _ ≤ 2 * r ^ k * B := mul_le_mul_of_nonneg_right (by linarith) B0
    _ = _ := by ring

/-! ### The responses for small steps -/

variable {γ T : ℝ} {h : ℕ → ℝ} {m : ℕ → ℕ}

theorem resp_entries (γ h : ℝ) (d : ℕ) : resp γ h d = (stepM γ h ^ d) 0 0 * (h ^ 2 / 2) + (stepM γ h ^ d) 0 1 * (ca γ h * h) := by
  simp [resp, errV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem double_time (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) (k : ℕ) :
    Tendsto (fun j => (((m j + m j) * k : ℕ) : ℝ) * h j) atTop (𝓝 ((T + T) * k)) :=
  ((hm.add hm).mul_const (k : ℝ)).congr fun j => by push_cast; ring

/-- **The response at the time `d h`** is close to `h S γ (d h)`, uniformly over any number `k` of double epochs. -/
theorem response_limit (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T))
    (k : ℕ) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ d ≤ (m j + m j) * k, |resp γ (h j) d / h j - S γ (d * h j)| ≤ e j := by
  obtain ⟨ε, l, H⟩ := entry_uniform (γ := γ) hpos h0 (double_time hm k)
  have c1 := ca_limit (γ := γ) h0
  refine ⟨fun j => (1 + ε j) * (h j / 2) + ε j + |ca γ (h j) - 1|, ?_, ?_⟩
  · have := (((l.const_add 1).mul (h0.div_const 2)).add l).add (c1.sub_const 1).abs
    simpa using this
  · filter_upwards [H] with j hj d hd
    have hp := hpos j
    have t0 : 0 ≤ (d : ℝ) * h j := by positivity
    have a0 := hj d hd 0 0
    have a1 := hj d hd 0 1
    have b0 : |flow γ (d * h j) 0 0| ≤ 1 := C_le hγ.le t0
    have b1 : |flow γ (d * h j) 0 1| ≤ 1 := S_le hγ.le t0
    have c0 : 0 < ca γ (h j) := ca_pos _ _
    have c2 : ca γ (h j) ≤ 1 := (ca_lt hγ hp).le
    obtain ⟨x, hx⟩ : ∃ x, x = (stepM γ (h j) ^ d) 0 0 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = (stepM γ (h j) ^ d) 0 1 := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = flow γ (d * h j) 0 1 := ⟨_, rfl⟩
    have eS : S γ (d * h j) = s := hs.symm
    rw [← hx] at a0
    rw [← hy, ← hs] at a1
    rw [← hs] at b1
    have x1 : |x| ≤ 1 + ε j := by
      calc |x| = |flow γ (d * h j) 0 0 + (x - flow γ (d * h j) 0 0)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add b0 a0)
    have e : resp γ (h j) d / h j - S γ (d * h j) = x * (h j / 2) + (y - s) * ca γ (h j) + s * (ca γ (h j) - 1) := by
      rw [resp_entries, ← hx, ← hy, eS]; field_simp; ring
    rw [e]
    refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < h j / 2)]
      exact mul_le_mul_of_nonneg_right x1 (by positivity)
    · rw [abs_mul, abs_of_pos c0]
      exact (mul_le_mul a1 c2 c0.le ((abs_nonneg _).trans a1)).trans_eq (mul_one _)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right b1 (abs_nonneg _)).trans_eq (one_mul _)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra Matrix.linfty_opNormOneClass in
/-- **A geometric bound for the responses**, uniformly for small steps: `k` double epochs later they are at most `C r^k h`. -/
theorem response_bound (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (T0 : 0 < T)
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) : ∃ r, 0 < r ∧ r < 1 ∧ ∃ C, 0 ≤ C ∧
      ∀ᶠ j in atTop, ∀ k, ∀ i ≤ m j + m j, |resp γ (h j) ((m j + m j) * k + i)| ≤ C * r ^ k * h j := by
  have hm2 : Tendsto (fun j => ((m j + m j : ℕ) : ℝ) * h j) atTop (𝓝 (T + T)) := (hm.add hm).congr fun j => by push_cast; ring
  obtain ⟨ε, l, H⟩ := entry_uniform (γ := γ) hpos h0 hm2
  obtain ⟨c, c0, K, K0, hK⟩ := flow_decay hγ
  have fK : ∀ t, 0 ≤ t → ∀ a b, |flow γ t a b| ≤ K := fun t ht a b =>
    (hK t ht a b).trans (mul_le_of_le_one_right K0 (Real.exp_le_one_iff.mpr (by nlinarith)))
  have cf : ∀ a b, Continuous fun t => flow γ t a b := fun a b => by
    fin_cases b
    · exact continuous_iff_continuousAt.mpr fun t => (deriv_zero γ t a).continuousAt
    · exact continuous_iff_continuousAt.mpr fun t => (deriv_one γ t a).continuousAt
  -- one double epoch without noise converges
  have hA : Tendsto (fun j => stepM γ (h j) ^ (m j + m j)) atTop (𝓝 (flow γ (T + T))) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have l1 := ((cf a b).tendsto (T + T)).comp hm2
    have l2 : Tendsto (fun j => (stepM γ (h j) ^ (m j + m j)) a b - flow γ (((m j + m j : ℕ) : ℝ) * h j) a b) atTop (𝓝 0) :=
      squeeze_zero_norm' (by filter_upwards [H] with j hj using hj _ le_rfl a b) l
    have := l2.add l1
    rw [zero_add] at this
    exact this.congr fun j => by simp
  have h0A : Tendsto (fun k => flow γ (T + T) ^ k) atTop (𝓝 0) := by
    simp only [flow_pow]
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    exact (flow_tendsto hγ a b).comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  obtain ⟨r, r0, r1, B, B0, hB⟩ := uniform_decay hA h0A
  have entry : ∀ (X : Matrix (Fin 2) (Fin 2) ℝ) a b, |X a b| ≤ ‖X‖ := fun X a b => by
    have h1 : ‖X a b‖₊ ≤ ‖X‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact (single_le_sum (f := fun j => ‖X a j‖₊) (fun _ _ => zero_le) (mem_univ b)).trans
        (Finset.le_sup (f := fun i => ∑ j, ‖X i j‖₊) (mem_univ a))
    exact_mod_cast h1
  refine ⟨r, r0, r1, 4 * B * (K + 1), by positivity, ?_⟩
  filter_upwards [H, hB, l.eventually_lt_const one_pos, h0.eventually_lt_const (show (0 : ℝ) < 2 by norm_num)] with j h1 h2 h3 h4 k i hi
  have hp := hpos j
  have c1 : ca γ (h j) ≤ 1 := (ca_lt hγ hp).le
  have c2 : 0 < ca γ (h j) := ca_pos _ _
  -- the responses inside a double epoch
  have inner : ∀ b, |(stepM γ (h j) ^ i *ᵥ errV γ (h j)) b| ≤ 2 * (K + 1) * h j := fun b => by
    have x : ∀ a, |(stepM γ (h j) ^ i) b a| ≤ K + 1 := fun a => by
      calc |(stepM γ (h j) ^ i) b a| = |flow γ (i * h j) b a + ((stepM γ (h j) ^ i) b a - flow γ (i * h j) b a)| := by congr 1; ring
        _ ≤ K + ε j := (abs_add_le _ _).trans (add_le_add (fK _ (by positivity) b a) (h1 i hi b a))
        _ ≤ K + 1 := by linarith
    have e : (stepM γ (h j) ^ i *ᵥ errV γ (h j)) b = (stepM γ (h j) ^ i) b 0 * (h j ^ 2 / 2) + (stepM γ (h j) ^ i) b 1 * (ca γ (h j) * h j) := by
      simp [errV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < h j ^ 2 / 2), abs_of_pos (by positivity : 0 < ca γ (h j) * h j)]
    have y1 : h j ^ 2 / 2 ≤ h j := by nlinarith
    have y2 : ca γ (h j) * h j ≤ h j := mul_le_of_le_one_left hp.le c1
    calc _ ≤ (K + 1) * h j + (K + 1) * h j := add_le_add (mul_le_mul (x 0) y1 (by positivity) (by positivity))
          (mul_le_mul (x 1) y2 (by positivity) (by positivity))
      _ = _ := by ring
  have e : resp γ (h j) ((m j + m j) * k + i) = ∑ b, ((stepM γ (h j) ^ (m j + m j)) ^ k) 0 b * (stepM γ (h j) ^ i *ᵥ errV γ (h j)) b := by
    rw [resp, pow_add, pow_mul, ← Matrix.mulVec_mulVec]; rfl
  have o : ∀ b, |((stepM γ (h j) ^ (m j + m j)) ^ k) 0 b| ≤ B * r ^ k := fun b => (entry _ 0 b).trans (h2 k)
  rw [e, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ B * r ^ k * (2 * (K + 1) * h j) + B * r ^ k * (2 * (K + 1) * h j) :=
        add_le_add (mul_le_mul (o 0) (inner 0) (abs_nonneg _) (by positivity)) (mul_le_mul (o 1) (inner 1) (abs_nonneg _) (by positivity))
    _ = _ := by ring

end RTS.EpochCost
