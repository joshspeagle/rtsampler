import RTS.Accuracy.Epochs.CostLongDesign

/-!
# The price of symmetric epochs, part 12: the best design (paper: `app:epochs`, online appendix: `prop:f-symmetric`)

`symPrice I s κ ε` is the smallest number of passes through the data for each effective draw, over all frictions `γ > 0` and all durations `T ∈ I` of an
epoch for which the relative excess of the variance is at most `ε` in every direction. The set `s` contains the precisions of all directions, and its
largest element is one. The leading term of a price is `symLead K ε = 2 (K / (45 ε))^(1/5)` with a number `K` that depends on `κ`.

* `symPrice_limit`: over all durations, `ε^(1/5) symPrice` converges to `2 (K/45)^(1/5)` with `K = min (κ³ + κ²) κ⁵`, for every `κ ≥ 1`.
* `symPrice_limit_wide`: for `κ ≥ 4/3` this limit is `2 κ^(3/5) (1 + 1/κ)^(1/5) / 45^(1/5)`.
* `shortPrice_bounds`, `shortPrice_limit`: among the designs with `T ≤ 1/2` the limit has `K = κ³ + κ²` for every `κ ≥ 1`, and the relative error is
  at most `η` for every `ε ≤ ((η²/1024)⁶/192)⁵`, uniformly in `κ`.

The number `κ³ + κ²` belongs to the friction `1/√κ`, and `κ⁵` to a very large friction. The lower bounds distinguish short epochs (`sym_design_ge`),
long epochs with a moderate friction (`small_friction`) and long epochs with a large friction (`large_friction`).
-/

open Filter Topology Set

namespace RTS.EpochCost

open EpoHeat Langevin

variable {γ T κ ε η K : ℝ}

/-! ### Every design -/

/-- **Long epochs**: if the excess is small and `T ≥ 1/2`, then either `γ T` is so small that a draw is very expensive, or the friction is large and the
excess is almost `(T/γ)⁵ / 45`. -/
theorem long_epochs (η0 : 0 < η) (η1 : η ≤ 1) (K0 : 0 < K) : ∃ ε₀, 0 < ε₀ ∧ ∀ ε, ε ≤ ε₀ → ∀ γ T, 0 < γ → 1 / 2 ≤ T → unitSym γ T ≤ ε →
    K ≤ ε * (1 / (γ * T)) ^ 5 ∨ 1 - η ≤ 45 * ε * (γ / T) ^ 5 := by
  obtain ⟨Γ, -, ε₁, e0, large⟩ := large_friction η0 η1
  obtain ⟨c, c0, small⟩ := small_friction (le_max_left 1 Γ)
  refine ⟨min ε₁ (min (c / 4) (c ^ 2 / K)), by positivity, fun ε hε γ T hγ hT hE => ?_⟩
  have T0 : 0 < T := by linarith
  have e1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have e2 : ε ≤ c / 4 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε ≤ c ^ 2 / K := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  rcases le_total (max 1 Γ) γ with g | g
  · right
    have h := (large γ T ((le_max_right _ _).trans g) hT (hE.trans e1)).trans hE
    calc 1 - η = 45 * ((1 - η) * ((T / γ) ^ 5 / 45)) * (γ / T) ^ 5 := by field_simp
      _ ≤ 45 * ε * (γ / T) ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · left
    have h := (small γ T hγ g hT).trans hE
    obtain ⟨b, hb⟩ : ∃ b, b = γ * T := ⟨_, rfl⟩
    have b0 : 0 < b := by rw [hb]; positivity
    rw [← hb] at h ⊢
    have b1 : b < 1 := by
      by_contra hc
      rw [min_eq_left (not_lt.mp hc)] at h
      linarith
    rw [min_eq_right b1.le] at h
    have ε0 : 0 < ε := lt_of_lt_of_le (by positivity) h
    have h1 : b ^ 2 ≤ ε / c := by rw [le_div_iff₀ c0]; linarith
    have h2 : b ^ 5 ≤ (ε / c) ^ 2 := by
      calc b ^ 5 ≤ b ^ 4 := pow_le_pow_of_le_one b0.le b1.le (by norm_num)
        _ = (b ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : K * b ^ 5 ≤ ε := by
      calc K * b ^ 5 ≤ K * (ε / c) ^ 2 := mul_le_mul_of_nonneg_left h2 K0.le
        _ = ε * (ε * (K / c ^ 2)) := by field_simp
        _ ≤ ε * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ ε0.le
          calc ε * (K / c ^ 2) ≤ c ^ 2 / K * (K / c ^ 2) := mul_le_mul_of_nonneg_right e3 (by positivity)
            _ = 1 := by field_simp
        _ = ε := mul_one _
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h3

/-- **Every design** with a small excess has almost the price of the better one of the two leading terms. -/
theorem all_design_ge (hκ : 1 ≤ κ) (η0 : 0 < η) (η1 : η ≤ 1) : ∃ ε₀, 0 < ε₀ ∧ ∀ ε, ε ≤ ε₀ → ∀ γ T, 0 < γ → 0 < T → unitSym γ T ≤ ε →
    (1 - η) * (32 * min (κ ^ 3 + κ ^ 2) (κ ^ 5)) ≤ 45 * ε * (drawTime γ κ / T) ^ 5 := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  obtain ⟨K, hK⟩ : ∃ K, K = min (κ ^ 3 + κ ^ 2) (κ ^ 5) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have K1 : K ≤ κ ^ 3 + κ ^ 2 := by rw [hK]; exact min_le_left _ _
  have K2 : K ≤ κ ^ 5 := by rw [hK]; exact min_le_right _ _
  obtain ⟨ε₁, p1, long⟩ := long_epochs η0 η1 K0
  rw [← hK]
  refine ⟨min ε₁ (((η ^ 2 / 1024) ^ 6 / 192) ^ 5), by positivity, fun ε hε γ T hγ T0 hE => ?_⟩
  rcases le_total T (1 / 2) with hT | hT
  · exact (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans (sym_design_ge hκ η0 η1 hγ T0 hT hE (hε.trans (min_le_right _ _)))
  · have ε0 : 0 ≤ ε := (tsum_nonneg fun k => spread_nonneg T0.le (pairAt_continuous (continuous_S γ) _)).trans hE
    rcases long ε (hε.trans (min_le_left _ _)) γ T hγ hT hE with h | h
    · -- a moderate friction
      have p : 1 / (γ * T) ≤ drawTime γ κ / T := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right (le_trans (by linarith [mul_pos hγ k0]) (le_max_right _ _)) T0.le
      have p5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p 5) ε0
      nlinarith
    · -- a large friction
      have p : 2 * κ * (γ / T) ≤ drawTime γ κ / T := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) T0.le
      have p5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p 5) (by positivity : 0 ≤ 45 * ε)
      calc (1 - η) * (32 * K) ≤ (1 - η) * (32 * κ ^ 5) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ 45 * ε * (γ / T) ^ 5 * (32 * κ ^ 5) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = 45 * ε * (2 * κ * (γ / T)) ^ 5 := by ring
        _ ≤ _ := p5

/-! ### The price -/

/-- **The price of symmetric epochs**: the smallest number of passes through the data for each effective draw, over all frictions `γ` and all
durations `T ∈ I` of an epoch for which the relative excess of the variance is at most `ε` in every direction. Here `s` is the set of the
eigenvalues of the precision matrix. -/
noncomputable def symPrice (I s : Set ℝ) (κ ε : ℝ) : ℝ :=
  sInf {p | ∃ γ T, 0 < γ ∧ 0 < T ∧ T ∈ I ∧ (∀ lam ∈ s, symExcess γ T lam ≤ ε) ∧ p = drawTime γ κ / T}

/-- The leading term of the price. -/
noncomputable def symLead (K ε : ℝ) : ℝ := 2 * (K / (45 * ε)) ^ (1 / 5 : ℝ)

theorem symLead_pos (K0 : 0 < K) (hε : 0 < ε) : 0 < symLead K ε := by unfold symLead; positivity

theorem symLead_fifth (K0 : 0 < K) (hε : 0 < ε) : 45 * ε * symLead K ε ^ 5 = 32 * K := by
  rw [symLead, mul_pow, fifth_root (by positivity)]
  field_simp
  norm_num

theorem symPrice_bdd (hκ : 0 < κ) (I s : Set ℝ) (ε : ℝ) :
    BddBelow {p | ∃ γ T, 0 < γ ∧ 0 < T ∧ T ∈ I ∧ (∀ lam ∈ s, symExcess γ T lam ≤ ε) ∧ p = drawTime γ κ / T} :=
  ⟨0, fun _ ⟨_, _, g0, T0, _, _, e⟩ => by rw [e]; exact (div_pos (drawTime_pos g0 hκ) T0).le⟩

/-- The price is close to the leading term if there is a design with almost this price and if no admissible design is much cheaper. -/
theorem symPrice_bounds_of {I s : Set ℝ} (hκ : 0 < κ) (K0 : 0 < K) (hs : s ⊆ Ioc 0 1) (h1 : 1 ∈ s) (η0 : 0 < η) (η1 : η ≤ 1) (hε : 0 < ε)
    (up : ∃ γ T, 0 < γ ∧ 0 < T ∧ T ∈ I ∧ (∀ lam, 0 < lam → lam ≤ 1 → symExcess γ T lam ≤ ε) ∧
      45 * ε * (drawTime γ κ / T) ^ 5 ≤ (1 + η) * (32 * K))
    (low : ∀ γ T, 0 < γ → 0 < T → T ∈ I → unitSym γ T ≤ ε → (1 - η) * (32 * K) ≤ 45 * ε * (drawTime γ κ / T) ^ 5) :
    (1 - η) * symLead K ε ≤ symPrice I s κ ε ∧ symPrice I s κ ε ≤ (1 + η) * symLead K ε := by
  have L0 := symLead_pos K0 hε
  have L5 := symLead_fifth K0 hε
  have p45 : 0 < 45 * ε := by positivity
  obtain ⟨g, t, g0, t0, tI, h0', e0⟩ := up
  have h0 := fun lam (hl : lam ∈ s) => h0' lam (hs hl).1 (hs hl).2
  constructor
  · refine le_csInf ⟨_, g, t, g0, t0, tI, h0, rfl⟩ ?_
    rintro p ⟨γ, T, hγ, hT, hTI, h, rfl⟩
    have p0 : 0 < drawTime γ κ / T := div_pos (drawTime_pos hγ hκ) hT
    have h2 := low γ T hγ hT hTI (by simpa [symExcess] using h 1 h1)
    refine (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) L0.le) p0.le (by norm_num : (5 : ℕ) ≠ 0)).mp (le_of_mul_le_mul_left ?_ p45)
    refine le_trans ?_ h2
    have h4 : (1 - η) ^ 5 ≤ 1 - η := pow_le_of_le_one (by linarith) (by linarith) (by norm_num)
    calc 45 * ε * ((1 - η) * symLead K ε) ^ 5 = (1 - η) ^ 5 * (45 * ε * symLead K ε ^ 5) := by ring
      _ ≤ (1 - η) * (45 * ε * symLead K ε ^ 5) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [L5]
  · refine (csInf_le (symPrice_bdd hκ I s ε) ⟨g, t, g0, t0, tI, h0, rfl⟩).trans ?_
    refine (pow_le_pow_iff_left₀ (div_pos (drawTime_pos g0 hκ) t0).le (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).mp (le_of_mul_le_mul_left ?_ p45)
    refine e0.trans ?_
    have h4 : 1 + η ≤ (1 + η) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    calc (1 + η) * (32 * K) = (1 + η) * (45 * ε * symLead K ε ^ 5) := by rw [L5]
      _ ≤ (1 + η) ^ 5 * (45 * ε * symLead K ε ^ 5) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring

/-- **The price among the designs with short epochs**, `T ≤ 1/2`: for every `η` with `0 < η ≤ 1` and all tolerances `ε ≤ ((η²/1024)⁶/192)⁵` it differs
from the leading term by at most the fraction `η`, for every condition number `κ ≥ 1`. -/
theorem shortPrice_bounds {s : Set ℝ} (hκ : 1 ≤ κ) (hs : s ⊆ Ioc 0 1) (h1 : 1 ∈ s) (η0 : 0 < η) (η1 : η ≤ 1) (hε : 0 < ε)
    (ε1 : ε ≤ ((η ^ 2 / 1024) ^ 6 / 192) ^ 5) : (1 - η) * symLead (κ ^ 3 + κ ^ 2) ε ≤ symPrice (Ioc 0 (1 / 2)) s κ ε ∧
      symPrice (Ioc 0 (1 / 2)) s κ ε ≤ (1 + η) * symLead (κ ^ 3 + κ ^ 2) ε := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  have ε2 : ε ≤ η ^ 5 / 349920 := by
    have h1 : η ^ 2 / 1024 ≤ η / 1024 := by nlinarith
    have h2 : (η ^ 2 / 1024) ^ 6 ≤ η ^ 2 / 1024 := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    have h3 : (η ^ 2 / 1024) ^ 6 / 192 ≤ η / 13 := by linarith
    calc ε ≤ ((η ^ 2 / 1024) ^ 6 / 192) ^ 5 := ε1
      _ ≤ (η / 13) ^ 5 := pow_le_pow_left₀ (by positivity) h3 5
      _ ≤ _ := by
        have : 0 < η ^ 5 := by positivity
        rw [div_pow]; norm_num; linarith
  obtain ⟨g0, T0, T1, h0, e0⟩ := sym_design hκ η0 η1 hε ε2 rfl rfl
  exact symPrice_bounds_of k0 (by positivity) hs h1 η0 η1 hε ⟨_, _, g0, T0, ⟨T0, T1⟩, h0, e0.le⟩
    fun γ T hγ T0 hT hE => sym_design_ge hκ η0 η1 hγ T0 hT.2 hE ε1

/-! ### The limit -/

/-- If a price is close to the leading term for small tolerances, then its product with `ε^(1/5)` converges. -/
theorem limit_of_bounds (K0 : 0 < K) {P : ℝ → ℝ}
    (H : ∀ η, 0 < η → η ≤ 1 → ∀ᶠ ε in 𝓝[>] 0, (1 - η) * symLead K ε ≤ P ε ∧ P ε ≤ (1 + η) * symLead K ε) :
    Tendsto (fun ε => ε ^ (1 / 5 : ℝ) * P ε) (𝓝[>] 0) (𝓝 (2 * (K / 45) ^ (1 / 5 : ℝ))) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (K / 45) ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  rw [← hL, Metric.tendsto_nhds]
  intro r r0
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (r / (2 * L)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ηr : η * L < r := by
    have h1 : η * L ≤ r / (2 * L) * L := mul_le_mul_of_nonneg_right (by rw [hη]; exact min_le_right _ _) L0.le
    have h2 : r / (2 * L) * L = r / 2 := by field_simp
    linarith
  filter_upwards [H η η0 (by rw [hη]; exact min_le_left _ _), self_mem_nhdsWithin] with ε hP (hε : 0 < ε)
  have w : 0 < ε ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hε _
  have sc : ε ^ (1 / 5 : ℝ) * symLead K ε = L := by
    rw [symLead, hL, mul_left_comm, ← Real.mul_rpow hε.le (by positivity)]
    congr 2; field_simp
  have h3 := mul_le_mul_of_nonneg_left hP.1 w.le
  have h4 := mul_le_mul_of_nonneg_left hP.2 w.le
  rw [mul_left_comm, sc] at h3 h4
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |ε ^ (1 / 5 : ℝ) * P ε - L| ≤ η * L).trans_lt ηr

/-- The limit of the price among the designs with short epochs, `T ≤ 1/2`, for every condition number `κ ≥ 1`. -/
theorem shortPrice_limit {s : Set ℝ} (hκ : 1 ≤ κ) (hs : s ⊆ Ioc 0 1) (h1 : 1 ∈ s) :
    Tendsto (fun ε => ε ^ (1 / 5 : ℝ) * symPrice (Ioc 0 (1 / 2)) s κ ε) (𝓝[>] 0) (𝓝 (2 * ((κ ^ 3 + κ ^ 2) / 45) ^ (1 / 5 : ℝ))) :=
  limit_of_bounds (by positivity) fun η η0 η1 => by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ((η ^ 2 / 1024) ^ 6 / 192) ^ 5 by positivity)] with ε hε
    exact shortPrice_bounds hκ hs h1 η0 η1 hε.1 hε.2.le

/-- **The price of symmetric epochs** over all frictions and all durations: for every condition number `κ ≥ 1` the product of `ε^(1/5)` and the price
converges to `2 (K/45)^(1/5)` with `K = min (κ³ + κ²) κ⁵` when `ε → 0`. -/
theorem symPrice_limit {s : Set ℝ} (hκ : 1 ≤ κ) (hs : s ⊆ Ioc 0 1) (h1 : 1 ∈ s) :
    Tendsto (fun ε => ε ^ (1 / 5 : ℝ) * symPrice univ s κ ε) (𝓝[>] 0) (𝓝 (2 * (min (κ ^ 3 + κ ^ 2) (κ ^ 5) / 45) ^ (1 / 5 : ℝ))) := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  refine limit_of_bounds (by positivity) fun η η0 η1 => ?_
  obtain ⟨ε₀, p0, H⟩ := all_design_ge hκ η0 η1
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min ε₀ (min (η ^ 5 / 349920) ((η / 32) ^ 5 / 45)) by positivity)] with ε hε
  have e1 := hε.2.le.trans (min_le_left _ _)
  have e2 := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine symPrice_bounds_of k0 (by positivity) hs h1 η0 η1 hε.1 ?_ fun γ T hγ T0 _ hE => H ε e1 γ T hγ T0 hE
  rcases le_total (κ ^ 3 + κ ^ 2) (κ ^ 5) with h | h
  · rw [min_eq_left h]
    obtain ⟨g0, T0, -, h0, e0⟩ := sym_design hκ η0 η1 hε.1 e2 rfl rfl
    exact ⟨_, _, g0, T0, mem_univ _, h0, e0.le⟩
  · rw [min_eq_right h]
    obtain ⟨γ, T, g0, T0, h0, e0⟩ := slow_design hκ η0 η1 hε.1 e3
    exact ⟨γ, T, g0, T0, mem_univ _, h0, e0⟩

/-- **The price for `κ ≥ 4/3`**: the limit is `2 κ^(3/5) (1 + 1/κ)^(1/5) / 45^(1/5)`. -/
theorem symPrice_limit_wide {s : Set ℝ} (hκ : 4 / 3 ≤ κ) (hs : s ⊆ Ioc 0 1) (h1 : 1 ∈ s) :
    Tendsto (fun ε => ε ^ (1 / 5 : ℝ) * symPrice univ s κ ε) (𝓝[>] 0)
      (𝓝 (2 * κ ^ (3 / 5 : ℝ) * (1 + 1 / κ) ^ (1 / 5 : ℝ) / 45 ^ (1 / 5 : ℝ))) := by
  have k0 : 0 < κ := by linarith
  have h2 : (4 / 3 : ℝ) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by norm_num) hκ 2
  have h3 : κ ^ 3 + κ ^ 2 ≤ κ ^ 5 := by
    calc κ ^ 3 + κ ^ 2 = κ ^ 2 * (κ + 1) := by ring
      _ ≤ κ ^ 2 * κ ^ 3 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  have h := symPrice_limit (by linarith : 1 ≤ κ) hs h1
  rw [min_eq_left h3] at h
  have e : ((κ ^ 3 + κ ^ 2) / 45) ^ (1 / 5 : ℝ) = κ ^ (3 / 5 : ℝ) * (1 + 1 / κ) ^ (1 / 5 : ℝ) / 45 ^ (1 / 5 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by norm_num), show κ ^ 3 + κ ^ 2 = κ ^ 3 * (1 + 1 / κ) by field_simp,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul k0.le]
    norm_num
  rw [e] at h
  convert h using 2
  ring

end RTS.EpochCost
