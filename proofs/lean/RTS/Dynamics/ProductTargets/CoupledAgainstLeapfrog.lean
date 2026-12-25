import RTS.Dynamics.ProductTargets.EnergyCorrector
import RTS.Dynamics.ProductTargets.KickInProductScaling

/-!
# The coupled coordinates against independent leapfrog paths (paper: `thm:product`)

`Run`: a trajectory of the sampler in the variables of one coordinate, with the couplings `q` and `ε` of `KickStep`.
The coordinates stay within `C w(X i) R` of the independent leapfrog paths `S^k (X i)`, where `R` is the size of the
averages of `chi` along the independent paths.
-/

open Real Finset

namespace RTS.Coarse

open ScoreMoments LeapMap LeapFun StepFun Corrector KickStep

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ} {ι : Type*} [Fintype ι]

/-- The departure of the velocity from the leapfrog kick. -/
noncomputable def dv (s : ℝ → ℝ) (η q ε : ℝ) (z : Z) : ℝ :=
  η / (1 + η * q / 2) * (-(q * (z.2 + η / 2 * s (mid η z))) + ε * s (mid η z))

/-- A trajectory in the variables of one coordinate. -/
structure Run (s : ℝ → ℝ) (c B Λ : ℝ) (η : Eta) (K : ℕ) (X : ι → Z) (lam : ℝ) (z : ℕ → ι → Z) (q ε : ℕ → ℝ) : Prop where
  pos : 0 < η.1
  card : Fintype.card ι * η.1 ^ 4 = Λ
  init : ∀ i, z 0 i = ((X i).1, lam * (X i).2)
  step : ∀ k < K, ∀ i, z (k + 1) i = S s η.1 (z k i) + dv s η.1 (q k) (ε k) (z k i) • (η.1 / 2, 1)
  half : ∀ k < K, 1 / 2 ≤ 1 + η.1 * q k / 2
  q1 : ∀ k < K, |q k| ≤ 2 * B
  e1 : ∀ k < K, |ε k| ≤ c * η.1 ^ 2
  e2 : ∀ k < K, |ε k + η.1 ^ 2 * avg (fun i => s (mid η.1 (z k i)) ^ 2) / 12| ≤ c * η.1 ^ 4
  q2 : ∀ k < K, |q k - avg fun i => chi s η.1 (z k i)| ≤ c * η.1 * (|q k| + η.1 ^ 2)
  small : c * η.1 ≤ 1 / 2

theorem avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  unfold avg; gcongr; exact h _

theorem avg_abs (f : ι → ℝ) : |avg f| ≤ avg fun i => |f i| := by
  unfold avg; rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card ι)]
  gcongr; exact abs_sum_le_sum_abs _ _

theorem avg_sub (f g : ι → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  unfold avg; rw [sum_sub_distrib, sub_div]

theorem avg_add (f g : ι → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  unfold avg; rw [sum_add_distrib, add_div]

theorem avg_mul (a : ℝ) (f : ι → ℝ) : avg (fun i => a * f i) = a * avg f := by
  unfold avg; rw [← mul_sum, mul_div_assoc]

theorem avg_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

/-- First-order bound for points at distance `T G`, where `w ≤ G` at the first point. -/
theorem far (P : Pot L s s1 s2 s3 M) {p : ℕ} {C : ℝ} {f : Z → ℝ} (h : GB s p C f) {T G : ℝ} {z z' : Z}
    (hG : w s z ≤ G) (hz : ‖z' - z‖ ≤ T * G) : |f z' - f z| ≤ C * ((1 + 2 * M * T) * G) ^ p * ‖z' - z‖ := by
  have C0 := h.nonneg
  have M0 := P.M0
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := segment ℝ z z') (fun x _ => h.diff x)
    (fun y hy => (h.b1 y).trans ?_) (convex_segment _ _) (left_mem_segment ℝ z z') (right_mem_segment ℝ z z')
  have a : ‖y - z‖ ≤ ‖z' - z‖ := by
    rw [segment_eq_image'] at hy
    obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hy
    simp only [add_sub_cancel_left]
    rw [norm_smul, norm_eq_abs, abs_of_nonneg t0]
    exact mul_le_of_le_one_left (norm_nonneg _) t1
  have b : w s y ≤ (1 + 2 * M * T) * G := by
    refine (w_lip P z y).trans ?_
    have : 2 * M * ‖y - z‖ ≤ 2 * M * (T * G) := by gcongr; exact a.trans hz
    linarith
  have := (w0 s y).le
  gcongr

/-- Discrete Grönwall. -/
theorem gron {u b : ℕ → ℝ} {a : ℝ} (a0 : 0 ≤ a) {K : ℕ} (b0 : ∀ k < K, 0 ≤ b k) (u0 : 0 ≤ u 0)
    (h : ∀ k < K, u (k + 1) ≤ (1 + a) * u k + b k) :
    ∀ k ≤ K, u k ≤ exp (a * k) * (u 0 + ∑ j ∈ range k, b j) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have S0 : 0 ≤ ∑ j ∈ range k, b j := sum_nonneg fun j hj => b0 j (by have := mem_range.mp hj; omega)
    have e1 : 1 + a ≤ exp a := by rw [add_comm]; exact add_one_le_exp a
    have e2 : 1 ≤ exp (a * ((k + 1 : ℕ) : ℝ)) := one_le_exp (by positivity)
    have bk := b0 k (by omega)
    rw [sum_range_succ]
    calc _ ≤ (1 + a) * u k + b k := h k (by omega)
      _ ≤ (1 + a) * (exp (a * k) * (u 0 + ∑ j ∈ range k, b j)) + b k := by gcongr
      _ ≤ exp a * (exp (a * k) * (u 0 + ∑ j ∈ range k, b j)) + 1 * b k := by rw [one_mul]; gcongr
      _ = exp (a * ((k + 1 : ℕ) : ℝ)) * (u 0 + ∑ j ∈ range k, b j) + 1 * b k := by
          rw [← mul_assoc, ← exp_add]; push_cast; ring_nf
      _ ≤ exp (a * ((k + 1 : ℕ) : ℝ)) * (u 0 + ∑ j ∈ range k, b j) + exp (a * ((k + 1 : ℕ) : ℝ)) * b k := by gcongr
      _ = _ := by ring

theorem abs_dv (P : Pot L s s1 s2 s3 M) {η : Eta} {q ε : ℝ} (h : 1 / 2 ≤ 1 + η.1 * q / 2) (z : Z) :
    |dv s η.1 q ε z| ≤ 4 * M * η.1 * (|q| + |ε|) * w s z := by
  have M1 := P.M1
  have e0 := η.2.1
  have e1 := η.2.2
  have w1 := one_le_w s z
  have a := abs_smid P e0 e1 z
  have v : |z.2| ≤ w s z := by unfold w; linarith [abs_nonneg (s z.1)]
  have b : |z.2 + η.1 / 2 * s (mid η.1 z)| ≤ 2 * M * w s z := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ η.1 / 2)]
    calc _ ≤ w s z + 1 / 2 * (M * w s z) := by gcongr
      _ ≤ _ := by nlinarith
  rw [dv, abs_mul, abs_div, abs_of_nonneg e0, abs_of_pos (by linarith)]
  have n : |-(q * (z.2 + η.1 / 2 * s (mid η.1 z))) + ε * s (mid η.1 z)| ≤ 2 * M * (|q| + |ε|) * w s z := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    calc _ ≤ |q| * (2 * M * w s z) + |ε| * (M * w s z) := by gcongr
      _ ≤ |q| * (2 * M * w s z) + |ε| * (2 * M * w s z) := by gcongr; linarith
      _ = _ := by ring
  have m : η.1 / (1 + η.1 * q / 2) ≤ 2 * η.1 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc _ ≤ 2 * η.1 * (2 * M * (|q| + |ε|) * w s z) := by gcongr
    _ = _ := by ring

theorem norm_dir (η : Eta) : ‖((η.1 / 2, 1) : Z)‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le (abs_eta2 η) (by simp)

theorem norm_step {c B Λ lam : ℝ} {η : Eta} {K : ℕ} {X : ι → Z} {z : ℕ → ι → Z} {q ε : ℕ → ℝ}
    (P : Pot L s s1 s2 s3 M) (h : Run s c B Λ η K X lam z q ε) {k : ℕ} (hk : k < K) (i : ι) :
    ‖z (k + 1) i - S s η.1 (z k i)‖ ≤ 4 * M * η.1 * (|q k| + |ε k|) * w s (z k i) := by
  rw [h.step k hk i, add_sub_cancel_left, norm_smul]
  refine (mul_le_mul (abs_dv P (h.half k hk) _) (norm_dir η) (norm_nonneg _) ?_).trans_eq (mul_one _)
  have := w0 s (z k i); have := P.M0; have := η.2.1; positivity

/-- The size of the coupling. -/
noncomputable def RR (s : ℝ → ℝ) (η : Eta) (K : ℕ) (X : ι → Z) (lam : ℝ) : ℝ :=
  |lam - 1| + η.1 ^ 2 + ∑ j ∈ range K, η.1 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))|

theorem lip_S (P : Pot L s s1 s2 s3 M) (η : Eta) (z z' : Z) :
    ‖S s η.1 z - S s η.1 z'‖ ≤ (1 + (6 * M + 1) * η.1) * ‖z - z'‖ := by
  have e : S s η.1 z - S s η.1 z' = (z - z') + η.1 • (Q s η.1 z - Q s η.1 z') := by
    rw [S_eq, S_eq]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_eq_abs, abs_of_nonneg η.2.1]
  have := (Q_lb P η.2.1 η.2.2).dist z z'
  have := mul_le_mul_of_nonneg_left this η.2.1
  linarith

/-- **The coupled coordinates stay close to the independent paths.** -/
theorem coarse (P : Pot L s s1 s2 s3 M) (Θ c B : ℝ) (c0 : 0 ≤ c) (B0 : 0 ≤ B) : ∃ p0 : ℕ, ∀ A : ℝ, ∃ C, 1 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] (Λ : ℝ) (η : Eta) (K : ℕ) (X : ι → Z) (lam : ℝ) (z : ℕ → ι → Z) (q ε : ℕ → ℝ),
      Run s c B Λ η K X lam z q ε → K * η.1 ≤ Θ → |lam - 1| ≤ 1 → (avg fun i => w s (X i) ^ p0) ≤ A →
      (∀ k ≤ K, ∀ i, ‖z k i - (S s η.1)^[k] (X i)‖ ≤ C * w s (X i) * RR s η K X lam ∧ w s (z k i) ≤ C * w s (X i)) ∧
      ∀ k < K, |q k| ≤ C * (|avg fun i => chi s η.1 ((S s η.1)^[k] (X i))| + RR s η K X lam) := by
  have M0 := P.M0
  obtain ⟨p, Cχ, hχ⟩ := ub_chi P
  obtain ⟨E, E1, hE⟩ := iter_unif P Θ
  have Cχ0 : 0 ≤ Cχ := (hχ ⟨1, zero_le_one, le_rfl⟩).nonneg
  have cc0 : 0 ≤ cc M := by unfold cc; positivity
  refine ⟨p + 1, fun A => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = cc M + 8 * M ^ 2 * (2 * B + c) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = 2 * exp (a * |Θ|) := ⟨_, rfl⟩
  have E01 : 1 ≤ E0 := by rw [hE0]; linarith [one_le_exp (by positivity : 0 ≤ a * |Θ|)]
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = exp ((6 * M + 1) * |Θ|) * (1 + 4 * M * E0) := ⟨_, rfl⟩
  have C11 : 1 ≤ C1 := by
    rw [hC1]
    have := one_le_exp (by positivity : 0 ≤ (6 * M + 1) * |Θ|)
    have : 0 ≤ 4 * M * E0 := by positivity
    nlinarith
  obtain ⟨T, hT⟩ : ∃ T, T = C1 * (1 + |Θ| * (2 * B + c)) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = Cχ * ((1 + 2 * M * T) * E) ^ p * C1 := ⟨_, rfl⟩
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = exp (2 * C2 * |A| * |Θ|) * (2 + (1 + c) * |Θ|) := ⟨_, rfl⟩
  have C30 : 0 ≤ C3 := by rw [hC3]; positivity
  refine ⟨E0 + C1 * C3 + (3 + 2 * C2 * |A| * C3), ?_, fun ι _ Λ η K X lam z q ε h hK hl hA => ?_⟩
  · have : 0 ≤ C1 * C3 := by positivity
    have : 0 ≤ 2 * C2 * |A| * C3 := by positivity
    linarith
  have e0 := h.pos
  have η1 := η.2.2
  have hK' : K * η.1 ≤ |Θ| := hK.trans (le_abs_self _)
  have le : ∀ k ≤ K, (k : ℝ) * η.1 ≤ |Θ| := fun k hk => le_trans (by
    have : (k : ℝ) ≤ K := by exact_mod_cast hk
    gcongr) hK'
  have leΘ : ∀ k ≤ K, (k : ℝ) * η.1 ≤ Θ := fun k hk => le_trans (by
    have : (k : ℝ) ≤ K := by exact_mod_cast hk
    gcongr) hK
  have W0 : ∀ i, 0 ≤ w s (X i) := fun i => (w0 s _).le
  have η2 : η.1 ^ 2 ≤ 1 := pow_le_one₀ e0.le η1
  have b1 : ∀ k < K, |q k| + |ε k| ≤ 2 * B + c := fun k hk => add_le_add (h.q1 k hk) ((h.e1 k hk).trans (by nlinarith))
  -- growth
  have gr : ∀ k ≤ K, ∀ i, w s (z k i) ≤ E0 * w s (X i) := fun k hk i => by
    have z0 : w s (z 0 i) ≤ 2 * w s (X i) := by
      rw [h.init i]
      have : |lam| ≤ 2 := by
        have := abs_add_le (lam - 1) 1
        rw [sub_add_cancel, abs_one] at this; linarith
      unfold w
      simp only [abs_mul]
      have := mul_le_mul_of_nonneg_right this (abs_nonneg (X i).2)
      linarith [abs_nonneg (s (X i).1)]
    have g := gron (u := fun k => w s (z k i)) (b := fun _ => 0) (a := a * η.1) (by positivity) (K := K)
      (fun _ _ => le_rfl) (w0 s _).le (fun k hk => by
        have x1 := w_lip P (S s η.1 (z k i)) (z (k + 1) i)
        have x2 := w_S P e0.le η1 (z k i)
        have x3 := norm_step P h hk i
        have := w0 s (z k i)
        have x4 : ‖z (k + 1) i - S s η.1 (z k i)‖ ≤ 4 * M * η.1 * (2 * B + c) * w s (z k i) := x3.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b1 k hk) (by positivity)) this.le)
        have x5 := mul_le_mul_of_nonneg_left x4 (by positivity : 0 ≤ 2 * M)
        have x6 : (1 + a * η.1) * w s (z k i) + 0 = (1 + cc M * η.1) * w s (z k i) +
            2 * M * (4 * M * η.1 * (2 * B + c) * w s (z k i)) := by rw [ha]; ring
        rw [x6]; linarith) k hk
    simp only [sum_const_zero, add_zero] at g
    calc _ ≤ exp (a * η.1 * k) * w s (z 0 i) := g
      _ ≤ exp (a * |Θ|) * (2 * w s (X i)) := by
          have := (w0 s (z 0 i)).le
          have y : a * η.1 * k ≤ a * |Θ| := by
            calc _ = a * (k * η.1) := by ring
              _ ≤ _ := by gcongr; exact le k hk
          exact mul_le_mul (exp_le_exp.mpr y) z0 this (exp_pos _).le
      _ = _ := by rw [hE0]; ring
  -- distance
  let l : ℕ → ℝ := fun k => |lam - 1| + ∑ j ∈ range k, η.1 * (|q j| + |ε j|)
  have l0 : ∀ k, 0 ≤ l k := fun k => add_nonneg (abs_nonneg _) (sum_nonneg fun j _ => by positivity)
  have ds : ∀ k ≤ K, ∀ i, ‖z k i - (S s η.1)^[k] (X i)‖ ≤ C1 * w s (X i) * l k := fun k hk i => by
    have g := gron (u := fun k => ‖z k i - (S s η.1)^[k] (X i)‖)
      (b := fun k => 4 * M * E0 * w s (X i) * (η.1 * (|q k| + |ε k|))) (a := (6 * M + 1) * η.1) (by positivity) (K := K)
      (fun k _ => by have := W0 i; positivity) (norm_nonneg _) (fun k hk => by
        have x1 := norm_step P h hk i
        have x2 := lip_S P η (z k i) ((S s η.1)^[k] (X i))
        have x3 : z (k + 1) i - (S s η.1)^[k + 1] (X i) = (S s η.1 (z k i) - S s η.1 ((S s η.1)^[k] (X i))) +
            (z (k + 1) i - S s η.1 (z k i)) := by rw [Function.iterate_succ_apply']; abel
        rw [x3]
        refine (norm_add_le _ _).trans (add_le_add x2 (x1.trans ?_))
        calc _ ≤ 4 * M * η.1 * (|q k| + |ε k|) * (E0 * w s (X i)) := by gcongr; exact gr k hk.le i
          _ = _ := by ring) k hk
    have z0 : ‖z 0 i - (S s η.1)^[0] (X i)‖ ≤ |lam - 1| * w s (X i) := by
      rw [h.init i, Function.iterate_zero, id]
      have : (((X i).1, lam * (X i).2) : Z) - X i = (0, (lam - 1) * (X i).2) := by ext <;> simp; ring
      rw [this, Prod.norm_def]
      simp only [norm_zero, norm_mul, norm_eq_abs]
      refine max_le (by have := W0 i; positivity) ?_
      gcongr; unfold w; linarith [abs_nonneg (s (X i).1)]
    rw [← mul_sum] at g
    have S0 : 0 ≤ ∑ j ∈ range k, η.1 * (|q j| + |ε j|) := sum_nonneg fun j _ => by positivity
    have w0' := W0 i
    calc _ ≤ exp ((6 * M + 1) * |Θ|) * (|lam - 1| * w s (X i) +
          4 * M * E0 * w s (X i) * ∑ j ∈ range k, η.1 * (|q j| + |ε j|)) := by
          refine g.trans ?_
          have y : (6 * M + 1) * η.1 * k ≤ (6 * M + 1) * |Θ| := by
            calc _ = (6 * M + 1) * (k * η.1) := by ring
              _ ≤ _ := by gcongr; exact le k hk
          exact mul_le_mul (exp_le_exp.mpr y) (by gcongr) (by positivity) (exp_pos _).le
      _ ≤ exp ((6 * M + 1) * |Θ|) * ((1 + 4 * M * E0) * w s (X i) * l k) := by
          gcongr
          have x : (1 + 4 * M * E0) * w s (X i) * l k = |lam - 1| * w s (X i) +
              4 * M * E0 * w s (X i) * (∑ j ∈ range k, η.1 * (|q j| + |ε j|)) +
              (4 * M * E0 * w s (X i) * |lam - 1| + w s (X i) * ∑ j ∈ range k, η.1 * (|q j| + |ε j|)) := by
            simp only [l]; ring
          rw [x]
          have : 0 ≤ 4 * M * E0 * w s (X i) * |lam - 1| + w s (X i) * ∑ j ∈ range k, η.1 * (|q j| + |ε j|) := by
            positivity
          linarith
      _ = _ := by rw [hC1]; ring
  have lm : ∀ k ≤ K, l k ≤ 1 + |Θ| * (2 * B + c) := fun k hk => by
    refine add_le_add hl ?_
    calc _ ≤ ∑ _j ∈ range k, η.1 * (2 * B + c) := by
          refine sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_left (b1 j (by have := mem_range.mp hj; omega)) e0.le
      _ = (k * η.1) * (2 * B + c) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr; exact le k hk
  -- the averages of chi
  have A' : (avg fun i => w s (X i) ^ (p + 1)) ≤ |A| := hA.trans (le_abs_self _)
  have cx : ∀ k ≤ K, |(avg fun i => chi s η.1 (z k i)) - avg fun i => chi s η.1 ((S s η.1)^[k] (X i))| ≤
      C2 * |A| * l k := fun k hk => by
    rw [← avg_sub]
    refine (avg_abs _).trans ?_
    calc _ ≤ avg fun i => C2 * l k * w s (X i) ^ (p + 1) := by
          refine avg_mono fun i => ?_
          have w1 := W0 i
          have hd := ds k hk i
          have hd' : ‖z k i - (S s η.1)^[k] (X i)‖ ≤ T * (E * w s (X i)) := by
            have y1 : C1 * w s (X i) * l k ≤ C1 * w s (X i) * (1 + |Θ| * (2 * B + c)) :=
              mul_le_mul_of_nonneg_left (lm k hk) (by positivity)
            have y2 : C1 * w s (X i) * (1 + |Θ| * (2 * B + c)) = T * (1 * w s (X i)) := by rw [hT]; ring
            have y3 : T * (1 * w s (X i)) ≤ T * (E * w s (X i)) := by gcongr
            linarith
          have f := far P (hχ η) ((hE η.1 k e0.le η1 (leΘ k hk)).2 (X i)) hd'
          have y4 := mul_le_mul_of_nonneg_left hd
            (by positivity : 0 ≤ Cχ * ((1 + 2 * M * T) * (E * w s (X i))) ^ p)
          have y5 : Cχ * ((1 + 2 * M * T) * (E * w s (X i))) ^ p * (C1 * w s (X i) * l k) =
              C2 * l k * w s (X i) ^ (p + 1) := by
            rw [hC2, ← mul_assoc (1 + 2 * M * T) E, mul_pow _ (w s (X i))]; ring
          exact f.trans (y4.trans y5.le)
      _ = C2 * l k * avg fun i => w s (X i) ^ (p + 1) := avg_mul _ _
      _ ≤ C2 * l k * |A| := by have := l0 k; gcongr
      _ = _ := by ring
  have qb : ∀ k < K, |q k| ≤ 2 * |avg fun i => chi s η.1 ((S s η.1)^[k] (X i))| + 2 * C2 * |A| * l k + η.1 ^ 2 :=
    fun k hk => by
      have x1 := h.q2 k hk
      have x2 := cx k hk.le
      have x3 : c * η.1 * (|q k| + η.1 ^ 2) ≤ 1 / 2 * (|q k| + η.1 ^ 2) := by gcongr; exact h.small
      have x4 := abs_sub_abs_le_abs_sub (q k) (avg fun i => chi s η.1 (z k i))
      have x5 := abs_sub_abs_le_abs_sub (avg fun i => chi s η.1 (z k i))
        (avg fun i => chi s η.1 ((S s η.1)^[k] (X i)))
      linarith
  have R0 : 0 ≤ ∑ j ∈ range K, η.1 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))| :=
    sum_nonneg fun j _ => by positivity
  have lb : ∀ k ≤ K, l k ≤ C3 * RR s η K X lam := fun k hk => by
    have g := gron (u := l) (b := fun k => η.1 * (2 * |avg fun i => chi s η.1 ((S s η.1)^[k] (X i))| +
        (1 + c) * η.1 ^ 2)) (a := 2 * C2 * |A| * η.1) (by positivity) (K := K)
      (fun k _ => by positivity) (l0 0) (fun k hk => by
        have x1 := qb k hk
        have x2 := h.e1 k hk
        have : l (k + 1) = l k + η.1 * (|q k| + |ε k|) := by simp only [l]; rw [sum_range_succ]; ring
        rw [this]
        have x3 := mul_le_mul_of_nonneg_left (add_le_add x1 x2) e0.le
        linarith) k hk
    refine g.trans ?_
    have x0 : l 0 = |lam - 1| := by simp [l]
    have x1 : ∑ j ∈ range k, η.1 * (2 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))| + (1 + c) * η.1 ^ 2) ≤
        2 * (∑ j ∈ range K, η.1 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))|) + (1 + c) * |Θ| * η.1 ^ 2 := by
      calc _ ≤ ∑ j ∈ range K, η.1 * (2 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))| + (1 + c) * η.1 ^ 2) :=
            sum_le_sum_of_subset_of_nonneg (range_mono hk) fun j _ _ => by positivity
        _ = 2 * (∑ j ∈ range K, η.1 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))|) +
            (1 + c) * (K * η.1) * η.1 ^ 2 := by
            rw [mul_sum, ← card_range K, card_range, show (1 + c) * (K * η.1) * η.1 ^ 2 =
              ∑ _j ∈ range K, η.1 * ((1 + c) * η.1 ^ 2) by rw [sum_const, card_range, nsmul_eq_mul]; ring,
              ← sum_add_distrib]
            exact sum_congr rfl fun j _ => by ring
        _ ≤ _ := by gcongr
    have x2 : 0 ≤ (1 + c) * |Θ| := by positivity
    calc _ ≤ exp (2 * C2 * |A| * |Θ|) * ((2 + (1 + c) * |Θ|) * RR s η K X lam) := by
          have := abs_nonneg (lam - 1)
          have y : 2 * C2 * |A| * η.1 * k ≤ 2 * C2 * |A| * |Θ| := by
            calc _ = 2 * C2 * |A| * (k * η.1) := by ring
              _ ≤ _ := by gcongr; exact le k hk
          refine mul_le_mul (exp_le_exp.mpr y) ?_ (add_nonneg (l0 0) (sum_nonneg fun j _ => by positivity)) (exp_pos _).le
          · rw [x0]
            unfold RR
            have y1 : 0 ≤ (1 + c) * |Θ| * |lam - 1| := by positivity
            have y2 : 0 ≤ (1 + c) * |Θ| * ∑ j ∈ range K, η.1 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))| := by
              positivity
            nlinarith [sq_nonneg η.1]
      _ = _ := by rw [hC3]; ring
  have RR0 : 0 ≤ RR s η K X lam := by unfold RR; positivity
  have ηR : η.1 ^ 2 ≤ RR s η K X lam := by unfold RR; linarith [abs_nonneg (lam - 1)]
  have t1 : 0 ≤ C1 * C3 := by positivity
  have t2 : 0 ≤ 2 * C2 * |A| * C3 := by positivity
  refine ⟨fun k hk i => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · have := W0 i
    calc _ ≤ C1 * w s (X i) * (C3 * RR s η K X lam) := (ds k hk i).trans (by gcongr; exact lb k hk)
      _ = C1 * C3 * w s (X i) * RR s η K X lam := by ring
      _ ≤ _ := by gcongr; linarith
  · refine (gr k hk i).trans ?_
    have := W0 i
    gcongr; linarith
  · obtain ⟨x, hx⟩ : ∃ x, x = |avg fun i => chi s η.1 ((S s η.1)^[k] (X i))| := ⟨_, rfl⟩
    have x0 : 0 ≤ x := hx ▸ abs_nonneg _
    have y := qb k hk
    rw [← hx] at y ⊢
    calc _ ≤ 2 * x + 2 * C2 * |A| * (C3 * RR s η K X lam) + RR s η K X lam := by
          refine y.trans ?_
          gcongr; exact lb k hk.le
      _ ≤ (3 + 2 * C2 * |A| * C3) * (x + RR s η K X lam) := by nlinarith [mul_nonneg t2 x0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end RTS.Coarse
