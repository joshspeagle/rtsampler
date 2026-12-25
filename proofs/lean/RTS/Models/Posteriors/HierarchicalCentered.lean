import RTS.Models.Posteriors.HierarchicalField

/-!
# The hierarchical linear model in centered form is a model (paper: `prop:models`)

The observations are `y s ~ N(∑ a, X s a * μ a + ∑ r, Z s r * θ r, u s)` and the effects have the priors
`θ r ~ N(∑ a, B r a * μ a, exp (2 τ (grp r)))`. The columns of `Z` are linearly independent, so the observations determine the effects.
Without this assumption the statement fails, see `MdlHierFunnel`.
* `model`: the potential of the posterior is a model with the field `(μ, θ, clip τ)`, and the losses of the observations are slow.
* `schools`: one normal observation of every effect and one scale, as in the example of the eight schools.

The normal observations and the normal priors of `μ` and `τ` together are the potential `nprior` at the point `obsmap X Z x`, a linear
function of the parameters. The rest of the potential does not decrease along the field by more than a constant.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlHierCentered

open MdlDefs MdlNetBase MdlNetPrior MdlHierField

variable {A R G S : Type*} [Fintype A] [Fintype R] [Fintype G] [Fintype S]

/-- **The mean of the observation** `s`. The number `ze x r` is the effect `θ r`. -/
def obs (X : S → A → ℝ) (Z : S → R → ℝ) (s : S) (x : Par A R G) : ℝ := ∑ a, X s a * mu x a + ∑ r, Z s r * ze x r

/-- The difference between the effect `r` and its prior mean. -/
def dev (B : R → A → ℝ) (r : R) (x : Par A R G) : ℝ := ze x r - ∑ a, B r a * mu x a

/-- The means of the observations, the effects `μ` and the logarithms of the scales, as a linear function of the parameters. -/
noncomputable def obsmap (X : S → A → ℝ) (Z : S → R → ℝ) : Par A R G →L[ℝ] EuclideanSpace ℝ (S ⊕ A ⊕ G) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Sum.elim (fun s => obs X Z s x) (Sum.elim (mu x) (ta x)))
      map_add' := fun x y => by
        ext j
        rcases j with s | a | g
        · simp only [obs, mu, ze, PiLp.add_apply, Sum.elim_inl, mul_add, sum_add_distrib]; ring
        · simp [mu]
        · simp [ta]
      map_smul' := fun k x => by
        ext j
        rcases j with s | a | g
        · simp only [obs, mu, ze, PiLp.smul_apply, Sum.elim_inl, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
          congr 1 <;> exact sum_congr rfl fun _ _ => by ring
        · simp [mu]
        · simp [ta] }

theorem obsmap_bound (X : S → A → ℝ) (Z : S → R → ℝ) (hZ : ∀ b : R → ℝ, (∀ s, ∑ r, Z s r * b r = 0) → b = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Par A R G, ‖x‖ ≤ K * ‖obsmap X Z x‖ := by
  have inj : LinearMap.ker (obsmap X Z : Par A R G →L[ℝ] EuclideanSpace ℝ (S ⊕ A ⊕ G)).toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have h0 : ∀ j, obsmap X Z x j = 0 := fun j => by
      have : obsmap X Z x = 0 := hx
      rw [this]; rfl
    have h1 : ∀ a, mu x a = 0 := fun a => h0 (.inr (.inl a))
    have h2 : ∀ g, ta x g = 0 := fun g => h0 (.inr (.inr g))
    have h3 : (fun r => ze x r) = 0 := hZ _ fun s => by
      have h4 : obs X Z s x = 0 := h0 (.inl s)
      simpa only [obs, h1, mul_zero, sum_const_zero, zero_add] using h4
    ext j
    rcases j with a | r | g
    · exact h1 a
    · exact congrFun h3 r
    · exact h2 g
  obtain ⟨K, K0, hK⟩ := (obsmap X Z : Par A R G →L[ℝ] EuclideanSpace ℝ (S ⊕ A ⊕ G)).toLinearMap.exists_antilipschitzWith inj
  refine ⟨K, NNReal.coe_pos.2 K0, fun x => ?_⟩
  have h := hK.le_mul_dist x 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h
  exact h

/-- The part of the potential that contains the scales, along a line. -/
theorem scale_line (B : R → A → ℝ) (grp : R → G) (c : ℝ) (x w : Par A R G) :
    HasDerivAt (fun t : ℝ => c + ∑ r, (dev B r (x + t • w) ^ 2 * exp (-2 * ta (x + t • w) (grp r)) / 2 + ta (x + t • w) (grp r)))
      (∑ r, (dev B r x * dev B r w * exp (-2 * ta x (grp r)) - dev B r x ^ 2 * exp (-2 * ta x (grp r)) * ta w (grp r) +
        ta w (grp r))) 0 := by
  refine (HasDerivAt.fun_sum fun r _ => ?_).const_add c
  have h1 : HasDerivAt (fun t : ℝ => dev B r (x + t • w)) (dev B r w) 0 :=
    (coord_line x w (.inr (.inl r))).sub (HasDerivAt.fun_sum fun a _ => (coord_line x w (.inl a)).const_mul (B r a))
  have h2 : HasDerivAt (fun t : ℝ => ta (x + t • w) (grp r)) (ta w (grp r)) 0 := coord_line x w (.inr (.inr (grp r)))
  refine ((((h1.pow 2).mul (h2.const_mul (-2)).exp).div_const 2).add h2).congr_deriv ?_
  simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- **The hierarchical linear model in centered form is a model**, if the constant `c` is large enough. The field is `(μ, θ, clip τ)`.
The loss of every observation is smooth with slow derivatives. -/
theorem model (X : S → A → ℝ) (Z : S → R → ℝ) (hZ : ∀ b : R → ℝ, (∀ s, ∑ r, Z s r * b r = 0) → b = 0) (y : S → ℝ) {u : S → ℝ}
    (u0 : ∀ s, 0 < u s) (B : R → A → ℝ) (grp : R → G) (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ}
    (w0 : ∀ g, 0 < w g) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Model (fun x : Par A R G => c +
      ∑ r, ((ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r)) +
      (∑ s, (obs X Z s x - y s) ^ 2 / (2 * u s) + ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ g, (ta x g - t g) ^ 2 / (2 * w g)))
      (hfld 1 0) ∧ ∀ s, Sm (fun x : Par A R G => c +
      ∑ r, ((ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r)) +
      (∑ s, (obs X Z s x - y s) ^ 2 / (2 * u s) + ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ g, (ta x g - t g) ^ 2 / (2 * w g)))
      fun x => (obs X Z s x - y s) ^ 2 / (2 * u s) := by
  have V0 : ∀ j, 0 < (Sum.elim u (Sum.elim v w) : S ⊕ A ⊕ G → ℝ) j := by rintro (s | a | g); exacts [u0 s, v0 a, w0 g]
  have e : ∀ x : Par A R G, ∑ s, (obs X Z s x - y s) ^ 2 / (2 * u s) + ∑ a, (mu x a - m a) ^ 2 / (2 * v a) +
      ∑ g, (ta x g - t g) ^ 2 / (2 * w g) = nprior (Sum.elim y (Sum.elim m t)) (Sum.elim u (Sum.elim v w)) (obsmap X Z x) := fun x => by
    simp only [nprior, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact add_assoc _ _ _
  simp only [e]
  generalize (Sum.elim y (Sum.elim m t) : S ⊕ A ⊕ G → ℝ) = M
  generalize (Sum.elim u (Sum.elim v w) : S ⊕ A ⊕ G → ℝ) = V at V0 ⊢
  obtain ⟨ρ, C, ρ0, C0, low, desc⟩ := nprior_desc M V0
  obtain ⟨K, K0, hK⟩ := obsmap_bound (G := G) X Z hZ
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card R : ℝ) := ⟨_, rfl⟩
  refine ⟨1 + C + n ^ 2 / (2 * ρ), fun c hc => ?_⟩
  set Φ : Par A R G → ℝ := fun x => c + ∑ r, ((ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r)) with hΦ
  have lowT : ∀ x, 1 + ρ / 2 * ‖obsmap X Z x‖ ^ 2 ≤ Φ x + nprior M V (obsmap X Z x) := fun x => by
    have h1 : ∀ r ∈ (univ : Finset R), -‖obsmap X Z x‖ ≤
        (ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r) := fun r _ => by
      have h2 : |ta x (grp r)| ≤ ‖obsmap X Z x‖ := coord_le (obsmap X Z x) (.inr (.inr (grp r)))
      have h3 : 0 ≤ (ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 := by positivity
      linarith [neg_le_of_abs_le h2]
    have h4 := sum_le_sum h1
    rw [sum_const, card_univ, nsmul_eq_mul, ← hn] at h4
    have h5 : n * ‖obsmap X Z x‖ ≤ ρ / 2 * ‖obsmap X Z x‖ ^ 2 + n ^ 2 / (2 * ρ) := by
      have h6 : ρ / 2 * ‖obsmap X Z x‖ ^ 2 + n ^ 2 / (2 * ρ) - n * ‖obsmap X Z x‖ = (ρ * ‖obsmap X Z x‖ - n) ^ 2 / (2 * ρ) := by
        field_simp; ring
      have h7 : 0 ≤ (ρ * ‖obsmap X Z x‖ - n) ^ 2 / (2 * ρ) := by positivity
      linarith
    simp only [hΦ]
    linarith [low (obsmap X Z x)]
  have one : ∀ x, 1 ≤ Φ x + nprior M V (obsmap X Z x) := fun x => le_trans (le_add_of_nonneg_right (by positivity)) (lowT x)
  have hV : ∀ x, 0 ≤ Φ x + nprior M V (obsmap X Z x) := fun x => zero_le_one.trans (one x)
  have low' : ∀ x : Par A R G, ρ / (2 * K ^ 2) * ‖x‖ ^ 2 ≤ Φ x + nprior M V (obsmap X Z x) + 0 := fun x => by
    have h1 := pow_le_pow_left₀ (norm_nonneg x) (hK x) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ρ / (2 * K ^ 2) by positivity)
    have h3 : ρ / (2 * K ^ 2) * (K * ‖obsmap X Z x‖) ^ 2 = ρ / 2 * ‖obsmap X Z x‖ ^ 2 := by field_simp
    linarith [lowT x]
  have p1 : 0 < ρ / (2 * K ^ 2) := by positivity
  have hs := Sl.of_sq hV p1 low'
  have lin := fun T : Par A R G →L[ℝ] ℝ => Sm.lin hV hs T
  have sΦ : Sm (fun x => Φ x + nprior M V (obsmap X Z x)) Φ := by
    refine (Sm.const hV c).add (Sm.sum univ hV fun r _ => ?_)
    have d1 : Sm (fun x => Φ x + nprior M V (obsmap X Z x)) (dev B r) := by
      have h1 := (lin (EuclideanSpace.proj (.inr (.inl r)))).add
        (Sm.sum univ hV fun a _ => (Sm.const hV (-B r a)).mul hV (lin (EuclideanSpace.proj (.inl a))))
      refine (congrArg (Sm _) ?_).mp h1
      funext x
      simp only [neg_mul, sum_neg_distrib, dev, sub_eq_add_neg]
      rfl
    have h2 := (((d1.mul hV d1).mul hV (exp_sm hV p1 low' (-2) (.inr (.inr (grp r))))).mul hV (Sm.const hV (1 / 2))).add
      (lin (EuclideanSpace.proj (.inr (.inr (grp r)))))
    refine (congrArg (Sm _) ?_).mp h2
    funext x
    change dev B r x * dev B r x * exp (-2 * ta x (grp r)) * (1 / 2) + ta x (grp r) = dev B r x ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r)
    ring
  have sN := Sm.temp hV (temp_nprior M V) (Sm.lin hV hs (obsmap X Z : Par A R G →L[ℝ] _))
  have dΦ : Differentiable ℝ Φ := sΦ.1.differentiable (by simp)
  have dN : Differentiable ℝ (nprior M V) := (temp_nprior M V).1.differentiable (by simp)
  refine ⟨?_, fun s => ?_⟩
  swap
  · have h1 : Sm (fun x => Φ x + nprior M V (obsmap X Z x)) fun x => obs X Z s x + -y s :=
      (lin ((EuclideanSpace.proj (Sum.inl s) : EuclideanSpace ℝ (S ⊕ A ⊕ G) →L[ℝ] ℝ).comp (obsmap X Z))).add (Sm.const hV (-y s))
    refine (congrArg (Sm _) ?_).mp ((h1.mul hV h1).mul hV (Sm.const hV (2 * u s)⁻¹))
    funext x
    ring
  refine model_of (sΦ.add sN) one (c := min (ρ / (2 * K ^ 2)) (ρ / (1 + K ^ 2))) (C := C + n) (lt_min p1 (by positivity)) (fun x => ?_)
    (lip zero_lt_one le_rfl le_rfl) (hfld_size zero_lt_one le_rfl le_rfl) (grow zero_lt_one le_rfl le_rfl) fun x => ?_
  · have h1 := mul_le_mul_of_nonneg_right (min_le_left (ρ / (2 * K ^ 2)) (ρ / (1 + K ^ 2))) (sq_nonneg ‖x‖)
    linarith [low' x]
  · have m1 := fun j => mlt_mem zero_lt_one le_rfl le_rfl (ε := 1) (b := 0) x j
    have tw : ∀ g, ta (hfld 1 0 x) g = clip (ta x g) := fun g => by
      change 1 * clip (ta x g) / (1 + 0 * ‖eff x‖) = _
      simp
    have h1 : -n ≤ fderiv ℝ Φ x (hfld 1 0 x) := by
      rw [fderiv_of_line (dΦ x) (scale_line B grp c x (hfld 1 0 x))]
      have h2 : ∀ r ∈ (univ : Finset R), (-1 : ℝ) ≤ dev B r x * dev B r (hfld 1 0 x) * exp (-2 * ta x (grp r)) -
          dev B r x ^ 2 * exp (-2 * ta x (grp r)) * ta (hfld 1 0 x) (grp r) + ta (hfld 1 0 x) (grp r) := fun r _ => by
        rw [tw, show dev B r (hfld 1 0 x) = dev B r x from rfl]
        have c1 := abs_le.1 (abs_clip (ta x (grp r)))
        have h3 : 0 ≤ dev B r x ^ 2 * exp (-2 * ta x (grp r)) * (1 - clip (ta x (grp r))) :=
          mul_nonneg (by positivity) (by linarith [c1.2])
        linarith [c1.1]
      refine le_trans (le_of_eq ?_) (sum_le_sum h2)
      rw [sum_const, card_univ, nsmul_eq_mul, hn]; ring
    have h4 := desc (obsmap X Z x) (obsmap X Z (hfld 1 0 x)) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun g => mlt 1 0 x (.inr (.inr g))))
      (by rintro (s | a | g); exacts [⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, m1 (.inr (.inr g))])
      (by rintro (s | a | g); exacts [(one_mul _).symm, (one_mul _).symm, hfld_eq 1 0 x (.inr (.inr g))])
    have eT : ∑ j, (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun g => mlt 1 0 x (.inr (.inr g))) : S ⊕ A ⊕ G → ℝ) j * obsmap X Z x j ^ 2 =
        ‖obsmap X Z (eff x)‖ ^ 2 + ∑ g, mlt 1 0 x (.inr (.inr g)) * ta x g ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul]
      have q1 : ∀ s, obsmap X Z (eff x) (.inl s) = obsmap X Z x (.inl s) := fun s => by
        change obs X Z s (eff x) = obs X Z s x
        simp [obs, eff, mu, ze, lay]
      have q2 : ∀ a, obsmap X Z (eff x) (.inr (.inl a)) = obsmap X Z x (.inr (.inl a)) := fun a => by
        change mu (eff x) a = mu x a
        simp [eff, mu, lay]
      have q3 : ∀ g, obsmap X Z (eff x) (.inr (.inr g)) = 0 := fun g => by
        change ta (eff x) g = 0
        simp [eff, ta, lay]
      simp only [q1, q2, q3]
      have q4 : ∀ g, obsmap X Z x (.inr (.inr g)) = ta x g := fun g => rfl
      simp only [q4]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero]
      ring
    have eI : ⟪x, hfld 1 0 x⟫ = ‖eff x‖ ^ 2 + ∑ g, mlt 1 0 x (.inr (.inr g)) * ta x g ^ 2 := by
      rw [inner_hfld, EuclideanSpace.real_norm_sq_eq]
      simp only [Fintype.sum_sum_type]
      simp [eff, lay, mlt, ta]
      ring
    rw [eT] at h4
    have g0 : 0 ≤ ∑ g, mlt 1 0 x (.inr (.inr g)) * ta x g ^ 2 := sum_nonneg fun g _ => mul_nonneg (m1 _).1 (sq_nonneg _)
    have h5 : ‖eff x‖ ^ 2 ≤ K ^ 2 * ‖obsmap X Z (eff x)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hK _) 2
    have h6 : ⟪x, hfld 1 0 x⟫ ≤ (1 + K ^ 2) * (‖obsmap X Z (eff x)‖ ^ 2 + ∑ g, mlt 1 0 x (.inr (.inr g)) * ta x g ^ 2) := by
      rw [eI]; nlinarith [sq_nonneg ‖obsmap X Z (eff x)‖, sq_nonneg K, mul_nonneg (sq_nonneg K) g0]
    have h7 : 0 ≤ ⟪x, hfld 1 0 x⟫ := (sq_nonneg _).trans (hfld_size zero_lt_one le_rfl le_rfl x)
    have h8 := mul_le_mul_of_nonneg_right (min_le_right (ρ / (2 * K ^ 2)) (ρ / (1 + K ^ 2))) h7
    have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ ρ / (1 + K ^ 2) by positivity)
    have h10 : ρ / (1 + K ^ 2) * ((1 + K ^ 2) * (‖obsmap X Z (eff x)‖ ^ 2 + ∑ g, mlt 1 0 x (.inr (.inr g)) * ta x g ^ 2)) =
        ρ * (‖obsmap X Z (eff x)‖ ^ 2 + ∑ g, mlt 1 0 x (.inr (.inr g)) * ta x g ^ 2) := by field_simp
    have h11 : HasFDerivAt (fun x => Φ x + nprior M V (obsmap X Z x))
        (fderiv ℝ Φ x + (fderiv ℝ (nprior M V) (obsmap X Z x)).comp (obsmap X Z)) x :=
      (dΦ x).hasFDerivAt.add ((dN _).hasFDerivAt.comp x (obsmap X Z).hasFDerivAt)
    rw [h11.fderiv]
    change _ ≤ fderiv ℝ Φ x (hfld 1 0 x) + fderiv ℝ (nprior M V) (obsmap X Z x) (obsmap X Z (hfld 1 0 x)) + _
    linarith

/-- **The eight schools**, with any number of schools. The school `j` has the effect `θ j ~ N(μ, exp (2 τ))` and the observation
`y j ~ N(θ j, u j)` with a known variance `u j`. The priors are `μ ~ N(m, v)` and `τ ~ N(t, w)`. -/
theorem schools {J : Type*} [Fintype J] (y : J → ℝ) {u : J → ℝ} (u0 : ∀ j, 0 < u j) (m : ℝ) {v : ℝ} (v0 : 0 < v) (t : ℝ) {w : ℝ}
    (w0 : 0 < w) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Model (fun x : Par Unit J Unit => c +
      ∑ j, ((ze x j - mu x ()) ^ 2 * exp (-2 * ta x ()) / 2 + ta x ()) +
      (∑ j, (ze x j - y j) ^ 2 / (2 * u j) + (mu x () - m) ^ 2 / (2 * v) + (ta x () - t) ^ 2 / (2 * w))) (hfld 1 0) ∧
      ∀ j, Sm (fun x : Par Unit J Unit => c +
      ∑ j, ((ze x j - mu x ()) ^ 2 * exp (-2 * ta x ()) / 2 + ta x ()) +
      (∑ j, (ze x j - y j) ^ 2 / (2 * u j) + (mu x () - m) ^ 2 / (2 * v) + (ta x () - t) ^ 2 / (2 * w)))
      fun x => (ze x j - y j) ^ 2 / (2 * u j) := by
  classical
  have h := model (A := Unit) (G := Unit) (fun (_ : J) _ => 0) (fun j r => if j = r then 1 else 0) (fun b hb => by
    funext j; simpa using hb j) y u0 (fun _ _ => 1) (fun _ => ()) (fun _ => m) (fun _ => v0) (fun _ => t) (fun _ => w0)
  simpa [obs] using h

end RTS.MdlHierCentered
