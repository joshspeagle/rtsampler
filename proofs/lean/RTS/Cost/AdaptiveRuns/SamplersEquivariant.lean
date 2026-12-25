import RTS.Cost.AdaptiveRuns.EquivariantSamplerBound
import RTS.Dynamics.Step.RayTracer
import RTS.Bias.ReferenceSamplers.SghmcStationaryLaw

/-!
# The samplers of the cost comparison are translation equivariant (paper: `sec:cost-bound`)

A `Rule` is a sampler with an internal state `m` (momentum or direction) that asks for the noisy score at `x + ask m v`,
moves the position by `move m v a` and updates `m`, where `v` is fresh auxiliary randomness and `a` the answer. None of the
three maps sees the position. `Rule.equi` is the corresponding translation equivariant sampler `OracleBounds.Equi`, and
`Rule.sim_eq` shows that the simulated positions and queries are the start plus offsets that depend only on the answers and
the auxiliary randomness. Instances: ray tracing with partial or full refreshes (`rts`), SGHMC (`sghmc`), SGLD (`sgld`) and
noisy HMC (`hmc`).
-/

open MeasureTheory Real

namespace RTS.TextNoiseEquivariant

open Oracle

variable {M V E : Type*} [MeasurableSpace M] [MeasurableSpace V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A sampler with internal state in `M` and auxiliary randomness in `V`, one query per step. -/
structure Rule (M V E : Type*) [MeasurableSpace M] [MeasurableSpace V] [MeasurableSpace E] where
  ask : ℕ → M × V → E
  move : ℕ → (M × V) × E → E
  next : ℕ → (M × V) × E → M
  ma : ∀ k, Measurable (ask k)
  mm : ∀ k, Measurable (move k)
  mn : ∀ k, Measurable (next k)

namespace Rule

/-- Offset of the position from the start and internal state after `k` steps, from the auxiliary randomness `w` and the
answers `a`. -/
def path (R : Rule M V E) (w : M × (ℕ → V)) (a : ℕ → E) : ℕ → E × M
  | 0 => (0, w.1)
  | k + 1 => ((path R w a k).1 + R.move k (((path R w a k).2, w.2 k), a k), R.next k (((path R w a k).2, w.2 k), a k))

/-- The sampler itself, for an arbitrary oracle `o k y` that answers query `k` at the point `y`. -/
def sim (R : Rule M V E) (o : ℕ → E → E) (x : E) (w : M × (ℕ → V)) : ℕ → E × M
  | 0 => (x, w.1)
  | k + 1 =>
    let s := sim R o x w k
    let a := o k (s.1 + R.ask k (s.2, w.2 k))
    (s.1 + R.move k ((s.2, w.2 k), a), R.next k ((s.2, w.2 k), a))

theorem path_congr (R : Rule M V E) (w : M × (ℕ → V)) {a b : ℕ → E} {k : ℕ} (h : ∀ j < k, a j = b j) :
    R.path w a k = R.path w b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, path, ih fun j hj => h j (hj.trans k.lt_succ_self), h k k.lt_succ_self]

theorem measurable_path (R : Rule M V E) (k : ℕ) : Measurable fun z : (M × (ℕ → V)) × (ℕ → E) => R.path z.1 z.2 k := by
  induction k with
  | zero => exact measurable_const.prodMk (measurable_fst.comp measurable_fst)
  | succ k ih =>
    have v : Measurable fun z : (M × (ℕ → V)) × (ℕ → E) => z.1.2 k :=
      (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
    have a : Measurable fun z : (M × (ℕ → V)) × (ℕ → E) => z.2 k := (measurable_pi_apply k).comp measurable_snd
    have q := ((measurable_snd.comp ih).prodMk v).prodMk a
    exact ((measurable_fst.comp ih).add ((R.mm k).comp q)).prodMk ((R.mn k).comp q)

/-- The translation equivariant sampler of a rule with batch size `B`. -/
noncomputable def equi (R : Rule M V E) (B : ℝ) (hB : 0 ≤ B) : Equi (M × (ℕ → V)) E where
  offset k z := (R.path z.1 z.2 k).1 + R.ask k ((R.path z.1 z.2 k).2, z.1.2 k)
  batch _ _ := B
  mo k := (measurable_fst.comp (R.measurable_path k)).add ((R.ma k).comp ((measurable_snd.comp (R.measurable_path k)).prodMk
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))))
  mb _ := measurable_const
  b0 _ _ := hB

/-- The answers recorded by the oracle model do not change after they are given. -/
theorem run_stable (S : Sampler (E × (M × (ℕ → V))) E) (σ : ℝ) (c : E) (z : E × (M × (ℕ → V))) (ζ : ℕ → E) {j n : ℕ}
    (h : j < n) : run S σ c z ζ n j = run S σ c z ζ (j + 1) j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | rfl
    · rw [run_succ, Function.update_of_ne h1.ne, ih h1]
    · rfl

/-- **Translation equivariance** (`sec:cost-bound`): when the oracle of the model answers, the position after `k` steps is
the start plus an offset, and query `k + 1` is the start plus an offset, both functions of the answers and the auxiliary
randomness only. -/
theorem sim_eq (R : Rule M V E) {B : ℝ} (hB : 0 < B) (σ : ℝ) (c x : E) (w : M × (ℕ → V)) (ζ : ℕ → E) {n k : ℕ} (hk : k ≤ n) :
    R.sim (fun j y => -(y - c) + (σ / √B) • ζ j) x w k =
      (x + (R.path w (run (R.equi B hB.le).toSampler σ c (x, w) ζ n) k).1,
        (R.path w (run (R.equi B hB.le).toSampler σ c (x, w) ζ n) k).2) := by
  induction k with
  | zero => simp [sim, path]
  | succ k ih =>
    have ih := ih (by omega)
    set S := (R.equi B hB.le).toSampler with hS
    have ans : run S σ c (x, w) ζ n k = -((R.sim (fun j y => -(y - c) + (σ / √B) • ζ j) x w k).1 +
        R.ask k ((R.sim (fun j y => -(y - c) + (σ / √B) • ζ j) x w k).2, w.2 k) - c) + (σ / √B) • ζ k := by
      rw [run_stable S σ c (x, w) ζ (show k < n by omega), run_succ, Function.update_self, answer]
      have b : S.batch k ((x, w), run S σ c (x, w) ζ k) = B := rfl
      have q : S.query k ((x, w), run S σ c (x, w) ζ k) = x + ((R.path w (run S σ c (x, w) ζ k) k).1 +
        R.ask k ((R.path w (run S σ c (x, w) ζ k) k).2, w.2 k)) := rfl
      have p : R.path w (run S σ c (x, w) ζ k) k = R.path w (run S σ c (x, w) ζ n) k := R.path_congr w fun j hj => by
        rw [run_stable S σ c (x, w) ζ hj, run_stable S σ c (x, w) ζ (show j < n by omega)]
      rw [b, if_neg hB.ne', q, p, ih, add_assoc]
    rw [sim, path]
    simp only
    rw [← ans, ih, add_assoc]

end Rule

/-! ### The four samplers -/

theorem measurable_kick (h c : ℝ) :
    Measurable fun z : (Dir E × V) × E => (RTS.Sampler.KK (h • (c • z.2)) z.1.1 : Dir E) := by
  have m : Measurable fun z : (Dir E × V) × E => (h • (c • z.2), z.1.1) :=
    ((measurable_snd.const_smul c).const_smul h).prodMk (measurable_fst.comp measurable_fst)
  have t : ∀ f : E × Dir E → Dir E, Measurable f → Measurable fun z : (Dir E × V) × E => f (h • (c • z.2), z.1.1) :=
    fun f hf => hf.comp m
  exact t (fun q => RTS.Sampler.KK q.1 q.2) RTS.Sampler.measurable_KK

theorem measurable_dir : Measurable fun u : Dir E => (u : E) := measurable_subtype_coe

/-- Ray tracing with step `h` and field `c a` in the kick, followed by any refresh `ρ k` of the direction that uses fresh
randomness: none, a partial refresh, or a full refresh at the end of each trajectory. -/
noncomputable def rts (h c : ℝ) (ρ : ℕ → Dir E × V → Dir E) (hρ : ∀ k, Measurable (ρ k)) : Rule (Dir E) V E where
  ask _ z := (h / 2) • (z.1 : E)
  move _ z := (h / 2) • (z.1.1 : E) + (h / 2) • (RTS.Sampler.KK (h • (c • z.2)) z.1.1 : E)
  next k z := ρ k (RTS.Sampler.KK (h • (c • z.2)) z.1.1, z.1.2)
  ma _ := (measurable_dir.comp measurable_fst).const_smul _
  mm _ := ((measurable_dir.comp (measurable_fst.comp measurable_fst)).const_smul _).add
    ((measurable_dir.comp (measurable_kick h c)).const_smul _)
  mn k := (hρ k).comp ((measurable_kick h c).prodMk (measurable_snd.comp measurable_fst))

/-- One step of `rts` is the DKD step of the paper followed by the refresh. -/
theorem rts_step (h c : ℝ) (ρ : ℕ → Dir E × V → Dir E) (hρ : ∀ k, Measurable (ρ k)) (k : ℕ) (x a : E) (u : Dir E) (v : V) :
    RTS.Sampler.run (fun (b : E) _ => c • b) ((RTS.Sampler.DKD h).map fun m => (m, a)) (x, u) =
        (x + (rts h c ρ hρ).move k ((u, v), a), RTS.Sampler.KK (h • (c • a)) u) ∧
      (rts h c ρ hρ).next k ((u, v), a) = ρ k (RTS.Sampler.KK (h • (c • a)) u, v) ∧
      x + (rts h c ρ hρ).ask k (u, v) = x + (h / 2) • (u : E) := by
  refine ⟨?_, rfl, rfl⟩
  refine Prod.ext ?_ rfl
  change x + (h / 2) • (u : E) + (h / 2) • (RTS.Sampler.KK (h • (c • a)) u : E) = x + _
  rw [add_assoc]; rfl

/-- SGHMC (`eq:sghmc`) with step `h`, friction `γ` and added noise `Q₀`. -/
noncomputable def sghmc (h γ Q₀ : ℝ) : Rule E E E where
  ask _ z := h • z.1
  move _ z := h • z.1.1
  next _ z := (1 - γ * h) • z.1.1 + h • z.2 + √Q₀ • z.1.2
  ma _ := by fun_prop
  mm _ := by fun_prop
  mn _ := by fun_prop

/-- One step of `sghmc` on `N(0, I)` is `Sghmc.update`. -/
theorem sghmc_step (h γ σ Q₀ : ℝ) (k : ℕ) (x p ζ ξ : E) :
    Sghmc.update h γ σ Q₀ ![x, p] ![ζ, ξ] = ![x + (sghmc h γ Q₀).move k ((p, ξ), -(x + (sghmc h γ Q₀).ask k (p, ξ)) + σ • ζ),
      (sghmc h γ Q₀).next k ((p, ξ), -(x + (sghmc h γ Q₀).ask k (p, ξ)) + σ • ζ)] := by
  simp [Sghmc.update, sghmc]

/-- Noisy ULA (SGLD) with step `h² / 2`. -/
noncomputable def sgld (h : ℝ) : Rule Unit E E where
  ask _ _ := 0
  move _ z := (h ^ 2 / 2) • z.2 + h • z.1.2
  next _ _ := ()
  ma _ := by fun_prop
  mm _ := by fun_prop
  mn _ := by fun_prop

/-- Noisy HMC: `K` position-leapfrog steps, then a full refresh of the momentum. -/
noncomputable def hmc (h : ℝ) (K : ℕ) : Rule E E E where
  ask _ z := (h / 2) • z.1
  move _ z := (h / 2) • z.1.1 + (h / 2) • (z.1.1 + h • z.2)
  next k z := if (k + 1) % K = 0 then z.1.2 else z.1.1 + h • z.2
  ma _ := by fun_prop
  mm _ := by fun_prop
  mn k := by split_ifs <;> fun_prop

/-- Inside a trajectory a step of `hmc` on `N(0, I)` is the leapfrog step of `Reference.leap`. -/
theorem hmc_step (h σ : ℝ) {K k : ℕ} (hk : (k + 1) % K ≠ 0) (x p ξ : E) (ζ : ℕ → E) (n : ℕ) :
    let z := Reference.leap h σ x p ζ n
    let a := -(z.1 + (hmc h K).ask k (z.2, ξ)) + σ • ζ n
    Reference.leap h σ x p ζ (n + 1) = (z.1 + (hmc h K).move k ((z.2, ξ), a), (hmc h K).next k ((z.2, ξ), a)) := by
  simp [Reference.leap, hmc, hk, add_assoc]

end RTS.TextNoiseEquivariant
