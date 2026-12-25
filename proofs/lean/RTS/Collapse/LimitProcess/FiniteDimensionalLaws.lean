import RTS.Collapse.LimitProcess.LimitInvariantLaws
import RTS.Basics.LinearChains.StationaryChainLimits

/-!
# Finite-dimensional distributions (paper: `thm:aniso`(ii))

* `chainE`: averages of products at successive times of a Markov chain, as iterated averages.
* `path_int`: they are the expectations of the products along the path of the chain driven by independent noise.
* `procE`: the same for a family of Markov kernels.
* `fdd`: for every scheme these averages converge to those of the limit semigroup when `h → 0` and `n_j h → t_j`, for bounded test functions
  that are Lipschitz on bounded sets, uniformly for bounded starting positions. `fdd_plain`: the chain of `thm:aniso`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoFdd

open Sampler AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel

section defs
variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]

/-- `E_z[φ₁(Z_{n₁}) φ₂(Z_{n₁+n₂}) ⋯]` for the chain with step `Ψ` and the list `(n₁, φ₁), (n₂, φ₂), …`. -/
noncomputable def chainE (ν : Measure Ω) (Ψ : X → Ω → X) : List (ℕ × (X → ℝ)) → X → ℝ
  | [] => fun _ => 1
  | a :: l => (Op ν Ψ)^[a.1] fun z => a.2 z * chainE ν Ψ l z

/-- `E_z[φ₁(z_{t₁}) φ₂(z_{t₁+t₂}) ⋯]` for the Markov process with transition kernels `P`. -/
noncomputable def procE (P : ℝ≥0 → Kernel X X) : List (ℝ≥0 × (X → ℝ)) → X → ℝ
  | [] => fun _ => 1
  | a :: l => fun z => ∫ x, a.2 x * procE P l x ∂P a.1 z

theorem Bd.mul {φ ψ : X → ℝ} {B₁ B₂ : ℝ} (h : Bd φ B₁) (h' : Bd ψ B₂) : Bd (fun z => φ z * ψ z) (B₁ * B₂) :=
  ⟨h.meas.mul h'.meas, fun z => by
    rw [abs_mul]; exact mul_le_mul (h.bd z) (h'.bd z) (abs_nonneg _) ((abs_nonneg _).trans (h.bd z))⟩

theorem chain_bd {ν : Measure Ω} [IsProbabilityMeasure ν] {Ψ : X → Ω → X} (mΨ : Measurable fun p : X × Ω => Ψ p.1 p.2)
    (l : List (ℕ × (X → ℝ))) (hl : ∀ a ∈ l, ∃ B₀, Bd a.2 B₀) : ∃ B₀, Bd (chainE ν Ψ l) B₀ := by
  induction l with
  | nil => exact ⟨1, measurable_const, fun _ => by simp [chainE]⟩
  | cons a l ih =>
    obtain ⟨B₁, h1⟩ := hl a List.mem_cons_self
    obtain ⟨B₂, h2⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    exact ⟨B₁ * B₂, (Bd.mul h1 h2).iter mΨ a.1⟩

end defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {G : E × E → E →L[ℝ] E × E} {B : E × E → E × E} {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {ζ : Ω → E} {Φ : ℝ → Phase E → Ω → Phase E} {η : ℝ → ℝ}
  {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'} [IsProbabilityMeasure ν'] {ζ' : Ω' → E}
  {Φ' : ℝ → Phase E → Ω' → Phase E} {η' : ℝ → ℝ}

theorem cls_one : Cls (fun _ : Phase E => (1 : ℝ)) 1 :=
  ⟨fun _ => by simp, fun _ => ⟨0, le_rfl, fun _ _ _ _ => by simp⟩⟩

theorem cls_mul {φ ψ : Phase E → ℝ} {B₁ B₂ : ℝ} (h : Cls φ B₁) (h' : Cls ψ B₂) : Cls (fun z => φ z * ψ z) (B₁ * B₂) := by
  refine ⟨(Bd.mul h.toBd h'.toBd).bd, fun R => ?_⟩
  obtain ⟨L, L0, hL⟩ := h.lip R
  obtain ⟨L', L0', hL'⟩ := h'.lip R
  refine ⟨|B₁| * L' + |B₂| * L, by positivity, fun z z' hz hz' => ?_⟩
  have e : φ z * ψ z - φ z' * ψ z' = φ z * (ψ z - ψ z') + (φ z - φ z') * ψ z' := by ring
  have a1 : |φ z * (ψ z - ψ z')| ≤ |B₁| * (L' * ‖em z - em z'‖) := by
    rw [abs_mul]
    exact mul_le_mul ((h.bd z).trans (le_abs_self _)) (hL' z z' hz hz') (abs_nonneg _) (abs_nonneg _)
  have a2 : |(φ z - φ z') * ψ z'| ≤ (L * ‖em z - em z'‖) * |B₂| := by
    rw [abs_mul]
    exact mul_le_mul (hL z z' hz hz') ((h'.bd z').trans (le_abs_self _)) (abs_nonneg _) (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))

theorem proc_cls (H : Reg ν ζ Φ G B η) (l : List (ℝ≥0 × (Phase E → ℝ))) (hl : ∀ a ∈ l, ∃ B₀, Cls a.2 B₀) :
    ∃ B₀, Cls (procE H.ker l) B₀ := by
  induction l with
  | nil => exact ⟨1, cls_one⟩
  | cons a l ih =>
    obtain ⟨B₁, h1⟩ := hl a List.mem_cons_self
    obtain ⟨B₂, h2⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    exact ⟨B₁ * B₂, semi_cls H a.1.coe_nonneg (cls_mul h1 h2)⟩

/-- **Convergence of the finite-dimensional distributions** of every scheme with the same coefficients. The list contains the numbers of steps,
the lengths of the time intervals and the test functions. -/
theorem fdd (H : Reg ν ζ Φ G B η) (H' : Reg ν' ζ' Φ' G B η') {ι : Type*} {𝓁 : Filter ι} {h : ι → ℝ} (h0 : ∀ i, 0 < h i)
    (h1 : ∀ i, h i ≤ 1) (hh : Tendsto h 𝓁 (𝓝 0)) (l : List ((ι → ℕ) × ℝ≥0 × (Phase E → ℝ)))
    (hl : ∀ a ∈ l, Tendsto (fun i => a.1 i * h i) 𝓁 (𝓝 a.2.1) ∧ ∃ B₀, Cls a.2.2 B₀) (r : ℝ) :
    ∃ e : ι → ℝ, Tendsto e 𝓁 (𝓝 0) ∧ ∀ᶠ i in 𝓁, ∀ z : Phase E, ‖z.1‖ ≤ r →
      |chainE ν' (Φ' (h i)) (l.map fun a => (a.1 i, a.2.2)) z - procE H.ker (l.map fun a => a.2) z| ≤ e i := by
  induction l generalizing r with
  | nil => exact ⟨fun _ => 0, tendsto_const_nhds, .of_forall fun i z _ => by simp [chainE, procE]⟩
  | cons a l ih =>
    obtain ⟨n, t, φ⟩ := a
    obtain ⟨hn, B₀, hφ⟩ := hl _ List.mem_cons_self
    have hl' := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨e₁, he₁, q₁⟩ := ih hl' (r + t + 1)
    obtain ⟨B₁, hA⟩ := proc_cls H (l.map fun a => a.2) (by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact (hl' c hc).2)
    obtain ⟨e₂, he₂, q₂⟩ := avg_conv H H' t h0 h1 hh hn (cls_mul hφ hA) r
    refine ⟨fun i => |B₀| * e₁ i + e₂ i, by simpa using (he₁.const_mul |B₀|).add he₂, ?_⟩
    have hn' : Tendsto (fun i => (n i : ℝ) * h i) 𝓁 (𝓝 (t : ℝ)) := hn
    filter_upwards [q₁, q₂, hn'.eventually (gt_mem_nhds (by linarith : (t : ℝ) < t + 1))] with i p₁ p₂ p₃ z hz
    obtain ⟨B₂, hC⟩ := chain_bd (ν := ν') (H'.sch.meas _ (h0 i) (h1 i)) (l.map fun a => (a.1 i, a.2.2)) (by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      obtain ⟨B₃, h3⟩ := (hl' c hc).2
      exact ⟨B₃, h3.toBd⟩)
    have s1 := iter_local H'.sch (h0 i) (h1 i) (Bd.mul hφ.toBd hC) (cls_mul hφ hA).toBd (R := r + t + 1) (c := |B₀| * e₁ i)
      (fun x hx => by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul ((hφ.bd x).trans (le_abs_self _)) (p₁ x hx) (abs_nonneg _) (abs_nonneg _)) (n i) z (by linarith)
    exact (abs_sub_le _ _ _).trans (add_le_add s1 (p₂ z hz))

/-! ### Along the path -/

section path
variable {X : Type*} [MeasurableSpace X] {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] {Ψ : X → W → X}

/-- `φ₁(s_{k+n₁}) φ₂(s_{k+n₁+n₂}) ⋯` along the path `s`. -/
def along (s : ℕ → X) : ℕ → List (ℕ × (X → ℝ)) → ℝ
  | _, [] => 1
  | k, a :: l => a.2 (s (k + a.1)) * along s (k + a.1) l

/-- The path from `z` driven by the noise sequence `ω`. -/
abbrev pth (Ψ : X → W → X) (z : X) (ω : ℕ → W) : ℕ → X := CoordPath.run (fun p : X × W => Ψ p.1 p.2) z ω

theorem pth_cons (z : X) (a : W) (ω : ℕ → W) (n : ℕ) : pth Ψ z (CoordPath.cons (a, ω)) (n + 1) = pth Ψ (Ψ z a) ω n := by
  rw [add_comm n 1]
  exact CoordPath.run_add (fun p : X × W => Ψ p.1 p.2) z (CoordPath.cons (a, ω)) 1 n

theorem along_cons (l : List (ℕ × (X → ℝ))) (z : X) (a : W) (ω : ℕ → W) (k : ℕ) :
    along (pth Ψ z (CoordPath.cons (a, ω))) (k + 1) l = along (pth Ψ (Ψ z a) ω) k l := by
  induction l generalizing k with
  | nil => rfl
  | cons b l ih =>
    simp only [along]
    rw [show k + 1 + b.1 = (k + b.1) + 1 by ring, ih, pth_cons]

theorem along_bd (l : List (ℕ × (X → ℝ))) (hl : ∀ a ∈ l, ∃ B₀, Bd a.2 B₀) : ∃ C, ∀ (s : ℕ → X) (k : ℕ), |along s k l| ≤ C := by
  induction l with
  | nil => exact ⟨1, fun s k => by simp [along]⟩
  | cons a l ih =>
    obtain ⟨B₁, h1⟩ := hl a List.mem_cons_self
    obtain ⟨B₂, h2⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    refine ⟨B₁ * B₂, fun s k => ?_⟩
    simp only [along]
    rw [abs_mul]
    exact mul_le_mul (h1.bd _) (h2 _ _) (abs_nonneg _) ((abs_nonneg _).trans (h1.bd (s 0)))

theorem along_meas (mΨ : Measurable fun p : X × W => Ψ p.1 p.2) (l : List (ℕ × (X → ℝ))) (hl : ∀ a ∈ l, ∃ B₀, Bd a.2 B₀) (z : X) (k : ℕ) :
    Measurable fun ω : ℕ → W => along (pth Ψ z ω) k l := by
  induction l generalizing k with
  | nil => exact measurable_const
  | cons a l ih =>
    obtain ⟨B₁, h1⟩ := hl a List.mem_cons_self
    exact (h1.meas.comp ((CoordPath.measurable_run mΨ (k + a.1)).comp measurable_prodMk_left)).mul
      (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (k + a.1))

/-- The first member of the noise sequence is integrated last. -/
theorem int_cons {g : (ℕ → W) → ℝ} (mg : Measurable g) {C : ℝ} (hg : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω ∂CoordPath.seqL μ = ∫ a, ∫ ω, g (CoordPath.cons (a, ω)) ∂CoordPath.seqL μ ∂μ := by
  have h1 : ∫ ω, g ω ∂CoordPath.seqL μ = ∫ ω, g ω ∂((μ.prod (CoordPath.seqL μ)).map CoordPath.cons) := by rw [CoordPath.cons_law]
  rw [h1, integral_map CoordPath.measurable_cons.aemeasurable mg.aestronglyMeasurable, integral_prod]
  exact Integrable.of_bound (mg.comp CoordPath.measurable_cons).aestronglyMeasurable C
    (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hg _)

/-- **The Markov property**: the iterated averages are the expectations of the products along the path. -/
theorem path_int (mΨ : Measurable fun p : X × W => Ψ p.1 p.2) (l : List (ℕ × (X → ℝ))) (hl : ∀ a ∈ l, ∃ B₀, Bd a.2 B₀) (z : X) :
    ∫ ω, along (pth Ψ z ω) 0 l ∂CoordPath.seqL μ = chainE μ Ψ l z := by
  induction l generalizing z with
  | nil => simp [along, chainE]
  | cons a l ih =>
    obtain ⟨n, φ⟩ := a
    have hl' := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨B₁, h1⟩ := hl _ List.mem_cons_self
    have key : ∀ (m : ℕ) (z : X), ∫ ω, along (pth Ψ z ω) 0 ((m, φ) :: l) ∂CoordPath.seqL μ =
        (Op μ Ψ)^[m] (fun z => φ z * chainE μ Ψ l z) z := fun m => by
      have hm : ∀ a ∈ (m, φ) :: l, ∃ B₀, Bd a.2 B₀ := fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨B₁, h1⟩
        · exact hl' b hb
      induction m with
      | zero =>
        intro z
        simp only [along, Function.iterate_zero, id]
        rw [← ih hl' z, ← integral_const_mul]
        rfl
      | succ m im =>
        intro z
        obtain ⟨C, hC⟩ := along_bd ((m + 1, φ) :: l) hm
        have hm' : ∀ a ∈ (m, φ) :: l, ∃ B₀, Bd a.2 B₀ := fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨B₁, h1⟩
          · exact hl' b hb
        rw [int_cons (along_meas mΨ _ hm z 0) (fun ω => hC _ _), Function.iterate_succ_apply']
        refine integral_congr_ae (.of_forall fun a => ?_)
        change ∫ ω, along (pth Ψ z (CoordPath.cons (a, ω))) 0 ((m + 1, φ) :: l) ∂CoordPath.seqL μ =
          (Op μ Ψ)^[m] (fun z => φ z * chainE μ Ψ l z) (Ψ z a)
        rw [← im hm' (Ψ z a)]
        refine integral_congr_ae (.of_forall fun ω => ?_)
        change φ (pth Ψ z (CoordPath.cons (a, ω)) (0 + (m + 1))) * along (pth Ψ z (CoordPath.cons (a, ω))) (0 + (m + 1)) l =
          φ (pth Ψ (Ψ z a) ω (0 + m)) * along (pth Ψ (Ψ z a) ω) (0 + m) l
        rw [show 0 + (m + 1) = (0 + m) + 1 by ring, pth_cons, along_cons]
    exact key n z

end path

open AnisoKick AnisoPlain AnisoProcess in
/-- **`thm:aniso`(ii), finite-dimensional distributions.** Along the path of the chain with step `h i` from `z`, driven by independent
standard Gaussian vectors, the expectations of products at the times `n₁ h`, `(n₁ + n₂) h`, … converge to those of the limit semigroup. -/
theorem fdd_plain {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (hκ : IsShear lam κ)
    (c τ : ℝ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hS : LocallyLipschitz S) (hK : LocallyLipschitz K)
    {ι : Type*} {𝓁 : Filter ι} {h : ι → ℝ} (h0 : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) (hh : Tendsto h 𝓁 (𝓝 0))
    (l : List ((ι → ℕ) × ℝ≥0 × (Phase E → ℝ)))
    (hl : ∀ a ∈ l, Tendsto (fun i => a.1 i * h i) 𝓁 (𝓝 a.2.1) ∧ ∃ B₀, Cls a.2.2 B₀) (z : Phase E) :
    Tendsto (fun i => ∫ ω, along (pth (stepG κ S K c τ (h i)) z ω) 0 (l.map fun a => (a.1 i, a.2.2)) ∂CoordPath.seqL (stdGaussian E))
      𝓁 (𝓝 (procE (P mκ hκ c τ hS hK) (l.map fun a => a.2) z)) := by
  have H := plain_reg mκ hκ c τ hS hK
  obtain ⟨e, he, q⟩ := fdd H H h0 h1 hh l hl ‖z.1‖
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [q] with i hi
  rw [Real.dist_eq, path_int (H.sch.meas _ (h0 i) (h1 i)) _ (by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    obtain ⟨B₃, h3⟩ := (hl c hc).2
    exact ⟨B₃, h3.toBd⟩)]
  exact hi z le_rfl

end RTS.AnisoFdd
