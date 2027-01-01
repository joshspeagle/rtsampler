import RTS.Adjusted.Exactness.WindowsAndTrees

/-!
# The open blocks of the doubling algorithm (paper: `prop:tree-exactness`(ii), `thm:general`(iv))

A block is open when it and every dyadic block inside it pass. `openF` gives the flags "this block is open" for the recursion `treeK`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace RTS.TreeAlgorithm

/-- A block is open when it and every dyadic block inside it pass. -/
def isOpen : (n : ℕ) → Flags n → Bool
  | 0, p => p
  | n + 1, p => p.1 && (isOpen n p.2.1 && isOpen n p.2.2)

/-- The flags "this block is open". -/
def openF : (n : ℕ) → Flags n → Flags n
  | 0, p => p
  | n + 1, p => (isOpen (n + 1) p, openF n p.2.1, openF n p.2.2)

/-! ### Measurability -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_isOpen : (n : ℕ) → {p : Ω → Flags n} → MeasFlags n p → Measurable fun b => isOpen n (p b)
  | 0, _, h => h
  | n + 1, _, h => (measurable_of_countable (fun x : Bool × Bool × Bool => x.1 && (x.2.1 && x.2.2))).comp
      (h.1.prodMk ((measurable_isOpen n h.2.1).prodMk (measurable_isOpen n h.2.2)))

theorem measFlags_openF : (n : ℕ) → {p : Ω → Flags n} → MeasFlags n p → MeasFlags n fun b => openF n (p b)
  | 0, _, h => h
  | n + 1, _, h => ⟨measurable_isOpen (n + 1) h, measFlags_openF n h.2.1, measFlags_openF n h.2.2⟩

end RTS.TreeAlgorithm
