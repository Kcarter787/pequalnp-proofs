import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74041
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [21, 24]⟩, ⟨.or, [22, 25]⟩], 26⟩
lemma mono : Monotone2 witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma backs : NestedCover.ReadsBack 10 witness := by
  intro j hj
  have bound : j < 17 := hj
  interval_cases j <;> decide
lemma right : PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 26922478 (5*i.val+j.val)) witness := by
  unfold PEqualNP.Represents.Represents
  decide
end PEqualNP.Outside.L_meta_74041

theorem PEqualNP.Outside.L_meta_74041 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922478 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_74041.witness, PEqualNP.Outside.L_meta_74041.mono, PEqualNP.Outside.L_meta_74041.backs, by decide, PEqualNP.Outside.L_meta_74041.right⟩
