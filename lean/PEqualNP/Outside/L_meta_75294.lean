import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75294

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [17, 16]⟩, ⟨.or, [18, 4]⟩], 19⟩

theorem fits : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75294

theorem PEqualNP.Outside.L_meta_75294 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275369 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_75294.witness, PEqualNP.Outside.L_meta_75294.fits, by decide +kernel, by decide, by decide +kernel⟩
