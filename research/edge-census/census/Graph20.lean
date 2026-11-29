import Theta233Lower
import Graph20Part6
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Graph20
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 4) || (x 1 && x 6) || (x 2 && x 5) || (x 2 && x 7) || (x 3 && x 6) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 6)

def upperCircuit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[8,7]⟩,⟨.and,[4,9]⟩,⟨.or,[0,2]⟩,⟨.or,[11,6]⟩,⟨.and,[5,12]⟩,⟨.or,[1,3]⟩,⟨.and,[6,14]⟩,⟨.or,[2,3]⟩,⟨.and,[7,16]⟩,⟨.or,[10,13]⟩,⟨.or,[18,15]⟩,⟨.or,[19,17]⟩],20⟩

theorem upperSize : upperCircuit.size = 13 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert282xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    13 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert282xG ≠ 0 := by decide
  have hlt : cert282xG < 2^256 := by decide
  have hbit : cert282xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert282xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert282xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 13 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph20
end Frontier
