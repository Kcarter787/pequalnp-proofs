import Graph29
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert469xR := varsOf 255
def cert469xG : Nat := 0xfffffffffffffffffffffffffffefefeffffff00ffff0000ff00ff00ff000000
lemma cert469xBound : Lower cert469xR cert469xG 10 := lift_of (z := 7) (o := 0) (essPairs := [(VAR 0,128,129),(VAR 1,128,130),(VAR 2,128,132)]) (by decide +kernel) cert73xBound
namespace Graph30
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[8,2]⟩,⟨.or,[9,5]⟩,⟨.or,[10,6]⟩,⟨.and,[7,11]⟩,⟨.or,[4,5]⟩,⟨.and,[3,13]⟩,⟨.and,[4,6]⟩,⟨.or,[12,14]⟩,⟨.or,[16,15]⟩],17⟩

theorem upperSize : upperCircuit.size = 10 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert469xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    10 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert469xG ≠ 0 := by decide
  have hlt : cert469xG < 2^256 := by decide
  have hbit : cert469xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert469xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert469xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 10 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph30
end Frontier
