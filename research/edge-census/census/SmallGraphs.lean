import SmallLower
namespace FrontierSmall
open CycleLeaves Frontier PEqualNP.CircuitLowerBounds
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Graph0

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 5 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 3 && x 4)

def upperCircuit : Circuit := ⟨[⟨.or,[1,2]⟩,⟨.and,[0,5]⟩,⟨.or,[1,4]⟩,⟨.and,[3,7]⟩,⟨.and,[2,4]⟩,⟨.or,[6,8]⟩,⟨.or,[10,9]⟩],11⟩

theorem upperSize : upperCircuit.size = 7 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 5 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 3 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 5 => evalInput r ⟨3+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert0xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert0xG 7 :=
  lift_of (z := 7) (o := 0) (essPairs := []) (by decide +kernel) cert0xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    7 ≤ C.gates.length := by
  let padded := shiftedCircuit 3 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert0xG ≠ 0 := by decide
  have hlt : cert0xG < 2^256 := by decide
  have hbit : cert0xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert0xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 3 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert0xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 5 edgeFunction s ↔ 7 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph0
namespace Graph1

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 6 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 5)

def upperCircuit : Circuit := ⟨[⟨.or,[1,2]⟩,⟨.and,[0,6]⟩,⟨.or,[1,5]⟩,⟨.and,[3,8]⟩,⟨.or,[2,5]⟩,⟨.and,[4,10]⟩,⟨.or,[7,9]⟩,⟨.or,[12,11]⟩],13⟩

theorem upperSize : upperCircuit.size = 8 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 6 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 2 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 6 => evalInput r ⟨2+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert6xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert6xG 8 :=
  lift_of (z := 3) (o := 0) (essPairs := []) (by decide +kernel) cert6xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    8 ≤ C.gates.length := by
  let padded := shiftedCircuit 2 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert6xG ≠ 0 := by decide
  have hlt : cert6xG < 2^256 := by decide
  have hbit : cert6xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert6xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 2 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert6xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 6 edgeFunction s ↔ 8 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph1
namespace Graph2

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 6 → Bool) : Bool := (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 5)

def upperCircuit : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[6,4]⟩,⟨.and,[5,7]⟩,⟨.or,[2,3]⟩,⟨.and,[1,9]⟩,⟨.and,[2,4]⟩,⟨.or,[8,10]⟩,⟨.or,[12,11]⟩],13⟩

theorem upperSize : upperCircuit.size = 8 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 6 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 2 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 6 => evalInput r ⟨2+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert11xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert11xG 8 :=
  lift_of (z := 3) (o := 0) (essPairs := []) (by decide +kernel) cert11xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    8 ≤ C.gates.length := by
  let padded := shiftedCircuit 2 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert11xG ≠ 0 := by decide
  have hlt : cert11xG < 2^256 := by decide
  have hbit : cert11xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert11xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 2 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert11xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 6 edgeFunction s ↔ 8 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph2
namespace Graph3

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 7 → Bool) : Bool := (x 0 && x 1) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 6)

def upperCircuit : Circuit := ⟨[⟨.or,[0,6]⟩,⟨.and,[1,7]⟩,⟨.or,[3,4]⟩,⟨.and,[2,9]⟩,⟨.or,[3,6]⟩,⟨.and,[5,11]⟩,⟨.and,[4,6]⟩,⟨.or,[8,10]⟩,⟨.or,[14,12]⟩,⟨.or,[15,13]⟩],16⟩

theorem upperSize : upperCircuit.size = 10 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 7 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 1 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 7 => evalInput r ⟨1+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert12xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert12xG 10 :=
  lift_of (z := 1) (o := 0) (essPairs := []) (by decide +kernel) cert12xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    10 ≤ C.gates.length := by
  let padded := shiftedCircuit 1 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert12xG ≠ 0 := by decide
  have hlt : cert12xG < 2^256 := by decide
  have hbit : cert12xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert12xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 1 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert12xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 7 edgeFunction s ↔ 10 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph3
namespace Graph4

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 7 → Bool) : Bool := (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 6)

def upperCircuit : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[7,6]⟩,⟨.and,[5,8]⟩,⟨.or,[1,4]⟩,⟨.and,[6,10]⟩,⟨.or,[3,4]⟩,⟨.and,[2,12]⟩,⟨.or,[9,11]⟩,⟨.or,[14,13]⟩],15⟩

theorem upperSize : upperCircuit.size = 9 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 7 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 1 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 7 => evalInput r ⟨1+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert30xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert30xG 9 :=
  lift_of (z := 1) (o := 0) (essPairs := []) (by decide +kernel) cert30xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    9 ≤ C.gates.length := by
  let padded := shiftedCircuit 1 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert30xG ≠ 0 := by decide
  have hlt : cert30xG < 2^256 := by decide
  have hbit : cert30xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert30xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 1 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert30xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 7 edgeFunction s ↔ 9 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph4
namespace Graph5

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 7 → Bool) : Bool := (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 5) || (x 3 && x 6) || (x 4 && x 5) || (x 4 && x 6)

def upperCircuit : Circuit := ⟨[⟨.or,[0,4]⟩,⟨.and,[5,7]⟩,⟨.or,[1,3]⟩,⟨.or,[9,4]⟩,⟨.and,[6,10]⟩,⟨.or,[3,5]⟩,⟨.and,[2,12]⟩,⟨.or,[8,11]⟩,⟨.or,[14,13]⟩],15⟩

theorem upperSize : upperCircuit.size = 9 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 7 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 1 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 7 => evalInput r ⟨1+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert31xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert31xG 9 :=
  lift_of (z := 1) (o := 0) (essPairs := []) (by decide +kernel) cert31xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    9 ≤ C.gates.length := by
  let padded := shiftedCircuit 1 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert31xG ≠ 0 := by decide
  have hlt : cert31xG < 2^256 := by decide
  have hbit : cert31xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert31xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 1 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert31xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 7 edgeFunction s ↔ 9 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph5
namespace Graph6

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 7 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 5) || (x 3 && x 6) || (x 4 && x 5) || (x 4 && x 6)

def upperCircuit : Circuit := ⟨[⟨.or,[0,6]⟩,⟨.and,[1,7]⟩,⟨.or,[0,2]⟩,⟨.and,[5,9]⟩,⟨.or,[2,6]⟩,⟨.and,[3,11]⟩,⟨.or,[5,6]⟩,⟨.and,[4,13]⟩,⟨.or,[8,10]⟩,⟨.or,[15,12]⟩,⟨.or,[16,14]⟩],17⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 7 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 1 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 7 => evalInput r ⟨1+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert38xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert38xG 11 :=
  lift_of (z := 1) (o := 0) (essPairs := []) (by decide +kernel) cert38xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.length := by
  let padded := shiftedCircuit 1 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert38xG ≠ 0 := by decide
  have hlt : cert38xG < 2^256 := by decide
  have hbit : cert38xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert38xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 1 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert38xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 7 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph6
namespace Graph7

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 7 → Bool) : Bool := (x 0 && x 6) || (x 1 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 6)

def upperCircuit : Circuit := ⟨[⟨.or,[0,4]⟩,⟨.or,[7,5]⟩,⟨.and,[6,8]⟩,⟨.or,[1,4]⟩,⟨.and,[2,10]⟩,⟨.or,[1,5]⟩,⟨.and,[3,12]⟩,⟨.or,[9,11]⟩,⟨.or,[14,13]⟩],15⟩

theorem upperSize : upperCircuit.size = 9 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 7 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 1 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 7 => evalInput r ⟨1+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert55xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert55xG 9 :=
  lift_of (z := 1) (o := 0) (essPairs := []) (by decide +kernel) cert55xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    9 ≤ C.gates.length := by
  let padded := shiftedCircuit 1 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert55xG ≠ 0 := by decide
  have hlt : cert55xG < 2^256 := by decide
  have hbit : cert55xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert55xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 1 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert55xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 7 edgeFunction s ↔ 9 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph7
namespace Graph8

open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 7 → Bool) : Bool := (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 6)

def upperCircuit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[7,4]⟩,⟨.or,[8,5]⟩,⟨.and,[6,9]⟩,⟨.or,[3,4]⟩,⟨.and,[2,11]⟩,⟨.and,[3,5]⟩,⟨.or,[10,12]⟩,⟨.or,[14,13]⟩],15⟩

theorem upperSize : upperCircuit.size = 9 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 7 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

def pre (r : Row) := List.ofFn (fun i : Fin 1 => evalInput r ⟨i.val,by omega⟩)
def tailInput (r : Row) := fun i : Fin 7 => evalInput r ⟨1+i.val,by omega⟩
theorem tableCorrect : ∀ r : Row, edgeFunction (tailInput r) = cert56xG.testBit r.val := by decide +kernel
theorem inputSplit : ∀ r : Row, List.ofFn (evalInput r) = pre r ++ List.ofFn (tailInput r) := by decide +kernel
lemma wholeBound : Lower (varsOf 255) cert56xG 9 :=
  lift_of (z := 1) (o := 0) (essPairs := []) (by decide +kernel) cert56xBound
theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    9 ≤ C.gates.length := by
  let padded := shiftedCircuit 1 C
  have hg' : FanInTwo padded := shiftLegal hg
  have legal : ∀ g ∈ padded.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg' g h
  have hzero : cert56xG ≠ 0 := by decide
  have hlt : cert56xG < 2^256 := by decide
  have hbit : cert56xG.testBit 0 = false := by decide
  have rows (r : Row) : padded.eval (List.ofFn (evalInput r)) = cert56xG.testBit r.val := by
    rw [inputSplit]
    have len : (pre r).length = 1 := List.length_ofFn
    have eqn := shiftEval (pre r) (List.ofFn (tailInput r)) C
    rw [len] at eqn
    exact eqn.trans ((hc _).trans (tableCorrect r))
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert56xG hzero hlt hbit padded.gates padded.output legal rows
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := wholeBound q next hq hav
  have le : padded.gates.countP isBin ≤ C.gates.length := by
    exact List.countP_le_length.trans_eq (by simp [padded, shiftedCircuit]) 
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 7 edgeFunction s ↔ 9 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans size
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph8
end FrontierSmall
