import CycleLeaves
import Mathlib.Data.List.GetD

namespace Frontier
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def shiftedGate (k : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (k + ·)⟩

def shiftedCircuit (k : ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (shiftedGate k), k + C.output⟩

private def appendGate (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem addGate (u w : List Bool) (g : Gate) :
    appendGate (u ++ w) (shiftedGate u.length g) = u ++ appendGate w g := by
  have read (i : ℕ) : (u ++ w).getD (u.length + i) false = w.getD i false := by
    rw [List.getD_append_right u w false _ (by omega), Nat.add_sub_cancel_left]
  simp only [appendGate, shiftedGate, List.map_map, Function.comp_def, read, List.append_assoc]

private theorem addGates (u : List Bool) (gs : List Gate) (w : List Bool) :
    ((gs.map (shiftedGate u.length)).foldl appendGate (u ++ w)) =
      u ++ gs.foldl appendGate w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simpa only [List.map_cons, List.foldl_cons, addGate] using ih (appendGate w g)

theorem shiftEval (u x : List Bool) (C : Circuit) :
    (shiftedCircuit u.length C).eval (u ++ x) = C.eval x := by
  change (((C.gates.map (shiftedGate u.length)).foldl appendGate (u ++ x)).getD
    (u.length + C.output) false) = _
  rw [addGates, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rfl

theorem shiftLegal {k : ℕ} {C : Circuit} (legal : FanInTwo C) :
    FanInTwo (shiftedCircuit k C) := by
  intro g hg
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hg
  simpa [shiftedGate] using legal old ho

end Frontier
