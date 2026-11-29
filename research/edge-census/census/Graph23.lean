import Graph22
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert399xR : List Nat := varsOf 92
def cert399xG : Nat := 0xfff0ff00fff0ff00f0f0f000f0f0f000fff0ff00fff0ff00f0f0f000f0f0f000
def cert399xPos : List Nat := [12,12,20,20,84,84,88]
def cert399xNeg : List Nat := [4,8,4,16,68,80,80]
def cert399xMask : Nat := fullMask 7
def cert399xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x43,0x2),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7c,0x68),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert399xSteps : List (Nat × Nat × Nat) := []
def cert399xW : BT Decor := buildWiresBT 2 cert399xBase cert399xSteps
def cert399xAutoList : List (List (Nat × Nat)) := [[]]
def cert399xAutos : BT (List (Nat × Nat)) := btOfList 1 cert399xAutoList
lemma cert399xPairs : goodPairs cert399xG cert399xPos cert399xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert399xBaseOk : ∀ x ∈ cert399xBase, faithful cert399xPos cert399xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert399xWOk : btAll (fun x => faithful cert399xPos cert399xNeg x ∧ x.1 < 2^256) cert399xW := buildWiresBT_faithful cert399xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert399xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert399xG = cert399xG) cert399xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert399xSliceList : List (Option (Nat × Nat)) := []
def cert399xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert399xSliceList
lemma cert399xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert399xR cert399xG p.1 p.2) cert399xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert399xR cert399xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert399xEmpty : BT (List (List Nat)) := BT.empty
lemma cert399xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert399xG (3 - 1) xs.toFinset) cert399xEmpty := trivial
def cert399xBlock3_0Specs : List PoolSpec := []
def cert399xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert399xW cert399xR cert399xSlices cert399xBlock3_0Specs
def cert399xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert399xBlock3_0Ok : checkNodesBT cert399xW cert399xG cert399xMask cert399xBlock3_0Pools cert399xAutos cert399xEmpty 3 cert399xBlock3_0 = true := by decide +kernel
lemma cert399xBlock3_0Mem : ∀ ns ∈ cert399xBlock3_0, Impossible cert399xG 3 (nodeValsBT cert399xW ns).toFinset := checkNodesBT_mem (by decide) cert399xPairs cert399xWOk (buildPoolsBT_sound cert399xSlicesOk) cert399xAutosOk cert399xEmptyOk cert399xBlock3_0Ok
def cert399xNodes3 : List NodeSpec := cert399xBlock3_0
def cert399xBucket3 : BT (List (List Nat)) := buildBucketsBT cert399xW cert399xNodes3
lemma cert399xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert399xG 3 xs.toFinset) cert399xBucket3 := buildBucketsBT_of_mem cert399xBlock3_0Mem
lemma cert399xBound : Lower cert399xR cert399xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 6,8,72)]) (by decide +kernel) cert399xBucket3Ok (by decide +kernel)
def cert400xR : List Nat := varsOf 108
def cert400xG : Nat := 0xffffffffff00ff00f000f000f000f000ffffffffff00ff00f000f000f000f000
def cert400xPos : List Nat := [12,12,44,44,72,72,100]
def cert400xNeg : List Nat := [4,8,36,40,8,64,36]
def cert400xMask : Nat := fullMask 7
def cert400xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x45),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert400xSteps : List (Nat × Nat × Nat) := []
def cert400xW : BT Decor := buildWiresBT 2 cert400xBase cert400xSteps
def cert400xAutoList : List (List (Nat × Nat)) := [[]]
def cert400xAutos : BT (List (Nat × Nat)) := btOfList 1 cert400xAutoList
lemma cert400xPairs : goodPairs cert400xG cert400xPos cert400xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert400xBaseOk : ∀ x ∈ cert400xBase, faithful cert400xPos cert400xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert400xWOk : btAll (fun x => faithful cert400xPos cert400xNeg x ∧ x.1 < 2^256) cert400xW := buildWiresBT_faithful cert400xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert400xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert400xG = cert400xG) cert400xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert400xSliceList : List (Option (Nat × Nat)) := []
def cert400xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert400xSliceList
lemma cert400xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert400xR cert400xG p.1 p.2) cert400xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert400xR cert400xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert400xEmpty : BT (List (List Nat)) := BT.empty
lemma cert400xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert400xG (3 - 1) xs.toFinset) cert400xEmpty := trivial
def cert400xBlock3_0Specs : List PoolSpec := []
def cert400xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert400xW cert400xR cert400xSlices cert400xBlock3_0Specs
def cert400xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert400xBlock3_0Ok : checkNodesBT cert400xW cert400xG cert400xMask cert400xBlock3_0Pools cert400xAutos cert400xEmpty 3 cert400xBlock3_0 = true := by decide +kernel
lemma cert400xBlock3_0Mem : ∀ ns ∈ cert400xBlock3_0, Impossible cert400xG 3 (nodeValsBT cert400xW ns).toFinset := checkNodesBT_mem (by decide) cert400xPairs cert400xWOk (buildPoolsBT_sound cert400xSlicesOk) cert400xAutosOk cert400xEmptyOk cert400xBlock3_0Ok
def cert400xNodes3 : List NodeSpec := cert400xBlock3_0
def cert400xBucket3 : BT (List (List Nat)) := buildBucketsBT cert400xW cert400xNodes3
lemma cert400xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert400xG 3 xs.toFinset) cert400xBucket3 := buildBucketsBT_of_mem cert400xBlock3_0Mem
lemma cert400xBound : Lower cert400xR cert400xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,64,96),(VAR 6,8,72)]) (by decide +kernel) cert400xBucket3Ok (by decide +kernel)
def cert398xR : List Nat := varsOf 252
def cert398xG : Nat := 0xffffffffffffff00fffffffffffff000fffffffffff0ff00f0f0f000f0f0f000
def cert398xPos : List Nat := [12,12,12,12,12,12,20,20,20,20,20,44,44,52,72,72,72,72,84,84,88,88,96,100,100,112,140,140,144,144,152,152,160,164,168,200,208]
def cert398xNeg : List Nat := [4,8,36,40,132,136,4,16,36,68,80,36,40,36,8,64,80,136,68,80,24,80,64,36,68,80,132,136,16,128,24,136,128,36,136,136,80]
def cert398xMask : Nat := fullMask 37
def cert398xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x20d8c3fff,0x205842b55),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xccc33d83f,0xcc812502a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x10f23c27c0,0x1052390480),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x703c03800,0x20080390c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1803ffc000,0x10036d8600),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1ffc000000,0xdac020030)]
def cert398xSteps : List (Nat × Nat × Nat) := [(1,0,3),(1,0,4),(3,1,7),(1,0,5),(3,2,9),(1,1,2),(3,0,11),(1,1,3),(2,13,4),(1,1,5),(1,2,3),(2,16,5),(1,2,4),(1,4,5),(3,3,19)]
def cert398xW : BT Decor := buildWiresBT 5 cert398xBase cert398xSteps
def cert398xAutoList : List (List (Nat × Nat)) := [[]]
def cert398xAutos : BT (List (Nat × Nat)) := btOfList 1 cert398xAutoList
lemma cert398xPairs : goodPairs cert398xG cert398xPos cert398xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert398xBaseOk : ∀ x ∈ cert398xBase, faithful cert398xPos cert398xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert398xWOk : btAll (fun x => faithful cert398xPos cert398xNeg x ∧ x.1 < 2^256) cert398xW := buildWiresBT_faithful cert398xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert398xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert398xG = cert398xG) cert398xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert398xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 144 0,4),some (subcubeFast 96 0,4),some (subcubeFast 72 0,4),some (subcubeFast 20 0,4),some (subcubeFast 12 0,4)]
def cert398xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert398xSliceList
lemma cert398xSlice0 : Slice cert398xR cert398xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert399xR) (qGoal := cert399xG) (by decide +kernel) cert399xBound
lemma cert398xSlice1 : Slice cert398xR cert398xG (subcubeFast 144 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert400xR) (qGoal := cert400xG) (by decide +kernel) cert400xBound
lemma cert398xSlice2 : Slice cert398xR cert398xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert358xR) (qGoal := cert358xG) (by decide +kernel) cert358xBound
lemma cert398xSlice3 : Slice cert398xR cert398xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert359xR) (qGoal := cert359xG) (by decide +kernel) cert359xBound
lemma cert398xSlice4 : Slice cert398xR cert398xG (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert97xR) (qGoal := cert97xG) (by decide +kernel) cert97xBound
lemma cert398xSlice5 : Slice cert398xR cert398xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert98xR) (qGoal := cert98xG) (by decide +kernel) cert98xBound
lemma cert398xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert398xR cert398xG p.1 p.2) cert398xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert398xR cert398xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert398xSlice0) (forall_cons (fun _ h => by cases h; exact cert398xSlice1) (forall_cons (fun _ h => by cases h; exact cert398xSlice2) (forall_cons (fun _ h => by cases h; exact cert398xSlice3) (forall_cons (fun _ h => by cases h; exact cert398xSlice4) (forall_cons (fun _ h => by cases h; exact cert398xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert398xEmpty : BT (List (List Nat)) := BT.empty
lemma cert398xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert398xG (5 - 1) xs.toFinset) cert398xEmpty := trivial
def cert398xBlock5_0Specs : List PoolSpec := []
def cert398xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert398xW cert398xR cert398xSlices cert398xBlock5_0Specs
def cert398xBlock5_0 : List NodeSpec := [([17,0,1,2,3,4],[],[]),([14,0,1,2,3,5],[],[]),([20,0,1,2,4,5],[],[])]
lemma cert398xBlock5_0Ok : checkNodesBT cert398xW cert398xG cert398xMask cert398xBlock5_0Pools cert398xAutos cert398xEmpty 5 cert398xBlock5_0 = true := by decide +kernel
lemma cert398xBlock5_0Mem : ∀ ns ∈ cert398xBlock5_0, Impossible cert398xG 5 (nodeValsBT cert398xW ns).toFinset := checkNodesBT_mem (by decide) cert398xPairs cert398xWOk (buildPoolsBT_sound cert398xSlicesOk) cert398xAutosOk cert398xEmptyOk cert398xBlock5_0Ok
def cert398xBlock5_1Specs : List PoolSpec := []
def cert398xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert398xW cert398xR cert398xSlices cert398xBlock5_1Specs
def cert398xBlock5_1 : List NodeSpec := [([10,0,1,3,4,5],[],[]),([8,0,2,3,4,5],[],[]),([12,1,2,3,4,5],[],[])]
lemma cert398xBlock5_1Ok : checkNodesBT cert398xW cert398xG cert398xMask cert398xBlock5_1Pools cert398xAutos cert398xEmpty 5 cert398xBlock5_1 = true := by decide +kernel
lemma cert398xBlock5_1Mem : ∀ ns ∈ cert398xBlock5_1, Impossible cert398xG 5 (nodeValsBT cert398xW ns).toFinset := checkNodesBT_mem (by decide) cert398xPairs cert398xWOk (buildPoolsBT_sound cert398xSlicesOk) cert398xAutosOk cert398xEmptyOk cert398xBlock5_1Ok
def cert398xNodes5 : List NodeSpec := cert398xBlock5_0 ++ cert398xBlock5_1
def cert398xBucket5 : BT (List (List Nat)) := buildBucketsBT cert398xW cert398xNodes5
lemma cert398xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert398xG 5 xs.toFinset) cert398xBucket5 := buildBucketsBT_of_mem (forall_append cert398xBlock5_0Mem cert398xBlock5_1Mem)
def cert398xBlock6_0Specs : List PoolSpec := [(3,[]),(4,[])]
def cert398xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert398xW cert398xR cert398xSlices cert398xBlock6_0Specs
def cert398xBlock6_0 : List NodeSpec := [([0,1,2,11,3,4,5],[1],[0]),([0,1,2,3,6,4,5],[],[]),([0,1,2,3,13,4,5],[0],[0])]
lemma cert398xBlock6_0Ok : checkNodesBT cert398xW cert398xG cert398xMask cert398xBlock6_0Pools cert398xAutos cert398xBucket5 6 cert398xBlock6_0 = true := by decide +kernel
lemma cert398xBlock6_0Mem : ∀ ns ∈ cert398xBlock6_0, Impossible cert398xG 6 (nodeValsBT cert398xW ns).toFinset := checkNodesBT_mem (by decide) cert398xPairs cert398xWOk (buildPoolsBT_sound cert398xSlicesOk) cert398xAutosOk cert398xBucket5Ok cert398xBlock6_0Ok
def cert398xBlock6_1Specs : List PoolSpec := [(3,[]),(1,[])]
def cert398xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert398xW cert398xR cert398xSlices cert398xBlock6_1Specs
def cert398xBlock6_1 : List NodeSpec := [([0,1,2,3,16,4,5],[1],[0]),([0,1,2,3,4,7,5],[0],[0]),([0,1,2,3,4,18,5],[],[])]
lemma cert398xBlock6_1Ok : checkNodesBT cert398xW cert398xG cert398xMask cert398xBlock6_1Pools cert398xAutos cert398xBucket5 6 cert398xBlock6_1 = true := by decide +kernel
lemma cert398xBlock6_1Mem : ∀ ns ∈ cert398xBlock6_1, Impossible cert398xG 6 (nodeValsBT cert398xW ns).toFinset := checkNodesBT_mem (by decide) cert398xPairs cert398xWOk (buildPoolsBT_sound cert398xSlicesOk) cert398xAutosOk cert398xBucket5Ok cert398xBlock6_1Ok
def cert398xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert398xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert398xW cert398xR cert398xSlices cert398xBlock6_2Specs
def cert398xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,15],[],[]),([0,1,2,3,4,5,19],[1],[0])]
lemma cert398xBlock6_2Ok : checkNodesBT cert398xW cert398xG cert398xMask cert398xBlock6_2Pools cert398xAutos cert398xBucket5 6 cert398xBlock6_2 = true := by decide +kernel
lemma cert398xBlock6_2Mem : ∀ ns ∈ cert398xBlock6_2, Impossible cert398xG 6 (nodeValsBT cert398xW ns).toFinset := checkNodesBT_mem (by decide) cert398xPairs cert398xWOk (buildPoolsBT_sound cert398xSlicesOk) cert398xAutosOk cert398xBucket5Ok cert398xBlock6_2Ok
def cert398xNodes6 : List NodeSpec := cert398xBlock6_0 ++ cert398xBlock6_1 ++ cert398xBlock6_2
def cert398xBucket6 : BT (List (List Nat)) := buildBucketsBT cert398xW cert398xNodes6
lemma cert398xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert398xG 6 xs.toFinset) cert398xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert398xBlock6_0Mem cert398xBlock6_1Mem) cert398xBlock6_2Mem)
def cert398xBlock7_0Specs : List PoolSpec := [(3,[]),(1,[]),(4,[]),(0,[]),(2,[]),(5,[])]
def cert398xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert398xW cert398xR cert398xSlices cert398xBlock7_0Specs
def cert398xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert398xBlock7_0Ok : checkNodesBT cert398xW cert398xG cert398xMask cert398xBlock7_0Pools cert398xAutos cert398xBucket6 7 cert398xBlock7_0 = true := by decide +kernel
lemma cert398xBlock7_0Mem : ∀ ns ∈ cert398xBlock7_0, Impossible cert398xG 7 (nodeValsBT cert398xW ns).toFinset := checkNodesBT_mem (by decide) cert398xPairs cert398xWOk (buildPoolsBT_sound cert398xSlicesOk) cert398xAutosOk cert398xBucket6Ok cert398xBlock7_0Ok
def cert398xNodes7 : List NodeSpec := cert398xBlock7_0
def cert398xBucket7 : BT (List (List Nat)) := buildBucketsBT cert398xW cert398xNodes7
lemma cert398xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert398xG 7 xs.toFinset) cert398xBucket7 := buildBucketsBT_of_mem cert398xBlock7_0Mem
lemma cert398xBound : Lower cert398xR cert398xG 8 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert398xBucket7Ok (by decide +kernel)
def cert397xR := varsOf 255
def cert397xG : Nat := 0xffffffffffffffeefffffffffffffcccfffffffffffaffaaf0f0f000f0f0f000
lemma cert397xBound : Lower cert397xR cert397xG 10 := lift_of (z := 3) (o := 0) (essPairs := [(VAR 0,64,65),(VAR 1,128,130)]) (by decide +kernel) cert398xBound
namespace Graph23
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 6) || (x 1 && x 7) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 6) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[8,5]⟩,⟨.and,[6,9]⟩,⟨.or,[1,4]⟩,⟨.or,[11,5]⟩,⟨.and,[7,12]⟩,⟨.or,[3,4]⟩,⟨.and,[2,14]⟩,⟨.or,[10,13]⟩,⟨.or,[16,15]⟩],17⟩

theorem upperSize : upperCircuit.size = 10 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert397xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    10 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert397xG ≠ 0 := by decide
  have hlt : cert397xG < 2^256 := by decide
  have hbit : cert397xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert397xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert397xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 10 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph23
end Frontier
