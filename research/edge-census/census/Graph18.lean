import Theta233Lower
import Graph17
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert250xR : List Nat := varsOf 102
def cert250xG : Nat := 0xffffffffccccccccc0c0c0c0c0c0c0c0ffffffffccccccccc0c0c0c0c0c0c0c0
def cert250xPos : List Nat := [6,6,38,38,66,66,100]
def cert250xNeg : List Nat := [2,4,34,36,2,64,36]
def cert250xMask : Nat := fullMask 7
def cert250xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert250xSteps : List (Nat × Nat × Nat) := []
def cert250xW : BT Decor := buildWiresBT 2 cert250xBase cert250xSteps
def cert250xAutoList : List (List (Nat × Nat)) := [[]]
def cert250xAutos : BT (List (Nat × Nat)) := btOfList 1 cert250xAutoList
lemma cert250xPairs : goodPairs cert250xG cert250xPos cert250xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert250xBaseOk : ∀ x ∈ cert250xBase, faithful cert250xPos cert250xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert250xWOk : btAll (fun x => faithful cert250xPos cert250xNeg x ∧ x.1 < 2^256) cert250xW := buildWiresBT_faithful cert250xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert250xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert250xG = cert250xG) cert250xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert250xSliceList : List (Option (Nat × Nat)) := []
def cert250xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert250xSliceList
lemma cert250xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert250xR cert250xG p.1 p.2) cert250xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert250xR cert250xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert250xEmpty : BT (List (List Nat)) := BT.empty
lemma cert250xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert250xG (3 - 1) xs.toFinset) cert250xEmpty := trivial
def cert250xBlock3_0Specs : List PoolSpec := []
def cert250xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert250xW cert250xR cert250xSlices cert250xBlock3_0Specs
def cert250xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert250xBlock3_0Ok : checkNodesBT cert250xW cert250xG cert250xMask cert250xBlock3_0Pools cert250xAutos cert250xEmpty 3 cert250xBlock3_0 = true := by decide +kernel
lemma cert250xBlock3_0Mem : ∀ ns ∈ cert250xBlock3_0, Impossible cert250xG 3 (nodeValsBT cert250xW ns).toFinset := checkNodesBT_mem (by decide) cert250xPairs cert250xWOk (buildPoolsBT_sound cert250xSlicesOk) cert250xAutosOk cert250xEmptyOk cert250xBlock3_0Ok
def cert250xNodes3 : List NodeSpec := cert250xBlock3_0
def cert250xBucket3 : BT (List (List Nat)) := buildBucketsBT cert250xW cert250xNodes3
lemma cert250xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert250xG 3 xs.toFinset) cert250xBucket3 := buildBucketsBT_of_mem cert250xBlock3_0Mem
lemma cert250xBound : Lower cert250xR cert250xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert250xBucket3Ok (by decide +kernel)
def cert251xR : List Nat := varsOf 166
def cert251xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cert251xPos : List Nat := [6,6,38,38,132,132,162]
def cert251xNeg : List Nat := [2,4,34,36,4,128,34]
def cert251xMask : Nat := fullMask 7
def cert251xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert251xSteps : List (Nat × Nat × Nat) := []
def cert251xW : BT Decor := buildWiresBT 2 cert251xBase cert251xSteps
def cert251xAutoList : List (List (Nat × Nat)) := [[]]
def cert251xAutos : BT (List (Nat × Nat)) := btOfList 1 cert251xAutoList
lemma cert251xPairs : goodPairs cert251xG cert251xPos cert251xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert251xBaseOk : ∀ x ∈ cert251xBase, faithful cert251xPos cert251xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert251xWOk : btAll (fun x => faithful cert251xPos cert251xNeg x ∧ x.1 < 2^256) cert251xW := buildWiresBT_faithful cert251xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert251xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert251xG = cert251xG) cert251xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert251xSliceList : List (Option (Nat × Nat)) := []
def cert251xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert251xSliceList
lemma cert251xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert251xR cert251xG p.1 p.2) cert251xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert251xR cert251xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert251xEmpty : BT (List (List Nat)) := BT.empty
lemma cert251xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert251xG (3 - 1) xs.toFinset) cert251xEmpty := trivial
def cert251xBlock3_0Specs : List PoolSpec := []
def cert251xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert251xW cert251xR cert251xSlices cert251xBlock3_0Specs
def cert251xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert251xBlock3_0Ok : checkNodesBT cert251xW cert251xG cert251xMask cert251xBlock3_0Pools cert251xAutos cert251xEmpty 3 cert251xBlock3_0 = true := by decide +kernel
lemma cert251xBlock3_0Mem : ∀ ns ∈ cert251xBlock3_0, Impossible cert251xG 3 (nodeValsBT cert251xW ns).toFinset := checkNodesBT_mem (by decide) cert251xPairs cert251xWOk (buildPoolsBT_sound cert251xSlicesOk) cert251xAutosOk cert251xEmptyOk cert251xBlock3_0Ok
def cert251xNodes3 : List NodeSpec := cert251xBlock3_0
def cert251xBucket3 : BT (List (List Nat)) := buildBucketsBT cert251xW cert251xNodes3
lemma cert251xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert251xG 3 xs.toFinset) cert251xBucket3 := buildBucketsBT_of_mem cert251xBlock3_0Mem
lemma cert251xBound : Lower cert251xR cert251xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,128,160),(VAR 7,4,132)]) (by decide +kernel) cert251xBucket3Ok (by decide +kernel)
def cert252xR : List Nat := varsOf 198
def cert252xG : Nat := 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccc0c0c0c0c0c0c0c0
def cert252xPos : List Nat := [6,6,66,66,194,194,196]
def cert252xNeg : List Nat := [2,4,2,64,130,192,192]
def cert252xMask : Nat := fullMask 7
def cert252xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert252xSteps : List (Nat × Nat × Nat) := []
def cert252xW : BT Decor := buildWiresBT 2 cert252xBase cert252xSteps
def cert252xAutoList : List (List (Nat × Nat)) := [[]]
def cert252xAutos : BT (List (Nat × Nat)) := btOfList 1 cert252xAutoList
lemma cert252xPairs : goodPairs cert252xG cert252xPos cert252xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert252xBaseOk : ∀ x ∈ cert252xBase, faithful cert252xPos cert252xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert252xWOk : btAll (fun x => faithful cert252xPos cert252xNeg x ∧ x.1 < 2^256) cert252xW := buildWiresBT_faithful cert252xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert252xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert252xG = cert252xG) cert252xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert252xSliceList : List (Option (Nat × Nat)) := []
def cert252xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert252xSliceList
lemma cert252xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert252xR cert252xG p.1 p.2) cert252xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert252xR cert252xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert252xEmpty : BT (List (List Nat)) := BT.empty
lemma cert252xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert252xG (3 - 1) xs.toFinset) cert252xEmpty := trivial
def cert252xBlock3_0Specs : List PoolSpec := []
def cert252xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert252xW cert252xR cert252xSlices cert252xBlock3_0Specs
def cert252xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert252xBlock3_0Ok : checkNodesBT cert252xW cert252xG cert252xMask cert252xBlock3_0Pools cert252xAutos cert252xEmpty 3 cert252xBlock3_0 = true := by decide +kernel
lemma cert252xBlock3_0Mem : ∀ ns ∈ cert252xBlock3_0, Impossible cert252xG 3 (nodeValsBT cert252xW ns).toFinset := checkNodesBT_mem (by decide) cert252xPairs cert252xWOk (buildPoolsBT_sound cert252xSlicesOk) cert252xAutosOk cert252xEmptyOk cert252xBlock3_0Ok
def cert252xNodes3 : List NodeSpec := cert252xBlock3_0
def cert252xBucket3 : BT (List (List Nat)) := buildBucketsBT cert252xW cert252xNodes3
lemma cert252xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert252xG 3 xs.toFinset) cert252xBucket3 := buildBucketsBT_of_mem cert252xBlock3_0Mem
lemma cert252xBound : Lower cert252xR cert252xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert252xBucket3Ok (by decide +kernel)
def cert249xR : List Nat := varsOf 230
def cert249xG : Nat := 0xfffffffffcfcfcfcfffffffff0f0f0f0ffffffffccccccccc0c0c0c0c0c0c0c0
def cert249xPos : List Nat := [6,6,6,6,6,6,38,38,66,66,66,66,66,70,96,96,96,100,100,132,132,132,160,160,160,162,162,194,194,196,196]
def cert249xNeg : List Nat := [2,4,34,36,68,130,34,36,2,34,64,68,130,68,32,36,64,36,68,4,36,128,32,34,128,34,130,130,192,68,192]
def cert249xMask : Nat := fullMask 31
def cert249xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1e003fff,0xe801365),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x603e20ff,0x201ea89a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c7c0c0,0x2d2c2cc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7807ff00,0x70052c10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff80000,0x5d201020)]
def cert249xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(3,1,9),(1,1,2),(2,11,4),(1,1,3),(3,0,13),(1,1,4),(1,2,3),(1,2,4),(1,3,4),(3,2,18)]
def cert249xW : BT Decor := buildWiresBT 5 cert249xBase cert249xSteps
def cert249xAutoList : List (List (Nat × Nat)) := [[]]
def cert249xAutos : BT (List (Nat × Nat)) := btOfList 1 cert249xAutoList
lemma cert249xPairs : goodPairs cert249xG cert249xPos cert249xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert249xBaseOk : ∀ x ∈ cert249xBase, faithful cert249xPos cert249xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert249xWOk : btAll (fun x => faithful cert249xPos cert249xNeg x ∧ x.1 < 2^256) cert249xW := buildWiresBT_faithful cert249xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert249xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert249xG = cert249xG) cert249xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert249xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 4 0,4),some (subcubeFast 2 0,4)]
def cert249xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert249xSliceList
lemma cert249xSlice0 : Slice cert249xR cert249xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert250xR) (qGoal := cert250xG) (by decide +kernel) cert250xBound
lemma cert249xSlice1 : Slice cert249xR cert249xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert251xR) (qGoal := cert251xG) (by decide +kernel) cert251xBound
lemma cert249xSlice2 : Slice cert249xR cert249xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert252xR) (qGoal := cert252xG) (by decide +kernel) cert252xBound
lemma cert249xSlice3 : Slice cert249xR cert249xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert116xR) (qGoal := cert116xG) (by decide +kernel) cert116xBound
lemma cert249xSlice4 : Slice cert249xR cert249xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert103xR) (qGoal := cert103xG) (by decide +kernel) cert103xBound
lemma cert249xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert249xR cert249xG p.1 p.2) cert249xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert249xR cert249xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert249xSlice0) (forall_cons (fun _ h => by cases h; exact cert249xSlice1) (forall_cons (fun _ h => by cases h; exact cert249xSlice2) (forall_cons (fun _ h => by cases h; exact cert249xSlice3) (forall_cons (fun _ h => by cases h; exact cert249xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert249xEmpty : BT (List (List Nat)) := BT.empty
lemma cert249xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert249xG (4 - 1) xs.toFinset) cert249xEmpty := trivial
def cert249xBlock4_0Specs : List PoolSpec := []
def cert249xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert249xW cert249xR cert249xSlices cert249xBlock4_0Specs
def cert249xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([7,0,1,2,4],[],[]),([19,0,1,3,4],[],[])]
lemma cert249xBlock4_0Ok : checkNodesBT cert249xW cert249xG cert249xMask cert249xBlock4_0Pools cert249xAutos cert249xEmpty 4 cert249xBlock4_0 = true := by decide +kernel
lemma cert249xBlock4_0Mem : ∀ ns ∈ cert249xBlock4_0, Impossible cert249xG 4 (nodeValsBT cert249xW ns).toFinset := checkNodesBT_mem (by decide) cert249xPairs cert249xWOk (buildPoolsBT_sound cert249xSlicesOk) cert249xAutosOk cert249xEmptyOk cert249xBlock4_0Ok
def cert249xBlock4_1Specs : List PoolSpec := []
def cert249xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert249xW cert249xR cert249xSlices cert249xBlock4_1Specs
def cert249xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([14,1,2,3,4],[],[])]
lemma cert249xBlock4_1Ok : checkNodesBT cert249xW cert249xG cert249xMask cert249xBlock4_1Pools cert249xAutos cert249xEmpty 4 cert249xBlock4_1 = true := by decide +kernel
lemma cert249xBlock4_1Mem : ∀ ns ∈ cert249xBlock4_1, Impossible cert249xG 4 (nodeValsBT cert249xW ns).toFinset := checkNodesBT_mem (by decide) cert249xPairs cert249xWOk (buildPoolsBT_sound cert249xSlicesOk) cert249xAutosOk cert249xEmptyOk cert249xBlock4_1Ok
def cert249xNodes4 : List NodeSpec := cert249xBlock4_0 ++ cert249xBlock4_1
def cert249xBucket4 : BT (List (List Nat)) := buildBucketsBT cert249xW cert249xNodes4
lemma cert249xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert249xG 4 xs.toFinset) cert249xBucket4 := buildBucketsBT_of_mem (forall_append cert249xBlock4_0Mem cert249xBlock4_1Mem)
def cert249xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert249xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert249xW cert249xR cert249xSlices cert249xBlock5_0Specs
def cert249xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0]),([0,1,2,11,3,4],[1],[0])]
lemma cert249xBlock5_0Ok : checkNodesBT cert249xW cert249xG cert249xMask cert249xBlock5_0Pools cert249xAutos cert249xBucket4 5 cert249xBlock5_0 = true := by decide +kernel
lemma cert249xBlock5_0Mem : ∀ ns ∈ cert249xBlock5_0, Impossible cert249xG 5 (nodeValsBT cert249xW ns).toFinset := checkNodesBT_mem (by decide) cert249xPairs cert249xWOk (buildPoolsBT_sound cert249xSlicesOk) cert249xAutosOk cert249xBucket4Ok cert249xBlock5_0Ok
def cert249xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert249xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert249xW cert249xR cert249xSlices cert249xBlock5_1Specs
def cert249xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[0],[0]),([0,1,2,3,16,4],[],[])]
lemma cert249xBlock5_1Ok : checkNodesBT cert249xW cert249xG cert249xMask cert249xBlock5_1Pools cert249xAutos cert249xBucket4 5 cert249xBlock5_1 = true := by decide +kernel
lemma cert249xBlock5_1Mem : ∀ ns ∈ cert249xBlock5_1, Impossible cert249xG 5 (nodeValsBT cert249xW ns).toFinset := checkNodesBT_mem (by decide) cert249xPairs cert249xWOk (buildPoolsBT_sound cert249xSlicesOk) cert249xAutosOk cert249xBucket4Ok cert249xBlock5_1Ok
def cert249xBlock5_2Specs : List PoolSpec := [(3,[])]
def cert249xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert249xW cert249xR cert249xSlices cert249xBlock5_2Specs
def cert249xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert249xBlock5_2Ok : checkNodesBT cert249xW cert249xG cert249xMask cert249xBlock5_2Pools cert249xAutos cert249xBucket4 5 cert249xBlock5_2 = true := by decide +kernel
lemma cert249xBlock5_2Mem : ∀ ns ∈ cert249xBlock5_2, Impossible cert249xG 5 (nodeValsBT cert249xW ns).toFinset := checkNodesBT_mem (by decide) cert249xPairs cert249xWOk (buildPoolsBT_sound cert249xSlicesOk) cert249xAutosOk cert249xBucket4Ok cert249xBlock5_2Ok
def cert249xBlock5_3Specs : List PoolSpec := [(2,[])]
def cert249xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert249xW cert249xR cert249xSlices cert249xBlock5_3Specs
def cert249xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert249xBlock5_3Ok : checkNodesBT cert249xW cert249xG cert249xMask cert249xBlock5_3Pools cert249xAutos cert249xBucket4 5 cert249xBlock5_3 = true := by decide +kernel
lemma cert249xBlock5_3Mem : ∀ ns ∈ cert249xBlock5_3, Impossible cert249xG 5 (nodeValsBT cert249xW ns).toFinset := checkNodesBT_mem (by decide) cert249xPairs cert249xWOk (buildPoolsBT_sound cert249xSlicesOk) cert249xAutosOk cert249xBucket4Ok cert249xBlock5_3Ok
def cert249xNodes5 : List NodeSpec := cert249xBlock5_0 ++ cert249xBlock5_1 ++ cert249xBlock5_2 ++ cert249xBlock5_3
def cert249xBucket5 : BT (List (List Nat)) := buildBucketsBT cert249xW cert249xNodes5
lemma cert249xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert249xG 5 xs.toFinset) cert249xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert249xBlock5_0Mem cert249xBlock5_1Mem) cert249xBlock5_2Mem) cert249xBlock5_3Mem)
def cert249xBlock6_0Specs : List PoolSpec := [(1,[]),(3,[]),(0,[]),(4,[]),(2,[])]
def cert249xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert249xW cert249xR cert249xSlices cert249xBlock6_0Specs
def cert249xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert249xBlock6_0Ok : checkNodesBT cert249xW cert249xG cert249xMask cert249xBlock6_0Pools cert249xAutos cert249xBucket5 6 cert249xBlock6_0 = true := by decide +kernel
lemma cert249xBlock6_0Mem : ∀ ns ∈ cert249xBlock6_0, Impossible cert249xG 6 (nodeValsBT cert249xW ns).toFinset := checkNodesBT_mem (by decide) cert249xPairs cert249xWOk (buildPoolsBT_sound cert249xSlicesOk) cert249xAutosOk cert249xBucket5Ok cert249xBlock6_0Ok
def cert249xNodes6 : List NodeSpec := cert249xBlock6_0
def cert249xBucket6 : BT (List (List Nat)) := buildBucketsBT cert249xW cert249xNodes6
lemma cert249xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert249xG 6 xs.toFinset) cert249xBucket6 := buildBucketsBT_of_mem cert249xBlock6_0Mem
lemma cert249xBound : Lower cert249xR cert249xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert249xBucket6Ok (by decide +kernel)
def cert254xR : List Nat := varsOf 78
def cert254xG : Nat := 0xffccffccffccffccc0c0c0c0c0c0c0c0ffccffccffccffccc0c0c0c0c0c0c0c0
def cert254xPos : List Nat := [6,6,14,14,66,66,76]
def cert254xNeg : List Nat := [2,4,10,12,2,64,12]
def cert254xMask : Nat := fullMask 7
def cert254xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert254xSteps : List (Nat × Nat × Nat) := []
def cert254xW : BT Decor := buildWiresBT 2 cert254xBase cert254xSteps
def cert254xAutoList : List (List (Nat × Nat)) := [[]]
def cert254xAutos : BT (List (Nat × Nat)) := btOfList 1 cert254xAutoList
lemma cert254xPairs : goodPairs cert254xG cert254xPos cert254xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert254xBaseOk : ∀ x ∈ cert254xBase, faithful cert254xPos cert254xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert254xWOk : btAll (fun x => faithful cert254xPos cert254xNeg x ∧ x.1 < 2^256) cert254xW := buildWiresBT_faithful cert254xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert254xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert254xG = cert254xG) cert254xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert254xSliceList : List (Option (Nat × Nat)) := []
def cert254xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert254xSliceList
lemma cert254xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert254xR cert254xG p.1 p.2) cert254xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert254xR cert254xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert254xEmpty : BT (List (List Nat)) := BT.empty
lemma cert254xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert254xG (3 - 1) xs.toFinset) cert254xEmpty := trivial
def cert254xBlock3_0Specs : List PoolSpec := []
def cert254xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert254xW cert254xR cert254xSlices cert254xBlock3_0Specs
def cert254xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert254xBlock3_0Ok : checkNodesBT cert254xW cert254xG cert254xMask cert254xBlock3_0Pools cert254xAutos cert254xEmpty 3 cert254xBlock3_0 = true := by decide +kernel
lemma cert254xBlock3_0Mem : ∀ ns ∈ cert254xBlock3_0, Impossible cert254xG 3 (nodeValsBT cert254xW ns).toFinset := checkNodesBT_mem (by decide) cert254xPairs cert254xWOk (buildPoolsBT_sound cert254xSlicesOk) cert254xAutosOk cert254xEmptyOk cert254xBlock3_0Ok
def cert254xNodes3 : List NodeSpec := cert254xBlock3_0
def cert254xBucket3 : BT (List (List Nat)) := buildBucketsBT cert254xW cert254xNodes3
lemma cert254xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert254xG 3 xs.toFinset) cert254xBucket3 := buildBucketsBT_of_mem cert254xBlock3_0Mem
lemma cert254xBound : Lower cert254xR cert254xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,64,72),(VAR 6,2,66)]) (by decide +kernel) cert254xBucket3Ok (by decide +kernel)
def cert253xR : List Nat := varsOf 126
def cert253xG : Nat := 0xffffffffffccffccffc0c0c0ffc0c0c0ffffffffffccffccffc0c0c0ffc0c0c0
def cert253xPos : List Nat := [6,6,14,14,22,22,24,24,26,26,28,28,38,38,56,56,66,66,72,72,76,82,96,96,100,100,112,112]
def cert253xNeg : List Nat := [2,4,10,12,18,20,8,16,10,18,12,20,34,36,40,48,2,64,8,64,12,18,32,64,36,68,48,80]
def cert253xMask : Nat := fullMask 28
def cert253xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x23333f,0x211315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3103c3f,0x3102c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1ccfcc,0x14454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc20cff0,0xc208ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xfc0f000,0x540f000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfff0000,0xa8a0000)]
def cert253xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert253xW : BT Decor := buildWiresBT 3 cert253xBase cert253xSteps
def cert253xAutoList : List (List (Nat × Nat)) := [[]]
def cert253xAutos : BT (List (Nat × Nat)) := btOfList 1 cert253xAutoList
lemma cert253xPairs : goodPairs cert253xG cert253xPos cert253xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert253xBaseOk : ∀ x ∈ cert253xBase, faithful cert253xPos cert253xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert253xWOk : btAll (fun x => faithful cert253xPos cert253xNeg x ∧ x.1 < 2^256) cert253xW := buildWiresBT_faithful cert253xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert253xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert253xG = cert253xG) cert253xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert253xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 8 16,4),some (subcubeFast 6 0,4),some (subcubeFast 2 4,4)]
def cert253xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert253xSliceList
lemma cert253xSlice0 : Slice cert253xR cert253xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert254xR) (qGoal := cert254xG) (by decide +kernel) cert254xBound
lemma cert253xSlice1 : Slice cert253xR cert253xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert250xR) (qGoal := cert250xG) (by decide +kernel) cert250xBound
lemma cert253xSlice2 : Slice cert253xR cert253xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert85xR) (qGoal := cert85xG) (by decide +kernel) cert85xBound
lemma cert253xSlice3 : Slice cert253xR cert253xG (subcubeFast 2 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert85xR) (qGoal := cert85xG) (by decide +kernel) cert85xBound
lemma cert253xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert253xR cert253xG p.1 p.2) cert253xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert253xR cert253xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert253xSlice0) (forall_cons (fun _ h => by cases h; exact cert253xSlice1) (forall_cons (fun _ h => by cases h; exact cert253xSlice2) (forall_cons (fun _ h => by cases h; exact cert253xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert253xEmpty : BT (List (List Nat)) := BT.empty
lemma cert253xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert253xG (5 - 1) xs.toFinset) cert253xEmpty := trivial
def cert253xBlock5_0Specs : List PoolSpec := []
def cert253xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert253xW cert253xR cert253xSlices cert253xBlock5_0Specs
def cert253xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert253xBlock5_0Ok : checkNodesBT cert253xW cert253xG cert253xMask cert253xBlock5_0Pools cert253xAutos cert253xEmpty 5 cert253xBlock5_0 = true := by decide +kernel
lemma cert253xBlock5_0Mem : ∀ ns ∈ cert253xBlock5_0, Impossible cert253xG 5 (nodeValsBT cert253xW ns).toFinset := checkNodesBT_mem (by decide) cert253xPairs cert253xWOk (buildPoolsBT_sound cert253xSlicesOk) cert253xAutosOk cert253xEmptyOk cert253xBlock5_0Ok
def cert253xNodes5 : List NodeSpec := cert253xBlock5_0
def cert253xBucket5 : BT (List (List Nat)) := buildBucketsBT cert253xW cert253xNodes5
lemma cert253xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert253xG 5 xs.toFinset) cert253xBucket5 := buildBucketsBT_of_mem cert253xBlock5_0Mem
def cert253xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert253xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert253xW cert253xR cert253xSlices cert253xBlock6_0Specs
def cert253xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert253xBlock6_0Ok : checkNodesBT cert253xW cert253xG cert253xMask cert253xBlock6_0Pools cert253xAutos cert253xBucket5 6 cert253xBlock6_0 = true := by decide +kernel
lemma cert253xBlock6_0Mem : ∀ ns ∈ cert253xBlock6_0, Impossible cert253xG 6 (nodeValsBT cert253xW ns).toFinset := checkNodesBT_mem (by decide) cert253xPairs cert253xWOk (buildPoolsBT_sound cert253xSlicesOk) cert253xAutosOk cert253xBucket5Ok cert253xBlock6_0Ok
def cert253xNodes6 : List NodeSpec := cert253xBlock6_0
def cert253xBucket6 : BT (List (List Nat)) := buildBucketsBT cert253xW cert253xNodes6
lemma cert253xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert253xG 6 xs.toFinset) cert253xBucket6 := buildBucketsBT_of_mem cert253xBlock6_0Mem
lemma cert253xBound : Lower cert253xR cert253xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert253xBucket6Ok (by decide +kernel)
def cert256xR : List Nat := varsOf 150
def cert256xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cert256xPos : List Nat := [6,6,22,22,132,132,146]
def cert256xNeg : List Nat := [2,4,18,20,4,128,18]
def cert256xMask : Nat := fullMask 7
def cert256xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert256xSteps : List (Nat × Nat × Nat) := []
def cert256xW : BT Decor := buildWiresBT 2 cert256xBase cert256xSteps
def cert256xAutoList : List (List (Nat × Nat)) := [[]]
def cert256xAutos : BT (List (Nat × Nat)) := btOfList 1 cert256xAutoList
lemma cert256xPairs : goodPairs cert256xG cert256xPos cert256xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert256xBaseOk : ∀ x ∈ cert256xBase, faithful cert256xPos cert256xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert256xWOk : btAll (fun x => faithful cert256xPos cert256xNeg x ∧ x.1 < 2^256) cert256xW := buildWiresBT_faithful cert256xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert256xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert256xG = cert256xG) cert256xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert256xSliceList : List (Option (Nat × Nat)) := []
def cert256xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert256xSliceList
lemma cert256xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert256xR cert256xG p.1 p.2) cert256xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert256xR cert256xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert256xEmpty : BT (List (List Nat)) := BT.empty
lemma cert256xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert256xG (3 - 1) xs.toFinset) cert256xEmpty := trivial
def cert256xBlock3_0Specs : List PoolSpec := []
def cert256xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert256xW cert256xR cert256xSlices cert256xBlock3_0Specs
def cert256xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert256xBlock3_0Ok : checkNodesBT cert256xW cert256xG cert256xMask cert256xBlock3_0Pools cert256xAutos cert256xEmpty 3 cert256xBlock3_0 = true := by decide +kernel
lemma cert256xBlock3_0Mem : ∀ ns ∈ cert256xBlock3_0, Impossible cert256xG 3 (nodeValsBT cert256xW ns).toFinset := checkNodesBT_mem (by decide) cert256xPairs cert256xWOk (buildPoolsBT_sound cert256xSlicesOk) cert256xAutosOk cert256xEmptyOk cert256xBlock3_0Ok
def cert256xNodes3 : List NodeSpec := cert256xBlock3_0
def cert256xBucket3 : BT (List (List Nat)) := buildBucketsBT cert256xW cert256xNodes3
lemma cert256xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert256xG 3 xs.toFinset) cert256xBucket3 := buildBucketsBT_of_mem cert256xBlock3_0Mem
lemma cert256xBound : Lower cert256xR cert256xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,128,144),(VAR 7,4,132)]) (by decide +kernel) cert256xBucket3Ok (by decide +kernel)
def cert255xR : List Nat := varsOf 190
def cert255xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def cert255xPos : List Nat := [6,6,14,14,22,22,24,24,26,26,28,28,38,38,56,56,132,132,140,144,146,160,160,162,162,168,168]
def cert255xNeg : List Nat := [2,4,10,12,18,20,8,16,10,18,12,20,34,36,40,48,4,128,12,128,18,32,128,34,130,40,136]
def cert255xMask : Nat := fullMask 27
def cert255xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x190333f,0x1901315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73c3f,0x52c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x604cfcc,0x604454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x18cff0,0x108ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert255xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert255xW : BT Decor := buildWiresBT 3 cert255xBase cert255xSteps
def cert255xAutoList : List (List (Nat × Nat)) := [[]]
def cert255xAutos : BT (List (Nat × Nat)) := btOfList 1 cert255xAutoList
lemma cert255xPairs : goodPairs cert255xG cert255xPos cert255xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert255xBaseOk : ∀ x ∈ cert255xBase, faithful cert255xPos cert255xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert255xWOk : btAll (fun x => faithful cert255xPos cert255xNeg x ∧ x.1 < 2^256) cert255xW := buildWiresBT_faithful cert255xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert255xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert255xG = cert255xG) cert255xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert255xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 40 0,4),some (subcubeFast 16 8,4),some (subcubeFast 6 0,4),some (subcubeFast 4 2,4)]
def cert255xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert255xSliceList
lemma cert255xSlice0 : Slice cert255xR cert255xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert256xR) (qGoal := cert256xG) (by decide +kernel) cert256xBound
lemma cert255xSlice1 : Slice cert255xR cert255xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert251xR) (qGoal := cert251xG) (by decide +kernel) cert251xBound
lemma cert255xSlice2 : Slice cert255xR cert255xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert95xR) (qGoal := cert95xG) (by decide +kernel) cert95xBound
lemma cert255xSlice3 : Slice cert255xR cert255xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert95xR) (qGoal := cert95xG) (by decide +kernel) cert95xBound
lemma cert255xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert255xR cert255xG p.1 p.2) cert255xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert255xR cert255xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert255xSlice0) (forall_cons (fun _ h => by cases h; exact cert255xSlice1) (forall_cons (fun _ h => by cases h; exact cert255xSlice2) (forall_cons (fun _ h => by cases h; exact cert255xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert255xEmpty : BT (List (List Nat)) := BT.empty
lemma cert255xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert255xG (5 - 1) xs.toFinset) cert255xEmpty := trivial
def cert255xBlock5_0Specs : List PoolSpec := []
def cert255xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert255xW cert255xR cert255xSlices cert255xBlock5_0Specs
def cert255xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert255xBlock5_0Ok : checkNodesBT cert255xW cert255xG cert255xMask cert255xBlock5_0Pools cert255xAutos cert255xEmpty 5 cert255xBlock5_0 = true := by decide +kernel
lemma cert255xBlock5_0Mem : ∀ ns ∈ cert255xBlock5_0, Impossible cert255xG 5 (nodeValsBT cert255xW ns).toFinset := checkNodesBT_mem (by decide) cert255xPairs cert255xWOk (buildPoolsBT_sound cert255xSlicesOk) cert255xAutosOk cert255xEmptyOk cert255xBlock5_0Ok
def cert255xNodes5 : List NodeSpec := cert255xBlock5_0
def cert255xBucket5 : BT (List (List Nat)) := buildBucketsBT cert255xW cert255xNodes5
lemma cert255xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert255xG 5 xs.toFinset) cert255xBucket5 := buildBucketsBT_of_mem cert255xBlock5_0Mem
def cert255xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert255xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert255xW cert255xR cert255xSlices cert255xBlock6_0Specs
def cert255xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert255xBlock6_0Ok : checkNodesBT cert255xW cert255xG cert255xMask cert255xBlock6_0Pools cert255xAutos cert255xBucket5 6 cert255xBlock6_0 = true := by decide +kernel
lemma cert255xBlock6_0Mem : ∀ ns ∈ cert255xBlock6_0, Impossible cert255xG 6 (nodeValsBT cert255xW ns).toFinset := checkNodesBT_mem (by decide) cert255xPairs cert255xWOk (buildPoolsBT_sound cert255xSlicesOk) cert255xAutosOk cert255xBucket5Ok cert255xBlock6_0Ok
def cert255xNodes6 : List NodeSpec := cert255xBlock6_0
def cert255xBucket6 : BT (List (List Nat)) := buildBucketsBT cert255xW cert255xNodes6
lemma cert255xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert255xG 6 xs.toFinset) cert255xBucket6 := buildBucketsBT_of_mem cert255xBlock6_0Mem
lemma cert255xBound : Lower cert255xR cert255xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,128,160),(VAR 7,4,132)]) (by decide +kernel) cert255xBucket6Ok (by decide +kernel)
def cert257xR : List Nat := varsOf 222
def cert257xG : Nat := 0xfffffffcfffffffcfffff0f0fffff0f0ffccffccffccffccffc0c0c0ffc0c0c0
def cert257xPos : List Nat := [6,6,6,6,6,6,14,14,22,22,24,24,26,26,28,28,66,66,66,66,72,72,72,76,82,132,132,132,140,144,144,146,194,194,196,196,200,208]
def cert257xNeg : List Nat := [2,4,10,12,18,20,10,12,18,20,8,16,10,18,12,20,2,18,64,130,8,12,64,12,18,4,12,128,12,18,128,18,130,192,68,192,192,192]
def cert257xMask : Nat := fullMask 38
def cert257xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3810f33ff,0x1a10b3155),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc1e80c3ff,0x416a0c2aa),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1010f0fcc0,0x14b054cc),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def cert257xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def cert257xW : BT Decor := buildWiresBT 5 cert257xBase cert257xSteps
def cert257xAutoList : List (List (Nat × Nat)) := [[]]
def cert257xAutos : BT (List (Nat × Nat)) := btOfList 1 cert257xAutoList
lemma cert257xPairs : goodPairs cert257xG cert257xPos cert257xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert257xBaseOk : ∀ x ∈ cert257xBase, faithful cert257xPos cert257xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert257xWOk : btAll (fun x => faithful cert257xPos cert257xNeg x ∧ x.1 < 2^256) cert257xW := buildWiresBT_faithful cert257xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert257xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert257xG = cert257xG) cert257xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert257xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 144 0,4),some (subcubeFast 132 0,4),some (subcubeFast 72 0,4),some (subcubeFast 66 0,4),some (subcubeFast 24 0,4),some (subcubeFast 6 0,4)]
def cert257xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert257xSliceList
lemma cert257xSlice0 : Slice cert257xR cert257xG (subcubeFast 144 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert254xR) (qGoal := cert254xG) (by decide +kernel) cert254xBound
lemma cert257xSlice1 : Slice cert257xR cert257xG (subcubeFast 132 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert110xR) (qGoal := cert110xG) (by decide +kernel) cert110xBound
lemma cert257xSlice2 : Slice cert257xR cert257xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert256xR) (qGoal := cert256xG) (by decide +kernel) cert256xBound
lemma cert257xSlice3 : Slice cert257xR cert257xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert101xR) (qGoal := cert101xG) (by decide +kernel) cert101xBound
lemma cert257xSlice4 : Slice cert257xR cert257xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert252xR) (qGoal := cert252xG) (by decide +kernel) cert252xBound
lemma cert257xSlice5 : Slice cert257xR cert257xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert96xR) (qGoal := cert96xG) (by decide +kernel) cert96xBound
lemma cert257xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert257xR cert257xG p.1 p.2) cert257xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert257xR cert257xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert257xSlice0) (forall_cons (fun _ h => by cases h; exact cert257xSlice1) (forall_cons (fun _ h => by cases h; exact cert257xSlice2) (forall_cons (fun _ h => by cases h; exact cert257xSlice3) (forall_cons (fun _ h => by cases h; exact cert257xSlice4) (forall_cons (fun _ h => by cases h; exact cert257xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert257xEmpty : BT (List (List Nat)) := BT.empty
lemma cert257xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert257xG (5 - 1) xs.toFinset) cert257xEmpty := trivial
def cert257xBlock5_0Specs : List PoolSpec := []
def cert257xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert257xW cert257xR cert257xSlices cert257xBlock5_0Specs
def cert257xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma cert257xBlock5_0Ok : checkNodesBT cert257xW cert257xG cert257xMask cert257xBlock5_0Pools cert257xAutos cert257xEmpty 5 cert257xBlock5_0 = true := by decide +kernel
lemma cert257xBlock5_0Mem : ∀ ns ∈ cert257xBlock5_0, Impossible cert257xG 5 (nodeValsBT cert257xW ns).toFinset := checkNodesBT_mem (by decide) cert257xPairs cert257xWOk (buildPoolsBT_sound cert257xSlicesOk) cert257xAutosOk cert257xEmptyOk cert257xBlock5_0Ok
def cert257xBlock5_1Specs : List PoolSpec := []
def cert257xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert257xW cert257xR cert257xSlices cert257xBlock5_1Specs
def cert257xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma cert257xBlock5_1Ok : checkNodesBT cert257xW cert257xG cert257xMask cert257xBlock5_1Pools cert257xAutos cert257xEmpty 5 cert257xBlock5_1 = true := by decide +kernel
lemma cert257xBlock5_1Mem : ∀ ns ∈ cert257xBlock5_1, Impossible cert257xG 5 (nodeValsBT cert257xW ns).toFinset := checkNodesBT_mem (by decide) cert257xPairs cert257xWOk (buildPoolsBT_sound cert257xSlicesOk) cert257xAutosOk cert257xEmptyOk cert257xBlock5_1Ok
def cert257xNodes5 : List NodeSpec := cert257xBlock5_0 ++ cert257xBlock5_1
def cert257xBucket5 : BT (List (List Nat)) := buildBucketsBT cert257xW cert257xNodes5
lemma cert257xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert257xG 5 xs.toFinset) cert257xBucket5 := buildBucketsBT_of_mem (forall_append cert257xBlock5_0Mem cert257xBlock5_1Mem)
def cert257xBlock6_0Specs : List PoolSpec := [(2,[])]
def cert257xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert257xW cert257xR cert257xSlices cert257xBlock6_0Specs
def cert257xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma cert257xBlock6_0Ok : checkNodesBT cert257xW cert257xG cert257xMask cert257xBlock6_0Pools cert257xAutos cert257xBucket5 6 cert257xBlock6_0 = true := by decide +kernel
lemma cert257xBlock6_0Mem : ∀ ns ∈ cert257xBlock6_0, Impossible cert257xG 6 (nodeValsBT cert257xW ns).toFinset := checkNodesBT_mem (by decide) cert257xPairs cert257xWOk (buildPoolsBT_sound cert257xSlicesOk) cert257xAutosOk cert257xBucket5Ok cert257xBlock6_0Ok
def cert257xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def cert257xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert257xW cert257xR cert257xSlices cert257xBlock6_1Specs
def cert257xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma cert257xBlock6_1Ok : checkNodesBT cert257xW cert257xG cert257xMask cert257xBlock6_1Pools cert257xAutos cert257xBucket5 6 cert257xBlock6_1 = true := by decide +kernel
lemma cert257xBlock6_1Mem : ∀ ns ∈ cert257xBlock6_1, Impossible cert257xG 6 (nodeValsBT cert257xW ns).toFinset := checkNodesBT_mem (by decide) cert257xPairs cert257xWOk (buildPoolsBT_sound cert257xSlicesOk) cert257xAutosOk cert257xBucket5Ok cert257xBlock6_1Ok
def cert257xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert257xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert257xW cert257xR cert257xSlices cert257xBlock6_2Specs
def cert257xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma cert257xBlock6_2Ok : checkNodesBT cert257xW cert257xG cert257xMask cert257xBlock6_2Pools cert257xAutos cert257xBucket5 6 cert257xBlock6_2 = true := by decide +kernel
lemma cert257xBlock6_2Mem : ∀ ns ∈ cert257xBlock6_2, Impossible cert257xG 6 (nodeValsBT cert257xW ns).toFinset := checkNodesBT_mem (by decide) cert257xPairs cert257xWOk (buildPoolsBT_sound cert257xSlicesOk) cert257xAutosOk cert257xBucket5Ok cert257xBlock6_2Ok
def cert257xNodes6 : List NodeSpec := cert257xBlock6_0 ++ cert257xBlock6_1 ++ cert257xBlock6_2
def cert257xBucket6 : BT (List (List Nat)) := buildBucketsBT cert257xW cert257xNodes6
lemma cert257xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert257xG 6 xs.toFinset) cert257xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert257xBlock6_0Mem cert257xBlock6_1Mem) cert257xBlock6_2Mem)
def cert257xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def cert257xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert257xW cert257xR cert257xSlices cert257xBlock7_0Specs
def cert257xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert257xBlock7_0Ok : checkNodesBT cert257xW cert257xG cert257xMask cert257xBlock7_0Pools cert257xAutos cert257xBucket6 7 cert257xBlock7_0 = true := by decide +kernel
lemma cert257xBlock7_0Mem : ∀ ns ∈ cert257xBlock7_0, Impossible cert257xG 7 (nodeValsBT cert257xW ns).toFinset := checkNodesBT_mem (by decide) cert257xPairs cert257xWOk (buildPoolsBT_sound cert257xSlicesOk) cert257xAutosOk cert257xBucket6Ok cert257xBlock7_0Ok
def cert257xNodes7 : List NodeSpec := cert257xBlock7_0
def cert257xBucket7 : BT (List (List Nat)) := buildBucketsBT cert257xW cert257xNodes7
lemma cert257xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert257xG 7 xs.toFinset) cert257xBucket7 := buildBucketsBT_of_mem cert257xBlock7_0Mem
lemma cert257xBound : Lower cert257xR cert257xG 8 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert257xBucket7Ok (by decide +kernel)
def cert258xR := varsOf 252
def cert258xG : Nat := 0xfffffffffffffffffffffffffffff0f0fffffffffffffffffff0f0f0fff0f0f0
lemma cert258xBound : Lower cert258xR cert258xG 6 := lift_of (z := 68) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 6,0,64)]) (by decide +kernel) cert95xBound
def cert259xR := varsOf 250
def cert259xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffccffccffccccccffcccccc
lemma cert259xBound : Lower cert259xR cert259xG 6 := lift_of (z := 130) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 7,0,128)]) (by decide +kernel) cert85xBound
def cert260xR := varsOf 246
def cert260xG : Nat := 0xfffffffffffffffffffffffffffff0f0ffffffffffffffffffffc0c0ffffc0c0
lemma cert260xBound : Lower cert260xR cert260xG 6 := lift_of (z := 80) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 6,0,64)]) (by decide +kernel) cert251xBound
def cert261xR := varsOf 238
def cert261xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffccffccffc0ffc0ffc0ffc0
lemma cert261xBound : Lower cert261xR cert261xG 6 := lift_of (z := 136) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 7,0,128)]) (by decide +kernel) cert250xBound
def cert248xR : List Nat := varsOf 254
def cert248xG : Nat := 0xfffffffffffffffcfffffffffffff0f0ffffffffffccffccffc0c0c0ffc0c0c0
lemma cert248xBound : Lower cert248xR cert248xG 11 := carry_of (swaps := []) (roots2 := SevenTheta.cert0xR) (T2 := SevenTheta.cert0xG) (by decide +kernel) SevenTheta.cert0xBound
def cert247xR := varsOf 255
def cert247xG : Nat := 0xfffffffffffffffcfffffffffffff0f0ffffffffffccffccffeaeaeaffc0c0c0
lemma cert247xBound : Lower cert247xR cert247xG 12 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,32,33)]) (by decide +kernel) cert248xBound
namespace Graph18
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 6) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,6]⟩,⟨.or,[8,7]⟩,⟨.and,[5,9]⟩,⟨.or,[1,7]⟩,⟨.and,[2,11]⟩,⟨.or,[1,3]⟩,⟨.and,[6,13]⟩,⟨.or,[3,7]⟩,⟨.and,[4,15]⟩,⟨.or,[10,12]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩

theorem upperSize : upperCircuit.size = 12 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert247xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    12 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert247xG ≠ 0 := by decide
  have hlt : cert247xG < 2^256 := by decide
  have hbit : cert247xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert247xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert247xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 12 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph18
end Frontier
