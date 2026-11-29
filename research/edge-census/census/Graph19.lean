import Theta233Lower
import Graph18
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert265xR : List Nat := varsOf 86
def cert265xG : Nat := 0xffffccccffffccccc0c0c0c0c0c0c0c0ffffccccffffccccc0c0c0c0c0c0c0c0
def cert265xPos : List Nat := [6,6,22,22,66,66,84]
def cert265xNeg : List Nat := [2,4,18,20,2,64,20]
def cert265xMask : Nat := fullMask 7
def cert265xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert265xSteps : List (Nat × Nat × Nat) := []
def cert265xW : BT Decor := buildWiresBT 2 cert265xBase cert265xSteps
def cert265xAutoList : List (List (Nat × Nat)) := [[]]
def cert265xAutos : BT (List (Nat × Nat)) := btOfList 1 cert265xAutoList
lemma cert265xPairs : goodPairs cert265xG cert265xPos cert265xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert265xBaseOk : ∀ x ∈ cert265xBase, faithful cert265xPos cert265xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert265xWOk : btAll (fun x => faithful cert265xPos cert265xNeg x ∧ x.1 < 2^256) cert265xW := buildWiresBT_faithful cert265xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert265xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert265xG = cert265xG) cert265xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert265xSliceList : List (Option (Nat × Nat)) := []
def cert265xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert265xSliceList
lemma cert265xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert265xR cert265xG p.1 p.2) cert265xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert265xR cert265xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert265xEmpty : BT (List (List Nat)) := BT.empty
lemma cert265xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert265xG (3 - 1) xs.toFinset) cert265xEmpty := trivial
def cert265xBlock3_0Specs : List PoolSpec := []
def cert265xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert265xW cert265xR cert265xSlices cert265xBlock3_0Specs
def cert265xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert265xBlock3_0Ok : checkNodesBT cert265xW cert265xG cert265xMask cert265xBlock3_0Pools cert265xAutos cert265xEmpty 3 cert265xBlock3_0 = true := by decide +kernel
lemma cert265xBlock3_0Mem : ∀ ns ∈ cert265xBlock3_0, Impossible cert265xG 3 (nodeValsBT cert265xW ns).toFinset := checkNodesBT_mem (by decide) cert265xPairs cert265xWOk (buildPoolsBT_sound cert265xSlicesOk) cert265xAutosOk cert265xEmptyOk cert265xBlock3_0Ok
def cert265xNodes3 : List NodeSpec := cert265xBlock3_0
def cert265xBucket3 : BT (List (List Nat)) := buildBucketsBT cert265xW cert265xNodes3
lemma cert265xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert265xG 3 xs.toFinset) cert265xBucket3 := buildBucketsBT_of_mem cert265xBlock3_0Mem
lemma cert265xBound : Lower cert265xR cert265xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,64,80),(VAR 6,2,66)]) (by decide +kernel) cert265xBucket3Ok (by decide +kernel)
def cert266xR : List Nat := varsOf 210
def cert266xG : Nat := 0xffffccccffffccccffff0000ffff0000ffffccccffffcccc0000000000000000
def cert266xPos : List Nat := [66,66,80,80,144,146,146,194]
def cert266xNeg : List Nat := [2,64,16,64,16,18,130,130]
def cert266xMask : Nat := fullMask 8
def cert266xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xe3,0xe1),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert266xSteps : List (Nat × Nat × Nat) := []
def cert266xW : BT Decor := buildWiresBT 2 cert266xBase cert266xSteps
def cert266xAutoList : List (List (Nat × Nat)) := [[]]
def cert266xAutos : BT (List (Nat × Nat)) := btOfList 1 cert266xAutoList
lemma cert266xPairs : goodPairs cert266xG cert266xPos cert266xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert266xBaseOk : ∀ x ∈ cert266xBase, faithful cert266xPos cert266xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert266xWOk : btAll (fun x => faithful cert266xPos cert266xNeg x ∧ x.1 < 2^256) cert266xW := buildWiresBT_faithful cert266xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert266xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert266xG = cert266xG) cert266xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert266xSliceList : List (Option (Nat × Nat)) := []
def cert266xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert266xSliceList
lemma cert266xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert266xR cert266xG p.1 p.2) cert266xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert266xR cert266xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert266xEmpty : BT (List (List Nat)) := BT.empty
lemma cert266xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert266xG (3 - 1) xs.toFinset) cert266xEmpty := trivial
def cert266xBlock3_0Specs : List PoolSpec := []
def cert266xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert266xW cert266xR cert266xSlices cert266xBlock3_0Specs
def cert266xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert266xBlock3_0Ok : checkNodesBT cert266xW cert266xG cert266xMask cert266xBlock3_0Pools cert266xAutos cert266xEmpty 3 cert266xBlock3_0 = true := by decide +kernel
lemma cert266xBlock3_0Mem : ∀ ns ∈ cert266xBlock3_0, Impossible cert266xG 3 (nodeValsBT cert266xW ns).toFinset := checkNodesBT_mem (by decide) cert266xPairs cert266xWOk (buildPoolsBT_sound cert266xSlicesOk) cert266xAutosOk cert266xEmptyOk cert266xBlock3_0Ok
def cert266xNodes3 : List NodeSpec := cert266xBlock3_0
def cert266xBucket3 : BT (List (List Nat)) := buildBucketsBT cert266xW cert266xNodes3
lemma cert266xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert266xG 3 xs.toFinset) cert266xBucket3 := buildBucketsBT_of_mem cert266xBlock3_0Mem
lemma cert266xBound : Lower cert266xR cert266xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 4,64,80),(VAR 6,2,66),(VAR 7,16,144)]) (by decide +kernel) cert266xBucket3Ok (by decide +kernel)
def cert267xR : List Nat := varsOf 212
def cert267xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff00000000000000000000
def cert267xPos : List Nat := [80,80,84,84,132,144,144,196]
def cert267xNeg : List Nat := [16,64,20,68,4,16,128,68]
def cert267xMask : Nat := fullMask 8
def cert267xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c,0x9c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def cert267xSteps : List (Nat × Nat × Nat) := []
def cert267xW : BT Decor := buildWiresBT 2 cert267xBase cert267xSteps
def cert267xAutoList : List (List (Nat × Nat)) := [[]]
def cert267xAutos : BT (List (Nat × Nat)) := btOfList 1 cert267xAutoList
lemma cert267xPairs : goodPairs cert267xG cert267xPos cert267xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert267xBaseOk : ∀ x ∈ cert267xBase, faithful cert267xPos cert267xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert267xWOk : btAll (fun x => faithful cert267xPos cert267xNeg x ∧ x.1 < 2^256) cert267xW := buildWiresBT_faithful cert267xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert267xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert267xG = cert267xG) cert267xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert267xSliceList : List (Option (Nat × Nat)) := []
def cert267xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert267xSliceList
lemma cert267xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert267xR cert267xG p.1 p.2) cert267xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert267xR cert267xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert267xEmpty : BT (List (List Nat)) := BT.empty
lemma cert267xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert267xG (3 - 1) xs.toFinset) cert267xEmpty := trivial
def cert267xBlock3_0Specs : List PoolSpec := []
def cert267xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert267xW cert267xR cert267xSlices cert267xBlock3_0Specs
def cert267xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert267xBlock3_0Ok : checkNodesBT cert267xW cert267xG cert267xMask cert267xBlock3_0Pools cert267xAutos cert267xEmpty 3 cert267xBlock3_0 = true := by decide +kernel
lemma cert267xBlock3_0Mem : ∀ ns ∈ cert267xBlock3_0, Impossible cert267xG 3 (nodeValsBT cert267xW ns).toFinset := checkNodesBT_mem (by decide) cert267xPairs cert267xWOk (buildPoolsBT_sound cert267xSlicesOk) cert267xAutosOk cert267xEmptyOk cert267xBlock3_0Ok
def cert267xNodes3 : List NodeSpec := cert267xBlock3_0
def cert267xBucket3 : BT (List (List Nat)) := buildBucketsBT cert267xW cert267xNodes3
lemma cert267xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert267xG 3 xs.toFinset) cert267xBucket3 := buildBucketsBT_of_mem cert267xBlock3_0Mem
lemma cert267xBound : Lower cert267xR cert267xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 4,64,80),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert267xBucket3Ok (by decide +kernel)
def cert264xR : List Nat := varsOf 214
def cert264xG : Nat := 0xfffffcfcfffffcfcfffff0f0fffff0f0ffffccccffffccccc0c0c0c0c0c0c0c0
def cert264xPos : List Nat := [6,6,6,6,6,6,22,22,66,66,66,66,66,70,80,80,80,84,84,132,132,132,144,144,144,146,146,194,194,196,196]
def cert264xNeg : List Nat := [2,4,18,20,68,130,18,20,2,18,64,68,130,68,16,20,64,20,68,4,20,128,16,18,128,18,130,130,192,68,192]
def cert264xMask : Nat := fullMask 31
def cert264xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1e003fff,0xe801365),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x603e20ff,0x201ea89a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7c7c0c0,0x2d2c2cc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7807ff00,0x70052c10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff80000,0x5d201020)]
def cert264xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(3,1,9),(1,1,2),(2,11,4),(1,1,3),(3,0,13),(1,1,4),(1,2,3),(1,2,4),(1,3,4),(3,2,18)]
def cert264xW : BT Decor := buildWiresBT 5 cert264xBase cert264xSteps
def cert264xAutoList : List (List (Nat × Nat)) := [[]]
def cert264xAutos : BT (List (Nat × Nat)) := btOfList 1 cert264xAutoList
lemma cert264xPairs : goodPairs cert264xG cert264xPos cert264xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert264xBaseOk : ∀ x ∈ cert264xBase, faithful cert264xPos cert264xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert264xWOk : btAll (fun x => faithful cert264xPos cert264xNeg x ∧ x.1 < 2^256) cert264xW := buildWiresBT_faithful cert264xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert264xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert264xG = cert264xG) cert264xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert264xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 16 0,4),some (subcubeFast 4 0,4),some (subcubeFast 2 0,4)]
def cert264xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert264xSliceList
lemma cert264xSlice0 : Slice cert264xR cert264xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert265xR) (qGoal := cert265xG) (by decide +kernel) cert265xBound
lemma cert264xSlice1 : Slice cert264xR cert264xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert256xR) (qGoal := cert256xG) (by decide +kernel) cert256xBound
lemma cert264xSlice2 : Slice cert264xR cert264xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert252xR) (qGoal := cert252xG) (by decide +kernel) cert252xBound
lemma cert264xSlice3 : Slice cert264xR cert264xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert266xR) (qGoal := cert266xG) (by decide +kernel) cert266xBound
lemma cert264xSlice4 : Slice cert264xR cert264xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert267xR) (qGoal := cert267xG) (by decide +kernel) cert267xBound
lemma cert264xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert264xR cert264xG p.1 p.2) cert264xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert264xR cert264xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert264xSlice0) (forall_cons (fun _ h => by cases h; exact cert264xSlice1) (forall_cons (fun _ h => by cases h; exact cert264xSlice2) (forall_cons (fun _ h => by cases h; exact cert264xSlice3) (forall_cons (fun _ h => by cases h; exact cert264xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert264xEmpty : BT (List (List Nat)) := BT.empty
lemma cert264xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert264xG (4 - 1) xs.toFinset) cert264xEmpty := trivial
def cert264xBlock4_0Specs : List PoolSpec := []
def cert264xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert264xW cert264xR cert264xSlices cert264xBlock4_0Specs
def cert264xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([7,0,1,2,4],[],[]),([19,0,1,3,4],[],[])]
lemma cert264xBlock4_0Ok : checkNodesBT cert264xW cert264xG cert264xMask cert264xBlock4_0Pools cert264xAutos cert264xEmpty 4 cert264xBlock4_0 = true := by decide +kernel
lemma cert264xBlock4_0Mem : ∀ ns ∈ cert264xBlock4_0, Impossible cert264xG 4 (nodeValsBT cert264xW ns).toFinset := checkNodesBT_mem (by decide) cert264xPairs cert264xWOk (buildPoolsBT_sound cert264xSlicesOk) cert264xAutosOk cert264xEmptyOk cert264xBlock4_0Ok
def cert264xBlock4_1Specs : List PoolSpec := []
def cert264xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert264xW cert264xR cert264xSlices cert264xBlock4_1Specs
def cert264xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([14,1,2,3,4],[],[])]
lemma cert264xBlock4_1Ok : checkNodesBT cert264xW cert264xG cert264xMask cert264xBlock4_1Pools cert264xAutos cert264xEmpty 4 cert264xBlock4_1 = true := by decide +kernel
lemma cert264xBlock4_1Mem : ∀ ns ∈ cert264xBlock4_1, Impossible cert264xG 4 (nodeValsBT cert264xW ns).toFinset := checkNodesBT_mem (by decide) cert264xPairs cert264xWOk (buildPoolsBT_sound cert264xSlicesOk) cert264xAutosOk cert264xEmptyOk cert264xBlock4_1Ok
def cert264xNodes4 : List NodeSpec := cert264xBlock4_0 ++ cert264xBlock4_1
def cert264xBucket4 : BT (List (List Nat)) := buildBucketsBT cert264xW cert264xNodes4
lemma cert264xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert264xG 4 xs.toFinset) cert264xBucket4 := buildBucketsBT_of_mem (forall_append cert264xBlock4_0Mem cert264xBlock4_1Mem)
def cert264xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert264xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert264xW cert264xR cert264xSlices cert264xBlock5_0Specs
def cert264xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0]),([0,1,2,11,3,4],[1],[0])]
lemma cert264xBlock5_0Ok : checkNodesBT cert264xW cert264xG cert264xMask cert264xBlock5_0Pools cert264xAutos cert264xBucket4 5 cert264xBlock5_0 = true := by decide +kernel
lemma cert264xBlock5_0Mem : ∀ ns ∈ cert264xBlock5_0, Impossible cert264xG 5 (nodeValsBT cert264xW ns).toFinset := checkNodesBT_mem (by decide) cert264xPairs cert264xWOk (buildPoolsBT_sound cert264xSlicesOk) cert264xAutosOk cert264xBucket4Ok cert264xBlock5_0Ok
def cert264xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert264xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert264xW cert264xR cert264xSlices cert264xBlock5_1Specs
def cert264xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[0],[0]),([0,1,2,3,16,4],[],[])]
lemma cert264xBlock5_1Ok : checkNodesBT cert264xW cert264xG cert264xMask cert264xBlock5_1Pools cert264xAutos cert264xBucket4 5 cert264xBlock5_1 = true := by decide +kernel
lemma cert264xBlock5_1Mem : ∀ ns ∈ cert264xBlock5_1, Impossible cert264xG 5 (nodeValsBT cert264xW ns).toFinset := checkNodesBT_mem (by decide) cert264xPairs cert264xWOk (buildPoolsBT_sound cert264xSlicesOk) cert264xAutosOk cert264xBucket4Ok cert264xBlock5_1Ok
def cert264xBlock5_2Specs : List PoolSpec := [(3,[])]
def cert264xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert264xW cert264xR cert264xSlices cert264xBlock5_2Specs
def cert264xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert264xBlock5_2Ok : checkNodesBT cert264xW cert264xG cert264xMask cert264xBlock5_2Pools cert264xAutos cert264xBucket4 5 cert264xBlock5_2 = true := by decide +kernel
lemma cert264xBlock5_2Mem : ∀ ns ∈ cert264xBlock5_2, Impossible cert264xG 5 (nodeValsBT cert264xW ns).toFinset := checkNodesBT_mem (by decide) cert264xPairs cert264xWOk (buildPoolsBT_sound cert264xSlicesOk) cert264xAutosOk cert264xBucket4Ok cert264xBlock5_2Ok
def cert264xBlock5_3Specs : List PoolSpec := [(2,[])]
def cert264xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert264xW cert264xR cert264xSlices cert264xBlock5_3Specs
def cert264xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert264xBlock5_3Ok : checkNodesBT cert264xW cert264xG cert264xMask cert264xBlock5_3Pools cert264xAutos cert264xBucket4 5 cert264xBlock5_3 = true := by decide +kernel
lemma cert264xBlock5_3Mem : ∀ ns ∈ cert264xBlock5_3, Impossible cert264xG 5 (nodeValsBT cert264xW ns).toFinset := checkNodesBT_mem (by decide) cert264xPairs cert264xWOk (buildPoolsBT_sound cert264xSlicesOk) cert264xAutosOk cert264xBucket4Ok cert264xBlock5_3Ok
def cert264xNodes5 : List NodeSpec := cert264xBlock5_0 ++ cert264xBlock5_1 ++ cert264xBlock5_2 ++ cert264xBlock5_3
def cert264xBucket5 : BT (List (List Nat)) := buildBucketsBT cert264xW cert264xNodes5
lemma cert264xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert264xG 5 xs.toFinset) cert264xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert264xBlock5_0Mem cert264xBlock5_1Mem) cert264xBlock5_2Mem) cert264xBlock5_3Mem)
def cert264xBlock6_0Specs : List PoolSpec := [(1,[]),(3,[]),(0,[]),(4,[]),(2,[])]
def cert264xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert264xW cert264xR cert264xSlices cert264xBlock6_0Specs
def cert264xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert264xBlock6_0Ok : checkNodesBT cert264xW cert264xG cert264xMask cert264xBlock6_0Pools cert264xAutos cert264xBucket5 6 cert264xBlock6_0 = true := by decide +kernel
lemma cert264xBlock6_0Mem : ∀ ns ∈ cert264xBlock6_0, Impossible cert264xG 6 (nodeValsBT cert264xW ns).toFinset := checkNodesBT_mem (by decide) cert264xPairs cert264xWOk (buildPoolsBT_sound cert264xSlicesOk) cert264xAutosOk cert264xBucket5Ok cert264xBlock6_0Ok
def cert264xNodes6 : List NodeSpec := cert264xBlock6_0
def cert264xBucket6 : BT (List (List Nat)) := buildBucketsBT cert264xW cert264xNodes6
lemma cert264xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert264xG 6 xs.toFinset) cert264xBucket6 := buildBucketsBT_of_mem cert264xBlock6_0Mem
lemma cert264xBound : Lower cert264xR cert264xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,64,80),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert264xBucket6Ok (by decide +kernel)
def cert269xR : List Nat := varsOf 120
def cert269xG : Nat := 0xffffff00ffffff00ff00ff0000000000ffffff00ffffff00ff00ff0000000000
def cert269xPos : List Nat := [40,40,56,56,72,72,80,112]
def cert269xNeg : List Nat := [8,32,24,48,8,64,16,48]
def cert269xMask : Nat := fullMask 8
def cert269xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcc,0xcc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x20)]
def cert269xSteps : List (Nat × Nat × Nat) := []
def cert269xW : BT Decor := buildWiresBT 2 cert269xBase cert269xSteps
def cert269xAutoList : List (List (Nat × Nat)) := [[]]
def cert269xAutos : BT (List (Nat × Nat)) := btOfList 1 cert269xAutoList
lemma cert269xPairs : goodPairs cert269xG cert269xPos cert269xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert269xBaseOk : ∀ x ∈ cert269xBase, faithful cert269xPos cert269xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert269xWOk : btAll (fun x => faithful cert269xPos cert269xNeg x ∧ x.1 < 2^256) cert269xW := buildWiresBT_faithful cert269xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert269xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert269xG = cert269xG) cert269xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert269xSliceList : List (Option (Nat × Nat)) := []
def cert269xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert269xSliceList
lemma cert269xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert269xR cert269xG p.1 p.2) cert269xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert269xR cert269xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert269xEmpty : BT (List (List Nat)) := BT.empty
lemma cert269xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert269xG (3 - 1) xs.toFinset) cert269xEmpty := trivial
def cert269xBlock3_0Specs : List PoolSpec := []
def cert269xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert269xW cert269xR cert269xSlices cert269xBlock3_0Specs
def cert269xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert269xBlock3_0Ok : checkNodesBT cert269xW cert269xG cert269xMask cert269xBlock3_0Pools cert269xAutos cert269xEmpty 3 cert269xBlock3_0 = true := by decide +kernel
lemma cert269xBlock3_0Mem : ∀ ns ∈ cert269xBlock3_0, Impossible cert269xG 3 (nodeValsBT cert269xW ns).toFinset := checkNodesBT_mem (by decide) cert269xPairs cert269xWOk (buildPoolsBT_sound cert269xSlicesOk) cert269xAutosOk cert269xEmptyOk cert269xBlock3_0Ok
def cert269xNodes3 : List NodeSpec := cert269xBlock3_0
def cert269xBucket3 : BT (List (List Nat)) := buildBucketsBT cert269xW cert269xNodes3
lemma cert269xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert269xG 3 xs.toFinset) cert269xBucket3 := buildBucketsBT_of_mem cert269xBlock3_0Mem
lemma cert269xBound : Lower cert269xR cert269xG 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 4,64,80),(VAR 5,8,40),(VAR 6,8,72)]) (by decide +kernel) cert269xBucket3Ok (by decide +kernel)
def cert270xR : List Nat := varsOf 184
def cert270xG : Nat := 0xffffffffffff0000ffffffffffff0000ff00ff0000000000ff00ff0000000000
def cert270xPos : List Nat := [40,40,56,56,144,152,160,160]
def cert270xNeg : List Nat := [8,32,24,48,16,24,32,128]
def cert270xMask : Nat := fullMask 8
def cert270xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert270xSteps : List (Nat × Nat × Nat) := []
def cert270xW : BT Decor := buildWiresBT 2 cert270xBase cert270xSteps
def cert270xAutoList : List (List (Nat × Nat)) := [[]]
def cert270xAutos : BT (List (Nat × Nat)) := btOfList 1 cert270xAutoList
lemma cert270xPairs : goodPairs cert270xG cert270xPos cert270xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert270xBaseOk : ∀ x ∈ cert270xBase, faithful cert270xPos cert270xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert270xWOk : btAll (fun x => faithful cert270xPos cert270xNeg x ∧ x.1 < 2^256) cert270xW := buildWiresBT_faithful cert270xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert270xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert270xG = cert270xG) cert270xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert270xSliceList : List (Option (Nat × Nat)) := []
def cert270xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert270xSliceList
lemma cert270xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert270xR cert270xG p.1 p.2) cert270xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert270xR cert270xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert270xEmpty : BT (List (List Nat)) := BT.empty
lemma cert270xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert270xG (3 - 1) xs.toFinset) cert270xEmpty := trivial
def cert270xBlock3_0Specs : List PoolSpec := []
def cert270xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert270xW cert270xR cert270xSlices cert270xBlock3_0Specs
def cert270xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert270xBlock3_0Ok : checkNodesBT cert270xW cert270xG cert270xMask cert270xBlock3_0Pools cert270xAutos cert270xEmpty 3 cert270xBlock3_0 = true := by decide +kernel
lemma cert270xBlock3_0Mem : ∀ ns ∈ cert270xBlock3_0, Impossible cert270xG 3 (nodeValsBT cert270xW ns).toFinset := checkNodesBT_mem (by decide) cert270xPairs cert270xWOk (buildPoolsBT_sound cert270xSlicesOk) cert270xAutosOk cert270xEmptyOk cert270xBlock3_0Ok
def cert270xNodes3 : List NodeSpec := cert270xBlock3_0
def cert270xBucket3 : BT (List (List Nat)) := buildBucketsBT cert270xW cert270xNodes3
lemma cert270xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert270xG 3 xs.toFinset) cert270xBucket3 := buildBucketsBT_of_mem cert270xBlock3_0Mem
lemma cert270xBound : Lower cert270xR cert270xG 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 4,128,144),(VAR 5,8,40),(VAR 7,16,144)]) (by decide +kernel) cert270xBucket3Ok (by decide +kernel)
def cert271xR : List Nat := varsOf 216
def cert271xG : Nat := 0xffffff00ffffff00ffff0000ffff0000ffffff00ffffff000000000000000000
def cert271xPos : List Nat := [72,72,80,80,144,152,152,200]
def cert271xNeg : List Nat := [8,64,16,64,16,24,136,136]
def cert271xMask : Nat := fullMask 8
def cert271xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xe3,0xe1),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert271xSteps : List (Nat × Nat × Nat) := []
def cert271xW : BT Decor := buildWiresBT 2 cert271xBase cert271xSteps
def cert271xAutoList : List (List (Nat × Nat)) := [[]]
def cert271xAutos : BT (List (Nat × Nat)) := btOfList 1 cert271xAutoList
lemma cert271xPairs : goodPairs cert271xG cert271xPos cert271xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert271xBaseOk : ∀ x ∈ cert271xBase, faithful cert271xPos cert271xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert271xWOk : btAll (fun x => faithful cert271xPos cert271xNeg x ∧ x.1 < 2^256) cert271xW := buildWiresBT_faithful cert271xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert271xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert271xG = cert271xG) cert271xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert271xSliceList : List (Option (Nat × Nat)) := []
def cert271xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert271xSliceList
lemma cert271xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert271xR cert271xG p.1 p.2) cert271xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert271xR cert271xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert271xEmpty : BT (List (List Nat)) := BT.empty
lemma cert271xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert271xG (3 - 1) xs.toFinset) cert271xEmpty := trivial
def cert271xBlock3_0Specs : List PoolSpec := []
def cert271xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert271xW cert271xR cert271xSlices cert271xBlock3_0Specs
def cert271xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert271xBlock3_0Ok : checkNodesBT cert271xW cert271xG cert271xMask cert271xBlock3_0Pools cert271xAutos cert271xEmpty 3 cert271xBlock3_0 = true := by decide +kernel
lemma cert271xBlock3_0Mem : ∀ ns ∈ cert271xBlock3_0, Impossible cert271xG 3 (nodeValsBT cert271xW ns).toFinset := checkNodesBT_mem (by decide) cert271xPairs cert271xWOk (buildPoolsBT_sound cert271xSlicesOk) cert271xAutosOk cert271xEmptyOk cert271xBlock3_0Ok
def cert271xNodes3 : List NodeSpec := cert271xBlock3_0
def cert271xBucket3 : BT (List (List Nat)) := buildBucketsBT cert271xW cert271xNodes3
lemma cert271xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert271xG 3 xs.toFinset) cert271xBucket3 := buildBucketsBT_of_mem cert271xBlock3_0Mem
lemma cert271xBound : Lower cert271xR cert271xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 4,64,80),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert271xBucket3Ok (by decide +kernel)
def cert272xR : List Nat := varsOf 232
def cert272xG : Nat := 0xffffffffff00ff00ffffffff00000000ff00ff00ff00ff00ff00ff0000000000
def cert272xPos : List Nat := [40,40,72,72,200,200,224]
def cert272xNeg : List Nat := [8,32,8,64,136,192,192]
def cert272xMask : Nat := fullMask 7
def cert272xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert272xSteps : List (Nat × Nat × Nat) := []
def cert272xW : BT Decor := buildWiresBT 2 cert272xBase cert272xSteps
def cert272xAutoList : List (List (Nat × Nat)) := [[]]
def cert272xAutos : BT (List (Nat × Nat)) := btOfList 1 cert272xAutoList
lemma cert272xPairs : goodPairs cert272xG cert272xPos cert272xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert272xBaseOk : ∀ x ∈ cert272xBase, faithful cert272xPos cert272xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert272xWOk : btAll (fun x => faithful cert272xPos cert272xNeg x ∧ x.1 < 2^256) cert272xW := buildWiresBT_faithful cert272xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert272xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert272xG = cert272xG) cert272xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert272xSliceList : List (Option (Nat × Nat)) := []
def cert272xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert272xSliceList
lemma cert272xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert272xR cert272xG p.1 p.2) cert272xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert272xR cert272xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert272xEmpty : BT (List (List Nat)) := BT.empty
lemma cert272xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert272xG (3 - 1) xs.toFinset) cert272xEmpty := trivial
def cert272xBlock3_0Specs : List PoolSpec := []
def cert272xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert272xW cert272xR cert272xSlices cert272xBlock3_0Specs
def cert272xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert272xBlock3_0Ok : checkNodesBT cert272xW cert272xG cert272xMask cert272xBlock3_0Pools cert272xAutos cert272xEmpty 3 cert272xBlock3_0 = true := by decide +kernel
lemma cert272xBlock3_0Mem : ∀ ns ∈ cert272xBlock3_0, Impossible cert272xG 3 (nodeValsBT cert272xW ns).toFinset := checkNodesBT_mem (by decide) cert272xPairs cert272xWOk (buildPoolsBT_sound cert272xSlicesOk) cert272xAutosOk cert272xEmptyOk cert272xBlock3_0Ok
def cert272xNodes3 : List NodeSpec := cert272xBlock3_0
def cert272xBucket3 : BT (List (List Nat)) := buildBucketsBT cert272xW cert272xNodes3
lemma cert272xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert272xG 3 xs.toFinset) cert272xBucket3 := buildBucketsBT_of_mem cert272xBlock3_0Mem
lemma cert272xBound : Lower cert272xR cert272xG 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 5,8,40),(VAR 6,8,72),(VAR 7,32,160)]) (by decide +kernel) cert272xBucket3Ok (by decide +kernel)
def cert273xR : List Nat := varsOf 240
def cert273xG : Nat := 0xffffffffffff0000ffffffffffff0000ffff0000ffff00000000000000000000
def cert273xPos : List Nat := [80,80,112,112,144,144,160,224]
def cert273xNeg : List Nat := [16,64,48,96,16,128,32,96]
def cert273xMask : Nat := fullMask 8
def cert273xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x15),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcc,0xcc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x20)]
def cert273xSteps : List (Nat × Nat × Nat) := []
def cert273xW : BT Decor := buildWiresBT 2 cert273xBase cert273xSteps
def cert273xAutoList : List (List (Nat × Nat)) := [[]]
def cert273xAutos : BT (List (Nat × Nat)) := btOfList 1 cert273xAutoList
lemma cert273xPairs : goodPairs cert273xG cert273xPos cert273xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert273xBaseOk : ∀ x ∈ cert273xBase, faithful cert273xPos cert273xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert273xWOk : btAll (fun x => faithful cert273xPos cert273xNeg x ∧ x.1 < 2^256) cert273xW := buildWiresBT_faithful cert273xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert273xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert273xG = cert273xG) cert273xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert273xSliceList : List (Option (Nat × Nat)) := []
def cert273xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert273xSliceList
lemma cert273xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert273xR cert273xG p.1 p.2) cert273xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert273xR cert273xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert273xEmpty : BT (List (List Nat)) := BT.empty
lemma cert273xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert273xG (3 - 1) xs.toFinset) cert273xEmpty := trivial
def cert273xBlock3_0Specs : List PoolSpec := []
def cert273xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert273xW cert273xR cert273xSlices cert273xBlock3_0Specs
def cert273xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert273xBlock3_0Ok : checkNodesBT cert273xW cert273xG cert273xMask cert273xBlock3_0Pools cert273xAutos cert273xEmpty 3 cert273xBlock3_0 = true := by decide +kernel
lemma cert273xBlock3_0Mem : ∀ ns ∈ cert273xBlock3_0, Impossible cert273xG 3 (nodeValsBT cert273xW ns).toFinset := checkNodesBT_mem (by decide) cert273xPairs cert273xWOk (buildPoolsBT_sound cert273xSlicesOk) cert273xAutosOk cert273xEmptyOk cert273xBlock3_0Ok
def cert273xNodes3 : List NodeSpec := cert273xBlock3_0
def cert273xBucket3 : BT (List (List Nat)) := buildBucketsBT cert273xW cert273xNodes3
lemma cert273xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert273xG 3 xs.toFinset) cert273xBucket3 := buildBucketsBT_of_mem cert273xBlock3_0Mem
lemma cert273xBound : Lower cert273xR cert273xG 4 := lower_of_forestBT (essPairs := [(VAR 4,64,80),(VAR 5,128,160),(VAR 6,16,80),(VAR 7,16,144)]) (by decide +kernel) cert273xBucket3Ok (by decide +kernel)
def cert268xR : List Nat := varsOf 248
def cert268xG : Nat := 0xffffffffffffff00ffffffffffff0000ffffff00ffffff00ff00ff0000000000
def cert268xPos : List Nat := [40,40,40,40,40,56,56,72,72,72,72,72,80,80,80,80,112,112,144,144,144,152,152,160,160,160,200,200,224,224]
def cert268xNeg : List Nat := [8,24,32,48,136,24,48,8,24,64,96,136,16,24,48,64,48,96,16,24,128,24,136,32,48,128,136,192,96,192]
def cert268xMask : Nat := fullMask 30
def cert268xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc600fff,0x46829b3),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7ff060,0x12d716a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3383007f,0x1183444c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3c03ff80,0x38028600),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc0000,0x2e500810)]
def cert268xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,3),(1,0,2),(1,0,3),(1,0,4),(3,2,9),(1,1,2),(2,11,4),(1,1,3),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(1,3,4),(3,1,18)]
def cert268xW : BT Decor := buildWiresBT 5 cert268xBase cert268xSteps
def cert268xAutoList : List (List (Nat × Nat)) := [[]]
def cert268xAutos : BT (List (Nat × Nat)) := btOfList 1 cert268xAutoList
lemma cert268xPairs : goodPairs cert268xG cert268xPos cert268xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert268xBaseOk : ∀ x ∈ cert268xBase, faithful cert268xPos cert268xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert268xWOk : btAll (fun x => faithful cert268xPos cert268xNeg x ∧ x.1 < 2^256) cert268xW := buildWiresBT_faithful cert268xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert268xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert268xG = cert268xG) cert268xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert268xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4)]
def cert268xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert268xSliceList
lemma cert268xSlice0 : Slice cert268xR cert268xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert269xR) (qGoal := cert269xG) (by decide +kernel) cert269xBound
lemma cert268xSlice1 : Slice cert268xR cert268xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert270xR) (qGoal := cert270xG) (by decide +kernel) cert270xBound
lemma cert268xSlice2 : Slice cert268xR cert268xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert271xR) (qGoal := cert271xG) (by decide +kernel) cert271xBound
lemma cert268xSlice3 : Slice cert268xR cert268xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert272xR) (qGoal := cert272xG) (by decide +kernel) cert272xBound
lemma cert268xSlice4 : Slice cert268xR cert268xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert273xR) (qGoal := cert273xG) (by decide +kernel) cert273xBound
lemma cert268xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert268xR cert268xG p.1 p.2) cert268xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert268xR cert268xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert268xSlice0) (forall_cons (fun _ h => by cases h; exact cert268xSlice1) (forall_cons (fun _ h => by cases h; exact cert268xSlice2) (forall_cons (fun _ h => by cases h; exact cert268xSlice3) (forall_cons (fun _ h => by cases h; exact cert268xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert268xEmpty : BT (List (List Nat)) := BT.empty
lemma cert268xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert268xG (4 - 1) xs.toFinset) cert268xEmpty := trivial
def cert268xBlock4_0Specs : List PoolSpec := []
def cert268xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert268xW cert268xR cert268xSlices cert268xBlock4_0Specs
def cert268xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([6,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert268xBlock4_0Ok : checkNodesBT cert268xW cert268xG cert268xMask cert268xBlock4_0Pools cert268xAutos cert268xEmpty 4 cert268xBlock4_0 = true := by decide +kernel
lemma cert268xBlock4_0Mem : ∀ ns ∈ cert268xBlock4_0, Impossible cert268xG 4 (nodeValsBT cert268xW ns).toFinset := checkNodesBT_mem (by decide) cert268xPairs cert268xWOk (buildPoolsBT_sound cert268xSlicesOk) cert268xAutosOk cert268xEmptyOk cert268xBlock4_0Ok
def cert268xBlock4_1Specs : List PoolSpec := []
def cert268xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert268xW cert268xR cert268xSlices cert268xBlock4_1Specs
def cert268xBlock4_1 : List NodeSpec := [([19,0,2,3,4],[],[]),([16,1,2,3,4],[],[])]
lemma cert268xBlock4_1Ok : checkNodesBT cert268xW cert268xG cert268xMask cert268xBlock4_1Pools cert268xAutos cert268xEmpty 4 cert268xBlock4_1 = true := by decide +kernel
lemma cert268xBlock4_1Mem : ∀ ns ∈ cert268xBlock4_1, Impossible cert268xG 4 (nodeValsBT cert268xW ns).toFinset := checkNodesBT_mem (by decide) cert268xPairs cert268xWOk (buildPoolsBT_sound cert268xSlicesOk) cert268xAutosOk cert268xEmptyOk cert268xBlock4_1Ok
def cert268xNodes4 : List NodeSpec := cert268xBlock4_0 ++ cert268xBlock4_1
def cert268xBucket4 : BT (List (List Nat)) := buildBucketsBT cert268xW cert268xNodes4
lemma cert268xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert268xG 4 xs.toFinset) cert268xBucket4 := buildBucketsBT_of_mem (forall_append cert268xBlock4_0Mem cert268xBlock4_1Mem)
def cert268xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert268xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert268xW cert268xR cert268xSlices cert268xBlock5_0Specs
def cert268xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[1],[0])]
lemma cert268xBlock5_0Ok : checkNodesBT cert268xW cert268xG cert268xMask cert268xBlock5_0Pools cert268xAutos cert268xBucket4 5 cert268xBlock5_0 = true := by decide +kernel
lemma cert268xBlock5_0Mem : ∀ ns ∈ cert268xBlock5_0, Impossible cert268xG 5 (nodeValsBT cert268xW ns).toFinset := checkNodesBT_mem (by decide) cert268xPairs cert268xWOk (buildPoolsBT_sound cert268xSlicesOk) cert268xAutosOk cert268xBucket4Ok cert268xBlock5_0Ok
def cert268xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert268xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert268xW cert268xR cert268xSlices cert268xBlock5_1Specs
def cert268xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[],[]),([0,1,2,3,15,4],[0],[0])]
lemma cert268xBlock5_1Ok : checkNodesBT cert268xW cert268xG cert268xMask cert268xBlock5_1Pools cert268xAutos cert268xBucket4 5 cert268xBlock5_1 = true := by decide +kernel
lemma cert268xBlock5_1Mem : ∀ ns ∈ cert268xBlock5_1, Impossible cert268xG 5 (nodeValsBT cert268xW ns).toFinset := checkNodesBT_mem (by decide) cert268xPairs cert268xWOk (buildPoolsBT_sound cert268xSlicesOk) cert268xAutosOk cert268xBucket4Ok cert268xBlock5_1Ok
def cert268xBlock5_2Specs : List PoolSpec := [(2,[])]
def cert268xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert268xW cert268xR cert268xSlices cert268xBlock5_2Specs
def cert268xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert268xBlock5_2Ok : checkNodesBT cert268xW cert268xG cert268xMask cert268xBlock5_2Pools cert268xAutos cert268xBucket4 5 cert268xBlock5_2 = true := by decide +kernel
lemma cert268xBlock5_2Mem : ∀ ns ∈ cert268xBlock5_2, Impossible cert268xG 5 (nodeValsBT cert268xW ns).toFinset := checkNodesBT_mem (by decide) cert268xPairs cert268xWOk (buildPoolsBT_sound cert268xSlicesOk) cert268xAutosOk cert268xBucket4Ok cert268xBlock5_2Ok
def cert268xBlock5_3Specs : List PoolSpec := [(3,[])]
def cert268xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert268xW cert268xR cert268xSlices cert268xBlock5_3Specs
def cert268xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert268xBlock5_3Ok : checkNodesBT cert268xW cert268xG cert268xMask cert268xBlock5_3Pools cert268xAutos cert268xBucket4 5 cert268xBlock5_3 = true := by decide +kernel
lemma cert268xBlock5_3Mem : ∀ ns ∈ cert268xBlock5_3, Impossible cert268xG 5 (nodeValsBT cert268xW ns).toFinset := checkNodesBT_mem (by decide) cert268xPairs cert268xWOk (buildPoolsBT_sound cert268xSlicesOk) cert268xAutosOk cert268xBucket4Ok cert268xBlock5_3Ok
def cert268xNodes5 : List NodeSpec := cert268xBlock5_0 ++ cert268xBlock5_1 ++ cert268xBlock5_2 ++ cert268xBlock5_3
def cert268xBucket5 : BT (List (List Nat)) := buildBucketsBT cert268xW cert268xNodes5
lemma cert268xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert268xG 5 xs.toFinset) cert268xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert268xBlock5_0Mem cert268xBlock5_1Mem) cert268xBlock5_2Mem) cert268xBlock5_3Mem)
def cert268xBlock6_0Specs : List PoolSpec := [(1,[]),(2,[]),(0,[]),(4,[]),(3,[])]
def cert268xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert268xW cert268xR cert268xSlices cert268xBlock6_0Specs
def cert268xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert268xBlock6_0Ok : checkNodesBT cert268xW cert268xG cert268xMask cert268xBlock6_0Pools cert268xAutos cert268xBucket5 6 cert268xBlock6_0 = true := by decide +kernel
lemma cert268xBlock6_0Mem : ∀ ns ∈ cert268xBlock6_0, Impossible cert268xG 6 (nodeValsBT cert268xW ns).toFinset := checkNodesBT_mem (by decide) cert268xPairs cert268xWOk (buildPoolsBT_sound cert268xSlicesOk) cert268xAutosOk cert268xBucket5Ok cert268xBlock6_0Ok
def cert268xNodes6 : List NodeSpec := cert268xBlock6_0
def cert268xBucket6 : BT (List (List Nat)) := buildBucketsBT cert268xW cert268xNodes6
lemma cert268xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert268xG 6 xs.toFinset) cert268xBucket6 := buildBucketsBT_of_mem cert268xBlock6_0Mem
lemma cert268xBound : Lower cert268xR cert268xG 7 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 4,64,80),(VAR 5,8,40),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert268xBucket6Ok (by decide +kernel)
def cert274xR : List Nat := varsOf 126
def cert274xG : Nat := 0xffffffccffffffccffc0ffc0c0c0c0c0ffffffccffffffccffc0ffc0c0c0c0c0
def cert274xPos : List Nat := [6,6,14,14,22,22,38,38,40,40,42,42,44,44,56,56,66,66,72,72,76,80,80,84,84,112,112]
def cert274xNeg : List Nat := [2,4,10,12,18,20,34,36,8,32,10,34,12,36,24,48,2,64,8,64,12,16,64,20,68,48,96]
def cert274xMask : Nat := fullMask 27
def cert274xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x30cff,0x10c55),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x19030ff,0x19030aa),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1cff0c,0x14550c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7e0c030,0x2a0c030),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x600ffc0,0x600aac0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7ff0000,0x54a0000)]
def cert274xSteps : List (Nat × Nat × Nat) := [(3,3,5)]
def cert274xW : BT Decor := buildWiresBT 3 cert274xBase cert274xSteps
def cert274xAutoList : List (List (Nat × Nat)) := [[]]
def cert274xAutos : BT (List (Nat × Nat)) := btOfList 1 cert274xAutoList
lemma cert274xPairs : goodPairs cert274xG cert274xPos cert274xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert274xBaseOk : ∀ x ∈ cert274xBase, faithful cert274xPos cert274xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert274xWOk : btAll (fun x => faithful cert274xPos cert274xNeg x ∧ x.1 < 2^256) cert274xW := buildWiresBT_faithful cert274xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert274xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert274xG = cert274xG) cert274xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert274xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 8 32,4),some (subcubeFast 6 0,4),some (subcubeFast 2 4,4)]
def cert274xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert274xSliceList
lemma cert274xSlice0 : Slice cert274xR cert274xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert254xR) (qGoal := cert254xG) (by decide +kernel) cert254xBound
lemma cert274xSlice1 : Slice cert274xR cert274xG (subcubeFast 8 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert265xR) (qGoal := cert265xG) (by decide +kernel) cert265xBound
lemma cert274xSlice2 : Slice cert274xR cert274xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert269xR) (qGoal := cert269xG) (by decide +kernel) cert269xBound
lemma cert274xSlice3 : Slice cert274xR cert274xG (subcubeFast 2 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert269xR) (qGoal := cert269xG) (by decide +kernel) cert269xBound
lemma cert274xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert274xR cert274xG p.1 p.2) cert274xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert274xR cert274xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert274xSlice0) (forall_cons (fun _ h => by cases h; exact cert274xSlice1) (forall_cons (fun _ h => by cases h; exact cert274xSlice2) (forall_cons (fun _ h => by cases h; exact cert274xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert274xEmpty : BT (List (List Nat)) := BT.empty
lemma cert274xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert274xG (5 - 1) xs.toFinset) cert274xEmpty := trivial
def cert274xBlock5_0Specs : List PoolSpec := []
def cert274xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert274xW cert274xR cert274xSlices cert274xBlock5_0Specs
def cert274xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert274xBlock5_0Ok : checkNodesBT cert274xW cert274xG cert274xMask cert274xBlock5_0Pools cert274xAutos cert274xEmpty 5 cert274xBlock5_0 = true := by decide +kernel
lemma cert274xBlock5_0Mem : ∀ ns ∈ cert274xBlock5_0, Impossible cert274xG 5 (nodeValsBT cert274xW ns).toFinset := checkNodesBT_mem (by decide) cert274xPairs cert274xWOk (buildPoolsBT_sound cert274xSlicesOk) cert274xAutosOk cert274xEmptyOk cert274xBlock5_0Ok
def cert274xNodes5 : List NodeSpec := cert274xBlock5_0
def cert274xBucket5 : BT (List (List Nat)) := buildBucketsBT cert274xW cert274xNodes5
lemma cert274xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert274xG 5 xs.toFinset) cert274xBucket5 := buildBucketsBT_of_mem cert274xBlock5_0Mem
def cert274xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert274xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert274xW cert274xR cert274xSlices cert274xBlock6_0Specs
def cert274xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert274xBlock6_0Ok : checkNodesBT cert274xW cert274xG cert274xMask cert274xBlock6_0Pools cert274xAutos cert274xBucket5 6 cert274xBlock6_0 = true := by decide +kernel
lemma cert274xBlock6_0Mem : ∀ ns ∈ cert274xBlock6_0, Impossible cert274xG 6 (nodeValsBT cert274xW ns).toFinset := checkNodesBT_mem (by decide) cert274xPairs cert274xWOk (buildPoolsBT_sound cert274xSlicesOk) cert274xAutosOk cert274xBucket5Ok cert274xBlock6_0Ok
def cert274xNodes6 : List NodeSpec := cert274xBlock6_0
def cert274xBucket6 : BT (List (List Nat)) := buildBucketsBT cert274xW cert274xNodes6
lemma cert274xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert274xG 6 xs.toFinset) cert274xBucket6 := buildBucketsBT_of_mem cert274xBlock6_0Mem
lemma cert274xBound : Lower cert274xR cert274xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,32,40),(VAR 4,64,80),(VAR 5,8,40),(VAR 6,2,66)]) (by decide +kernel) cert274xBucket6Ok (by decide +kernel)
def cert275xR : List Nat := varsOf 190
def cert275xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0
def cert275xPos : List Nat := [6,6,14,14,22,22,38,38,40,40,42,42,44,44,56,56,132,132,140,144,144,146,146,152,152,160,160]
def cert275xNeg : List Nat := [2,4,10,12,18,20,34,36,8,32,10,34,12,36,24,48,4,128,12,16,128,18,130,24,136,32,128]
def cert275xMask : Nat := fullMask 27
def cert275xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x600cff,0x600c55),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x730ff,0x530aa),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x184ff0c,0x184550c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1f8c030,0xa8c030),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x600ffc0,0x200aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x5520000)]
def cert275xSteps : List (Nat × Nat × Nat) := [(3,3,5)]
def cert275xW : BT Decor := buildWiresBT 3 cert275xBase cert275xSteps
def cert275xAutoList : List (List (Nat × Nat)) := [[]]
def cert275xAutos : BT (List (Nat × Nat)) := btOfList 1 cert275xAutoList
lemma cert275xPairs : goodPairs cert275xG cert275xPos cert275xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert275xBaseOk : ∀ x ∈ cert275xBase, faithful cert275xPos cert275xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert275xWOk : btAll (fun x => faithful cert275xPos cert275xNeg x ∧ x.1 < 2^256) cert275xW := buildWiresBT_faithful cert275xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert275xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert275xG = cert275xG) cert275xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert275xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 40 0,4),some (subcubeFast 32 8,4),some (subcubeFast 24 0,4),some (subcubeFast 6 0,4),some (subcubeFast 4 2,4)]
def cert275xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert275xSliceList
lemma cert275xSlice0 : Slice cert275xR cert275xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert256xR) (qGoal := cert256xG) (by decide +kernel) cert256xBound
lemma cert275xSlice1 : Slice cert275xR cert275xG (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert256xR) (qGoal := cert256xG) (by decide +kernel) cert256xBound
lemma cert275xSlice2 : Slice cert275xR cert275xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert251xR) (qGoal := cert251xG) (by decide +kernel) cert251xBound
lemma cert275xSlice3 : Slice cert275xR cert275xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert270xR) (qGoal := cert270xG) (by decide +kernel) cert270xBound
lemma cert275xSlice4 : Slice cert275xR cert275xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert270xR) (qGoal := cert270xG) (by decide +kernel) cert270xBound
lemma cert275xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert275xR cert275xG p.1 p.2) cert275xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert275xR cert275xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert275xSlice0) (forall_cons (fun _ h => by cases h; exact cert275xSlice1) (forall_cons (fun _ h => by cases h; exact cert275xSlice2) (forall_cons (fun _ h => by cases h; exact cert275xSlice3) (forall_cons (fun _ h => by cases h; exact cert275xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert275xEmpty : BT (List (List Nat)) := BT.empty
lemma cert275xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert275xG (5 - 1) xs.toFinset) cert275xEmpty := trivial
def cert275xBlock5_0Specs : List PoolSpec := []
def cert275xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert275xW cert275xR cert275xSlices cert275xBlock5_0Specs
def cert275xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert275xBlock5_0Ok : checkNodesBT cert275xW cert275xG cert275xMask cert275xBlock5_0Pools cert275xAutos cert275xEmpty 5 cert275xBlock5_0 = true := by decide +kernel
lemma cert275xBlock5_0Mem : ∀ ns ∈ cert275xBlock5_0, Impossible cert275xG 5 (nodeValsBT cert275xW ns).toFinset := checkNodesBT_mem (by decide) cert275xPairs cert275xWOk (buildPoolsBT_sound cert275xSlicesOk) cert275xAutosOk cert275xEmptyOk cert275xBlock5_0Ok
def cert275xNodes5 : List NodeSpec := cert275xBlock5_0
def cert275xBucket5 : BT (List (List Nat)) := buildBucketsBT cert275xW cert275xNodes5
lemma cert275xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert275xG 5 xs.toFinset) cert275xBucket5 := buildBucketsBT_of_mem cert275xBlock5_0Mem
def cert275xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert275xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert275xW cert275xR cert275xSlices cert275xBlock6_0Specs
def cert275xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert275xBlock6_0Ok : checkNodesBT cert275xW cert275xG cert275xMask cert275xBlock6_0Pools cert275xAutos cert275xBucket5 6 cert275xBlock6_0 = true := by decide +kernel
lemma cert275xBlock6_0Mem : ∀ ns ∈ cert275xBlock6_0, Impossible cert275xG 6 (nodeValsBT cert275xW ns).toFinset := checkNodesBT_mem (by decide) cert275xPairs cert275xWOk (buildPoolsBT_sound cert275xSlicesOk) cert275xAutosOk cert275xBucket5Ok cert275xBlock6_0Ok
def cert275xNodes6 : List NodeSpec := cert275xBlock6_0
def cert275xBucket6 : BT (List (List Nat)) := buildBucketsBT cert275xW cert275xNodes6
lemma cert275xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert275xG 6 xs.toFinset) cert275xBucket6 := buildBucketsBT_of_mem cert275xBlock6_0Mem
lemma cert275xBound : Lower cert275xR cert275xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,32,40),(VAR 4,128,144),(VAR 5,8,40),(VAR 7,4,132)]) (by decide +kernel) cert275xBucket6Ok (by decide +kernel)
def cert277xR : List Nat := varsOf 106
def cert277xG : Nat := 0xffccffccffccffccff00ff0000000000ffccffccffccffccff00ff0000000000
def cert277xPos : List Nat := [40,40,42,42,66,72,72,98]
def cert277xNeg : List Nat := [8,32,10,34,2,8,64,34]
def cert277xMask : Nat := fullMask 8
def cert277xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x9c,0x9c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def cert277xSteps : List (Nat × Nat × Nat) := []
def cert277xW : BT Decor := buildWiresBT 2 cert277xBase cert277xSteps
def cert277xAutoList : List (List (Nat × Nat)) := [[]]
def cert277xAutos : BT (List (Nat × Nat)) := btOfList 1 cert277xAutoList
lemma cert277xPairs : goodPairs cert277xG cert277xPos cert277xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert277xBaseOk : ∀ x ∈ cert277xBase, faithful cert277xPos cert277xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert277xWOk : btAll (fun x => faithful cert277xPos cert277xNeg x ∧ x.1 < 2^256) cert277xW := buildWiresBT_faithful cert277xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert277xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert277xG = cert277xG) cert277xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert277xSliceList : List (Option (Nat × Nat)) := []
def cert277xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert277xSliceList
lemma cert277xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert277xR cert277xG p.1 p.2) cert277xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert277xR cert277xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert277xEmpty : BT (List (List Nat)) := BT.empty
lemma cert277xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert277xG (3 - 1) xs.toFinset) cert277xEmpty := trivial
def cert277xBlock3_0Specs : List PoolSpec := []
def cert277xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert277xW cert277xR cert277xSlices cert277xBlock3_0Specs
def cert277xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert277xBlock3_0Ok : checkNodesBT cert277xW cert277xG cert277xMask cert277xBlock3_0Pools cert277xAutos cert277xEmpty 3 cert277xBlock3_0 = true := by decide +kernel
lemma cert277xBlock3_0Mem : ∀ ns ∈ cert277xBlock3_0, Impossible cert277xG 3 (nodeValsBT cert277xW ns).toFinset := checkNodesBT_mem (by decide) cert277xPairs cert277xWOk (buildPoolsBT_sound cert277xSlicesOk) cert277xAutosOk cert277xEmptyOk cert277xBlock3_0Ok
def cert277xNodes3 : List NodeSpec := cert277xBlock3_0
def cert277xBucket3 : BT (List (List Nat)) := buildBucketsBT cert277xW cert277xNodes3
lemma cert277xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert277xG 3 xs.toFinset) cert277xBucket3 := buildBucketsBT_of_mem cert277xBlock3_0Mem
lemma cert277xBound : Lower cert277xR cert277xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 3,32,40),(VAR 5,8,40),(VAR 6,2,66)]) (by decide +kernel) cert277xBucket3Ok (by decide +kernel)
def cert276xR : List Nat := varsOf 238
def cert276xG : Nat := 0xfffffffffffcfffcfffffffff0f0f0f0ffccffccffccffccffc0ffc0c0c0c0c0
def cert276xPos : List Nat := [6,6,6,6,6,6,14,14,38,38,40,40,42,42,44,44,66,66,66,66,72,72,72,76,98,132,132,132,140,160,160,162,194,194,196,196,200,224]
def cert276xNeg : List Nat := [2,4,10,12,34,36,10,12,34,36,8,32,10,34,12,36,2,34,64,130,8,12,64,12,34,4,12,128,12,34,128,34,130,192,68,192,192,192]
def cert276xMask : Nat := fullMask 38
def cert276xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3810f33ff,0x1a10b3155),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc1e80c3ff,0x416a0c2aa),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1010f0fcc0,0x14b054cc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def cert276xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def cert276xW : BT Decor := buildWiresBT 5 cert276xBase cert276xSteps
def cert276xAutoList : List (List (Nat × Nat)) := [[]]
def cert276xAutos : BT (List (Nat × Nat)) := btOfList 1 cert276xAutoList
lemma cert276xPairs : goodPairs cert276xG cert276xPos cert276xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert276xBaseOk : ∀ x ∈ cert276xBase, faithful cert276xPos cert276xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert276xWOk : btAll (fun x => faithful cert276xPos cert276xNeg x ∧ x.1 < 2^256) cert276xW := buildWiresBT_faithful cert276xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert276xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert276xG = cert276xG) cert276xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert276xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 132 0,4),some (subcubeFast 72 0,4),some (subcubeFast 66 0,4),some (subcubeFast 40 0,4),some (subcubeFast 6 0,4)]
def cert276xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert276xSliceList
lemma cert276xSlice0 : Slice cert276xR cert276xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert254xR) (qGoal := cert254xG) (by decide +kernel) cert254xBound
lemma cert276xSlice1 : Slice cert276xR cert276xG (subcubeFast 132 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert277xR) (qGoal := cert277xG) (by decide +kernel) cert277xBound
lemma cert276xSlice2 : Slice cert276xR cert276xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert251xR) (qGoal := cert251xG) (by decide +kernel) cert251xBound
lemma cert276xSlice3 : Slice cert276xR cert276xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert77xR) (qGoal := cert77xG) (by decide +kernel) cert77xBound
lemma cert276xSlice4 : Slice cert276xR cert276xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert252xR) (qGoal := cert252xG) (by decide +kernel) cert252xBound
lemma cert276xSlice5 : Slice cert276xR cert276xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert272xR) (qGoal := cert272xG) (by decide +kernel) cert272xBound
lemma cert276xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert276xR cert276xG p.1 p.2) cert276xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert276xR cert276xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert276xSlice0) (forall_cons (fun _ h => by cases h; exact cert276xSlice1) (forall_cons (fun _ h => by cases h; exact cert276xSlice2) (forall_cons (fun _ h => by cases h; exact cert276xSlice3) (forall_cons (fun _ h => by cases h; exact cert276xSlice4) (forall_cons (fun _ h => by cases h; exact cert276xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert276xEmpty : BT (List (List Nat)) := BT.empty
lemma cert276xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert276xG (5 - 1) xs.toFinset) cert276xEmpty := trivial
def cert276xBlock5_0Specs : List PoolSpec := []
def cert276xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert276xW cert276xR cert276xSlices cert276xBlock5_0Specs
def cert276xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma cert276xBlock5_0Ok : checkNodesBT cert276xW cert276xG cert276xMask cert276xBlock5_0Pools cert276xAutos cert276xEmpty 5 cert276xBlock5_0 = true := by decide +kernel
lemma cert276xBlock5_0Mem : ∀ ns ∈ cert276xBlock5_0, Impossible cert276xG 5 (nodeValsBT cert276xW ns).toFinset := checkNodesBT_mem (by decide) cert276xPairs cert276xWOk (buildPoolsBT_sound cert276xSlicesOk) cert276xAutosOk cert276xEmptyOk cert276xBlock5_0Ok
def cert276xBlock5_1Specs : List PoolSpec := []
def cert276xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert276xW cert276xR cert276xSlices cert276xBlock5_1Specs
def cert276xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma cert276xBlock5_1Ok : checkNodesBT cert276xW cert276xG cert276xMask cert276xBlock5_1Pools cert276xAutos cert276xEmpty 5 cert276xBlock5_1 = true := by decide +kernel
lemma cert276xBlock5_1Mem : ∀ ns ∈ cert276xBlock5_1, Impossible cert276xG 5 (nodeValsBT cert276xW ns).toFinset := checkNodesBT_mem (by decide) cert276xPairs cert276xWOk (buildPoolsBT_sound cert276xSlicesOk) cert276xAutosOk cert276xEmptyOk cert276xBlock5_1Ok
def cert276xNodes5 : List NodeSpec := cert276xBlock5_0 ++ cert276xBlock5_1
def cert276xBucket5 : BT (List (List Nat)) := buildBucketsBT cert276xW cert276xNodes5
lemma cert276xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert276xG 5 xs.toFinset) cert276xBucket5 := buildBucketsBT_of_mem (forall_append cert276xBlock5_0Mem cert276xBlock5_1Mem)
def cert276xBlock6_0Specs : List PoolSpec := [(2,[])]
def cert276xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert276xW cert276xR cert276xSlices cert276xBlock6_0Specs
def cert276xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma cert276xBlock6_0Ok : checkNodesBT cert276xW cert276xG cert276xMask cert276xBlock6_0Pools cert276xAutos cert276xBucket5 6 cert276xBlock6_0 = true := by decide +kernel
lemma cert276xBlock6_0Mem : ∀ ns ∈ cert276xBlock6_0, Impossible cert276xG 6 (nodeValsBT cert276xW ns).toFinset := checkNodesBT_mem (by decide) cert276xPairs cert276xWOk (buildPoolsBT_sound cert276xSlicesOk) cert276xAutosOk cert276xBucket5Ok cert276xBlock6_0Ok
def cert276xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def cert276xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert276xW cert276xR cert276xSlices cert276xBlock6_1Specs
def cert276xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma cert276xBlock6_1Ok : checkNodesBT cert276xW cert276xG cert276xMask cert276xBlock6_1Pools cert276xAutos cert276xBucket5 6 cert276xBlock6_1 = true := by decide +kernel
lemma cert276xBlock6_1Mem : ∀ ns ∈ cert276xBlock6_1, Impossible cert276xG 6 (nodeValsBT cert276xW ns).toFinset := checkNodesBT_mem (by decide) cert276xPairs cert276xWOk (buildPoolsBT_sound cert276xSlicesOk) cert276xAutosOk cert276xBucket5Ok cert276xBlock6_1Ok
def cert276xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert276xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert276xW cert276xR cert276xSlices cert276xBlock6_2Specs
def cert276xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma cert276xBlock6_2Ok : checkNodesBT cert276xW cert276xG cert276xMask cert276xBlock6_2Pools cert276xAutos cert276xBucket5 6 cert276xBlock6_2 = true := by decide +kernel
lemma cert276xBlock6_2Mem : ∀ ns ∈ cert276xBlock6_2, Impossible cert276xG 6 (nodeValsBT cert276xW ns).toFinset := checkNodesBT_mem (by decide) cert276xPairs cert276xWOk (buildPoolsBT_sound cert276xSlicesOk) cert276xAutosOk cert276xBucket5Ok cert276xBlock6_2Ok
def cert276xNodes6 : List NodeSpec := cert276xBlock6_0 ++ cert276xBlock6_1 ++ cert276xBlock6_2
def cert276xBucket6 : BT (List (List Nat)) := buildBucketsBT cert276xW cert276xNodes6
lemma cert276xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert276xG 6 xs.toFinset) cert276xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert276xBlock6_0Mem cert276xBlock6_1Mem) cert276xBlock6_2Mem)
def cert276xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def cert276xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert276xW cert276xR cert276xSlices cert276xBlock7_0Specs
def cert276xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert276xBlock7_0Ok : checkNodesBT cert276xW cert276xG cert276xMask cert276xBlock7_0Pools cert276xAutos cert276xBucket6 7 cert276xBlock7_0 = true := by decide +kernel
lemma cert276xBlock7_0Mem : ∀ ns ∈ cert276xBlock7_0, Impossible cert276xG 7 (nodeValsBT cert276xW ns).toFinset := checkNodesBT_mem (by decide) cert276xPairs cert276xWOk (buildPoolsBT_sound cert276xSlicesOk) cert276xAutosOk cert276xBucket6Ok cert276xBlock7_0Ok
def cert276xNodes7 : List NodeSpec := cert276xBlock7_0
def cert276xBucket7 : BT (List (List Nat)) := buildBucketsBT cert276xW cert276xNodes7
lemma cert276xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert276xG 7 xs.toFinset) cert276xBucket7 := buildBucketsBT_of_mem cert276xBlock7_0Mem
lemma cert276xBound : Lower cert276xR cert276xG 8 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,32,40),(VAR 5,8,40),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert276xBucket7Ok (by decide +kernel)
def cert278xR := varsOf 252
def cert278xG : Nat := 0xfffffffffffffffffffffffffffff0f0fffffffffffffffffff0fff0f0f0f0f0
lemma cert278xBound : Lower cert278xR cert278xG 6 := lift_of (z := 68) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 6,0,64)]) (by decide +kernel) cert270xBound
def cert279xR := varsOf 250
def cert279xG : Nat := 0xffffffffffffffffffffffffffffffffffffffccffffffccffccffcccccccccc
lemma cert279xBound : Lower cert279xR cert279xG 6 := lift_of (z := 130) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 7,0,128)]) (by decide +kernel) cert269xBound
def cert280xR := varsOf 246
def cert280xG : Nat := 0xfffffffffffffffffffffffffffff0f0ffffffffffffffffffffffffc0c0c0c0
lemma cert280xBound : Lower cert280xR cert280xG 6 := lift_of (z := 96) (o := 0) (essPairs := [(VAR 5,0,32),(VAR 6,0,64)]) (by decide +kernel) cert256xBound
def cert281xR := varsOf 222
def cert281xG : Nat := 0xffffffffffffffffffffffffffffffffffffffccffffffccffc0ffc0ffc0ffc0
lemma cert281xBound : Lower cert281xR cert281xG 6 := lift_of (z := 136) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 7,0,128)]) (by decide +kernel) cert265xBound
def cert263xR : List Nat := varsOf 254
def cert263xG : Nat := 0xfffffffffffffffcfffffffffffff0f0ffffffccffffffccffc0ffc0c0c0c0c0
lemma cert263xBound : Lower cert263xR cert263xG 11 := carry_of (swaps := [(4, 5)]) (roots2 := SevenTheta.cert0xR) (T2 := SevenTheta.cert0xG) (by decide +kernel) SevenTheta.cert0xBound
def cert262xR := varsOf 255
def cert262xG : Nat := 0xfffffffffffffffcfffffffffffff0f0ffffffeeffffffccffeaffeac0c0c0c0
lemma cert262xBound : Lower cert262xR cert262xG 12 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,32,33)]) (by decide +kernel) cert263xBound
namespace Graph19
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 6) || (x 4 && x 7) || (x 5 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[8,7]⟩,⟨.and,[5,9]⟩,⟨.or,[1,7]⟩,⟨.and,[2,11]⟩,⟨.or,[1,3]⟩,⟨.and,[6,13]⟩,⟨.or,[6,7]⟩,⟨.and,[4,15]⟩,⟨.or,[10,12]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩

theorem upperSize : upperCircuit.size = 12 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert262xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    12 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert262xG ≠ 0 := by decide
  have hlt : cert262xG < 2^256 := by decide
  have hbit : cert262xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert262xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert262xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 12 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph19
end Frontier
