import Theta233Lower
import Graph27
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert449xR : List Nat := varsOf 106
def cert449xG : Nat := 0xffffffffcccccccccc00cc00cc00cc00ffffffffcccccccccc00cc00cc00cc00
def cert449xPos : List Nat := [10,10,42,42,66,66,104]
def cert449xNeg : List Nat := [2,8,34,40,2,64,40]
def cert449xMask : Nat := fullMask 7
def cert449xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert449xSteps : List (Nat × Nat × Nat) := []
def cert449xW : BT Decor := buildWiresBT 2 cert449xBase cert449xSteps
def cert449xAutoList : List (List (Nat × Nat)) := [[]]
def cert449xAutos : BT (List (Nat × Nat)) := btOfList 1 cert449xAutoList
lemma cert449xPairs : goodPairs cert449xG cert449xPos cert449xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert449xBaseOk : ∀ x ∈ cert449xBase, faithful cert449xPos cert449xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert449xWOk : btAll (fun x => faithful cert449xPos cert449xNeg x ∧ x.1 < 2^256) cert449xW := buildWiresBT_faithful cert449xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert449xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert449xG = cert449xG) cert449xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert449xSliceList : List (Option (Nat × Nat)) := []
def cert449xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert449xSliceList
lemma cert449xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert449xR cert449xG p.1 p.2) cert449xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert449xR cert449xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert449xEmpty : BT (List (List Nat)) := BT.empty
lemma cert449xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert449xG (3 - 1) xs.toFinset) cert449xEmpty := trivial
def cert449xBlock3_0Specs : List PoolSpec := []
def cert449xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert449xW cert449xR cert449xSlices cert449xBlock3_0Specs
def cert449xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert449xBlock3_0Ok : checkNodesBT cert449xW cert449xG cert449xMask cert449xBlock3_0Pools cert449xAutos cert449xEmpty 3 cert449xBlock3_0 = true := by decide +kernel
lemma cert449xBlock3_0Mem : ∀ ns ∈ cert449xBlock3_0, Impossible cert449xG 3 (nodeValsBT cert449xW ns).toFinset := checkNodesBT_mem (by decide) cert449xPairs cert449xWOk (buildPoolsBT_sound cert449xSlicesOk) cert449xAutosOk cert449xEmptyOk cert449xBlock3_0Ok
def cert449xNodes3 : List NodeSpec := cert449xBlock3_0
def cert449xBucket3 : BT (List (List Nat)) := buildBucketsBT cert449xW cert449xNodes3
lemma cert449xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert449xG 3 xs.toFinset) cert449xBucket3 := buildBucketsBT_of_mem cert449xBlock3_0Mem
lemma cert449xBound : Lower cert449xR cert449xG 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert449xBucket3Ok (by decide +kernel)
def cert450xR : List Nat := varsOf 170
def cert450xG : Nat := 0xffffffffff00ff00ffffffffff00ff00cc00cc00cc00cc00cc00cc00cc00cc00
def cert450xPos : List Nat := [10,10,42,42,136,136,162]
def cert450xNeg : List Nat := [2,8,34,40,8,128,34]
def cert450xMask : Nat := fullMask 7
def cert450xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert450xSteps : List (Nat × Nat × Nat) := []
def cert450xW : BT Decor := buildWiresBT 2 cert450xBase cert450xSteps
def cert450xAutoList : List (List (Nat × Nat)) := [[]]
def cert450xAutos : BT (List (Nat × Nat)) := btOfList 1 cert450xAutoList
lemma cert450xPairs : goodPairs cert450xG cert450xPos cert450xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert450xBaseOk : ∀ x ∈ cert450xBase, faithful cert450xPos cert450xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert450xWOk : btAll (fun x => faithful cert450xPos cert450xNeg x ∧ x.1 < 2^256) cert450xW := buildWiresBT_faithful cert450xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert450xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert450xG = cert450xG) cert450xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert450xSliceList : List (Option (Nat × Nat)) := []
def cert450xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert450xSliceList
lemma cert450xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert450xR cert450xG p.1 p.2) cert450xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert450xR cert450xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert450xEmpty : BT (List (List Nat)) := BT.empty
lemma cert450xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert450xG (3 - 1) xs.toFinset) cert450xEmpty := trivial
def cert450xBlock3_0Specs : List PoolSpec := []
def cert450xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert450xW cert450xR cert450xSlices cert450xBlock3_0Specs
def cert450xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert450xBlock3_0Ok : checkNodesBT cert450xW cert450xG cert450xMask cert450xBlock3_0Pools cert450xAutos cert450xEmpty 3 cert450xBlock3_0 = true := by decide +kernel
lemma cert450xBlock3_0Mem : ∀ ns ∈ cert450xBlock3_0, Impossible cert450xG 3 (nodeValsBT cert450xW ns).toFinset := checkNodesBT_mem (by decide) cert450xPairs cert450xWOk (buildPoolsBT_sound cert450xSlicesOk) cert450xAutosOk cert450xEmptyOk cert450xBlock3_0Ok
def cert450xNodes3 : List NodeSpec := cert450xBlock3_0
def cert450xBucket3 : BT (List (List Nat)) := buildBucketsBT cert450xW cert450xNodes3
lemma cert450xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert450xG 3 xs.toFinset) cert450xBucket3 := buildBucketsBT_of_mem cert450xBlock3_0Mem
lemma cert450xBound : Lower cert450xR cert450xG 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 5,128,160),(VAR 7,8,136)]) (by decide +kernel) cert450xBucket3Ok (by decide +kernel)
def cert451xR : List Nat := varsOf 202
def cert451xG : Nat := 0xffccffccffccffccff00ff00ff00ff00cccccccccccccccccc00cc00cc00cc00
def cert451xPos : List Nat := [10,10,66,66,194,194,200]
def cert451xNeg : List Nat := [2,8,2,64,130,192,192]
def cert451xMask : Nat := fullMask 7
def cert451xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert451xSteps : List (Nat × Nat × Nat) := []
def cert451xW : BT Decor := buildWiresBT 2 cert451xBase cert451xSteps
def cert451xAutoList : List (List (Nat × Nat)) := [[]]
def cert451xAutos : BT (List (Nat × Nat)) := btOfList 1 cert451xAutoList
lemma cert451xPairs : goodPairs cert451xG cert451xPos cert451xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert451xBaseOk : ∀ x ∈ cert451xBase, faithful cert451xPos cert451xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert451xWOk : btAll (fun x => faithful cert451xPos cert451xNeg x ∧ x.1 < 2^256) cert451xW := buildWiresBT_faithful cert451xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert451xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert451xG = cert451xG) cert451xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert451xSliceList : List (Option (Nat × Nat)) := []
def cert451xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert451xSliceList
lemma cert451xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert451xR cert451xG p.1 p.2) cert451xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert451xR cert451xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert451xEmpty : BT (List (List Nat)) := BT.empty
lemma cert451xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert451xG (3 - 1) xs.toFinset) cert451xEmpty := trivial
def cert451xBlock3_0Specs : List PoolSpec := []
def cert451xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert451xW cert451xR cert451xSlices cert451xBlock3_0Specs
def cert451xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert451xBlock3_0Ok : checkNodesBT cert451xW cert451xG cert451xMask cert451xBlock3_0Pools cert451xAutos cert451xEmpty 3 cert451xBlock3_0 = true := by decide +kernel
lemma cert451xBlock3_0Mem : ∀ ns ∈ cert451xBlock3_0, Impossible cert451xG 3 (nodeValsBT cert451xW ns).toFinset := checkNodesBT_mem (by decide) cert451xPairs cert451xWOk (buildPoolsBT_sound cert451xSlicesOk) cert451xAutosOk cert451xEmptyOk cert451xBlock3_0Ok
def cert451xNodes3 : List NodeSpec := cert451xBlock3_0
def cert451xBucket3 : BT (List (List Nat)) := buildBucketsBT cert451xW cert451xNodes3
lemma cert451xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert451xG 3 xs.toFinset) cert451xBucket3 := buildBucketsBT_of_mem cert451xBlock3_0Mem
lemma cert451xBound : Lower cert451xR cert451xG 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 6,2,66),(VAR 7,8,136)]) (by decide +kernel) cert451xBucket3Ok (by decide +kernel)
def cert452xR : List Nat := varsOf 232
def cert452xG : Nat := 0xffffffffff00ff00ffffffffff00ff00ffffffff000000000000000000000000
def cert452xPos : List Nat := [96,96,104,104,136,160,160,200]
def cert452xNeg : List Nat := [32,64,40,72,8,32,128,72]
def cert452xMask : Nat := fullMask 8
def cert452xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x9c,0x9c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def cert452xSteps : List (Nat × Nat × Nat) := []
def cert452xW : BT Decor := buildWiresBT 2 cert452xBase cert452xSteps
def cert452xAutoList : List (List (Nat × Nat)) := [[]]
def cert452xAutos : BT (List (Nat × Nat)) := btOfList 1 cert452xAutoList
lemma cert452xPairs : goodPairs cert452xG cert452xPos cert452xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert452xBaseOk : ∀ x ∈ cert452xBase, faithful cert452xPos cert452xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert452xWOk : btAll (fun x => faithful cert452xPos cert452xNeg x ∧ x.1 < 2^256) cert452xW := buildWiresBT_faithful cert452xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert452xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert452xG = cert452xG) cert452xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert452xSliceList : List (Option (Nat × Nat)) := []
def cert452xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert452xSliceList
lemma cert452xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert452xR cert452xG p.1 p.2) cert452xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert452xR cert452xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert452xEmpty : BT (List (List Nat)) := BT.empty
lemma cert452xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert452xG (3 - 1) xs.toFinset) cert452xEmpty := trivial
def cert452xBlock3_0Specs : List PoolSpec := []
def cert452xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert452xW cert452xR cert452xSlices cert452xBlock3_0Specs
def cert452xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert452xBlock3_0Ok : checkNodesBT cert452xW cert452xG cert452xMask cert452xBlock3_0Pools cert452xAutos cert452xEmpty 3 cert452xBlock3_0 = true := by decide +kernel
lemma cert452xBlock3_0Mem : ∀ ns ∈ cert452xBlock3_0, Impossible cert452xG 3 (nodeValsBT cert452xW ns).toFinset := checkNodesBT_mem (by decide) cert452xPairs cert452xWOk (buildPoolsBT_sound cert452xSlicesOk) cert452xAutosOk cert452xEmptyOk cert452xBlock3_0Ok
def cert452xNodes3 : List NodeSpec := cert452xBlock3_0
def cert452xBucket3 : BT (List (List Nat)) := buildBucketsBT cert452xW cert452xNodes3
lemma cert452xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert452xG 3 xs.toFinset) cert452xBucket3 := buildBucketsBT_of_mem cert452xBlock3_0Mem
lemma cert452xBound : Lower cert452xR cert452xG 4 := lower_of_forestBT (essPairs := [(VAR 3,128,136),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,8,136)]) (by decide +kernel) cert452xBucket3Ok (by decide +kernel)
def cert448xR : List Nat := varsOf 234
def cert448xG : Nat := 0xffffffffffccffccffffffffff00ff00ffffffffcccccccccc00cc00cc00cc00
def cert448xPos : List Nat := [10,10,10,10,10,10,42,42,66,66,66,66,66,74,96,96,96,104,104,136,136,136,160,160,160,162,162,194,194,200,200]
def cert448xNeg : List Nat := [2,8,34,40,72,130,34,40,2,34,64,72,130,72,32,40,64,40,72,8,40,128,32,34,128,34,130,130,192,72,192]
def cert448xMask : Nat := fullMask 31
def cert448xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1e003fff,0xe801365),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x603e20ff,0x201ea89a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c7c0c0,0x2d2c2cc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7807ff00,0x70052c10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff80000,0x5d201020)]
def cert448xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(3,1,9),(1,1,2),(2,11,4),(1,1,3),(3,0,13),(1,1,4),(1,2,3),(1,2,4),(1,3,4),(3,2,18)]
def cert448xW : BT Decor := buildWiresBT 5 cert448xBase cert448xSteps
def cert448xAutoList : List (List (Nat × Nat)) := [[]]
def cert448xAutos : BT (List (Nat × Nat)) := btOfList 1 cert448xAutoList
lemma cert448xPairs : goodPairs cert448xG cert448xPos cert448xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert448xBaseOk : ∀ x ∈ cert448xBase, faithful cert448xPos cert448xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert448xWOk : btAll (fun x => faithful cert448xPos cert448xNeg x ∧ x.1 < 2^256) cert448xW := buildWiresBT_faithful cert448xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert448xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert448xG = cert448xG) cert448xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert448xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 8 0,4),some (subcubeFast 2 0,4)]
def cert448xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert448xSliceList
lemma cert448xSlice0 : Slice cert448xR cert448xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert449xR) (qGoal := cert449xG) (by decide +kernel) cert449xBound
lemma cert448xSlice1 : Slice cert448xR cert448xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert450xR) (qGoal := cert450xG) (by decide +kernel) cert450xBound
lemma cert448xSlice2 : Slice cert448xR cert448xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert451xR) (qGoal := cert451xG) (by decide +kernel) cert451xBound
lemma cert448xSlice3 : Slice cert448xR cert448xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert116xR) (qGoal := cert116xG) (by decide +kernel) cert116xBound
lemma cert448xSlice4 : Slice cert448xR cert448xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert452xR) (qGoal := cert452xG) (by decide +kernel) cert452xBound
lemma cert448xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert448xR cert448xG p.1 p.2) cert448xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert448xR cert448xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert448xSlice0) (forall_cons (fun _ h => by cases h; exact cert448xSlice1) (forall_cons (fun _ h => by cases h; exact cert448xSlice2) (forall_cons (fun _ h => by cases h; exact cert448xSlice3) (forall_cons (fun _ h => by cases h; exact cert448xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert448xEmpty : BT (List (List Nat)) := BT.empty
lemma cert448xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert448xG (4 - 1) xs.toFinset) cert448xEmpty := trivial
def cert448xBlock4_0Specs : List PoolSpec := []
def cert448xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert448xW cert448xR cert448xSlices cert448xBlock4_0Specs
def cert448xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([7,0,1,2,4],[],[]),([19,0,1,3,4],[],[])]
lemma cert448xBlock4_0Ok : checkNodesBT cert448xW cert448xG cert448xMask cert448xBlock4_0Pools cert448xAutos cert448xEmpty 4 cert448xBlock4_0 = true := by decide +kernel
lemma cert448xBlock4_0Mem : ∀ ns ∈ cert448xBlock4_0, Impossible cert448xG 4 (nodeValsBT cert448xW ns).toFinset := checkNodesBT_mem (by decide) cert448xPairs cert448xWOk (buildPoolsBT_sound cert448xSlicesOk) cert448xAutosOk cert448xEmptyOk cert448xBlock4_0Ok
def cert448xBlock4_1Specs : List PoolSpec := []
def cert448xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert448xW cert448xR cert448xSlices cert448xBlock4_1Specs
def cert448xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([14,1,2,3,4],[],[])]
lemma cert448xBlock4_1Ok : checkNodesBT cert448xW cert448xG cert448xMask cert448xBlock4_1Pools cert448xAutos cert448xEmpty 4 cert448xBlock4_1 = true := by decide +kernel
lemma cert448xBlock4_1Mem : ∀ ns ∈ cert448xBlock4_1, Impossible cert448xG 4 (nodeValsBT cert448xW ns).toFinset := checkNodesBT_mem (by decide) cert448xPairs cert448xWOk (buildPoolsBT_sound cert448xSlicesOk) cert448xAutosOk cert448xEmptyOk cert448xBlock4_1Ok
def cert448xNodes4 : List NodeSpec := cert448xBlock4_0 ++ cert448xBlock4_1
def cert448xBucket4 : BT (List (List Nat)) := buildBucketsBT cert448xW cert448xNodes4
lemma cert448xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert448xG 4 xs.toFinset) cert448xBucket4 := buildBucketsBT_of_mem (forall_append cert448xBlock4_0Mem cert448xBlock4_1Mem)
def cert448xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert448xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert448xW cert448xR cert448xSlices cert448xBlock5_0Specs
def cert448xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0]),([0,1,2,11,3,4],[1],[0])]
lemma cert448xBlock5_0Ok : checkNodesBT cert448xW cert448xG cert448xMask cert448xBlock5_0Pools cert448xAutos cert448xBucket4 5 cert448xBlock5_0 = true := by decide +kernel
lemma cert448xBlock5_0Mem : ∀ ns ∈ cert448xBlock5_0, Impossible cert448xG 5 (nodeValsBT cert448xW ns).toFinset := checkNodesBT_mem (by decide) cert448xPairs cert448xWOk (buildPoolsBT_sound cert448xSlicesOk) cert448xAutosOk cert448xBucket4Ok cert448xBlock5_0Ok
def cert448xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert448xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert448xW cert448xR cert448xSlices cert448xBlock5_1Specs
def cert448xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[0],[0]),([0,1,2,3,16,4],[],[])]
lemma cert448xBlock5_1Ok : checkNodesBT cert448xW cert448xG cert448xMask cert448xBlock5_1Pools cert448xAutos cert448xBucket4 5 cert448xBlock5_1 = true := by decide +kernel
lemma cert448xBlock5_1Mem : ∀ ns ∈ cert448xBlock5_1, Impossible cert448xG 5 (nodeValsBT cert448xW ns).toFinset := checkNodesBT_mem (by decide) cert448xPairs cert448xWOk (buildPoolsBT_sound cert448xSlicesOk) cert448xAutosOk cert448xBucket4Ok cert448xBlock5_1Ok
def cert448xBlock5_2Specs : List PoolSpec := [(3,[])]
def cert448xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert448xW cert448xR cert448xSlices cert448xBlock5_2Specs
def cert448xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert448xBlock5_2Ok : checkNodesBT cert448xW cert448xG cert448xMask cert448xBlock5_2Pools cert448xAutos cert448xBucket4 5 cert448xBlock5_2 = true := by decide +kernel
lemma cert448xBlock5_2Mem : ∀ ns ∈ cert448xBlock5_2, Impossible cert448xG 5 (nodeValsBT cert448xW ns).toFinset := checkNodesBT_mem (by decide) cert448xPairs cert448xWOk (buildPoolsBT_sound cert448xSlicesOk) cert448xAutosOk cert448xBucket4Ok cert448xBlock5_2Ok
def cert448xBlock5_3Specs : List PoolSpec := [(2,[])]
def cert448xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert448xW cert448xR cert448xSlices cert448xBlock5_3Specs
def cert448xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert448xBlock5_3Ok : checkNodesBT cert448xW cert448xG cert448xMask cert448xBlock5_3Pools cert448xAutos cert448xBucket4 5 cert448xBlock5_3 = true := by decide +kernel
lemma cert448xBlock5_3Mem : ∀ ns ∈ cert448xBlock5_3, Impossible cert448xG 5 (nodeValsBT cert448xW ns).toFinset := checkNodesBT_mem (by decide) cert448xPairs cert448xWOk (buildPoolsBT_sound cert448xSlicesOk) cert448xAutosOk cert448xBucket4Ok cert448xBlock5_3Ok
def cert448xNodes5 : List NodeSpec := cert448xBlock5_0 ++ cert448xBlock5_1 ++ cert448xBlock5_2 ++ cert448xBlock5_3
def cert448xBucket5 : BT (List (List Nat)) := buildBucketsBT cert448xW cert448xNodes5
lemma cert448xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert448xG 5 xs.toFinset) cert448xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert448xBlock5_0Mem cert448xBlock5_1Mem) cert448xBlock5_2Mem) cert448xBlock5_3Mem)
def cert448xBlock6_0Specs : List PoolSpec := [(1,[]),(3,[]),(0,[]),(4,[]),(2,[])]
def cert448xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert448xW cert448xR cert448xSlices cert448xBlock6_0Specs
def cert448xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert448xBlock6_0Ok : checkNodesBT cert448xW cert448xG cert448xMask cert448xBlock6_0Pools cert448xAutos cert448xBucket5 6 cert448xBlock6_0 = true := by decide +kernel
lemma cert448xBlock6_0Mem : ∀ ns ∈ cert448xBlock6_0, Impossible cert448xG 6 (nodeValsBT cert448xW ns).toFinset := checkNodesBT_mem (by decide) cert448xPairs cert448xWOk (buildPoolsBT_sound cert448xSlicesOk) cert448xAutosOk cert448xBucket5Ok cert448xBlock6_0Ok
def cert448xNodes6 : List NodeSpec := cert448xBlock6_0
def cert448xBucket6 : BT (List (List Nat)) := buildBucketsBT cert448xW cert448xNodes6
lemma cert448xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert448xG 6 xs.toFinset) cert448xBucket6 := buildBucketsBT_of_mem cert448xBlock6_0Mem
lemma cert448xBound : Lower cert448xR cert448xG 7 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,8,136)]) (by decide +kernel) cert448xBucket6Ok (by decide +kernel)
def cert454xR : List Nat := varsOf 116
def cert454xG : Nat := 0xfffffffff0f0f0f0f0f00000f0f00000fffffffff0f0f0f0f0f00000f0f00000
def cert454xPos : List Nat := [20,20,52,52,68,68,112]
def cert454xNeg : List Nat := [4,16,36,48,4,64,48]
def cert454xMask : Nat := fullMask 7
def cert454xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert454xSteps : List (Nat × Nat × Nat) := []
def cert454xW : BT Decor := buildWiresBT 2 cert454xBase cert454xSteps
def cert454xAutoList : List (List (Nat × Nat)) := [[]]
def cert454xAutos : BT (List (Nat × Nat)) := btOfList 1 cert454xAutoList
lemma cert454xPairs : goodPairs cert454xG cert454xPos cert454xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert454xBaseOk : ∀ x ∈ cert454xBase, faithful cert454xPos cert454xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert454xWOk : btAll (fun x => faithful cert454xPos cert454xNeg x ∧ x.1 < 2^256) cert454xW := buildWiresBT_faithful cert454xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert454xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert454xG = cert454xG) cert454xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert454xSliceList : List (Option (Nat × Nat)) := []
def cert454xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert454xSliceList
lemma cert454xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert454xR cert454xG p.1 p.2) cert454xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert454xR cert454xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert454xEmpty : BT (List (List Nat)) := BT.empty
lemma cert454xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert454xG (3 - 1) xs.toFinset) cert454xEmpty := trivial
def cert454xBlock3_0Specs : List PoolSpec := []
def cert454xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert454xW cert454xR cert454xSlices cert454xBlock3_0Specs
def cert454xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert454xBlock3_0Ok : checkNodesBT cert454xW cert454xG cert454xMask cert454xBlock3_0Pools cert454xAutos cert454xEmpty 3 cert454xBlock3_0 = true := by decide +kernel
lemma cert454xBlock3_0Mem : ∀ ns ∈ cert454xBlock3_0, Impossible cert454xG 3 (nodeValsBT cert454xW ns).toFinset := checkNodesBT_mem (by decide) cert454xPairs cert454xWOk (buildPoolsBT_sound cert454xSlicesOk) cert454xAutosOk cert454xEmptyOk cert454xBlock3_0Ok
def cert454xNodes3 : List NodeSpec := cert454xBlock3_0
def cert454xBucket3 : BT (List (List Nat)) := buildBucketsBT cert454xW cert454xNodes3
lemma cert454xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert454xG 3 xs.toFinset) cert454xBucket3 := buildBucketsBT_of_mem cert454xBlock3_0Mem
lemma cert454xBound : Lower cert454xR cert454xG 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 5,64,96),(VAR 6,4,68)]) (by decide +kernel) cert454xBucket3Ok (by decide +kernel)
def cert455xR : List Nat := varsOf 212
def cert455xG : Nat := 0xfffff0f0fffff0f0ffff0000ffff0000f0f0f0f0f0f0f0f0f0f00000f0f00000
def cert455xPos : List Nat := [20,20,68,68,196,196,208]
def cert455xNeg : List Nat := [4,16,4,64,132,192,192]
def cert455xMask : Nat := fullMask 7
def cert455xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert455xSteps : List (Nat × Nat × Nat) := []
def cert455xW : BT Decor := buildWiresBT 2 cert455xBase cert455xSteps
def cert455xAutoList : List (List (Nat × Nat)) := [[]]
def cert455xAutos : BT (List (Nat × Nat)) := btOfList 1 cert455xAutoList
lemma cert455xPairs : goodPairs cert455xG cert455xPos cert455xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert455xBaseOk : ∀ x ∈ cert455xBase, faithful cert455xPos cert455xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert455xWOk : btAll (fun x => faithful cert455xPos cert455xNeg x ∧ x.1 < 2^256) cert455xW := buildWiresBT_faithful cert455xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert455xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert455xG = cert455xG) cert455xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert455xSliceList : List (Option (Nat × Nat)) := []
def cert455xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert455xSliceList
lemma cert455xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert455xR cert455xG p.1 p.2) cert455xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert455xR cert455xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert455xEmpty : BT (List (List Nat)) := BT.empty
lemma cert455xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert455xG (3 - 1) xs.toFinset) cert455xEmpty := trivial
def cert455xBlock3_0Specs : List PoolSpec := []
def cert455xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert455xW cert455xR cert455xSlices cert455xBlock3_0Specs
def cert455xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert455xBlock3_0Ok : checkNodesBT cert455xW cert455xG cert455xMask cert455xBlock3_0Pools cert455xAutos cert455xEmpty 3 cert455xBlock3_0 = true := by decide +kernel
lemma cert455xBlock3_0Mem : ∀ ns ∈ cert455xBlock3_0, Impossible cert455xG 3 (nodeValsBT cert455xW ns).toFinset := checkNodesBT_mem (by decide) cert455xPairs cert455xWOk (buildPoolsBT_sound cert455xSlicesOk) cert455xAutosOk cert455xEmptyOk cert455xBlock3_0Ok
def cert455xNodes3 : List NodeSpec := cert455xBlock3_0
def cert455xBucket3 : BT (List (List Nat)) := buildBucketsBT cert455xW cert455xNodes3
lemma cert455xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert455xG 3 xs.toFinset) cert455xBucket3 := buildBucketsBT_of_mem cert455xBlock3_0Mem
lemma cert455xBound : Lower cert455xR cert455xG 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 6,4,68),(VAR 7,16,144)]) (by decide +kernel) cert455xBucket3Ok (by decide +kernel)
def cert456xR : List Nat := varsOf 228
def cert456xG : Nat := 0xfffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f00000000000000000
def cert456xPos : List Nat := [68,68,96,96,160,164,164,196]
def cert456xNeg : List Nat := [4,64,32,64,32,36,132,132]
def cert456xMask : Nat := fullMask 8
def cert456xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe3,0xe1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert456xSteps : List (Nat × Nat × Nat) := []
def cert456xW : BT Decor := buildWiresBT 2 cert456xBase cert456xSteps
def cert456xAutoList : List (List (Nat × Nat)) := [[]]
def cert456xAutos : BT (List (Nat × Nat)) := btOfList 1 cert456xAutoList
lemma cert456xPairs : goodPairs cert456xG cert456xPos cert456xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert456xBaseOk : ∀ x ∈ cert456xBase, faithful cert456xPos cert456xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert456xWOk : btAll (fun x => faithful cert456xPos cert456xNeg x ∧ x.1 < 2^256) cert456xW := buildWiresBT_faithful cert456xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert456xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert456xG = cert456xG) cert456xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert456xSliceList : List (Option (Nat × Nat)) := []
def cert456xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert456xSliceList
lemma cert456xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert456xR cert456xG p.1 p.2) cert456xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert456xR cert456xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert456xEmpty : BT (List (List Nat)) := BT.empty
lemma cert456xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert456xG (3 - 1) xs.toFinset) cert456xEmpty := trivial
def cert456xBlock3_0Specs : List PoolSpec := []
def cert456xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert456xW cert456xR cert456xSlices cert456xBlock3_0Specs
def cert456xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert456xBlock3_0Ok : checkNodesBT cert456xW cert456xG cert456xMask cert456xBlock3_0Pools cert456xAutos cert456xEmpty 3 cert456xBlock3_0 = true := by decide +kernel
lemma cert456xBlock3_0Mem : ∀ ns ∈ cert456xBlock3_0, Impossible cert456xG 3 (nodeValsBT cert456xW ns).toFinset := checkNodesBT_mem (by decide) cert456xPairs cert456xWOk (buildPoolsBT_sound cert456xSlicesOk) cert456xAutosOk cert456xEmptyOk cert456xBlock3_0Ok
def cert456xNodes3 : List NodeSpec := cert456xBlock3_0
def cert456xBucket3 : BT (List (List Nat)) := buildBucketsBT cert456xW cert456xNodes3
lemma cert456xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert456xG 3 xs.toFinset) cert456xBucket3 := buildBucketsBT_of_mem cert456xBlock3_0Mem
lemma cert456xBound : Lower cert456xR cert456xG 4 := lower_of_forestBT (essPairs := [(VAR 2,64,68),(VAR 5,64,96),(VAR 6,4,68),(VAR 7,32,160)]) (by decide +kernel) cert456xBucket3Ok (by decide +kernel)
def cert453xR : List Nat := varsOf 244
def cert453xG : Nat := 0xfffffffffffff0f0ffffffffffff0000fffffffff0f0f0f0f0f00000f0f00000
def cert453xPos : List Nat := [20,20,20,20,20,20,52,52,68,68,68,68,68,84,96,96,96,112,112,144,144,144,160,160,160,164,164,196,196,208,208]
def cert453xNeg : List Nat := [4,16,36,48,80,132,36,48,4,36,64,80,132,80,32,48,64,48,80,16,48,128,32,36,128,36,132,132,192,80,192]
def cert453xMask : Nat := fullMask 31
def cert453xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1e003fff,0xe801365),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x603e20ff,0x201ea89a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c7c0c0,0x2d2c2cc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7807ff00,0x70052c10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff80000,0x5d201020)]
def cert453xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(3,1,9),(1,1,2),(2,11,4),(1,1,3),(3,0,13),(1,1,4),(1,2,3),(1,2,4),(1,3,4),(3,2,18)]
def cert453xW : BT Decor := buildWiresBT 5 cert453xBase cert453xSteps
def cert453xAutoList : List (List (Nat × Nat)) := [[]]
def cert453xAutos : BT (List (Nat × Nat)) := btOfList 1 cert453xAutoList
lemma cert453xPairs : goodPairs cert453xG cert453xPos cert453xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert453xBaseOk : ∀ x ∈ cert453xBase, faithful cert453xPos cert453xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert453xWOk : btAll (fun x => faithful cert453xPos cert453xNeg x ∧ x.1 < 2^256) cert453xW := buildWiresBT_faithful cert453xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert453xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert453xG = cert453xG) cert453xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert453xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 4 0,4)]
def cert453xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert453xSliceList
lemma cert453xSlice0 : Slice cert453xR cert453xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert454xR) (qGoal := cert454xG) (by decide +kernel) cert454xBound
lemma cert453xSlice1 : Slice cert453xR cert453xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert359xR) (qGoal := cert359xG) (by decide +kernel) cert359xBound
lemma cert453xSlice2 : Slice cert453xR cert453xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert455xR) (qGoal := cert455xG) (by decide +kernel) cert455xBound
lemma cert453xSlice3 : Slice cert453xR cert453xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert456xR) (qGoal := cert456xG) (by decide +kernel) cert456xBound
lemma cert453xSlice4 : Slice cert453xR cert453xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert98xR) (qGoal := cert98xG) (by decide +kernel) cert98xBound
lemma cert453xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert453xR cert453xG p.1 p.2) cert453xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert453xR cert453xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert453xSlice0) (forall_cons (fun _ h => by cases h; exact cert453xSlice1) (forall_cons (fun _ h => by cases h; exact cert453xSlice2) (forall_cons (fun _ h => by cases h; exact cert453xSlice3) (forall_cons (fun _ h => by cases h; exact cert453xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert453xEmpty : BT (List (List Nat)) := BT.empty
lemma cert453xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert453xG (4 - 1) xs.toFinset) cert453xEmpty := trivial
def cert453xBlock4_0Specs : List PoolSpec := []
def cert453xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert453xW cert453xR cert453xSlices cert453xBlock4_0Specs
def cert453xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([7,0,1,2,4],[],[]),([19,0,1,3,4],[],[])]
lemma cert453xBlock4_0Ok : checkNodesBT cert453xW cert453xG cert453xMask cert453xBlock4_0Pools cert453xAutos cert453xEmpty 4 cert453xBlock4_0 = true := by decide +kernel
lemma cert453xBlock4_0Mem : ∀ ns ∈ cert453xBlock4_0, Impossible cert453xG 4 (nodeValsBT cert453xW ns).toFinset := checkNodesBT_mem (by decide) cert453xPairs cert453xWOk (buildPoolsBT_sound cert453xSlicesOk) cert453xAutosOk cert453xEmptyOk cert453xBlock4_0Ok
def cert453xBlock4_1Specs : List PoolSpec := []
def cert453xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert453xW cert453xR cert453xSlices cert453xBlock4_1Specs
def cert453xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([14,1,2,3,4],[],[])]
lemma cert453xBlock4_1Ok : checkNodesBT cert453xW cert453xG cert453xMask cert453xBlock4_1Pools cert453xAutos cert453xEmpty 4 cert453xBlock4_1 = true := by decide +kernel
lemma cert453xBlock4_1Mem : ∀ ns ∈ cert453xBlock4_1, Impossible cert453xG 4 (nodeValsBT cert453xW ns).toFinset := checkNodesBT_mem (by decide) cert453xPairs cert453xWOk (buildPoolsBT_sound cert453xSlicesOk) cert453xAutosOk cert453xEmptyOk cert453xBlock4_1Ok
def cert453xNodes4 : List NodeSpec := cert453xBlock4_0 ++ cert453xBlock4_1
def cert453xBucket4 : BT (List (List Nat)) := buildBucketsBT cert453xW cert453xNodes4
lemma cert453xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert453xG 4 xs.toFinset) cert453xBucket4 := buildBucketsBT_of_mem (forall_append cert453xBlock4_0Mem cert453xBlock4_1Mem)
def cert453xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert453xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert453xW cert453xR cert453xSlices cert453xBlock5_0Specs
def cert453xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0]),([0,1,2,11,3,4],[1],[0])]
lemma cert453xBlock5_0Ok : checkNodesBT cert453xW cert453xG cert453xMask cert453xBlock5_0Pools cert453xAutos cert453xBucket4 5 cert453xBlock5_0 = true := by decide +kernel
lemma cert453xBlock5_0Mem : ∀ ns ∈ cert453xBlock5_0, Impossible cert453xG 5 (nodeValsBT cert453xW ns).toFinset := checkNodesBT_mem (by decide) cert453xPairs cert453xWOk (buildPoolsBT_sound cert453xSlicesOk) cert453xAutosOk cert453xBucket4Ok cert453xBlock5_0Ok
def cert453xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert453xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert453xW cert453xR cert453xSlices cert453xBlock5_1Specs
def cert453xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[0],[0]),([0,1,2,3,16,4],[],[])]
lemma cert453xBlock5_1Ok : checkNodesBT cert453xW cert453xG cert453xMask cert453xBlock5_1Pools cert453xAutos cert453xBucket4 5 cert453xBlock5_1 = true := by decide +kernel
lemma cert453xBlock5_1Mem : ∀ ns ∈ cert453xBlock5_1, Impossible cert453xG 5 (nodeValsBT cert453xW ns).toFinset := checkNodesBT_mem (by decide) cert453xPairs cert453xWOk (buildPoolsBT_sound cert453xSlicesOk) cert453xAutosOk cert453xBucket4Ok cert453xBlock5_1Ok
def cert453xBlock5_2Specs : List PoolSpec := [(3,[])]
def cert453xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert453xW cert453xR cert453xSlices cert453xBlock5_2Specs
def cert453xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert453xBlock5_2Ok : checkNodesBT cert453xW cert453xG cert453xMask cert453xBlock5_2Pools cert453xAutos cert453xBucket4 5 cert453xBlock5_2 = true := by decide +kernel
lemma cert453xBlock5_2Mem : ∀ ns ∈ cert453xBlock5_2, Impossible cert453xG 5 (nodeValsBT cert453xW ns).toFinset := checkNodesBT_mem (by decide) cert453xPairs cert453xWOk (buildPoolsBT_sound cert453xSlicesOk) cert453xAutosOk cert453xBucket4Ok cert453xBlock5_2Ok
def cert453xBlock5_3Specs : List PoolSpec := [(2,[])]
def cert453xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert453xW cert453xR cert453xSlices cert453xBlock5_3Specs
def cert453xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert453xBlock5_3Ok : checkNodesBT cert453xW cert453xG cert453xMask cert453xBlock5_3Pools cert453xAutos cert453xBucket4 5 cert453xBlock5_3 = true := by decide +kernel
lemma cert453xBlock5_3Mem : ∀ ns ∈ cert453xBlock5_3, Impossible cert453xG 5 (nodeValsBT cert453xW ns).toFinset := checkNodesBT_mem (by decide) cert453xPairs cert453xWOk (buildPoolsBT_sound cert453xSlicesOk) cert453xAutosOk cert453xBucket4Ok cert453xBlock5_3Ok
def cert453xNodes5 : List NodeSpec := cert453xBlock5_0 ++ cert453xBlock5_1 ++ cert453xBlock5_2 ++ cert453xBlock5_3
def cert453xBucket5 : BT (List (List Nat)) := buildBucketsBT cert453xW cert453xNodes5
lemma cert453xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert453xG 5 xs.toFinset) cert453xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert453xBlock5_0Mem cert453xBlock5_1Mem) cert453xBlock5_2Mem) cert453xBlock5_3Mem)
def cert453xBlock6_0Specs : List PoolSpec := [(1,[]),(3,[]),(0,[]),(4,[]),(2,[])]
def cert453xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert453xW cert453xR cert453xSlices cert453xBlock6_0Specs
def cert453xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert453xBlock6_0Ok : checkNodesBT cert453xW cert453xG cert453xMask cert453xBlock6_0Pools cert453xAutos cert453xBucket5 6 cert453xBlock6_0 = true := by decide +kernel
lemma cert453xBlock6_0Mem : ∀ ns ∈ cert453xBlock6_0, Impossible cert453xG 6 (nodeValsBT cert453xW ns).toFinset := checkNodesBT_mem (by decide) cert453xPairs cert453xWOk (buildPoolsBT_sound cert453xSlicesOk) cert453xAutosOk cert453xBucket5Ok cert453xBlock6_0Ok
def cert453xNodes6 : List NodeSpec := cert453xBlock6_0
def cert453xBucket6 : BT (List (List Nat)) := buildBucketsBT cert453xW cert453xNodes6
lemma cert453xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert453xG 6 xs.toFinset) cert453xBucket6 := buildBucketsBT_of_mem cert453xBlock6_0Mem
lemma cert453xBound : Lower cert453xR cert453xG 7 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 5,64,96),(VAR 6,4,68),(VAR 7,16,144)]) (by decide +kernel) cert453xBucket6Ok (by decide +kernel)
def cert458xR : List Nat := varsOf 78
def cert458xG : Nat := 0xfcfcfcfcfcfcfcfccc00cc00cc00cc00fcfcfcfcfcfcfcfccc00cc00cc00cc00
def cert458xPos : List Nat := [10,10,14,14,66,66,68,76]
def cert458xNeg : List Nat := [2,8,6,12,2,64,4,12]
def cert458xMask : Nat := fullMask 8
def cert458xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcc,0xcc),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x20)]
def cert458xSteps : List (Nat × Nat × Nat) := []
def cert458xW : BT Decor := buildWiresBT 2 cert458xBase cert458xSteps
def cert458xAutoList : List (List (Nat × Nat)) := [[]]
def cert458xAutos : BT (List (Nat × Nat)) := btOfList 1 cert458xAutoList
lemma cert458xPairs : goodPairs cert458xG cert458xPos cert458xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert458xBaseOk : ∀ x ∈ cert458xBase, faithful cert458xPos cert458xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert458xWOk : btAll (fun x => faithful cert458xPos cert458xNeg x ∧ x.1 < 2^256) cert458xW := buildWiresBT_faithful cert458xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert458xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert458xG = cert458xG) cert458xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert458xSliceList : List (Option (Nat × Nat)) := []
def cert458xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert458xSliceList
lemma cert458xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert458xR cert458xG p.1 p.2) cert458xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert458xR cert458xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert458xEmpty : BT (List (List Nat)) := BT.empty
lemma cert458xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert458xG (3 - 1) xs.toFinset) cert458xEmpty := trivial
def cert458xBlock3_0Specs : List PoolSpec := []
def cert458xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert458xW cert458xR cert458xSlices cert458xBlock3_0Specs
def cert458xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert458xBlock3_0Ok : checkNodesBT cert458xW cert458xG cert458xMask cert458xBlock3_0Pools cert458xAutos cert458xEmpty 3 cert458xBlock3_0 = true := by decide +kernel
lemma cert458xBlock3_0Mem : ∀ ns ∈ cert458xBlock3_0, Impossible cert458xG 3 (nodeValsBT cert458xW ns).toFinset := checkNodesBT_mem (by decide) cert458xPairs cert458xWOk (buildPoolsBT_sound cert458xSlicesOk) cert458xAutosOk cert458xEmptyOk cert458xBlock3_0Ok
def cert458xNodes3 : List NodeSpec := cert458xBlock3_0
def cert458xBucket3 : BT (List (List Nat)) := buildBucketsBT cert458xW cert458xNodes3
lemma cert458xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert458xG 3 xs.toFinset) cert458xBucket3 := buildBucketsBT_of_mem cert458xBlock3_0Mem
lemma cert458xBound : Lower cert458xR cert458xG 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 2,64,68),(VAR 3,2,10),(VAR 6,2,66)]) (by decide +kernel) cert458xBucket3Ok (by decide +kernel)
def cert457xR : List Nat := varsOf 126
def cert457xG : Nat := 0xfffffffffcfcfcfcfcf0cc00fcf0cc00fffffffffcfcfcfcfcf0cc00fcf0cc00
def cert457xPos : List Nat := [10,10,14,14,20,20,22,22,26,26,28,28,42,42,52,52,66,66,68,68,76,82,96,96,104,104,112,112]
def cert457xNeg : List Nat := [2,8,6,12,4,16,6,18,18,24,12,24,34,40,36,48,2,64,4,64,12,18,32,64,40,72,48,80]
def cert457xMask : Nat := fullMask 28
def cert457xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2333cf,0x2111c5),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1cccfc,0x14445c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3103f0f,0x3102e0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc20cff0,0xc208ba0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xfc0f000,0x540f000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfff0000,0xa8a0000)]
def cert457xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert457xW : BT Decor := buildWiresBT 3 cert457xBase cert457xSteps
def cert457xAutoList : List (List (Nat × Nat)) := [[]]
def cert457xAutos : BT (List (Nat × Nat)) := btOfList 1 cert457xAutoList
lemma cert457xPairs : goodPairs cert457xG cert457xPos cert457xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert457xBaseOk : ∀ x ∈ cert457xBase, faithful cert457xPos cert457xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert457xWOk : btAll (fun x => faithful cert457xPos cert457xNeg x ∧ x.1 < 2^256) cert457xW := buildWiresBT_faithful cert457xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert457xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert457xG = cert457xG) cert457xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert457xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 10 0,4),some (subcubeFast 4 16,4),some (subcubeFast 2 8,4)]
def cert457xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert457xSliceList
lemma cert457xSlice0 : Slice cert457xR cert457xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert458xR) (qGoal := cert458xG) (by decide +kernel) cert458xBound
lemma cert457xSlice1 : Slice cert457xR cert457xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert454xR) (qGoal := cert454xG) (by decide +kernel) cert454xBound
lemma cert457xSlice2 : Slice cert457xR cert457xG (subcubeFast 4 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert449xR) (qGoal := cert449xG) (by decide +kernel) cert449xBound
lemma cert457xSlice3 : Slice cert457xR cert457xG (subcubeFast 2 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert454xR) (qGoal := cert454xG) (by decide +kernel) cert454xBound
lemma cert457xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert457xR cert457xG p.1 p.2) cert457xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert457xR cert457xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert457xSlice0) (forall_cons (fun _ h => by cases h; exact cert457xSlice1) (forall_cons (fun _ h => by cases h; exact cert457xSlice2) (forall_cons (fun _ h => by cases h; exact cert457xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert457xEmpty : BT (List (List Nat)) := BT.empty
lemma cert457xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert457xG (5 - 1) xs.toFinset) cert457xEmpty := trivial
def cert457xBlock5_0Specs : List PoolSpec := []
def cert457xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert457xW cert457xR cert457xSlices cert457xBlock5_0Specs
def cert457xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert457xBlock5_0Ok : checkNodesBT cert457xW cert457xG cert457xMask cert457xBlock5_0Pools cert457xAutos cert457xEmpty 5 cert457xBlock5_0 = true := by decide +kernel
lemma cert457xBlock5_0Mem : ∀ ns ∈ cert457xBlock5_0, Impossible cert457xG 5 (nodeValsBT cert457xW ns).toFinset := checkNodesBT_mem (by decide) cert457xPairs cert457xWOk (buildPoolsBT_sound cert457xSlicesOk) cert457xAutosOk cert457xEmptyOk cert457xBlock5_0Ok
def cert457xNodes5 : List NodeSpec := cert457xBlock5_0
def cert457xBucket5 : BT (List (List Nat)) := buildBucketsBT cert457xW cert457xNodes5
lemma cert457xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert457xG 5 xs.toFinset) cert457xBucket5 := buildBucketsBT_of_mem cert457xBlock5_0Mem
def cert457xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def cert457xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert457xW cert457xR cert457xSlices cert457xBlock6_0Specs
def cert457xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert457xBlock6_0Ok : checkNodesBT cert457xW cert457xG cert457xMask cert457xBlock6_0Pools cert457xAutos cert457xBucket5 6 cert457xBlock6_0 = true := by decide +kernel
lemma cert457xBlock6_0Mem : ∀ ns ∈ cert457xBlock6_0, Impossible cert457xG 6 (nodeValsBT cert457xW ns).toFinset := checkNodesBT_mem (by decide) cert457xPairs cert457xWOk (buildPoolsBT_sound cert457xSlicesOk) cert457xAutosOk cert457xBucket5Ok cert457xBlock6_0Ok
def cert457xNodes6 : List NodeSpec := cert457xBlock6_0
def cert457xBucket6 : BT (List (List Nat)) := buildBucketsBT cert457xW cert457xNodes6
lemma cert457xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert457xG 6 xs.toFinset) cert457xBucket6 := buildBucketsBT_of_mem cert457xBlock6_0Mem
lemma cert457xBound : Lower cert457xR cert457xG 7 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 2,16,20),(VAR 3,2,10),(VAR 4,4,20),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert457xBucket6Ok (by decide +kernel)
def cert460xR : List Nat := varsOf 154
def cert460xG : Nat := 0xffffff00ffffff00ffffff00ffffff00cc00cc00cc00cc00cc00cc00cc00cc00
def cert460xPos : List Nat := [10,10,26,26,136,136,146]
def cert460xNeg : List Nat := [2,8,18,24,8,128,18]
def cert460xMask : Nat := fullMask 7
def cert460xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x1a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert460xSteps : List (Nat × Nat × Nat) := []
def cert460xW : BT Decor := buildWiresBT 2 cert460xBase cert460xSteps
def cert460xAutoList : List (List (Nat × Nat)) := [[]]
def cert460xAutos : BT (List (Nat × Nat)) := btOfList 1 cert460xAutoList
lemma cert460xPairs : goodPairs cert460xG cert460xPos cert460xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert460xBaseOk : ∀ x ∈ cert460xBase, faithful cert460xPos cert460xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert460xWOk : btAll (fun x => faithful cert460xPos cert460xNeg x ∧ x.1 < 2^256) cert460xW := buildWiresBT_faithful cert460xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert460xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert460xG = cert460xG) cert460xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert460xSliceList : List (Option (Nat × Nat)) := []
def cert460xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert460xSliceList
lemma cert460xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert460xR cert460xG p.1 p.2) cert460xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert460xR cert460xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert460xEmpty : BT (List (List Nat)) := BT.empty
lemma cert460xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert460xG (3 - 1) xs.toFinset) cert460xEmpty := trivial
def cert460xBlock3_0Specs : List PoolSpec := []
def cert460xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert460xW cert460xR cert460xSlices cert460xBlock3_0Specs
def cert460xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert460xBlock3_0Ok : checkNodesBT cert460xW cert460xG cert460xMask cert460xBlock3_0Pools cert460xAutos cert460xEmpty 3 cert460xBlock3_0 = true := by decide +kernel
lemma cert460xBlock3_0Mem : ∀ ns ∈ cert460xBlock3_0, Impossible cert460xG 3 (nodeValsBT cert460xW ns).toFinset := checkNodesBT_mem (by decide) cert460xPairs cert460xWOk (buildPoolsBT_sound cert460xSlicesOk) cert460xAutosOk cert460xEmptyOk cert460xBlock3_0Ok
def cert460xNodes3 : List NodeSpec := cert460xBlock3_0
def cert460xBucket3 : BT (List (List Nat)) := buildBucketsBT cert460xW cert460xNodes3
lemma cert460xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert460xG 3 xs.toFinset) cert460xBucket3 := buildBucketsBT_of_mem cert460xBlock3_0Mem
lemma cert460xBound : Lower cert460xR cert460xG 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,128,144),(VAR 7,8,136)]) (by decide +kernel) cert460xBucket3Ok (by decide +kernel)
def cert459xR : List Nat := varsOf 190
def cert459xG : Nat := 0xffffffffffffff00ffffffffffffff00fcf0cc00fcf0cc00fcf0cc00fcf0cc00
def cert459xPos : List Nat := [10,10,14,14,20,20,22,22,26,26,28,28,42,42,52,52,136,136,140,144,146,160,160,162,162,164,164]
def cert459xNeg : List Nat := [2,8,6,12,4,16,6,18,18,24,12,24,34,40,36,48,8,128,12,128,18,32,128,34,130,36,132]
def cert459xMask : Nat := fullMask 27
def cert459xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x19033cf,0x19011c5),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x604ccfc,0x604445c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73f0f,0x52e0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x18cff0,0x108ba0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert459xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert459xW : BT Decor := buildWiresBT 3 cert459xBase cert459xSteps
def cert459xAutoList : List (List (Nat × Nat)) := [[]]
def cert459xAutos : BT (List (Nat × Nat)) := btOfList 1 cert459xAutoList
lemma cert459xPairs : goodPairs cert459xG cert459xPos cert459xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert459xBaseOk : ∀ x ∈ cert459xBase, faithful cert459xPos cert459xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert459xWOk : btAll (fun x => faithful cert459xPos cert459xNeg x ∧ x.1 < 2^256) cert459xW := buildWiresBT_faithful cert459xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert459xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert459xG = cert459xG) cert459xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert459xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 36 0,4),some (subcubeFast 16 4,4),some (subcubeFast 10 0,4),some (subcubeFast 8 2,4)]
def cert459xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert459xSliceList
lemma cert459xSlice0 : Slice cert459xR cert459xG (subcubeFast 36 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert460xR) (qGoal := cert460xG) (by decide +kernel) cert460xBound
lemma cert459xSlice1 : Slice cert459xR cert459xG (subcubeFast 16 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert450xR) (qGoal := cert450xG) (by decide +kernel) cert450xBound
lemma cert459xSlice2 : Slice cert459xR cert459xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert359xR) (qGoal := cert359xG) (by decide +kernel) cert359xBound
lemma cert459xSlice3 : Slice cert459xR cert459xG (subcubeFast 8 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert359xR) (qGoal := cert359xG) (by decide +kernel) cert359xBound
lemma cert459xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert459xR cert459xG p.1 p.2) cert459xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert459xR cert459xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert459xSlice0) (forall_cons (fun _ h => by cases h; exact cert459xSlice1) (forall_cons (fun _ h => by cases h; exact cert459xSlice2) (forall_cons (fun _ h => by cases h; exact cert459xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert459xEmpty : BT (List (List Nat)) := BT.empty
lemma cert459xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert459xG (5 - 1) xs.toFinset) cert459xEmpty := trivial
def cert459xBlock5_0Specs : List PoolSpec := []
def cert459xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert459xW cert459xR cert459xSlices cert459xBlock5_0Specs
def cert459xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert459xBlock5_0Ok : checkNodesBT cert459xW cert459xG cert459xMask cert459xBlock5_0Pools cert459xAutos cert459xEmpty 5 cert459xBlock5_0 = true := by decide +kernel
lemma cert459xBlock5_0Mem : ∀ ns ∈ cert459xBlock5_0, Impossible cert459xG 5 (nodeValsBT cert459xW ns).toFinset := checkNodesBT_mem (by decide) cert459xPairs cert459xWOk (buildPoolsBT_sound cert459xSlicesOk) cert459xAutosOk cert459xEmptyOk cert459xBlock5_0Ok
def cert459xNodes5 : List NodeSpec := cert459xBlock5_0
def cert459xBucket5 : BT (List (List Nat)) := buildBucketsBT cert459xW cert459xNodes5
lemma cert459xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert459xG 5 xs.toFinset) cert459xBucket5 := buildBucketsBT_of_mem cert459xBlock5_0Mem
def cert459xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert459xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert459xW cert459xR cert459xSlices cert459xBlock6_0Specs
def cert459xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert459xBlock6_0Ok : checkNodesBT cert459xW cert459xG cert459xMask cert459xBlock6_0Pools cert459xAutos cert459xBucket5 6 cert459xBlock6_0 = true := by decide +kernel
lemma cert459xBlock6_0Mem : ∀ ns ∈ cert459xBlock6_0, Impossible cert459xG 6 (nodeValsBT cert459xW ns).toFinset := checkNodesBT_mem (by decide) cert459xPairs cert459xWOk (buildPoolsBT_sound cert459xSlicesOk) cert459xAutosOk cert459xBucket5Ok cert459xBlock6_0Ok
def cert459xNodes6 : List NodeSpec := cert459xBlock6_0
def cert459xBucket6 : BT (List (List Nat)) := buildBucketsBT cert459xW cert459xNodes6
lemma cert459xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert459xG 6 xs.toFinset) cert459xBucket6 := buildBucketsBT_of_mem cert459xBlock6_0Mem
lemma cert459xBound : Lower cert459xR cert459xG 7 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 2,16,20),(VAR 3,2,10),(VAR 4,4,20),(VAR 5,128,160),(VAR 7,8,136)]) (by decide +kernel) cert459xBucket6Ok (by decide +kernel)
def cert462xR : List Nat := varsOf 86
def cert462xG : Nat := 0xfcfcfcfcfcfcfcfcf0f00000f0f00000fcfcfcfcfcfcfcfcf0f00000f0f00000
def cert462xPos : List Nat := [20,20,22,22,66,68,68,82]
def cert462xNeg : List Nat := [4,16,6,18,2,4,64,18]
def cert462xMask : Nat := fullMask 8
def cert462xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x9c,0x9c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x6f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def cert462xSteps : List (Nat × Nat × Nat) := []
def cert462xW : BT Decor := buildWiresBT 2 cert462xBase cert462xSteps
def cert462xAutoList : List (List (Nat × Nat)) := [[]]
def cert462xAutos : BT (List (Nat × Nat)) := btOfList 1 cert462xAutoList
lemma cert462xPairs : goodPairs cert462xG cert462xPos cert462xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert462xBaseOk : ∀ x ∈ cert462xBase, faithful cert462xPos cert462xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert462xWOk : btAll (fun x => faithful cert462xPos cert462xNeg x ∧ x.1 < 2^256) cert462xW := buildWiresBT_faithful cert462xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert462xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert462xG = cert462xG) cert462xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert462xSliceList : List (Option (Nat × Nat)) := []
def cert462xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert462xSliceList
lemma cert462xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert462xR cert462xG p.1 p.2) cert462xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert462xR cert462xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert462xEmpty : BT (List (List Nat)) := BT.empty
lemma cert462xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert462xG (3 - 1) xs.toFinset) cert462xEmpty := trivial
def cert462xBlock3_0Specs : List PoolSpec := []
def cert462xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert462xW cert462xR cert462xSlices cert462xBlock3_0Specs
def cert462xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert462xBlock3_0Ok : checkNodesBT cert462xW cert462xG cert462xMask cert462xBlock3_0Pools cert462xAutos cert462xEmpty 3 cert462xBlock3_0 = true := by decide +kernel
lemma cert462xBlock3_0Mem : ∀ ns ∈ cert462xBlock3_0, Impossible cert462xG 3 (nodeValsBT cert462xW ns).toFinset := checkNodesBT_mem (by decide) cert462xPairs cert462xWOk (buildPoolsBT_sound cert462xSlicesOk) cert462xAutosOk cert462xEmptyOk cert462xBlock3_0Ok
def cert462xNodes3 : List NodeSpec := cert462xBlock3_0
def cert462xBucket3 : BT (List (List Nat)) := buildBucketsBT cert462xW cert462xNodes3
lemma cert462xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert462xG 3 xs.toFinset) cert462xBucket3 := buildBucketsBT_of_mem cert462xBlock3_0Mem
lemma cert462xBound : Lower cert462xR cert462xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 2,16,20),(VAR 4,4,20),(VAR 6,2,66)]) (by decide +kernel) cert462xBucket3Ok (by decide +kernel)
def cert463xR : List Nat := varsOf 156
def cert463xG : Nat := 0xffffff00ffffff00ffffff00ffffff00f0f00000f0f00000f0f00000f0f00000
def cert463xPos : List Nat := [20,20,28,28,136,140,144,144]
def cert463xNeg : List Nat := [4,16,12,24,8,12,16,128]
def cert463xMask : Nat := fullMask 8
def cert463xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert463xSteps : List (Nat × Nat × Nat) := []
def cert463xW : BT Decor := buildWiresBT 2 cert463xBase cert463xSteps
def cert463xAutoList : List (List (Nat × Nat)) := [[]]
def cert463xAutos : BT (List (Nat × Nat)) := btOfList 1 cert463xAutoList
lemma cert463xPairs : goodPairs cert463xG cert463xPos cert463xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert463xBaseOk : ∀ x ∈ cert463xBase, faithful cert463xPos cert463xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert463xWOk : btAll (fun x => faithful cert463xPos cert463xNeg x ∧ x.1 < 2^256) cert463xW := buildWiresBT_faithful cert463xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert463xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert463xG = cert463xG) cert463xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert463xSliceList : List (Option (Nat × Nat)) := []
def cert463xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert463xSliceList
lemma cert463xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert463xR cert463xG p.1 p.2) cert463xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert463xR cert463xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert463xEmpty : BT (List (List Nat)) := BT.empty
lemma cert463xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert463xG (3 - 1) xs.toFinset) cert463xEmpty := trivial
def cert463xBlock3_0Specs : List PoolSpec := []
def cert463xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert463xW cert463xR cert463xSlices cert463xBlock3_0Specs
def cert463xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert463xBlock3_0Ok : checkNodesBT cert463xW cert463xG cert463xMask cert463xBlock3_0Pools cert463xAutos cert463xEmpty 3 cert463xBlock3_0 = true := by decide +kernel
lemma cert463xBlock3_0Mem : ∀ ns ∈ cert463xBlock3_0, Impossible cert463xG 3 (nodeValsBT cert463xW ns).toFinset := checkNodesBT_mem (by decide) cert463xPairs cert463xWOk (buildPoolsBT_sound cert463xSlicesOk) cert463xAutosOk cert463xEmptyOk cert463xBlock3_0Ok
def cert463xNodes3 : List NodeSpec := cert463xBlock3_0
def cert463xBucket3 : BT (List (List Nat)) := buildBucketsBT cert463xW cert463xNodes3
lemma cert463xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert463xG 3 xs.toFinset) cert463xBucket3 := buildBucketsBT_of_mem cert463xBlock3_0Mem
lemma cert463xBound : Lower cert463xR cert463xG 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 3,128,136),(VAR 4,4,20),(VAR 7,8,136)]) (by decide +kernel) cert463xBucket3Ok (by decide +kernel)
def cert461xR : List Nat := varsOf 222
def cert461xG : Nat := 0xfffffffcfffffffcffffff00ffffff00fcfcfcfcfcfcfcfcfcf0cc00fcf0cc00
def cert461xPos : List Nat := [10,10,10,10,10,14,14,20,20,20,22,22,26,26,28,28,66,66,66,66,68,68,68,76,82,136,136,136,140,144,144,146,194,194,196,200,200,208]
def cert461xNeg : List Nat := [2,6,8,12,18,6,12,4,6,16,6,18,18,24,12,24,2,18,64,130,4,12,64,12,18,8,12,128,12,18,128,18,130,192,192,72,192,192]
def cert461xMask : Nat := fullMask 38
def cert461xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3810f3c7f,0x1a10b1d33),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x410f0cfe0,0x14b045ea),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x181e80f07f,0x816a0e04c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x20e100ff80,0xa102ba10),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3748080000)]
def cert461xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,6,4),(1,0,3),(1,0,5),(3,2,9),(1,1,2),(1,1,5),(3,3,12),(1,2,3),(2,14,5),(1,2,4),(3,0,16),(1,3,4),(3,1,18),(1,4,5)]
def cert461xW : BT Decor := buildWiresBT 5 cert461xBase cert461xSteps
def cert461xAutoList : List (List (Nat × Nat)) := [[]]
def cert461xAutos : BT (List (Nat × Nat)) := btOfList 1 cert461xAutoList
lemma cert461xPairs : goodPairs cert461xG cert461xPos cert461xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert461xBaseOk : ∀ x ∈ cert461xBase, faithful cert461xPos cert461xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert461xWOk : btAll (fun x => faithful cert461xPos cert461xNeg x ∧ x.1 < 2^256) cert461xW := buildWiresBT_faithful cert461xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert461xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert461xG = cert461xG) cert461xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert461xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 144 0,4),some (subcubeFast 136 0,4),some (subcubeFast 68 0,4),some (subcubeFast 66 0,4),some (subcubeFast 20 0,4),some (subcubeFast 10 0,4)]
def cert461xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert461xSliceList
lemma cert461xSlice0 : Slice cert461xR cert461xG (subcubeFast 144 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert458xR) (qGoal := cert458xG) (by decide +kernel) cert458xBound
lemma cert461xSlice1 : Slice cert461xR cert461xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert462xR) (qGoal := cert462xG) (by decide +kernel) cert462xBound
lemma cert461xSlice2 : Slice cert461xR cert461xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert460xR) (qGoal := cert460xG) (by decide +kernel) cert460xBound
lemma cert461xSlice3 : Slice cert461xR cert461xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert463xR) (qGoal := cert463xG) (by decide +kernel) cert463xBound
lemma cert461xSlice4 : Slice cert461xR cert461xG (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert451xR) (qGoal := cert451xG) (by decide +kernel) cert451xBound
lemma cert461xSlice5 : Slice cert461xR cert461xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert455xR) (qGoal := cert455xG) (by decide +kernel) cert455xBound
lemma cert461xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert461xR cert461xG p.1 p.2) cert461xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert461xR cert461xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert461xSlice0) (forall_cons (fun _ h => by cases h; exact cert461xSlice1) (forall_cons (fun _ h => by cases h; exact cert461xSlice2) (forall_cons (fun _ h => by cases h; exact cert461xSlice3) (forall_cons (fun _ h => by cases h; exact cert461xSlice4) (forall_cons (fun _ h => by cases h; exact cert461xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert461xEmpty : BT (List (List Nat)) := BT.empty
lemma cert461xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert461xG (5 - 1) xs.toFinset) cert461xEmpty := trivial
def cert461xBlock5_0Specs : List PoolSpec := []
def cert461xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert461xW cert461xR cert461xSlices cert461xBlock5_0Specs
def cert461xBlock5_0 : List NodeSpec := [([15,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([13,0,1,2,4,5],[],[])]
lemma cert461xBlock5_0Ok : checkNodesBT cert461xW cert461xG cert461xMask cert461xBlock5_0Pools cert461xAutos cert461xEmpty 5 cert461xBlock5_0 = true := by decide +kernel
lemma cert461xBlock5_0Mem : ∀ ns ∈ cert461xBlock5_0, Impossible cert461xG 5 (nodeValsBT cert461xW ns).toFinset := checkNodesBT_mem (by decide) cert461xPairs cert461xWOk (buildPoolsBT_sound cert461xSlicesOk) cert461xAutosOk cert461xEmptyOk cert461xBlock5_0Ok
def cert461xBlock5_1Specs : List PoolSpec := []
def cert461xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert461xW cert461xR cert461xSlices cert461xBlock5_1Specs
def cert461xBlock5_1 : List NodeSpec := [([10,0,1,3,4,5],[],[]),([19,0,2,3,4,5],[],[]),([17,1,2,3,4,5],[],[])]
lemma cert461xBlock5_1Ok : checkNodesBT cert461xW cert461xG cert461xMask cert461xBlock5_1Pools cert461xAutos cert461xEmpty 5 cert461xBlock5_1 = true := by decide +kernel
lemma cert461xBlock5_1Mem : ∀ ns ∈ cert461xBlock5_1, Impossible cert461xG 5 (nodeValsBT cert461xW ns).toFinset := checkNodesBT_mem (by decide) cert461xPairs cert461xWOk (buildPoolsBT_sound cert461xSlicesOk) cert461xAutosOk cert461xEmptyOk cert461xBlock5_1Ok
def cert461xNodes5 : List NodeSpec := cert461xBlock5_0 ++ cert461xBlock5_1
def cert461xBucket5 : BT (List (List Nat)) := buildBucketsBT cert461xW cert461xNodes5
lemma cert461xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert461xG 5 xs.toFinset) cert461xBucket5 := buildBucketsBT_of_mem (forall_append cert461xBlock5_0Mem cert461xBlock5_1Mem)
def cert461xBlock6_0Specs : List PoolSpec := [(2,[])]
def cert461xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert461xW cert461xR cert461xSlices cert461xBlock6_0Specs
def cert461xBlock6_0 : List NodeSpec := [([0,1,6,2,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma cert461xBlock6_0Ok : checkNodesBT cert461xW cert461xG cert461xMask cert461xBlock6_0Pools cert461xAutos cert461xBucket5 6 cert461xBlock6_0 = true := by decide +kernel
lemma cert461xBlock6_0Mem : ∀ ns ∈ cert461xBlock6_0, Impossible cert461xG 6 (nodeValsBT cert461xW ns).toFinset := checkNodesBT_mem (by decide) cert461xPairs cert461xWOk (buildPoolsBT_sound cert461xSlicesOk) cert461xAutosOk cert461xBucket5Ok cert461xBlock6_0Ok
def cert461xBlock6_1Specs : List PoolSpec := [(2,[]),(0,[]),(3,[])]
def cert461xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert461xW cert461xR cert461xSlices cert461xBlock6_1Specs
def cert461xBlock6_1 : List NodeSpec := [([0,1,2,3,14,4,5],[1],[0]),([0,1,2,3,4,16,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma cert461xBlock6_1Ok : checkNodesBT cert461xW cert461xG cert461xMask cert461xBlock6_1Pools cert461xAutos cert461xBucket5 6 cert461xBlock6_1 = true := by decide +kernel
lemma cert461xBlock6_1Mem : ∀ ns ∈ cert461xBlock6_1, Impossible cert461xG 6 (nodeValsBT cert461xW ns).toFinset := checkNodesBT_mem (by decide) cert461xPairs cert461xWOk (buildPoolsBT_sound cert461xSlicesOk) cert461xAutosOk cert461xBucket5Ok cert461xBlock6_1Ok
def cert461xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert461xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert461xW cert461xR cert461xSlices cert461xBlock6_2Specs
def cert461xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,12],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma cert461xBlock6_2Ok : checkNodesBT cert461xW cert461xG cert461xMask cert461xBlock6_2Pools cert461xAutos cert461xBucket5 6 cert461xBlock6_2 = true := by decide +kernel
lemma cert461xBlock6_2Mem : ∀ ns ∈ cert461xBlock6_2, Impossible cert461xG 6 (nodeValsBT cert461xW ns).toFinset := checkNodesBT_mem (by decide) cert461xPairs cert461xWOk (buildPoolsBT_sound cert461xSlicesOk) cert461xAutosOk cert461xBucket5Ok cert461xBlock6_2Ok
def cert461xNodes6 : List NodeSpec := cert461xBlock6_0 ++ cert461xBlock6_1 ++ cert461xBlock6_2
def cert461xBucket6 : BT (List (List Nat)) := buildBucketsBT cert461xW cert461xNodes6
lemma cert461xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert461xG 6 xs.toFinset) cert461xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert461xBlock6_0Mem cert461xBlock6_1Mem) cert461xBlock6_2Mem)
def cert461xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(0,[]),(3,[]),(5,[]),(4,[])]
def cert461xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert461xW cert461xR cert461xSlices cert461xBlock7_0Specs
def cert461xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert461xBlock7_0Ok : checkNodesBT cert461xW cert461xG cert461xMask cert461xBlock7_0Pools cert461xAutos cert461xBucket6 7 cert461xBlock7_0 = true := by decide +kernel
lemma cert461xBlock7_0Mem : ∀ ns ∈ cert461xBlock7_0, Impossible cert461xG 7 (nodeValsBT cert461xW ns).toFinset := checkNodesBT_mem (by decide) cert461xPairs cert461xWOk (buildPoolsBT_sound cert461xSlicesOk) cert461xAutosOk cert461xBucket6Ok cert461xBlock7_0Ok
def cert461xNodes7 : List NodeSpec := cert461xBlock7_0
def cert461xBucket7 : BT (List (List Nat)) := buildBucketsBT cert461xW cert461xNodes7
lemma cert461xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert461xG 7 xs.toFinset) cert461xBucket7 := buildBucketsBT_of_mem cert461xBlock7_0Mem
lemma cert461xBound : Lower cert461xR cert461xG 8 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 2,16,20),(VAR 3,2,10),(VAR 4,4,20),(VAR 6,2,66),(VAR 7,8,136)]) (by decide +kernel) cert461xBucket7Ok (by decide +kernel)
def cert464xR := varsOf 252
def cert464xG : Nat := 0xffffffffffffffffffffffffffffff00fffffffffffffffffff0ff00fff0ff00
lemma cert464xBound : Lower cert464xR cert464xG 6 := lift_of (z := 72) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 6,0,64)]) (by decide +kernel) cert359xBound
def cert465xR := varsOf 250
def cert465xG : Nat := 0xffffffffffffffffffffffffffffff00ffffffffffffffffffffcc00ffffcc00
lemma cert465xBound : Lower cert465xR cert465xG 6 := lift_of (z := 80) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 6,0,64)]) (by decide +kernel) cert450xBound
def cert466xR := varsOf 246
def cert466xG : Nat := 0xfffffffffffffffffffffffffffffffffffffffffcfcfcfcfcfcccccfcfccccc
lemma cert466xBound : Lower cert466xR cert466xG 6 := lift_of (z := 130) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 7,0,128)]) (by decide +kernel) cert454xBound
def cert467xR := varsOf 238
def cert467xG : Nat := 0xfffffffffffffffffffffffffffffffffffffffffcfcfcfcfcf0fcf0fcf0fcf0
lemma cert467xBound : Lower cert467xR cert467xG 6 := lift_of (z := 132) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 7,0,128)]) (by decide +kernel) cert449xBound
def cert447xR : List Nat := varsOf 254
def cert447xG : Nat := 0xfffffffffffffffcffffffffffffff00fffffffffcfcfcfcfcf0cc00fcf0cc00
lemma cert447xBound : Lower cert447xR cert447xG 11 := carry_of (swaps := [(2, 3)]) (roots2 := SevenTheta.cert0xR) (T2 := SevenTheta.cert0xG) (by decide +kernel) SevenTheta.cert0xBound
def cert446xR := varsOf 255
def cert446xG : Nat := 0xfffffffffffffffeffffffffffffffaafffffffffcfcfcfcfcf0cc00fcf0cc00
lemma cert446xBound : Lower cert446xR cert446xG 12 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,128,129)]) (by decide +kernel) cert447xBound
namespace Graph28
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 7) || (x 1 && x 3) || (x 1 && x 6) || (x 2 && x 4) || (x 2 && x 6) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[8,4]⟩,⟨.and,[7,9]⟩,⟨.or,[3,6]⟩,⟨.and,[1,11]⟩,⟨.or,[4,6]⟩,⟨.and,[2,13]⟩,⟨.or,[6,7]⟩,⟨.and,[5,15]⟩,⟨.or,[10,12]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩

theorem upperSize : upperCircuit.size = 12 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert446xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    12 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert446xG ≠ 0 := by decide
  have hlt : cert446xG < 2^256 := by decide
  have hbit : cert446xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert446xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert446xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 12 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph28
end Frontier
