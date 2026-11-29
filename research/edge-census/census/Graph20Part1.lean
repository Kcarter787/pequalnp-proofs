import Theta233Lower
import Graph20Part0
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert302xNodes3 : List NodeSpec := cert302xBlock3_0
def cert302xBucket3 : BT (List (List Nat)) := buildBucketsBT cert302xW cert302xNodes3
lemma cert302xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert302xG 3 xs.toFinset) cert302xBucket3 := buildBucketsBT_of_mem cert302xBlock3_0Mem
lemma cert302xBound : Lower cert302xR cert302xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,128,136),(VAR 4,2,18),(VAR 7,8,136)]) (by decide +kernel) cert302xBucket3Ok (by decide +kernel)
def cert303xR : List Nat := varsOf 202
def cert303xG : Nat := 0xffccffccffccffccff00ff00ff00ff00ffccffccffccffcc0000000000000000
def cert303xPos : List Nat := [66,66,72,72,136,138,138,194]
def cert303xNeg : List Nat := [2,64,8,64,8,10,130,130]
def cert303xMask : Nat := fullMask 8
def cert303xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xe3,0xe1),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert303xSteps : List (Nat × Nat × Nat) := []
def cert303xW : BT Decor := buildWiresBT 2 cert303xBase cert303xSteps
def cert303xAutoList : List (List (Nat × Nat)) := [[]]
def cert303xAutos : BT (List (Nat × Nat)) := btOfList 1 cert303xAutoList
lemma cert303xPairs : goodPairs cert303xG cert303xPos cert303xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert303xBaseOk : ∀ x ∈ cert303xBase, faithful cert303xPos cert303xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert303xWOk : btAll (fun x => faithful cert303xPos cert303xNeg x ∧ x.1 < 2^256) cert303xW := buildWiresBT_faithful cert303xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert303xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert303xG = cert303xG) cert303xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert303xSliceList : List (Option (Nat × Nat)) := []
def cert303xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert303xSliceList
lemma cert303xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert303xR cert303xG p.1 p.2) cert303xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert303xR cert303xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert303xEmpty : BT (List (List Nat)) := BT.empty
lemma cert303xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert303xG (3 - 1) xs.toFinset) cert303xEmpty := trivial
def cert303xBlock3_0Specs : List PoolSpec := []
def cert303xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert303xW cert303xR cert303xSlices cert303xBlock3_0Specs
def cert303xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert303xBlock3_0Ok : checkNodesBT cert303xW cert303xG cert303xMask cert303xBlock3_0Pools cert303xAutos cert303xEmpty 3 cert303xBlock3_0 = true := by decide +kernel
lemma cert303xBlock3_0Mem : ∀ ns ∈ cert303xBlock3_0, Impossible cert303xG 3 (nodeValsBT cert303xW ns).toFinset := checkNodesBT_mem (by decide) cert303xPairs cert303xWOk (buildPoolsBT_sound cert303xSlicesOk) cert303xAutosOk cert303xEmptyOk cert303xBlock3_0Ok
def cert303xNodes3 : List NodeSpec := cert303xBlock3_0
def cert303xBucket3 : BT (List (List Nat)) := buildBucketsBT cert303xW cert303xNodes3
lemma cert303xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert303xG 3 xs.toFinset) cert303xBucket3 := buildBucketsBT_of_mem cert303xBlock3_0Mem
lemma cert303xBound : Lower cert303xR cert303xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 3,64,72),(VAR 6,2,66),(VAR 7,8,136)]) (by decide +kernel) cert303xBucket3Ok (by decide +kernel)
def cert304xR : List Nat := varsOf 210
def cert304xG : Nat := 0xffffccccffffccccffff0000ffff0000cccccccccccccccccccc0000cccc0000
def cert304xPos : List Nat := [18,18,66,66,194,194,208]
def cert304xNeg : List Nat := [2,16,2,64,130,192,192]
def cert304xMask : Nat := fullMask 7
def cert304xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert304xSteps : List (Nat × Nat × Nat) := []
def cert304xW : BT Decor := buildWiresBT 2 cert304xBase cert304xSteps
def cert304xAutoList : List (List (Nat × Nat)) := [[]]
def cert304xAutos : BT (List (Nat × Nat)) := btOfList 1 cert304xAutoList
lemma cert304xPairs : goodPairs cert304xG cert304xPos cert304xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert304xBaseOk : ∀ x ∈ cert304xBase, faithful cert304xPos cert304xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert304xWOk : btAll (fun x => faithful cert304xPos cert304xNeg x ∧ x.1 < 2^256) cert304xW := buildWiresBT_faithful cert304xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert304xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert304xG = cert304xG) cert304xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert304xSliceList : List (Option (Nat × Nat)) := []
def cert304xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert304xSliceList
lemma cert304xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert304xR cert304xG p.1 p.2) cert304xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert304xR cert304xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert304xEmpty : BT (List (List Nat)) := BT.empty
lemma cert304xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert304xG (3 - 1) xs.toFinset) cert304xEmpty := trivial
def cert304xBlock3_0Specs : List PoolSpec := []
def cert304xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert304xW cert304xR cert304xSlices cert304xBlock3_0Specs
def cert304xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert304xBlock3_0Ok : checkNodesBT cert304xW cert304xG cert304xMask cert304xBlock3_0Pools cert304xAutos cert304xEmpty 3 cert304xBlock3_0 = true := by decide +kernel
lemma cert304xBlock3_0Mem : ∀ ns ∈ cert304xBlock3_0, Impossible cert304xG 3 (nodeValsBT cert304xW ns).toFinset := checkNodesBT_mem (by decide) cert304xPairs cert304xWOk (buildPoolsBT_sound cert304xSlicesOk) cert304xAutosOk cert304xEmptyOk cert304xBlock3_0Ok
def cert304xNodes3 : List NodeSpec := cert304xBlock3_0
def cert304xBucket3 : BT (List (List Nat)) := buildBucketsBT cert304xW cert304xNodes3
lemma cert304xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert304xG 3 xs.toFinset) cert304xBucket3 := buildBucketsBT_of_mem cert304xBlock3_0Mem
lemma cert304xBound : Lower cert304xR cert304xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 6,2,66),(VAR 7,16,144)]) (by decide +kernel) cert304xBucket3Ok (by decide +kernel)
def cert305xR : List Nat := varsOf 216
def cert305xG : Nat := 0xffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff000000000000000000
def cert305xPos : List Nat := [72,72,88,88,136,136,144,208]
def cert305xNeg : List Nat := [8,64,24,80,8,128,16,80]
def cert305xMask : Nat := fullMask 8
def cert305xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcc,0xcc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x20)]
def cert305xSteps : List (Nat × Nat × Nat) := []
def cert305xW : BT Decor := buildWiresBT 2 cert305xBase cert305xSteps
def cert305xAutoList : List (List (Nat × Nat)) := [[]]
def cert305xAutos : BT (List (Nat × Nat)) := btOfList 1 cert305xAutoList
lemma cert305xPairs : goodPairs cert305xG cert305xPos cert305xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert305xBaseOk : ∀ x ∈ cert305xBase, faithful cert305xPos cert305xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert305xWOk : btAll (fun x => faithful cert305xPos cert305xNeg x ∧ x.1 < 2^256) cert305xW := buildWiresBT_faithful cert305xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert305xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert305xG = cert305xG) cert305xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert305xSliceList : List (Option (Nat × Nat)) := []
def cert305xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert305xSliceList
lemma cert305xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert305xR cert305xG p.1 p.2) cert305xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert305xR cert305xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert305xEmpty : BT (List (List Nat)) := BT.empty
lemma cert305xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert305xG (3 - 1) xs.toFinset) cert305xEmpty := trivial
def cert305xBlock3_0Specs : List PoolSpec := []
def cert305xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert305xW cert305xR cert305xSlices cert305xBlock3_0Specs
def cert305xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert305xBlock3_0Ok : checkNodesBT cert305xW cert305xG cert305xMask cert305xBlock3_0Pools cert305xAutos cert305xEmpty 3 cert305xBlock3_0 = true := by decide +kernel
lemma cert305xBlock3_0Mem : ∀ ns ∈ cert305xBlock3_0, Impossible cert305xG 3 (nodeValsBT cert305xW ns).toFinset := checkNodesBT_mem (by decide) cert305xPairs cert305xWOk (buildPoolsBT_sound cert305xSlicesOk) cert305xAutosOk cert305xEmptyOk cert305xBlock3_0Ok
def cert305xNodes3 : List NodeSpec := cert305xBlock3_0
def cert305xBucket3 : BT (List (List Nat)) := buildBucketsBT cert305xW cert305xNodes3
lemma cert305xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert305xG 3 xs.toFinset) cert305xBucket3 := buildBucketsBT_of_mem cert305xBlock3_0Mem
lemma cert305xBound : Lower cert305xR cert305xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 4,128,144),(VAR 6,8,72),(VAR 7,8,136)]) (by decide +kernel) cert305xBucket3Ok (by decide +kernel)
def cert300xR : List Nat := varsOf 218
def cert300xG : Nat := 0xffffffccffffffccffffff00ffffff00ffccffccffccffcccccc0000cccc0000
def cert300xPos : List Nat := [18,18,18,18,18,26,26,66,66,66,66,66,72,72,72,72,88,88,136,136,136,138,138,144,144,144,194,194,208,208]
def cert300xNeg : List Nat := [2,10,16,24,130,10,24,2,10,64,80,130,8,10,24,64,24,80,8,10,128,10,130,16,24,128,130,192,80,192]
def cert300xMask : Nat := fullMask 30
def cert300xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc600fff,0x46829b3),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7ff060,0x12d716a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3383007f,0x1183444c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3c03ff80,0x38028600),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc0000,0x2e500810)]
def cert300xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,3),(1,0,2),(1,0,3),(1,0,4),(3,2,9),(1,1,2),(2,11,4),(1,1,3),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(1,3,4),(3,1,18)]
def cert300xW : BT Decor := buildWiresBT 5 cert300xBase cert300xSteps
def cert300xAutoList : List (List (Nat × Nat)) := [[]]
def cert300xAutos : BT (List (Nat × Nat)) := btOfList 1 cert300xAutoList
lemma cert300xPairs : goodPairs cert300xG cert300xPos cert300xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert300xBaseOk : ∀ x ∈ cert300xBase, faithful cert300xPos cert300xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert300xWOk : btAll (fun x => faithful cert300xPos cert300xNeg x ∧ x.1 < 2^256) cert300xW := buildWiresBT_faithful cert300xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert300xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert300xG = cert300xG) cert300xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert300xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4),some (subcubeFast 2 0,4)]
def cert300xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert300xSliceList
lemma cert300xSlice0 : Slice cert300xR cert300xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert301xR) (qGoal := cert301xG) (by decide +kernel) cert301xBound
lemma cert300xSlice1 : Slice cert300xR cert300xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert302xR) (qGoal := cert302xG) (by decide +kernel) cert302xBound
lemma cert300xSlice2 : Slice cert300xR cert300xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert303xR) (qGoal := cert303xG) (by decide +kernel) cert303xBound
lemma cert300xSlice3 : Slice cert300xR cert300xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert304xR) (qGoal := cert304xG) (by decide +kernel) cert304xBound
lemma cert300xSlice4 : Slice cert300xR cert300xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert305xR) (qGoal := cert305xG) (by decide +kernel) cert305xBound
lemma cert300xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert300xR cert300xG p.1 p.2) cert300xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert300xR cert300xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert300xSlice0) (forall_cons (fun _ h => by cases h; exact cert300xSlice1) (forall_cons (fun _ h => by cases h; exact cert300xSlice2) (forall_cons (fun _ h => by cases h; exact cert300xSlice3) (forall_cons (fun _ h => by cases h; exact cert300xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert300xEmpty : BT (List (List Nat)) := BT.empty
lemma cert300xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert300xG (4 - 1) xs.toFinset) cert300xEmpty := trivial
def cert300xBlock4_0Specs : List PoolSpec := []
def cert300xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert300xW cert300xR cert300xSlices cert300xBlock4_0Specs
def cert300xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([6,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert300xBlock4_0Ok : checkNodesBT cert300xW cert300xG cert300xMask cert300xBlock4_0Pools cert300xAutos cert300xEmpty 4 cert300xBlock4_0 = true := by decide +kernel
lemma cert300xBlock4_0Mem : ∀ ns ∈ cert300xBlock4_0, Impossible cert300xG 4 (nodeValsBT cert300xW ns).toFinset := checkNodesBT_mem (by decide) cert300xPairs cert300xWOk (buildPoolsBT_sound cert300xSlicesOk) cert300xAutosOk cert300xEmptyOk cert300xBlock4_0Ok
def cert300xBlock4_1Specs : List PoolSpec := []
def cert300xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert300xW cert300xR cert300xSlices cert300xBlock4_1Specs
def cert300xBlock4_1 : List NodeSpec := [([19,0,2,3,4],[],[]),([16,1,2,3,4],[],[])]
lemma cert300xBlock4_1Ok : checkNodesBT cert300xW cert300xG cert300xMask cert300xBlock4_1Pools cert300xAutos cert300xEmpty 4 cert300xBlock4_1 = true := by decide +kernel
lemma cert300xBlock4_1Mem : ∀ ns ∈ cert300xBlock4_1, Impossible cert300xG 4 (nodeValsBT cert300xW ns).toFinset := checkNodesBT_mem (by decide) cert300xPairs cert300xWOk (buildPoolsBT_sound cert300xSlicesOk) cert300xAutosOk cert300xEmptyOk cert300xBlock4_1Ok
def cert300xNodes4 : List NodeSpec := cert300xBlock4_0 ++ cert300xBlock4_1
def cert300xBucket4 : BT (List (List Nat)) := buildBucketsBT cert300xW cert300xNodes4
lemma cert300xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert300xG 4 xs.toFinset) cert300xBucket4 := buildBucketsBT_of_mem (forall_append cert300xBlock4_0Mem cert300xBlock4_1Mem)
def cert300xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert300xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert300xW cert300xR cert300xSlices cert300xBlock5_0Specs
def cert300xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[1],[0])]
lemma cert300xBlock5_0Ok : checkNodesBT cert300xW cert300xG cert300xMask cert300xBlock5_0Pools cert300xAutos cert300xBucket4 5 cert300xBlock5_0 = true := by decide +kernel
lemma cert300xBlock5_0Mem : ∀ ns ∈ cert300xBlock5_0, Impossible cert300xG 5 (nodeValsBT cert300xW ns).toFinset := checkNodesBT_mem (by decide) cert300xPairs cert300xWOk (buildPoolsBT_sound cert300xSlicesOk) cert300xAutosOk cert300xBucket4Ok cert300xBlock5_0Ok
def cert300xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert300xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert300xW cert300xR cert300xSlices cert300xBlock5_1Specs
def cert300xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[],[]),([0,1,2,3,15,4],[0],[0])]
lemma cert300xBlock5_1Ok : checkNodesBT cert300xW cert300xG cert300xMask cert300xBlock5_1Pools cert300xAutos cert300xBucket4 5 cert300xBlock5_1 = true := by decide +kernel
lemma cert300xBlock5_1Mem : ∀ ns ∈ cert300xBlock5_1, Impossible cert300xG 5 (nodeValsBT cert300xW ns).toFinset := checkNodesBT_mem (by decide) cert300xPairs cert300xWOk (buildPoolsBT_sound cert300xSlicesOk) cert300xAutosOk cert300xBucket4Ok cert300xBlock5_1Ok
def cert300xBlock5_2Specs : List PoolSpec := [(2,[])]
def cert300xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert300xW cert300xR cert300xSlices cert300xBlock5_2Specs
def cert300xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert300xBlock5_2Ok : checkNodesBT cert300xW cert300xG cert300xMask cert300xBlock5_2Pools cert300xAutos cert300xBucket4 5 cert300xBlock5_2 = true := by decide +kernel
lemma cert300xBlock5_2Mem : ∀ ns ∈ cert300xBlock5_2, Impossible cert300xG 5 (nodeValsBT cert300xW ns).toFinset := checkNodesBT_mem (by decide) cert300xPairs cert300xWOk (buildPoolsBT_sound cert300xSlicesOk) cert300xAutosOk cert300xBucket4Ok cert300xBlock5_2Ok
def cert300xBlock5_3Specs : List PoolSpec := [(3,[])]
def cert300xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert300xW cert300xR cert300xSlices cert300xBlock5_3Specs
def cert300xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert300xBlock5_3Ok : checkNodesBT cert300xW cert300xG cert300xMask cert300xBlock5_3Pools cert300xAutos cert300xBucket4 5 cert300xBlock5_3 = true := by decide +kernel
lemma cert300xBlock5_3Mem : ∀ ns ∈ cert300xBlock5_3, Impossible cert300xG 5 (nodeValsBT cert300xW ns).toFinset := checkNodesBT_mem (by decide) cert300xPairs cert300xWOk (buildPoolsBT_sound cert300xSlicesOk) cert300xAutosOk cert300xBucket4Ok cert300xBlock5_3Ok
def cert300xNodes5 : List NodeSpec := cert300xBlock5_0 ++ cert300xBlock5_1 ++ cert300xBlock5_2 ++ cert300xBlock5_3
def cert300xBucket5 : BT (List (List Nat)) := buildBucketsBT cert300xW cert300xNodes5
lemma cert300xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert300xG 5 xs.toFinset) cert300xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert300xBlock5_0Mem cert300xBlock5_1Mem) cert300xBlock5_2Mem) cert300xBlock5_3Mem)
def cert300xBlock6_0Specs : List PoolSpec := [(1,[]),(2,[]),(0,[]),(4,[]),(3,[])]
def cert300xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert300xW cert300xR cert300xSlices cert300xBlock6_0Specs
def cert300xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert300xBlock6_0Ok : checkNodesBT cert300xW cert300xG cert300xMask cert300xBlock6_0Pools cert300xAutos cert300xBucket5 6 cert300xBlock6_0 = true := by decide +kernel
lemma cert300xBlock6_0Mem : ∀ ns ∈ cert300xBlock6_0, Impossible cert300xG 6 (nodeValsBT cert300xW ns).toFinset := checkNodesBT_mem (by decide) cert300xPairs cert300xWOk (buildPoolsBT_sound cert300xSlicesOk) cert300xAutosOk cert300xBucket5Ok cert300xBlock6_0Ok
def cert300xNodes6 : List NodeSpec := cert300xBlock6_0
def cert300xBucket6 : BT (List (List Nat)) := buildBucketsBT cert300xW cert300xNodes6
lemma cert300xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert300xG 6 xs.toFinset) cert300xBucket6 := buildBucketsBT_of_mem cert300xBlock6_0Mem
lemma cert300xBound : Lower cert300xR cert300xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,64,72),(VAR 4,2,18),(VAR 6,2,66),(VAR 7,8,136)]) (by decide +kernel) cert300xBucket6Ok (by decide +kernel)
def cert299xR := varsOf 219
def cert299xG : Nat := 0xffffffccffffffccffffff00ffffff00ffeeffccffeeffcceeee0000eeee0000
lemma cert299xBound : Lower cert299xR cert299xG 8 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,16,17)]) (by decide +kernel) cert300xBound
def cert306xR := varsOf 222
def cert306xG : Nat := 0xfffffffcfffffffcfffffff0fffffff0ffccffccffccffcccccc0000cccc0000
lemma cert306xBound : Lower cert306xR cert306xG 8 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,128,132)]) (by decide +kernel) cert300xBound
def cert309xR : List Nat := varsOf 108
def cert309xG : Nat := 0xffffffffff00ff00f0f0f0f000000000ffffffffff00ff00f0f0f0f000000000
def cert309xPos : List Nat := [36,36,44,44,72,76,96,96]
def cert309xNeg : List Nat := [4,32,12,40,8,12,32,64]
def cert309xMask : Nat := fullMask 8
def cert309xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def cert309xSteps : List (Nat × Nat × Nat) := []
def cert309xW : BT Decor := buildWiresBT 2 cert309xBase cert309xSteps
def cert309xAutoList : List (List (Nat × Nat)) := [[]]
def cert309xAutos : BT (List (Nat × Nat)) := btOfList 1 cert309xAutoList
lemma cert309xPairs : goodPairs cert309xG cert309xPos cert309xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert309xBaseOk : ∀ x ∈ cert309xBase, faithful cert309xPos cert309xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert309xWOk : btAll (fun x => faithful cert309xPos cert309xNeg x ∧ x.1 < 2^256) cert309xW := buildWiresBT_faithful cert309xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert309xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert309xG = cert309xG) cert309xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert309xSliceList : List (Option (Nat × Nat)) := []
def cert309xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert309xSliceList
lemma cert309xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert309xR cert309xG p.1 p.2) cert309xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert309xR cert309xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert309xEmpty : BT (List (List Nat)) := BT.empty
lemma cert309xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert309xG (3 - 1) xs.toFinset) cert309xEmpty := trivial
def cert309xBlock3_0Specs : List PoolSpec := []
def cert309xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert309xW cert309xR cert309xSlices cert309xBlock3_0Specs
def cert309xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert309xBlock3_0Ok : checkNodesBT cert309xW cert309xG cert309xMask cert309xBlock3_0Pools cert309xAutos cert309xEmpty 3 cert309xBlock3_0 = true := by decide +kernel
lemma cert309xBlock3_0Mem : ∀ ns ∈ cert309xBlock3_0, Impossible cert309xG 3 (nodeValsBT cert309xW ns).toFinset := checkNodesBT_mem (by decide) cert309xPairs cert309xWOk (buildPoolsBT_sound cert309xSlicesOk) cert309xAutosOk cert309xEmptyOk cert309xBlock3_0Ok
def cert309xNodes3 : List NodeSpec := cert309xBlock3_0
def cert309xBucket3 : BT (List (List Nat)) := buildBucketsBT cert309xW cert309xNodes3
lemma cert309xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert309xG 3 xs.toFinset) cert309xBucket3 := buildBucketsBT_of_mem cert309xBlock3_0Mem
lemma cert309xBound : Lower cert309xR cert309xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 3,64,72),(VAR 5,4,36),(VAR 6,8,72)]) (by decide +kernel) cert309xBucket3Ok (by decide +kernel)
def cert310xR : List Nat := varsOf 172
def cert310xG : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f000000000f0f0f0f000000000
def cert310xPos : List Nat := [36,36,44,44,132,132,136,168]
def cert310xNeg : List Nat := [4,32,12,40,4,128,8,40]
def cert310xMask : Nat := fullMask 8
def cert310xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcc,0xcc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x20)]
def cert310xSteps : List (Nat × Nat × Nat) := []
def cert310xW : BT Decor := buildWiresBT 2 cert310xBase cert310xSteps
def cert310xAutoList : List (List (Nat × Nat)) := [[]]
def cert310xAutos : BT (List (Nat × Nat)) := btOfList 1 cert310xAutoList
lemma cert310xPairs : goodPairs cert310xG cert310xPos cert310xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert310xBaseOk : ∀ x ∈ cert310xBase, faithful cert310xPos cert310xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert310xWOk : btAll (fun x => faithful cert310xPos cert310xNeg x ∧ x.1 < 2^256) cert310xW := buildWiresBT_faithful cert310xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert310xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert310xG = cert310xG) cert310xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert310xSliceList : List (Option (Nat × Nat)) := []
def cert310xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert310xSliceList
lemma cert310xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert310xR cert310xG p.1 p.2) cert310xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert310xR cert310xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert310xEmpty : BT (List (List Nat)) := BT.empty
lemma cert310xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert310xG (3 - 1) xs.toFinset) cert310xEmpty := trivial
def cert310xBlock3_0Specs : List PoolSpec := []
def cert310xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert310xW cert310xR cert310xSlices cert310xBlock3_0Specs
def cert310xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert310xBlock3_0Ok : checkNodesBT cert310xW cert310xG cert310xMask cert310xBlock3_0Pools cert310xAutos cert310xEmpty 3 cert310xBlock3_0 = true := by decide +kernel
lemma cert310xBlock3_0Mem : ∀ ns ∈ cert310xBlock3_0, Impossible cert310xG 3 (nodeValsBT cert310xW ns).toFinset := checkNodesBT_mem (by decide) cert310xPairs cert310xWOk (buildPoolsBT_sound cert310xSlicesOk) cert310xAutosOk cert310xEmptyOk cert310xBlock3_0Ok
def cert310xNodes3 : List NodeSpec := cert310xBlock3_0
def cert310xBucket3 : BT (List (List Nat)) := buildBucketsBT cert310xW cert310xNodes3
lemma cert310xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert310xG 3 xs.toFinset) cert310xBucket3 := buildBucketsBT_of_mem cert310xBlock3_0Mem
lemma cert310xBound : Lower cert310xR cert310xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 3,128,136),(VAR 5,4,36),(VAR 7,4,132)]) (by decide +kernel) cert310xBucket3Ok (by decide +kernel)
def cert311xR : List Nat := varsOf 204
def cert311xG : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff000000000000000000
def cert311xPos : List Nat := [72,72,76,76,132,136,136,196]
def cert311xNeg : List Nat := [8,64,12,68,4,8,128,68]
def cert311xMask : Nat := fullMask 8
def cert311xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c,0x9c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def cert311xSteps : List (Nat × Nat × Nat) := []
def cert311xW : BT Decor := buildWiresBT 2 cert311xBase cert311xSteps
def cert311xAutoList : List (List (Nat × Nat)) := [[]]
def cert311xAutos : BT (List (Nat × Nat)) := btOfList 1 cert311xAutoList
lemma cert311xPairs : goodPairs cert311xG cert311xPos cert311xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert311xBaseOk : ∀ x ∈ cert311xBase, faithful cert311xPos cert311xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert311xWOk : btAll (fun x => faithful cert311xPos cert311xNeg x ∧ x.1 < 2^256) cert311xW := buildWiresBT_faithful cert311xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert311xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert311xG = cert311xG) cert311xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert311xSliceList : List (Option (Nat × Nat)) := []
def cert311xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert311xSliceList
lemma cert311xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert311xR cert311xG p.1 p.2) cert311xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert311xR cert311xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert311xEmpty : BT (List (List Nat)) := BT.empty
lemma cert311xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert311xG (3 - 1) xs.toFinset) cert311xEmpty := trivial
def cert311xBlock3_0Specs : List PoolSpec := []
def cert311xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert311xW cert311xR cert311xSlices cert311xBlock3_0Specs
def cert311xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert311xBlock3_0Ok : checkNodesBT cert311xW cert311xG cert311xMask cert311xBlock3_0Pools cert311xAutos cert311xEmpty 3 cert311xBlock3_0 = true := by decide +kernel
lemma cert311xBlock3_0Mem : ∀ ns ∈ cert311xBlock3_0, Impossible cert311xG 3 (nodeValsBT cert311xW ns).toFinset := checkNodesBT_mem (by decide) cert311xPairs cert311xWOk (buildPoolsBT_sound cert311xSlicesOk) cert311xAutosOk cert311xEmptyOk cert311xBlock3_0Ok
def cert311xNodes3 : List NodeSpec := cert311xBlock3_0
def cert311xBucket3 : BT (List (List Nat)) := buildBucketsBT cert311xW cert311xNodes3
lemma cert311xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert311xG 3 xs.toFinset) cert311xBucket3 := buildBucketsBT_of_mem cert311xBlock3_0Mem
lemma cert311xBound : Lower cert311xR cert311xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 3,64,72),(VAR 6,8,72),(VAR 7,4,132)]) (by decide +kernel) cert311xBucket3Ok (by decide +kernel)
def cert312xR : List Nat := varsOf 228
def cert312xG : Nat := 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000f0f0f0f000000000
def cert312xPos : List Nat := [36,36,96,132,196,196,224]
def cert312xNeg : List Nat := [4,32,64,4,68,192,192]
def cert312xMask : Nat := fullMask 7
def cert312xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3b,0x19),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x47,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x74,0x74),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x78,0x60)]
def cert312xSteps : List (Nat × Nat × Nat) := []
def cert312xW : BT Decor := buildWiresBT 2 cert312xBase cert312xSteps
def cert312xAutoList : List (List (Nat × Nat)) := [[]]
def cert312xAutos : BT (List (Nat × Nat)) := btOfList 1 cert312xAutoList
lemma cert312xPairs : goodPairs cert312xG cert312xPos cert312xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert312xBaseOk : ∀ x ∈ cert312xBase, faithful cert312xPos cert312xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert312xWOk : btAll (fun x => faithful cert312xPos cert312xNeg x ∧ x.1 < 2^256) cert312xW := buildWiresBT_faithful cert312xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert312xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert312xG = cert312xG) cert312xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert312xSliceList : List (Option (Nat × Nat)) := []
def cert312xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert312xSliceList
lemma cert312xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert312xR cert312xG p.1 p.2) cert312xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert312xR cert312xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert312xEmpty : BT (List (List Nat)) := BT.empty
lemma cert312xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert312xG (3 - 1) xs.toFinset) cert312xEmpty := trivial
def cert312xBlock3_0Specs : List PoolSpec := []
def cert312xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert312xW cert312xR cert312xSlices cert312xBlock3_0Specs
def cert312xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert312xBlock3_0Ok : checkNodesBT cert312xW cert312xG cert312xMask cert312xBlock3_0Pools cert312xAutos cert312xEmpty 3 cert312xBlock3_0 = true := by decide +kernel
lemma cert312xBlock3_0Mem : ∀ ns ∈ cert312xBlock3_0, Impossible cert312xG 3 (nodeValsBT cert312xW ns).toFinset := checkNodesBT_mem (by decide) cert312xPairs cert312xWOk (buildPoolsBT_sound cert312xSlicesOk) cert312xAutosOk cert312xEmptyOk cert312xBlock3_0Ok
def cert312xNodes3 : List NodeSpec := cert312xBlock3_0
def cert312xBucket3 : BT (List (List Nat)) := buildBucketsBT cert312xW cert312xNodes3
lemma cert312xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert312xG 3 xs.toFinset) cert312xBucket3 := buildBucketsBT_of_mem cert312xBlock3_0Mem
lemma cert312xBound : Lower cert312xR cert312xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 5,4,36),(VAR 6,32,96),(VAR 7,4,132)]) (by decide +kernel) cert312xBucket3Ok (by decide +kernel)
def cert313xR : List Nat := varsOf 232
def cert313xG : Nat := 0xffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000
def cert313xPos : List Nat := [72,72,96,136,168,168,224]
def cert313xNeg : List Nat := [8,64,32,8,40,160,160]
def cert313xMask : Nat := fullMask 7
def cert313xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3b,0x19),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x74,0x74),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x47,0x2),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x78,0x60)]
def cert313xSteps : List (Nat × Nat × Nat) := []
def cert313xW : BT Decor := buildWiresBT 2 cert313xBase cert313xSteps
def cert313xAutoList : List (List (Nat × Nat)) := [[]]
def cert313xAutos : BT (List (Nat × Nat)) := btOfList 1 cert313xAutoList
lemma cert313xPairs : goodPairs cert313xG cert313xPos cert313xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert313xBaseOk : ∀ x ∈ cert313xBase, faithful cert313xPos cert313xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert313xWOk : btAll (fun x => faithful cert313xPos cert313xNeg x ∧ x.1 < 2^256) cert313xW := buildWiresBT_faithful cert313xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert313xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert313xG = cert313xG) cert313xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert313xSliceList : List (Option (Nat × Nat)) := []
def cert313xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert313xSliceList
lemma cert313xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert313xR cert313xG p.1 p.2) cert313xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert313xR cert313xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert313xEmpty : BT (List (List Nat)) := BT.empty
lemma cert313xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert313xG (3 - 1) xs.toFinset) cert313xEmpty := trivial
def cert313xBlock3_0Specs : List PoolSpec := []
def cert313xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert313xW cert313xR cert313xSlices cert313xBlock3_0Specs
def cert313xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert313xBlock3_0Ok : checkNodesBT cert313xW cert313xG cert313xMask cert313xBlock3_0Pools cert313xAutos cert313xEmpty 3 cert313xBlock3_0 = true := by decide +kernel
lemma cert313xBlock3_0Mem : ∀ ns ∈ cert313xBlock3_0, Impossible cert313xG 3 (nodeValsBT cert313xW ns).toFinset := checkNodesBT_mem (by decide) cert313xPairs cert313xWOk (buildPoolsBT_sound cert313xSlicesOk) cert313xAutosOk cert313xEmptyOk cert313xBlock3_0Ok
def cert313xNodes3 : List NodeSpec := cert313xBlock3_0
def cert313xBucket3 : BT (List (List Nat)) := buildBucketsBT cert313xW cert313xNodes3
lemma cert313xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert313xG 3 xs.toFinset) cert313xBucket3 := buildBucketsBT_of_mem cert313xBlock3_0Mem
lemma cert313xBound : Lower cert313xR cert313xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,8,136)]) (by decide +kernel) cert313xBucket3Ok (by decide +kernel)
def cert308xR : List Nat := varsOf 236
def cert308xG : Nat := 0xfffffffffff0fff0fff0fff0fff0fff0ffffffffff00ff00f0f0f0f000000000
def cert308xPos : List Nat := [36,36,36,36,36,44,44,72,72,72,76,76,96,96,96,96,132,132,132,132,136,136,136,136,168,168,196,196,224,224]
def cert308xNeg : List Nat := [4,12,32,40,68,12,40,8,12,64,12,68,32,40,64,68,4,12,68,128,8,12,40,128,40,160,68,192,160,192]
def cert308xMask : Nat := fullMask 30
def cert308xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc0f0c7f,0x4278d33),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f00fe0,0x17225ea),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3300f07f,0x1340304c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3c00ff80,0x2c04ca10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fff0000,0x3a880000)]
def cert308xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,4),(1,0,2),(1,0,3),(3,2,8),(1,0,4),(1,1,2),(2,11,3),(1,1,3),(1,1,4),(1,2,3),(1,2,4),(3,0,16),(1,3,4),(3,1,18)]
def cert308xW : BT Decor := buildWiresBT 5 cert308xBase cert308xSteps
def cert308xAutoList : List (List (Nat × Nat)) := [[]]
def cert308xAutos : BT (List (Nat × Nat)) := btOfList 1 cert308xAutoList
lemma cert308xPairs : goodPairs cert308xG cert308xPos cert308xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert308xBaseOk : ∀ x ∈ cert308xBase, faithful cert308xPos cert308xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert308xWOk : btAll (fun x => faithful cert308xPos cert308xNeg x ∧ x.1 < 2^256) cert308xW := buildWiresBT_faithful cert308xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert308xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert308xG = cert308xG) cert308xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert308xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 8 0,4),some (subcubeFast 4 0,4)]
def cert308xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert308xSliceList
lemma cert308xSlice0 : Slice cert308xR cert308xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert309xR) (qGoal := cert309xG) (by decide +kernel) cert309xBound
lemma cert308xSlice1 : Slice cert308xR cert308xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert310xR) (qGoal := cert310xG) (by decide +kernel) cert310xBound
lemma cert308xSlice2 : Slice cert308xR cert308xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert311xR) (qGoal := cert311xG) (by decide +kernel) cert311xBound
lemma cert308xSlice3 : Slice cert308xR cert308xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert312xR) (qGoal := cert312xG) (by decide +kernel) cert312xBound
lemma cert308xSlice4 : Slice cert308xR cert308xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert313xR) (qGoal := cert313xG) (by decide +kernel) cert313xBound
lemma cert308xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert308xR cert308xG p.1 p.2) cert308xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert308xR cert308xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert308xSlice0) (forall_cons (fun _ h => by cases h; exact cert308xSlice1) (forall_cons (fun _ h => by cases h; exact cert308xSlice2) (forall_cons (fun _ h => by cases h; exact cert308xSlice3) (forall_cons (fun _ h => by cases h; exact cert308xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert308xEmpty : BT (List (List Nat)) := BT.empty
lemma cert308xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert308xG (4 - 1) xs.toFinset) cert308xEmpty := trivial
def cert308xBlock4_0Specs : List PoolSpec := []
def cert308xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert308xW cert308xR cert308xSlices cert308xBlock4_0Specs
def cert308xBlock4_0 : List NodeSpec := [([6,0,1,2,3],[],[]),([12,0,1,2,4],[],[]),([9,0,1,3,4],[],[])]
lemma cert308xBlock4_0Ok : checkNodesBT cert308xW cert308xG cert308xMask cert308xBlock4_0Pools cert308xAutos cert308xEmpty 4 cert308xBlock4_0 = true := by decide +kernel
lemma cert308xBlock4_0Mem : ∀ ns ∈ cert308xBlock4_0, Impossible cert308xG 4 (nodeValsBT cert308xW ns).toFinset := checkNodesBT_mem (by decide) cert308xPairs cert308xWOk (buildPoolsBT_sound cert308xSlicesOk) cert308xAutosOk cert308xEmptyOk cert308xBlock4_0Ok
def cert308xBlock4_1Specs : List PoolSpec := []
def cert308xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert308xW cert308xR cert308xSlices cert308xBlock4_1Specs
def cert308xBlock4_1 : List NodeSpec := [([19,0,2,3,4],[],[]),([17,1,2,3,4],[],[])]
lemma cert308xBlock4_1Ok : checkNodesBT cert308xW cert308xG cert308xMask cert308xBlock4_1Pools cert308xAutos cert308xEmpty 4 cert308xBlock4_1 = true := by decide +kernel
lemma cert308xBlock4_1Mem : ∀ ns ∈ cert308xBlock4_1, Impossible cert308xG 4 (nodeValsBT cert308xW ns).toFinset := checkNodesBT_mem (by decide) cert308xPairs cert308xWOk (buildPoolsBT_sound cert308xSlicesOk) cert308xAutosOk cert308xEmptyOk cert308xBlock4_1Ok
def cert308xNodes4 : List NodeSpec := cert308xBlock4_0 ++ cert308xBlock4_1
def cert308xBucket4 : BT (List (List Nat)) := buildBucketsBT cert308xW cert308xNodes4
lemma cert308xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert308xG 4 xs.toFinset) cert308xBucket4 := buildBucketsBT_of_mem (forall_append cert308xBlock4_0Mem cert308xBlock4_1Mem)
def cert308xBlock5_0Specs : List PoolSpec := [(0,[]),(1,[])]
def cert308xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert308xW cert308xR cert308xSlices cert308xBlock5_0Specs
def cert308xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[1],[0])]
lemma cert308xBlock5_0Ok : checkNodesBT cert308xW cert308xG cert308xMask cert308xBlock5_0Pools cert308xAutos cert308xBucket4 5 cert308xBlock5_0 = true := by decide +kernel
lemma cert308xBlock5_0Mem : ∀ ns ∈ cert308xBlock5_0, Impossible cert308xG 5 (nodeValsBT cert308xW ns).toFinset := checkNodesBT_mem (by decide) cert308xPairs cert308xWOk (buildPoolsBT_sound cert308xSlicesOk) cert308xAutosOk cert308xBucket4Ok cert308xBlock5_0Ok
def cert308xBlock5_1Specs : List PoolSpec := [(2,[])]
def cert308xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert308xW cert308xR cert308xSlices cert308xBlock5_1Specs
def cert308xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[0],[0]),([0,1,2,3,13,4],[],[]),([0,1,2,3,15,4],[],[])]
lemma cert308xBlock5_1Ok : checkNodesBT cert308xW cert308xG cert308xMask cert308xBlock5_1Pools cert308xAutos cert308xBucket4 5 cert308xBlock5_1 = true := by decide +kernel
lemma cert308xBlock5_1Mem : ∀ ns ∈ cert308xBlock5_1, Impossible cert308xG 5 (nodeValsBT cert308xW ns).toFinset := checkNodesBT_mem (by decide) cert308xPairs cert308xWOk (buildPoolsBT_sound cert308xSlicesOk) cert308xAutosOk cert308xBucket4Ok cert308xBlock5_1Ok
def cert308xBlock5_2Specs : List PoolSpec := [(4,[])]
def cert308xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert308xW cert308xR cert308xSlices cert308xBlock5_2Specs
def cert308xBlock5_2 : List NodeSpec := [([0,1,2,3,4,10],[],[]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,16],[0],[0])]
lemma cert308xBlock5_2Ok : checkNodesBT cert308xW cert308xG cert308xMask cert308xBlock5_2Pools cert308xAutos cert308xBucket4 5 cert308xBlock5_2 = true := by decide +kernel
lemma cert308xBlock5_2Mem : ∀ ns ∈ cert308xBlock5_2, Impossible cert308xG 5 (nodeValsBT cert308xW ns).toFinset := checkNodesBT_mem (by decide) cert308xPairs cert308xWOk (buildPoolsBT_sound cert308xSlicesOk) cert308xAutosOk cert308xBucket4Ok cert308xBlock5_2Ok
def cert308xBlock5_3Specs : List PoolSpec := [(3,[])]
def cert308xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert308xW cert308xR cert308xSlices cert308xBlock5_3Specs
def cert308xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert308xBlock5_3Ok : checkNodesBT cert308xW cert308xG cert308xMask cert308xBlock5_3Pools cert308xAutos cert308xBucket4 5 cert308xBlock5_3 = true := by decide +kernel
lemma cert308xBlock5_3Mem : ∀ ns ∈ cert308xBlock5_3, Impossible cert308xG 5 (nodeValsBT cert308xW ns).toFinset := checkNodesBT_mem (by decide) cert308xPairs cert308xWOk (buildPoolsBT_sound cert308xSlicesOk) cert308xAutosOk cert308xBucket4Ok cert308xBlock5_3Ok
def cert308xNodes5 : List NodeSpec := cert308xBlock5_0 ++ cert308xBlock5_1 ++ cert308xBlock5_2 ++ cert308xBlock5_3
def cert308xBucket5 : BT (List (List Nat)) := buildBucketsBT cert308xW cert308xNodes5
lemma cert308xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert308xG 5 xs.toFinset) cert308xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert308xBlock5_0Mem cert308xBlock5_1Mem) cert308xBlock5_2Mem) cert308xBlock5_3Mem)
def cert308xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(4,[]),(3,[])]
def cert308xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert308xW cert308xR cert308xSlices cert308xBlock6_0Specs
def cert308xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert308xBlock6_0Ok : checkNodesBT cert308xW cert308xG cert308xMask cert308xBlock6_0Pools cert308xAutos cert308xBucket5 6 cert308xBlock6_0 = true := by decide +kernel
lemma cert308xBlock6_0Mem : ∀ ns ∈ cert308xBlock6_0, Impossible cert308xG 6 (nodeValsBT cert308xW ns).toFinset := checkNodesBT_mem (by decide) cert308xPairs cert308xWOk (buildPoolsBT_sound cert308xSlicesOk) cert308xAutosOk cert308xBucket5Ok cert308xBlock6_0Ok
def cert308xNodes6 : List NodeSpec := cert308xBlock6_0
def cert308xBucket6 : BT (List (List Nat)) := buildBucketsBT cert308xW cert308xNodes6
lemma cert308xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert308xG 6 xs.toFinset) cert308xBucket6 := buildBucketsBT_of_mem cert308xBlock6_0Mem
lemma cert308xBound : Lower cert308xR cert308xG 7 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 3,64,72),(VAR 5,4,36),(VAR 6,8,72),(VAR 7,4,132)]) (by decide +kernel) cert308xBucket6Ok (by decide +kernel)
def cert307xR := varsOf 237
def cert307xG : Nat := 0xfffffffffff0fff0fffafffafff0fff0ffffffffff00ff00fafafafa00000000
lemma cert307xBound : Lower cert307xR cert307xG 8 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,32,33)]) (by decide +kernel) cert308xBound
def cert314xR := varsOf 238
def cert314xG : Nat := 0xfffffffffffcfffcfff0fff0fff0fff0ffffffffffccffccf0f0f0f000000000
lemma cert314xBound : Lower cert314xR cert314xG 8 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,64,66)]) (by decide +kernel) cert308xBound
def cert315xR := varsOf 243
def cert315xG : Nat := 0xffffffffffffccccffffaaaaffff0000ffffffffeeeecccceeeeaaaaeeee0000
lemma cert315xBound : Lower cert315xR cert315xG 8 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,16,144)]) (by decide +kernel) cert284xBound
def cert316xR := varsOf 245
def cert316xG : Nat := 0xfffffffffffff0f0fffffafafffff0f0ffffffffaaaa0000fafafafaaaaa0000
lemma cert316xBound : Lower cert316xR cert316xG 8 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,32,96)]) (by decide +kernel) cert292xBound
def cert318xR : List Nat := varsOf 102
def cert318xG : Nat := 0xffffffffccccccccf0f0f0f000000000ffffffffccccccccf0f0f0f000000000
def cert318xPos : List Nat := [36,36,38,38,66,70,96,96]
def cert318xNeg : List Nat := [4,32,6,34,2,6,32,64]
def cert318xMask : Nat := fullMask 8
def cert318xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def cert318xSteps : List (Nat × Nat × Nat) := []
def cert318xW : BT Decor := buildWiresBT 2 cert318xBase cert318xSteps
def cert318xAutoList : List (List (Nat × Nat)) := [[]]
def cert318xAutos : BT (List (Nat × Nat)) := btOfList 1 cert318xAutoList
lemma cert318xPairs : goodPairs cert318xG cert318xPos cert318xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert318xBaseOk : ∀ x ∈ cert318xBase, faithful cert318xPos cert318xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert318xWOk : btAll (fun x => faithful cert318xPos cert318xNeg x ∧ x.1 < 2^256) cert318xW := buildWiresBT_faithful cert318xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert318xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert318xG = cert318xG) cert318xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert318xSliceList : List (Option (Nat × Nat)) := []
def cert318xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert318xSliceList
lemma cert318xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert318xR cert318xG p.1 p.2) cert318xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert318xR cert318xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert318xEmpty : BT (List (List Nat)) := BT.empty
lemma cert318xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert318xG (3 - 1) xs.toFinset) cert318xEmpty := trivial
def cert318xBlock3_0Specs : List PoolSpec := []
def cert318xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert318xW cert318xR cert318xSlices cert318xBlock3_0Specs
def cert318xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert318xBlock3_0Ok : checkNodesBT cert318xW cert318xG cert318xMask cert318xBlock3_0Pools cert318xAutos cert318xEmpty 3 cert318xBlock3_0 = true := by decide +kernel
lemma cert318xBlock3_0Mem : ∀ ns ∈ cert318xBlock3_0, Impossible cert318xG 3 (nodeValsBT cert318xW ns).toFinset := checkNodesBT_mem (by decide) cert318xPairs cert318xWOk (buildPoolsBT_sound cert318xSlicesOk) cert318xAutosOk cert318xEmptyOk cert318xBlock3_0Ok
def cert318xNodes3 : List NodeSpec := cert318xBlock3_0
def cert318xBucket3 : BT (List (List Nat)) := buildBucketsBT cert318xW cert318xNodes3
lemma cert318xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert318xG 3 xs.toFinset) cert318xBucket3 := buildBucketsBT_of_mem cert318xBlock3_0Mem
lemma cert318xBound : Lower cert318xR cert318xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 2,32,36),(VAR 5,4,36),(VAR 6,2,66)]) (by decide +kernel) cert318xBucket3Ok (by decide +kernel)
def cert319xR : List Nat := varsOf 150
def cert319xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0cccc0000cccc0000cccc0000cccc0000
def cert319xPos : List Nat := [18,18,22,22,132,134,144,144]
def cert319xNeg : List Nat := [2,16,6,20,4,6,16,128]
def cert319xMask : Nat := fullMask 8
def cert319xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2f,0x25),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert319xSteps : List (Nat × Nat × Nat) := []
def cert319xW : BT Decor := buildWiresBT 2 cert319xBase cert319xSteps
def cert319xAutoList : List (List (Nat × Nat)) := [[]]
def cert319xAutos : BT (List (Nat × Nat)) := btOfList 1 cert319xAutoList
lemma cert319xPairs : goodPairs cert319xG cert319xPos cert319xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert319xBaseOk : ∀ x ∈ cert319xBase, faithful cert319xPos cert319xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert319xWOk : btAll (fun x => faithful cert319xPos cert319xNeg x ∧ x.1 < 2^256) cert319xW := buildWiresBT_faithful cert319xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert319xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert319xG = cert319xG) cert319xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert319xSliceList : List (Option (Nat × Nat)) := []
def cert319xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert319xSliceList
lemma cert319xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert319xR cert319xG p.1 p.2) cert319xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert319xR cert319xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert319xEmpty : BT (List (List Nat)) := BT.empty
lemma cert319xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert319xG (3 - 1) xs.toFinset) cert319xEmpty := trivial
def cert319xBlock3_0Specs : List PoolSpec := []
def cert319xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert319xW cert319xR cert319xSlices cert319xBlock3_0Specs
def cert319xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert319xBlock3_0Ok : checkNodesBT cert319xW cert319xG cert319xMask cert319xBlock3_0Pools cert319xAutos cert319xEmpty 3 cert319xBlock3_0 = true := by decide +kernel
lemma cert319xBlock3_0Mem : ∀ ns ∈ cert319xBlock3_0, Impossible cert319xG 3 (nodeValsBT cert319xW ns).toFinset := checkNodesBT_mem (by decide) cert319xPairs cert319xWOk (buildPoolsBT_sound cert319xSlicesOk) cert319xAutosOk cert319xEmptyOk cert319xBlock3_0Ok
def cert319xNodes3 : List NodeSpec := cert319xBlock3_0
def cert319xBucket3 : BT (List (List Nat)) := buildBucketsBT cert319xW cert319xNodes3
lemma cert319xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert319xG 3 xs.toFinset) cert319xBucket3 := buildBucketsBT_of_mem cert319xBlock3_0Mem
lemma cert319xBound : Lower cert319xR cert319xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,128,132),(VAR 4,2,18),(VAR 7,4,132)]) (by decide +kernel) cert319xBucket3Ok (by decide +kernel)
def cert317xR : List Nat := varsOf 246
def cert317xG : Nat := 0xfffffffffffffcfcfffff0f0fffff0f0ffffffffccccccccfcfcf0f0cccc0000
def cert317xPos : List Nat := [18,18,18,18,18,22,22,36,36,36,38,38,50,50,52,52,66,66,66,70,70,96,96,96,112,132,132,132,134,134,144,144,144,176,194,194,196,196,208,224,224]
def cert317xNeg : List Nat := [2,6,16,20,34,6,20,4,6,32,6,34,34,48,20,48,2,6,130,6,68,32,48,64,48,4,6,128,6,130,16,48,128,48,130,192,68,192,192,160,192]
def cert317xMask : Nat := fullMask 41
def cert317xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc301f3c7f,0x4340f1d33),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x303e18cfe0,0x10161a45ea),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43c100f07f,0x2c140e04c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x18201e0ff80,0x828160ba10),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1fc01ff0000,0x17800900000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1fffe000000,0x1ed28040000)]
def cert317xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,3),(2,7,4),(1,0,5),(3,2,9),(1,1,2),(2,11,5),(1,1,4),(3,3,13),(1,2,3),(1,2,4),(3,0,16),(1,3,5),(3,1,18),(1,4,5)]
def cert317xW : BT Decor := buildWiresBT 5 cert317xBase cert317xSteps
def cert317xAutoList : List (List (Nat × Nat)) := [[]]
def cert317xAutos : BT (List (Nat × Nat)) := btOfList 1 cert317xAutoList
lemma cert317xPairs : goodPairs cert317xG cert317xPos cert317xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert317xBaseOk : ∀ x ∈ cert317xBase, faithful cert317xPos cert317xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert317xWOk : btAll (fun x => faithful cert317xPos cert317xNeg x ∧ x.1 < 2^256) cert317xW := buildWiresBT_faithful cert317xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert317xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert317xG = cert317xG) cert317xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert317xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 144 0,4),some (subcubeFast 132 0,4),some (subcubeFast 96 0,4),some (subcubeFast 66 0,4),some (subcubeFast 36 0,4),some (subcubeFast 18 0,4)]
def cert317xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert317xSliceList
lemma cert317xSlice0 : Slice cert317xR cert317xG (subcubeFast 144 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert318xR) (qGoal := cert318xG) (by decide +kernel) cert318xBound
lemma cert317xSlice1 : Slice cert317xR cert317xG (subcubeFast 132 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert289xR) (qGoal := cert289xG) (by decide +kernel) cert289xBound
lemma cert317xSlice2 : Slice cert317xR cert317xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert319xR) (qGoal := cert319xG) (by decide +kernel) cert319xBound
lemma cert317xSlice3 : Slice cert317xR cert317xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert297xR) (qGoal := cert297xG) (by decide +kernel) cert297xBound
lemma cert317xSlice4 : Slice cert317xR cert317xG (subcubeFast 36 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert304xR) (qGoal := cert304xG) (by decide +kernel) cert304xBound
lemma cert317xSlice5 : Slice cert317xR cert317xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert312xR) (qGoal := cert312xG) (by decide +kernel) cert312xBound
lemma cert317xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert317xR cert317xG p.1 p.2) cert317xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert317xR cert317xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert317xSlice0) (forall_cons (fun _ h => by cases h; exact cert317xSlice1) (forall_cons (fun _ h => by cases h; exact cert317xSlice2) (forall_cons (fun _ h => by cases h; exact cert317xSlice3) (forall_cons (fun _ h => by cases h; exact cert317xSlice4) (forall_cons (fun _ h => by cases h; exact cert317xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert317xEmpty : BT (List (List Nat)) := BT.empty
lemma cert317xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert317xG (5 - 1) xs.toFinset) cert317xEmpty := trivial
def cert317xBlock5_0Specs : List PoolSpec := []
def cert317xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert317xW cert317xR cert317xSlices cert317xBlock5_0Specs
def cert317xBlock5_0 : List NodeSpec := [([12,0,1,2,3,4],[],[]),([8,0,1,2,3,5],[],[]),([14,0,1,2,4,5],[],[])]
lemma cert317xBlock5_0Ok : checkNodesBT cert317xW cert317xG cert317xMask cert317xBlock5_0Pools cert317xAutos cert317xEmpty 5 cert317xBlock5_0 = true := by decide +kernel
lemma cert317xBlock5_0Mem : ∀ ns ∈ cert317xBlock5_0, Impossible cert317xG 5 (nodeValsBT cert317xW ns).toFinset := checkNodesBT_mem (by decide) cert317xPairs cert317xWOk (buildPoolsBT_sound cert317xSlicesOk) cert317xAutosOk cert317xEmptyOk cert317xBlock5_0Ok

end Frontier
