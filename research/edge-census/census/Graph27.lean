import Graph26
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert429xR : List Nat := varsOf 71
def cert429xG : Nat := 0xfafafafafafafafa8888888888888888fafafafafafafafa8888888888888888
def cert429xPos : List Nat := [3,3,7,7,65,65,70]
def cert429xNeg : List Nat := [1,2,5,6,1,64,6]
def cert429xMask : Nat := fullMask 7
def cert429xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x4a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert429xSteps : List (Nat × Nat × Nat) := []
def cert429xW : BT Decor := buildWiresBT 2 cert429xBase cert429xSteps
def cert429xAutoList : List (List (Nat × Nat)) := [[]]
def cert429xAutos : BT (List (Nat × Nat)) := btOfList 1 cert429xAutoList
lemma cert429xPairs : goodPairs cert429xG cert429xPos cert429xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert429xBaseOk : ∀ x ∈ cert429xBase, faithful cert429xPos cert429xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert429xWOk : btAll (fun x => faithful cert429xPos cert429xNeg x ∧ x.1 < 2^256) cert429xW := buildWiresBT_faithful cert429xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert429xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert429xG = cert429xG) cert429xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert429xSliceList : List (Option (Nat × Nat)) := []
def cert429xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert429xSliceList
lemma cert429xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert429xR cert429xG p.1 p.2) cert429xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert429xR cert429xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert429xEmpty : BT (List (List Nat)) := BT.empty
lemma cert429xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert429xG (3 - 1) xs.toFinset) cert429xEmpty := trivial
def cert429xBlock3_0Specs : List PoolSpec := []
def cert429xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert429xW cert429xR cert429xSlices cert429xBlock3_0Specs
def cert429xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert429xBlock3_0Ok : checkNodesBT cert429xW cert429xG cert429xMask cert429xBlock3_0Pools cert429xAutos cert429xEmpty 3 cert429xBlock3_0 = true := by decide +kernel
lemma cert429xBlock3_0Mem : ∀ ns ∈ cert429xBlock3_0, Impossible cert429xG 3 (nodeValsBT cert429xW ns).toFinset := checkNodesBT_mem (by decide) cert429xPairs cert429xWOk (buildPoolsBT_sound cert429xSlicesOk) cert429xAutosOk cert429xEmptyOk cert429xBlock3_0Ok
def cert429xNodes3 : List NodeSpec := cert429xBlock3_0
def cert429xBucket3 : BT (List (List Nat)) := buildBucketsBT cert429xW cert429xNodes3
lemma cert429xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert429xG 3 xs.toFinset) cert429xBucket3 := buildBucketsBT_of_mem cert429xBlock3_0Mem
lemma cert429xBound : Lower cert429xR cert429xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,64,68),(VAR 6,1,65)]) (by decide +kernel) cert429xBucket3Ok (by decide +kernel)
def cert430xR : List Nat := varsOf 83
def cert430xG : Nat := 0xffffaaaaffffaaaa8888888888888888ffffaaaaffffaaaa8888888888888888
def cert430xPos : List Nat := [3,3,19,19,65,65,82]
def cert430xNeg : List Nat := [1,2,17,18,1,64,18]
def cert430xMask : Nat := fullMask 7
def cert430xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x4a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert430xSteps : List (Nat × Nat × Nat) := []
def cert430xW : BT Decor := buildWiresBT 2 cert430xBase cert430xSteps
def cert430xAutoList : List (List (Nat × Nat)) := [[]]
def cert430xAutos : BT (List (Nat × Nat)) := btOfList 1 cert430xAutoList
lemma cert430xPairs : goodPairs cert430xG cert430xPos cert430xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert430xBaseOk : ∀ x ∈ cert430xBase, faithful cert430xPos cert430xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert430xWOk : btAll (fun x => faithful cert430xPos cert430xNeg x ∧ x.1 < 2^256) cert430xW := buildWiresBT_faithful cert430xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert430xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert430xG = cert430xG) cert430xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert430xSliceList : List (Option (Nat × Nat)) := []
def cert430xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert430xSliceList
lemma cert430xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert430xR cert430xG p.1 p.2) cert430xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert430xR cert430xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert430xEmpty : BT (List (List Nat)) := BT.empty
lemma cert430xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert430xG (3 - 1) xs.toFinset) cert430xEmpty := trivial
def cert430xBlock3_0Specs : List PoolSpec := []
def cert430xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert430xW cert430xR cert430xSlices cert430xBlock3_0Specs
def cert430xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert430xBlock3_0Ok : checkNodesBT cert430xW cert430xG cert430xMask cert430xBlock3_0Pools cert430xAutos cert430xEmpty 3 cert430xBlock3_0 = true := by decide +kernel
lemma cert430xBlock3_0Mem : ∀ ns ∈ cert430xBlock3_0, Impossible cert430xG 3 (nodeValsBT cert430xW ns).toFinset := checkNodesBT_mem (by decide) cert430xPairs cert430xWOk (buildPoolsBT_sound cert430xSlicesOk) cert430xAutosOk cert430xEmptyOk cert430xBlock3_0Ok
def cert430xNodes3 : List NodeSpec := cert430xBlock3_0
def cert430xBucket3 : BT (List (List Nat)) := buildBucketsBT cert430xW cert430xNodes3
lemma cert430xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert430xG 3 xs.toFinset) cert430xBucket3 := buildBucketsBT_of_mem cert430xBlock3_0Mem
lemma cert430xBound : Lower cert430xR cert430xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,64,80),(VAR 6,1,65)]) (by decide +kernel) cert430xBucket3Ok (by decide +kernel)
def cert428xR : List Nat := varsOf 95
def cert428xG : Nat := 0xfffffafafffffafaf888f888f888f888fffffafafffffafaf888f888f888f888
def cert428xPos : List Nat := [3,3,7,7,11,11,12,12,13,13,14,14,19,19,28,28,65,65,68,68,70,73,80,80,82,82,88,88]
def cert428xNeg : List Nat := [1,2,5,6,9,10,4,8,5,9,6,10,17,18,20,24,1,64,4,64,6,9,16,64,18,66,24,72]
def cert428xMask : Nat := fullMask 28
def cert428xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x23333f,0x211315),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3103c3f,0x3102c2a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1ccfcc,0x14454c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc20cff0,0xc208ab0),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xfc0f000,0x540f000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfff0000,0xa8a0000)]
def cert428xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert428xW : BT Decor := buildWiresBT 3 cert428xBase cert428xSteps
def cert428xAutoList : List (List (Nat × Nat)) := [[]]
def cert428xAutos : BT (List (Nat × Nat)) := btOfList 1 cert428xAutoList
lemma cert428xPairs : goodPairs cert428xG cert428xPos cert428xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert428xBaseOk : ∀ x ∈ cert428xBase, faithful cert428xPos cert428xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert428xWOk : btAll (fun x => faithful cert428xPos cert428xNeg x ∧ x.1 < 2^256) cert428xW := buildWiresBT_faithful cert428xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert428xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert428xG = cert428xG) cert428xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert428xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 24 0,4),some (subcubeFast 4 8,4),some (subcubeFast 3 0,4),some (subcubeFast 1 2,4)]
def cert428xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert428xSliceList
lemma cert428xSlice0 : Slice cert428xR cert428xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert429xR) (qGoal := cert429xG) (by decide +kernel) cert429xBound
lemma cert428xSlice1 : Slice cert428xR cert428xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert430xR) (qGoal := cert430xG) (by decide +kernel) cert430xBound
lemma cert428xSlice2 : Slice cert428xR cert428xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert404xR) (qGoal := cert404xG) (by decide +kernel) cert404xBound
lemma cert428xSlice3 : Slice cert428xR cert428xG (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert404xR) (qGoal := cert404xG) (by decide +kernel) cert404xBound
lemma cert428xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert428xR cert428xG p.1 p.2) cert428xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert428xR cert428xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert428xSlice0) (forall_cons (fun _ h => by cases h; exact cert428xSlice1) (forall_cons (fun _ h => by cases h; exact cert428xSlice2) (forall_cons (fun _ h => by cases h; exact cert428xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert428xEmpty : BT (List (List Nat)) := BT.empty
lemma cert428xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert428xG (5 - 1) xs.toFinset) cert428xEmpty := trivial
def cert428xBlock5_0Specs : List PoolSpec := []
def cert428xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert428xW cert428xR cert428xSlices cert428xBlock5_0Specs
def cert428xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert428xBlock5_0Ok : checkNodesBT cert428xW cert428xG cert428xMask cert428xBlock5_0Pools cert428xAutos cert428xEmpty 5 cert428xBlock5_0 = true := by decide +kernel
lemma cert428xBlock5_0Mem : ∀ ns ∈ cert428xBlock5_0, Impossible cert428xG 5 (nodeValsBT cert428xW ns).toFinset := checkNodesBT_mem (by decide) cert428xPairs cert428xWOk (buildPoolsBT_sound cert428xSlicesOk) cert428xAutosOk cert428xEmptyOk cert428xBlock5_0Ok
def cert428xNodes5 : List NodeSpec := cert428xBlock5_0
def cert428xBucket5 : BT (List (List Nat)) := buildBucketsBT cert428xW cert428xNodes5
lemma cert428xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert428xG 5 xs.toFinset) cert428xBucket5 := buildBucketsBT_of_mem cert428xBlock5_0Mem
def cert428xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert428xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert428xW cert428xR cert428xSlices cert428xBlock6_0Specs
def cert428xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert428xBlock6_0Ok : checkNodesBT cert428xW cert428xG cert428xMask cert428xBlock6_0Pools cert428xAutos cert428xBucket5 6 cert428xBlock6_0 = true := by decide +kernel
lemma cert428xBlock6_0Mem : ∀ ns ∈ cert428xBlock6_0, Impossible cert428xG 6 (nodeValsBT cert428xW ns).toFinset := checkNodesBT_mem (by decide) cert428xPairs cert428xWOk (buildPoolsBT_sound cert428xSlicesOk) cert428xAutosOk cert428xBucket5Ok cert428xBlock6_0Ok
def cert428xNodes6 : List NodeSpec := cert428xBlock6_0
def cert428xBucket6 : BT (List (List Nat)) := buildBucketsBT cert428xW cert428xNodes6
lemma cert428xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert428xG 6 xs.toFinset) cert428xBucket6 := buildBucketsBT_of_mem cert428xBlock6_0Mem
lemma cert428xBound : Lower cert428xR cert428xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,64,80),(VAR 6,1,65)]) (by decide +kernel) cert428xBucket6Ok (by decide +kernel)
def cert431xR : List Nat := varsOf 119
def cert431xG : Nat := 0xfffffafafffffafaffff888888888888fffffafafffffafaffff888888888888
def cert431xPos : List Nat := [3,3,7,7,19,19,35,35,48,48,49,49,50,50,52,52,65,65,68,68,70,70,80,80,100,100]
def cert431xNeg : List Nat := [1,2,5,6,17,18,33,34,16,32,17,33,18,34,20,36,1,64,4,64,6,66,16,64,36,96]
def cert431xMask : Nat := fullMask 26
def cert431xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x30cff,0x10c55),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3030ff,0x3030aa),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x33cc00c,0x114c00c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc0ff30,0x405530),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x300ffc0,0x300aac0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff0000,0x2aa0000)]
def cert431xSteps : List (Nat × Nat × Nat) := [(3,2,5)]
def cert431xW : BT Decor := buildWiresBT 3 cert431xBase cert431xSteps
def cert431xAutoList : List (List (Nat × Nat)) := [[]]
def cert431xAutos : BT (List (Nat × Nat)) := btOfList 1 cert431xAutoList
lemma cert431xPairs : goodPairs cert431xG cert431xPos cert431xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert431xBaseOk : ∀ x ∈ cert431xBase, faithful cert431xPos cert431xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert431xWOk : btAll (fun x => faithful cert431xPos cert431xNeg x ∧ x.1 < 2^256) cert431xW := buildWiresBT_faithful cert431xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert431xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert431xG = cert431xG) cert431xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert431xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 36 0,4),some (subcubeFast 16 32,4),some (subcubeFast 3 0,4),some (subcubeFast 1 2,4)]
def cert431xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert431xSliceList
lemma cert431xSlice0 : Slice cert431xR cert431xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert429xR) (qGoal := cert429xG) (by decide +kernel) cert429xBound
lemma cert431xSlice1 : Slice cert431xR cert431xG (subcubeFast 36 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert430xR) (qGoal := cert430xG) (by decide +kernel) cert430xBound
lemma cert431xSlice2 : Slice cert431xR cert431xG (subcubeFast 16 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert429xR) (qGoal := cert429xG) (by decide +kernel) cert429xBound
lemma cert431xSlice3 : Slice cert431xR cert431xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert417xR) (qGoal := cert417xG) (by decide +kernel) cert417xBound
lemma cert431xSlice4 : Slice cert431xR cert431xG (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert417xR) (qGoal := cert417xG) (by decide +kernel) cert417xBound
lemma cert431xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert431xR cert431xG p.1 p.2) cert431xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert431xR cert431xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert431xSlice0) (forall_cons (fun _ h => by cases h; exact cert431xSlice1) (forall_cons (fun _ h => by cases h; exact cert431xSlice2) (forall_cons (fun _ h => by cases h; exact cert431xSlice3) (forall_cons (fun _ h => by cases h; exact cert431xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert431xEmpty : BT (List (List Nat)) := BT.empty
lemma cert431xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert431xG (5 - 1) xs.toFinset) cert431xEmpty := trivial
def cert431xBlock5_0Specs : List PoolSpec := []
def cert431xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert431xW cert431xR cert431xSlices cert431xBlock5_0Specs
def cert431xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert431xBlock5_0Ok : checkNodesBT cert431xW cert431xG cert431xMask cert431xBlock5_0Pools cert431xAutos cert431xEmpty 5 cert431xBlock5_0 = true := by decide +kernel
lemma cert431xBlock5_0Mem : ∀ ns ∈ cert431xBlock5_0, Impossible cert431xG 5 (nodeValsBT cert431xW ns).toFinset := checkNodesBT_mem (by decide) cert431xPairs cert431xWOk (buildPoolsBT_sound cert431xSlicesOk) cert431xAutosOk cert431xEmptyOk cert431xBlock5_0Ok
def cert431xNodes5 : List NodeSpec := cert431xBlock5_0
def cert431xBucket5 : BT (List (List Nat)) := buildBucketsBT cert431xW cert431xNodes5
lemma cert431xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert431xG 5 xs.toFinset) cert431xBucket5 := buildBucketsBT_of_mem cert431xBlock5_0Mem
def cert431xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert431xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert431xW cert431xR cert431xSlices cert431xBlock6_0Specs
def cert431xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert431xBlock6_0Ok : checkNodesBT cert431xW cert431xG cert431xMask cert431xBlock6_0Pools cert431xAutos cert431xBucket5 6 cert431xBlock6_0 = true := by decide +kernel
lemma cert431xBlock6_0Mem : ∀ ns ∈ cert431xBlock6_0, Impossible cert431xG 6 (nodeValsBT cert431xW ns).toFinset := checkNodesBT_mem (by decide) cert431xPairs cert431xWOk (buildPoolsBT_sound cert431xSlicesOk) cert431xAutosOk cert431xBucket5Ok cert431xBlock6_0Ok
def cert431xNodes6 : List NodeSpec := cert431xBlock6_0
def cert431xBucket6 : BT (List (List Nat)) := buildBucketsBT cert431xW cert431xNodes6
lemma cert431xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert431xG 6 xs.toFinset) cert431xBucket6 := buildBucketsBT_of_mem cert431xBlock6_0Mem
lemma cert431xBound : Lower cert431xR cert431xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,64,68),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65)]) (by decide +kernel) cert431xBucket6Ok (by decide +kernel)
def cert433xR : List Nat := varsOf 139
def cert433xG : Nat := 0xffccffccffccffccffccffccffccffcc88888888888888888888888888888888
def cert433xPos : List Nat := [3,3,11,11,130,130,137]
def cert433xNeg : List Nat := [1,2,9,10,2,128,9]
def cert433xMask : Nat := fullMask 7
def cert433xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert433xSteps : List (Nat × Nat × Nat) := []
def cert433xW : BT Decor := buildWiresBT 2 cert433xBase cert433xSteps
def cert433xAutoList : List (List (Nat × Nat)) := [[]]
def cert433xAutos : BT (List (Nat × Nat)) := btOfList 1 cert433xAutoList
lemma cert433xPairs : goodPairs cert433xG cert433xPos cert433xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert433xBaseOk : ∀ x ∈ cert433xBase, faithful cert433xPos cert433xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert433xWOk : btAll (fun x => faithful cert433xPos cert433xNeg x ∧ x.1 < 2^256) cert433xW := buildWiresBT_faithful cert433xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert433xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert433xG = cert433xG) cert433xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert433xSliceList : List (Option (Nat × Nat)) := []
def cert433xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert433xSliceList
lemma cert433xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert433xR cert433xG p.1 p.2) cert433xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert433xR cert433xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert433xEmpty : BT (List (List Nat)) := BT.empty
lemma cert433xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert433xG (3 - 1) xs.toFinset) cert433xEmpty := trivial
def cert433xBlock3_0Specs : List PoolSpec := []
def cert433xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert433xW cert433xR cert433xSlices cert433xBlock3_0Specs
def cert433xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert433xBlock3_0Ok : checkNodesBT cert433xW cert433xG cert433xMask cert433xBlock3_0Pools cert433xAutos cert433xEmpty 3 cert433xBlock3_0 = true := by decide +kernel
lemma cert433xBlock3_0Mem : ∀ ns ∈ cert433xBlock3_0, Impossible cert433xG 3 (nodeValsBT cert433xW ns).toFinset := checkNodesBT_mem (by decide) cert433xPairs cert433xWOk (buildPoolsBT_sound cert433xSlicesOk) cert433xAutosOk cert433xEmptyOk cert433xBlock3_0Ok
def cert433xNodes3 : List NodeSpec := cert433xBlock3_0
def cert433xBucket3 : BT (List (List Nat)) := buildBucketsBT cert433xW cert433xNodes3
lemma cert433xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert433xG 3 xs.toFinset) cert433xBucket3 := buildBucketsBT_of_mem cert433xBlock3_0Mem
lemma cert433xBound : Lower cert433xR cert433xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,128,136),(VAR 7,2,130)]) (by decide +kernel) cert433xBucket3Ok (by decide +kernel)
def cert432xR : List Nat := varsOf 175
def cert432xG : Nat := 0xffffffffffccffccffffffffffccffccf888f888f888f888f888f888f888f888
def cert432xPos : List Nat := [3,3,7,7,11,11,12,12,13,13,14,14,35,35,44,44,130,130,134,136,137,160,160,161,161,164,164]
def cert432xNeg : List Nat := [1,2,5,6,9,10,4,8,5,9,6,10,33,34,36,40,2,128,6,128,9,32,128,33,129,36,132]
def cert432xMask : Nat := fullMask 27
def cert432xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x190333f,0x1901315),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x73c3f,0x52c2a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x604cfcc,0x604454c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x18cff0,0x108ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert432xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert432xW : BT Decor := buildWiresBT 3 cert432xBase cert432xSteps
def cert432xAutoList : List (List (Nat × Nat)) := [[]]
def cert432xAutos : BT (List (Nat × Nat)) := btOfList 1 cert432xAutoList
lemma cert432xPairs : goodPairs cert432xG cert432xPos cert432xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert432xBaseOk : ∀ x ∈ cert432xBase, faithful cert432xPos cert432xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert432xWOk : btAll (fun x => faithful cert432xPos cert432xNeg x ∧ x.1 < 2^256) cert432xW := buildWiresBT_faithful cert432xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert432xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert432xG = cert432xG) cert432xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert432xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 36 0,4),some (subcubeFast 8 4,4),some (subcubeFast 3 0,4),some (subcubeFast 2 1,4)]
def cert432xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert432xSliceList
lemma cert432xSlice0 : Slice cert432xR cert432xG (subcubeFast 36 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert433xR) (qGoal := cert433xG) (by decide +kernel) cert433xBound
lemma cert432xSlice1 : Slice cert432xR cert432xG (subcubeFast 8 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert432xSlice2 : Slice cert432xR cert432xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert408xR) (qGoal := cert408xG) (by decide +kernel) cert408xBound
lemma cert432xSlice3 : Slice cert432xR cert432xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert408xR) (qGoal := cert408xG) (by decide +kernel) cert408xBound
lemma cert432xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert432xR cert432xG p.1 p.2) cert432xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert432xR cert432xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert432xSlice0) (forall_cons (fun _ h => by cases h; exact cert432xSlice1) (forall_cons (fun _ h => by cases h; exact cert432xSlice2) (forall_cons (fun _ h => by cases h; exact cert432xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert432xEmpty : BT (List (List Nat)) := BT.empty
lemma cert432xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert432xG (5 - 1) xs.toFinset) cert432xEmpty := trivial
def cert432xBlock5_0Specs : List PoolSpec := []
def cert432xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert432xW cert432xR cert432xSlices cert432xBlock5_0Specs
def cert432xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert432xBlock5_0Ok : checkNodesBT cert432xW cert432xG cert432xMask cert432xBlock5_0Pools cert432xAutos cert432xEmpty 5 cert432xBlock5_0 = true := by decide +kernel
lemma cert432xBlock5_0Mem : ∀ ns ∈ cert432xBlock5_0, Impossible cert432xG 5 (nodeValsBT cert432xW ns).toFinset := checkNodesBT_mem (by decide) cert432xPairs cert432xWOk (buildPoolsBT_sound cert432xSlicesOk) cert432xAutosOk cert432xEmptyOk cert432xBlock5_0Ok
def cert432xNodes5 : List NodeSpec := cert432xBlock5_0
def cert432xBucket5 : BT (List (List Nat)) := buildBucketsBT cert432xW cert432xNodes5
lemma cert432xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert432xG 5 xs.toFinset) cert432xBucket5 := buildBucketsBT_of_mem cert432xBlock5_0Mem
def cert432xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert432xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert432xW cert432xR cert432xSlices cert432xBlock6_0Specs
def cert432xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert432xBlock6_0Ok : checkNodesBT cert432xW cert432xG cert432xMask cert432xBlock6_0Pools cert432xAutos cert432xBucket5 6 cert432xBlock6_0 = true := by decide +kernel
lemma cert432xBlock6_0Mem : ∀ ns ∈ cert432xBlock6_0, Impossible cert432xG 6 (nodeValsBT cert432xW ns).toFinset := checkNodesBT_mem (by decide) cert432xPairs cert432xWOk (buildPoolsBT_sound cert432xSlicesOk) cert432xAutosOk cert432xBucket5Ok cert432xBlock6_0Ok
def cert432xNodes6 : List NodeSpec := cert432xBlock6_0
def cert432xBucket6 : BT (List (List Nat)) := buildBucketsBT cert432xW cert432xNodes6
lemma cert432xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert432xG 6 xs.toFinset) cert432xBucket6 := buildBucketsBT_of_mem cert432xBlock6_0Mem
lemma cert432xBound : Lower cert432xR cert432xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,8,12),(VAR 3,4,12),(VAR 5,128,160),(VAR 7,2,130)]) (by decide +kernel) cert432xBucket6Ok (by decide +kernel)
def cert434xR : List Nat := varsOf 187
def cert434xG : Nat := 0xffffffffffccffccffffffffffccffccffff888888888888ffff888888888888
def cert434xPos : List Nat := [3,3,11,11,19,19,35,35,48,48,49,49,50,50,56,56,130,130,136,136,137,137,152,152,160,160]
def cert434xNeg : List Nat := [1,2,9,10,17,18,33,34,16,32,17,33,18,34,24,40,2,128,8,128,9,129,24,144,32,128]
def cert434xMask : Nat := fullMask 26
def cert434xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x300cff,0x300c55),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x330ff,0x130aa),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xfcc00c,0x54c00c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc0ff30,0xc05530),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x300ffc0,0x100aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert434xSteps : List (Nat × Nat × Nat) := [(3,2,5)]
def cert434xW : BT Decor := buildWiresBT 3 cert434xBase cert434xSteps
def cert434xAutoList : List (List (Nat × Nat)) := [[]]
def cert434xAutos : BT (List (Nat × Nat)) := btOfList 1 cert434xAutoList
lemma cert434xPairs : goodPairs cert434xG cert434xPos cert434xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert434xBaseOk : ∀ x ∈ cert434xBase, faithful cert434xPos cert434xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert434xWOk : btAll (fun x => faithful cert434xPos cert434xNeg x ∧ x.1 < 2^256) cert434xW := buildWiresBT_faithful cert434xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert434xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert434xG = cert434xG) cert434xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert434xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 32 16,4),some (subcubeFast 24 0,4),some (subcubeFast 3 0,4),some (subcubeFast 2 1,4)]
def cert434xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert434xSliceList
lemma cert434xSlice0 : Slice cert434xR cert434xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert433xR) (qGoal := cert433xG) (by decide +kernel) cert433xBound
lemma cert434xSlice1 : Slice cert434xR cert434xG (subcubeFast 32 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert433xR) (qGoal := cert433xG) (by decide +kernel) cert433xBound
lemma cert434xSlice2 : Slice cert434xR cert434xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert434xSlice3 : Slice cert434xR cert434xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert419xR) (qGoal := cert419xG) (by decide +kernel) cert419xBound
lemma cert434xSlice4 : Slice cert434xR cert434xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert419xR) (qGoal := cert419xG) (by decide +kernel) cert419xBound
lemma cert434xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert434xR cert434xG p.1 p.2) cert434xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert434xR cert434xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert434xSlice0) (forall_cons (fun _ h => by cases h; exact cert434xSlice1) (forall_cons (fun _ h => by cases h; exact cert434xSlice2) (forall_cons (fun _ h => by cases h; exact cert434xSlice3) (forall_cons (fun _ h => by cases h; exact cert434xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert434xEmpty : BT (List (List Nat)) := BT.empty
lemma cert434xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert434xG (5 - 1) xs.toFinset) cert434xEmpty := trivial
def cert434xBlock5_0Specs : List PoolSpec := []
def cert434xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert434xW cert434xR cert434xSlices cert434xBlock5_0Specs
def cert434xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert434xBlock5_0Ok : checkNodesBT cert434xW cert434xG cert434xMask cert434xBlock5_0Pools cert434xAutos cert434xEmpty 5 cert434xBlock5_0 = true := by decide +kernel
lemma cert434xBlock5_0Mem : ∀ ns ∈ cert434xBlock5_0, Impossible cert434xG 5 (nodeValsBT cert434xW ns).toFinset := checkNodesBT_mem (by decide) cert434xPairs cert434xWOk (buildPoolsBT_sound cert434xSlicesOk) cert434xAutosOk cert434xEmptyOk cert434xBlock5_0Ok
def cert434xNodes5 : List NodeSpec := cert434xBlock5_0
def cert434xBucket5 : BT (List (List Nat)) := buildBucketsBT cert434xW cert434xNodes5
lemma cert434xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert434xG 5 xs.toFinset) cert434xBucket5 := buildBucketsBT_of_mem cert434xBlock5_0Mem
def cert434xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert434xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert434xW cert434xR cert434xSlices cert434xBlock6_0Specs
def cert434xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert434xBlock6_0Ok : checkNodesBT cert434xW cert434xG cert434xMask cert434xBlock6_0Pools cert434xAutos cert434xBucket5 6 cert434xBlock6_0 = true := by decide +kernel
lemma cert434xBlock6_0Mem : ∀ ns ∈ cert434xBlock6_0, Impossible cert434xG 6 (nodeValsBT cert434xW ns).toFinset := checkNodesBT_mem (by decide) cert434xPairs cert434xWOk (buildPoolsBT_sound cert434xSlicesOk) cert434xAutosOk cert434xBucket5Ok cert434xBlock6_0Ok
def cert434xNodes6 : List NodeSpec := cert434xBlock6_0
def cert434xBucket6 : BT (List (List Nat)) := buildBucketsBT cert434xW cert434xNodes6
lemma cert434xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert434xG 6 xs.toFinset) cert434xBucket6 := buildBucketsBT_of_mem cert434xBlock6_0Mem
lemma cert434xBound : Lower cert434xR cert434xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,128,136),(VAR 4,32,48),(VAR 5,16,48),(VAR 7,2,130)]) (by decide +kernel) cert434xBucket6Ok (by decide +kernel)
def cert436xR : List Nat := varsOf 195
def cert436xG : Nat := 0xeeeeeeeeeeeeeeeeccccccccccccccccaaaaaaaaaaaaaaaa8888888888888888
def cert436xPos : List Nat := [3,3,65,65,193,193,194]
def cert436xNeg : List Nat := [1,2,1,64,129,192,192]
def cert436xMask : Nat := fullMask 7
def cert436xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert436xSteps : List (Nat × Nat × Nat) := []
def cert436xW : BT Decor := buildWiresBT 2 cert436xBase cert436xSteps
def cert436xAutoList : List (List (Nat × Nat)) := [[]]
def cert436xAutos : BT (List (Nat × Nat)) := btOfList 1 cert436xAutoList
lemma cert436xPairs : goodPairs cert436xG cert436xPos cert436xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert436xBaseOk : ∀ x ∈ cert436xBase, faithful cert436xPos cert436xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert436xWOk : btAll (fun x => faithful cert436xPos cert436xNeg x ∧ x.1 < 2^256) cert436xW := buildWiresBT_faithful cert436xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert436xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert436xG = cert436xG) cert436xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert436xSliceList : List (Option (Nat × Nat)) := []
def cert436xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert436xSliceList
lemma cert436xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert436xR cert436xG p.1 p.2) cert436xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert436xR cert436xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert436xEmpty : BT (List (List Nat)) := BT.empty
lemma cert436xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert436xG (3 - 1) xs.toFinset) cert436xEmpty := trivial
def cert436xBlock3_0Specs : List PoolSpec := []
def cert436xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert436xW cert436xR cert436xSlices cert436xBlock3_0Specs
def cert436xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert436xBlock3_0Ok : checkNodesBT cert436xW cert436xG cert436xMask cert436xBlock3_0Pools cert436xAutos cert436xEmpty 3 cert436xBlock3_0 = true := by decide +kernel
lemma cert436xBlock3_0Mem : ∀ ns ∈ cert436xBlock3_0, Impossible cert436xG 3 (nodeValsBT cert436xW ns).toFinset := checkNodesBT_mem (by decide) cert436xPairs cert436xWOk (buildPoolsBT_sound cert436xSlicesOk) cert436xAutosOk cert436xEmptyOk cert436xBlock3_0Ok
def cert436xNodes3 : List NodeSpec := cert436xBlock3_0
def cert436xBucket3 : BT (List (List Nat)) := buildBucketsBT cert436xW cert436xNodes3
lemma cert436xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert436xG 3 xs.toFinset) cert436xBucket3 := buildBucketsBT_of_mem cert436xBlock3_0Mem
lemma cert436xBound : Lower cert436xR cert436xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert436xBucket3Ok (by decide +kernel)
def cert435xR : List Nat := varsOf 207
def cert435xG : Nat := 0xfffefffefffefffeffccffccffccffccfafafafafafafafaf888f888f888f888
def cert435xPos : List Nat := [3,3,3,3,3,3,7,7,11,11,12,12,13,13,14,14,65,65,65,65,68,68,68,70,73,130,130,130,134,136,136,137,193,193,194,194,196,200]
def cert435xNeg : List Nat := [1,2,5,6,9,10,5,6,9,10,4,8,5,9,6,10,1,9,64,129,4,6,64,6,9,2,6,128,6,9,128,9,129,192,66,192,192,192]
def cert435xMask : Nat := fullMask 38
def cert435xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3810f33ff,0x1a10b3155),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc1e80c3ff,0x416a0c2aa),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1010f0fcc0,0x14b054cc),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def cert435xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def cert435xW : BT Decor := buildWiresBT 5 cert435xBase cert435xSteps
def cert435xAutoList : List (List (Nat × Nat)) := [[]]
def cert435xAutos : BT (List (Nat × Nat)) := btOfList 1 cert435xAutoList
lemma cert435xPairs : goodPairs cert435xG cert435xPos cert435xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert435xBaseOk : ∀ x ∈ cert435xBase, faithful cert435xPos cert435xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert435xWOk : btAll (fun x => faithful cert435xPos cert435xNeg x ∧ x.1 < 2^256) cert435xW := buildWiresBT_faithful cert435xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert435xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert435xG = cert435xG) cert435xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert435xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 136 0,4),some (subcubeFast 130 0,4),some (subcubeFast 68 0,4),some (subcubeFast 65 0,4),some (subcubeFast 12 0,4),some (subcubeFast 3 0,4)]
def cert435xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert435xSliceList
lemma cert435xSlice0 : Slice cert435xR cert435xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert429xR) (qGoal := cert429xG) (by decide +kernel) cert429xBound
lemma cert435xSlice1 : Slice cert435xR cert435xG (subcubeFast 130 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert403xR) (qGoal := cert403xG) (by decide +kernel) cert403xBound
lemma cert435xSlice2 : Slice cert435xR cert435xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert433xR) (qGoal := cert433xG) (by decide +kernel) cert433xBound
lemma cert435xSlice3 : Slice cert435xR cert435xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert407xR) (qGoal := cert407xG) (by decide +kernel) cert407xBound
lemma cert435xSlice4 : Slice cert435xR cert435xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert436xR) (qGoal := cert436xG) (by decide +kernel) cert436xBound
lemma cert435xSlice5 : Slice cert435xR cert435xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert411xR) (qGoal := cert411xG) (by decide +kernel) cert411xBound
lemma cert435xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert435xR cert435xG p.1 p.2) cert435xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert435xR cert435xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert435xSlice0) (forall_cons (fun _ h => by cases h; exact cert435xSlice1) (forall_cons (fun _ h => by cases h; exact cert435xSlice2) (forall_cons (fun _ h => by cases h; exact cert435xSlice3) (forall_cons (fun _ h => by cases h; exact cert435xSlice4) (forall_cons (fun _ h => by cases h; exact cert435xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert435xEmpty : BT (List (List Nat)) := BT.empty
lemma cert435xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert435xG (5 - 1) xs.toFinset) cert435xEmpty := trivial
def cert435xBlock5_0Specs : List PoolSpec := []
def cert435xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert435xW cert435xR cert435xSlices cert435xBlock5_0Specs
def cert435xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma cert435xBlock5_0Ok : checkNodesBT cert435xW cert435xG cert435xMask cert435xBlock5_0Pools cert435xAutos cert435xEmpty 5 cert435xBlock5_0 = true := by decide +kernel
lemma cert435xBlock5_0Mem : ∀ ns ∈ cert435xBlock5_0, Impossible cert435xG 5 (nodeValsBT cert435xW ns).toFinset := checkNodesBT_mem (by decide) cert435xPairs cert435xWOk (buildPoolsBT_sound cert435xSlicesOk) cert435xAutosOk cert435xEmptyOk cert435xBlock5_0Ok
def cert435xBlock5_1Specs : List PoolSpec := []
def cert435xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert435xW cert435xR cert435xSlices cert435xBlock5_1Specs
def cert435xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma cert435xBlock5_1Ok : checkNodesBT cert435xW cert435xG cert435xMask cert435xBlock5_1Pools cert435xAutos cert435xEmpty 5 cert435xBlock5_1 = true := by decide +kernel
lemma cert435xBlock5_1Mem : ∀ ns ∈ cert435xBlock5_1, Impossible cert435xG 5 (nodeValsBT cert435xW ns).toFinset := checkNodesBT_mem (by decide) cert435xPairs cert435xWOk (buildPoolsBT_sound cert435xSlicesOk) cert435xAutosOk cert435xEmptyOk cert435xBlock5_1Ok
def cert435xNodes5 : List NodeSpec := cert435xBlock5_0 ++ cert435xBlock5_1
def cert435xBucket5 : BT (List (List Nat)) := buildBucketsBT cert435xW cert435xNodes5
lemma cert435xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert435xG 5 xs.toFinset) cert435xBucket5 := buildBucketsBT_of_mem (forall_append cert435xBlock5_0Mem cert435xBlock5_1Mem)
def cert435xBlock6_0Specs : List PoolSpec := [(2,[])]
def cert435xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert435xW cert435xR cert435xSlices cert435xBlock6_0Specs
def cert435xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma cert435xBlock6_0Ok : checkNodesBT cert435xW cert435xG cert435xMask cert435xBlock6_0Pools cert435xAutos cert435xBucket5 6 cert435xBlock6_0 = true := by decide +kernel
lemma cert435xBlock6_0Mem : ∀ ns ∈ cert435xBlock6_0, Impossible cert435xG 6 (nodeValsBT cert435xW ns).toFinset := checkNodesBT_mem (by decide) cert435xPairs cert435xWOk (buildPoolsBT_sound cert435xSlicesOk) cert435xAutosOk cert435xBucket5Ok cert435xBlock6_0Ok
def cert435xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def cert435xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert435xW cert435xR cert435xSlices cert435xBlock6_1Specs
def cert435xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma cert435xBlock6_1Ok : checkNodesBT cert435xW cert435xG cert435xMask cert435xBlock6_1Pools cert435xAutos cert435xBucket5 6 cert435xBlock6_1 = true := by decide +kernel
lemma cert435xBlock6_1Mem : ∀ ns ∈ cert435xBlock6_1, Impossible cert435xG 6 (nodeValsBT cert435xW ns).toFinset := checkNodesBT_mem (by decide) cert435xPairs cert435xWOk (buildPoolsBT_sound cert435xSlicesOk) cert435xAutosOk cert435xBucket5Ok cert435xBlock6_1Ok
def cert435xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert435xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert435xW cert435xR cert435xSlices cert435xBlock6_2Specs
def cert435xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma cert435xBlock6_2Ok : checkNodesBT cert435xW cert435xG cert435xMask cert435xBlock6_2Pools cert435xAutos cert435xBucket5 6 cert435xBlock6_2 = true := by decide +kernel
lemma cert435xBlock6_2Mem : ∀ ns ∈ cert435xBlock6_2, Impossible cert435xG 6 (nodeValsBT cert435xW ns).toFinset := checkNodesBT_mem (by decide) cert435xPairs cert435xWOk (buildPoolsBT_sound cert435xSlicesOk) cert435xAutosOk cert435xBucket5Ok cert435xBlock6_2Ok
def cert435xNodes6 : List NodeSpec := cert435xBlock6_0 ++ cert435xBlock6_1 ++ cert435xBlock6_2
def cert435xBucket6 : BT (List (List Nat)) := buildBucketsBT cert435xW cert435xNodes6
lemma cert435xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert435xG 6 xs.toFinset) cert435xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert435xBlock6_0Mem cert435xBlock6_1Mem) cert435xBlock6_2Mem)
def cert435xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def cert435xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert435xW cert435xR cert435xSlices cert435xBlock7_0Specs
def cert435xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert435xBlock7_0Ok : checkNodesBT cert435xW cert435xG cert435xMask cert435xBlock7_0Pools cert435xAutos cert435xBucket6 7 cert435xBlock7_0 = true := by decide +kernel
lemma cert435xBlock7_0Mem : ∀ ns ∈ cert435xBlock7_0, Impossible cert435xG 7 (nodeValsBT cert435xW ns).toFinset := checkNodesBT_mem (by decide) cert435xPairs cert435xWOk (buildPoolsBT_sound cert435xSlicesOk) cert435xAutosOk cert435xBucket6Ok cert435xBlock7_0Ok
def cert435xNodes7 : List NodeSpec := cert435xBlock7_0
def cert435xBucket7 : BT (List (List Nat)) := buildBucketsBT cert435xW cert435xNodes7
lemma cert435xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert435xG 7 xs.toFinset) cert435xBucket7 := buildBucketsBT_of_mem cert435xBlock7_0Mem
lemma cert435xBound : Lower cert435xR cert435xG 8 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,8,12),(VAR 3,4,12),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert435xBucket7Ok (by decide +kernel)
def cert437xR : List Nat := varsOf 219
def cert437xG : Nat := 0xffffffeeffffffeeffccffccffccffccffffaaaaffffaaaa8888888888888888
def cert437xPos : List Nat := [3,3,11,11,19,19,65,65,73,80,80,82,82,88,130,130,136,137,137,146,152,193,193,194,194,200,208]
def cert437xNeg : List Nat := [1,2,9,10,17,18,1,64,9,16,64,18,66,72,2,128,128,9,129,18,144,129,192,66,192,192,192]
def cert437xMask : Nat := fullMask 27
def cert437xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x6601ff,0x260155),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x188d83f,0x88582a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x217210c,0x2210c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4183e30,0x180a30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e03fc0,0x7c03480),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x7758000)]
def cert437xSteps : List (Nat × Nat × Nat) := []
def cert437xW : BT Decor := buildWiresBT 3 cert437xBase cert437xSteps
def cert437xAutoList : List (List (Nat × Nat)) := [[]]
def cert437xAutos : BT (List (Nat × Nat)) := btOfList 1 cert437xAutoList
lemma cert437xPairs : goodPairs cert437xG cert437xPos cert437xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert437xBaseOk : ∀ x ∈ cert437xBase, faithful cert437xPos cert437xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert437xWOk : btAll (fun x => faithful cert437xPos cert437xNeg x ∧ x.1 < 2^256) cert437xW := buildWiresBT_faithful cert437xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert437xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert437xG = cert437xG) cert437xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert437xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 8,4),some (subcubeFast 64 16,4),some (subcubeFast 24 0,4)]
def cert437xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert437xSliceList
lemma cert437xSlice0 : Slice cert437xR cert437xG (subcubeFast 128 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert430xR) (qGoal := cert430xG) (by decide +kernel) cert430xBound
lemma cert437xSlice1 : Slice cert437xR cert437xG (subcubeFast 64 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert433xR) (qGoal := cert433xG) (by decide +kernel) cert433xBound
lemma cert437xSlice2 : Slice cert437xR cert437xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert436xR) (qGoal := cert436xG) (by decide +kernel) cert436xBound
lemma cert437xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert437xR cert437xG p.1 p.2) cert437xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert437xR cert437xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert437xSlice0) (forall_cons (fun _ h => by cases h; exact cert437xSlice1) (forall_cons (fun _ h => by cases h; exact cert437xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert437xEmpty : BT (List (List Nat)) := BT.empty
lemma cert437xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert437xG (6 - 1) xs.toFinset) cert437xEmpty := trivial
def cert437xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert437xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert437xW cert437xR cert437xSlices cert437xBlock6_0Specs
def cert437xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert437xBlock6_0Ok : checkNodesBT cert437xW cert437xG cert437xMask cert437xBlock6_0Pools cert437xAutos cert437xEmpty 6 cert437xBlock6_0 = true := by decide +kernel
lemma cert437xBlock6_0Mem : ∀ ns ∈ cert437xBlock6_0, Impossible cert437xG 6 (nodeValsBT cert437xW ns).toFinset := checkNodesBT_mem (by decide) cert437xPairs cert437xWOk (buildPoolsBT_sound cert437xSlicesOk) cert437xAutosOk cert437xEmptyOk cert437xBlock6_0Ok
def cert437xNodes6 : List NodeSpec := cert437xBlock6_0
def cert437xBucket6 : BT (List (List Nat)) := buildBucketsBT cert437xW cert437xNodes6
lemma cert437xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert437xG 6 xs.toFinset) cert437xBucket6 := buildBucketsBT_of_mem cert437xBlock6_0Mem
lemma cert437xBound : Lower cert437xR cert437xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,128,136),(VAR 4,64,80),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert437xBucket6Ok (by decide +kernel)
def cert438xR : List Nat := varsOf 231
def cert438xG : Nat := 0xfffffffffefefefeffffffffccccccccfafafafafafafafa8888888888888888
def cert438xPos : List Nat := [3,3,7,7,35,35,65,65,68,68,70,70,97,100,130,130,134,160,161,161,164,193,193,194,194,196,224]
def cert438xNeg : List Nat := [1,2,5,6,33,34,1,64,4,64,6,66,33,96,2,128,6,128,33,129,132,129,192,66,192,192,192]
def cert438xMask : Nat := fullMask 27
def cert438xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x6c10ff,0x2c1055),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x181cc3f,0x814c2a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2112f0c,0x11050c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x41e3030,0x43030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e03fc0,0x7c02a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x77a8000)]
def cert438xSteps : List (Nat × Nat × Nat) := []
def cert438xW : BT Decor := buildWiresBT 3 cert438xBase cert438xSteps
def cert438xAutoList : List (List (Nat × Nat)) := [[]]
def cert438xAutos : BT (List (Nat × Nat)) := btOfList 1 cert438xAutoList
lemma cert438xPairs : goodPairs cert438xG cert438xPos cert438xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert438xBaseOk : ∀ x ∈ cert438xBase, faithful cert438xPos cert438xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert438xWOk : btAll (fun x => faithful cert438xPos cert438xNeg x ∧ x.1 < 2^256) cert438xW := buildWiresBT_faithful cert438xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert438xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert438xG = cert438xG) cert438xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert438xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 32,4),some (subcubeFast 64 4,4),some (subcubeFast 36 0,4)]
def cert438xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert438xSliceList
lemma cert438xSlice0 : Slice cert438xR cert438xG (subcubeFast 128 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert429xR) (qGoal := cert429xG) (by decide +kernel) cert429xBound
lemma cert438xSlice1 : Slice cert438xR cert438xG (subcubeFast 64 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert438xSlice2 : Slice cert438xR cert438xG (subcubeFast 36 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert436xR) (qGoal := cert436xG) (by decide +kernel) cert436xBound
lemma cert438xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert438xR cert438xG p.1 p.2) cert438xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert438xR cert438xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert438xSlice0) (forall_cons (fun _ h => by cases h; exact cert438xSlice1) (forall_cons (fun _ h => by cases h; exact cert438xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert438xEmpty : BT (List (List Nat)) := BT.empty
lemma cert438xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert438xG (6 - 1) xs.toFinset) cert438xEmpty := trivial
def cert438xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert438xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert438xW cert438xR cert438xSlices cert438xBlock6_0Specs
def cert438xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert438xBlock6_0Ok : checkNodesBT cert438xW cert438xG cert438xMask cert438xBlock6_0Pools cert438xAutos cert438xEmpty 6 cert438xBlock6_0 = true := by decide +kernel
lemma cert438xBlock6_0Mem : ∀ ns ∈ cert438xBlock6_0, Impossible cert438xG 6 (nodeValsBT cert438xW ns).toFinset := checkNodesBT_mem (by decide) cert438xPairs cert438xWOk (buildPoolsBT_sound cert438xSlicesOk) cert438xAutosOk cert438xEmptyOk cert438xBlock6_0Ok
def cert438xNodes6 : List NodeSpec := cert438xBlock6_0
def cert438xBucket6 : BT (List (List Nat)) := buildBucketsBT cert438xW cert438xNodes6
lemma cert438xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert438xG 6 xs.toFinset) cert438xBucket6 := buildBucketsBT_of_mem cert438xBlock6_0Mem
lemma cert438xBound : Lower cert438xR cert438xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,64,68),(VAR 5,128,160),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert438xBucket6Ok (by decide +kernel)
def cert439xR : List Nat := varsOf 243
def cert439xG : Nat := 0xffffffffffffeeeeffffffffccccccccffffaaaaffffaaaaffff888888888888
def cert439xPos : List Nat := [3,3,3,3,3,3,19,19,35,35,48,48,49,49,50,50,65,65,65,65,80,80,80,82,97,130,130,130,146,160,160,161,193,193,194,194,208,224]
def cert439xNeg : List Nat := [1,2,17,18,33,34,17,18,33,34,16,32,17,33,18,34,1,33,64,129,16,18,64,18,33,2,18,128,18,33,128,33,129,192,66,192,192,192]
def cert439xMask : Nat := fullMask 38
def cert439xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3810f33ff,0x1a10b3155),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc1e80c3ff,0x416a0c2aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1010f0fcc0,0x14b054cc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def cert439xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def cert439xW : BT Decor := buildWiresBT 5 cert439xBase cert439xSteps
def cert439xAutoList : List (List (Nat × Nat)) := [[]]
def cert439xAutos : BT (List (Nat × Nat)) := btOfList 1 cert439xAutoList
lemma cert439xPairs : goodPairs cert439xG cert439xPos cert439xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert439xBaseOk : ∀ x ∈ cert439xBase, faithful cert439xPos cert439xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert439xWOk : btAll (fun x => faithful cert439xPos cert439xNeg x ∧ x.1 < 2^256) cert439xW := buildWiresBT_faithful cert439xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert439xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert439xG = cert439xG) cert439xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert439xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 130 0,4),some (subcubeFast 80 0,4),some (subcubeFast 65 0,4),some (subcubeFast 48 0,4),some (subcubeFast 3 0,4)]
def cert439xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert439xSliceList
lemma cert439xSlice0 : Slice cert439xR cert439xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert430xR) (qGoal := cert430xG) (by decide +kernel) cert430xBound
lemma cert439xSlice1 : Slice cert439xR cert439xG (subcubeFast 130 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert405xR) (qGoal := cert405xG) (by decide +kernel) cert405xBound
lemma cert439xSlice2 : Slice cert439xR cert439xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert439xSlice3 : Slice cert439xR cert439xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert409xR) (qGoal := cert409xG) (by decide +kernel) cert409xBound
lemma cert439xSlice4 : Slice cert439xR cert439xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert436xR) (qGoal := cert436xG) (by decide +kernel) cert436xBound
lemma cert439xSlice5 : Slice cert439xR cert439xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert415xR) (qGoal := cert415xG) (by decide +kernel) cert415xBound
lemma cert439xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert439xR cert439xG p.1 p.2) cert439xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert439xR cert439xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert439xSlice0) (forall_cons (fun _ h => by cases h; exact cert439xSlice1) (forall_cons (fun _ h => by cases h; exact cert439xSlice2) (forall_cons (fun _ h => by cases h; exact cert439xSlice3) (forall_cons (fun _ h => by cases h; exact cert439xSlice4) (forall_cons (fun _ h => by cases h; exact cert439xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert439xEmpty : BT (List (List Nat)) := BT.empty
lemma cert439xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert439xG (5 - 1) xs.toFinset) cert439xEmpty := trivial
def cert439xBlock5_0Specs : List PoolSpec := []
def cert439xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert439xW cert439xR cert439xSlices cert439xBlock5_0Specs
def cert439xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma cert439xBlock5_0Ok : checkNodesBT cert439xW cert439xG cert439xMask cert439xBlock5_0Pools cert439xAutos cert439xEmpty 5 cert439xBlock5_0 = true := by decide +kernel
lemma cert439xBlock5_0Mem : ∀ ns ∈ cert439xBlock5_0, Impossible cert439xG 5 (nodeValsBT cert439xW ns).toFinset := checkNodesBT_mem (by decide) cert439xPairs cert439xWOk (buildPoolsBT_sound cert439xSlicesOk) cert439xAutosOk cert439xEmptyOk cert439xBlock5_0Ok
def cert439xBlock5_1Specs : List PoolSpec := []
def cert439xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert439xW cert439xR cert439xSlices cert439xBlock5_1Specs
def cert439xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma cert439xBlock5_1Ok : checkNodesBT cert439xW cert439xG cert439xMask cert439xBlock5_1Pools cert439xAutos cert439xEmpty 5 cert439xBlock5_1 = true := by decide +kernel
lemma cert439xBlock5_1Mem : ∀ ns ∈ cert439xBlock5_1, Impossible cert439xG 5 (nodeValsBT cert439xW ns).toFinset := checkNodesBT_mem (by decide) cert439xPairs cert439xWOk (buildPoolsBT_sound cert439xSlicesOk) cert439xAutosOk cert439xEmptyOk cert439xBlock5_1Ok
def cert439xNodes5 : List NodeSpec := cert439xBlock5_0 ++ cert439xBlock5_1
def cert439xBucket5 : BT (List (List Nat)) := buildBucketsBT cert439xW cert439xNodes5
lemma cert439xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert439xG 5 xs.toFinset) cert439xBucket5 := buildBucketsBT_of_mem (forall_append cert439xBlock5_0Mem cert439xBlock5_1Mem)
def cert439xBlock6_0Specs : List PoolSpec := [(2,[])]
def cert439xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert439xW cert439xR cert439xSlices cert439xBlock6_0Specs
def cert439xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma cert439xBlock6_0Ok : checkNodesBT cert439xW cert439xG cert439xMask cert439xBlock6_0Pools cert439xAutos cert439xBucket5 6 cert439xBlock6_0 = true := by decide +kernel
lemma cert439xBlock6_0Mem : ∀ ns ∈ cert439xBlock6_0, Impossible cert439xG 6 (nodeValsBT cert439xW ns).toFinset := checkNodesBT_mem (by decide) cert439xPairs cert439xWOk (buildPoolsBT_sound cert439xSlicesOk) cert439xAutosOk cert439xBucket5Ok cert439xBlock6_0Ok
def cert439xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def cert439xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert439xW cert439xR cert439xSlices cert439xBlock6_1Specs
def cert439xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma cert439xBlock6_1Ok : checkNodesBT cert439xW cert439xG cert439xMask cert439xBlock6_1Pools cert439xAutos cert439xBucket5 6 cert439xBlock6_1 = true := by decide +kernel
lemma cert439xBlock6_1Mem : ∀ ns ∈ cert439xBlock6_1, Impossible cert439xG 6 (nodeValsBT cert439xW ns).toFinset := checkNodesBT_mem (by decide) cert439xPairs cert439xWOk (buildPoolsBT_sound cert439xSlicesOk) cert439xAutosOk cert439xBucket5Ok cert439xBlock6_1Ok
def cert439xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert439xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert439xW cert439xR cert439xSlices cert439xBlock6_2Specs
def cert439xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma cert439xBlock6_2Ok : checkNodesBT cert439xW cert439xG cert439xMask cert439xBlock6_2Pools cert439xAutos cert439xBucket5 6 cert439xBlock6_2 = true := by decide +kernel
lemma cert439xBlock6_2Mem : ∀ ns ∈ cert439xBlock6_2, Impossible cert439xG 6 (nodeValsBT cert439xW ns).toFinset := checkNodesBT_mem (by decide) cert439xPairs cert439xWOk (buildPoolsBT_sound cert439xSlicesOk) cert439xAutosOk cert439xBucket5Ok cert439xBlock6_2Ok
def cert439xNodes6 : List NodeSpec := cert439xBlock6_0 ++ cert439xBlock6_1 ++ cert439xBlock6_2
def cert439xBucket6 : BT (List (List Nat)) := buildBucketsBT cert439xW cert439xNodes6
lemma cert439xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert439xG 6 xs.toFinset) cert439xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert439xBlock6_0Mem cert439xBlock6_1Mem) cert439xBlock6_2Mem)
def cert439xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def cert439xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert439xW cert439xR cert439xSlices cert439xBlock7_0Specs
def cert439xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert439xBlock7_0Ok : checkNodesBT cert439xW cert439xG cert439xMask cert439xBlock7_0Pools cert439xAutos cert439xBucket6 7 cert439xBlock7_0 = true := by decide +kernel
lemma cert439xBlock7_0Mem : ∀ ns ∈ cert439xBlock7_0, Impossible cert439xG 7 (nodeValsBT cert439xW ns).toFinset := checkNodesBT_mem (by decide) cert439xPairs cert439xWOk (buildPoolsBT_sound cert439xSlicesOk) cert439xAutosOk cert439xBucket6Ok cert439xBlock7_0Ok
def cert439xNodes7 : List NodeSpec := cert439xBlock7_0
def cert439xBucket7 : BT (List (List Nat)) := buildBucketsBT cert439xW cert439xNodes7
lemma cert439xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert439xG 7 xs.toFinset) cert439xBucket7 := buildBucketsBT_of_mem cert439xBlock7_0Mem
lemma cert439xBound : Lower cert439xR cert439xG 8 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert439xBucket7Ok (by decide +kernel)
def cert440xR := varsOf 254
def cert440xG : Nat := 0xffffffffffffffffffffffffffccffccfffffffffffffffffffffcccfcccfccc
lemma cert440xBound : Lower cert440xR cert440xG 7 := lift_of (z := 82) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 4,32,48),(VAR 6,0,64)]) (by decide +kernel) cert408xBound
def cert441xR := varsOf 253
def cert441xG : Nat := 0xfffffffffffffffffffffffffffffffffffffafafffffafafffffaaafaaafaaa
lemma cert441xBound : Lower cert441xR cert441xG 7 := lift_of (z := 161) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 5,16,48),(VAR 7,0,128)]) (by decide +kernel) cert404xBound
def cert442xR := varsOf 251
def cert442xG : Nat := 0xffffffffffffffffffffffffffccffccffffffffffffffffffffff88ff88ff88
lemma cert442xBound : Lower cert442xR cert442xG 7 := lift_of (z := 88) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 4,32,48),(VAR 6,0,64)]) (by decide +kernel) cert32xBound
def cert443xR := varsOf 247
def cert443xG : Nat := 0xfffffffffffffffffffffffffffffffffffffafafffffafafffff8f8f8f8f8f8
lemma cert443xBound : Lower cert443xR cert443xG 7 := lift_of (z := 164) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 5,16,48),(VAR 7,0,128)]) (by decide +kernel) cert430xBound
def cert444xR := varsOf 239
def cert444xG : Nat := 0xffffffffffffffffffffffffffccffccfffffffffffffffffffffffff888f888
lemma cert444xBound : Lower cert444xR cert444xG 7 := lift_of (z := 100) (o := 0) (essPairs := [(VAR 2,8,12),(VAR 5,0,32),(VAR 6,0,64)]) (by decide +kernel) cert433xBound
def cert445xR := varsOf 223
def cert445xG : Nat := 0xfffffffffffffffffffffffffffffffffffffafafffffafafffff888fffff888
lemma cert445xBound : Lower cert445xR cert445xG 7 := lift_of (z := 152) (o := 0) (essPairs := [(VAR 3,4,12),(VAR 4,0,16),(VAR 7,0,128)]) (by decide +kernel) cert429xBound
def theta3extra2xR : List Nat := varsOf 92
def theta3extra2xG : Nat := 0xfffff0f0fffff0f0f000f000f000f000fffff0f0fffff0f0f000f000f000f000
def theta3extra2xPos : List Nat := [12,12,28,28,68,68,88]
def theta3extra2xNeg : List Nat := [4,8,20,24,4,64,24]
def theta3extra2xMask : Nat := fullMask 7
def theta3extra2xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4f,0x4a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def theta3extra2xSteps : List (Nat × Nat × Nat) := []
def theta3extra2xW : BT Decor := buildWiresBT 2 theta3extra2xBase theta3extra2xSteps
def theta3extra2xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra2xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra2xAutoList
lemma theta3extra2xPairs : goodPairs theta3extra2xG theta3extra2xPos theta3extra2xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra2xBaseOk : ∀ x ∈ theta3extra2xBase, faithful theta3extra2xPos theta3extra2xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra2xWOk : btAll (fun x => faithful theta3extra2xPos theta3extra2xNeg x ∧ x.1 < 2^256) theta3extra2xW := buildWiresBT_faithful theta3extra2xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra2xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra2xG = theta3extra2xG) theta3extra2xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra2xSliceList : List (Option (Nat × Nat)) := []
def theta3extra2xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra2xSliceList
lemma theta3extra2xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra2xR theta3extra2xG p.1 p.2) theta3extra2xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra2xR theta3extra2xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra2xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra2xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra2xG (3 - 1) xs.toFinset) theta3extra2xEmpty := trivial
def theta3extra2xBlock3_0Specs : List PoolSpec := []
def theta3extra2xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra2xW theta3extra2xR theta3extra2xSlices theta3extra2xBlock3_0Specs
def theta3extra2xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra2xBlock3_0Ok : checkNodesBT theta3extra2xW theta3extra2xG theta3extra2xMask theta3extra2xBlock3_0Pools theta3extra2xAutos theta3extra2xEmpty 3 theta3extra2xBlock3_0 = true := by decide +kernel
lemma theta3extra2xBlock3_0Mem : ∀ ns ∈ theta3extra2xBlock3_0, Impossible theta3extra2xG 3 (nodeValsBT theta3extra2xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra2xPairs theta3extra2xWOk (buildPoolsBT_sound theta3extra2xSlicesOk) theta3extra2xAutosOk theta3extra2xEmptyOk theta3extra2xBlock3_0Ok
def theta3extra2xNodes3 : List NodeSpec := theta3extra2xBlock3_0
def theta3extra2xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra2xW theta3extra2xNodes3
lemma theta3extra2xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra2xG 3 xs.toFinset) theta3extra2xBucket3 := buildBucketsBT_of_mem theta3extra2xBlock3_0Mem
lemma theta3extra2xBound : Lower theta3extra2xR theta3extra2xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,64,80),(VAR 6,4,68)]) (by decide +kernel) theta3extra2xBucket3Ok (by decide +kernel)
def theta3extra3xR : List Nat := varsOf 116
def theta3extra3xG : Nat := 0xfffff0f0fffff0f0ffff000000000000fffff0f0fffff0f0ffff000000000000
def theta3extra3xPos : List Nat := [48,48,52,52,68,80,80,100]
def theta3extra3xNeg : List Nat := [16,32,20,36,4,16,64,36]
def theta3extra3xMask : Nat := fullMask 8
def theta3extra3xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c,0x9c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x6f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def theta3extra3xSteps : List (Nat × Nat × Nat) := []
def theta3extra3xW : BT Decor := buildWiresBT 2 theta3extra3xBase theta3extra3xSteps
def theta3extra3xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra3xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra3xAutoList
lemma theta3extra3xPairs : goodPairs theta3extra3xG theta3extra3xPos theta3extra3xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra3xBaseOk : ∀ x ∈ theta3extra3xBase, faithful theta3extra3xPos theta3extra3xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra3xWOk : btAll (fun x => faithful theta3extra3xPos theta3extra3xNeg x ∧ x.1 < 2^256) theta3extra3xW := buildWiresBT_faithful theta3extra3xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra3xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra3xG = theta3extra3xG) theta3extra3xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra3xSliceList : List (Option (Nat × Nat)) := []
def theta3extra3xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra3xSliceList
lemma theta3extra3xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra3xR theta3extra3xG p.1 p.2) theta3extra3xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra3xR theta3extra3xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra3xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra3xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra3xG (3 - 1) xs.toFinset) theta3extra3xEmpty := trivial
def theta3extra3xBlock3_0Specs : List PoolSpec := []
def theta3extra3xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra3xW theta3extra3xR theta3extra3xSlices theta3extra3xBlock3_0Specs
def theta3extra3xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra3xBlock3_0Ok : checkNodesBT theta3extra3xW theta3extra3xG theta3extra3xMask theta3extra3xBlock3_0Pools theta3extra3xAutos theta3extra3xEmpty 3 theta3extra3xBlock3_0 = true := by decide +kernel
lemma theta3extra3xBlock3_0Mem : ∀ ns ∈ theta3extra3xBlock3_0, Impossible theta3extra3xG 3 (nodeValsBT theta3extra3xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra3xPairs theta3extra3xWOk (buildPoolsBT_sound theta3extra3xSlicesOk) theta3extra3xAutosOk theta3extra3xEmptyOk theta3extra3xBlock3_0Ok
def theta3extra3xNodes3 : List NodeSpec := theta3extra3xBlock3_0
def theta3extra3xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra3xW theta3extra3xNodes3
lemma theta3extra3xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra3xG 3 xs.toFinset) theta3extra3xBucket3 := buildBucketsBT_of_mem theta3extra3xBlock3_0Mem
lemma theta3extra3xBound : Lower theta3extra3xR theta3extra3xG 4 := lower_of_forestBT (essPairs := [(VAR 2,64,68),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,4,68)]) (by decide +kernel) theta3extra3xBucket3Ok (by decide +kernel)
def theta3extra4xR : List Nat := varsOf 172
def theta3extra4xG : Nat := 0xffffffffff00ff00ffffffffff00ff00f000f000f000f000f000f000f000f000
def theta3extra4xPos : List Nat := [12,12,44,44,136,136,164]
def theta3extra4xNeg : List Nat := [4,8,36,40,8,128,36]
def theta3extra4xMask : Nat := fullMask 7
def theta3extra4xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x45),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def theta3extra4xSteps : List (Nat × Nat × Nat) := []
def theta3extra4xW : BT Decor := buildWiresBT 2 theta3extra4xBase theta3extra4xSteps
def theta3extra4xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra4xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra4xAutoList
lemma theta3extra4xPairs : goodPairs theta3extra4xG theta3extra4xPos theta3extra4xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra4xBaseOk : ∀ x ∈ theta3extra4xBase, faithful theta3extra4xPos theta3extra4xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra4xWOk : btAll (fun x => faithful theta3extra4xPos theta3extra4xNeg x ∧ x.1 < 2^256) theta3extra4xW := buildWiresBT_faithful theta3extra4xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra4xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra4xG = theta3extra4xG) theta3extra4xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra4xSliceList : List (Option (Nat × Nat)) := []
def theta3extra4xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra4xSliceList
lemma theta3extra4xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra4xR theta3extra4xG p.1 p.2) theta3extra4xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra4xR theta3extra4xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra4xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra4xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra4xG (3 - 1) xs.toFinset) theta3extra4xEmpty := trivial
def theta3extra4xBlock3_0Specs : List PoolSpec := []
def theta3extra4xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra4xW theta3extra4xR theta3extra4xSlices theta3extra4xBlock3_0Specs
def theta3extra4xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra4xBlock3_0Ok : checkNodesBT theta3extra4xW theta3extra4xG theta3extra4xMask theta3extra4xBlock3_0Pools theta3extra4xAutos theta3extra4xEmpty 3 theta3extra4xBlock3_0 = true := by decide +kernel
lemma theta3extra4xBlock3_0Mem : ∀ ns ∈ theta3extra4xBlock3_0, Impossible theta3extra4xG 3 (nodeValsBT theta3extra4xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra4xPairs theta3extra4xWOk (buildPoolsBT_sound theta3extra4xSlicesOk) theta3extra4xAutosOk theta3extra4xEmptyOk theta3extra4xBlock3_0Ok
def theta3extra4xNodes3 : List NodeSpec := theta3extra4xBlock3_0
def theta3extra4xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra4xW theta3extra4xNodes3
lemma theta3extra4xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra4xG 3 xs.toFinset) theta3extra4xBucket3 := buildBucketsBT_of_mem theta3extra4xBlock3_0Mem
lemma theta3extra4xBound : Lower theta3extra4xR theta3extra4xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,128,160),(VAR 7,8,136)]) (by decide +kernel) theta3extra4xBucket3Ok (by decide +kernel)
def theta3extra5xR : List Nat := varsOf 184
def theta3extra5xG : Nat := 0xffffffffff00ff00ffffffffff00ff00ffff000000000000ffff000000000000
def theta3extra5xPos : List Nat := [48,48,56,56,136,152,160,160]
def theta3extra5xNeg : List Nat := [16,32,24,40,8,24,32,128]
def theta3extra5xMask : Nat := fullMask 8
def theta3extra5xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def theta3extra5xSteps : List (Nat × Nat × Nat) := []
def theta3extra5xW : BT Decor := buildWiresBT 2 theta3extra5xBase theta3extra5xSteps
def theta3extra5xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra5xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra5xAutoList
lemma theta3extra5xPairs : goodPairs theta3extra5xG theta3extra5xPos theta3extra5xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra5xBaseOk : ∀ x ∈ theta3extra5xBase, faithful theta3extra5xPos theta3extra5xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra5xWOk : btAll (fun x => faithful theta3extra5xPos theta3extra5xNeg x ∧ x.1 < 2^256) theta3extra5xW := buildWiresBT_faithful theta3extra5xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra5xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra5xG = theta3extra5xG) theta3extra5xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra5xSliceList : List (Option (Nat × Nat)) := []
def theta3extra5xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra5xSliceList
lemma theta3extra5xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra5xR theta3extra5xG p.1 p.2) theta3extra5xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra5xR theta3extra5xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra5xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra5xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra5xG (3 - 1) xs.toFinset) theta3extra5xEmpty := trivial
def theta3extra5xBlock3_0Specs : List PoolSpec := []
def theta3extra5xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra5xW theta3extra5xR theta3extra5xSlices theta3extra5xBlock3_0Specs
def theta3extra5xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra5xBlock3_0Ok : checkNodesBT theta3extra5xW theta3extra5xG theta3extra5xMask theta3extra5xBlock3_0Pools theta3extra5xAutos theta3extra5xEmpty 3 theta3extra5xBlock3_0 = true := by decide +kernel
lemma theta3extra5xBlock3_0Mem : ∀ ns ∈ theta3extra5xBlock3_0, Impossible theta3extra5xG 3 (nodeValsBT theta3extra5xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra5xPairs theta3extra5xWOk (buildPoolsBT_sound theta3extra5xSlicesOk) theta3extra5xAutosOk theta3extra5xEmptyOk theta3extra5xBlock3_0Ok
def theta3extra5xNodes3 : List NodeSpec := theta3extra5xBlock3_0
def theta3extra5xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra5xW theta3extra5xNodes3
lemma theta3extra5xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra5xG 3 xs.toFinset) theta3extra5xBucket3 := buildBucketsBT_of_mem theta3extra5xBlock3_0Mem
lemma theta3extra5xBound : Lower theta3extra5xR theta3extra5xG 4 := lower_of_forestBT (essPairs := [(VAR 3,128,136),(VAR 4,32,48),(VAR 5,16,48),(VAR 7,8,136)]) (by decide +kernel) theta3extra5xBucket3Ok (by decide +kernel)
def theta3extra6xR : List Nat := varsOf 204
def theta3extra6xG : Nat := 0xfff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f000f000f000f000
def theta3extra6xPos : List Nat := [12,12,68,68,196,196,200]
def theta3extra6xNeg : List Nat := [4,8,4,64,132,192,192]
def theta3extra6xMask : Nat := fullMask 7
def theta3extra6xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def theta3extra6xSteps : List (Nat × Nat × Nat) := []
def theta3extra6xW : BT Decor := buildWiresBT 2 theta3extra6xBase theta3extra6xSteps
def theta3extra6xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra6xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra6xAutoList
lemma theta3extra6xPairs : goodPairs theta3extra6xG theta3extra6xPos theta3extra6xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra6xBaseOk : ∀ x ∈ theta3extra6xBase, faithful theta3extra6xPos theta3extra6xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra6xWOk : btAll (fun x => faithful theta3extra6xPos theta3extra6xNeg x ∧ x.1 < 2^256) theta3extra6xW := buildWiresBT_faithful theta3extra6xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra6xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra6xG = theta3extra6xG) theta3extra6xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra6xSliceList : List (Option (Nat × Nat)) := []
def theta3extra6xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra6xSliceList
lemma theta3extra6xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra6xR theta3extra6xG p.1 p.2) theta3extra6xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra6xR theta3extra6xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra6xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra6xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra6xG (3 - 1) xs.toFinset) theta3extra6xEmpty := trivial
def theta3extra6xBlock3_0Specs : List PoolSpec := []
def theta3extra6xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra6xW theta3extra6xR theta3extra6xSlices theta3extra6xBlock3_0Specs
def theta3extra6xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra6xBlock3_0Ok : checkNodesBT theta3extra6xW theta3extra6xG theta3extra6xMask theta3extra6xBlock3_0Pools theta3extra6xAutos theta3extra6xEmpty 3 theta3extra6xBlock3_0 = true := by decide +kernel
lemma theta3extra6xBlock3_0Mem : ∀ ns ∈ theta3extra6xBlock3_0, Impossible theta3extra6xG 3 (nodeValsBT theta3extra6xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra6xPairs theta3extra6xWOk (buildPoolsBT_sound theta3extra6xSlicesOk) theta3extra6xAutosOk theta3extra6xEmptyOk theta3extra6xBlock3_0Ok
def theta3extra6xNodes3 : List NodeSpec := theta3extra6xBlock3_0
def theta3extra6xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra6xW theta3extra6xNodes3
lemma theta3extra6xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra6xG 3 xs.toFinset) theta3extra6xBucket3 := buildBucketsBT_of_mem theta3extra6xBlock3_0Mem
lemma theta3extra6xBound : Lower theta3extra6xR theta3extra6xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) theta3extra6xBucket3Ok (by decide +kernel)
def theta3extra7xR : List Nat := varsOf 240
def theta3extra7xG : Nat := 0xffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000
def theta3extra7xPos : List Nat := [48,48,80,80,208,208,224]
def theta3extra7xNeg : List Nat := [16,32,16,64,144,192,192]
def theta3extra7xMask : Nat := fullMask 7
def theta3extra7xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x15),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def theta3extra7xSteps : List (Nat × Nat × Nat) := []
def theta3extra7xW : BT Decor := buildWiresBT 2 theta3extra7xBase theta3extra7xSteps
def theta3extra7xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra7xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra7xAutoList
lemma theta3extra7xPairs : goodPairs theta3extra7xG theta3extra7xPos theta3extra7xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra7xBaseOk : ∀ x ∈ theta3extra7xBase, faithful theta3extra7xPos theta3extra7xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra7xWOk : btAll (fun x => faithful theta3extra7xPos theta3extra7xNeg x ∧ x.1 < 2^256) theta3extra7xW := buildWiresBT_faithful theta3extra7xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra7xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra7xG = theta3extra7xG) theta3extra7xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra7xSliceList : List (Option (Nat × Nat)) := []
def theta3extra7xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra7xSliceList
lemma theta3extra7xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra7xR theta3extra7xG p.1 p.2) theta3extra7xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra7xR theta3extra7xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra7xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra7xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra7xG (3 - 1) xs.toFinset) theta3extra7xEmpty := trivial
def theta3extra7xBlock3_0Specs : List PoolSpec := []
def theta3extra7xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra7xW theta3extra7xR theta3extra7xSlices theta3extra7xBlock3_0Specs
def theta3extra7xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra7xBlock3_0Ok : checkNodesBT theta3extra7xW theta3extra7xG theta3extra7xMask theta3extra7xBlock3_0Pools theta3extra7xAutos theta3extra7xEmpty 3 theta3extra7xBlock3_0 = true := by decide +kernel
lemma theta3extra7xBlock3_0Mem : ∀ ns ∈ theta3extra7xBlock3_0, Impossible theta3extra7xG 3 (nodeValsBT theta3extra7xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra7xPairs theta3extra7xWOk (buildPoolsBT_sound theta3extra7xSlicesOk) theta3extra7xAutosOk theta3extra7xEmptyOk theta3extra7xBlock3_0Ok
def theta3extra7xNodes3 : List NodeSpec := theta3extra7xBlock3_0
def theta3extra7xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra7xW theta3extra7xNodes3
lemma theta3extra7xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra7xG 3 xs.toFinset) theta3extra7xBucket3 := buildBucketsBT_of_mem theta3extra7xBlock3_0Mem
lemma theta3extra7xBound : Lower theta3extra7xR theta3extra7xG 4 := lower_of_forestBT (essPairs := [(VAR 4,32,48),(VAR 5,16,48),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) theta3extra7xBucket3Ok (by decide +kernel)
def theta3extra1xR : List Nat := varsOf 252
def theta3extra1xG : Nat := 0xfffffffffffffff0ffffffffff00ff00fffff0f0fffff0f0fffff000f000f000
def theta3extra1xPos : List Nat := [12,12,12,12,12,12,28,28,44,44,48,48,52,52,56,56,68,68,68,68,80,80,80,88,100,136,136,136,152,160,160,164,196,196,200,200,208,224]
def theta3extra1xNeg : List Nat := [4,8,20,24,36,40,20,24,36,40,16,32,20,36,24,40,4,36,64,132,16,24,64,24,36,8,24,128,24,36,128,36,132,192,72,192,192,192]
def theta3extra1xMask : Nat := fullMask 38
def theta3extra1xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3810f33ff,0x1a10b3155),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc1e80c3ff,0x416a0c2aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1010f0fcc0,0x14b054cc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def theta3extra1xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def theta3extra1xW : BT Decor := buildWiresBT 5 theta3extra1xBase theta3extra1xSteps
def theta3extra1xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra1xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra1xAutoList
lemma theta3extra1xPairs : goodPairs theta3extra1xG theta3extra1xPos theta3extra1xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra1xBaseOk : ∀ x ∈ theta3extra1xBase, faithful theta3extra1xPos theta3extra1xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra1xWOk : btAll (fun x => faithful theta3extra1xPos theta3extra1xNeg x ∧ x.1 < 2^256) theta3extra1xW := buildWiresBT_faithful theta3extra1xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra1xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra1xG = theta3extra1xG) theta3extra1xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra1xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 136 0,4),some (subcubeFast 80 0,4),some (subcubeFast 68 0,4),some (subcubeFast 48 0,4),some (subcubeFast 12 0,4)]
def theta3extra1xSlices : BT (Option (Nat × Nat)) := btOfList 3 theta3extra1xSliceList
lemma theta3extra1xSlice0 : Slice theta3extra1xR theta3extra1xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra2xR) (qGoal := theta3extra2xG) (by decide +kernel) theta3extra2xBound
lemma theta3extra1xSlice1 : Slice theta3extra1xR theta3extra1xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra3xR) (qGoal := theta3extra3xG) (by decide +kernel) theta3extra3xBound
lemma theta3extra1xSlice2 : Slice theta3extra1xR theta3extra1xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra4xR) (qGoal := theta3extra4xG) (by decide +kernel) theta3extra4xBound
lemma theta3extra1xSlice3 : Slice theta3extra1xR theta3extra1xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra5xR) (qGoal := theta3extra5xG) (by decide +kernel) theta3extra5xBound
lemma theta3extra1xSlice4 : Slice theta3extra1xR theta3extra1xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra6xR) (qGoal := theta3extra6xG) (by decide +kernel) theta3extra6xBound
lemma theta3extra1xSlice5 : Slice theta3extra1xR theta3extra1xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra7xR) (qGoal := theta3extra7xG) (by decide +kernel) theta3extra7xBound
lemma theta3extra1xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra1xR theta3extra1xG p.1 p.2) theta3extra1xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra1xR theta3extra1xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact theta3extra1xSlice0) (forall_cons (fun _ h => by cases h; exact theta3extra1xSlice1) (forall_cons (fun _ h => by cases h; exact theta3extra1xSlice2) (forall_cons (fun _ h => by cases h; exact theta3extra1xSlice3) (forall_cons (fun _ h => by cases h; exact theta3extra1xSlice4) (forall_cons (fun _ h => by cases h; exact theta3extra1xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def theta3extra1xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra1xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra1xG (5 - 1) xs.toFinset) theta3extra1xEmpty := trivial
def theta3extra1xBlock5_0Specs : List PoolSpec := []
def theta3extra1xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra1xW theta3extra1xR theta3extra1xSlices theta3extra1xBlock5_0Specs
def theta3extra1xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma theta3extra1xBlock5_0Ok : checkNodesBT theta3extra1xW theta3extra1xG theta3extra1xMask theta3extra1xBlock5_0Pools theta3extra1xAutos theta3extra1xEmpty 5 theta3extra1xBlock5_0 = true := by decide +kernel
lemma theta3extra1xBlock5_0Mem : ∀ ns ∈ theta3extra1xBlock5_0, Impossible theta3extra1xG 5 (nodeValsBT theta3extra1xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra1xPairs theta3extra1xWOk (buildPoolsBT_sound theta3extra1xSlicesOk) theta3extra1xAutosOk theta3extra1xEmptyOk theta3extra1xBlock5_0Ok
def theta3extra1xBlock5_1Specs : List PoolSpec := []
def theta3extra1xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra1xW theta3extra1xR theta3extra1xSlices theta3extra1xBlock5_1Specs
def theta3extra1xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma theta3extra1xBlock5_1Ok : checkNodesBT theta3extra1xW theta3extra1xG theta3extra1xMask theta3extra1xBlock5_1Pools theta3extra1xAutos theta3extra1xEmpty 5 theta3extra1xBlock5_1 = true := by decide +kernel
lemma theta3extra1xBlock5_1Mem : ∀ ns ∈ theta3extra1xBlock5_1, Impossible theta3extra1xG 5 (nodeValsBT theta3extra1xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra1xPairs theta3extra1xWOk (buildPoolsBT_sound theta3extra1xSlicesOk) theta3extra1xAutosOk theta3extra1xEmptyOk theta3extra1xBlock5_1Ok
def theta3extra1xNodes5 : List NodeSpec := theta3extra1xBlock5_0 ++ theta3extra1xBlock5_1
def theta3extra1xBucket5 : BT (List (List Nat)) := buildBucketsBT theta3extra1xW theta3extra1xNodes5
lemma theta3extra1xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra1xG 5 xs.toFinset) theta3extra1xBucket5 := buildBucketsBT_of_mem (forall_append theta3extra1xBlock5_0Mem theta3extra1xBlock5_1Mem)
def theta3extra1xBlock6_0Specs : List PoolSpec := [(2,[])]
def theta3extra1xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra1xW theta3extra1xR theta3extra1xSlices theta3extra1xBlock6_0Specs
def theta3extra1xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma theta3extra1xBlock6_0Ok : checkNodesBT theta3extra1xW theta3extra1xG theta3extra1xMask theta3extra1xBlock6_0Pools theta3extra1xAutos theta3extra1xBucket5 6 theta3extra1xBlock6_0 = true := by decide +kernel
lemma theta3extra1xBlock6_0Mem : ∀ ns ∈ theta3extra1xBlock6_0, Impossible theta3extra1xG 6 (nodeValsBT theta3extra1xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra1xPairs theta3extra1xWOk (buildPoolsBT_sound theta3extra1xSlicesOk) theta3extra1xAutosOk theta3extra1xBucket5Ok theta3extra1xBlock6_0Ok
def theta3extra1xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def theta3extra1xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 theta3extra1xW theta3extra1xR theta3extra1xSlices theta3extra1xBlock6_1Specs
def theta3extra1xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma theta3extra1xBlock6_1Ok : checkNodesBT theta3extra1xW theta3extra1xG theta3extra1xMask theta3extra1xBlock6_1Pools theta3extra1xAutos theta3extra1xBucket5 6 theta3extra1xBlock6_1 = true := by decide +kernel
lemma theta3extra1xBlock6_1Mem : ∀ ns ∈ theta3extra1xBlock6_1, Impossible theta3extra1xG 6 (nodeValsBT theta3extra1xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra1xPairs theta3extra1xWOk (buildPoolsBT_sound theta3extra1xSlicesOk) theta3extra1xAutosOk theta3extra1xBucket5Ok theta3extra1xBlock6_1Ok
def theta3extra1xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def theta3extra1xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra1xW theta3extra1xR theta3extra1xSlices theta3extra1xBlock6_2Specs
def theta3extra1xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma theta3extra1xBlock6_2Ok : checkNodesBT theta3extra1xW theta3extra1xG theta3extra1xMask theta3extra1xBlock6_2Pools theta3extra1xAutos theta3extra1xBucket5 6 theta3extra1xBlock6_2 = true := by decide +kernel
lemma theta3extra1xBlock6_2Mem : ∀ ns ∈ theta3extra1xBlock6_2, Impossible theta3extra1xG 6 (nodeValsBT theta3extra1xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra1xPairs theta3extra1xWOk (buildPoolsBT_sound theta3extra1xSlicesOk) theta3extra1xAutosOk theta3extra1xBucket5Ok theta3extra1xBlock6_2Ok
def theta3extra1xNodes6 : List NodeSpec := theta3extra1xBlock6_0 ++ theta3extra1xBlock6_1 ++ theta3extra1xBlock6_2
def theta3extra1xBucket6 : BT (List (List Nat)) := buildBucketsBT theta3extra1xW theta3extra1xNodes6
lemma theta3extra1xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra1xG 6 xs.toFinset) theta3extra1xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append theta3extra1xBlock6_0Mem theta3extra1xBlock6_1Mem) theta3extra1xBlock6_2Mem)
def theta3extra1xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def theta3extra1xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 theta3extra1xW theta3extra1xR theta3extra1xSlices theta3extra1xBlock7_0Specs
def theta3extra1xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma theta3extra1xBlock7_0Ok : checkNodesBT theta3extra1xW theta3extra1xG theta3extra1xMask theta3extra1xBlock7_0Pools theta3extra1xAutos theta3extra1xBucket6 7 theta3extra1xBlock7_0 = true := by decide +kernel
lemma theta3extra1xBlock7_0Mem : ∀ ns ∈ theta3extra1xBlock7_0, Impossible theta3extra1xG 7 (nodeValsBT theta3extra1xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra1xPairs theta3extra1xWOk (buildPoolsBT_sound theta3extra1xSlicesOk) theta3extra1xAutosOk theta3extra1xBucket6Ok theta3extra1xBlock7_0Ok
def theta3extra1xNodes7 : List NodeSpec := theta3extra1xBlock7_0
def theta3extra1xBucket7 : BT (List (List Nat)) := buildBucketsBT theta3extra1xW theta3extra1xNodes7
lemma theta3extra1xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra1xG 7 xs.toFinset) theta3extra1xBucket7 := buildBucketsBT_of_mem theta3extra1xBlock7_0Mem
lemma theta3extra1xBound : Lower theta3extra1xR theta3extra1xG 8 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) theta3extra1xBucket7Ok (by decide +kernel)
def theta3extra0xR := varsOf 254
def theta3extra0xG : Nat := 0xfffffffffffffffcffffffffffccffccfffff0f0fffff0f0fffff000f000f000
lemma theta3extra0xBound : Lower theta3extra0xR theta3extra0xG 9 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,128,130)]) (by decide +kernel) theta3extra1xBound
def theta3extra10xR : List Nat := varsOf 83
def theta3extra10xG : Nat := 0xffffaaaaffffaaaa8888888888888888ffffaaaaffffaaaa8888888888888888
def theta3extra10xPos : List Nat := [3,3,19,19,65,65,82]
def theta3extra10xNeg : List Nat := [1,2,17,18,1,64,18]
def theta3extra10xMask : Nat := fullMask 7
def theta3extra10xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x4a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def theta3extra10xSteps : List (Nat × Nat × Nat) := []
def theta3extra10xW : BT Decor := buildWiresBT 2 theta3extra10xBase theta3extra10xSteps
def theta3extra10xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra10xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra10xAutoList
lemma theta3extra10xPairs : goodPairs theta3extra10xG theta3extra10xPos theta3extra10xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra10xBaseOk : ∀ x ∈ theta3extra10xBase, faithful theta3extra10xPos theta3extra10xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra10xWOk : btAll (fun x => faithful theta3extra10xPos theta3extra10xNeg x ∧ x.1 < 2^256) theta3extra10xW := buildWiresBT_faithful theta3extra10xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra10xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra10xG = theta3extra10xG) theta3extra10xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra10xSliceList : List (Option (Nat × Nat)) := []
def theta3extra10xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra10xSliceList
lemma theta3extra10xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra10xR theta3extra10xG p.1 p.2) theta3extra10xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra10xR theta3extra10xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra10xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra10xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra10xG (3 - 1) xs.toFinset) theta3extra10xEmpty := trivial
def theta3extra10xBlock3_0Specs : List PoolSpec := []
def theta3extra10xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra10xW theta3extra10xR theta3extra10xSlices theta3extra10xBlock3_0Specs
def theta3extra10xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra10xBlock3_0Ok : checkNodesBT theta3extra10xW theta3extra10xG theta3extra10xMask theta3extra10xBlock3_0Pools theta3extra10xAutos theta3extra10xEmpty 3 theta3extra10xBlock3_0 = true := by decide +kernel
lemma theta3extra10xBlock3_0Mem : ∀ ns ∈ theta3extra10xBlock3_0, Impossible theta3extra10xG 3 (nodeValsBT theta3extra10xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra10xPairs theta3extra10xWOk (buildPoolsBT_sound theta3extra10xSlicesOk) theta3extra10xAutosOk theta3extra10xEmptyOk theta3extra10xBlock3_0Ok
def theta3extra10xNodes3 : List NodeSpec := theta3extra10xBlock3_0
def theta3extra10xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra10xW theta3extra10xNodes3
lemma theta3extra10xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra10xG 3 xs.toFinset) theta3extra10xBucket3 := buildBucketsBT_of_mem theta3extra10xBlock3_0Mem
lemma theta3extra10xBound : Lower theta3extra10xR theta3extra10xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,64,80),(VAR 6,1,65)]) (by decide +kernel) theta3extra10xBucket3Ok (by decide +kernel)
def theta3extra11xR : List Nat := varsOf 113
def theta3extra11xG : Nat := 0xffffaaaaffffaaaaffff000000000000ffffaaaaffffaaaaffff000000000000
def theta3extra11xPos : List Nat := [48,48,49,49,65,80,80,97]
def theta3extra11xNeg : List Nat := [16,32,17,33,1,16,64,33]
def theta3extra11xMask : Nat := fullMask 8
def theta3extra11xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x9c,0x9c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x6f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def theta3extra11xSteps : List (Nat × Nat × Nat) := []
def theta3extra11xW : BT Decor := buildWiresBT 2 theta3extra11xBase theta3extra11xSteps
def theta3extra11xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra11xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra11xAutoList
lemma theta3extra11xPairs : goodPairs theta3extra11xG theta3extra11xPos theta3extra11xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra11xBaseOk : ∀ x ∈ theta3extra11xBase, faithful theta3extra11xPos theta3extra11xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra11xWOk : btAll (fun x => faithful theta3extra11xPos theta3extra11xNeg x ∧ x.1 < 2^256) theta3extra11xW := buildWiresBT_faithful theta3extra11xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra11xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra11xG = theta3extra11xG) theta3extra11xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra11xSliceList : List (Option (Nat × Nat)) := []
def theta3extra11xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra11xSliceList
lemma theta3extra11xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra11xR theta3extra11xG p.1 p.2) theta3extra11xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra11xR theta3extra11xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra11xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra11xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra11xG (3 - 1) xs.toFinset) theta3extra11xEmpty := trivial
def theta3extra11xBlock3_0Specs : List PoolSpec := []
def theta3extra11xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra11xW theta3extra11xR theta3extra11xSlices theta3extra11xBlock3_0Specs
def theta3extra11xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra11xBlock3_0Ok : checkNodesBT theta3extra11xW theta3extra11xG theta3extra11xMask theta3extra11xBlock3_0Pools theta3extra11xAutos theta3extra11xEmpty 3 theta3extra11xBlock3_0 = true := by decide +kernel
lemma theta3extra11xBlock3_0Mem : ∀ ns ∈ theta3extra11xBlock3_0, Impossible theta3extra11xG 3 (nodeValsBT theta3extra11xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra11xPairs theta3extra11xWOk (buildPoolsBT_sound theta3extra11xSlicesOk) theta3extra11xAutosOk theta3extra11xEmptyOk theta3extra11xBlock3_0Ok
def theta3extra11xNodes3 : List NodeSpec := theta3extra11xBlock3_0
def theta3extra11xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra11xW theta3extra11xNodes3
lemma theta3extra11xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra11xG 3 xs.toFinset) theta3extra11xBucket3 := buildBucketsBT_of_mem theta3extra11xBlock3_0Mem
lemma theta3extra11xBound : Lower theta3extra11xR theta3extra11xG 4 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65)]) (by decide +kernel) theta3extra11xBucket3Ok (by decide +kernel)
def theta3extra12xR : List Nat := varsOf 163
def theta3extra12xG : Nat := 0xffffffffccccccccffffffffcccccccc88888888888888888888888888888888
def theta3extra12xPos : List Nat := [3,3,35,35,130,130,161]
def theta3extra12xNeg : List Nat := [1,2,33,34,2,128,33]
def theta3extra12xMask : Nat := fullMask 7
def theta3extra12xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def theta3extra12xSteps : List (Nat × Nat × Nat) := []
def theta3extra12xW : BT Decor := buildWiresBT 2 theta3extra12xBase theta3extra12xSteps
def theta3extra12xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra12xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra12xAutoList
lemma theta3extra12xPairs : goodPairs theta3extra12xG theta3extra12xPos theta3extra12xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra12xBaseOk : ∀ x ∈ theta3extra12xBase, faithful theta3extra12xPos theta3extra12xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra12xWOk : btAll (fun x => faithful theta3extra12xPos theta3extra12xNeg x ∧ x.1 < 2^256) theta3extra12xW := buildWiresBT_faithful theta3extra12xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra12xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra12xG = theta3extra12xG) theta3extra12xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra12xSliceList : List (Option (Nat × Nat)) := []
def theta3extra12xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra12xSliceList
lemma theta3extra12xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra12xR theta3extra12xG p.1 p.2) theta3extra12xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra12xR theta3extra12xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra12xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra12xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra12xG (3 - 1) xs.toFinset) theta3extra12xEmpty := trivial
def theta3extra12xBlock3_0Specs : List PoolSpec := []
def theta3extra12xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra12xW theta3extra12xR theta3extra12xSlices theta3extra12xBlock3_0Specs
def theta3extra12xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra12xBlock3_0Ok : checkNodesBT theta3extra12xW theta3extra12xG theta3extra12xMask theta3extra12xBlock3_0Pools theta3extra12xAutos theta3extra12xEmpty 3 theta3extra12xBlock3_0 = true := by decide +kernel
lemma theta3extra12xBlock3_0Mem : ∀ ns ∈ theta3extra12xBlock3_0, Impossible theta3extra12xG 3 (nodeValsBT theta3extra12xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra12xPairs theta3extra12xWOk (buildPoolsBT_sound theta3extra12xSlicesOk) theta3extra12xAutosOk theta3extra12xEmptyOk theta3extra12xBlock3_0Ok
def theta3extra12xNodes3 : List NodeSpec := theta3extra12xBlock3_0
def theta3extra12xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra12xW theta3extra12xNodes3
lemma theta3extra12xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra12xG 3 xs.toFinset) theta3extra12xBucket3 := buildBucketsBT_of_mem theta3extra12xBlock3_0Mem
lemma theta3extra12xBound : Lower theta3extra12xR theta3extra12xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,128,160),(VAR 7,2,130)]) (by decide +kernel) theta3extra12xBucket3Ok (by decide +kernel)
def theta3extra13xR : List Nat := varsOf 178
def theta3extra13xG : Nat := 0xffffffffccccccccffffffffccccccccffff000000000000ffff000000000000
def theta3extra13xPos : List Nat := [48,48,50,50,130,146,160,160]
def theta3extra13xNeg : List Nat := [16,32,18,34,2,18,32,128]
def theta3extra13xMask : Nat := fullMask 8
def theta3extra13xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def theta3extra13xSteps : List (Nat × Nat × Nat) := []
def theta3extra13xW : BT Decor := buildWiresBT 2 theta3extra13xBase theta3extra13xSteps
def theta3extra13xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra13xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra13xAutoList
lemma theta3extra13xPairs : goodPairs theta3extra13xG theta3extra13xPos theta3extra13xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra13xBaseOk : ∀ x ∈ theta3extra13xBase, faithful theta3extra13xPos theta3extra13xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra13xWOk : btAll (fun x => faithful theta3extra13xPos theta3extra13xNeg x ∧ x.1 < 2^256) theta3extra13xW := buildWiresBT_faithful theta3extra13xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra13xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra13xG = theta3extra13xG) theta3extra13xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra13xSliceList : List (Option (Nat × Nat)) := []
def theta3extra13xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra13xSliceList
lemma theta3extra13xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra13xR theta3extra13xG p.1 p.2) theta3extra13xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra13xR theta3extra13xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra13xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra13xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra13xG (3 - 1) xs.toFinset) theta3extra13xEmpty := trivial
def theta3extra13xBlock3_0Specs : List PoolSpec := []
def theta3extra13xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra13xW theta3extra13xR theta3extra13xSlices theta3extra13xBlock3_0Specs
def theta3extra13xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra13xBlock3_0Ok : checkNodesBT theta3extra13xW theta3extra13xG theta3extra13xMask theta3extra13xBlock3_0Pools theta3extra13xAutos theta3extra13xEmpty 3 theta3extra13xBlock3_0 = true := by decide +kernel
lemma theta3extra13xBlock3_0Mem : ∀ ns ∈ theta3extra13xBlock3_0, Impossible theta3extra13xG 3 (nodeValsBT theta3extra13xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra13xPairs theta3extra13xWOk (buildPoolsBT_sound theta3extra13xSlicesOk) theta3extra13xAutosOk theta3extra13xEmptyOk theta3extra13xBlock3_0Ok
def theta3extra13xNodes3 : List NodeSpec := theta3extra13xBlock3_0
def theta3extra13xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra13xW theta3extra13xNodes3
lemma theta3extra13xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra13xG 3 xs.toFinset) theta3extra13xBucket3 := buildBucketsBT_of_mem theta3extra13xBlock3_0Mem
lemma theta3extra13xBound : Lower theta3extra13xR theta3extra13xG 4 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 4,32,48),(VAR 5,16,48),(VAR 7,2,130)]) (by decide +kernel) theta3extra13xBucket3Ok (by decide +kernel)
def theta3extra14xR : List Nat := varsOf 195
def theta3extra14xG : Nat := 0xeeeeeeeeeeeeeeeeccccccccccccccccaaaaaaaaaaaaaaaa8888888888888888
def theta3extra14xPos : List Nat := [3,3,65,65,193,193,194]
def theta3extra14xNeg : List Nat := [1,2,1,64,129,192,192]
def theta3extra14xMask : Nat := fullMask 7
def theta3extra14xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def theta3extra14xSteps : List (Nat × Nat × Nat) := []
def theta3extra14xW : BT Decor := buildWiresBT 2 theta3extra14xBase theta3extra14xSteps
def theta3extra14xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra14xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra14xAutoList
lemma theta3extra14xPairs : goodPairs theta3extra14xG theta3extra14xPos theta3extra14xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra14xBaseOk : ∀ x ∈ theta3extra14xBase, faithful theta3extra14xPos theta3extra14xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra14xWOk : btAll (fun x => faithful theta3extra14xPos theta3extra14xNeg x ∧ x.1 < 2^256) theta3extra14xW := buildWiresBT_faithful theta3extra14xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra14xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra14xG = theta3extra14xG) theta3extra14xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra14xSliceList : List (Option (Nat × Nat)) := []
def theta3extra14xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra14xSliceList
lemma theta3extra14xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra14xR theta3extra14xG p.1 p.2) theta3extra14xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra14xR theta3extra14xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra14xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra14xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra14xG (3 - 1) xs.toFinset) theta3extra14xEmpty := trivial
def theta3extra14xBlock3_0Specs : List PoolSpec := []
def theta3extra14xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra14xW theta3extra14xR theta3extra14xSlices theta3extra14xBlock3_0Specs
def theta3extra14xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra14xBlock3_0Ok : checkNodesBT theta3extra14xW theta3extra14xG theta3extra14xMask theta3extra14xBlock3_0Pools theta3extra14xAutos theta3extra14xEmpty 3 theta3extra14xBlock3_0 = true := by decide +kernel
lemma theta3extra14xBlock3_0Mem : ∀ ns ∈ theta3extra14xBlock3_0, Impossible theta3extra14xG 3 (nodeValsBT theta3extra14xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra14xPairs theta3extra14xWOk (buildPoolsBT_sound theta3extra14xSlicesOk) theta3extra14xAutosOk theta3extra14xEmptyOk theta3extra14xBlock3_0Ok
def theta3extra14xNodes3 : List NodeSpec := theta3extra14xBlock3_0
def theta3extra14xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra14xW theta3extra14xNodes3
lemma theta3extra14xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra14xG 3 xs.toFinset) theta3extra14xBucket3 := buildBucketsBT_of_mem theta3extra14xBlock3_0Mem
lemma theta3extra14xBound : Lower theta3extra14xR theta3extra14xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) theta3extra14xBucket3Ok (by decide +kernel)
def theta3extra9xR : List Nat := varsOf 243
def theta3extra9xG : Nat := 0xffffffffffffeeeeffffffffccccccccffffaaaaffffaaaaffff888888888888
def theta3extra9xPos : List Nat := [3,3,3,3,3,3,19,19,35,35,48,48,49,49,50,50,65,65,65,65,80,80,80,82,97,130,130,130,146,160,160,161,193,193,194,194,208,224]
def theta3extra9xNeg : List Nat := [1,2,17,18,33,34,17,18,33,34,16,32,17,33,18,34,1,33,64,129,16,18,64,18,33,2,18,128,18,33,128,33,129,192,66,192,192,192]
def theta3extra9xMask : Nat := fullMask 38
def theta3extra9xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3810f33ff,0x1a10b3155),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc1e80c3ff,0x416a0c2aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1010f0fcc0,0x14b054cc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def theta3extra9xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def theta3extra9xW : BT Decor := buildWiresBT 5 theta3extra9xBase theta3extra9xSteps
def theta3extra9xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra9xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra9xAutoList
lemma theta3extra9xPairs : goodPairs theta3extra9xG theta3extra9xPos theta3extra9xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra9xBaseOk : ∀ x ∈ theta3extra9xBase, faithful theta3extra9xPos theta3extra9xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra9xWOk : btAll (fun x => faithful theta3extra9xPos theta3extra9xNeg x ∧ x.1 < 2^256) theta3extra9xW := buildWiresBT_faithful theta3extra9xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra9xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra9xG = theta3extra9xG) theta3extra9xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra9xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 130 0,4),some (subcubeFast 80 0,4),some (subcubeFast 65 0,4),some (subcubeFast 48 0,4),some (subcubeFast 3 0,4)]
def theta3extra9xSlices : BT (Option (Nat × Nat)) := btOfList 3 theta3extra9xSliceList
lemma theta3extra9xSlice0 : Slice theta3extra9xR theta3extra9xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra10xR) (qGoal := theta3extra10xG) (by decide +kernel) theta3extra10xBound
lemma theta3extra9xSlice1 : Slice theta3extra9xR theta3extra9xG (subcubeFast 130 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra11xR) (qGoal := theta3extra11xG) (by decide +kernel) theta3extra11xBound
lemma theta3extra9xSlice2 : Slice theta3extra9xR theta3extra9xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra12xR) (qGoal := theta3extra12xG) (by decide +kernel) theta3extra12xBound
lemma theta3extra9xSlice3 : Slice theta3extra9xR theta3extra9xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra13xR) (qGoal := theta3extra13xG) (by decide +kernel) theta3extra13xBound
lemma theta3extra9xSlice4 : Slice theta3extra9xR theta3extra9xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra14xR) (qGoal := theta3extra14xG) (by decide +kernel) theta3extra14xBound
lemma theta3extra9xSlice5 : Slice theta3extra9xR theta3extra9xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra7xR) (qGoal := theta3extra7xG) (by decide +kernel) theta3extra7xBound
lemma theta3extra9xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra9xR theta3extra9xG p.1 p.2) theta3extra9xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra9xR theta3extra9xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact theta3extra9xSlice0) (forall_cons (fun _ h => by cases h; exact theta3extra9xSlice1) (forall_cons (fun _ h => by cases h; exact theta3extra9xSlice2) (forall_cons (fun _ h => by cases h; exact theta3extra9xSlice3) (forall_cons (fun _ h => by cases h; exact theta3extra9xSlice4) (forall_cons (fun _ h => by cases h; exact theta3extra9xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def theta3extra9xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra9xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra9xG (5 - 1) xs.toFinset) theta3extra9xEmpty := trivial
def theta3extra9xBlock5_0Specs : List PoolSpec := []
def theta3extra9xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra9xW theta3extra9xR theta3extra9xSlices theta3extra9xBlock5_0Specs
def theta3extra9xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma theta3extra9xBlock5_0Ok : checkNodesBT theta3extra9xW theta3extra9xG theta3extra9xMask theta3extra9xBlock5_0Pools theta3extra9xAutos theta3extra9xEmpty 5 theta3extra9xBlock5_0 = true := by decide +kernel
lemma theta3extra9xBlock5_0Mem : ∀ ns ∈ theta3extra9xBlock5_0, Impossible theta3extra9xG 5 (nodeValsBT theta3extra9xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra9xPairs theta3extra9xWOk (buildPoolsBT_sound theta3extra9xSlicesOk) theta3extra9xAutosOk theta3extra9xEmptyOk theta3extra9xBlock5_0Ok
def theta3extra9xBlock5_1Specs : List PoolSpec := []
def theta3extra9xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra9xW theta3extra9xR theta3extra9xSlices theta3extra9xBlock5_1Specs
def theta3extra9xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma theta3extra9xBlock5_1Ok : checkNodesBT theta3extra9xW theta3extra9xG theta3extra9xMask theta3extra9xBlock5_1Pools theta3extra9xAutos theta3extra9xEmpty 5 theta3extra9xBlock5_1 = true := by decide +kernel
lemma theta3extra9xBlock5_1Mem : ∀ ns ∈ theta3extra9xBlock5_1, Impossible theta3extra9xG 5 (nodeValsBT theta3extra9xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra9xPairs theta3extra9xWOk (buildPoolsBT_sound theta3extra9xSlicesOk) theta3extra9xAutosOk theta3extra9xEmptyOk theta3extra9xBlock5_1Ok
def theta3extra9xNodes5 : List NodeSpec := theta3extra9xBlock5_0 ++ theta3extra9xBlock5_1
def theta3extra9xBucket5 : BT (List (List Nat)) := buildBucketsBT theta3extra9xW theta3extra9xNodes5
lemma theta3extra9xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra9xG 5 xs.toFinset) theta3extra9xBucket5 := buildBucketsBT_of_mem (forall_append theta3extra9xBlock5_0Mem theta3extra9xBlock5_1Mem)
def theta3extra9xBlock6_0Specs : List PoolSpec := [(2,[])]
def theta3extra9xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra9xW theta3extra9xR theta3extra9xSlices theta3extra9xBlock6_0Specs
def theta3extra9xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma theta3extra9xBlock6_0Ok : checkNodesBT theta3extra9xW theta3extra9xG theta3extra9xMask theta3extra9xBlock6_0Pools theta3extra9xAutos theta3extra9xBucket5 6 theta3extra9xBlock6_0 = true := by decide +kernel
lemma theta3extra9xBlock6_0Mem : ∀ ns ∈ theta3extra9xBlock6_0, Impossible theta3extra9xG 6 (nodeValsBT theta3extra9xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra9xPairs theta3extra9xWOk (buildPoolsBT_sound theta3extra9xSlicesOk) theta3extra9xAutosOk theta3extra9xBucket5Ok theta3extra9xBlock6_0Ok
def theta3extra9xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def theta3extra9xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 theta3extra9xW theta3extra9xR theta3extra9xSlices theta3extra9xBlock6_1Specs
def theta3extra9xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma theta3extra9xBlock6_1Ok : checkNodesBT theta3extra9xW theta3extra9xG theta3extra9xMask theta3extra9xBlock6_1Pools theta3extra9xAutos theta3extra9xBucket5 6 theta3extra9xBlock6_1 = true := by decide +kernel
lemma theta3extra9xBlock6_1Mem : ∀ ns ∈ theta3extra9xBlock6_1, Impossible theta3extra9xG 6 (nodeValsBT theta3extra9xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra9xPairs theta3extra9xWOk (buildPoolsBT_sound theta3extra9xSlicesOk) theta3extra9xAutosOk theta3extra9xBucket5Ok theta3extra9xBlock6_1Ok
def theta3extra9xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def theta3extra9xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra9xW theta3extra9xR theta3extra9xSlices theta3extra9xBlock6_2Specs
def theta3extra9xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma theta3extra9xBlock6_2Ok : checkNodesBT theta3extra9xW theta3extra9xG theta3extra9xMask theta3extra9xBlock6_2Pools theta3extra9xAutos theta3extra9xBucket5 6 theta3extra9xBlock6_2 = true := by decide +kernel
lemma theta3extra9xBlock6_2Mem : ∀ ns ∈ theta3extra9xBlock6_2, Impossible theta3extra9xG 6 (nodeValsBT theta3extra9xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra9xPairs theta3extra9xWOk (buildPoolsBT_sound theta3extra9xSlicesOk) theta3extra9xAutosOk theta3extra9xBucket5Ok theta3extra9xBlock6_2Ok
def theta3extra9xNodes6 : List NodeSpec := theta3extra9xBlock6_0 ++ theta3extra9xBlock6_1 ++ theta3extra9xBlock6_2
def theta3extra9xBucket6 : BT (List (List Nat)) := buildBucketsBT theta3extra9xW theta3extra9xNodes6
lemma theta3extra9xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra9xG 6 xs.toFinset) theta3extra9xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append theta3extra9xBlock6_0Mem theta3extra9xBlock6_1Mem) theta3extra9xBlock6_2Mem)
def theta3extra9xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def theta3extra9xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 theta3extra9xW theta3extra9xR theta3extra9xSlices theta3extra9xBlock7_0Specs
def theta3extra9xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma theta3extra9xBlock7_0Ok : checkNodesBT theta3extra9xW theta3extra9xG theta3extra9xMask theta3extra9xBlock7_0Pools theta3extra9xAutos theta3extra9xBucket6 7 theta3extra9xBlock7_0 = true := by decide +kernel
lemma theta3extra9xBlock7_0Mem : ∀ ns ∈ theta3extra9xBlock7_0, Impossible theta3extra9xG 7 (nodeValsBT theta3extra9xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra9xPairs theta3extra9xWOk (buildPoolsBT_sound theta3extra9xSlicesOk) theta3extra9xAutosOk theta3extra9xBucket6Ok theta3extra9xBlock7_0Ok
def theta3extra9xNodes7 : List NodeSpec := theta3extra9xBlock7_0
def theta3extra9xBucket7 : BT (List (List Nat)) := buildBucketsBT theta3extra9xW theta3extra9xNodes7
lemma theta3extra9xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra9xG 7 xs.toFinset) theta3extra9xBucket7 := buildBucketsBT_of_mem theta3extra9xBlock7_0Mem
lemma theta3extra9xBound : Lower theta3extra9xR theta3extra9xG 8 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) theta3extra9xBucket7Ok (by decide +kernel)
def theta3extra8xR := varsOf 251
def theta3extra8xG : Nat := 0xffffffffffffffeeffffffffffccffccffffaaaaffffaaaaffff888888888888
lemma theta3extra8xBound : Lower theta3extra8xR theta3extra8xG 9 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,128,136)]) (by decide +kernel) theta3extra9xBound
def theta3extra17xR : List Nat := varsOf 71
def theta3extra17xG : Nat := 0xfafafafafafafafa8888888888888888fafafafafafafafa8888888888888888
def theta3extra17xPos : List Nat := [3,3,7,7,65,65,70]
def theta3extra17xNeg : List Nat := [1,2,5,6,1,64,6]
def theta3extra17xMask : Nat := fullMask 7
def theta3extra17xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x4a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def theta3extra17xSteps : List (Nat × Nat × Nat) := []
def theta3extra17xW : BT Decor := buildWiresBT 2 theta3extra17xBase theta3extra17xSteps
def theta3extra17xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra17xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra17xAutoList
lemma theta3extra17xPairs : goodPairs theta3extra17xG theta3extra17xPos theta3extra17xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra17xBaseOk : ∀ x ∈ theta3extra17xBase, faithful theta3extra17xPos theta3extra17xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra17xWOk : btAll (fun x => faithful theta3extra17xPos theta3extra17xNeg x ∧ x.1 < 2^256) theta3extra17xW := buildWiresBT_faithful theta3extra17xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra17xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra17xG = theta3extra17xG) theta3extra17xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra17xSliceList : List (Option (Nat × Nat)) := []
def theta3extra17xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra17xSliceList
lemma theta3extra17xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra17xR theta3extra17xG p.1 p.2) theta3extra17xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra17xR theta3extra17xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra17xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra17xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra17xG (3 - 1) xs.toFinset) theta3extra17xEmpty := trivial
def theta3extra17xBlock3_0Specs : List PoolSpec := []
def theta3extra17xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra17xW theta3extra17xR theta3extra17xSlices theta3extra17xBlock3_0Specs
def theta3extra17xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra17xBlock3_0Ok : checkNodesBT theta3extra17xW theta3extra17xG theta3extra17xMask theta3extra17xBlock3_0Pools theta3extra17xAutos theta3extra17xEmpty 3 theta3extra17xBlock3_0 = true := by decide +kernel
lemma theta3extra17xBlock3_0Mem : ∀ ns ∈ theta3extra17xBlock3_0, Impossible theta3extra17xG 3 (nodeValsBT theta3extra17xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra17xPairs theta3extra17xWOk (buildPoolsBT_sound theta3extra17xSlicesOk) theta3extra17xAutosOk theta3extra17xEmptyOk theta3extra17xBlock3_0Ok
def theta3extra17xNodes3 : List NodeSpec := theta3extra17xBlock3_0
def theta3extra17xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra17xW theta3extra17xNodes3
lemma theta3extra17xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra17xG 3 xs.toFinset) theta3extra17xBucket3 := buildBucketsBT_of_mem theta3extra17xBlock3_0Mem
lemma theta3extra17xBound : Lower theta3extra17xR theta3extra17xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,64,68),(VAR 6,1,65)]) (by decide +kernel) theta3extra17xBucket3Ok (by decide +kernel)
def theta3extra18xR : List Nat := varsOf 77
def theta3extra18xG : Nat := 0xfafafafafafafafaf000f000f000f000fafafafafafafafaf000f000f000f000
def theta3extra18xPos : List Nat := [12,12,13,13,65,68,68,73]
def theta3extra18xNeg : List Nat := [4,8,5,9,1,4,64,9]
def theta3extra18xMask : Nat := fullMask 8
def theta3extra18xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x9c,0x9c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x6f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def theta3extra18xSteps : List (Nat × Nat × Nat) := []
def theta3extra18xW : BT Decor := buildWiresBT 2 theta3extra18xBase theta3extra18xSteps
def theta3extra18xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra18xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra18xAutoList
lemma theta3extra18xPairs : goodPairs theta3extra18xG theta3extra18xPos theta3extra18xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra18xBaseOk : ∀ x ∈ theta3extra18xBase, faithful theta3extra18xPos theta3extra18xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra18xWOk : btAll (fun x => faithful theta3extra18xPos theta3extra18xNeg x ∧ x.1 < 2^256) theta3extra18xW := buildWiresBT_faithful theta3extra18xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra18xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra18xG = theta3extra18xG) theta3extra18xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra18xSliceList : List (Option (Nat × Nat)) := []
def theta3extra18xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra18xSliceList
lemma theta3extra18xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra18xR theta3extra18xG p.1 p.2) theta3extra18xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra18xR theta3extra18xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra18xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra18xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra18xG (3 - 1) xs.toFinset) theta3extra18xEmpty := trivial
def theta3extra18xBlock3_0Specs : List PoolSpec := []
def theta3extra18xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra18xW theta3extra18xR theta3extra18xSlices theta3extra18xBlock3_0Specs
def theta3extra18xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra18xBlock3_0Ok : checkNodesBT theta3extra18xW theta3extra18xG theta3extra18xMask theta3extra18xBlock3_0Pools theta3extra18xAutos theta3extra18xEmpty 3 theta3extra18xBlock3_0 = true := by decide +kernel
lemma theta3extra18xBlock3_0Mem : ∀ ns ∈ theta3extra18xBlock3_0, Impossible theta3extra18xG 3 (nodeValsBT theta3extra18xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra18xPairs theta3extra18xWOk (buildPoolsBT_sound theta3extra18xSlicesOk) theta3extra18xAutosOk theta3extra18xEmptyOk theta3extra18xBlock3_0Ok
def theta3extra18xNodes3 : List NodeSpec := theta3extra18xBlock3_0
def theta3extra18xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra18xW theta3extra18xNodes3
lemma theta3extra18xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra18xG 3 xs.toFinset) theta3extra18xBucket3 := buildBucketsBT_of_mem theta3extra18xBlock3_0Mem
lemma theta3extra18xBound : Lower theta3extra18xR theta3extra18xG 4 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,8,12),(VAR 3,4,12),(VAR 6,1,65)]) (by decide +kernel) theta3extra18xBucket3Ok (by decide +kernel)
def theta3extra19xR : List Nat := varsOf 139
def theta3extra19xG : Nat := 0xffccffccffccffccffccffccffccffcc88888888888888888888888888888888
def theta3extra19xPos : List Nat := [3,3,11,11,130,130,137]
def theta3extra19xNeg : List Nat := [1,2,9,10,2,128,9]
def theta3extra19xMask : Nat := fullMask 7
def theta3extra19xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def theta3extra19xSteps : List (Nat × Nat × Nat) := []
def theta3extra19xW : BT Decor := buildWiresBT 2 theta3extra19xBase theta3extra19xSteps
def theta3extra19xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra19xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra19xAutoList
lemma theta3extra19xPairs : goodPairs theta3extra19xG theta3extra19xPos theta3extra19xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra19xBaseOk : ∀ x ∈ theta3extra19xBase, faithful theta3extra19xPos theta3extra19xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra19xWOk : btAll (fun x => faithful theta3extra19xPos theta3extra19xNeg x ∧ x.1 < 2^256) theta3extra19xW := buildWiresBT_faithful theta3extra19xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra19xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra19xG = theta3extra19xG) theta3extra19xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra19xSliceList : List (Option (Nat × Nat)) := []
def theta3extra19xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra19xSliceList
lemma theta3extra19xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra19xR theta3extra19xG p.1 p.2) theta3extra19xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra19xR theta3extra19xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra19xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra19xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra19xG (3 - 1) xs.toFinset) theta3extra19xEmpty := trivial
def theta3extra19xBlock3_0Specs : List PoolSpec := []
def theta3extra19xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra19xW theta3extra19xR theta3extra19xSlices theta3extra19xBlock3_0Specs
def theta3extra19xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra19xBlock3_0Ok : checkNodesBT theta3extra19xW theta3extra19xG theta3extra19xMask theta3extra19xBlock3_0Pools theta3extra19xAutos theta3extra19xEmpty 3 theta3extra19xBlock3_0 = true := by decide +kernel
lemma theta3extra19xBlock3_0Mem : ∀ ns ∈ theta3extra19xBlock3_0, Impossible theta3extra19xG 3 (nodeValsBT theta3extra19xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra19xPairs theta3extra19xWOk (buildPoolsBT_sound theta3extra19xSlicesOk) theta3extra19xAutosOk theta3extra19xEmptyOk theta3extra19xBlock3_0Ok
def theta3extra19xNodes3 : List NodeSpec := theta3extra19xBlock3_0
def theta3extra19xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra19xW theta3extra19xNodes3
lemma theta3extra19xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra19xG 3 xs.toFinset) theta3extra19xBucket3 := buildBucketsBT_of_mem theta3extra19xBlock3_0Mem
lemma theta3extra19xBound : Lower theta3extra19xR theta3extra19xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,128,136),(VAR 7,2,130)]) (by decide +kernel) theta3extra19xBucket3Ok (by decide +kernel)
def theta3extra20xR : List Nat := varsOf 142
def theta3extra20xG : Nat := 0xffccffccffccffccffccffccffccffccf000f000f000f000f000f000f000f000
def theta3extra20xPos : List Nat := [12,12,14,14,130,134,136,136]
def theta3extra20xNeg : List Nat := [4,8,6,10,2,6,8,128]
def theta3extra20xMask : Nat := fullMask 8
def theta3extra20xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def theta3extra20xSteps : List (Nat × Nat × Nat) := []
def theta3extra20xW : BT Decor := buildWiresBT 2 theta3extra20xBase theta3extra20xSteps
def theta3extra20xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra20xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra20xAutoList
lemma theta3extra20xPairs : goodPairs theta3extra20xG theta3extra20xPos theta3extra20xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra20xBaseOk : ∀ x ∈ theta3extra20xBase, faithful theta3extra20xPos theta3extra20xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra20xWOk : btAll (fun x => faithful theta3extra20xPos theta3extra20xNeg x ∧ x.1 < 2^256) theta3extra20xW := buildWiresBT_faithful theta3extra20xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra20xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra20xG = theta3extra20xG) theta3extra20xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra20xSliceList : List (Option (Nat × Nat)) := []
def theta3extra20xSlices : BT (Option (Nat × Nat)) := btOfList 1 theta3extra20xSliceList
lemma theta3extra20xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra20xR theta3extra20xG p.1 p.2) theta3extra20xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra20xR theta3extra20xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def theta3extra20xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra20xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra20xG (3 - 1) xs.toFinset) theta3extra20xEmpty := trivial
def theta3extra20xBlock3_0Specs : List PoolSpec := []
def theta3extra20xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra20xW theta3extra20xR theta3extra20xSlices theta3extra20xBlock3_0Specs
def theta3extra20xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma theta3extra20xBlock3_0Ok : checkNodesBT theta3extra20xW theta3extra20xG theta3extra20xMask theta3extra20xBlock3_0Pools theta3extra20xAutos theta3extra20xEmpty 3 theta3extra20xBlock3_0 = true := by decide +kernel
lemma theta3extra20xBlock3_0Mem : ∀ ns ∈ theta3extra20xBlock3_0, Impossible theta3extra20xG 3 (nodeValsBT theta3extra20xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra20xPairs theta3extra20xWOk (buildPoolsBT_sound theta3extra20xSlicesOk) theta3extra20xAutosOk theta3extra20xEmptyOk theta3extra20xBlock3_0Ok
def theta3extra20xNodes3 : List NodeSpec := theta3extra20xBlock3_0
def theta3extra20xBucket3 : BT (List (List Nat)) := buildBucketsBT theta3extra20xW theta3extra20xNodes3
lemma theta3extra20xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra20xG 3 xs.toFinset) theta3extra20xBucket3 := buildBucketsBT_of_mem theta3extra20xBlock3_0Mem
lemma theta3extra20xBound : Lower theta3extra20xR theta3extra20xG 4 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 7,2,130)]) (by decide +kernel) theta3extra20xBucket3Ok (by decide +kernel)
def theta3extra16xR : List Nat := varsOf 207
def theta3extra16xG : Nat := 0xfffefffefffefffeffccffccffccffccfafafafafafafafaf888f888f888f888
def theta3extra16xPos : List Nat := [3,3,3,3,3,3,7,7,11,11,12,12,13,13,14,14,65,65,65,65,68,68,68,70,73,130,130,130,134,136,136,137,193,193,194,194,196,200]
def theta3extra16xNeg : List Nat := [1,2,5,6,9,10,5,6,9,10,4,8,5,9,6,10,1,9,64,129,4,6,64,6,9,2,6,128,6,9,128,9,129,192,66,192,192,192]
def theta3extra16xMask : Nat := fullMask 38
def theta3extra16xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3810f33ff,0x1a10b3155),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc1e80c3ff,0x416a0c2aa),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1010f0fcc0,0x14b054cc),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def theta3extra16xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def theta3extra16xW : BT Decor := buildWiresBT 5 theta3extra16xBase theta3extra16xSteps
def theta3extra16xAutoList : List (List (Nat × Nat)) := [[]]
def theta3extra16xAutos : BT (List (Nat × Nat)) := btOfList 1 theta3extra16xAutoList
lemma theta3extra16xPairs : goodPairs theta3extra16xG theta3extra16xPos theta3extra16xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra16xBaseOk : ∀ x ∈ theta3extra16xBase, faithful theta3extra16xPos theta3extra16xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra16xWOk : btAll (fun x => faithful theta3extra16xPos theta3extra16xNeg x ∧ x.1 < 2^256) theta3extra16xW := buildWiresBT_faithful theta3extra16xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma theta3extra16xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw theta3extra16xG = theta3extra16xG) theta3extra16xAutos := btAll_ofList (autos_of (by decide +kernel))
def theta3extra16xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 136 0,4),some (subcubeFast 130 0,4),some (subcubeFast 68 0,4),some (subcubeFast 65 0,4),some (subcubeFast 12 0,4),some (subcubeFast 3 0,4)]
def theta3extra16xSlices : BT (Option (Nat × Nat)) := btOfList 3 theta3extra16xSliceList
lemma theta3extra16xSlice0 : Slice theta3extra16xR theta3extra16xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra17xR) (qGoal := theta3extra17xG) (by decide +kernel) theta3extra17xBound
lemma theta3extra16xSlice1 : Slice theta3extra16xR theta3extra16xG (subcubeFast 130 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra18xR) (qGoal := theta3extra18xG) (by decide +kernel) theta3extra18xBound
lemma theta3extra16xSlice2 : Slice theta3extra16xR theta3extra16xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra19xR) (qGoal := theta3extra19xG) (by decide +kernel) theta3extra19xBound
lemma theta3extra16xSlice3 : Slice theta3extra16xR theta3extra16xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra20xR) (qGoal := theta3extra20xG) (by decide +kernel) theta3extra20xBound
lemma theta3extra16xSlice4 : Slice theta3extra16xR theta3extra16xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra14xR) (qGoal := theta3extra14xG) (by decide +kernel) theta3extra14xBound
lemma theta3extra16xSlice5 : Slice theta3extra16xR theta3extra16xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := theta3extra6xR) (qGoal := theta3extra6xG) (by decide +kernel) theta3extra6xBound
lemma theta3extra16xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice theta3extra16xR theta3extra16xG p.1 p.2) theta3extra16xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice theta3extra16xR theta3extra16xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact theta3extra16xSlice0) (forall_cons (fun _ h => by cases h; exact theta3extra16xSlice1) (forall_cons (fun _ h => by cases h; exact theta3extra16xSlice2) (forall_cons (fun _ h => by cases h; exact theta3extra16xSlice3) (forall_cons (fun _ h => by cases h; exact theta3extra16xSlice4) (forall_cons (fun _ h => by cases h; exact theta3extra16xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def theta3extra16xEmpty : BT (List (List Nat)) := BT.empty
lemma theta3extra16xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra16xG (5 - 1) xs.toFinset) theta3extra16xEmpty := trivial
def theta3extra16xBlock5_0Specs : List PoolSpec := []
def theta3extra16xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra16xW theta3extra16xR theta3extra16xSlices theta3extra16xBlock5_0Specs
def theta3extra16xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma theta3extra16xBlock5_0Ok : checkNodesBT theta3extra16xW theta3extra16xG theta3extra16xMask theta3extra16xBlock5_0Pools theta3extra16xAutos theta3extra16xEmpty 5 theta3extra16xBlock5_0 = true := by decide +kernel
lemma theta3extra16xBlock5_0Mem : ∀ ns ∈ theta3extra16xBlock5_0, Impossible theta3extra16xG 5 (nodeValsBT theta3extra16xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra16xPairs theta3extra16xWOk (buildPoolsBT_sound theta3extra16xSlicesOk) theta3extra16xAutosOk theta3extra16xEmptyOk theta3extra16xBlock5_0Ok
def theta3extra16xBlock5_1Specs : List PoolSpec := []
def theta3extra16xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra16xW theta3extra16xR theta3extra16xSlices theta3extra16xBlock5_1Specs
def theta3extra16xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma theta3extra16xBlock5_1Ok : checkNodesBT theta3extra16xW theta3extra16xG theta3extra16xMask theta3extra16xBlock5_1Pools theta3extra16xAutos theta3extra16xEmpty 5 theta3extra16xBlock5_1 = true := by decide +kernel
lemma theta3extra16xBlock5_1Mem : ∀ ns ∈ theta3extra16xBlock5_1, Impossible theta3extra16xG 5 (nodeValsBT theta3extra16xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra16xPairs theta3extra16xWOk (buildPoolsBT_sound theta3extra16xSlicesOk) theta3extra16xAutosOk theta3extra16xEmptyOk theta3extra16xBlock5_1Ok
def theta3extra16xNodes5 : List NodeSpec := theta3extra16xBlock5_0 ++ theta3extra16xBlock5_1
def theta3extra16xBucket5 : BT (List (List Nat)) := buildBucketsBT theta3extra16xW theta3extra16xNodes5
lemma theta3extra16xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra16xG 5 xs.toFinset) theta3extra16xBucket5 := buildBucketsBT_of_mem (forall_append theta3extra16xBlock5_0Mem theta3extra16xBlock5_1Mem)
def theta3extra16xBlock6_0Specs : List PoolSpec := [(2,[])]
def theta3extra16xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra16xW theta3extra16xR theta3extra16xSlices theta3extra16xBlock6_0Specs
def theta3extra16xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma theta3extra16xBlock6_0Ok : checkNodesBT theta3extra16xW theta3extra16xG theta3extra16xMask theta3extra16xBlock6_0Pools theta3extra16xAutos theta3extra16xBucket5 6 theta3extra16xBlock6_0 = true := by decide +kernel
lemma theta3extra16xBlock6_0Mem : ∀ ns ∈ theta3extra16xBlock6_0, Impossible theta3extra16xG 6 (nodeValsBT theta3extra16xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra16xPairs theta3extra16xWOk (buildPoolsBT_sound theta3extra16xSlicesOk) theta3extra16xAutosOk theta3extra16xBucket5Ok theta3extra16xBlock6_0Ok
def theta3extra16xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def theta3extra16xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 theta3extra16xW theta3extra16xR theta3extra16xSlices theta3extra16xBlock6_1Specs
def theta3extra16xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma theta3extra16xBlock6_1Ok : checkNodesBT theta3extra16xW theta3extra16xG theta3extra16xMask theta3extra16xBlock6_1Pools theta3extra16xAutos theta3extra16xBucket5 6 theta3extra16xBlock6_1 = true := by decide +kernel
lemma theta3extra16xBlock6_1Mem : ∀ ns ∈ theta3extra16xBlock6_1, Impossible theta3extra16xG 6 (nodeValsBT theta3extra16xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra16xPairs theta3extra16xWOk (buildPoolsBT_sound theta3extra16xSlicesOk) theta3extra16xAutosOk theta3extra16xBucket5Ok theta3extra16xBlock6_1Ok
def theta3extra16xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def theta3extra16xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 theta3extra16xW theta3extra16xR theta3extra16xSlices theta3extra16xBlock6_2Specs
def theta3extra16xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma theta3extra16xBlock6_2Ok : checkNodesBT theta3extra16xW theta3extra16xG theta3extra16xMask theta3extra16xBlock6_2Pools theta3extra16xAutos theta3extra16xBucket5 6 theta3extra16xBlock6_2 = true := by decide +kernel
lemma theta3extra16xBlock6_2Mem : ∀ ns ∈ theta3extra16xBlock6_2, Impossible theta3extra16xG 6 (nodeValsBT theta3extra16xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra16xPairs theta3extra16xWOk (buildPoolsBT_sound theta3extra16xSlicesOk) theta3extra16xAutosOk theta3extra16xBucket5Ok theta3extra16xBlock6_2Ok
def theta3extra16xNodes6 : List NodeSpec := theta3extra16xBlock6_0 ++ theta3extra16xBlock6_1 ++ theta3extra16xBlock6_2
def theta3extra16xBucket6 : BT (List (List Nat)) := buildBucketsBT theta3extra16xW theta3extra16xNodes6
lemma theta3extra16xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra16xG 6 xs.toFinset) theta3extra16xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append theta3extra16xBlock6_0Mem theta3extra16xBlock6_1Mem) theta3extra16xBlock6_2Mem)
def theta3extra16xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def theta3extra16xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 theta3extra16xW theta3extra16xR theta3extra16xSlices theta3extra16xBlock7_0Specs
def theta3extra16xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma theta3extra16xBlock7_0Ok : checkNodesBT theta3extra16xW theta3extra16xG theta3extra16xMask theta3extra16xBlock7_0Pools theta3extra16xAutos theta3extra16xBucket6 7 theta3extra16xBlock7_0 = true := by decide +kernel
lemma theta3extra16xBlock7_0Mem : ∀ ns ∈ theta3extra16xBlock7_0, Impossible theta3extra16xG 7 (nodeValsBT theta3extra16xW ns).toFinset := checkNodesBT_mem (by decide) theta3extra16xPairs theta3extra16xWOk (buildPoolsBT_sound theta3extra16xSlicesOk) theta3extra16xAutosOk theta3extra16xBucket6Ok theta3extra16xBlock7_0Ok
def theta3extra16xNodes7 : List NodeSpec := theta3extra16xBlock7_0
def theta3extra16xBucket7 : BT (List (List Nat)) := buildBucketsBT theta3extra16xW theta3extra16xNodes7
lemma theta3extra16xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible theta3extra16xG 7 xs.toFinset) theta3extra16xBucket7 := buildBucketsBT_of_mem theta3extra16xBlock7_0Mem
lemma theta3extra16xBound : Lower theta3extra16xR theta3extra16xG 8 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,8,12),(VAR 3,4,12),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) theta3extra16xBucket7Ok (by decide +kernel)
def theta3extra15xR := varsOf 239
def theta3extra15xG : Nat := 0xfffffffffffefffeffffffffffccffccfafafafafafafafaf888f888f888f888
lemma theta3extra15xBound : Lower theta3extra15xR theta3extra15xG 9 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,128,160)]) (by decide +kernel) theta3extra16xBound
def cert427xR : List Nat := varsOf 255
def cert427xG : Nat := 0xfffffffffffffffeffffffffffccffccfffffafafffffafafffff888f888f888
def cert427xPos : List Nat := [3,3,3,3,3,7,7,7,11,11,12,12,13,13,14,19,19,23,27,28,28,29,29,30,35,39,43,44,44,45,45,46,48,48,49,49,50,50,52,52,54,54,56,56,57,57,65,65,65,65,65,65,65,67,67,67,68,68,68,69,70,70,73,73,80,80,80,81,82,85,88,88,90,97,97,100,100,102,130,130,130,130,130,130,130,131,131,134,134,136,136,136,136,137,137,138,146,146,150,153,160,160,160,160,160,161,161,164,164,165,193,193,193,194,194,196,196,200,200,208,208,224,224]
def cert427xNeg : List Nat := [1,2,6,10,66,1,5,6,1,9,4,8,5,9,6,17,18,22,26,20,24,21,25,26,33,38,42,36,40,37,41,42,16,32,17,33,18,34,20,36,22,38,24,40,25,41,0,1,17,33,64,129,192,1,2,66,0,4,64,5,6,66,9,72,16,24,64,17,18,21,24,72,26,33,96,36,96,38,2,6,10,18,34,66,128,2,129,2,6,0,8,9,128,9,129,10,2,18,22,25,0,32,33,37,128,37,129,36,37,37,1,129,192,66,192,132,192,72,192,144,192,96,192]
def cert427xMask : Nat := fullMask 123
def cert427xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1e60860600628c8fff00c6767b3ff,0xf6c868400228482bb00c6160b361),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x6000781ffe11030e003308787c3ff,0x2000781afe11030c003308687409e),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x183804018038203f0003c0fafa7ce0,0x83a840100a8201a0003c02a2a54c4),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x600008fe0001c0c0003c00fcfc7f00,0x200008ac0101c2c0003c00d4d42a08),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x180000f000001ff00003fff00ff8000,0x80000e0002017b0001155500ff8000),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6003ff000003e0000003fffff000000,0x2003ae000043e0000022aaaff000000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7ffc00000003fffffffc00000000000,0x777000000081484a494000000000010),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffffffffffc0000000000000000000,0x5dd8500505000000018000000000000)]
def cert427xSteps : List (Nat × Nat × Nat) := [(1,0,2),(1,0,6),(1,2,7),(2,8,4),(1,0,7),(1,2,6),(2,8,5),(1,14,4),(1,6,7),(3,6,7),(3,17,8),(3,6,12),(1,8,4),(2,20,6),(2,20,7),(1,11,6),(1,11,7),(1,8,5),(2,25,6),(2,25,7),(1,14,6),(1,14,7),(2,8,6),(1,8,6),(2,31,7),(1,30,7),(2,30,7),(1,5,6),(0,8,7),(3,36,8),(1,36,4),(1,8,7),(3,1,39),(3,3,39),(3,6,39),(1,37,6),(1,4,6),(1,4,7),(0,8,45),(3,5,45),(3,4,7),(3,48,8),(0,8,35),(3,4,35),(1,5,7),(3,5,7),(3,53,8),(0,8,16),(1,17,4),(1,0,3),(1,3,6),(1,57,4),(1,57,5),(1,57,6),(3,2,61),(2,61,7),(1,57,7),(1,0,4),(1,0,5),(1,2,4),(1,2,5),(3,3,10),(3,2,7),(1,3,4),(1,3,5),(1,3,7),(3,3,7),(1,4,9),(1,5,9),(1,9,7),(3,1,77),(3,0,6),(1,79,3),(3,2,80),(2,80,7),(1,79,5),(1,79,7),(1,74,79),(3,1,12),(3,2,12),(3,3,12),(3,4,12),(3,5,12),(1,86,2),(2,91,3),(1,86,3),(1,86,4),(1,86,5),(1,86,6),(3,2,58),(1,87,6),(0,58,12),(1,88,6),(1,4,12),(1,5,12),(3,0,16),(1,19,0),(3,0,7),(1,105,2),(2,106,6),(1,105,4),(1,105,6),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(3,1,6),(1,1,7),(3,1,7),(3,2,6),(3,3,6),(3,4,6),(3,5,6),(0,6,7),(1,1,16),(3,1,16),(1,2,16),(3,2,16),(1,3,16),(3,3,16),(1,4,16),(3,4,16),(1,5,16),(3,5,16),(2,6,7),(1,133,1),(2,134,3),(2,134,5),(2,134,7),(1,133,3),(1,133,5)]
def cert427xW : BT Decor := buildWiresBT 8 cert427xBase cert427xSteps
def cert427xAutoList : List (List (Nat × Nat)) := [[],[(2,4),(3,5)],[(0,1),(2,3),(4,5),(6,7)],[(0,1),(2,5),(3,4),(6,7)],[(0,2),(1,3)],[(0,2),(1,3),(2,4),(3,5)],[(0,3),(1,2),(4,5),(6,7)],[(0,3),(1,2),(2,5),(3,4),(4,5),(6,7)],[(0,4),(1,5),(2,4),(3,5)],[(0,4),(1,5)],[(0,5),(1,4),(2,4),(3,5),(4,5),(6,7)],[(0,5),(1,4),(2,3),(6,7)]]
def cert427xAutos : BT (List (Nat × Nat)) := btOfList 4 cert427xAutoList
lemma cert427xPairs : goodPairs cert427xG cert427xPos cert427xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert427xBaseOk : ∀ x ∈ cert427xBase, faithful cert427xPos cert427xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert427xWOk : btAll (fun x => faithful cert427xPos cert427xNeg x ∧ x.1 < 2^256) cert427xW := buildWiresBT_faithful cert427xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert427xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert427xG = cert427xG) cert427xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert427xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,9),some (subcubeFast 0 1,7),some (subcubeFast 0 2,7),some (subcubeFast 4 0,9),some (subcubeFast 0 4,7),some (subcubeFast 0 8,7),some (subcubeFast 16 0,9),some (subcubeFast 0 16,7),some (subcubeFast 0 32,7),some (subcubeFast 3 0,8),some (subcubeFast 9 0,7),some (subcubeFast 33 0,7),some (subcubeFast 65 0,7),some (subcubeFast 130 0,7),some (subcubeFast 12 0,8),some (subcubeFast 36 0,7),some (subcubeFast 68 0,7),some (subcubeFast 136 0,7),some (subcubeFast 48 0,8),some (subcubeFast 80 0,7),some (subcubeFast 160 0,7)]
def cert427xSlices : BT (Option (Nat × Nat)) := btOfList 5 cert427xSliceList
lemma cert427xSlice0 : Slice cert427xR cert427xG (subcubeFast 1 0) 9 := slice_fast_direct (zDead := 0) (qRoots := theta3extra0xR) (qGoal := theta3extra0xG) (by decide +kernel) theta3extra0xBound
lemma cert427xSlice1 : Slice cert427xR cert427xG (subcubeFast 0 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert440xR) (qGoal := cert440xG) (by decide +kernel) cert440xBound
lemma cert427xSlice2 : Slice cert427xR cert427xG (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert441xR) (qGoal := cert441xG) (by decide +kernel) cert441xBound
lemma cert427xSlice3 : Slice cert427xR cert427xG (subcubeFast 4 0) 9 := slice_fast_direct (zDead := 0) (qRoots := theta3extra8xR) (qGoal := theta3extra8xG) (by decide +kernel) theta3extra8xBound
lemma cert427xSlice4 : Slice cert427xR cert427xG (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := cert442xR) (qGoal := cert442xG) (by decide +kernel) cert442xBound
lemma cert427xSlice5 : Slice cert427xR cert427xG (subcubeFast 0 8) 7 := slice_fast_direct (zDead := 0) (qRoots := cert443xR) (qGoal := cert443xG) (by decide +kernel) cert443xBound
lemma cert427xSlice6 : Slice cert427xR cert427xG (subcubeFast 16 0) 9 := slice_fast_direct (zDead := 0) (qRoots := theta3extra15xR) (qGoal := theta3extra15xG) (by decide +kernel) theta3extra15xBound
lemma cert427xSlice7 : Slice cert427xR cert427xG (subcubeFast 0 16) 7 := slice_fast_direct (zDead := 0) (qRoots := cert444xR) (qGoal := cert444xG) (by decide +kernel) cert444xBound
lemma cert427xSlice8 : Slice cert427xR cert427xG (subcubeFast 0 32) 7 := slice_fast_direct (zDead := 0) (qRoots := cert445xR) (qGoal := cert445xG) (by decide +kernel) cert445xBound
lemma cert427xSlice9 : Slice cert427xR cert427xG (subcubeFast 3 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert420xR) (qGoal := cert420xG) (by decide +kernel) cert420xBound
lemma cert427xSlice10 : Slice cert427xR cert427xG (subcubeFast 9 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert416xR) (qGoal := cert416xG) (by decide +kernel) cert416xBound
lemma cert427xSlice11 : Slice cert427xR cert427xG (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert412xR) (qGoal := cert412xG) (by decide +kernel) cert412xBound
lemma cert427xSlice12 : Slice cert427xR cert427xG (subcubeFast 65 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert406xR) (qGoal := cert406xG) (by decide +kernel) cert406xBound
lemma cert427xSlice13 : Slice cert427xR cert427xG (subcubeFast 130 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert402xR) (qGoal := cert402xG) (by decide +kernel) cert402xBound
lemma cert427xSlice14 : Slice cert427xR cert427xG (subcubeFast 12 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert439xR) (qGoal := cert439xG) (by decide +kernel) cert439xBound
lemma cert427xSlice15 : Slice cert427xR cert427xG (subcubeFast 36 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert437xR) (qGoal := cert437xG) (by decide +kernel) cert437xBound
lemma cert427xSlice16 : Slice cert427xR cert427xG (subcubeFast 68 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert434xR) (qGoal := cert434xG) (by decide +kernel) cert434xBound
lemma cert427xSlice17 : Slice cert427xR cert427xG (subcubeFast 136 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert431xR) (qGoal := cert431xG) (by decide +kernel) cert431xBound
lemma cert427xSlice18 : Slice cert427xR cert427xG (subcubeFast 48 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert435xR) (qGoal := cert435xG) (by decide +kernel) cert435xBound
lemma cert427xSlice19 : Slice cert427xR cert427xG (subcubeFast 80 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert432xR) (qGoal := cert432xG) (by decide +kernel) cert432xBound
lemma cert427xSlice20 : Slice cert427xR cert427xG (subcubeFast 160 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert428xR) (qGoal := cert428xG) (by decide +kernel) cert428xBound
lemma cert427xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert427xR cert427xG p.1 p.2) cert427xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert427xR cert427xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert427xSlice0) (forall_cons (fun _ h => by cases h; exact cert427xSlice1) (forall_cons (fun _ h => by cases h; exact cert427xSlice2) (forall_cons (fun _ h => by cases h; exact cert427xSlice3) (forall_cons (fun _ h => by cases h; exact cert427xSlice4) (forall_cons (fun _ h => by cases h; exact cert427xSlice5) (forall_cons (fun _ h => by cases h; exact cert427xSlice6) (forall_cons (fun _ h => by cases h; exact cert427xSlice7) (forall_cons (fun _ h => by cases h; exact cert427xSlice8) (forall_cons (fun _ h => by cases h; exact cert427xSlice9) (forall_cons (fun _ h => by cases h; exact cert427xSlice10) (forall_cons (fun _ h => by cases h; exact cert427xSlice11) (forall_cons (fun _ h => by cases h; exact cert427xSlice12) (forall_cons (fun _ h => by cases h; exact cert427xSlice13) (forall_cons (fun _ h => by cases h; exact cert427xSlice14) (forall_cons (fun _ h => by cases h; exact cert427xSlice15) (forall_cons (fun _ h => by cases h; exact cert427xSlice16) (forall_cons (fun _ h => by cases h; exact cert427xSlice17) (forall_cons (fun _ h => by cases h; exact cert427xSlice18) (forall_cons (fun _ h => by cases h; exact cert427xSlice19) (forall_cons (fun _ h => by cases h; exact cert427xSlice20) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))
def cert427xEmpty : BT (List (List Nat)) := BT.empty
lemma cert427xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert427xG (7 - 1) xs.toFinset) cert427xEmpty := trivial
def cert427xBlock7_0Specs : List PoolSpec := []
def cert427xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock7_0Specs
def cert427xBlock7_0 : List NodeSpec := [([92,86,0,2,4,5,6,7],[],[]),([69,86,0,2,4,5,6,7],[],[]),([81,1,3,4,5,6,7,12],[],[])]
lemma cert427xBlock7_0Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock7_0Pools cert427xAutos cert427xEmpty 7 cert427xBlock7_0 = true := by decide +kernel
lemma cert427xBlock7_0Mem : ∀ ns ∈ cert427xBlock7_0, Impossible cert427xG 7 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xEmptyOk cert427xBlock7_0Ok
def cert427xBlock7_1Specs : List PoolSpec := []
def cert427xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock7_1Specs
def cert427xBlock7_1 : List NodeSpec := [([97,86,0,3,4,5,6,7],[],[]),([1,2,18,3,4,5,6,12],[],[]),([1,2,3,15,5,6,7,12],[],[])]
lemma cert427xBlock7_1Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock7_1Pools cert427xAutos cert427xEmpty 7 cert427xBlock7_1 = true := by decide +kernel
lemma cert427xBlock7_1Mem : ∀ ns ∈ cert427xBlock7_1, Impossible cert427xG 7 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xEmptyOk cert427xBlock7_1Ok
def cert427xBlock7_2Specs : List PoolSpec := []
def cert427xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock7_2Specs
def cert427xBlock7_2 : List NodeSpec := [([1,2,57,4,5,58,12,16],[],[])]
lemma cert427xBlock7_2Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock7_2Pools cert427xAutos cert427xEmpty 7 cert427xBlock7_2 = true := by decide +kernel
lemma cert427xBlock7_2Mem : ∀ ns ∈ cert427xBlock7_2, Impossible cert427xG 7 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xEmptyOk cert427xBlock7_2Ok
def cert427xNodes7 : List NodeSpec := cert427xBlock7_0 ++ cert427xBlock7_1 ++ cert427xBlock7_2
def cert427xBucket7 : BT (List (List Nat)) := buildBucketsBT cert427xW cert427xNodes7
lemma cert427xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert427xG 7 xs.toFinset) cert427xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append cert427xBlock7_0Mem cert427xBlock7_1Mem) cert427xBlock7_2Mem)
def cert427xBlock8_0Specs : List PoolSpec := [(1,[])]
def cert427xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_0Specs
def cert427xBlock8_0 : List NodeSpec := [([34,0,1,2,3,4,5,6,7],[],[]),([37,0,1,2,3,4,5,6,7],[],[]),([82,0,1,2,3,4,5,6,7],[0],[])]
lemma cert427xBlock8_0Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_0Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_0 = true := by decide +kernel
lemma cert427xBlock8_0Mem : ∀ ns ∈ cert427xBlock8_0, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_0Ok
def cert427xBlock8_1Specs : List PoolSpec := []
def cert427xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_1Specs
def cert427xBlock8_1 : List NodeSpec := [([22,0,1,2,3,4,5,6,7],[],[]),([27,0,1,2,3,4,5,6,7],[],[]),([32,0,1,2,3,4,5,6,7],[],[])]
lemma cert427xBlock8_1Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_1Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_1 = true := by decide +kernel
lemma cert427xBlock8_1Mem : ∀ ns ∈ cert427xBlock8_1, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_1Ok
def cert427xBlock8_2Specs : List PoolSpec := [(1,[]),(18,[(1,0,2),(2,8,6)])]
def cert427xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_2Specs
def cert427xBlock8_2 : List NodeSpec := [([63,0,1,2,3,4,5,6,7],[],[]),([107,0,1,2,3,4,5,6,7],[0],[]),([30,0,1,2,3,4,5,35,7],[1],[])]
lemma cert427xBlock8_2Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_2Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_2 = true := by decide +kernel
lemma cert427xBlock8_2Mem : ∀ ns ∈ cert427xBlock8_2, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_2Ok
def cert427xBlock8_3Specs : List PoolSpec := []
def cert427xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_3Specs
def cert427xBlock8_3 : List NodeSpec := [([21,0,1,2,3,4,5,6,7],[],[]),([21,0,1,2,3,4,5,7],[],[]),([26,0,1,2,3,4,5,6,7],[],[])]
lemma cert427xBlock8_3Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_3Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_3 = true := by decide +kernel
lemma cert427xBlock8_3Mem : ∀ ns ∈ cert427xBlock8_3, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_3Ok
def cert427xBlock8_4Specs : List PoolSpec := [(9,[])]
def cert427xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_4Specs
def cert427xBlock8_4 : List NodeSpec := [([17,87,0,1,2,3,4,5,6],[],[]),([17,86,0,2,3,4,5,6,12],[0],[]),([17,0,1,2,3,4,5,6,39],[],[])]
lemma cert427xBlock8_4Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_4Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_4 = true := by decide +kernel
lemma cert427xBlock8_4Mem : ∀ ns ∈ cert427xBlock8_4, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_4Ok
def cert427xBlock8_5Specs : List PoolSpec := [(1,[])]
def cert427xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_5Specs
def cert427xBlock8_5 : List NodeSpec := [([17,1,2,8,3,4,5,6,12],[],[0]),([19,86,0,2,3,4,5,6,7],[0],[]),([19,0,1,2,3,4,5,7,16],[0],[])]
lemma cert427xBlock8_5Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_5Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_5 = true := by decide +kernel
lemma cert427xBlock8_5Mem : ∀ ns ∈ cert427xBlock8_5, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_5Ok
def cert427xBlock8_6Specs : List PoolSpec := []
def cert427xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_6Specs
def cert427xBlock8_6 : List NodeSpec := [([19,0,1,2,3,4,5,12,16],[],[]),([19,104,1,2,3,4,5,6,7],[],[]),([19,1,2,8,3,4,5,6,7],[],[])]
lemma cert427xBlock8_6Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_6Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_6 = true := by decide +kernel
lemma cert427xBlock8_6Mem : ∀ ns ∈ cert427xBlock8_6, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_6Ok
def cert427xBlock8_7Specs : List PoolSpec := []
def cert427xBlock8_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_7Specs
def cert427xBlock8_7 : List NodeSpec := [([42,0,1,2,3,4,5,6,7],[],[]),([14,1,2,3,4,5,6,7,12],[],[0]),([47,0,1,2,8,3,4,6,7],[],[])]
lemma cert427xBlock8_7Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_7Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_7 = true := by decide +kernel
lemma cert427xBlock8_7Mem : ∀ ns ∈ cert427xBlock8_7, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_7Ok
def cert427xBlock8_8Specs : List PoolSpec := [(9,[(2,8,4)])]
def cert427xBlock8_8Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_8Specs
def cert427xBlock8_8 : List NodeSpec := [([47,0,1,2,3,57,4,6,7],[],[]),([11,1,2,3,4,5,6,9,7],[],[]),([11,1,2,3,4,5,6,7,12],[0],[])]
lemma cert427xBlock8_8Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_8Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_8 = true := by decide +kernel
lemma cert427xBlock8_8Mem : ∀ ns ∈ cert427xBlock8_8, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_8Ok
def cert427xBlock8_9Specs : List PoolSpec := []
def cert427xBlock8_9Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_9Specs
def cert427xBlock8_9 : List NodeSpec := [([51,0,1,2,8,3,5,6,7],[],[]),([135,0,134,2,3,4,5,6,7],[],[]),([88,86,0,2,3,4,5,6,7],[],[])]
lemma cert427xBlock8_9Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_9Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_9 = true := by decide +kernel
lemma cert427xBlock8_9Mem : ∀ ns ∈ cert427xBlock8_9, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_9Ok
def cert427xBlock8_10Specs : List PoolSpec := [(10,[(3,2,80)])]
def cert427xBlock8_10Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_10Specs
def cert427xBlock8_10 : List NodeSpec := [([69,0,1,2,4,5,6,9,7],[],[]),([81,0,1,3,4,5,6,7],[0],[0]),([62,0,1,3,4,5,6,7],[],[])]
lemma cert427xBlock8_10Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_10Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_10 = true := by decide +kernel
lemma cert427xBlock8_10Mem : ∀ ns ∈ cert427xBlock8_10, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_10Ok
def cert427xBlock8_11Specs : List PoolSpec := [(14,[(1,0,7),(3,1,12)])]
def cert427xBlock8_11Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_11Specs
def cert427xBlock8_11 : List NodeSpec := [([87,86,0,2,3,4,5,6,7],[],[]),([87,0,1,2,3,4,5,6,16],[],[]),([86,0,2,91,3,4,5,6,7],[0],[0])]
lemma cert427xBlock8_11Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_11Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_11 = true := by decide +kernel
lemma cert427xBlock8_11Mem : ∀ ns ∈ cert427xBlock8_11, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_11Ok
def cert427xBlock8_12Specs : List PoolSpec := [(14,[(1,0,7),(3,1,12)])]
def cert427xBlock8_12Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_12Specs
def cert427xBlock8_12 : List NodeSpec := [([86,0,2,3,93,4,5,6,7],[],[]),([86,0,2,3,4,5,6,96,7],[],[]),([86,0,2,3,4,5,6,58,7],[0],[0])]
lemma cert427xBlock8_12Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_12Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_12 = true := by decide +kernel
lemma cert427xBlock8_12Mem : ∀ ns ∈ cert427xBlock8_12, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_12Ok
def cert427xBlock8_13Specs : List PoolSpec := [(9,[]),(14,[(1,0,7),(3,1,12)])]
def cert427xBlock8_13Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_13Specs
def cert427xBlock8_13 : List NodeSpec := [([86,0,2,3,4,5,6,7,10],[1],[0]),([86,0,2,3,4,5,6,7,16],[],[]),([86,0,2,3,4,5,6,12,16],[0],[])]
lemma cert427xBlock8_13Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_13Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_13 = true := by decide +kernel
lemma cert427xBlock8_13Mem : ∀ ns ∈ cert427xBlock8_13, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_13Ok
def cert427xBlock8_14Specs : List PoolSpec := []
def cert427xBlock8_14Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_14Specs
def cert427xBlock8_14 : List NodeSpec := [([40,0,2,3,4,5,6,7],[],[]),([78,0,2,3,4,5,6,7],[],[]),([78,0,2,3,4,5,6,7,16],[],[])]
lemma cert427xBlock8_14Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_14Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_14 = true := by decide +kernel
lemma cert427xBlock8_14Mem : ∀ ns ∈ cert427xBlock8_14, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_14Ok
def cert427xBlock8_15Specs : List PoolSpec := []
def cert427xBlock8_15Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_15Specs
def cert427xBlock8_15 : List NodeSpec := [([103,1,2,3,4,5,6,12,16],[],[]),([85,0,1,2,3,4,5,6,7],[],[]),([0,1,2,106,3,4,5,6,16],[],[])]
lemma cert427xBlock8_15Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_15Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_15 = true := by decide +kernel
lemma cert427xBlock8_15Mem : ∀ ns ∈ cert427xBlock8_15, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_15Ok
def cert427xBlock8_16Specs : List PoolSpec := [(20,[])]
def cert427xBlock8_16Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_16Specs
def cert427xBlock8_16 : List NodeSpec := [([0,1,2,49,3,4,5,6,7],[],[]),([0,1,2,54,3,4,5,6,7],[],[]),([0,1,2,18,3,4,5,6,7],[0],[0,4])]
lemma cert427xBlock8_16Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_16Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_16 = true := by decide +kernel
lemma cert427xBlock8_16Mem : ∀ ns ∈ cert427xBlock8_16, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_16Ok
def cert427xBlock8_17Specs : List PoolSpec := [(12,[]),(1,[]),(6,[]),(7,[]),(8,[])]
def cert427xBlock8_17Pools : BT (Option BoundPool) := buildPoolsBT 3 cert427xW cert427xR cert427xSlices cert427xBlock8_17Specs
def cert427xBlock8_17 : List NodeSpec := [([0,1,2,50,3,4,5,6,7],[4],[]),([0,1,2,46,3,4,5,6,7],[3],[]),([0,1,2,55,3,4,5,6,7],[0,1,2,3],[])]
lemma cert427xBlock8_17Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_17Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_17 = true := by decide +kernel
lemma cert427xBlock8_17Mem : ∀ ns ∈ cert427xBlock8_17, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_17Ok
def cert427xBlock8_18Specs : List PoolSpec := []
def cert427xBlock8_18Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_18Specs
def cert427xBlock8_18 : List NodeSpec := [([0,1,2,8,3,56,5,6,7],[],[]),([0,1,2,8,3,15,5,6,7],[],[]),([0,1,2,8,3,38,5,6,7],[],[])]
lemma cert427xBlock8_18Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_18Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_18 = true := by decide +kernel
lemma cert427xBlock8_18Mem : ∀ ns ∈ cert427xBlock8_18, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_18Ok
def cert427xBlock8_19Specs : List PoolSpec := [(13,[(1,0,2)])]
def cert427xBlock8_19Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_19Specs
def cert427xBlock8_19 : List NodeSpec := [([0,1,2,3,4,5,6,43,7],[0],[]),([0,1,2,3,4,5,6,28,7],[],[]),([0,1,2,3,4,5,6,23,7],[],[])]
lemma cert427xBlock8_19Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_19Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_19 = true := by decide +kernel
lemma cert427xBlock8_19Mem : ∀ ns ∈ cert427xBlock8_19, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_19Ok
def cert427xBlock8_20Specs : List PoolSpec := []
def cert427xBlock8_20Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_20Specs
def cert427xBlock8_20 : List NodeSpec := [([0,1,2,3,4,5,6,100,7],[],[]),([0,1,2,3,4,5,6,98,7],[],[]),([0,1,2,3,4,5,6,99,7],[],[])]
lemma cert427xBlock8_20Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_20Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_20 = true := by decide +kernel
lemma cert427xBlock8_20Mem : ∀ ns ∈ cert427xBlock8_20, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_20Ok
def cert427xBlock8_21Specs : List PoolSpec := [(9,[]),(10,[]),(2,[]),(5,[])]
def cert427xBlock8_21Pools : BT (Option BoundPool) := buildPoolsBT 2 cert427xW cert427xR cert427xSlices cert427xBlock8_21Specs
def cert427xBlock8_21 : List NodeSpec := [([0,1,2,3,4,5,6,7,33],[0,1,2,3],[]),([0,1,2,3,4,5,6,7,29],[],[]),([0,1,2,3,4,5,6,7,24],[],[])]
lemma cert427xBlock8_21Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_21Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_21 = true := by decide +kernel
lemma cert427xBlock8_21Mem : ∀ ns ∈ cert427xBlock8_21, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_21Ok
def cert427xBlock8_22Specs : List PoolSpec := [(12,[]),(11,[(1,14,4)]),(15,[(1,14,4)])]
def cert427xBlock8_22Pools : BT (Option BoundPool) := buildPoolsBT 2 cert427xW cert427xR cert427xSlices cert427xBlock8_22Specs
def cert427xBlock8_22 : List NodeSpec := [([0,1,2,3,4,5,6,39,16],[0],[]),([0,1,2,3,4,5,58,12,16],[],[0]),([0,1,2,3,15,5,6,7],[1,2],[0,4])]
lemma cert427xBlock8_22Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_22Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_22 = true := by decide +kernel
lemma cert427xBlock8_22Mem : ∀ ns ∈ cert427xBlock8_22, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_22Ok
def cert427xBlock8_23Specs : List PoolSpec := []
def cert427xBlock8_23Pools : BT (Option BoundPool) := buildPoolsBT 1 cert427xW cert427xR cert427xSlices cert427xBlock8_23Specs
def cert427xBlock8_23 : List NodeSpec := [([1,2,8,3,4,5,6,12,16],[],[]),([1,2,3,80,4,5,6,7,12],[],[0]),([1,2,3,57,4,5,6,12,16],[],[0])]
lemma cert427xBlock8_23Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_23Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_23 = true := by decide +kernel
lemma cert427xBlock8_23Mem : ∀ ns ∈ cert427xBlock8_23, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_23Ok
def cert427xBlock8_24Specs : List PoolSpec := [(14,[(1,0,6)]),(13,[(1,0,2)]),(10,[])]
def cert427xBlock8_24Pools : BT (Option BoundPool) := buildPoolsBT 2 cert427xW cert427xR cert427xSlices cert427xBlock8_24Specs
def cert427xBlock8_24 : List NodeSpec := [([1,2,57,4,5,6,58,7,12],[2],[0]),([1,8,3,4,5,6,9,7,10],[0],[]),([1,8,3,4,5,6,7,12,10],[1,2],[])]
lemma cert427xBlock8_24Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock8_24Pools cert427xAutos cert427xBucket7 8 cert427xBlock8_24 = true := by decide +kernel
lemma cert427xBlock8_24Mem : ∀ ns ∈ cert427xBlock8_24, Impossible cert427xG 8 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket7Ok cert427xBlock8_24Ok
def cert427xNodes8 : List NodeSpec := cert427xBlock8_0 ++ cert427xBlock8_1 ++ cert427xBlock8_2 ++ cert427xBlock8_3 ++ cert427xBlock8_4 ++ cert427xBlock8_5 ++ cert427xBlock8_6 ++ cert427xBlock8_7 ++ cert427xBlock8_8 ++ cert427xBlock8_9 ++ cert427xBlock8_10 ++ cert427xBlock8_11 ++ cert427xBlock8_12 ++ cert427xBlock8_13 ++ cert427xBlock8_14 ++ cert427xBlock8_15 ++ cert427xBlock8_16 ++ cert427xBlock8_17 ++ cert427xBlock8_18 ++ cert427xBlock8_19 ++ cert427xBlock8_20 ++ cert427xBlock8_21 ++ cert427xBlock8_22 ++ cert427xBlock8_23 ++ cert427xBlock8_24
def cert427xBucket8 : BT (List (List Nat)) := buildBucketsBT cert427xW cert427xNodes8
lemma cert427xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert427xG 8 xs.toFinset) cert427xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert427xBlock8_0Mem cert427xBlock8_1Mem) cert427xBlock8_2Mem) cert427xBlock8_3Mem) cert427xBlock8_4Mem) cert427xBlock8_5Mem) cert427xBlock8_6Mem) cert427xBlock8_7Mem) cert427xBlock8_8Mem) cert427xBlock8_9Mem) cert427xBlock8_10Mem) cert427xBlock8_11Mem) cert427xBlock8_12Mem) cert427xBlock8_13Mem) cert427xBlock8_14Mem) cert427xBlock8_15Mem) cert427xBlock8_16Mem) cert427xBlock8_17Mem) cert427xBlock8_18Mem) cert427xBlock8_19Mem) cert427xBlock8_20Mem) cert427xBlock8_21Mem) cert427xBlock8_22Mem) cert427xBlock8_23Mem) cert427xBlock8_24Mem)
def cert427xBlock9_0Specs : List PoolSpec := [(12,[]),(1,[]),(13,[(1,0,2)]),(18,[(1,0,2)]),(4,[]),(7,[]),(8,[]),(0,[(2,8,7)]),(9,[(2,8,7)]),(14,[(2,8,7)])]
def cert427xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_0Specs
def cert427xBlock9_0 : List NodeSpec := [([37,0,1,2,8,3,4,5,6,7],[1,2,4,7],[]),([37,0,1,2,3,4,5,6,7],[0,1,3,5,6,8,9],[0]),([30,0,1,2,8,3,4,5,6,7],[0,1,4],[])]
lemma cert427xBlock9_0Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_0Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_0 = true := by decide +kernel
lemma cert427xBlock9_0Mem : ∀ ns ∈ cert427xBlock9_0, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_0Ok
def cert427xBlock9_1Specs : List PoolSpec := [(12,[]),(1,[]),(9,[]),(13,[(1,0,2)]),(18,[(1,0,2)]),(4,[]),(7,[]),(8,[]),(2,[]),(18,[(1,0,2),(2,8,6)]),(14,[(2,8,6)]),(3,[]),(20,[]),(17,[]),(13,[])]
def cert427xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_1Specs
def cert427xBlock9_1 : List NodeSpec := [([30,0,1,2,3,4,5,6,7],[0,1,3,6,7,8,9,10],[0]),([17,0,1,2,8,3,4,5,6,7],[1,2,4,5,11,12],[0,4]),([17,0,1,2,3,4,5,6,12],[0,12,13,14],[0,1])]
lemma cert427xBlock9_1Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_1Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_1 = true := by decide +kernel
lemma cert427xBlock9_1Mem : ∀ ns ∈ cert427xBlock9_1, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_1Ok
def cert427xBlock9_2Specs : List PoolSpec := [(12,[]),(1,[]),(18,[(1,0,2)]),(4,[]),(7,[]),(8,[]),(5,[]),(14,[]),(18,[]),(13,[]),(9,[(3,6,12)])]
def cert427xBlock9_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_2Specs
def cert427xBlock9_2 : List NodeSpec := [([19,0,1,2,3,4,5,6,7],[0,1,3,4,5,6,7,8,9,10],[0,1]),([19,0,1,2,3,4,5,6,7,12],[0,1,10],[0]),([14,0,1,2,8,3,4,5,6,7],[1,2],[0])]
lemma cert427xBlock9_2Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_2Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_2 = true := by decide +kernel
lemma cert427xBlock9_2Mem : ∀ ns ∈ cert427xBlock9_2, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_2Ok
def cert427xBlock9_3Specs : List PoolSpec := [(12,[]),(1,[]),(9,[]),(13,[(1,0,2)]),(6,[]),(18,[(1,0,2)]),(4,[]),(8,[]),(9,[(2,8,5)]),(14,[(2,8,5)]),(3,[])]
def cert427xBlock9_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_3Specs
def cert427xBlock9_3 : List NodeSpec := [([14,0,1,2,3,4,5,6,7],[0,3,5,7,8,9],[0,4]),([53,0,1,2,8,3,4,5,6,7],[1,2,6,7,10],[0]),([11,0,1,2,8,3,4,5,6,7],[1,4],[])]
lemma cert427xBlock9_3Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_3Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_3 = true := by decide +kernel
lemma cert427xBlock9_3Mem : ∀ ns ∈ cert427xBlock9_3, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_3Ok
def cert427xBlock9_4Specs : List PoolSpec := [(12,[]),(1,[]),(9,[]),(13,[(1,0,2)]),(10,[]),(9,[(2,8,4)]),(18,[(1,0,2)]),(4,[]),(7,[]),(14,[(2,8,4)]),(5,[]),(3,[])]
def cert427xBlock9_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_4Specs
def cert427xBlock9_4 : List NodeSpec := [([11,0,1,2,3,4,5,6,7],[0,3,5,6,8,9],[0,4]),([48,0,1,2,8,3,4,5,6,7],[1,2,7,8,11],[0]),([74,79,0,1,2,3,4,5,6,7],[1,4,10],[0])]
lemma cert427xBlock9_4Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_4Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_4 = true := by decide +kernel
lemma cert427xBlock9_4Mem : ∀ ns ∈ cert427xBlock9_4, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_4Ok
def cert427xBlock9_5Specs : List PoolSpec := [(12,[]),(1,[]),(10,[]),(14,[(1,0,7)]),(7,[]),(8,[]),(5,[]),(18,[]),(9,[(3,3,12)])]
def cert427xBlock9_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_5Specs
def cert427xBlock9_5 : List NodeSpec := [([74,0,1,2,3,4,5,6,9,7],[0,1],[]),([88,0,1,2,3,4,5,6,7],[0,3,4,5,6,7,8],[0]),([88,0,1,2,3,4,5,6,7,12],[1,2,8],[0])]
lemma cert427xBlock9_5Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_5Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_5 = true := by decide +kernel
lemma cert427xBlock9_5Mem : ∀ ns ∈ cert427xBlock9_5, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_5Ok
def cert427xBlock9_6Specs : List PoolSpec := [(12,[]),(1,[]),(14,[(1,0,7)]),(4,[]),(7,[]),(8,[]),(18,[]),(9,[(3,2,12)])]
def cert427xBlock9_6Pools : BT (Option BoundPool) := buildPoolsBT 3 cert427xW cert427xR cert427xSlices cert427xBlock9_6Specs
def cert427xBlock9_6 : List NodeSpec := [([70,0,1,2,3,4,5,6,9,7],[0,1],[]),([87,0,1,2,3,4,5,6,7],[0,2,3,4,5,6,7],[0]),([87,0,1,2,3,4,5,6,7,12],[1,2,7],[0])]
lemma cert427xBlock9_6Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_6Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_6 = true := by decide +kernel
lemma cert427xBlock9_6Mem : ∀ ns ∈ cert427xBlock9_6, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_6Ok
def cert427xBlock9_7Specs : List PoolSpec := [(12,[]),(1,[]),(9,[]),(2,[]),(17,[]),(16,[(1,0,7)]),(19,[(1,0,7)]),(14,[(1,0,7),(3,1,12)]),(18,[(1,0,7),(3,1,12)]),(12,[(3,1,12)]),(17,[(3,1,12)]),(20,[(3,1,12)])]
def cert427xBlock9_7Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_7Specs
def cert427xBlock9_7 : List NodeSpec := [([86,0,2,3,4,5,6,7],[2,3,7,8,9,10,11],[0,1,4,5,8,9,10]),([86,0,2,3,4,5,6,7,12],[1,2,7,8,9],[0,1]),([79,1,2,3,4,5,6,7,12],[0,1,2,4,5,6],[0,1])]
lemma cert427xBlock9_7Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_7Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_7 = true := by decide +kernel
lemma cert427xBlock9_7Mem : ∀ ns ∈ cert427xBlock9_7, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_7Ok
def cert427xBlock9_8Specs : List PoolSpec := [(12,[]),(1,[]),(4,[]),(7,[]),(8,[]),(5,[]),(20,[]),(14,[]),(17,[]),(18,[]),(13,[]),(9,[(1,6,7)])]
def cert427xBlock9_8Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_8Specs
def cert427xBlock9_8 : List NodeSpec := [([105,0,1,2,3,4,5,6,16],[0,6,8,10],[0,1]),([103,0,1,2,3,4,5,6,7],[1,2,3,4,5,7,9,11],[]),([103,0,1,2,3,4,5,6,7,16],[0,1],[0])]
lemma cert427xBlock9_8Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_8Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_8 = true := by decide +kernel
lemma cert427xBlock9_8Mem : ∀ ns ∈ cert427xBlock9_8, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_8Ok
def cert427xBlock9_9Specs : List PoolSpec := [(12,[]),(1,[]),(9,[]),(18,[(1,0,2)]),(4,[]),(7,[]),(8,[]),(2,[]),(5,[]),(3,[]),(14,[]),(18,[]),(13,[]),(14,[(3,0,7)]),(9,[(2,6,7)])]
def cert427xBlock9_9Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_9Specs
def cert427xBlock9_9 : List NodeSpec := [([0,1,134,2,3,4,5,6,7],[4,5,6,7,8,10,11,14],[]),([0,1,2,106,3,4,5,6,7],[0,4,5,6,11,12,13],[0]),([0,1,2,36,8,3,4,5,6,7],[1,2,3,4,9],[0])]
lemma cert427xBlock9_9Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_9Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_9 = true := by decide +kernel
lemma cert427xBlock9_9Mem : ∀ ns ∈ cert427xBlock9_9, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_9Ok
def cert427xBlock9_10Specs : List PoolSpec := [(12,[]),(1,[]),(18,[(1,0,2)]),(7,[]),(8,[]),(19,[])]
def cert427xBlock9_10Pools : BT (Option BoundPool) := buildPoolsBT 3 cert427xW cert427xR cert427xSlices cert427xBlock9_10Specs
def cert427xBlock9_10 : List NodeSpec := [([0,1,2,8,3,4,5,6,44,7],[3,5],[]),([0,1,2,8,3,4,5,6,35,7],[0,1,2,4],[0]),([0,1,2,8,3,4,5,6,7,45],[1,2,3],[0])]
lemma cert427xBlock9_10Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_10Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_10 = true := by decide +kernel
lemma cert427xBlock9_10Mem : ∀ ns ∈ cert427xBlock9_10, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_10Ok
def cert427xBlock9_11Specs : List PoolSpec := [(1,[]),(9,[]),(4,[]),(7,[]),(8,[]),(5,[]),(3,[]),(20,[]),(17,[]),(18,[]),(14,[(3,0,6)]),(9,[(1,79,3)])]
def cert427xBlock9_11Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_11Specs
def cert427xBlock9_11 : List NodeSpec := [([0,1,2,8,3,4,5,6,7,52],[0,4,7],[]),([0,1,2,8,3,4,5,6,7,16],[0,1,2,6,7],[0,4]),([0,1,2,3,80,4,5,6,7],[3,4,5,8,9,10,11],[0])]
lemma cert427xBlock9_11Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_11Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_11 = true := by decide +kernel
lemma cert427xBlock9_11Mem : ∀ ns ∈ cert427xBlock9_11, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_11Ok
def cert427xBlock9_12Specs : List PoolSpec := [(1,[]),(10,[]),(7,[]),(18,[(1,0,3)])]
def cert427xBlock9_12Pools : BT (Option BoundPool) := buildPoolsBT 2 cert427xW cert427xR cert427xSlices cert427xBlock9_12Specs
def cert427xBlock9_12 : List NodeSpec := [([0,1,2,3,57,4,5,6,44,7],[0,1],[]),([0,1,2,3,57,4,5,6,7,45],[0,1,2,3],[0]),([0,1,2,3,57,4,5,6,7,16],[0,1],[0,6])]
lemma cert427xBlock9_12Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_12Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_12 = true := by decide +kernel
lemma cert427xBlock9_12Mem : ∀ ns ∈ cert427xBlock9_12, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_12Ok
def cert427xBlock9_13Specs : List PoolSpec := [(12,[]),(1,[]),(13,[(1,0,2)]),(6,[]),(14,[(1,8,4)]),(18,[(1,0,2)]),(9,[(1,8,4)]),(4,[]),(7,[]),(14,[(1,8,5)]),(9,[(1,8,5)]),(8,[]),(3,[]),(20,[]),(17,[]),(13,[])]
def cert427xBlock9_13Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_13Specs
def cert427xBlock9_13 : List NodeSpec := [([0,1,2,3,4,20,5,6,7],[0,1,2,4,5,6,7,8],[0]),([0,1,2,3,4,5,25,6,7],[0,1,2,5,7,9,10,11],[0]),([0,1,2,3,4,5,6,109,7],[0,3,7,8,12,13,14,15],[])]
lemma cert427xBlock9_13Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_13Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_13 = true := by decide +kernel
lemma cert427xBlock9_13Mem : ∀ ns ∈ cert427xBlock9_13, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_13Ok
def cert427xBlock9_14Specs : List PoolSpec := [(12,[]),(1,[]),(13,[(1,0,2)]),(10,[]),(18,[(1,0,2)]),(7,[]),(8,[]),(14,[(1,8,6)]),(2,[]),(12,[(1,2,7)])]
def cert427xBlock9_14Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_14Specs
def cert427xBlock9_14 : List NodeSpec := [([0,1,2,3,4,5,6,9,7,10],[1,3,9],[0]),([0,1,2,3,4,5,6,9,7,73],[0,1],[]),([0,1,2,3,4,5,6,31,7],[0,1,2,4,5,6,7,8],[0])]
lemma cert427xBlock9_14Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_14Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_14 = true := by decide +kernel
lemma cert427xBlock9_14Mem : ∀ ns ∈ cert427xBlock9_14, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_14Ok
def cert427xBlock9_15Specs : List PoolSpec := [(12,[]),(1,[]),(10,[]),(14,[(1,0,7)]),(6,[]),(7,[]),(8,[]),(5,[]),(19,[]),(20,[]),(14,[(1,57,6)]),(9,[(1,57,6)]),(18,[]),(16,[]),(9,[(1,79,7)]),(9,[(1,3,6)])]
def cert427xBlock9_15Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_15Specs
def cert427xBlock9_15 : List NodeSpec := [([0,1,2,3,4,5,6,58,7,12],[1,2,3,7,15],[0,6]),([0,1,2,3,4,5,6,61,7],[1,2,4,5,6,9,10,11],[0]),([0,1,2,3,4,5,6,7,84],[0,2,6,7,8,12,13,14],[])]
lemma cert427xBlock9_15Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_15Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_15 = true := by decide +kernel
lemma cert427xBlock9_15Mem : ∀ ns ∈ cert427xBlock9_15, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_15Ok
def cert427xBlock9_16Specs : List PoolSpec := [(12,[]),(1,[]),(14,[(1,0,7)]),(18,[(1,0,2)]),(4,[]),(7,[]),(8,[]),(9,[(1,8,7)]),(14,[(1,8,7)]),(9,[(1,2,7)]),(13,[])]
def cert427xBlock9_16Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_16Specs
def cert427xBlock9_16 : List NodeSpec := [([0,1,2,3,4,5,6,7,12,10],[1,2,4,9],[0,4]),([0,1,2,3,4,5,6,7,12,16],[0,1,10],[0]),([0,1,2,3,4,5,6,7,39],[0,1,3,5,6,7,8],[0,4])]
lemma cert427xBlock9_16Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_16Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_16 = true := by decide +kernel
lemma cert427xBlock9_16Mem : ∀ ns ∈ cert427xBlock9_16, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_16Ok
def cert427xBlock9_17Specs : List PoolSpec := [(12,[]),(1,[]),(4,[]),(7,[]),(8,[]),(5,[]),(19,[]),(20,[]),(14,[]),(17,[]),(9,[(1,9,7)]),(18,[]),(16,[]),(13,[])]
def cert427xBlock9_17Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_17Specs
def cert427xBlock9_17 : List NodeSpec := [([0,1,2,3,4,5,6,7,16],[0,6,7,9,12,13],[]),([0,1,2,3,4,5,6,7,16,77],[0,1,13],[0]),([0,1,2,3,4,5,6,7,77],[0,1,2,3,4,5,8,10,11],[0])]
lemma cert427xBlock9_17Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_17Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_17 = true := by decide +kernel
lemma cert427xBlock9_17Mem : ∀ ns ∈ cert427xBlock9_17, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_17Ok
def cert427xBlock9_18Specs : List PoolSpec := [(14,[(1,0,6)]),(12,[]),(1,[]),(9,[]),(2,[]),(19,[]),(16,[]),(13,[]),(9,[(1,6,7)]),(17,[(1,133,1)]),(20,[(1,133,1)])]
def cert427xBlock9_18Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock9_18Specs
def cert427xBlock9_18 : List NodeSpec := [([0,1,2,3,4,5,6,12,16],[1,7,8],[0,1]),([0,134,2,3,4,5,6,7],[1,4,5,6,9,10],[0,1,2,10]),([1,2,8,3,4,5,6,9,7],[0,1,2,3],[0])]
lemma cert427xBlock9_18Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_18Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_18 = true := by decide +kernel
lemma cert427xBlock9_18Mem : ∀ ns ∈ cert427xBlock9_18, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_18Ok
def cert427xBlock9_19Specs : List PoolSpec := [(12,[]),(1,[]),(9,[]),(13,[(1,0,2)]),(10,[]),(14,[(1,0,7)]),(17,[])]
def cert427xBlock9_19Pools : BT (Option BoundPool) := buildPoolsBT 3 cert427xW cert427xR cert427xSlices cert427xBlock9_19Specs
def cert427xBlock9_19 : List NodeSpec := [([1,2,8,3,4,5,6,7,12],[0,1,2,3,5],[0,4]),([1,2,3,57,4,5,6,7,12],[1,2,4,5,6],[0])]
lemma cert427xBlock9_19Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock9_19Pools cert427xAutos cert427xBucket8 9 cert427xBlock9_19 = true := by decide +kernel
lemma cert427xBlock9_19Mem : ∀ ns ∈ cert427xBlock9_19, Impossible cert427xG 9 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket8Ok cert427xBlock9_19Ok
def cert427xNodes9 : List NodeSpec := cert427xBlock9_0 ++ cert427xBlock9_1 ++ cert427xBlock9_2 ++ cert427xBlock9_3 ++ cert427xBlock9_4 ++ cert427xBlock9_5 ++ cert427xBlock9_6 ++ cert427xBlock9_7 ++ cert427xBlock9_8 ++ cert427xBlock9_9 ++ cert427xBlock9_10 ++ cert427xBlock9_11 ++ cert427xBlock9_12 ++ cert427xBlock9_13 ++ cert427xBlock9_14 ++ cert427xBlock9_15 ++ cert427xBlock9_16 ++ cert427xBlock9_17 ++ cert427xBlock9_18 ++ cert427xBlock9_19
def cert427xBucket9 : BT (List (List Nat)) := buildBucketsBT cert427xW cert427xNodes9
lemma cert427xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert427xG 9 xs.toFinset) cert427xBucket9 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert427xBlock9_0Mem cert427xBlock9_1Mem) cert427xBlock9_2Mem) cert427xBlock9_3Mem) cert427xBlock9_4Mem) cert427xBlock9_5Mem) cert427xBlock9_6Mem) cert427xBlock9_7Mem) cert427xBlock9_8Mem) cert427xBlock9_9Mem) cert427xBlock9_10Mem) cert427xBlock9_11Mem) cert427xBlock9_12Mem) cert427xBlock9_13Mem) cert427xBlock9_14Mem) cert427xBlock9_15Mem) cert427xBlock9_16Mem) cert427xBlock9_17Mem) cert427xBlock9_18Mem) cert427xBlock9_19Mem)
def cert427xBlock10_0Specs : List PoolSpec := [(12,[]),(9,[]),(10,[]),(19,[]),(20,[]),(14,[]),(17,[]),(18,[]),(16,[]),(11,[]),(13,[]),(14,[(3,0,7)]),(6,[(3,0,7)])]
def cert427xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock10_0Specs
def cert427xBlock10_0 : List NodeSpec := [([133,0,1,2,3,4,5,6,7],[0,1,3,4,5,6,7,8,10],[0,2,3,4,5,6,7,10]),([79,0,1,2,3,4,5,6,7],[0,1,2,3,6,8,9],[0,1,6,7,10]),([105,0,1,2,3,4,5,6,7],[0,1,4,6,10,11,12],[0,1,4,5,8])]
lemma cert427xBlock10_0Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock10_0Pools cert427xAutos cert427xBucket9 10 cert427xBlock10_0 = true := by decide +kernel
lemma cert427xBlock10_0Mem : ∀ ns ∈ cert427xBlock10_0, Impossible cert427xG 10 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket9Ok cert427xBlock10_0Ok
def cert427xBlock10_1Specs : List PoolSpec := [(12,[]),(1,[]),(9,[]),(10,[]),(18,[(1,0,2)]),(19,[]),(20,[]),(14,[]),(17,[]),(18,[(1,0,3)]),(16,[]),(13,[])]
def cert427xBlock10_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock10_1Specs
def cert427xBlock10_1 : List NodeSpec := [([0,1,2,8,3,4,5,6,7],[0,1,2,4,6,7],[0,4]),([0,1,2,3,57,4,5,6,7],[0,2,3,7,8,9],[0,1,6,10]),([0,1,2,3,4,5,122,6,7],[0,5,6,8,10,11],[])]
lemma cert427xBlock10_1Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock10_1Pools cert427xAutos cert427xBucket9 10 cert427xBlock10_1 = true := by decide +kernel
lemma cert427xBlock10_1Mem : ∀ ns ∈ cert427xBlock10_1, Impossible cert427xG 10 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket9Ok cert427xBlock10_1Ok
def cert427xBlock10_2Specs : List PoolSpec := [(14,[(1,0,6)]),(12,[]),(1,[]),(9,[]),(14,[(1,0,7)]),(19,[]),(20,[]),(17,[]),(18,[(1,0,6)]),(16,[]),(13,[]),(9,[(1,6,7)]),(18,[(1,0,7)]),(14,[(1,6,7)]),(18,[(1,6,7)])]
def cert427xBlock10_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert427xW cert427xR cert427xSlices cert427xBlock10_2Specs
def cert427xBlock10_2 : List NodeSpec := [([0,1,2,3,4,5,6,9,7],[0,1,3,7,8],[0,1,8,9,10]),([0,1,2,3,4,5,6,7,12],[1,2,3,4,6,7,12],[0,1,4,5,6,7,8,9,10]),([0,1,2,3,4,5,6,7,16],[1,5,6,7,9,10,11,13,14],[0,1,2,3,4,5,6,7,8,9,10])]
lemma cert427xBlock10_2Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock10_2Pools cert427xAutos cert427xBucket9 10 cert427xBlock10_2 = true := by decide +kernel
lemma cert427xBlock10_2Mem : ∀ ns ∈ cert427xBlock10_2, Impossible cert427xG 10 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket9Ok cert427xBlock10_2Ok
def cert427xNodes10 : List NodeSpec := cert427xBlock10_0 ++ cert427xBlock10_1 ++ cert427xBlock10_2
def cert427xBucket10 : BT (List (List Nat)) := buildBucketsBT cert427xW cert427xNodes10
lemma cert427xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert427xG 10 xs.toFinset) cert427xBucket10 := buildBucketsBT_of_mem (forall_append (forall_append cert427xBlock10_0Mem cert427xBlock10_1Mem) cert427xBlock10_2Mem)
def cert427xBlock11_0Specs : List PoolSpec := [(9,[]),(14,[]),(18,[])]
def cert427xBlock11_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert427xW cert427xR cert427xSlices cert427xBlock11_0Specs
def cert427xBlock11_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2],[0,1,2,3,4,5,6,7,8,9,10])]
lemma cert427xBlock11_0Ok : checkNodesBT cert427xW cert427xG cert427xMask cert427xBlock11_0Pools cert427xAutos cert427xBucket10 11 cert427xBlock11_0 = true := by decide +kernel
lemma cert427xBlock11_0Mem : ∀ ns ∈ cert427xBlock11_0, Impossible cert427xG 11 (nodeValsBT cert427xW ns).toFinset := checkNodesBT_mem (by decide) cert427xPairs cert427xWOk (buildPoolsBT_sound cert427xSlicesOk) cert427xAutosOk cert427xBucket10Ok cert427xBlock11_0Ok
def cert427xNodes11 : List NodeSpec := cert427xBlock11_0
def cert427xBucket11 : BT (List (List Nat)) := buildBucketsBT cert427xW cert427xNodes11
lemma cert427xBucket11Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert427xG 11 xs.toFinset) cert427xBucket11 := buildBucketsBT_of_mem cert427xBlock11_0Mem
lemma cert427xBound : Lower cert427xR cert427xG 12 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert427xBucket11Ok (by decide +kernel)
namespace Graph27
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 6) || (x 1 && x 7) || (x 2 && x 3) || (x 2 && x 6) || (x 3 && x 7) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,7]⟩,⟨.and,[1,8]⟩,⟨.or,[0,2]⟩,⟨.or,[10,4]⟩,⟨.and,[6,11]⟩,⟨.or,[2,7]⟩,⟨.and,[3,13]⟩,⟨.or,[4,7]⟩,⟨.and,[5,15]⟩,⟨.or,[9,12]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩

theorem upperSize : upperCircuit.size = 12 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert427xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    12 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert427xG ≠ 0 := by decide
  have hlt : cert427xG < 2^256 := by decide
  have hbit : cert427xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert427xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert427xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 12 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph27
end Frontier
