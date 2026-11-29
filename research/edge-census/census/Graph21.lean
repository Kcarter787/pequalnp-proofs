import Graph19
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert355xR := varsOf 124
def cert355xG : Nat := 0xfffffffffffffffffff0ff00f0f0f000fffffffffffffffffff0ff00f0f0f000
lemma cert355xBound : Lower cert355xR cert355xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert27xBound
def cert356xR := varsOf 61
def cert356xG : Nat := 0xfffaffaafafafaaafffaffaafafafaaafffaffaafafafaaafffaffaafafafaaa
lemma cert356xBound : Lower cert356xR cert356xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert27xBound
def cert358xR : List Nat := varsOf 156
def cert358xG : Nat := 0xfffff000fffff000fffff000fffff000f0f0f000f0f0f000f0f0f000f0f0f000
def cert358xPos : List Nat := [12,12,20,20,140,140,152]
def cert358xNeg : List Nat := [4,8,4,16,132,136,136]
def cert358xMask : Nat := fullMask 7
def cert358xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73,0x62),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert358xSteps : List (Nat × Nat × Nat) := []
def cert358xW : BT Decor := buildWiresBT 2 cert358xBase cert358xSteps
def cert358xAutoList : List (List (Nat × Nat)) := [[]]
def cert358xAutos : BT (List (Nat × Nat)) := btOfList 1 cert358xAutoList
lemma cert358xPairs : goodPairs cert358xG cert358xPos cert358xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert358xBaseOk : ∀ x ∈ cert358xBase, faithful cert358xPos cert358xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert358xWOk : btAll (fun x => faithful cert358xPos cert358xNeg x ∧ x.1 < 2^256) cert358xW := buildWiresBT_faithful cert358xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert358xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert358xG = cert358xG) cert358xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert358xSliceList : List (Option (Nat × Nat)) := []
def cert358xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert358xSliceList
lemma cert358xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert358xR cert358xG p.1 p.2) cert358xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert358xR cert358xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert358xEmpty : BT (List (List Nat)) := BT.empty
lemma cert358xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert358xG (3 - 1) xs.toFinset) cert358xEmpty := trivial
def cert358xBlock3_0Specs : List PoolSpec := []
def cert358xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert358xW cert358xR cert358xSlices cert358xBlock3_0Specs
def cert358xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert358xBlock3_0Ok : checkNodesBT cert358xW cert358xG cert358xMask cert358xBlock3_0Pools cert358xAutos cert358xEmpty 3 cert358xBlock3_0 = true := by decide +kernel
lemma cert358xBlock3_0Mem : ∀ ns ∈ cert358xBlock3_0, Impossible cert358xG 3 (nodeValsBT cert358xW ns).toFinset := checkNodesBT_mem (by decide) cert358xPairs cert358xWOk (buildPoolsBT_sound cert358xSlicesOk) cert358xAutosOk cert358xEmptyOk cert358xBlock3_0Ok
def cert358xNodes3 : List NodeSpec := cert358xBlock3_0
def cert358xBucket3 : BT (List (List Nat)) := buildBucketsBT cert358xW cert358xNodes3
lemma cert358xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert358xG 3 xs.toFinset) cert358xBucket3 := buildBucketsBT_of_mem cert358xBlock3_0Mem
lemma cert358xBound : Lower cert358xR cert358xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 7,16,144)]) (by decide +kernel) cert358xBucket3Ok (by decide +kernel)
def cert359xR : List Nat := varsOf 180
def cert359xG : Nat := 0xffffffffffff0000ffffffffffff0000f0f00000f0f00000f0f00000f0f00000
def cert359xPos : List Nat := [20,20,52,52,144,144,164]
def cert359xNeg : List Nat := [4,16,36,48,16,128,36]
def cert359xMask : Nat := fullMask 7
def cert359xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x45),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert359xSteps : List (Nat × Nat × Nat) := []
def cert359xW : BT Decor := buildWiresBT 2 cert359xBase cert359xSteps
def cert359xAutoList : List (List (Nat × Nat)) := [[]]
def cert359xAutos : BT (List (Nat × Nat)) := btOfList 1 cert359xAutoList
lemma cert359xPairs : goodPairs cert359xG cert359xPos cert359xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert359xBaseOk : ∀ x ∈ cert359xBase, faithful cert359xPos cert359xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert359xWOk : btAll (fun x => faithful cert359xPos cert359xNeg x ∧ x.1 < 2^256) cert359xW := buildWiresBT_faithful cert359xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert359xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert359xG = cert359xG) cert359xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert359xSliceList : List (Option (Nat × Nat)) := []
def cert359xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert359xSliceList
lemma cert359xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert359xR cert359xG p.1 p.2) cert359xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert359xR cert359xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert359xEmpty : BT (List (List Nat)) := BT.empty
lemma cert359xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert359xG (3 - 1) xs.toFinset) cert359xEmpty := trivial
def cert359xBlock3_0Specs : List PoolSpec := []
def cert359xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert359xW cert359xR cert359xSlices cert359xBlock3_0Specs
def cert359xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert359xBlock3_0Ok : checkNodesBT cert359xW cert359xG cert359xMask cert359xBlock3_0Pools cert359xAutos cert359xEmpty 3 cert359xBlock3_0 = true := by decide +kernel
lemma cert359xBlock3_0Mem : ∀ ns ∈ cert359xBlock3_0, Impossible cert359xG 3 (nodeValsBT cert359xW ns).toFinset := checkNodesBT_mem (by decide) cert359xPairs cert359xWOk (buildPoolsBT_sound cert359xSlicesOk) cert359xAutosOk cert359xEmptyOk cert359xBlock3_0Ok
def cert359xNodes3 : List NodeSpec := cert359xBlock3_0
def cert359xBucket3 : BT (List (List Nat)) := buildBucketsBT cert359xW cert359xNodes3
lemma cert359xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert359xG 3 xs.toFinset) cert359xBucket3 := buildBucketsBT_of_mem cert359xBlock3_0Mem
lemma cert359xBound : Lower cert359xR cert359xG 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 5,128,160),(VAR 7,16,144)]) (by decide +kernel) cert359xBucket3Ok (by decide +kernel)
def cert357xR : List Nat := varsOf 188
def cert357xG : Nat := 0xfffffffffffff000fffffffffffff000fff0ff00f0f0f000fff0ff00f0f0f000
def cert357xPos : List Nat := [12,12,12,12,12,12,20,20,20,20,20,20,28,40,40,40,40,52,52,56,56,140,140,144,144,152,152,160,160,164,164]
def cert357xNeg : List Nat := [4,8,24,36,132,136,4,16,24,36,48,132,24,8,32,48,136,36,48,24,48,132,136,16,128,24,136,32,128,36,132]
def cert357xMask : Nat := fullMask 31
def cert357xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x60661fff,0x60220a59),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x679f03f,0x6493126),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x79e1fc0,0x29c9584),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x781fe000,0x2816c608),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe00000,0x55610830)]
def cert357xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,1,7),(1,0,4),(3,2,9),(1,1,2),(3,0,11),(1,1,3),(1,1,4),(3,3,14),(1,2,3),(2,16,4),(1,2,4),(1,3,4)]
def cert357xW : BT Decor := buildWiresBT 5 cert357xBase cert357xSteps
def cert357xAutoList : List (List (Nat × Nat)) := [[]]
def cert357xAutos : BT (List (Nat × Nat)) := btOfList 1 cert357xAutoList
lemma cert357xPairs : goodPairs cert357xG cert357xPos cert357xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert357xBaseOk : ∀ x ∈ cert357xBase, faithful cert357xPos cert357xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert357xWOk : btAll (fun x => faithful cert357xPos cert357xNeg x ∧ x.1 < 2^256) cert357xW := buildWiresBT_faithful cert357xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert357xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert357xG = cert357xG) cert357xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert357xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4),some (subcubeFast 4 0,4)]
def cert357xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert357xSliceList
lemma cert357xSlice0 : Slice cert357xR cert357xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert27xR) (qGoal := cert27xG) (by decide +kernel) cert27xBound
lemma cert357xSlice1 : Slice cert357xR cert357xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert358xR) (qGoal := cert358xG) (by decide +kernel) cert358xBound
lemma cert357xSlice2 : Slice cert357xR cert357xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert357xSlice3 : Slice cert357xR cert357xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert359xR) (qGoal := cert359xG) (by decide +kernel) cert359xBound
lemma cert357xSlice4 : Slice cert357xR cert357xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert270xR) (qGoal := cert270xG) (by decide +kernel) cert270xBound
lemma cert357xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert357xR cert357xG p.1 p.2) cert357xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert357xR cert357xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert357xSlice0) (forall_cons (fun _ h => by cases h; exact cert357xSlice1) (forall_cons (fun _ h => by cases h; exact cert357xSlice2) (forall_cons (fun _ h => by cases h; exact cert357xSlice3) (forall_cons (fun _ h => by cases h; exact cert357xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert357xEmpty : BT (List (List Nat)) := BT.empty
lemma cert357xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert357xG (4 - 1) xs.toFinset) cert357xEmpty := trivial
def cert357xBlock4_0Specs : List PoolSpec := []
def cert357xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert357xW cert357xR cert357xSlices cert357xBlock4_0Specs
def cert357xBlock4_0 : List NodeSpec := [([17,0,1,2,3],[],[]),([15,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert357xBlock4_0Ok : checkNodesBT cert357xW cert357xG cert357xMask cert357xBlock4_0Pools cert357xAutos cert357xEmpty 4 cert357xBlock4_0 = true := by decide +kernel
lemma cert357xBlock4_0Mem : ∀ ns ∈ cert357xBlock4_0, Impossible cert357xG 4 (nodeValsBT cert357xW ns).toFinset := checkNodesBT_mem (by decide) cert357xPairs cert357xWOk (buildPoolsBT_sound cert357xSlicesOk) cert357xAutosOk cert357xEmptyOk cert357xBlock4_0Ok
def cert357xBlock4_1Specs : List PoolSpec := []
def cert357xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert357xW cert357xR cert357xSlices cert357xBlock4_1Specs
def cert357xBlock4_1 : List NodeSpec := [([8,0,2,3,4],[],[]),([12,1,2,3,4],[],[])]
lemma cert357xBlock4_1Ok : checkNodesBT cert357xW cert357xG cert357xMask cert357xBlock4_1Pools cert357xAutos cert357xEmpty 4 cert357xBlock4_1 = true := by decide +kernel
lemma cert357xBlock4_1Mem : ∀ ns ∈ cert357xBlock4_1, Impossible cert357xG 4 (nodeValsBT cert357xW ns).toFinset := checkNodesBT_mem (by decide) cert357xPairs cert357xWOk (buildPoolsBT_sound cert357xSlicesOk) cert357xAutosOk cert357xEmptyOk cert357xBlock4_1Ok
def cert357xNodes4 : List NodeSpec := cert357xBlock4_0 ++ cert357xBlock4_1
def cert357xBucket4 : BT (List (List Nat)) := buildBucketsBT cert357xW cert357xNodes4
lemma cert357xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert357xG 4 xs.toFinset) cert357xBucket4 := buildBucketsBT_of_mem (forall_append cert357xBlock4_0Mem cert357xBlock4_1Mem)
def cert357xBlock5_0Specs : List PoolSpec := [(4,[])]
def cert357xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert357xW cert357xR cert357xSlices cert357xBlock5_0Specs
def cert357xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[],[]),([0,1,2,11,3,4],[0],[0])]
lemma cert357xBlock5_0Ok : checkNodesBT cert357xW cert357xG cert357xMask cert357xBlock5_0Pools cert357xAutos cert357xBucket4 5 cert357xBlock5_0 = true := by decide +kernel
lemma cert357xBlock5_0Mem : ∀ ns ∈ cert357xBlock5_0, Impossible cert357xG 5 (nodeValsBT cert357xW ns).toFinset := checkNodesBT_mem (by decide) cert357xPairs cert357xWOk (buildPoolsBT_sound cert357xSlicesOk) cert357xAutosOk cert357xBucket4Ok cert357xBlock5_0Ok
def cert357xBlock5_1Specs : List PoolSpec := [(3,[]),(0,[])]
def cert357xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert357xW cert357xR cert357xSlices cert357xBlock5_1Specs
def cert357xBlock5_1 : List NodeSpec := [([0,1,2,3,7,4],[0],[0]),([0,1,2,3,13,4],[],[]),([0,1,2,3,16,4],[1],[0])]
lemma cert357xBlock5_1Ok : checkNodesBT cert357xW cert357xG cert357xMask cert357xBlock5_1Pools cert357xAutos cert357xBucket4 5 cert357xBlock5_1 = true := by decide +kernel
lemma cert357xBlock5_1Mem : ∀ ns ∈ cert357xBlock5_1, Impossible cert357xG 5 (nodeValsBT cert357xW ns).toFinset := checkNodesBT_mem (by decide) cert357xPairs cert357xWOk (buildPoolsBT_sound cert357xSlicesOk) cert357xAutosOk cert357xBucket4Ok cert357xBlock5_1Ok
def cert357xBlock5_2Specs : List PoolSpec := [(2,[]),(1,[])]
def cert357xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert357xW cert357xR cert357xSlices cert357xBlock5_2Specs
def cert357xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[1],[0]),([0,1,2,3,4,18],[],[])]
lemma cert357xBlock5_2Ok : checkNodesBT cert357xW cert357xG cert357xMask cert357xBlock5_2Pools cert357xAutos cert357xBucket4 5 cert357xBlock5_2 = true := by decide +kernel
lemma cert357xBlock5_2Mem : ∀ ns ∈ cert357xBlock5_2, Impossible cert357xG 5 (nodeValsBT cert357xW ns).toFinset := checkNodesBT_mem (by decide) cert357xPairs cert357xWOk (buildPoolsBT_sound cert357xSlicesOk) cert357xAutosOk cert357xBucket4Ok cert357xBlock5_2Ok
def cert357xBlock5_3Specs : List PoolSpec := []
def cert357xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert357xW cert357xR cert357xSlices cert357xBlock5_3Specs
def cert357xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert357xBlock5_3Ok : checkNodesBT cert357xW cert357xG cert357xMask cert357xBlock5_3Pools cert357xAutos cert357xBucket4 5 cert357xBlock5_3 = true := by decide +kernel
lemma cert357xBlock5_3Mem : ∀ ns ∈ cert357xBlock5_3, Impossible cert357xG 5 (nodeValsBT cert357xW ns).toFinset := checkNodesBT_mem (by decide) cert357xPairs cert357xWOk (buildPoolsBT_sound cert357xSlicesOk) cert357xAutosOk cert357xBucket4Ok cert357xBlock5_3Ok
def cert357xNodes5 : List NodeSpec := cert357xBlock5_0 ++ cert357xBlock5_1 ++ cert357xBlock5_2 ++ cert357xBlock5_3
def cert357xBucket5 : BT (List (List Nat)) := buildBucketsBT cert357xW cert357xNodes5
lemma cert357xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert357xG 5 xs.toFinset) cert357xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert357xBlock5_0Mem cert357xBlock5_1Mem) cert357xBlock5_2Mem) cert357xBlock5_3Mem)
def cert357xBlock6_0Specs : List PoolSpec := [(3,[]),(2,[]),(4,[]),(1,[]),(0,[])]
def cert357xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert357xW cert357xR cert357xSlices cert357xBlock6_0Specs
def cert357xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert357xBlock6_0Ok : checkNodesBT cert357xW cert357xG cert357xMask cert357xBlock6_0Pools cert357xAutos cert357xBucket5 6 cert357xBlock6_0 = true := by decide +kernel
lemma cert357xBlock6_0Mem : ∀ ns ∈ cert357xBlock6_0, Impossible cert357xG 6 (nodeValsBT cert357xW ns).toFinset := checkNodesBT_mem (by decide) cert357xPairs cert357xWOk (buildPoolsBT_sound cert357xSlicesOk) cert357xAutosOk cert357xBucket5Ok cert357xBlock6_0Ok
def cert357xNodes6 : List NodeSpec := cert357xBlock6_0
def cert357xBucket6 : BT (List (List Nat)) := buildBucketsBT cert357xW cert357xNodes6
lemma cert357xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert357xG 6 xs.toFinset) cert357xBucket6 := buildBucketsBT_of_mem cert357xBlock6_0Mem
lemma cert357xBound : Lower cert357xR cert357xG 7 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40),(VAR 7,16,144)]) (by decide +kernel) cert357xBucket6Ok (by decide +kernel)
def cert361xR : List Nat := varsOf 209
def cert361xG : Nat := 0xffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaa0000000000000000
def cert361xPos : List Nat := [65,65,81,81,144,145,192,192]
def cert361xNeg : List Nat := [1,64,17,80,16,17,64,128]
def cert361xMask : Nat := fullMask 8
def cert361xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert361xSteps : List (Nat × Nat × Nat) := []
def cert361xW : BT Decor := buildWiresBT 2 cert361xBase cert361xSteps
def cert361xAutoList : List (List (Nat × Nat)) := [[]]
def cert361xAutos : BT (List (Nat × Nat)) := btOfList 1 cert361xAutoList
lemma cert361xPairs : goodPairs cert361xG cert361xPos cert361xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert361xBaseOk : ∀ x ∈ cert361xBase, faithful cert361xPos cert361xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert361xWOk : btAll (fun x => faithful cert361xPos cert361xNeg x ∧ x.1 < 2^256) cert361xW := buildWiresBT_faithful cert361xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert361xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert361xG = cert361xG) cert361xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert361xSliceList : List (Option (Nat × Nat)) := []
def cert361xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert361xSliceList
lemma cert361xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert361xR cert361xG p.1 p.2) cert361xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert361xR cert361xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert361xEmpty : BT (List (List Nat)) := BT.empty
lemma cert361xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert361xG (3 - 1) xs.toFinset) cert361xEmpty := trivial
def cert361xBlock3_0Specs : List PoolSpec := []
def cert361xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert361xW cert361xR cert361xSlices cert361xBlock3_0Specs
def cert361xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert361xBlock3_0Ok : checkNodesBT cert361xW cert361xG cert361xMask cert361xBlock3_0Pools cert361xAutos cert361xEmpty 3 cert361xBlock3_0 = true := by decide +kernel
lemma cert361xBlock3_0Mem : ∀ ns ∈ cert361xBlock3_0, Impossible cert361xG 3 (nodeValsBT cert361xW ns).toFinset := checkNodesBT_mem (by decide) cert361xPairs cert361xWOk (buildPoolsBT_sound cert361xSlicesOk) cert361xAutosOk cert361xEmptyOk cert361xBlock3_0Ok
def cert361xNodes3 : List NodeSpec := cert361xBlock3_0
def cert361xBucket3 : BT (List (List Nat)) := buildBucketsBT cert361xW cert361xNodes3
lemma cert361xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert361xG 3 xs.toFinset) cert361xBucket3 := buildBucketsBT_of_mem cert361xBlock3_0Mem
lemma cert361xBound : Lower cert361xR cert361xG 4 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 4,128,144),(VAR 6,1,65),(VAR 7,16,144)]) (by decide +kernel) cert361xBucket3Ok (by decide +kernel)
def cert360xR := varsOf 213
def cert360xG : Nat := 0xffffffffffffffffffff0000ffff0000fafaaaaafafaaaaaf0f00000f0f00000
lemma cert360xBound : Lower cert360xR cert360xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,16,20)]) (by decide +kernel) cert361xBound
def cert362xR := varsOf 213
def cert362xG : Nat := 0xfffffffffffffffffffff0f0fffff0f0fafafafafafafafaf0f0f0f0f0f0f0f0
lemma cert362xBound : Lower cert362xR cert362xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert361xBound
def cert364xR : List Nat := varsOf 225
def cert364xG : Nat := 0xffffffffffffffffffffffff00000000aaaaaaaaaaaaaaaa0000000000000000
def cert364xPos : List Nat := [65,65,97,97,160,161,192,192]
def cert364xNeg : List Nat := [1,64,33,96,32,33,64,128]
def cert364xMask : Nat := fullMask 8
def cert364xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert364xSteps : List (Nat × Nat × Nat) := []
def cert364xW : BT Decor := buildWiresBT 2 cert364xBase cert364xSteps
def cert364xAutoList : List (List (Nat × Nat)) := [[]]
def cert364xAutos : BT (List (Nat × Nat)) := btOfList 1 cert364xAutoList
lemma cert364xPairs : goodPairs cert364xG cert364xPos cert364xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert364xBaseOk : ∀ x ∈ cert364xBase, faithful cert364xPos cert364xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert364xWOk : btAll (fun x => faithful cert364xPos cert364xNeg x ∧ x.1 < 2^256) cert364xW := buildWiresBT_faithful cert364xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert364xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert364xG = cert364xG) cert364xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert364xSliceList : List (Option (Nat × Nat)) := []
def cert364xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert364xSliceList
lemma cert364xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert364xR cert364xG p.1 p.2) cert364xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert364xR cert364xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert364xEmpty : BT (List (List Nat)) := BT.empty
lemma cert364xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert364xG (3 - 1) xs.toFinset) cert364xEmpty := trivial
def cert364xBlock3_0Specs : List PoolSpec := []
def cert364xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert364xW cert364xR cert364xSlices cert364xBlock3_0Specs
def cert364xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert364xBlock3_0Ok : checkNodesBT cert364xW cert364xG cert364xMask cert364xBlock3_0Pools cert364xAutos cert364xEmpty 3 cert364xBlock3_0 = true := by decide +kernel
lemma cert364xBlock3_0Mem : ∀ ns ∈ cert364xBlock3_0, Impossible cert364xG 3 (nodeValsBT cert364xW ns).toFinset := checkNodesBT_mem (by decide) cert364xPairs cert364xWOk (buildPoolsBT_sound cert364xSlicesOk) cert364xAutosOk cert364xEmptyOk cert364xBlock3_0Ok
def cert364xNodes3 : List NodeSpec := cert364xBlock3_0
def cert364xBucket3 : BT (List (List Nat)) := buildBucketsBT cert364xW cert364xNodes3
lemma cert364xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert364xG 3 xs.toFinset) cert364xBucket3 := buildBucketsBT_of_mem cert364xBlock3_0Mem
lemma cert364xBound : Lower cert364xR cert364xG 4 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 5,128,160),(VAR 6,1,65),(VAR 7,32,160)]) (by decide +kernel) cert364xBucket3Ok (by decide +kernel)
def cert363xR := varsOf 233
def cert363xG : Nat := 0xffffffffffffffffffffffff00000000ffaaffaaaaaaaaaaff00ff0000000000
lemma cert363xBound : Lower cert363xR cert363xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,32,40)]) (by decide +kernel) cert364xBound
def cert365xR := varsOf 233
def cert365xG : Nat := 0xffffffffffffffffffffffffff00ff00ffaaffaaffaaffaaff00ff00ff00ff00
lemma cert365xBound : Lower cert365xR cert365xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert364xBound
def cert366xR := varsOf 241
def cert366xG : Nat := 0xffffffffffffffffffffffffffff0000aaaaaaaaaaaaaaaa0000000000000000
lemma cert366xBound : Lower cert366xR cert366xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,128,160)]) (by decide +kernel) cert361xBound
def cert367xR := varsOf 241
def cert367xG : Nat := 0xffffffffffffffffffffffffffff0000ffffaaaaffffaaaaffff0000ffff0000
lemma cert367xBound : Lower cert367xR cert367xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert364xBound
def cert368xR := varsOf 241
def cert368xG : Nat := 0xffffffffffffffffffffffffffff0000ffffffffaaaaaaaaffffffff00000000
lemma cert368xBound : Lower cert368xR cert368xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert361xBound
def cert370xR : List Nat := varsOf 212
def cert370xG : Nat := 0xffffffffffffffffffff0000ffff0000f0f00000f0f00000f0f00000f0f00000
def cert370xPos : List Nat := [20,20,84,84,144,144,196]
def cert370xNeg : List Nat := [4,16,68,80,16,128,68]
def cert370xMask : Nat := fullMask 7
def cert370xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x45),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert370xSteps : List (Nat × Nat × Nat) := []
def cert370xW : BT Decor := buildWiresBT 2 cert370xBase cert370xSteps
def cert370xAutoList : List (List (Nat × Nat)) := [[]]
def cert370xAutos : BT (List (Nat × Nat)) := btOfList 1 cert370xAutoList
lemma cert370xPairs : goodPairs cert370xG cert370xPos cert370xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert370xBaseOk : ∀ x ∈ cert370xBase, faithful cert370xPos cert370xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert370xWOk : btAll (fun x => faithful cert370xPos cert370xNeg x ∧ x.1 < 2^256) cert370xW := buildWiresBT_faithful cert370xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert370xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert370xG = cert370xG) cert370xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert370xSliceList : List (Option (Nat × Nat)) := []
def cert370xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert370xSliceList
lemma cert370xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert370xR cert370xG p.1 p.2) cert370xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert370xR cert370xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert370xEmpty : BT (List (List Nat)) := BT.empty
lemma cert370xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert370xG (3 - 1) xs.toFinset) cert370xEmpty := trivial
def cert370xBlock3_0Specs : List PoolSpec := []
def cert370xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert370xW cert370xR cert370xSlices cert370xBlock3_0Specs
def cert370xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert370xBlock3_0Ok : checkNodesBT cert370xW cert370xG cert370xMask cert370xBlock3_0Pools cert370xAutos cert370xEmpty 3 cert370xBlock3_0 = true := by decide +kernel
lemma cert370xBlock3_0Mem : ∀ ns ∈ cert370xBlock3_0, Impossible cert370xG 3 (nodeValsBT cert370xW ns).toFinset := checkNodesBT_mem (by decide) cert370xPairs cert370xWOk (buildPoolsBT_sound cert370xSlicesOk) cert370xAutosOk cert370xEmptyOk cert370xBlock3_0Ok
def cert370xNodes3 : List NodeSpec := cert370xBlock3_0
def cert370xBucket3 : BT (List (List Nat)) := buildBucketsBT cert370xW cert370xNodes3
lemma cert370xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert370xG 3 xs.toFinset) cert370xBucket3 := buildBucketsBT_of_mem cert370xBlock3_0Mem
lemma cert370xBound : Lower cert370xR cert370xG 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 6,128,192),(VAR 7,16,144)]) (by decide +kernel) cert370xBucket3Ok (by decide +kernel)
def cert369xR : List Nat := varsOf 221
def cert369xG : Nat := 0xfffffffffffffffffffff000fffff000fafafaaafafafaaaf0f0f000f0f0f000
def cert369xPos : List Nat := [12,12,13,13,20,20,21,65,65,69,69,73,73,76,76,81,81,84,140,140,144,144,145,152,152,192,196]
def cert369xNeg : List Nat := [4,8,5,9,4,16,5,1,64,5,68,9,72,68,72,17,80,68,132,136,16,128,17,24,136,128,68]
def cert369xMask : Nat := fullMask 27
def cert369xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x419fcc,0x408acc),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x40e667f,0x4062655),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x18c780f,0x188580a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1f38070,0xd18020),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x603ff80,0x4037500),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x32c0000)]
def cert369xSteps : List (Nat × Nat × Nat) := []
def cert369xW : BT Decor := buildWiresBT 3 cert369xBase cert369xSteps
def cert369xAutoList : List (List (Nat × Nat)) := [[]]
def cert369xAutos : BT (List (Nat × Nat)) := btOfList 1 cert369xAutoList
lemma cert369xPairs : goodPairs cert369xG cert369xPos cert369xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert369xBaseOk : ∀ x ∈ cert369xBase, faithful cert369xPos cert369xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert369xWOk : btAll (fun x => faithful cert369xPos cert369xNeg x ∧ x.1 < 2^256) cert369xW := buildWiresBT_faithful cert369xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert369xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert369xG = cert369xG) cert369xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert369xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 1,4),some (subcubeFast 9 0,4),some (subcubeFast 4 8,4)]
def cert369xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert369xSliceList
lemma cert369xSlice0 : Slice cert369xR cert369xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert358xR) (qGoal := cert358xG) (by decide +kernel) cert358xBound
lemma cert369xSlice1 : Slice cert369xR cert369xG (subcubeFast 9 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert370xR) (qGoal := cert370xG) (by decide +kernel) cert370xBound
lemma cert369xSlice2 : Slice cert369xR cert369xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert361xR) (qGoal := cert361xG) (by decide +kernel) cert361xBound
lemma cert369xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert369xR cert369xG p.1 p.2) cert369xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert369xR cert369xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert369xSlice0) (forall_cons (fun _ h => by cases h; exact cert369xSlice1) (forall_cons (fun _ h => by cases h; exact cert369xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert369xEmpty : BT (List (List Nat)) := BT.empty
lemma cert369xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert369xG (6 - 1) xs.toFinset) cert369xEmpty := trivial
def cert369xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert369xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert369xW cert369xR cert369xSlices cert369xBlock6_0Specs
def cert369xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert369xBlock6_0Ok : checkNodesBT cert369xW cert369xG cert369xMask cert369xBlock6_0Pools cert369xAutos cert369xEmpty 6 cert369xBlock6_0 = true := by decide +kernel
lemma cert369xBlock6_0Mem : ∀ ns ∈ cert369xBlock6_0, Impossible cert369xG 6 (nodeValsBT cert369xW ns).toFinset := checkNodesBT_mem (by decide) cert369xPairs cert369xWOk (buildPoolsBT_sound cert369xSlicesOk) cert369xAutosOk cert369xEmptyOk cert369xBlock6_0Ok
def cert369xNodes6 : List NodeSpec := cert369xBlock6_0
def cert369xBucket6 : BT (List (List Nat)) := buildBucketsBT cert369xW cert369xNodes6
lemma cert369xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert369xG 6 xs.toFinset) cert369xBucket6 := buildBucketsBT_of_mem cert369xBlock6_0Mem
lemma cert369xBound : Lower cert369xR cert369xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 6,1,65),(VAR 7,16,144)]) (by decide +kernel) cert369xBucket6Ok (by decide +kernel)
def cert371xR : List Nat := varsOf 237
def cert371xG : Nat := 0xfffffffffffffffffffffffff000f000ffaaffaafaaafaaaff00ff00f000f000
def cert371xPos : List Nat := [12,12,13,13,40,40,41,65,65,69,69,73,73,76,76,97,97,104,140,140,160,161,164,164,192,200]
def cert371xNeg : List Nat := [4,8,5,9,8,32,9,1,64,5,68,9,72,68,72,33,96,72,132,136,32,33,36,132,128,72]
def cert371xMask : Nat := fullMask 26
def cert371xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x219fcc,0x208acc),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcc660f,0xc42605),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x20e787f,0x20a585a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf38070,0x718020),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x303ff80,0x2037500),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x18c0000)]
def cert371xSteps : List (Nat × Nat × Nat) := []
def cert371xW : BT Decor := buildWiresBT 3 cert371xBase cert371xSteps
def cert371xAutoList : List (List (Nat × Nat)) := [[]]
def cert371xAutos : BT (List (Nat × Nat)) := btOfList 1 cert371xAutoList
lemma cert371xPairs : goodPairs cert371xG cert371xPos cert371xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert371xBaseOk : ∀ x ∈ cert371xBase, faithful cert371xPos cert371xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert371xWOk : btAll (fun x => faithful cert371xPos cert371xNeg x ∧ x.1 < 2^256) cert371xW := buildWiresBT_faithful cert371xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert371xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert371xG = cert371xG) cert371xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert371xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 1,4),some (subcubeFast 8 4,4),some (subcubeFast 5 0,4)]
def cert371xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert371xSliceList
lemma cert371xSlice0 : Slice cert371xR cert371xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert371xSlice1 : Slice cert371xR cert371xG (subcubeFast 8 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert364xR) (qGoal := cert364xG) (by decide +kernel) cert364xBound
lemma cert371xSlice2 : Slice cert371xR cert371xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert371xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert371xR cert371xG p.1 p.2) cert371xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert371xR cert371xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert371xSlice0) (forall_cons (fun _ h => by cases h; exact cert371xSlice1) (forall_cons (fun _ h => by cases h; exact cert371xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert371xEmpty : BT (List (List Nat)) := BT.empty
lemma cert371xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert371xG (6 - 1) xs.toFinset) cert371xEmpty := trivial
def cert371xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert371xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert371xW cert371xR cert371xSlices cert371xBlock6_0Specs
def cert371xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert371xBlock6_0Ok : checkNodesBT cert371xW cert371xG cert371xMask cert371xBlock6_0Pools cert371xAutos cert371xEmpty 6 cert371xBlock6_0 = true := by decide +kernel
lemma cert371xBlock6_0Mem : ∀ ns ∈ cert371xBlock6_0, Impossible cert371xG 6 (nodeValsBT cert371xW ns).toFinset := checkNodesBT_mem (by decide) cert371xPairs cert371xWOk (buildPoolsBT_sound cert371xSlicesOk) cert371xAutosOk cert371xEmptyOk cert371xBlock6_0Ok
def cert371xNodes6 : List NodeSpec := cert371xBlock6_0
def cert371xBucket6 : BT (List (List Nat)) := buildBucketsBT cert371xW cert371xNodes6
lemma cert371xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert371xG 6 xs.toFinset) cert371xBucket6 := buildBucketsBT_of_mem cert371xBlock6_0Mem
lemma cert371xBound : Lower cert371xR cert371xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,8,12),(VAR 3,4,12),(VAR 5,8,40),(VAR 6,1,65),(VAR 7,32,160)]) (by decide +kernel) cert371xBucket6Ok (by decide +kernel)
def cert372xR : List Nat := varsOf 245
def cert372xG : Nat := 0xffffffffffffffffffffffffffff0000fafaaaaafafaaaaaf0f00000f0f00000
def cert372xPos : List Nat := [20,20,21,21,52,52,65,65,69,69,81,81,84,84,97,97,144,144,145,160,161,161,164,164,192,192]
def cert372xNeg : List Nat := [4,16,5,17,36,48,1,64,5,68,17,80,68,80,33,96,16,128,17,128,33,129,36,132,64,128]
def cert372xMask : Nat := fullMask 26
def cert372xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x34cfcc,0x34454c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc0333f,0xc01315),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x73c3f,0x52c2a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf8c030,0x50c030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x300ffc0,0x100ba80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert372xSteps : List (Nat × Nat × Nat) := [(3,3,5)]
def cert372xW : BT Decor := buildWiresBT 3 cert372xBase cert372xSteps
def cert372xAutoList : List (List (Nat × Nat)) := [[]]
def cert372xAutos : BT (List (Nat × Nat)) := btOfList 1 cert372xAutoList
lemma cert372xPairs : goodPairs cert372xG cert372xPos cert372xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert372xBaseOk : ∀ x ∈ cert372xBase, faithful cert372xPos cert372xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert372xWOk : btAll (fun x => faithful cert372xPos cert372xNeg x ∧ x.1 < 2^256) cert372xW := buildWiresBT_faithful cert372xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert372xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert372xG = cert372xG) cert372xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert372xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 65 0,4),some (subcubeFast 64 1,4),some (subcubeFast 36 0,4),some (subcubeFast 20 0,4),some (subcubeFast 16 4,4)]
def cert372xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert372xSliceList
lemma cert372xSlice0 : Slice cert372xR cert372xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert359xR) (qGoal := cert359xG) (by decide +kernel) cert359xBound
lemma cert372xSlice1 : Slice cert372xR cert372xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert359xR) (qGoal := cert359xG) (by decide +kernel) cert359xBound
lemma cert372xSlice2 : Slice cert372xR cert372xG (subcubeFast 36 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert361xR) (qGoal := cert361xG) (by decide +kernel) cert361xBound
lemma cert372xSlice3 : Slice cert372xR cert372xG (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert364xR) (qGoal := cert364xG) (by decide +kernel) cert364xBound
lemma cert372xSlice4 : Slice cert372xR cert372xG (subcubeFast 16 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert364xR) (qGoal := cert364xG) (by decide +kernel) cert364xBound
lemma cert372xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert372xR cert372xG p.1 p.2) cert372xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert372xR cert372xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert372xSlice0) (forall_cons (fun _ h => by cases h; exact cert372xSlice1) (forall_cons (fun _ h => by cases h; exact cert372xSlice2) (forall_cons (fun _ h => by cases h; exact cert372xSlice3) (forall_cons (fun _ h => by cases h; exact cert372xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert372xEmpty : BT (List (List Nat)) := BT.empty
lemma cert372xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert372xG (5 - 1) xs.toFinset) cert372xEmpty := trivial
def cert372xBlock5_0Specs : List PoolSpec := []
def cert372xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert372xW cert372xR cert372xSlices cert372xBlock5_0Specs
def cert372xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert372xBlock5_0Ok : checkNodesBT cert372xW cert372xG cert372xMask cert372xBlock5_0Pools cert372xAutos cert372xEmpty 5 cert372xBlock5_0 = true := by decide +kernel
lemma cert372xBlock5_0Mem : ∀ ns ∈ cert372xBlock5_0, Impossible cert372xG 5 (nodeValsBT cert372xW ns).toFinset := checkNodesBT_mem (by decide) cert372xPairs cert372xWOk (buildPoolsBT_sound cert372xSlicesOk) cert372xAutosOk cert372xEmptyOk cert372xBlock5_0Ok
def cert372xNodes5 : List NodeSpec := cert372xBlock5_0
def cert372xBucket5 : BT (List (List Nat)) := buildBucketsBT cert372xW cert372xNodes5
lemma cert372xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert372xG 5 xs.toFinset) cert372xBucket5 := buildBucketsBT_of_mem cert372xBlock5_0Mem
def cert372xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert372xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert372xW cert372xR cert372xSlices cert372xBlock6_0Specs
def cert372xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert372xBlock6_0Ok : checkNodesBT cert372xW cert372xG cert372xMask cert372xBlock6_0Pools cert372xAutos cert372xBucket5 6 cert372xBlock6_0 = true := by decide +kernel
lemma cert372xBlock6_0Mem : ∀ ns ∈ cert372xBlock6_0, Impossible cert372xG 6 (nodeValsBT cert372xW ns).toFinset := checkNodesBT_mem (by decide) cert372xPairs cert372xWOk (buildPoolsBT_sound cert372xSlicesOk) cert372xAutosOk cert372xBucket5Ok cert372xBlock6_0Ok
def cert372xNodes6 : List NodeSpec := cert372xBlock6_0
def cert372xBucket6 : BT (List (List Nat)) := buildBucketsBT cert372xW cert372xNodes6
lemma cert372xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert372xG 6 xs.toFinset) cert372xBucket6 := buildBucketsBT_of_mem cert372xBlock6_0Mem
lemma cert372xBound : Lower cert372xR cert372xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,16,20),(VAR 4,4,20),(VAR 5,128,160),(VAR 6,1,65),(VAR 7,16,144)]) (by decide +kernel) cert372xBucket6Ok (by decide +kernel)
def cert373xR : List Nat := varsOf 249
def cert373xG : Nat := 0xffffffffffffffffffffffffffff0000ffaaffaaaaaaaaaaff00ff0000000000
def cert373xPos : List Nat := [40,40,41,41,56,56,65,65,73,73,81,81,97,97,104,104,144,144,145,145,152,152,160,160,192,192]
def cert373xNeg : List Nat := [8,32,9,33,24,48,1,64,9,72,17,80,33,96,72,96,16,128,17,129,24,136,32,128,64,128]
def cert373xMask : Nat := fullMask 26
def cert373xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc3fcc,0xc154c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x30c33f,0x304315),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f0c30,0x150c30),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xc0f03f,0x40b02a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x300ffc0,0x100ea80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert373xSteps : List (Nat × Nat × Nat) := [(3,2,5)]
def cert373xW : BT Decor := buildWiresBT 3 cert373xBase cert373xSteps
def cert373xAutoList : List (List (Nat × Nat)) := [[]]
def cert373xAutos : BT (List (Nat × Nat)) := btOfList 1 cert373xAutoList
lemma cert373xPairs : goodPairs cert373xG cert373xPos cert373xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert373xBaseOk : ∀ x ∈ cert373xBase, faithful cert373xPos cert373xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert373xWOk : btAll (fun x => faithful cert373xPos cert373xNeg x ∧ x.1 < 2^256) cert373xW := buildWiresBT_faithful cert373xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert373xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert373xG = cert373xG) cert373xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert373xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 65 0,4),some (subcubeFast 64 1,4),some (subcubeFast 40 0,4),some (subcubeFast 32 8,4),some (subcubeFast 24 0,4)]
def cert373xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert373xSliceList
lemma cert373xSlice0 : Slice cert373xR cert373xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert270xR) (qGoal := cert270xG) (by decide +kernel) cert270xBound
lemma cert373xSlice1 : Slice cert373xR cert373xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert270xR) (qGoal := cert270xG) (by decide +kernel) cert270xBound
lemma cert373xSlice2 : Slice cert373xR cert373xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert361xR) (qGoal := cert361xG) (by decide +kernel) cert361xBound
lemma cert373xSlice3 : Slice cert373xR cert373xG (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert361xR) (qGoal := cert361xG) (by decide +kernel) cert361xBound
lemma cert373xSlice4 : Slice cert373xR cert373xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert364xR) (qGoal := cert364xG) (by decide +kernel) cert364xBound
lemma cert373xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert373xR cert373xG p.1 p.2) cert373xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert373xR cert373xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert373xSlice0) (forall_cons (fun _ h => by cases h; exact cert373xSlice1) (forall_cons (fun _ h => by cases h; exact cert373xSlice2) (forall_cons (fun _ h => by cases h; exact cert373xSlice3) (forall_cons (fun _ h => by cases h; exact cert373xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert373xEmpty : BT (List (List Nat)) := BT.empty
lemma cert373xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert373xG (5 - 1) xs.toFinset) cert373xEmpty := trivial
def cert373xBlock5_0Specs : List PoolSpec := []
def cert373xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert373xW cert373xR cert373xSlices cert373xBlock5_0Specs
def cert373xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert373xBlock5_0Ok : checkNodesBT cert373xW cert373xG cert373xMask cert373xBlock5_0Pools cert373xAutos cert373xEmpty 5 cert373xBlock5_0 = true := by decide +kernel
lemma cert373xBlock5_0Mem : ∀ ns ∈ cert373xBlock5_0, Impossible cert373xG 5 (nodeValsBT cert373xW ns).toFinset := checkNodesBT_mem (by decide) cert373xPairs cert373xWOk (buildPoolsBT_sound cert373xSlicesOk) cert373xAutosOk cert373xEmptyOk cert373xBlock5_0Ok
def cert373xNodes5 : List NodeSpec := cert373xBlock5_0
def cert373xBucket5 : BT (List (List Nat)) := buildBucketsBT cert373xW cert373xNodes5
lemma cert373xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert373xG 5 xs.toFinset) cert373xBucket5 := buildBucketsBT_of_mem cert373xBlock5_0Mem
def cert373xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert373xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert373xW cert373xR cert373xSlices cert373xBlock6_0Specs
def cert373xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert373xBlock6_0Ok : checkNodesBT cert373xW cert373xG cert373xMask cert373xBlock6_0Pools cert373xAutos cert373xBucket5 6 cert373xBlock6_0 = true := by decide +kernel
lemma cert373xBlock6_0Mem : ∀ ns ∈ cert373xBlock6_0, Impossible cert373xG 6 (nodeValsBT cert373xW ns).toFinset := checkNodesBT_mem (by decide) cert373xPairs cert373xWOk (buildPoolsBT_sound cert373xSlicesOk) cert373xAutosOk cert373xBucket5Ok cert373xBlock6_0Ok
def cert373xNodes6 : List NodeSpec := cert373xBlock6_0
def cert373xBucket6 : BT (List (List Nat)) := buildBucketsBT cert373xW cert373xNodes6
lemma cert373xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert373xG 6 xs.toFinset) cert373xBucket6 := buildBucketsBT_of_mem cert373xBlock6_0Mem
lemma cert373xBound : Lower cert373xR cert373xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 3,32,40),(VAR 4,128,144),(VAR 5,8,40),(VAR 6,1,65),(VAR 7,16,144)]) (by decide +kernel) cert373xBucket6Ok (by decide +kernel)
def cert354xR : List Nat := varsOf 253
def cert354xG : Nat := 0xfffffffffffffffffffffffffffff000fffaffaafafafaaafff0ff00f0f0f000
def cert354xPos : List Nat := [12,12,12,12,12,12,13,13,20,20,20,20,20,20,21,21,28,40,40,40,40,41,44,52,52,53,53,56,56,57,57,65,65,69,69,73,73,76,76,81,81,84,84,97,97,104,116,116,120,120,140,140,140,140,141,141,144,144,144,144,145,148,152,152,153,153,160,160,160,160,164,164,165,165,168,176,192,192,196,200,208,224]
def cert354xNeg : List Nat := [4,8,24,36,132,136,5,9,4,16,24,36,48,132,5,17,24,8,32,48,136,9,36,36,48,37,49,24,48,25,49,1,64,5,68,9,72,68,72,17,80,68,80,33,96,72,100,112,88,112,4,8,132,136,133,137,0,16,128,136,17,132,24,136,25,137,0,32,128,132,36,132,37,133,136,48,64,128,68,72,80,96]
def cert354xMask : Nat := fullMask 82
def cert354xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x30310c0199fe620c0c0,0x30310c0088ae620c0c0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x43c020fcc66607c1ffff,0x43e02054422602c06959),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8403c0ff2078787f00ff,0x8403c8a92058283304a6),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x10803ff03c7807f81ff00,0x10801520385807d099604),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x20ffc0003f8007ffe0000,0x209480002d80057cc1808),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f0000003ffff80000000,0x3d0000003f77500000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fffffffc000000000000,0x26b2acf0000000102030)]
def cert354xSteps : List (Nat × Nat × Nat) := [(1,1,2),(1,1,3),(1,1,4),(3,2,9),(3,4,6),(0,2,9),(2,9,6),(1,1,6),(3,3,14),(3,4,14),(3,1,6),(1,17,2),(1,17,4),(1,2,3),(3,1,20),(3,3,6),(0,1,20),(2,20,6),(1,2,4),(1,2,6),(3,3,26),(3,4,26),(3,2,6),(1,29,1),(1,29,3),(1,3,4),(1,3,6),(1,4,6),(1,32,6),(2,32,6),(3,4,33),(1,22,4),(3,3,34),(1,11,3)]
def cert354xW : BT Decor := buildWiresBT 6 cert354xBase cert354xSteps
def cert354xAutoList : List (List (Nat × Nat)) := [[]]
def cert354xAutos : BT (List (Nat × Nat)) := btOfList 1 cert354xAutoList
lemma cert354xPairs : goodPairs cert354xG cert354xPos cert354xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert354xBaseOk : ∀ x ∈ cert354xBase, faithful cert354xPos cert354xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert354xWOk : btAll (fun x => faithful cert354xPos cert354xNeg x ∧ x.1 < 2^256) cert354xW := buildWiresBT_faithful cert354xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert354xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert354xG = cert354xG) cert354xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert354xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 1,5),some (subcubeFast 128 64,5),some (subcubeFast 65 0,7),some (subcubeFast 64 1,7),some (subcubeFast 40 0,5),some (subcubeFast 32 8,5),some (subcubeFast 20 0,5),some (subcubeFast 16 4,5),some (subcubeFast 12 0,5),some (subcubeFast 8 4,5),some (subcubeFast 4 8,5),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7)]
def cert354xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert354xSliceList
lemma cert354xSlice0 : Slice cert354xR cert354xG (subcubeFast 128 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert355xR) (qGoal := cert355xG) (by decide +kernel) cert355xBound
lemma cert354xSlice1 : Slice cert354xR cert354xG (subcubeFast 128 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert356xR) (qGoal := cert356xG) (by decide +kernel) cert356xBound
lemma cert354xSlice2 : Slice cert354xR cert354xG (subcubeFast 65 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert357xR) (qGoal := cert357xG) (by decide +kernel) cert357xBound
lemma cert354xSlice3 : Slice cert354xR cert354xG (subcubeFast 64 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert357xR) (qGoal := cert357xG) (by decide +kernel) cert357xBound
lemma cert354xSlice4 : Slice cert354xR cert354xG (subcubeFast 40 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert360xR) (qGoal := cert360xG) (by decide +kernel) cert360xBound
lemma cert354xSlice5 : Slice cert354xR cert354xG (subcubeFast 32 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert362xR) (qGoal := cert362xG) (by decide +kernel) cert362xBound
lemma cert354xSlice6 : Slice cert354xR cert354xG (subcubeFast 20 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert363xR) (qGoal := cert363xG) (by decide +kernel) cert363xBound
lemma cert354xSlice7 : Slice cert354xR cert354xG (subcubeFast 16 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert365xR) (qGoal := cert365xG) (by decide +kernel) cert365xBound
lemma cert354xSlice8 : Slice cert354xR cert354xG (subcubeFast 12 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert366xR) (qGoal := cert366xG) (by decide +kernel) cert366xBound
lemma cert354xSlice9 : Slice cert354xR cert354xG (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert367xR) (qGoal := cert367xG) (by decide +kernel) cert367xBound
lemma cert354xSlice10 : Slice cert354xR cert354xG (subcubeFast 4 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert368xR) (qGoal := cert368xG) (by decide +kernel) cert368xBound
lemma cert354xSlice11 : Slice cert354xR cert354xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert369xR) (qGoal := cert369xG) (by decide +kernel) cert369xBound
lemma cert354xSlice12 : Slice cert354xR cert354xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert371xR) (qGoal := cert371xG) (by decide +kernel) cert371xBound
lemma cert354xSlice13 : Slice cert354xR cert354xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert372xR) (qGoal := cert372xG) (by decide +kernel) cert372xBound
lemma cert354xSlice14 : Slice cert354xR cert354xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert373xR) (qGoal := cert373xG) (by decide +kernel) cert373xBound
lemma cert354xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert354xR cert354xG p.1 p.2) cert354xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert354xR cert354xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert354xSlice0) (forall_cons (fun _ h => by cases h; exact cert354xSlice1) (forall_cons (fun _ h => by cases h; exact cert354xSlice2) (forall_cons (fun _ h => by cases h; exact cert354xSlice3) (forall_cons (fun _ h => by cases h; exact cert354xSlice4) (forall_cons (fun _ h => by cases h; exact cert354xSlice5) (forall_cons (fun _ h => by cases h; exact cert354xSlice6) (forall_cons (fun _ h => by cases h; exact cert354xSlice7) (forall_cons (fun _ h => by cases h; exact cert354xSlice8) (forall_cons (fun _ h => by cases h; exact cert354xSlice9) (forall_cons (fun _ h => by cases h; exact cert354xSlice10) (forall_cons (fun _ h => by cases h; exact cert354xSlice11) (forall_cons (fun _ h => by cases h; exact cert354xSlice12) (forall_cons (fun _ h => by cases h; exact cert354xSlice13) (forall_cons (fun _ h => by cases h; exact cert354xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert354xEmpty : BT (List (List Nat)) := BT.empty
lemma cert354xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert354xG (6 - 1) xs.toFinset) cert354xEmpty := trivial
def cert354xBlock6_0Specs : List PoolSpec := []
def cert354xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert354xW cert354xR cert354xSlices cert354xBlock6_0Specs
def cert354xBlock6_0 : List NodeSpec := [([11,0,1,12,3,5,6],[],[]),([22,0,23,2,4,5,6],[],[])]
lemma cert354xBlock6_0Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock6_0Pools cert354xAutos cert354xEmpty 6 cert354xBlock6_0 = true := by decide +kernel
lemma cert354xBlock6_0Mem : ∀ ns ∈ cert354xBlock6_0, Impossible cert354xG 6 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xEmptyOk cert354xBlock6_0Ok
def cert354xNodes6 : List NodeSpec := cert354xBlock6_0
def cert354xBucket6 : BT (List (List Nat)) := buildBucketsBT cert354xW cert354xNodes6
lemma cert354xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert354xG 6 xs.toFinset) cert354xBucket6 := buildBucketsBT_of_mem cert354xBlock6_0Mem
def cert354xBlock7_0Specs : List PoolSpec := [(8,[]),(6,[]),(3,[(1,3,4),(2,32,6)])]
def cert354xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert354xW cert354xR cert354xSlices cert354xBlock7_0Specs
def cert354xBlock7_0 : List NodeSpec := [([24,0,1,2,3,4,5,6],[0],[]),([13,0,1,2,3,4,5,6],[1],[]),([36,0,1,2,3,4,5,6],[2],[])]
lemma cert354xBlock7_0Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock7_0Pools cert354xAutos cert354xBucket6 7 cert354xBlock7_0 = true := by decide +kernel
lemma cert354xBlock7_0Mem : ∀ ns ∈ cert354xBlock7_0, Impossible cert354xG 7 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket6Ok cert354xBlock7_0Ok
def cert354xBlock7_1Specs : List PoolSpec := [(6,[]),(2,[(1,2,6),(3,4,26)]),(3,[(1,2,6),(3,4,26)])]
def cert354xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert354xW cert354xR cert354xSlices cert354xBlock7_1Specs
def cert354xBlock7_1 : List NodeSpec := [([11,0,1,2,3,9,5,6],[0],[0]),([16,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,5,6],[1,2],[])]
lemma cert354xBlock7_1Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock7_1Pools cert354xAutos cert354xBucket6 7 cert354xBlock7_1 = true := by decide +kernel
lemma cert354xBlock7_1Mem : ∀ ns ∈ cert354xBlock7_1, Impossible cert354xG 7 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket6Ok cert354xBlock7_1Ok
def cert354xBlock7_2Specs : List PoolSpec := [(8,[]),(2,[(1,1,6),(3,3,14)]),(3,[(1,1,6),(3,3,14)])]
def cert354xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert354xW cert354xR cert354xSlices cert354xBlock7_2Specs
def cert354xBlock7_2 : List NodeSpec := [([37,0,1,2,3,4,5,6],[],[]),([22,0,1,2,20,4,5,6],[0],[0]),([15,0,1,2,4,5,6],[1,2],[])]
lemma cert354xBlock7_2Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock7_2Pools cert354xAutos cert354xBucket6 7 cert354xBlock7_2 = true := by decide +kernel
lemma cert354xBlock7_2Mem : ∀ ns ∈ cert354xBlock7_2, Impossible cert354xG 7 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket6Ok cert354xBlock7_2Ok
def cert354xBlock7_3Specs : List PoolSpec := [(2,[(1,1,4),(3,2,9)]),(3,[(1,1,4),(3,2,9)])]
def cert354xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert354xW cert354xR cert354xSlices cert354xBlock7_3Specs
def cert354xBlock7_3 : List NodeSpec := [([27,0,1,2,3,4,5,6],[],[]),([39,0,1,2,3,4,5,6],[],[]),([10,0,1,3,4,5,6],[0,1],[])]
lemma cert354xBlock7_3Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock7_3Pools cert354xAutos cert354xBucket6 7 cert354xBlock7_3 = true := by decide +kernel
lemma cert354xBlock7_3Mem : ∀ ns ∈ cert354xBlock7_3, Impossible cert354xG 7 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket6Ok cert354xBlock7_3Ok
def cert354xBlock7_4Specs : List PoolSpec := [(2,[(1,2,3),(3,1,20)]),(3,[(1,2,3),(3,1,20)])]
def cert354xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert354xW cert354xR cert354xSlices cert354xBlock7_4Specs
def cert354xBlock7_4 : List NodeSpec := [([21,0,2,3,4,5,6],[0,1],[]),([0,1,2,3,40,4,5,6],[],[]),([0,1,2,3,31,4,5,6],[],[])]
lemma cert354xBlock7_4Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock7_4Pools cert354xAutos cert354xBucket6 7 cert354xBlock7_4 = true := by decide +kernel
lemma cert354xBlock7_4Mem : ∀ ns ∈ cert354xBlock7_4, Impossible cert354xG 7 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket6Ok cert354xBlock7_4Ok
def cert354xBlock7_5Specs : List PoolSpec := []
def cert354xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert354xW cert354xR cert354xSlices cert354xBlock7_5Specs
def cert354xBlock7_5 : List NodeSpec := [([0,1,2,3,4,38,5,6],[],[]),([0,1,2,3,4,19,5,6],[],[]),([0,1,2,3,4,5,6,35],[],[])]
lemma cert354xBlock7_5Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock7_5Pools cert354xAutos cert354xBucket6 7 cert354xBlock7_5 = true := by decide +kernel
lemma cert354xBlock7_5Mem : ∀ ns ∈ cert354xBlock7_5, Impossible cert354xG 7 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket6Ok cert354xBlock7_5Ok
def cert354xBlock7_6Specs : List PoolSpec := [(0,[]),(1,[])]
def cert354xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert354xW cert354xR cert354xSlices cert354xBlock7_6Specs
def cert354xBlock7_6 : List NodeSpec := [([0,1,2,3,32,5,6,34],[0],[]),([0,1,2,4,32,5,6,33],[0],[]),([0,1,18,3,4,5,6],[1],[])]
lemma cert354xBlock7_6Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock7_6Pools cert354xAutos cert354xBucket6 7 cert354xBlock7_6 = true := by decide +kernel
lemma cert354xBlock7_6Mem : ∀ ns ∈ cert354xBlock7_6, Impossible cert354xG 7 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket6Ok cert354xBlock7_6Ok
def cert354xBlock7_7Specs : List PoolSpec := [(1,[])]
def cert354xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert354xW cert354xR cert354xSlices cert354xBlock7_7Specs
def cert354xBlock7_7 : List NodeSpec := [([0,30,2,3,4,5,6],[0],[])]
lemma cert354xBlock7_7Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock7_7Pools cert354xAutos cert354xBucket6 7 cert354xBlock7_7 = true := by decide +kernel
lemma cert354xBlock7_7Mem : ∀ ns ∈ cert354xBlock7_7, Impossible cert354xG 7 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket6Ok cert354xBlock7_7Ok
def cert354xNodes7 : List NodeSpec := cert354xBlock7_0 ++ cert354xBlock7_1 ++ cert354xBlock7_2 ++ cert354xBlock7_3 ++ cert354xBlock7_4 ++ cert354xBlock7_5 ++ cert354xBlock7_6 ++ cert354xBlock7_7
def cert354xBucket7 : BT (List (List Nat)) := buildBucketsBT cert354xW cert354xNodes7
lemma cert354xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert354xG 7 xs.toFinset) cert354xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert354xBlock7_0Mem cert354xBlock7_1Mem) cert354xBlock7_2Mem) cert354xBlock7_3Mem) cert354xBlock7_4Mem) cert354xBlock7_5Mem) cert354xBlock7_6Mem) cert354xBlock7_7Mem)
def cert354xBlock8_0Specs : List PoolSpec := [(5,[]),(9,[]),(6,[]),(7,[]),(11,[]),(14,[]),(12,[]),(1,[]),(3,[]),(10,[]),(4,[]),(2,[(3,2,6)]),(2,[(3,3,6)]),(14,[(3,3,6)]),(2,[(3,4,6)]),(13,[(3,4,6)])]
def cert354xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert354xW cert354xR cert354xSlices cert354xBlock8_0Specs
def cert354xBlock8_0 : List NodeSpec := [([11,0,1,2,3,4,5,6],[0,1,2,4,7,8,14,15],[0]),([22,0,1,2,3,4,5,6],[3,6,7,8,9,10,12,13],[0]),([29,0,1,2,3,4,5,6],[0,2,5,7,8,9,11],[0])]
lemma cert354xBlock8_0Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock8_0Pools cert354xAutos cert354xBucket7 8 cert354xBlock8_0 = true := by decide +kernel
lemma cert354xBlock8_0Mem : ∀ ns ∈ cert354xBlock8_0, Impossible cert354xG 8 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket7Ok cert354xBlock8_0Ok
def cert354xBlock8_1Specs : List PoolSpec := [(5,[]),(8,[]),(2,[(1,1,2)]),(3,[(1,1,2)]),(9,[]),(6,[]),(2,[(1,1,3)]),(3,[(1,1,3)]),(7,[]),(13,[]),(1,[]),(2,[(3,1,6)]),(3,[])]
def cert354xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert354xW cert354xR cert354xSlices cert354xBlock8_1Specs
def cert354xBlock8_1 : List NodeSpec := [([17,0,1,2,3,4,5,6],[0,4,8,9,10,11,12],[0]),([0,1,2,7,3,4,5,6],[0,1,2,3],[]),([0,1,2,3,8,4,5,6],[4,5,6,7],[])]
lemma cert354xBlock8_1Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock8_1Pools cert354xAutos cert354xBucket7 8 cert354xBlock8_1 = true := by decide +kernel
lemma cert354xBlock8_1Mem : ∀ ns ∈ cert354xBlock8_1, Impossible cert354xG 8 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket7Ok cert354xBlock8_1Ok
def cert354xBlock8_2Specs : List PoolSpec := [(5,[]),(9,[]),(2,[(1,1,4)]),(7,[]),(11,[]),(0,[]),(13,[]),(14,[]),(3,[(1,1,4)]),(12,[]),(2,[(1,2,3)]),(10,[]),(3,[(1,2,3)]),(4,[]),(2,[(1,2,4)]),(3,[(1,2,4)])]
def cert354xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert354xW cert354xR cert354xSlices cert354xBlock8_2Specs
def cert354xBlock8_2 : List NodeSpec := [([0,1,2,3,20,4,5,6],[0,5,6,7,9,10,11,12],[0]),([0,1,2,3,4,9,5,6],[1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,25,5,6],[11,13,14,15],[])]
lemma cert354xBlock8_2Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock8_2Pools cert354xAutos cert354xBucket7 8 cert354xBlock8_2 = true := by decide +kernel
lemma cert354xBlock8_2Mem : ∀ ns ∈ cert354xBlock8_2, Impossible cert354xG 8 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket7Ok cert354xBlock8_2Ok
def cert354xBlock8_3Specs : List PoolSpec := [(5,[]),(8,[]),(9,[]),(6,[]),(7,[]),(11,[]),(0,[]),(13,[]),(14,[]),(2,[(1,1,6)]),(12,[]),(3,[(1,1,6)]),(10,[]),(2,[(1,2,6)]),(3,[(1,2,6)]),(2,[(1,3,4)]),(3,[(1,3,4)]),(13,[(1,3,4)]),(14,[(1,3,4)])]
def cert354xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert354xW cert354xR cert354xSlices cert354xBlock8_3Specs
def cert354xBlock8_3 : List NodeSpec := [([0,1,2,3,4,32,5,6],[0,1,4,5,6,10,15,16,17,18],[0]),([0,1,2,3,4,5,6,14],[0,2,4,8,9,10,11],[0]),([0,1,2,3,4,5,6,26],[0,3,5,7,12,13,14],[0])]
lemma cert354xBlock8_3Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock8_3Pools cert354xAutos cert354xBucket7 8 cert354xBlock8_3 = true := by decide +kernel
lemma cert354xBlock8_3Mem : ∀ ns ∈ cert354xBlock8_3, Impossible cert354xG 8 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket7Ok cert354xBlock8_3Ok
def cert354xBlock8_4Specs : List PoolSpec := [(5,[]),(9,[]),(6,[]),(7,[]),(11,[]),(0,[]),(12,[]),(10,[]),(4,[]),(2,[(1,3,6)]),(3,[(1,3,6)]),(2,[(1,4,6)]),(3,[(1,4,6)])]
def cert354xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert354xW cert354xR cert354xSlices cert354xBlock8_4Specs
def cert354xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,33],[3,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,34],[0,1,2,4,5,11,12],[0])]
lemma cert354xBlock8_4Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock8_4Pools cert354xAutos cert354xBucket7 8 cert354xBlock8_4 = true := by decide +kernel
lemma cert354xBlock8_4Mem : ∀ ns ∈ cert354xBlock8_4, Impossible cert354xG 8 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket7Ok cert354xBlock8_4Ok
def cert354xNodes8 : List NodeSpec := cert354xBlock8_0 ++ cert354xBlock8_1 ++ cert354xBlock8_2 ++ cert354xBlock8_3 ++ cert354xBlock8_4
def cert354xBucket8 : BT (List (List Nat)) := buildBucketsBT cert354xW cert354xNodes8
lemma cert354xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert354xG 8 xs.toFinset) cert354xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert354xBlock8_0Mem cert354xBlock8_1Mem) cert354xBlock8_2Mem) cert354xBlock8_3Mem) cert354xBlock8_4Mem)
def cert354xBlock9_0Specs : List PoolSpec := [(11,[]),(13,[]),(14,[]),(12,[]),(3,[]),(2,[])]
def cert354xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert354xW cert354xR cert354xSlices cert354xBlock9_0Specs
def cert354xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert354xBlock9_0Ok : checkNodesBT cert354xW cert354xG cert354xMask cert354xBlock9_0Pools cert354xAutos cert354xBucket8 9 cert354xBlock9_0 = true := by decide +kernel
lemma cert354xBlock9_0Mem : ∀ ns ∈ cert354xBlock9_0, Impossible cert354xG 9 (nodeValsBT cert354xW ns).toFinset := checkNodesBT_mem (by decide) cert354xPairs cert354xWOk (buildPoolsBT_sound cert354xSlicesOk) cert354xAutosOk cert354xBucket8Ok cert354xBlock9_0Ok
def cert354xNodes9 : List NodeSpec := cert354xBlock9_0
def cert354xBucket9 : BT (List (List Nat)) := buildBucketsBT cert354xW cert354xNodes9
lemma cert354xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert354xG 9 xs.toFinset) cert354xBucket9 := buildBucketsBT_of_mem cert354xBlock9_0Mem
lemma cert354xBound : Lower cert354xR cert354xG 10 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40),(VAR 6,1,65),(VAR 7,16,144)]) (by decide +kernel) cert354xBucket9Ok (by decide +kernel)
def cert353xR := varsOf 255
def cert353xG : Nat := 0xfffffffffffffffffffffffffffff000fffeffeefefefeeefff0ff00f0f0f000
lemma cert353xBound : Lower cert353xR cert353xG 11 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,64,66)]) (by decide +kernel) cert354xBound
namespace Graph21
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[8,7]⟩,⟨.and,[6,9]⟩,⟨.or,[3,4]⟩,⟨.and,[2,11]⟩,⟨.or,[3,7]⟩,⟨.and,[5,13]⟩,⟨.and,[4,7]⟩,⟨.or,[10,12]⟩,⟨.or,[16,14]⟩,⟨.or,[17,15]⟩],18⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert353xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert353xG ≠ 0 := by decide
  have hlt : cert353xG < 2^256 := by decide
  have hbit : cert353xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert353xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert353xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph21
end Frontier
