import Graph21
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert376xR : List Nat := varsOf 85
def cert376xG : Nat := 0xffffaaaaffffaaaaf0f00000f0f00000ffffaaaaffffaaaaf0f00000f0f00000
def cert376xPos : List Nat := [20,20,21,21,65,69,80,80]
def cert376xNeg : List Nat := [4,16,5,17,1,5,16,64]
def cert376xMask : Nat := fullMask 8
def cert376xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3c,0x3c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def cert376xSteps : List (Nat × Nat × Nat) := []
def cert376xW : BT Decor := buildWiresBT 2 cert376xBase cert376xSteps
def cert376xAutoList : List (List (Nat × Nat)) := [[]]
def cert376xAutos : BT (List (Nat × Nat)) := btOfList 1 cert376xAutoList
lemma cert376xPairs : goodPairs cert376xG cert376xPos cert376xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert376xBaseOk : ∀ x ∈ cert376xBase, faithful cert376xPos cert376xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert376xWOk : btAll (fun x => faithful cert376xPos cert376xNeg x ∧ x.1 < 2^256) cert376xW := buildWiresBT_faithful cert376xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert376xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert376xG = cert376xG) cert376xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert376xSliceList : List (Option (Nat × Nat)) := []
def cert376xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert376xSliceList
lemma cert376xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert376xR cert376xG p.1 p.2) cert376xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert376xR cert376xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert376xEmpty : BT (List (List Nat)) := BT.empty
lemma cert376xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert376xG (3 - 1) xs.toFinset) cert376xEmpty := trivial
def cert376xBlock3_0Specs : List PoolSpec := []
def cert376xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert376xW cert376xR cert376xSlices cert376xBlock3_0Specs
def cert376xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert376xBlock3_0Ok : checkNodesBT cert376xW cert376xG cert376xMask cert376xBlock3_0Pools cert376xAutos cert376xEmpty 3 cert376xBlock3_0 = true := by decide +kernel
lemma cert376xBlock3_0Mem : ∀ ns ∈ cert376xBlock3_0, Impossible cert376xG 3 (nodeValsBT cert376xW ns).toFinset := checkNodesBT_mem (by decide) cert376xPairs cert376xWOk (buildPoolsBT_sound cert376xSlicesOk) cert376xAutosOk cert376xEmptyOk cert376xBlock3_0Ok
def cert376xNodes3 : List NodeSpec := cert376xBlock3_0
def cert376xBucket3 : BT (List (List Nat)) := buildBucketsBT cert376xW cert376xNodes3
lemma cert376xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert376xG 3 xs.toFinset) cert376xBucket3 := buildBucketsBT_of_mem cert376xBlock3_0Mem
lemma cert376xBound : Lower cert376xR cert376xG 4 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,16,20),(VAR 4,4,20),(VAR 6,1,65)]) (by decide +kernel) cert376xBucket3Ok (by decide +kernel)
def cert375xR : List Nat := varsOf 125
def cert375xG : Nat := 0xffffffaafffffaaafff0ff00f0f0f000ffffffaafffffaaafff0ff00f0f0f000
def cert375xPos : List Nat := [12,12,13,13,20,20,21,40,40,41,52,52,56,56,65,65,69,69,73,73,76,76,80,80,88,97,97,104]
def cert375xNeg : List Nat := [4,8,5,9,4,16,5,8,32,9,36,48,24,48,1,64,5,68,9,72,68,72,16,64,72,33,96,72]
def cert375xMask : Nat := fullMask 28
def cert375xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x60fc24c,0x205424c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x330c7f,0x130455),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x93c338f,0x92c128a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1c03c70,0x403820),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xe003f80,0x6002d00),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfffc000,0xdba8000)]
def cert375xSteps : List (Nat × Nat × Nat) := []
def cert375xW : BT Decor := buildWiresBT 3 cert375xBase cert375xSteps
def cert375xAutoList : List (List (Nat × Nat)) := [[]]
def cert375xAutos : BT (List (Nat × Nat)) := btOfList 1 cert375xAutoList
lemma cert375xPairs : goodPairs cert375xG cert375xPos cert375xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert375xBaseOk : ∀ x ∈ cert375xBase, faithful cert375xPos cert375xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert375xWOk : btAll (fun x => faithful cert375xPos cert375xNeg x ∧ x.1 < 2^256) cert375xW := buildWiresBT_faithful cert375xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert375xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert375xG = cert375xG) cert375xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert375xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 1,4),some (subcubeFast 33 0,4),some (subcubeFast 8 32,4)]
def cert375xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert375xSliceList
lemma cert375xSlice0 : Slice cert375xR cert375xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert27xR) (qGoal := cert27xG) (by decide +kernel) cert27xBound
lemma cert375xSlice1 : Slice cert375xR cert375xG (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert29xR) (qGoal := cert29xG) (by decide +kernel) cert29xBound
lemma cert375xSlice2 : Slice cert375xR cert375xG (subcubeFast 8 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert376xR) (qGoal := cert376xG) (by decide +kernel) cert376xBound
lemma cert375xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert375xR cert375xG p.1 p.2) cert375xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert375xR cert375xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert375xSlice0) (forall_cons (fun _ h => by cases h; exact cert375xSlice1) (forall_cons (fun _ h => by cases h; exact cert375xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert375xEmpty : BT (List (List Nat)) := BT.empty
lemma cert375xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert375xG (6 - 1) xs.toFinset) cert375xEmpty := trivial
def cert375xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert375xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert375xW cert375xR cert375xSlices cert375xBlock6_0Specs
def cert375xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert375xBlock6_0Ok : checkNodesBT cert375xW cert375xG cert375xMask cert375xBlock6_0Pools cert375xAutos cert375xEmpty 6 cert375xBlock6_0 = true := by decide +kernel
lemma cert375xBlock6_0Mem : ∀ ns ∈ cert375xBlock6_0, Impossible cert375xG 6 (nodeValsBT cert375xW ns).toFinset := checkNodesBT_mem (by decide) cert375xPairs cert375xWOk (buildPoolsBT_sound cert375xSlicesOk) cert375xAutosOk cert375xEmptyOk cert375xBlock6_0Ok
def cert375xNodes6 : List NodeSpec := cert375xBlock6_0
def cert375xBucket6 : BT (List (List Nat)) := buildBucketsBT cert375xW cert375xNodes6
lemma cert375xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert375xG 6 xs.toFinset) cert375xBucket6 := buildBucketsBT_of_mem cert375xBlock6_0Mem
lemma cert375xBound : Lower cert375xR cert375xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40),(VAR 6,1,65)]) (by decide +kernel) cert375xBucket6Ok (by decide +kernel)
def cert378xR : List Nat := varsOf 195
def cert378xG : Nat := 0xffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaa0000000000000000
def cert378xPos : List Nat := [65,65,67,67,130,131,192,192]
def cert378xNeg : List Nat := [1,64,3,66,2,3,64,128]
def cert378xMask : Nat := fullMask 8
def cert378xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert378xSteps : List (Nat × Nat × Nat) := []
def cert378xW : BT Decor := buildWiresBT 2 cert378xBase cert378xSteps
def cert378xAutoList : List (List (Nat × Nat)) := [[]]
def cert378xAutos : BT (List (Nat × Nat)) := btOfList 1 cert378xAutoList
lemma cert378xPairs : goodPairs cert378xG cert378xPos cert378xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert378xBaseOk : ∀ x ∈ cert378xBase, faithful cert378xPos cert378xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert378xWOk : btAll (fun x => faithful cert378xPos cert378xNeg x ∧ x.1 < 2^256) cert378xW := buildWiresBT_faithful cert378xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert378xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert378xG = cert378xG) cert378xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert378xSliceList : List (Option (Nat × Nat)) := []
def cert378xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert378xSliceList
lemma cert378xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert378xR cert378xG p.1 p.2) cert378xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert378xR cert378xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert378xEmpty : BT (List (List Nat)) := BT.empty
lemma cert378xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert378xG (3 - 1) xs.toFinset) cert378xEmpty := trivial
def cert378xBlock3_0Specs : List PoolSpec := []
def cert378xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert378xW cert378xR cert378xSlices cert378xBlock3_0Specs
def cert378xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert378xBlock3_0Ok : checkNodesBT cert378xW cert378xG cert378xMask cert378xBlock3_0Pools cert378xAutos cert378xEmpty 3 cert378xBlock3_0 = true := by decide +kernel
lemma cert378xBlock3_0Mem : ∀ ns ∈ cert378xBlock3_0, Impossible cert378xG 3 (nodeValsBT cert378xW ns).toFinset := checkNodesBT_mem (by decide) cert378xPairs cert378xWOk (buildPoolsBT_sound cert378xSlicesOk) cert378xAutosOk cert378xEmptyOk cert378xBlock3_0Ok
def cert378xNodes3 : List NodeSpec := cert378xBlock3_0
def cert378xBucket3 : BT (List (List Nat)) := buildBucketsBT cert378xW cert378xNodes3
lemma cert378xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert378xG 3 xs.toFinset) cert378xBucket3 := buildBucketsBT_of_mem cert378xBlock3_0Mem
lemma cert378xBound : Lower cert378xR cert378xG 4 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 1,128,130),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert378xBucket3Ok (by decide +kernel)
def cert377xR := varsOf 207
def cert377xG : Nat := 0xfffffffffffffffffcccfcccfcccfcccfaaafaaafaaafaaaf000f000f000f000
lemma cert377xBound : Lower cert377xR cert377xG 6 := lift_of (z := 12) (o := 0) (essPairs := [(VAR 2,8,12),(VAR 3,4,12)]) (by decide +kernel) cert378xBound
def cert379xR : List Nat := varsOf 215
def cert379xG : Nat := 0xfffffffffffffffffcfcccccfcfcccccffffaaaaffffaaaaf0f00000f0f00000
def cert379xPos : List Nat := [20,20,21,21,22,22,65,65,67,67,69,69,80,80,130,130,131,131,134,134,146,146,148,148,192,192]
def cert379xNeg : List Nat := [4,16,5,17,6,18,1,64,3,66,5,68,16,64,2,128,3,129,6,132,18,144,132,144,64,128]
def cert379xMask : Nat := fullMask 26
def cert379xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x30fcc,0x3054c),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3fc330,0x154330),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcc0c3f,0x4c0c15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf0303f,0xb0102a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3003fc0,0x1002a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2ea8000)]
def cert379xSteps : List (Nat × Nat × Nat) := [(3,0,4)]
def cert379xW : BT Decor := buildWiresBT 3 cert379xBase cert379xSteps
def cert379xAutoList : List (List (Nat × Nat)) := [[]]
def cert379xAutos : BT (List (Nat × Nat)) := btOfList 1 cert379xAutoList
lemma cert379xPairs : goodPairs cert379xG cert379xPos cert379xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert379xBaseOk : ∀ x ∈ cert379xBase, faithful cert379xPos cert379xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert379xWOk : btAll (fun x => faithful cert379xPos cert379xNeg x ∧ x.1 < 2^256) cert379xW := buildWiresBT_faithful cert379xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert379xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert379xG = cert379xG) cert379xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert379xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 130 0,4),some (subcubeFast 128 2,4),some (subcubeFast 20 0,4),some (subcubeFast 16 4,4),some (subcubeFast 5 0,4)]
def cert379xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert379xSliceList
lemma cert379xSlice0 : Slice cert379xR cert379xG (subcubeFast 130 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert376xR) (qGoal := cert376xG) (by decide +kernel) cert376xBound
lemma cert379xSlice1 : Slice cert379xR cert379xG (subcubeFast 128 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert376xR) (qGoal := cert376xG) (by decide +kernel) cert376xBound
lemma cert379xSlice2 : Slice cert379xR cert379xG (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert378xR) (qGoal := cert378xG) (by decide +kernel) cert378xBound
lemma cert379xSlice3 : Slice cert379xR cert379xG (subcubeFast 16 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert378xR) (qGoal := cert378xG) (by decide +kernel) cert378xBound
lemma cert379xSlice4 : Slice cert379xR cert379xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert379xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert379xR cert379xG p.1 p.2) cert379xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert379xR cert379xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert379xSlice0) (forall_cons (fun _ h => by cases h; exact cert379xSlice1) (forall_cons (fun _ h => by cases h; exact cert379xSlice2) (forall_cons (fun _ h => by cases h; exact cert379xSlice3) (forall_cons (fun _ h => by cases h; exact cert379xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert379xEmpty : BT (List (List Nat)) := BT.empty
lemma cert379xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert379xG (5 - 1) xs.toFinset) cert379xEmpty := trivial
def cert379xBlock5_0Specs : List PoolSpec := []
def cert379xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert379xW cert379xR cert379xSlices cert379xBlock5_0Specs
def cert379xBlock5_0 : List NodeSpec := [([6,1,2,3,4,5],[],[])]
lemma cert379xBlock5_0Ok : checkNodesBT cert379xW cert379xG cert379xMask cert379xBlock5_0Pools cert379xAutos cert379xEmpty 5 cert379xBlock5_0 = true := by decide +kernel
lemma cert379xBlock5_0Mem : ∀ ns ∈ cert379xBlock5_0, Impossible cert379xG 5 (nodeValsBT cert379xW ns).toFinset := checkNodesBT_mem (by decide) cert379xPairs cert379xWOk (buildPoolsBT_sound cert379xSlicesOk) cert379xAutosOk cert379xEmptyOk cert379xBlock5_0Ok
def cert379xNodes5 : List NodeSpec := cert379xBlock5_0
def cert379xBucket5 : BT (List (List Nat)) := buildBucketsBT cert379xW cert379xNodes5
lemma cert379xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert379xG 5 xs.toFinset) cert379xBucket5 := buildBucketsBT_of_mem cert379xBlock5_0Mem
def cert379xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert379xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert379xW cert379xR cert379xSlices cert379xBlock6_0Specs
def cert379xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert379xBlock6_0Ok : checkNodesBT cert379xW cert379xG cert379xMask cert379xBlock6_0Pools cert379xAutos cert379xBucket5 6 cert379xBlock6_0 = true := by decide +kernel
lemma cert379xBlock6_0Mem : ∀ ns ∈ cert379xBlock6_0, Impossible cert379xG 6 (nodeValsBT cert379xW ns).toFinset := checkNodesBT_mem (by decide) cert379xPairs cert379xWOk (buildPoolsBT_sound cert379xSlicesOk) cert379xAutosOk cert379xBucket5Ok cert379xBlock6_0Ok
def cert379xNodes6 : List NodeSpec := cert379xBlock6_0
def cert379xBucket6 : BT (List (List Nat)) := buildBucketsBT cert379xW cert379xNodes6
lemma cert379xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert379xG 6 xs.toFinset) cert379xBucket6 := buildBucketsBT_of_mem cert379xBlock6_0Mem
lemma cert379xBound : Lower cert379xR cert379xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 1,128,130),(VAR 2,16,20),(VAR 4,4,20),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert379xBucket6Ok (by decide +kernel)
def cert380xR := varsOf 221
def cert380xG : Nat := 0xfffffffffffffffff0f0f000f0f0f000fffffaaafffffaaaf0f0f000f0f0f000
lemma cert380xBound : Lower cert380xR cert380xG 6 := lift_of (z := 136) (o := 0) (essPairs := [(VAR 3,4,12),(VAR 7,64,192)]) (by decide +kernel) cert376xBound
def cert381xR := varsOf 221
def cert381xG : Nat := 0xfffffffffffffffffffffffffffffffffffffaaafffffaaaf0f0f000f0f0f000
lemma cert381xBound : Lower cert381xR cert381xG 6 := lift_of (z := 136) (o := 0) (essPairs := [(VAR 3,4,12),(VAR 7,0,128)]) (by decide +kernel) cert376xBound
def cert382xR := varsOf 219
def cert382xG : Nat := 0xffffffffffffffffffffffccffffffccffffffaaffffffaaffffff00ffffff00
lemma cert382xBound : Lower cert382xR cert382xG 6 := lift_of (z := 24) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 4,0,16)]) (by decide +kernel) cert378xBound
def cert383xR := varsOf 215
def cert383xG : Nat := 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffafafffffafaf0f0f0f0f0f0f0f0
lemma cert383xBound : Lower cert383xR cert383xG 6 := lift_of (z := 20) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 4,64,80)]) (by decide +kernel) cert378xBound
def cert384xR : List Nat := varsOf 235
def cert384xG : Nat := 0xffffffffffffffffffffffffccccccccffaaffaaaaaaaaaaff00ff0000000000
def cert384xPos : List Nat := [40,40,41,41,42,42,65,65,67,67,73,73,97,97,104,104,130,130,131,131,138,138,160,160,192,192]
def cert384xNeg : List Nat := [8,32,9,33,10,34,1,64,3,66,9,72,33,96,72,96,2,128,3,129,10,136,32,128,64,128]
def cert384xMask : Nat := fullMask 26
def cert384xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc3fcc,0xc154c),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f0330,0x150330),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x30cc3f,0x304c15),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xc0f03f,0x40b02a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x300ffc0,0x100ea80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert384xSteps : List (Nat × Nat × Nat) := [(3,1,5)]
def cert384xW : BT Decor := buildWiresBT 3 cert384xBase cert384xSteps
def cert384xAutoList : List (List (Nat × Nat)) := [[]]
def cert384xAutos : BT (List (Nat × Nat)) := btOfList 1 cert384xAutoList
lemma cert384xPairs : goodPairs cert384xG cert384xPos cert384xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert384xBaseOk : ∀ x ∈ cert384xBase, faithful cert384xPos cert384xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert384xWOk : btAll (fun x => faithful cert384xPos cert384xNeg x ∧ x.1 < 2^256) cert384xW := buildWiresBT_faithful cert384xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert384xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert384xG = cert384xG) cert384xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert384xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 65 0,4),some (subcubeFast 64 1,4),some (subcubeFast 40 0,4),some (subcubeFast 32 8,4),some (subcubeFast 10 0,4)]
def cert384xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert384xSliceList
lemma cert384xSlice0 : Slice cert384xR cert384xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert384xSlice1 : Slice cert384xR cert384xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert384xSlice2 : Slice cert384xR cert384xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert378xR) (qGoal := cert378xG) (by decide +kernel) cert378xBound
lemma cert384xSlice3 : Slice cert384xR cert384xG (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert378xR) (qGoal := cert378xG) (by decide +kernel) cert378xBound
lemma cert384xSlice4 : Slice cert384xR cert384xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert364xR) (qGoal := cert364xG) (by decide +kernel) cert364xBound
lemma cert384xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert384xR cert384xG p.1 p.2) cert384xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert384xR cert384xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert384xSlice0) (forall_cons (fun _ h => by cases h; exact cert384xSlice1) (forall_cons (fun _ h => by cases h; exact cert384xSlice2) (forall_cons (fun _ h => by cases h; exact cert384xSlice3) (forall_cons (fun _ h => by cases h; exact cert384xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert384xEmpty : BT (List (List Nat)) := BT.empty
lemma cert384xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert384xG (5 - 1) xs.toFinset) cert384xEmpty := trivial
def cert384xBlock5_0Specs : List PoolSpec := []
def cert384xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert384xW cert384xR cert384xSlices cert384xBlock5_0Specs
def cert384xBlock5_0 : List NodeSpec := [([6,0,2,3,4,5],[],[])]
lemma cert384xBlock5_0Ok : checkNodesBT cert384xW cert384xG cert384xMask cert384xBlock5_0Pools cert384xAutos cert384xEmpty 5 cert384xBlock5_0 = true := by decide +kernel
lemma cert384xBlock5_0Mem : ∀ ns ∈ cert384xBlock5_0, Impossible cert384xG 5 (nodeValsBT cert384xW ns).toFinset := checkNodesBT_mem (by decide) cert384xPairs cert384xWOk (buildPoolsBT_sound cert384xSlicesOk) cert384xAutosOk cert384xEmptyOk cert384xBlock5_0Ok
def cert384xNodes5 : List NodeSpec := cert384xBlock5_0
def cert384xBucket5 : BT (List (List Nat)) := buildBucketsBT cert384xW cert384xNodes5
lemma cert384xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert384xG 5 xs.toFinset) cert384xBucket5 := buildBucketsBT_of_mem cert384xBlock5_0Mem
def cert384xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert384xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert384xW cert384xR cert384xSlices cert384xBlock6_0Specs
def cert384xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert384xBlock6_0Ok : checkNodesBT cert384xW cert384xG cert384xMask cert384xBlock6_0Pools cert384xAutos cert384xBucket5 6 cert384xBlock6_0 = true := by decide +kernel
lemma cert384xBlock6_0Mem : ∀ ns ∈ cert384xBlock6_0, Impossible cert384xG 6 (nodeValsBT cert384xW ns).toFinset := checkNodesBT_mem (by decide) cert384xPairs cert384xWOk (buildPoolsBT_sound cert384xSlicesOk) cert384xAutosOk cert384xBucket5Ok cert384xBlock6_0Ok
def cert384xNodes6 : List NodeSpec := cert384xBlock6_0
def cert384xBucket6 : BT (List (List Nat)) := buildBucketsBT cert384xW cert384xNodes6
lemma cert384xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert384xG 6 xs.toFinset) cert384xBucket6 := buildBucketsBT_of_mem cert384xBlock6_0Mem
lemma cert384xBound : Lower cert384xR cert384xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 1,128,130),(VAR 3,32,40),(VAR 5,8,40),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert384xBucket6Ok (by decide +kernel)
def cert385xR := varsOf 238
def cert385xG : Nat := 0xfffffffffffffffffffffffffcccfcccff00ff00f000f000ff00ff00f000f000
lemma cert385xBound : Lower cert385xR cert385xG 6 := lift_of (z := 68) (o := 0) (essPairs := [(VAR 2,8,12),(VAR 6,128,192)]) (by decide +kernel) cert33xBound
def cert386xR := varsOf 238
def cert386xG : Nat := 0xfffffffffffffffffffffffffcccfcccffffffffffffffffff00ff00f000f000
lemma cert386xBound : Lower cert386xR cert386xG 6 := lift_of (z := 68) (o := 0) (essPairs := [(VAR 2,8,12),(VAR 6,0,64)]) (by decide +kernel) cert33xBound
def cert387xR := varsOf 235
def cert387xG : Nat := 0xffffffffffffffffffffffffffccffccffaaffaaffaaffaaff00ff00ff00ff00
lemma cert387xBound : Lower cert387xR cert387xG 6 := lift_of (z := 40) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 5,128,160)]) (by decide +kernel) cert378xBound
def cert388xR := varsOf 231
def cert388xG : Nat := 0xfffffffffffffffffffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0
lemma cert388xBound : Lower cert388xR cert388xG 6 := lift_of (z := 36) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 5,0,32)]) (by decide +kernel) cert378xBound
def cert389xR := varsOf 243
def cert389xG : Nat := 0xffffffffffffffffffffffffccccccccffffaaaaffffaaaa0000000000000000
lemma cert389xBound : Lower cert389xR cert389xG 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,64,80),(VAR 5,128,160)]) (by decide +kernel) cert378xBound
def cert390xR : List Nat := varsOf 245
def cert390xG : Nat := 0xfffffffffffffffffffffffff0f00000ffffaaaaffffaaaaf0f00000f0f00000
def cert390xPos : List Nat := [20,20,21,21,52,52,65,65,69,69,80,80,97,97,148,148,160,160,161,161,164,164,176,176,192,192]
def cert390xNeg : List Nat := [4,16,5,17,36,48,1,64,5,68,16,64,33,96,132,144,32,128,33,129,36,132,48,144,64,128]
def cert390xMask : Nat := fullMask 26
def cert390xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc33cc,0xc114c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30c33f,0x304315),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc0cc3f,0xc0842a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xff3030,0x553030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3003fc0,0x1002a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2aac000)]
def cert390xSteps : List (Nat × Nat × Nat) := [(3,0,4)]
def cert390xW : BT Decor := buildWiresBT 3 cert390xBase cert390xSteps
def cert390xAutoList : List (List (Nat × Nat)) := [[]]
def cert390xAutos : BT (List (Nat × Nat)) := btOfList 1 cert390xAutoList
lemma cert390xPairs : goodPairs cert390xG cert390xPos cert390xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert390xBaseOk : ∀ x ∈ cert390xBase, faithful cert390xPos cert390xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert390xWOk : btAll (fun x => faithful cert390xPos cert390xNeg x ∧ x.1 < 2^256) cert390xW := buildWiresBT_faithful cert390xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert390xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert390xG = cert390xG) cert390xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert390xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 128 32,4),some (subcubeFast 33 0,4),some (subcubeFast 20 0,4),some (subcubeFast 16 4,4)]
def cert390xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert390xSliceList
lemma cert390xSlice0 : Slice cert390xR cert390xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert376xR) (qGoal := cert376xG) (by decide +kernel) cert376xBound
lemma cert390xSlice1 : Slice cert390xR cert390xG (subcubeFast 128 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert376xR) (qGoal := cert376xG) (by decide +kernel) cert376xBound
lemma cert390xSlice2 : Slice cert390xR cert390xG (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert43xR) (qGoal := cert43xG) (by decide +kernel) cert43xBound
lemma cert390xSlice3 : Slice cert390xR cert390xG (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert364xR) (qGoal := cert364xG) (by decide +kernel) cert364xBound
lemma cert390xSlice4 : Slice cert390xR cert390xG (subcubeFast 16 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert364xR) (qGoal := cert364xG) (by decide +kernel) cert364xBound
lemma cert390xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert390xR cert390xG p.1 p.2) cert390xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert390xR cert390xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert390xSlice0) (forall_cons (fun _ h => by cases h; exact cert390xSlice1) (forall_cons (fun _ h => by cases h; exact cert390xSlice2) (forall_cons (fun _ h => by cases h; exact cert390xSlice3) (forall_cons (fun _ h => by cases h; exact cert390xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert390xEmpty : BT (List (List Nat)) := BT.empty
lemma cert390xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert390xG (5 - 1) xs.toFinset) cert390xEmpty := trivial
def cert390xBlock5_0Specs : List PoolSpec := []
def cert390xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert390xW cert390xR cert390xSlices cert390xBlock5_0Specs
def cert390xBlock5_0 : List NodeSpec := [([6,1,2,3,4,5],[],[])]
lemma cert390xBlock5_0Ok : checkNodesBT cert390xW cert390xG cert390xMask cert390xBlock5_0Pools cert390xAutos cert390xEmpty 5 cert390xBlock5_0 = true := by decide +kernel
lemma cert390xBlock5_0Mem : ∀ ns ∈ cert390xBlock5_0, Impossible cert390xG 5 (nodeValsBT cert390xW ns).toFinset := checkNodesBT_mem (by decide) cert390xPairs cert390xWOk (buildPoolsBT_sound cert390xSlicesOk) cert390xAutosOk cert390xEmptyOk cert390xBlock5_0Ok
def cert390xNodes5 : List NodeSpec := cert390xBlock5_0
def cert390xBucket5 : BT (List (List Nat)) := buildBucketsBT cert390xW cert390xNodes5
lemma cert390xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert390xG 5 xs.toFinset) cert390xBucket5 := buildBucketsBT_of_mem cert390xBlock5_0Mem
def cert390xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert390xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert390xW cert390xR cert390xSlices cert390xBlock6_0Specs
def cert390xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert390xBlock6_0Ok : checkNodesBT cert390xW cert390xG cert390xMask cert390xBlock6_0Pools cert390xAutos cert390xBucket5 6 cert390xBlock6_0 = true := by decide +kernel
lemma cert390xBlock6_0Mem : ∀ ns ∈ cert390xBlock6_0, Impossible cert390xG 6 (nodeValsBT cert390xW ns).toFinset := checkNodesBT_mem (by decide) cert390xPairs cert390xWOk (buildPoolsBT_sound cert390xSlicesOk) cert390xAutosOk cert390xBucket5Ok cert390xBlock6_0Ok
def cert390xNodes6 : List NodeSpec := cert390xBlock6_0
def cert390xBucket6 : BT (List (List Nat)) := buildBucketsBT cert390xW cert390xNodes6
lemma cert390xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert390xG 6 xs.toFinset) cert390xBucket6 := buildBucketsBT_of_mem cert390xBlock6_0Mem
lemma cert390xBound : Lower cert390xR cert390xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,16,20),(VAR 4,4,20),(VAR 5,128,160),(VAR 6,1,65),(VAR 7,32,160)]) (by decide +kernel) cert390xBucket6Ok (by decide +kernel)
def cert391xR := varsOf 243
def cert391xG : Nat := 0xffffffffffffffffffffffffffffccccffffaaaaffffaaaaffff0000ffff0000
lemma cert391xBound : Lower cert391xR cert391xG 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 5,128,160)]) (by decide +kernel) cert378xBound
def cert392xR : List Nat := varsOf 250
def cert392xG : Nat := 0xffffffffffffffffffffffffccccccccffffff00ffff0000ff00ff0000000000
def cert392xPos : List Nat := [40,40,42,42,56,56,80,80,82,82,88,88,104,104,112,112,130,130,138,138,146,146,160,160,192,192]
def cert392xNeg : List Nat := [8,32,10,34,24,48,16,64,18,66,24,72,72,96,48,96,2,128,10,136,18,144,32,128,64,128]
def cert392xMask : Nat := fullMask 26
def cert392xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f030c,0x15030c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc3c3f,0xc1c15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x30cff0,0x304570),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xc0f03f,0x40e02a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x300ffc0,0x100ba80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert392xSteps : List (Nat × Nat × Nat) := [(3,0,5)]
def cert392xW : BT Decor := buildWiresBT 3 cert392xBase cert392xSteps
def cert392xAutoList : List (List (Nat × Nat)) := [[]]
def cert392xAutos : BT (List (Nat × Nat)) := btOfList 1 cert392xAutoList
lemma cert392xPairs : goodPairs cert392xG cert392xPos cert392xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert392xBaseOk : ∀ x ∈ cert392xBase, faithful cert392xPos cert392xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert392xWOk : btAll (fun x => faithful cert392xPos cert392xNeg x ∧ x.1 < 2^256) cert392xW := buildWiresBT_faithful cert392xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert392xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert392xG = cert392xG) cert392xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert392xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 80 0,4),some (subcubeFast 64 16,4),some (subcubeFast 40 0,4),some (subcubeFast 32 8,4),some (subcubeFast 18 0,4)]
def cert392xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert392xSliceList
lemma cert392xSlice0 : Slice cert392xR cert392xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert392xSlice1 : Slice cert392xR cert392xG (subcubeFast 64 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert392xSlice2 : Slice cert392xR cert392xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert392xSlice3 : Slice cert392xR cert392xG (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert392xSlice4 : Slice cert392xR cert392xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert392xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert392xR cert392xG p.1 p.2) cert392xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert392xR cert392xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert392xSlice0) (forall_cons (fun _ h => by cases h; exact cert392xSlice1) (forall_cons (fun _ h => by cases h; exact cert392xSlice2) (forall_cons (fun _ h => by cases h; exact cert392xSlice3) (forall_cons (fun _ h => by cases h; exact cert392xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert392xEmpty : BT (List (List Nat)) := BT.empty
lemma cert392xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert392xG (5 - 1) xs.toFinset) cert392xEmpty := trivial
def cert392xBlock5_0Specs : List PoolSpec := []
def cert392xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert392xW cert392xR cert392xSlices cert392xBlock5_0Specs
def cert392xBlock5_0 : List NodeSpec := [([6,1,2,3,4,5],[],[])]
lemma cert392xBlock5_0Ok : checkNodesBT cert392xW cert392xG cert392xMask cert392xBlock5_0Pools cert392xAutos cert392xEmpty 5 cert392xBlock5_0 = true := by decide +kernel
lemma cert392xBlock5_0Mem : ∀ ns ∈ cert392xBlock5_0, Impossible cert392xG 5 (nodeValsBT cert392xW ns).toFinset := checkNodesBT_mem (by decide) cert392xPairs cert392xWOk (buildPoolsBT_sound cert392xSlicesOk) cert392xAutosOk cert392xEmptyOk cert392xBlock5_0Ok
def cert392xNodes5 : List NodeSpec := cert392xBlock5_0
def cert392xBucket5 : BT (List (List Nat)) := buildBucketsBT cert392xW cert392xNodes5
lemma cert392xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert392xG 5 xs.toFinset) cert392xBucket5 := buildBucketsBT_of_mem cert392xBlock5_0Mem
def cert392xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert392xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert392xW cert392xR cert392xSlices cert392xBlock6_0Specs
def cert392xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert392xBlock6_0Ok : checkNodesBT cert392xW cert392xG cert392xMask cert392xBlock6_0Pools cert392xAutos cert392xBucket5 6 cert392xBlock6_0 = true := by decide +kernel
lemma cert392xBlock6_0Mem : ∀ ns ∈ cert392xBlock6_0, Impossible cert392xG 6 (nodeValsBT cert392xW ns).toFinset := checkNodesBT_mem (by decide) cert392xPairs cert392xWOk (buildPoolsBT_sound cert392xSlicesOk) cert392xAutosOk cert392xBucket5Ok cert392xBlock6_0Ok
def cert392xNodes6 : List NodeSpec := cert392xBlock6_0
def cert392xBucket6 : BT (List (List Nat)) := buildBucketsBT cert392xW cert392xNodes6
lemma cert392xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert392xG 6 xs.toFinset) cert392xBucket6 := buildBucketsBT_of_mem cert392xBlock6_0Mem
lemma cert392xBound : Lower cert392xR cert392xG 7 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 3,32,40),(VAR 4,64,80),(VAR 5,8,40),(VAR 6,16,80),(VAR 7,2,130)]) (by decide +kernel) cert392xBucket6Ok (by decide +kernel)
def cert393xR := varsOf 243
def cert393xG : Nat := 0xffffffffffffffffffffffffccccccccffffffffffffaaaaffffffff00000000
lemma cert393xBound : Lower cert393xR cert393xG 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,64,80),(VAR 5,0,32)]) (by decide +kernel) cert378xBound
def cert394xR := varsOf 249
def cert394xG : Nat := 0xffffffffffffffffffffffffffffff00ffffffaaffffffaaffffff00ffffff00
lemma cert394xBound : Lower cert394xR cert394xG 6 := lift_of (z := 24) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 4,0,16)]) (by decide +kernel) cert364xBound
def cert395xR := varsOf 252
def cert395xG : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffff0ff00f0f0f000
lemma cert395xBound : Lower cert395xR cert395xG 6 := lift_of (z := 192) (o := 0) (essPairs := [(VAR 6,0,64),(VAR 7,0,128)]) (by decide +kernel) cert27xBound
def cert396xR := varsOf 221
def cert396xG : Nat := 0xffffffffffffffffffffffffffffffffffffffaaffffffaafff0ff00fff0ff00
lemma cert396xBound : Lower cert396xR cert396xG 6 := lift_of (z := 136) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 7,0,128)]) (by decide +kernel) cert376xBound
def cert374xR : List Nat := varsOf 255
def cert374xG : Nat := 0xfffffffffffffffffffffffffcfcfcccffffffaafffffaaafff0ff00f0f0f000
def cert374xPos : List Nat := [12,12,13,13,14,14,20,20,20,20,20,21,23,28,40,40,40,41,42,43,44,52,53,53,54,54,56,56,57,57,58,58,65,65,65,65,65,65,65,67,67,69,69,71,73,73,75,76,76,78,78,80,80,80,81,82,82,84,88,88,90,97,97,99,101,104,104,106,112,112,130,130,130,130,130,130,131,131,134,134,135,138,138,139,140,140,141,141,146,146,147,148,148,149,154,160,160,160,161,161,162,164,164,165,168,176,176,192,192,193,194,196,196,200,200,208,224]
def cert374xNeg : List Nat := [4,8,5,9,6,10,4,16,24,36,48,5,7,24,8,32,48,9,10,11,36,48,37,49,38,50,24,48,25,49,26,50,1,5,9,17,33,64,129,3,66,5,68,7,9,72,11,68,72,70,74,0,16,64,17,18,66,68,24,72,74,33,96,35,37,72,96,74,48,96,2,6,10,18,34,128,3,129,6,132,7,10,136,11,132,136,133,137,18,144,19,132,144,133,26,0,32,128,33,129,34,36,132,133,136,48,144,64,128,129,66,68,132,72,136,144,96]
def cert374xMask : Nat := fullMask 117
def cert374xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x208c24c93001e0407fff30ca180c,0x208c24c93001a0405adf30ca180c),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4010470fffc891864980c30c1030,0x4010450b57c891864980c30c1030),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x180e038f1c00102078e0003f03fff,0x180e02851c08102028e0201501a55),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6010040fe000e1c07f000fc1fe03f,0x6010040ae010a1c057004540e612a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x806007f0000301ff80000ffe03fc0,0x806005700021004d00008fea12580),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1007ff8000003fe0000000ffffc000,0x10023500000435e0000010abf18600),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1ff8000000003fffffffff00000000,0x12c8000000002e5b27a52000000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1fffffffffffc00000000000000000,0xd35ca3af4a8000000004000000000)]
def cert374xSteps : List (Nat × Nat × Nat) := [(1,0,4),(1,1,5),(3,1,7),(1,10,5),(1,3,4),(2,8,7),(1,5,7),(3,0,6),(1,15,4),(1,15,7),(1,2,5),(1,10,15),(1,2,3),(3,3,18),(1,2,7),(1,3,7),(3,5,23),(1,0,7),(3,4,25),(2,9,6),(1,4,6),(1,1,6),(3,2,12),(3,5,29),(1,10,6),(1,2,6),(3,4,33),(1,3,6),(2,18,6),(2,18,7),(2,33,7),(3,6,22),(2,12,6),(2,12,7),(2,35,7),(3,6,23),(1,4,5),(2,28,7),(1,4,7),(1,6,7),(3,6,46),(1,5,6),(2,49,7),(3,6,14)]
def cert374xW : BT Decor := buildWiresBT 6 cert374xBase cert374xSteps
def cert374xAutoList : List (List (Nat × Nat)) := [[]]
def cert374xAutos : BT (List (Nat × Nat)) := btOfList 1 cert374xAutoList
lemma cert374xPairs : goodPairs cert374xG cert374xPos cert374xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert374xBaseOk : ∀ x ∈ cert374xBase, faithful cert374xPos cert374xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert374xWOk : btAll (fun x => faithful cert374xPos cert374xNeg x ∧ x.1 < 2^256) cert374xW := buildWiresBT_faithful cert374xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert374xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert374xG = cert374xG) cert374xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert374xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 130 0,7),some (subcubeFast 128 2,7),some (subcubeFast 65 0,7),some (subcubeFast 64 1,7),some (subcubeFast 48 0,6),some (subcubeFast 40 0,7),some (subcubeFast 34 0,6),some (subcubeFast 33 0,7),some (subcubeFast 32 2,6),some (subcubeFast 32 4,6),some (subcubeFast 32 8,6),some (subcubeFast 20 0,7),some (subcubeFast 18 0,7),some (subcubeFast 17 0,6),some (subcubeFast 16 1,6),some (subcubeFast 16 4,6),some (subcubeFast 16 8,6),some (subcubeFast 12 0,6),some (subcubeFast 10 0,7),some (subcubeFast 8 4,6),some (subcubeFast 5 0,7),some (subcubeFast 4 8,6),some (subcubeFast 3 0,8),some (subcubeFast 2 4,6),some (subcubeFast 1 8,6),some (subcubeFast 1 16,6),some (subcubeFast 0 3,6),some (subcubeFast 0 17,6),some (subcubeFast 0 34,6)]
def cert374xSlices : BT (Option (Nat × Nat)) := btOfList 5 cert374xSliceList
lemma cert374xSlice0 : Slice cert374xR cert374xG (subcubeFast 130 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert375xR) (qGoal := cert375xG) (by decide +kernel) cert375xBound
lemma cert374xSlice1 : Slice cert374xR cert374xG (subcubeFast 128 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert375xR) (qGoal := cert375xG) (by decide +kernel) cert375xBound
lemma cert374xSlice2 : Slice cert374xR cert374xG (subcubeFast 65 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert36xR) (qGoal := cert36xG) (by decide +kernel) cert36xBound
lemma cert374xSlice3 : Slice cert374xR cert374xG (subcubeFast 64 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert36xR) (qGoal := cert36xG) (by decide +kernel) cert36xBound
lemma cert374xSlice4 : Slice cert374xR cert374xG (subcubeFast 48 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert377xR) (qGoal := cert377xG) (by decide +kernel) cert377xBound
lemma cert374xSlice5 : Slice cert374xR cert374xG (subcubeFast 40 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert379xR) (qGoal := cert379xG) (by decide +kernel) cert379xBound
lemma cert374xSlice6 : Slice cert374xR cert374xG (subcubeFast 34 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert380xR) (qGoal := cert380xG) (by decide +kernel) cert380xBound
lemma cert374xSlice7 : Slice cert374xR cert374xG (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert44xR) (qGoal := cert44xG) (by decide +kernel) cert44xBound
lemma cert374xSlice8 : Slice cert374xR cert374xG (subcubeFast 32 2) 6 := slice_fast_direct (zDead := 0) (qRoots := cert381xR) (qGoal := cert381xG) (by decide +kernel) cert381xBound
lemma cert374xSlice9 : Slice cert374xR cert374xG (subcubeFast 32 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert382xR) (qGoal := cert382xG) (by decide +kernel) cert382xBound
lemma cert374xSlice10 : Slice cert374xR cert374xG (subcubeFast 32 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert383xR) (qGoal := cert383xG) (by decide +kernel) cert383xBound
lemma cert374xSlice11 : Slice cert374xR cert374xG (subcubeFast 20 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert384xR) (qGoal := cert384xG) (by decide +kernel) cert384xBound
lemma cert374xSlice12 : Slice cert374xR cert374xG (subcubeFast 18 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert371xR) (qGoal := cert371xG) (by decide +kernel) cert371xBound
lemma cert374xSlice13 : Slice cert374xR cert374xG (subcubeFast 17 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert385xR) (qGoal := cert385xG) (by decide +kernel) cert385xBound
lemma cert374xSlice14 : Slice cert374xR cert374xG (subcubeFast 16 1) 6 := slice_fast_direct (zDead := 0) (qRoots := cert386xR) (qGoal := cert386xG) (by decide +kernel) cert386xBound
lemma cert374xSlice15 : Slice cert374xR cert374xG (subcubeFast 16 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert387xR) (qGoal := cert387xG) (by decide +kernel) cert387xBound
lemma cert374xSlice16 : Slice cert374xR cert374xG (subcubeFast 16 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert388xR) (qGoal := cert388xG) (by decide +kernel) cert388xBound
lemma cert374xSlice17 : Slice cert374xR cert374xG (subcubeFast 12 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert389xR) (qGoal := cert389xG) (by decide +kernel) cert389xBound
lemma cert374xSlice18 : Slice cert374xR cert374xG (subcubeFast 10 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert390xR) (qGoal := cert390xG) (by decide +kernel) cert390xBound
lemma cert374xSlice19 : Slice cert374xR cert374xG (subcubeFast 8 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert391xR) (qGoal := cert391xG) (by decide +kernel) cert391xBound
lemma cert374xSlice20 : Slice cert374xR cert374xG (subcubeFast 5 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert392xR) (qGoal := cert392xG) (by decide +kernel) cert392xBound
lemma cert374xSlice21 : Slice cert374xR cert374xG (subcubeFast 4 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert393xR) (qGoal := cert393xG) (by decide +kernel) cert393xBound
lemma cert374xSlice22 : Slice cert374xR cert374xG (subcubeFast 3 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert56xR) (qGoal := cert56xG) (by decide +kernel) cert56xBound
lemma cert374xSlice23 : Slice cert374xR cert374xG (subcubeFast 2 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert394xR) (qGoal := cert394xG) (by decide +kernel) cert394xBound
lemma cert374xSlice24 : Slice cert374xR cert374xG (subcubeFast 1 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert57xR) (qGoal := cert57xG) (by decide +kernel) cert57xBound
lemma cert374xSlice25 : Slice cert374xR cert374xG (subcubeFast 1 16) 6 := slice_fast_direct (zDead := 0) (qRoots := cert58xR) (qGoal := cert58xG) (by decide +kernel) cert58xBound
lemma cert374xSlice26 : Slice cert374xR cert374xG (subcubeFast 0 3) 6 := slice_fast_direct (zDead := 0) (qRoots := cert395xR) (qGoal := cert395xG) (by decide +kernel) cert395xBound
lemma cert374xSlice27 : Slice cert374xR cert374xG (subcubeFast 0 17) 6 := slice_fast_direct (zDead := 0) (qRoots := cert58xR) (qGoal := cert58xG) (by decide +kernel) cert58xBound
lemma cert374xSlice28 : Slice cert374xR cert374xG (subcubeFast 0 34) 6 := slice_fast_direct (zDead := 0) (qRoots := cert396xR) (qGoal := cert396xG) (by decide +kernel) cert396xBound
lemma cert374xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert374xR cert374xG p.1 p.2) cert374xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert374xR cert374xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert374xSlice0) (forall_cons (fun _ h => by cases h; exact cert374xSlice1) (forall_cons (fun _ h => by cases h; exact cert374xSlice2) (forall_cons (fun _ h => by cases h; exact cert374xSlice3) (forall_cons (fun _ h => by cases h; exact cert374xSlice4) (forall_cons (fun _ h => by cases h; exact cert374xSlice5) (forall_cons (fun _ h => by cases h; exact cert374xSlice6) (forall_cons (fun _ h => by cases h; exact cert374xSlice7) (forall_cons (fun _ h => by cases h; exact cert374xSlice8) (forall_cons (fun _ h => by cases h; exact cert374xSlice9) (forall_cons (fun _ h => by cases h; exact cert374xSlice10) (forall_cons (fun _ h => by cases h; exact cert374xSlice11) (forall_cons (fun _ h => by cases h; exact cert374xSlice12) (forall_cons (fun _ h => by cases h; exact cert374xSlice13) (forall_cons (fun _ h => by cases h; exact cert374xSlice14) (forall_cons (fun _ h => by cases h; exact cert374xSlice15) (forall_cons (fun _ h => by cases h; exact cert374xSlice16) (forall_cons (fun _ h => by cases h; exact cert374xSlice17) (forall_cons (fun _ h => by cases h; exact cert374xSlice18) (forall_cons (fun _ h => by cases h; exact cert374xSlice19) (forall_cons (fun _ h => by cases h; exact cert374xSlice20) (forall_cons (fun _ h => by cases h; exact cert374xSlice21) (forall_cons (fun _ h => by cases h; exact cert374xSlice22) (forall_cons (fun _ h => by cases h; exact cert374xSlice23) (forall_cons (fun _ h => by cases h; exact cert374xSlice24) (forall_cons (fun _ h => by cases h; exact cert374xSlice25) (forall_cons (fun _ h => by cases h; exact cert374xSlice26) (forall_cons (fun _ h => by cases h; exact cert374xSlice27) (forall_cons (fun _ h => by cases h; exact cert374xSlice28) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))))))))
def cert374xEmpty : BT (List (List Nat)) := BT.empty
lemma cert374xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert374xG (7 - 1) xs.toFinset) cert374xEmpty := trivial
def cert374xBlock7_0Specs : List PoolSpec := [(11,[(2,8,7)]),(5,[(2,9,6)])]
def cert374xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert374xW cert374xR cert374xSlices cert374xBlock7_0Specs
def cert374xBlock7_0 : List NodeSpec := [([13,1,2,3,12,5,6,7],[0],[]),([27,0,2,3,4,18,6,7],[1],[]),([24,15,1,2,3,4,6,7],[],[])]
lemma cert374xBlock7_0Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock7_0Pools cert374xAutos cert374xEmpty 7 cert374xBlock7_0 = true := by decide +kernel
lemma cert374xBlock7_0Mem : ∀ ns ∈ cert374xBlock7_0, Impossible cert374xG 7 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xEmptyOk cert374xBlock7_0Ok
def cert374xBlock7_1Specs : List PoolSpec := []
def cert374xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert374xW cert374xR cert374xSlices cert374xBlock7_1Specs
def cert374xBlock7_1 : List NodeSpec := [([34,10,0,2,3,5,6,7],[],[]),([21,15,1,2,4,5,6,7],[],[]),([21,1,2,4,5,6,7,25],[],[])]
lemma cert374xBlock7_1Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock7_1Pools cert374xAutos cert374xEmpty 7 cert374xBlock7_1 = true := by decide +kernel
lemma cert374xBlock7_1Mem : ∀ ns ∈ cert374xBlock7_1, Impossible cert374xG 7 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xEmptyOk cert374xBlock7_1Ok
def cert374xBlock7_2Specs : List PoolSpec := []
def cert374xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert374xW cert374xR cert374xSlices cert374xBlock7_2Specs
def cert374xBlock7_2 : List NodeSpec := [([30,10,0,3,4,5,6,7],[],[]),([30,0,3,4,5,6,29,7],[],[]),([10,2,3,4,16,5,6,7],[],[])]
lemma cert374xBlock7_2Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock7_2Pools cert374xAutos cert374xEmpty 7 cert374xBlock7_2 = true := by decide +kernel
lemma cert374xBlock7_2Mem : ∀ ns ∈ cert374xBlock7_2, Impossible cert374xG 7 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xEmptyOk cert374xBlock7_2Ok
def cert374xBlock7_3Specs : List PoolSpec := [(11,[(3,1,7)]),(5,[(3,0,6)])]
def cert374xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert374xW cert374xR cert374xSlices cert374xBlock7_3Specs
def cert374xBlock7_3 : List NodeSpec := [([10,2,3,8,12,5,6,7],[0],[]),([15,2,3,4,5,11,6,7],[],[]),([15,2,3,4,9,18,6,7],[1],[])]
lemma cert374xBlock7_3Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock7_3Pools cert374xAutos cert374xEmpty 7 cert374xBlock7_3 = true := by decide +kernel
lemma cert374xBlock7_3Mem : ∀ ns ∈ cert374xBlock7_3, Impossible cert374xG 7 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xEmptyOk cert374xBlock7_3Ok
def cert374xBlock7_4Specs : List PoolSpec := []
def cert374xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert374xW cert374xR cert374xSlices cert374xBlock7_4Specs
def cert374xBlock7_4 : List NodeSpec := [([19,2,3,4,5,6,7],[],[]),([2,3,4,16,5,9,6,7],[],[]),([2,3,4,8,5,11,6,7],[],[])]
lemma cert374xBlock7_4Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock7_4Pools cert374xAutos cert374xEmpty 7 cert374xBlock7_4 = true := by decide +kernel
lemma cert374xBlock7_4Mem : ∀ ns ∈ cert374xBlock7_4, Impossible cert374xG 7 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xEmptyOk cert374xBlock7_4Ok
def cert374xNodes7 : List NodeSpec := cert374xBlock7_0 ++ cert374xBlock7_1 ++ cert374xBlock7_2 ++ cert374xBlock7_3 ++ cert374xBlock7_4
def cert374xBucket7 : BT (List (List Nat)) := buildBucketsBT cert374xW cert374xNodes7
lemma cert374xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert374xG 7 xs.toFinset) cert374xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert374xBlock7_0Mem cert374xBlock7_1Mem) cert374xBlock7_2Mem) cert374xBlock7_3Mem) cert374xBlock7_4Mem)
def cert374xBlock8_0Specs : List PoolSpec := [(1,[(1,0,4)]),(11,[(2,8,7)]),(13,[]),(3,[]),(0,[(1,0,4)]),(1,[(1,2,5)]),(0,[]),(1,[])]
def cert374xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock8_0Specs
def cert374xBlock8_0 : List NodeSpec := [([13,1,2,3,4,5,6,7],[0,1,2,3,4],[0]),([41,0,1,2,3,4,5,6,7],[6,7],[]),([37,0,1,2,3,4,5,6,7],[5,6],[])]
lemma cert374xBlock8_0Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_0Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_0 = true := by decide +kernel
lemma cert374xBlock8_0Mem : ∀ ns ∈ cert374xBlock8_0, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_0Ok
def cert374xBlock8_1Specs : List PoolSpec := [(26,[]),(22,[])]
def cert374xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert374xW cert374xR cert374xSlices cert374xBlock8_1Specs
def cert374xBlock8_1 : List NodeSpec := [([38,0,1,2,3,4,5,6,7],[0,1],[]),([42,0,1,2,3,4,5,6,7],[0,1],[]),([45,0,1,2,3,4,5,6,7],[0,1],[])]
lemma cert374xBlock8_1Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_1Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_1 = true := by decide +kernel
lemma cert374xBlock8_1Mem : ∀ ns ∈ cert374xBlock8_1, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_1Ok
def cert374xBlock8_2Specs : List PoolSpec := [(3,[(1,1,5)]),(3,[(1,3,4)]),(26,[]),(1,[]),(5,[(2,9,6)]),(6,[]),(2,[(1,1,5)]),(7,[]),(22,[(1,5,6),(2,49,7)])]
def cert374xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock8_2Specs
def cert374xBlock8_2 : List NodeSpec := [([50,0,1,2,3,4,5,6,7],[2,8],[]),([40,0,1,2,3,4,5,6,7],[1,7],[]),([27,0,2,3,4,5,6,7],[0,3,4,5,6],[0])]
lemma cert374xBlock8_2Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_2Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_2 = true := by decide +kernel
lemma cert374xBlock8_2Mem : ∀ ns ∈ cert374xBlock8_2, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_2Ok
def cert374xBlock8_3Specs : List PoolSpec := [(3,[]),(26,[]),(22,[]),(7,[])]
def cert374xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert374xW cert374xR cert374xSlices cert374xBlock8_3Specs
def cert374xBlock8_3 : List NodeSpec := [([36,0,1,2,3,4,5,6,7],[0,3],[]),([39,0,1,2,3,4,5,6,7],[1,2],[]),([43,0,1,2,3,4,5,6,7],[1,2],[])]
lemma cert374xBlock8_3Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_3Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_3 = true := by decide +kernel
lemma cert374xBlock8_3Mem : ∀ ns ∈ cert374xBlock8_3, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_3Ok
def cert374xBlock8_4Specs : List PoolSpec := [(26,[]),(22,[]),(1,[]),(2,[(3,5,29)]),(3,[(3,5,29)]),(22,[(1,4,7),(3,6,46)])]
def cert374xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock8_4Specs
def cert374xBlock8_4 : List NodeSpec := [([48,0,1,2,3,4,5,6,7],[0,5],[]),([51,0,1,2,3,4,5,6,7],[0,1],[]),([31,0,2,3,4,5,6,7],[2,3,4],[])]
lemma cert374xBlock8_4Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_4Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_4 = true := by decide +kernel
lemma cert374xBlock8_4Mem : ∀ ns ∈ cert374xBlock8_4, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_4Ok
def cert374xBlock8_5Specs : List PoolSpec := [(3,[]),(16,[]),(27,[]),(0,[(3,4,25)]),(1,[(3,4,25)]),(9,[]),(28,[]),(2,[(3,4,33)]),(23,[]),(0,[(3,5,23)]),(24,[])]
def cert374xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock8_5Specs
def cert374xBlock8_5 : List NodeSpec := [([24,0,1,2,3,4,6,7],[1,6,9,10],[0]),([34,0,1,2,3,5,6,7],[2,5,7,8],[0]),([26,1,2,3,4,5,6,7],[0,3,4],[])]
lemma cert374xBlock8_5Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_5Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_5 = true := by decide +kernel
lemma cert374xBlock8_5Mem : ∀ ns ∈ cert374xBlock8_5, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_5Ok
def cert374xBlock8_6Specs : List PoolSpec := [(3,[(3,1,7)]),(16,[]),(0,[(3,0,6)]),(27,[]),(26,[]),(9,[]),(28,[]),(22,[(1,2,5),(3,3,18)]),(22,[(1,3,4),(3,2,12)])]
def cert374xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock8_6Specs
def cert374xBlock8_6 : List NodeSpec := [([21,0,1,2,4,5,6,7],[1,6,7],[0]),([30,0,1,3,4,5,6,7],[3,5,8],[0]),([10,15,2,3,4,5,6,7],[0,2,4],[0])]
lemma cert374xBlock8_6Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_6Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_6 = true := by decide +kernel
lemma cert374xBlock8_6Mem : ∀ ns ∈ cert374xBlock8_6, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_6Ok
def cert374xBlock8_7Specs : List PoolSpec := [(11,[(3,1,7)]),(12,[]),(26,[]),(22,[])]
def cert374xBlock8_7Pools : BT (Option BoundPool) := buildPoolsBT 2 cert374xW cert374xR cert374xSlices cert374xBlock8_7Specs
def cert374xBlock8_7 : List NodeSpec := [([10,0,2,3,20,4,5,6,7],[],[]),([10,0,2,3,4,12,5,6,7],[0],[0]),([10,0,2,3,4,5,6,33,7],[1,2,3],[0])]
lemma cert374xBlock8_7Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_7Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_7 = true := by decide +kernel
lemma cert374xBlock8_7Mem : ∀ ns ∈ cert374xBlock8_7, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_7Ok
def cert374xBlock8_8Specs : List PoolSpec := [(1,[(1,0,4)]),(11,[(3,1,7)]),(3,[(3,1,7)]),(26,[]),(22,[])]
def cert374xBlock8_8Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock8_8Specs
def cert374xBlock8_8 : List NodeSpec := [([10,0,2,3,4,5,6,35,7],[3,4],[]),([10,0,2,3,4,5,6,28,7],[2,4],[]),([10,2,3,4,8,5,6,7],[0,1,2],[0])]
lemma cert374xBlock8_8Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_8Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_8 = true := by decide +kernel
lemma cert374xBlock8_8Mem : ∀ ns ∈ cert374xBlock8_8, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_8Ok
def cert374xBlock8_9Specs : List PoolSpec := [(0,[(3,0,6)]),(5,[(3,0,6)]),(26,[])]
def cert374xBlock8_9Pools : BT (Option BoundPool) := buildPoolsBT 2 cert374xW cert374xR cert374xSlices cert374xBlock8_9Specs
def cert374xBlock8_9 : List NodeSpec := [([15,1,2,3,20,4,5,6,7],[],[]),([15,1,2,3,4,5,18,6,7],[1],[0]),([15,1,2,3,4,5,6,7,22],[0,2],[])]
lemma cert374xBlock8_9Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_9Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_9 = true := by decide +kernel
lemma cert374xBlock8_9Mem : ∀ ns ∈ cert374xBlock8_9, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_9Ok
def cert374xBlock8_10Specs : List PoolSpec := [(3,[(1,1,5)]),(0,[(3,0,6)]),(1,[(3,0,6)]),(5,[(3,0,6)]),(26,[])]
def cert374xBlock8_10Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock8_10Specs
def cert374xBlock8_10 : List NodeSpec := [([15,1,2,3,4,5,6,7,23],[1,3,4],[0]),([15,1,2,3,4,5,6,7,14],[1,2],[]),([15,2,3,4,5,9,6,7],[0,2,3],[0])]
lemma cert374xBlock8_10Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_10Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_10 = true := by decide +kernel
lemma cert374xBlock8_10Mem : ∀ ns ∈ cert374xBlock8_10, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_10Ok
def cert374xBlock8_11Specs : List PoolSpec := [(3,[]),(1,[])]
def cert374xBlock8_11Pools : BT (Option BoundPool) := buildPoolsBT 1 cert374xW cert374xR cert374xSlices cert374xBlock8_11Specs
def cert374xBlock8_11 : List NodeSpec := [([0,1,2,3,4,5,6,46,47],[0,1],[]),([0,1,2,3,4,5,49,7,47],[0,1],[]),([0,2,3,20,4,5,6,29,7],[],[])]
lemma cert374xBlock8_11Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_11Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_11 = true := by decide +kernel
lemma cert374xBlock8_11Mem : ∀ ns ∈ cert374xBlock8_11, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_11Ok
def cert374xBlock8_12Specs : List PoolSpec := [(3,[(1,1,5)]),(3,[(1,3,4)]),(22,[]),(0,[]),(11,[(1,1,6)]),(28,[]),(7,[(3,1,7)]),(8,[])]
def cert374xBlock8_12Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock8_12Specs
def cert374xBlock8_12 : List NodeSpec := [([0,2,3,4,12,5,6,29,7],[1,4],[0]),([0,2,3,4,5,11,6,7],[3,5,6,7],[0]),([0,2,3,4,5,9,6,28,7],[0,2],[])]
lemma cert374xBlock8_12Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_12Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_12 = true := by decide +kernel
lemma cert374xBlock8_12Mem : ∀ ns ∈ cert374xBlock8_12, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_12Ok
def cert374xBlock8_13Specs : List PoolSpec := [(3,[(3,1,7)]),(1,[(1,2,5)]),(0,[]),(15,[(1,1,5)]),(5,[]),(20,[(1,1,5)]),(28,[]),(2,[(3,1,7)])]
def cert374xBlock8_13Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock8_13Specs
def cert374xBlock8_13 : List NodeSpec := [([0,2,3,4,5,6,32,7],[0,2,6,7],[]),([0,2,3,4,9,18,6,7],[1,3,4,5],[0]),([1,2,3,20,4,5,6,7,25],[],[])]
lemma cert374xBlock8_13Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_13Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_13 = true := by decide +kernel
lemma cert374xBlock8_13Mem : ∀ ns ∈ cert374xBlock8_13, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_13Ok
def cert374xBlock8_14Specs : List PoolSpec := [(1,[(1,0,4)]),(3,[]),(0,[(1,0,4)]),(12,[(3,0,6)]),(25,[]),(14,[]),(1,[(1,2,5)]),(5,[(1,0,7)])]
def cert374xBlock8_14Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock8_14Specs
def cert374xBlock8_14 : List NodeSpec := [([1,2,3,4,16,5,6,7],[1,3,4,5],[0]),([1,2,3,4,8,5,6,7,14],[0,2],[]),([1,2,3,4,5,18,6,7,25],[6,7],[0])]
lemma cert374xBlock8_14Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_14Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_14 = true := by decide +kernel
lemma cert374xBlock8_14Mem : ∀ ns ∈ cert374xBlock8_14, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_14Ok
def cert374xBlock8_15Specs : List PoolSpec := [(4,[]),(1,[(1,0,4)]),(3,[(1,1,5)]),(5,[(1,0,4)]),(11,[(1,1,5)]),(10,[(1,0,4)]),(3,[(1,3,4)]),(11,[]),(18,[(1,0,4)]),(3,[]),(0,[(3,0,6)]),(27,[]),(1,[(3,0,6)])]
def cert374xBlock8_15Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock8_15Specs
def cert374xBlock8_15 : List NodeSpec := [([1,2,3,4,5,6,7,17],[9,10,11,12],[]),([1,2,3,8,12,5,6,7],[5,6,7,8],[0]),([2,3,4,8,5,9,6,7],[0,1,2,3,4],[])]
lemma cert374xBlock8_15Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock8_15Pools cert374xAutos cert374xBucket7 8 cert374xBlock8_15 = true := by decide +kernel
lemma cert374xBlock8_15Mem : ∀ ns ∈ cert374xBlock8_15, Impossible cert374xG 8 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket7Ok cert374xBlock8_15Ok
def cert374xNodes8 : List NodeSpec := cert374xBlock8_0 ++ cert374xBlock8_1 ++ cert374xBlock8_2 ++ cert374xBlock8_3 ++ cert374xBlock8_4 ++ cert374xBlock8_5 ++ cert374xBlock8_6 ++ cert374xBlock8_7 ++ cert374xBlock8_8 ++ cert374xBlock8_9 ++ cert374xBlock8_10 ++ cert374xBlock8_11 ++ cert374xBlock8_12 ++ cert374xBlock8_13 ++ cert374xBlock8_14 ++ cert374xBlock8_15
def cert374xBucket8 : BT (List (List Nat)) := buildBucketsBT cert374xW cert374xNodes8
lemma cert374xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert374xG 8 xs.toFinset) cert374xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert374xBlock8_0Mem cert374xBlock8_1Mem) cert374xBlock8_2Mem) cert374xBlock8_3Mem) cert374xBlock8_4Mem) cert374xBlock8_5Mem) cert374xBlock8_6Mem) cert374xBlock8_7Mem) cert374xBlock8_8Mem) cert374xBlock8_9Mem) cert374xBlock8_10Mem) cert374xBlock8_11Mem) cert374xBlock8_12Mem) cert374xBlock8_13Mem) cert374xBlock8_14Mem) cert374xBlock8_15Mem)
def cert374xBlock9_0Specs : List PoolSpec := [(11,[(3,1,7)]),(11,[]),(3,[]),(0,[(3,0,6)]),(27,[]),(5,[(3,0,6)]),(22,[]),(11,[(3,0,6)]),(0,[]),(28,[]),(2,[(3,1,7)]),(5,[(3,1,7)]),(10,[]),(17,[]),(22,[(1,2,3)])]
def cert374xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock9_0Specs
def cert374xBlock9_0 : List NodeSpec := [([10,0,2,3,4,5,6,7],[0,6,8,9,10,11],[0]),([15,1,2,3,4,5,6,7],[2,3,4,5,6,7],[0]),([0,1,2,3,20,4,5,6,7],[1,12,13,14],[0])]
lemma cert374xBlock9_0Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock9_0Pools cert374xAutos cert374xBucket8 9 cert374xBlock9_0 = true := by decide +kernel
lemma cert374xBlock9_0Mem : ∀ ns ∈ cert374xBlock9_0, Impossible cert374xG 9 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket8Ok cert374xBlock9_0Ok
def cert374xBlock9_1Specs : List PoolSpec := [(4,[]),(11,[]),(3,[]),(12,[]),(16,[]),(25,[]),(27,[]),(0,[]),(5,[]),(9,[]),(28,[]),(22,[(1,2,5)]),(22,[(1,3,4)])]
def cert374xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock9_1Specs
def cert374xBlock9_1 : List NodeSpec := [([0,1,2,3,4,12,5,6,7],[1,2,4,6,7,8,12],[0]),([0,1,2,3,4,5,18,6,7],[1,2,7,8,9,10,11],[0]),([0,1,2,3,4,5,44,6,7],[0,3,5,6,10],[])]
lemma cert374xBlock9_1Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock9_1Pools cert374xAutos cert374xBucket8 9 cert374xBlock9_1 = true := by decide +kernel
lemma cert374xBlock9_1Mem : ∀ ns ∈ cert374xBlock9_1, Impossible cert374xG 9 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket8Ok cert374xBlock9_1Ok
def cert374xBlock9_2Specs : List PoolSpec := [(11,[]),(3,[]),(12,[]),(16,[]),(25,[]),(0,[]),(5,[]),(7,[]),(9,[]),(28,[]),(10,[]),(15,[]),(22,[(1,2,6)]),(19,[]),(22,[(1,3,6)]),(21,[])]
def cert374xBlock9_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock9_2Specs
def cert374xBlock9_2 : List NodeSpec := [([0,1,2,3,4,5,6,33,7],[0,1,5,8,11,12,13],[0]),([0,1,2,3,4,5,6,35,7],[1,3,5,6,10,14,15],[0]),([0,1,2,3,4,5,6,28,7],[0,1,2,4,5,6,7,9,10],[0])]
lemma cert374xBlock9_2Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock9_2Pools cert374xAutos cert374xBucket8 9 cert374xBlock9_2 = true := by decide +kernel
lemma cert374xBlock9_2Mem : ∀ ns ∈ cert374xBlock9_2, Impossible cert374xG 9 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket8Ok cert374xBlock9_2Ok
def cert374xBlock9_3Specs : List PoolSpec := [(11,[]),(3,[]),(16,[]),(25,[]),(0,[]),(1,[]),(5,[]),(9,[]),(28,[]),(10,[]),(15,[]),(19,[]),(20,[]),(21,[]),(24,[]),(22,[(1,5,6)])]
def cert374xBlock9_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock9_3Specs
def cert374xBlock9_3 : List NodeSpec := [([0,1,2,3,4,5,6,49,7],[0,1,3,5,6,7,8,15],[0]),([0,1,2,3,4,5,6,7,22],[1,4,5,7,10,11,12],[0]),([0,1,2,3,4,5,6,7,23],[1,2,4,5,6,9,13,14],[0])]
lemma cert374xBlock9_3Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock9_3Pools cert374xAutos cert374xBucket8 9 cert374xBlock9_3 = true := by decide +kernel
lemma cert374xBlock9_3Mem : ∀ ns ∈ cert374xBlock9_3, Impossible cert374xG 9 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket8Ok cert374xBlock9_3Ok
def cert374xBlock9_4Specs : List PoolSpec := [(4,[]),(11,[]),(3,[]),(25,[]),(27,[]),(0,[]),(1,[]),(5,[]),(7,[]),(9,[]),(28,[]),(10,[]),(17,[]),(22,[(1,6,7)])]
def cert374xBlock9_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock9_4Specs
def cert374xBlock9_4 : List NodeSpec := [([0,1,2,3,4,5,6,7,46],[1,2,3,4,5,6,7,8,10,11],[0]),([0,1,2,3,4,5,6,7,14],[1,2,3,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,7,47],[0,2,3,6,9,10,11,12,13],[0])]
lemma cert374xBlock9_4Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock9_4Pools cert374xAutos cert374xBucket8 9 cert374xBlock9_4 = true := by decide +kernel
lemma cert374xBlock9_4Mem : ∀ ns ∈ cert374xBlock9_4, Impossible cert374xG 9 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket8Ok cert374xBlock9_4Ok
def cert374xBlock9_5Specs : List PoolSpec := [(5,[(1,0,4)]),(11,[(1,1,5)]),(11,[]),(3,[]),(0,[(1,0,4)]),(12,[]),(16,[]),(22,[]),(1,[]),(5,[]),(2,[(1,1,5)]),(7,[]),(9,[]),(11,[(1,1,6)]),(5,[(1,1,6)]),(28,[])]
def cert374xBlock9_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert374xW cert374xR cert374xSlices cert374xBlock9_5Specs
def cert374xBlock9_5 : List NodeSpec := [([0,2,3,4,5,9,6,7],[1,8,9,10,11,12],[0]),([0,2,3,4,5,6,29,7],[3,7,8,13,14,15],[0]),([1,2,3,4,8,5,6,7],[0,2,3,4,5,6],[0])]
lemma cert374xBlock9_5Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock9_5Pools cert374xAutos cert374xBucket8 9 cert374xBlock9_5 = true := by decide +kernel
lemma cert374xBlock9_5Mem : ∀ ns ∈ cert374xBlock9_5, Impossible cert374xG 9 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket8Ok cert374xBlock9_5Ok
def cert374xBlock9_6Specs : List PoolSpec := [(3,[]),(27,[]),(5,[(1,0,7)]),(0,[]),(11,[(1,0,7)]),(1,[])]
def cert374xBlock9_6Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock9_6Specs
def cert374xBlock9_6 : List NodeSpec := [([1,2,3,4,5,6,7,25],[0,1,2,3,4,5],[0])]
lemma cert374xBlock9_6Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock9_6Pools cert374xAutos cert374xBucket8 9 cert374xBlock9_6 = true := by decide +kernel
lemma cert374xBlock9_6Mem : ∀ ns ∈ cert374xBlock9_6, Impossible cert374xG 9 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket8Ok cert374xBlock9_6Ok
def cert374xNodes9 : List NodeSpec := cert374xBlock9_0 ++ cert374xBlock9_1 ++ cert374xBlock9_2 ++ cert374xBlock9_3 ++ cert374xBlock9_4 ++ cert374xBlock9_5 ++ cert374xBlock9_6
def cert374xBucket9 : BT (List (List Nat)) := buildBucketsBT cert374xW cert374xNodes9
lemma cert374xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert374xG 9 xs.toFinset) cert374xBucket9 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert374xBlock9_0Mem cert374xBlock9_1Mem) cert374xBlock9_2Mem) cert374xBlock9_3Mem) cert374xBlock9_4Mem) cert374xBlock9_5Mem) cert374xBlock9_6Mem)
def cert374xBlock10_0Specs : List PoolSpec := [(11,[]),(3,[]),(22,[]),(0,[]),(5,[])]
def cert374xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert374xW cert374xR cert374xSlices cert374xBlock10_0Specs
def cert374xBlock10_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4],[0])]
lemma cert374xBlock10_0Ok : checkNodesBT cert374xW cert374xG cert374xMask cert374xBlock10_0Pools cert374xAutos cert374xBucket9 10 cert374xBlock10_0 = true := by decide +kernel
lemma cert374xBlock10_0Mem : ∀ ns ∈ cert374xBlock10_0, Impossible cert374xG 10 (nodeValsBT cert374xW ns).toFinset := checkNodesBT_mem (by decide) cert374xPairs cert374xWOk (buildPoolsBT_sound cert374xSlicesOk) cert374xAutosOk cert374xBucket9Ok cert374xBlock10_0Ok
def cert374xNodes10 : List NodeSpec := cert374xBlock10_0
def cert374xBucket10 : BT (List (List Nat)) := buildBucketsBT cert374xW cert374xNodes10
lemma cert374xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert374xG 10 xs.toFinset) cert374xBucket10 := buildBucketsBT_of_mem cert374xBlock10_0Mem
lemma cert374xBound : Lower cert374xR cert374xG 11 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert374xBucket10Ok (by decide +kernel)
namespace Graph22
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 6) || (x 1 && x 7) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,4]⟩,⟨.or,[8,7]⟩,⟨.and,[6,9]⟩,⟨.and,[1,7]⟩,⟨.or,[3,4]⟩,⟨.and,[2,12]⟩,⟨.or,[3,7]⟩,⟨.and,[5,14]⟩,⟨.or,[10,11]⟩,⟨.or,[16,13]⟩,⟨.or,[17,15]⟩],18⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert374xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert374xG ≠ 0 := by decide
  have hlt : cert374xG < 2^256 := by decide
  have hbit : cert374xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert374xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert374xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph22
end Frontier
