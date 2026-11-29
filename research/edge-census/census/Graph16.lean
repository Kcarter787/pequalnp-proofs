import Graph15
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert225xR : List Nat := varsOf 57
def cert225xG : Nat := 0xffaaffaaff000000ffaaffaaff000000ffaaffaaff000000ffaaffaaff000000
def cert225xPos : List Nat := [24,24,25,25,33,40,40,49]
def cert225xNeg : List Nat := [8,16,9,17,1,8,32,17]
def cert225xMask : Nat := fullMask 8
def cert225xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x9c,0x9c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf0,0x40)]
def cert225xSteps : List (Nat × Nat × Nat) := []
def cert225xW : BT Decor := buildWiresBT 2 cert225xBase cert225xSteps
def cert225xAutoList : List (List (Nat × Nat)) := [[]]
def cert225xAutos : BT (List (Nat × Nat)) := btOfList 1 cert225xAutoList
lemma cert225xPairs : goodPairs cert225xG cert225xPos cert225xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert225xBaseOk : ∀ x ∈ cert225xBase, faithful cert225xPos cert225xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert225xWOk : btAll (fun x => faithful cert225xPos cert225xNeg x ∧ x.1 < 2^256) cert225xW := buildWiresBT_faithful cert225xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert225xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert225xG = cert225xG) cert225xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert225xSliceList : List (Option (Nat × Nat)) := []
def cert225xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert225xSliceList
lemma cert225xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert225xR cert225xG p.1 p.2) cert225xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert225xR cert225xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert225xEmpty : BT (List (List Nat)) := BT.empty
lemma cert225xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert225xG (3 - 1) xs.toFinset) cert225xEmpty := trivial
def cert225xBlock3_0Specs : List PoolSpec := []
def cert225xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert225xW cert225xR cert225xSlices cert225xBlock3_0Specs
def cert225xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert225xBlock3_0Ok : checkNodesBT cert225xW cert225xG cert225xMask cert225xBlock3_0Pools cert225xAutos cert225xEmpty 3 cert225xBlock3_0 = true := by decide +kernel
lemma cert225xBlock3_0Mem : ∀ ns ∈ cert225xBlock3_0, Impossible cert225xG 3 (nodeValsBT cert225xW ns).toFinset := checkNodesBT_mem (by decide) cert225xPairs cert225xWOk (buildPoolsBT_sound cert225xSlicesOk) cert225xAutosOk cert225xEmptyOk cert225xBlock3_0Ok
def cert225xNodes3 : List NodeSpec := cert225xBlock3_0
def cert225xBucket3 : BT (List (List Nat)) := buildBucketsBT cert225xW cert225xNodes3
lemma cert225xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert225xG 3 xs.toFinset) cert225xBucket3 := buildBucketsBT_of_mem cert225xBlock3_0Mem
lemma cert225xBound : Lower cert225xR cert225xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,1,33)]) (by decide +kernel) cert225xBucket3Ok (by decide +kernel)
def cert226xR : List Nat := varsOf 90
def cert226xG : Nat := 0xffffccccffffccccff000000ff000000ffffccccffffccccff000000ff000000
def cert226xPos : List Nat := [24,24,26,26,66,74,80,80]
def cert226xNeg : List Nat := [8,16,10,18,2,10,16,64]
def cert226xMask : Nat := fullMask 8
def cert226xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def cert226xSteps : List (Nat × Nat × Nat) := []
def cert226xW : BT Decor := buildWiresBT 2 cert226xBase cert226xSteps
def cert226xAutoList : List (List (Nat × Nat)) := [[]]
def cert226xAutos : BT (List (Nat × Nat)) := btOfList 1 cert226xAutoList
lemma cert226xPairs : goodPairs cert226xG cert226xPos cert226xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert226xBaseOk : ∀ x ∈ cert226xBase, faithful cert226xPos cert226xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert226xWOk : btAll (fun x => faithful cert226xPos cert226xNeg x ∧ x.1 < 2^256) cert226xW := buildWiresBT_faithful cert226xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert226xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert226xG = cert226xG) cert226xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert226xSliceList : List (Option (Nat × Nat)) := []
def cert226xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert226xSliceList
lemma cert226xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert226xR cert226xG p.1 p.2) cert226xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert226xR cert226xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert226xEmpty : BT (List (List Nat)) := BT.empty
lemma cert226xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert226xG (3 - 1) xs.toFinset) cert226xEmpty := trivial
def cert226xBlock3_0Specs : List PoolSpec := []
def cert226xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert226xW cert226xR cert226xSlices cert226xBlock3_0Specs
def cert226xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert226xBlock3_0Ok : checkNodesBT cert226xW cert226xG cert226xMask cert226xBlock3_0Pools cert226xAutos cert226xEmpty 3 cert226xBlock3_0 = true := by decide +kernel
lemma cert226xBlock3_0Mem : ∀ ns ∈ cert226xBlock3_0, Impossible cert226xG 3 (nodeValsBT cert226xW ns).toFinset := checkNodesBT_mem (by decide) cert226xPairs cert226xWOk (buildPoolsBT_sound cert226xSlicesOk) cert226xAutosOk cert226xEmptyOk cert226xBlock3_0Ok
def cert226xNodes3 : List NodeSpec := cert226xBlock3_0
def cert226xBucket3 : BT (List (List Nat)) := buildBucketsBT cert226xW cert226xNodes3
lemma cert226xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert226xG 3 xs.toFinset) cert226xBucket3 := buildBucketsBT_of_mem cert226xBlock3_0Mem
lemma cert226xBound : Lower cert226xR cert226xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66)]) (by decide +kernel) cert226xBucket3Ok (by decide +kernel)
def cert224xR : List Nat := varsOf 123
def cert224xG : Nat := 0xffffffeeffffccccffaaffaaff000000ffffffeeffffccccffaaffaaff000000
def cert224xPos : List Nat := [24,24,25,25,26,26,33,33,35,35,40,40,49,49,66,66,67,67,74,74,80,80,97,97,98,98,104,112]
def cert224xNeg : List Nat := [8,16,9,17,10,18,1,32,3,34,8,32,17,48,2,64,3,65,10,72,16,64,65,96,34,96,96,96]
def cert224xMask : Nat := fullMask 28
def cert224xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc333cc,0x43114c),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x30fc330,0x1054330),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x40c0c3f,0xc0415),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x830303f,0x10302a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xfc03fc0,0xf802a80),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfffc000,0xeea8000)]
def cert224xSteps : List (Nat × Nat × Nat) := []
def cert224xW : BT Decor := buildWiresBT 3 cert224xBase cert224xSteps
def cert224xAutoList : List (List (Nat × Nat)) := [[]]
def cert224xAutos : BT (List (Nat × Nat)) := btOfList 1 cert224xAutoList
lemma cert224xPairs : goodPairs cert224xG cert224xPos cert224xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert224xBaseOk : ∀ x ∈ cert224xBase, faithful cert224xPos cert224xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert224xWOk : btAll (fun x => faithful cert224xPos cert224xNeg x ∧ x.1 < 2^256) cert224xW := buildWiresBT_faithful cert224xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert224xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert224xG = cert224xG) cert224xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert224xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 2,4),some (subcubeFast 32 1,4),some (subcubeFast 3 0,4)]
def cert224xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert224xSliceList
lemma cert224xSlice0 : Slice cert224xR cert224xG (subcubeFast 64 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert225xR) (qGoal := cert225xG) (by decide +kernel) cert225xBound
lemma cert224xSlice1 : Slice cert224xR cert224xG (subcubeFast 32 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert226xR) (qGoal := cert226xG) (by decide +kernel) cert226xBound
lemma cert224xSlice2 : Slice cert224xR cert224xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert62xR) (qGoal := cert62xG) (by decide +kernel) cert62xBound
lemma cert224xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert224xR cert224xG p.1 p.2) cert224xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert224xR cert224xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert224xSlice0) (forall_cons (fun _ h => by cases h; exact cert224xSlice1) (forall_cons (fun _ h => by cases h; exact cert224xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert224xEmpty : BT (List (List Nat)) := BT.empty
lemma cert224xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert224xG (6 - 1) xs.toFinset) cert224xEmpty := trivial
def cert224xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert224xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert224xW cert224xR cert224xSlices cert224xBlock6_0Specs
def cert224xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert224xBlock6_0Ok : checkNodesBT cert224xW cert224xG cert224xMask cert224xBlock6_0Pools cert224xAutos cert224xEmpty 6 cert224xBlock6_0 = true := by decide +kernel
lemma cert224xBlock6_0Mem : ∀ ns ∈ cert224xBlock6_0, Impossible cert224xG 6 (nodeValsBT cert224xW ns).toFinset := checkNodesBT_mem (by decide) cert224xPairs cert224xWOk (buildPoolsBT_sound cert224xSlicesOk) cert224xAutosOk cert224xEmptyOk cert224xBlock6_0Ok
def cert224xNodes6 : List NodeSpec := cert224xBlock6_0
def cert224xBucket6 : BT (List (List Nat)) := buildBucketsBT cert224xW cert224xNodes6
lemma cert224xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert224xG 6 xs.toFinset) cert224xBucket6 := buildBucketsBT_of_mem cert224xBlock6_0Mem
lemma cert224xBound : Lower cert224xR cert224xG 7 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 1,64,66),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,1,33),(VAR 6,2,66)]) (by decide +kernel) cert224xBucket6Ok (by decide +kernel)
def cert228xR : List Nat := varsOf 165
def cert228xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaa00000000aaaaaaaa00000000
def cert228xPos : List Nat := [33,33,37,37,132,133,160,160]
def cert228xNeg : List Nat := [1,32,5,36,4,5,32,128]
def cert228xMask : Nat := fullMask 8
def cert228xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert228xSteps : List (Nat × Nat × Nat) := []
def cert228xW : BT Decor := buildWiresBT 2 cert228xBase cert228xSteps
def cert228xAutoList : List (List (Nat × Nat)) := [[]]
def cert228xAutos : BT (List (Nat × Nat)) := btOfList 1 cert228xAutoList
lemma cert228xPairs : goodPairs cert228xG cert228xPos cert228xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert228xBaseOk : ∀ x ∈ cert228xBase, faithful cert228xPos cert228xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert228xWOk : btAll (fun x => faithful cert228xPos cert228xNeg x ∧ x.1 < 2^256) cert228xW := buildWiresBT_faithful cert228xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert228xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert228xG = cert228xG) cert228xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert228xSliceList : List (Option (Nat × Nat)) := []
def cert228xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert228xSliceList
lemma cert228xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert228xR cert228xG p.1 p.2) cert228xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert228xR cert228xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert228xEmpty : BT (List (List Nat)) := BT.empty
lemma cert228xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert228xG (3 - 1) xs.toFinset) cert228xEmpty := trivial
def cert228xBlock3_0Specs : List PoolSpec := []
def cert228xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert228xW cert228xR cert228xSlices cert228xBlock3_0Specs
def cert228xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert228xBlock3_0Ok : checkNodesBT cert228xW cert228xG cert228xMask cert228xBlock3_0Pools cert228xAutos cert228xEmpty 3 cert228xBlock3_0 = true := by decide +kernel
lemma cert228xBlock3_0Mem : ∀ ns ∈ cert228xBlock3_0, Impossible cert228xG 3 (nodeValsBT cert228xW ns).toFinset := checkNodesBT_mem (by decide) cert228xPairs cert228xWOk (buildPoolsBT_sound cert228xSlicesOk) cert228xAutosOk cert228xEmptyOk cert228xBlock3_0Ok
def cert228xNodes3 : List NodeSpec := cert228xBlock3_0
def cert228xBucket3 : BT (List (List Nat)) := buildBucketsBT cert228xW cert228xNodes3
lemma cert228xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert228xG 3 xs.toFinset) cert228xBucket3 := buildBucketsBT_of_mem cert228xBlock3_0Mem
lemma cert228xBound : Lower cert228xR cert228xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 2,128,132),(VAR 5,1,33),(VAR 7,4,132)]) (by decide +kernel) cert228xBucket3Ok (by decide +kernel)
def cert227xR : List Nat := varsOf 189
def cert227xG : Nat := 0xfffffffffff0f0f0fffffffffff0f0f0ffaaffaaff000000ffaaffaaff000000
def cert227xPos : List Nat := [24,24,25,25,28,28,33,33,37,37,40,40,49,49,132,132,133,133,140,140,148,148,152,152,160,160]
def cert227xNeg : List Nat := [8,16,9,17,12,20,1,32,5,36,8,32,17,48,4,128,5,129,12,136,20,144,136,144,32,128]
def cert227xMask : Nat := fullMask 26
def cert227xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x333cc,0x3114c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3fc330,0x154330),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcc0c3f,0x4c0415),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf0303f,0xb0302a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3003fc0,0x1002a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2ea8000)]
def cert227xSteps : List (Nat × Nat × Nat) := [(3,0,4)]
def cert227xW : BT Decor := buildWiresBT 3 cert227xBase cert227xSteps
def cert227xAutoList : List (List (Nat × Nat)) := [[]]
def cert227xAutos : BT (List (Nat × Nat)) := btOfList 1 cert227xAutoList
lemma cert227xPairs : goodPairs cert227xG cert227xPos cert227xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert227xBaseOk : ∀ x ∈ cert227xBase, faithful cert227xPos cert227xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert227xWOk : btAll (fun x => faithful cert227xPos cert227xNeg x ∧ x.1 < 2^256) cert227xW := buildWiresBT_faithful cert227xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert227xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert227xG = cert227xG) cert227xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert227xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 132 0,4),some (subcubeFast 128 4,4),some (subcubeFast 24 0,4),some (subcubeFast 17 0,4),some (subcubeFast 8 16,4)]
def cert227xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert227xSliceList
lemma cert227xSlice0 : Slice cert227xR cert227xG (subcubeFast 132 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert225xR) (qGoal := cert225xG) (by decide +kernel) cert225xBound
lemma cert227xSlice1 : Slice cert227xR cert227xG (subcubeFast 128 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert225xR) (qGoal := cert225xG) (by decide +kernel) cert225xBound
lemma cert227xSlice2 : Slice cert227xR cert227xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert228xR) (qGoal := cert228xG) (by decide +kernel) cert228xBound
lemma cert227xSlice3 : Slice cert227xR cert227xG (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert77xR) (qGoal := cert77xG) (by decide +kernel) cert77xBound
lemma cert227xSlice4 : Slice cert227xR cert227xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert228xR) (qGoal := cert228xG) (by decide +kernel) cert228xBound
lemma cert227xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert227xR cert227xG p.1 p.2) cert227xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert227xR cert227xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert227xSlice0) (forall_cons (fun _ h => by cases h; exact cert227xSlice1) (forall_cons (fun _ h => by cases h; exact cert227xSlice2) (forall_cons (fun _ h => by cases h; exact cert227xSlice3) (forall_cons (fun _ h => by cases h; exact cert227xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert227xEmpty : BT (List (List Nat)) := BT.empty
lemma cert227xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert227xG (5 - 1) xs.toFinset) cert227xEmpty := trivial
def cert227xBlock5_0Specs : List PoolSpec := []
def cert227xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert227xW cert227xR cert227xSlices cert227xBlock5_0Specs
def cert227xBlock5_0 : List NodeSpec := [([6,1,2,3,4,5],[],[])]
lemma cert227xBlock5_0Ok : checkNodesBT cert227xW cert227xG cert227xMask cert227xBlock5_0Pools cert227xAutos cert227xEmpty 5 cert227xBlock5_0 = true := by decide +kernel
lemma cert227xBlock5_0Mem : ∀ ns ∈ cert227xBlock5_0, Impossible cert227xG 5 (nodeValsBT cert227xW ns).toFinset := checkNodesBT_mem (by decide) cert227xPairs cert227xWOk (buildPoolsBT_sound cert227xSlicesOk) cert227xAutosOk cert227xEmptyOk cert227xBlock5_0Ok
def cert227xNodes5 : List NodeSpec := cert227xBlock5_0
def cert227xBucket5 : BT (List (List Nat)) := buildBucketsBT cert227xW cert227xNodes5
lemma cert227xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert227xG 5 xs.toFinset) cert227xBucket5 := buildBucketsBT_of_mem cert227xBlock5_0Mem
def cert227xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert227xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert227xW cert227xR cert227xSlices cert227xBlock6_0Specs
def cert227xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert227xBlock6_0Ok : checkNodesBT cert227xW cert227xG cert227xMask cert227xBlock6_0Pools cert227xAutos cert227xBucket5 6 cert227xBlock6_0 = true := by decide +kernel
lemma cert227xBlock6_0Mem : ∀ ns ∈ cert227xBlock6_0, Impossible cert227xG 6 (nodeValsBT cert227xW ns).toFinset := checkNodesBT_mem (by decide) cert227xPairs cert227xWOk (buildPoolsBT_sound cert227xSlicesOk) cert227xAutosOk cert227xBucket5Ok cert227xBlock6_0Ok
def cert227xNodes6 : List NodeSpec := cert227xBlock6_0
def cert227xBucket6 : BT (List (List Nat)) := buildBucketsBT cert227xW cert227xNodes6
lemma cert227xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert227xG 6 xs.toFinset) cert227xBucket6 := buildBucketsBT_of_mem cert227xBlock6_0Mem
lemma cert227xBound : Lower cert227xR cert227xG 7 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 2,128,132),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,1,33),(VAR 7,4,132)]) (by decide +kernel) cert227xBucket6Ok (by decide +kernel)
def cert230xR : List Nat := varsOf 198
def cert230xG : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0cccccccccccccccc0000000000000000
def cert230xPos : List Nat := [66,66,70,70,132,134,192,192]
def cert230xNeg : List Nat := [2,64,6,68,4,6,64,128]
def cert230xMask : Nat := fullMask 8
def cert230xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2f,0x25),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert230xSteps : List (Nat × Nat × Nat) := []
def cert230xW : BT Decor := buildWiresBT 2 cert230xBase cert230xSteps
def cert230xAutoList : List (List (Nat × Nat)) := [[]]
def cert230xAutos : BT (List (Nat × Nat)) := btOfList 1 cert230xAutoList
lemma cert230xPairs : goodPairs cert230xG cert230xPos cert230xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert230xBaseOk : ∀ x ∈ cert230xBase, faithful cert230xPos cert230xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert230xWOk : btAll (fun x => faithful cert230xPos cert230xNeg x ∧ x.1 < 2^256) cert230xW := buildWiresBT_faithful cert230xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert230xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert230xG = cert230xG) cert230xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert230xSliceList : List (Option (Nat × Nat)) := []
def cert230xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert230xSliceList
lemma cert230xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert230xR cert230xG p.1 p.2) cert230xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert230xR cert230xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert230xEmpty : BT (List (List Nat)) := BT.empty
lemma cert230xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert230xG (3 - 1) xs.toFinset) cert230xEmpty := trivial
def cert230xBlock3_0Specs : List PoolSpec := []
def cert230xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert230xW cert230xR cert230xSlices cert230xBlock3_0Specs
def cert230xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert230xBlock3_0Ok : checkNodesBT cert230xW cert230xG cert230xMask cert230xBlock3_0Pools cert230xAutos cert230xEmpty 3 cert230xBlock3_0 = true := by decide +kernel
lemma cert230xBlock3_0Mem : ∀ ns ∈ cert230xBlock3_0, Impossible cert230xG 3 (nodeValsBT cert230xW ns).toFinset := checkNodesBT_mem (by decide) cert230xPairs cert230xWOk (buildPoolsBT_sound cert230xSlicesOk) cert230xAutosOk cert230xEmptyOk cert230xBlock3_0Ok
def cert230xNodes3 : List NodeSpec := cert230xBlock3_0
def cert230xBucket3 : BT (List (List Nat)) := buildBucketsBT cert230xW cert230xNodes3
lemma cert230xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert230xG 3 xs.toFinset) cert230xBucket3 := buildBucketsBT_of_mem cert230xBlock3_0Mem
lemma cert230xBound : Lower cert230xR cert230xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 2,128,132),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert230xBucket3Ok (by decide +kernel)
def cert229xR : List Nat := varsOf 222
def cert229xG : Nat := 0xfffffffffffffffffff0f0f0fff0f0f0ffffccccffffccccff000000ff000000
def cert229xPos : List Nat := [24,24,26,26,28,28,66,66,70,70,74,74,80,80,132,132,134,134,140,140,148,148,152,152,192,192]
def cert229xNeg : List Nat := [8,16,10,18,12,20,2,64,6,68,10,72,16,64,4,128,6,130,12,136,20,144,136,144,64,128]
def cert229xMask : Nat := fullMask 26
def cert229xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x30fcc,0x3054c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3fc330,0x154330),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcc0c3f,0x4c0c15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf0303f,0xb0102a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3003fc0,0x1002a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2ea8000)]
def cert229xSteps : List (Nat × Nat × Nat) := [(3,0,4)]
def cert229xW : BT Decor := buildWiresBT 3 cert229xBase cert229xSteps
def cert229xAutoList : List (List (Nat × Nat)) := [[]]
def cert229xAutos : BT (List (Nat × Nat)) := btOfList 1 cert229xAutoList
lemma cert229xPairs : goodPairs cert229xG cert229xPos cert229xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert229xBaseOk : ∀ x ∈ cert229xBase, faithful cert229xPos cert229xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert229xWOk : btAll (fun x => faithful cert229xPos cert229xNeg x ∧ x.1 < 2^256) cert229xW := buildWiresBT_faithful cert229xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert229xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert229xG = cert229xG) cert229xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert229xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 132 0,4),some (subcubeFast 128 4,4),some (subcubeFast 24 0,4),some (subcubeFast 16 8,4),some (subcubeFast 10 0,4)]
def cert229xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert229xSliceList
lemma cert229xSlice0 : Slice cert229xR cert229xG (subcubeFast 132 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert226xR) (qGoal := cert226xG) (by decide +kernel) cert226xBound
lemma cert229xSlice1 : Slice cert229xR cert229xG (subcubeFast 128 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert226xR) (qGoal := cert226xG) (by decide +kernel) cert226xBound
lemma cert229xSlice2 : Slice cert229xR cert229xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert230xR) (qGoal := cert230xG) (by decide +kernel) cert230xBound
lemma cert229xSlice3 : Slice cert229xR cert229xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert230xR) (qGoal := cert230xG) (by decide +kernel) cert230xBound
lemma cert229xSlice4 : Slice cert229xR cert229xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert79xR) (qGoal := cert79xG) (by decide +kernel) cert79xBound
lemma cert229xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert229xR cert229xG p.1 p.2) cert229xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert229xR cert229xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert229xSlice0) (forall_cons (fun _ h => by cases h; exact cert229xSlice1) (forall_cons (fun _ h => by cases h; exact cert229xSlice2) (forall_cons (fun _ h => by cases h; exact cert229xSlice3) (forall_cons (fun _ h => by cases h; exact cert229xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert229xEmpty : BT (List (List Nat)) := BT.empty
lemma cert229xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert229xG (5 - 1) xs.toFinset) cert229xEmpty := trivial
def cert229xBlock5_0Specs : List PoolSpec := []
def cert229xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert229xW cert229xR cert229xSlices cert229xBlock5_0Specs
def cert229xBlock5_0 : List NodeSpec := [([6,1,2,3,4,5],[],[])]
lemma cert229xBlock5_0Ok : checkNodesBT cert229xW cert229xG cert229xMask cert229xBlock5_0Pools cert229xAutos cert229xEmpty 5 cert229xBlock5_0 = true := by decide +kernel
lemma cert229xBlock5_0Mem : ∀ ns ∈ cert229xBlock5_0, Impossible cert229xG 5 (nodeValsBT cert229xW ns).toFinset := checkNodesBT_mem (by decide) cert229xPairs cert229xWOk (buildPoolsBT_sound cert229xSlicesOk) cert229xAutosOk cert229xEmptyOk cert229xBlock5_0Ok
def cert229xNodes5 : List NodeSpec := cert229xBlock5_0
def cert229xBucket5 : BT (List (List Nat)) := buildBucketsBT cert229xW cert229xNodes5
lemma cert229xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert229xG 5 xs.toFinset) cert229xBucket5 := buildBucketsBT_of_mem cert229xBlock5_0Mem
def cert229xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert229xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert229xW cert229xR cert229xSlices cert229xBlock6_0Specs
def cert229xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert229xBlock6_0Ok : checkNodesBT cert229xW cert229xG cert229xMask cert229xBlock6_0Pools cert229xAutos cert229xBucket5 6 cert229xBlock6_0 = true := by decide +kernel
lemma cert229xBlock6_0Mem : ∀ ns ∈ cert229xBlock6_0, Impossible cert229xG 6 (nodeValsBT cert229xW ns).toFinset := checkNodesBT_mem (by decide) cert229xPairs cert229xWOk (buildPoolsBT_sound cert229xSlicesOk) cert229xAutosOk cert229xBucket5Ok cert229xBlock6_0Ok
def cert229xNodes6 : List NodeSpec := cert229xBlock6_0
def cert229xBucket6 : BT (List (List Nat)) := buildBucketsBT cert229xW cert229xNodes6
lemma cert229xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert229xG 6 xs.toFinset) cert229xBucket6 := buildBucketsBT_of_mem cert229xBlock6_0Mem
lemma cert229xBound : Lower cert229xR cert229xG 7 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 2,128,132),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert229xBucket6Ok (by decide +kernel)
def cert232xR : List Nat := varsOf 225
def cert232xG : Nat := 0xffffffffffffffffffffffff00000000aaaaaaaa00000000aaaaaaaa00000000
def cert232xPos : List Nat := [33,33,97,97,160,160,193]
def cert232xNeg : List Nat := [1,32,65,96,32,128,65]
def cert232xMask : Nat := fullMask 7
def cert232xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert232xSteps : List (Nat × Nat × Nat) := []
def cert232xW : BT Decor := buildWiresBT 2 cert232xBase cert232xSteps
def cert232xAutoList : List (List (Nat × Nat)) := [[]]
def cert232xAutos : BT (List (Nat × Nat)) := btOfList 1 cert232xAutoList
lemma cert232xPairs : goodPairs cert232xG cert232xPos cert232xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert232xBaseOk : ∀ x ∈ cert232xBase, faithful cert232xPos cert232xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert232xWOk : btAll (fun x => faithful cert232xPos cert232xNeg x ∧ x.1 < 2^256) cert232xW := buildWiresBT_faithful cert232xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert232xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert232xG = cert232xG) cert232xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert232xSliceList : List (Option (Nat × Nat)) := []
def cert232xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert232xSliceList
lemma cert232xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert232xR cert232xG p.1 p.2) cert232xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert232xR cert232xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert232xEmpty : BT (List (List Nat)) := BT.empty
lemma cert232xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert232xG (3 - 1) xs.toFinset) cert232xEmpty := trivial
def cert232xBlock3_0Specs : List PoolSpec := []
def cert232xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert232xW cert232xR cert232xSlices cert232xBlock3_0Specs
def cert232xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert232xBlock3_0Ok : checkNodesBT cert232xW cert232xG cert232xMask cert232xBlock3_0Pools cert232xAutos cert232xEmpty 3 cert232xBlock3_0 = true := by decide +kernel
lemma cert232xBlock3_0Mem : ∀ ns ∈ cert232xBlock3_0, Impossible cert232xG 3 (nodeValsBT cert232xW ns).toFinset := checkNodesBT_mem (by decide) cert232xPairs cert232xWOk (buildPoolsBT_sound cert232xSlicesOk) cert232xAutosOk cert232xEmptyOk cert232xBlock3_0Ok
def cert232xNodes3 : List NodeSpec := cert232xBlock3_0
def cert232xBucket3 : BT (List (List Nat)) := buildBucketsBT cert232xW cert232xNodes3
lemma cert232xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert232xG 3 xs.toFinset) cert232xBucket3 := buildBucketsBT_of_mem cert232xBlock3_0Mem
lemma cert232xBound : Lower cert232xR cert232xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 5,1,33),(VAR 6,128,192),(VAR 7,32,160)]) (by decide +kernel) cert232xBucket3Ok (by decide +kernel)
def cert231xR : List Nat := varsOf 231
def cert231xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0eeeeeeeeccccccccaaaaaaaa00000000
def cert231xPos : List Nat := [33,33,35,35,37,37,66,66,67,67,70,70,97,97,98,98,132,132,133,133,134,134,160,160,192,192]
def cert231xNeg : List Nat := [1,32,3,34,5,36,2,64,3,65,6,68,65,96,34,96,4,128,5,129,6,130,32,128,64,128]
def cert231xMask : Nat := fullMask 26
def cert231xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc333f,0xc1315),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x30cfcc,0x30454c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f0c30,0x150c30),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xc0f03f,0x40e02a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x300ffc0,0x100ba80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert231xSteps : List (Nat × Nat × Nat) := [(3,2,5)]
def cert231xW : BT Decor := buildWiresBT 3 cert231xBase cert231xSteps
def cert231xAutoList : List (List (Nat × Nat)) := [[]]
def cert231xAutos : BT (List (Nat × Nat)) := btOfList 1 cert231xAutoList
lemma cert231xPairs : goodPairs cert231xG cert231xPos cert231xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert231xBaseOk : ∀ x ∈ cert231xBase, faithful cert231xPos cert231xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert231xWOk : btAll (fun x => faithful cert231xPos cert231xNeg x ∧ x.1 < 2^256) cert231xW := buildWiresBT_faithful cert231xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert231xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert231xG = cert231xG) cert231xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert231xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 66 0,4),some (subcubeFast 64 2,4),some (subcubeFast 33 0,4),some (subcubeFast 32 1,4),some (subcubeFast 6 0,4)]
def cert231xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert231xSliceList
lemma cert231xSlice0 : Slice cert231xR cert231xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert228xR) (qGoal := cert228xG) (by decide +kernel) cert228xBound
lemma cert231xSlice1 : Slice cert231xR cert231xG (subcubeFast 64 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert228xR) (qGoal := cert228xG) (by decide +kernel) cert228xBound
lemma cert231xSlice2 : Slice cert231xR cert231xG (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert230xR) (qGoal := cert230xG) (by decide +kernel) cert230xBound
lemma cert231xSlice3 : Slice cert231xR cert231xG (subcubeFast 32 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert230xR) (qGoal := cert230xG) (by decide +kernel) cert230xBound
lemma cert231xSlice4 : Slice cert231xR cert231xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert232xR) (qGoal := cert232xG) (by decide +kernel) cert232xBound
lemma cert231xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert231xR cert231xG p.1 p.2) cert231xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert231xR cert231xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert231xSlice0) (forall_cons (fun _ h => by cases h; exact cert231xSlice1) (forall_cons (fun _ h => by cases h; exact cert231xSlice2) (forall_cons (fun _ h => by cases h; exact cert231xSlice3) (forall_cons (fun _ h => by cases h; exact cert231xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert231xEmpty : BT (List (List Nat)) := BT.empty
lemma cert231xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert231xG (5 - 1) xs.toFinset) cert231xEmpty := trivial
def cert231xBlock5_0Specs : List PoolSpec := []
def cert231xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert231xW cert231xR cert231xSlices cert231xBlock5_0Specs
def cert231xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert231xBlock5_0Ok : checkNodesBT cert231xW cert231xG cert231xMask cert231xBlock5_0Pools cert231xAutos cert231xEmpty 5 cert231xBlock5_0 = true := by decide +kernel
lemma cert231xBlock5_0Mem : ∀ ns ∈ cert231xBlock5_0, Impossible cert231xG 5 (nodeValsBT cert231xW ns).toFinset := checkNodesBT_mem (by decide) cert231xPairs cert231xWOk (buildPoolsBT_sound cert231xSlicesOk) cert231xAutosOk cert231xEmptyOk cert231xBlock5_0Ok
def cert231xNodes5 : List NodeSpec := cert231xBlock5_0
def cert231xBucket5 : BT (List (List Nat)) := buildBucketsBT cert231xW cert231xNodes5
lemma cert231xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert231xG 5 xs.toFinset) cert231xBucket5 := buildBucketsBT_of_mem cert231xBlock5_0Mem
def cert231xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert231xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert231xW cert231xR cert231xSlices cert231xBlock6_0Specs
def cert231xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert231xBlock6_0Ok : checkNodesBT cert231xW cert231xG cert231xMask cert231xBlock6_0Pools cert231xAutos cert231xBucket5 6 cert231xBlock6_0 = true := by decide +kernel
lemma cert231xBlock6_0Mem : ∀ ns ∈ cert231xBlock6_0, Impossible cert231xG 6 (nodeValsBT cert231xW ns).toFinset := checkNodesBT_mem (by decide) cert231xPairs cert231xWOk (buildPoolsBT_sound cert231xSlicesOk) cert231xAutosOk cert231xBucket5Ok cert231xBlock6_0Ok
def cert231xNodes6 : List NodeSpec := cert231xBlock6_0
def cert231xBucket6 : BT (List (List Nat)) := buildBucketsBT cert231xW cert231xNodes6
lemma cert231xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert231xG 6 xs.toFinset) cert231xBucket6 := buildBucketsBT_of_mem cert231xBlock6_0Mem
lemma cert231xBound : Lower cert231xR cert231xG 7 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 1,64,66),(VAR 2,128,132),(VAR 5,1,33),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert231xBucket6Ok (by decide +kernel)
def cert233xR := varsOf 237
def cert233xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffaaffaa00000000ffaaffaa00000000
lemma cert233xBound : Lower cert233xR cert233xG 6 := lift_of (z := 72) (o := 0) (essPairs := [(VAR 3,32,40),(VAR 6,128,192)]) (by decide +kernel) cert228xBound
def cert234xR := varsOf 237
def cert234xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffaaffaa00000000
lemma cert234xBound : Lower cert234xR cert234xG 6 := lift_of (z := 72) (o := 0) (essPairs := [(VAR 3,32,40),(VAR 6,0,64)]) (by decide +kernel) cert228xBound
def cert235xR := varsOf 246
def cert235xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffccccffffcccc0000000000000000
lemma cert235xBound : Lower cert235xR cert235xG 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,64,80),(VAR 5,128,160)]) (by decide +kernel) cert230xBound
def cert236xR := varsOf 246
def cert236xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffccccffffffff00000000
lemma cert236xBound : Lower cert236xR cert236xG 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,64,80),(VAR 5,0,32)]) (by decide +kernel) cert230xBound
def cert237xR := varsOf 237
def cert237xG : Nat := 0xfffffffffffffffffffffffffff0fff0ffffffffffffffffffaaffaaff00ff00
lemma cert237xBound : Lower cert237xR cert237xG 6 := lift_of (z := 72) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 6,0,64)]) (by decide +kernel) cert228xBound
def cert238xR := varsOf 246
def cert238xG : Nat := 0xfffffffffffffffffffffffffffff0f0ffffffffffffccccffffffffffff0000
lemma cert238xBound : Lower cert238xR cert238xG 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 5,0,32)]) (by decide +kernel) cert230xBound
def cert239xR := varsOf 250
def cert239xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffccccffffffffff000000
lemma cert239xBound : Lower cert239xR cert239xG 6 := lift_of (z := 160) (o := 0) (essPairs := [(VAR 5,0,32),(VAR 7,0,128)]) (by decide +kernel) cert226xBound
def cert240xR := varsOf 249
def cert240xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffaaffaaff000000
lemma cert240xBound : Lower cert240xR cert240xG 6 := lift_of (z := 192) (o := 0) (essPairs := [(VAR 6,0,64),(VAR 7,0,128)]) (by decide +kernel) cert225xBound
def cert223xR : List Nat := varsOf 255
def cert223xG : Nat := 0xfffffffffffffffffffffffffff0f0f0ffffffeeffffccccffaaffaaff000000
def cert223xPos : List Nat := [24,24,25,25,26,27,27,28,29,30,33,33,33,33,33,33,35,35,37,37,39,40,40,40,41,42,42,44,44,49,49,51,53,56,66,66,66,66,66,67,67,70,70,71,74,74,75,78,80,80,80,81,81,82,84,84,88,97,97,98,98,101,102,104,104,108,112,112,116,132,132,132,132,133,133,134,134,135,140,140,141,142,148,148,149,150,152,152,153,153,154,154,160,160,161,162,162,164,168,176,176,192,192,193,193,194,196,200,200,208,224]
def cert223xNeg : List Nat := [8,16,9,17,10,11,19,12,21,14,1,9,17,32,65,129,3,34,5,36,7,0,8,32,9,10,34,12,36,17,48,19,21,48,2,10,18,64,130,3,65,6,68,7,10,72,11,14,0,16,64,17,65,18,20,68,72,65,96,34,96,69,38,72,96,100,48,96,100,4,12,20,128,5,129,6,130,7,12,136,13,14,20,144,21,22,136,144,137,145,138,146,32,128,129,34,130,36,136,48,144,64,128,65,129,130,68,72,136,144,96]
def cert223xMask : Nat := fullMask 111
def cert223xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1804311260026184981e11ffd6c,0x1804311260022184981a115dd6c),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2018c2238005820fffc86130270,0x2018c2238004820dadc86130270),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x402003ffff260c08e01181c0380,0x40200376af260c08e01181c0380),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x18040fc3c0038100f0021fe003ff,0x18040543c0408100f0080b400ab5),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x20180ffc001c01ff0003e00003ff,0x20180abc0084006a0013e000114a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x401ff000001ffe000003fffffc00,0x400a9000001f5c000002548a2000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fe00000001ffffffffc00000000,0x4ca00000001bb794252000004000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fffffffffe00000000000000000,0x33556fc895000000004000008000)]
def cert223xSteps : List (Nat × Nat × Nat) := [(1,0,3),(3,1,6),(1,9,7),(3,2,7),(1,11,9),(2,8,7),(1,1,7),(1,2,6),(1,11,6),(1,3,6),(1,6,7),(3,0,5),(1,19,3),(1,19,7),(1,1,4),(1,11,19),(2,22,7),(1,9,4),(3,4,14),(1,4,6),(1,4,7),(1,0,7),(3,3,29),(1,2,5),(1,11,5),(1,4,5),(1,5,7),(1,3,5),(1,3,7),(3,4,17),(2,31,6),(3,3,33),(3,5,15),(1,5,6),(1,32,6),(2,32,6),(3,5,16),(2,35,6),(2,35,7),(3,5,17),(2,17,7),(3,5,36),(3,6,36),(2,33,6),(2,33,7),(3,5,27),(2,27,7),(3,5,28),(3,6,28),(1,2,41),(0,57,7),(1,41,7),(2,41,7),(3,6,34),(3,5,18)]
def cert223xW : BT Decor := buildWiresBT 6 cert223xBase cert223xSteps
def cert223xAutoList : List (List (Nat × Nat)) := [[]]
def cert223xAutos : BT (List (Nat × Nat)) := btOfList 1 cert223xAutoList
lemma cert223xPairs : goodPairs cert223xG cert223xPos cert223xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert223xBaseOk : ∀ x ∈ cert223xBase, faithful cert223xPos cert223xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert223xWOk : btAll (fun x => faithful cert223xPos cert223xNeg x ∧ x.1 < 2^256) cert223xW := buildWiresBT_faithful cert223xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert223xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert223xG = cert223xG) cert223xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert223xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 7 0,7),some (subcubeFast 132 0,7),some (subcubeFast 128 4,7),some (subcubeFast 66 0,7),some (subcubeFast 64 2,7),some (subcubeFast 33 0,7),some (subcubeFast 32 1,7),some (subcubeFast 24 0,7),some (subcubeFast 18 0,6),some (subcubeFast 16 2,6),some (subcubeFast 9 0,6),some (subcubeFast 8 1,6),some (subcubeFast 2 16,6),some (subcubeFast 1 8,6),some (subcubeFast 0 5,6),some (subcubeFast 0 9,6),some (subcubeFast 0 6,6),some (subcubeFast 0 18,6)]
def cert223xSlices : BT (Option (Nat × Nat)) := btOfList 5 cert223xSliceList
lemma cert223xSlice0 : Slice cert223xR cert223xG (subcubeFast 7 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert73xR) (qGoal := cert73xG) (by decide +kernel) cert73xBound
lemma cert223xSlice1 : Slice cert223xR cert223xG (subcubeFast 132 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert224xR) (qGoal := cert224xG) (by decide +kernel) cert224xBound
lemma cert223xSlice2 : Slice cert223xR cert223xG (subcubeFast 128 4) 7 := slice_fast_direct (zDead := 0) (qRoots := cert224xR) (qGoal := cert224xG) (by decide +kernel) cert224xBound
lemma cert223xSlice3 : Slice cert223xR cert223xG (subcubeFast 66 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert227xR) (qGoal := cert227xG) (by decide +kernel) cert227xBound
lemma cert223xSlice4 : Slice cert223xR cert223xG (subcubeFast 64 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert227xR) (qGoal := cert227xG) (by decide +kernel) cert227xBound
lemma cert223xSlice5 : Slice cert223xR cert223xG (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert229xR) (qGoal := cert229xG) (by decide +kernel) cert229xBound
lemma cert223xSlice6 : Slice cert223xR cert223xG (subcubeFast 32 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert229xR) (qGoal := cert229xG) (by decide +kernel) cert229xBound
lemma cert223xSlice7 : Slice cert223xR cert223xG (subcubeFast 24 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert231xR) (qGoal := cert231xG) (by decide +kernel) cert231xBound
lemma cert223xSlice8 : Slice cert223xR cert223xG (subcubeFast 18 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert233xR) (qGoal := cert233xG) (by decide +kernel) cert233xBound
lemma cert223xSlice9 : Slice cert223xR cert223xG (subcubeFast 16 2) 6 := slice_fast_direct (zDead := 0) (qRoots := cert234xR) (qGoal := cert234xG) (by decide +kernel) cert234xBound
lemma cert223xSlice10 : Slice cert223xR cert223xG (subcubeFast 9 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert235xR) (qGoal := cert235xG) (by decide +kernel) cert235xBound
lemma cert223xSlice11 : Slice cert223xR cert223xG (subcubeFast 8 1) 6 := slice_fast_direct (zDead := 0) (qRoots := cert236xR) (qGoal := cert236xG) (by decide +kernel) cert236xBound
lemma cert223xSlice12 : Slice cert223xR cert223xG (subcubeFast 2 16) 6 := slice_fast_direct (zDead := 0) (qRoots := cert237xR) (qGoal := cert237xG) (by decide +kernel) cert237xBound
lemma cert223xSlice13 : Slice cert223xR cert223xG (subcubeFast 1 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert238xR) (qGoal := cert238xG) (by decide +kernel) cert238xBound
lemma cert223xSlice14 : Slice cert223xR cert223xG (subcubeFast 0 5) 6 := slice_fast_direct (zDead := 0) (qRoots := cert239xR) (qGoal := cert239xG) (by decide +kernel) cert239xBound
lemma cert223xSlice15 : Slice cert223xR cert223xG (subcubeFast 0 9) 6 := slice_fast_direct (zDead := 0) (qRoots := cert238xR) (qGoal := cert238xG) (by decide +kernel) cert238xBound
lemma cert223xSlice16 : Slice cert223xR cert223xG (subcubeFast 0 6) 6 := slice_fast_direct (zDead := 0) (qRoots := cert240xR) (qGoal := cert240xG) (by decide +kernel) cert240xBound
lemma cert223xSlice17 : Slice cert223xR cert223xG (subcubeFast 0 18) 6 := slice_fast_direct (zDead := 0) (qRoots := cert237xR) (qGoal := cert237xG) (by decide +kernel) cert237xBound
lemma cert223xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert223xR cert223xG p.1 p.2) cert223xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert223xR cert223xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert223xSlice0) (forall_cons (fun _ h => by cases h; exact cert223xSlice1) (forall_cons (fun _ h => by cases h; exact cert223xSlice2) (forall_cons (fun _ h => by cases h; exact cert223xSlice3) (forall_cons (fun _ h => by cases h; exact cert223xSlice4) (forall_cons (fun _ h => by cases h; exact cert223xSlice5) (forall_cons (fun _ h => by cases h; exact cert223xSlice6) (forall_cons (fun _ h => by cases h; exact cert223xSlice7) (forall_cons (fun _ h => by cases h; exact cert223xSlice8) (forall_cons (fun _ h => by cases h; exact cert223xSlice9) (forall_cons (fun _ h => by cases h; exact cert223xSlice10) (forall_cons (fun _ h => by cases h; exact cert223xSlice11) (forall_cons (fun _ h => by cases h; exact cert223xSlice12) (forall_cons (fun _ h => by cases h; exact cert223xSlice13) (forall_cons (fun _ h => by cases h; exact cert223xSlice14) (forall_cons (fun _ h => by cases h; exact cert223xSlice15) (forall_cons (fun _ h => by cases h; exact cert223xSlice16) (forall_cons (fun _ h => by cases h; exact cert223xSlice17) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))
def cert223xEmpty : BT (List (List Nat)) := BT.empty
lemma cert223xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert223xG (6 - 1) xs.toFinset) cert223xEmpty := trivial
def cert223xBlock6_0Specs : List PoolSpec := []
def cert223xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock6_0Specs
def cert223xBlock6_0 : List NodeSpec := [([9,23,3,4,5,6,7],[],[]),([12,19,3,4,5,6,7],[],[]),([12,3,8,4,5,6,7],[],[])]
lemma cert223xBlock6_0Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock6_0Pools cert223xAutos cert223xEmpty 6 cert223xBlock6_0 = true := by decide +kernel
lemma cert223xBlock6_0Mem : ∀ ns ∈ cert223xBlock6_0, Impossible cert223xG 6 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xEmptyOk cert223xBlock6_0Ok
def cert223xBlock6_1Specs : List PoolSpec := []
def cert223xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock6_1Specs
def cert223xBlock6_1 : List NodeSpec := [([23,3,4,22,5,6,7],[],[])]
lemma cert223xBlock6_1Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock6_1Pools cert223xAutos cert223xEmpty 6 cert223xBlock6_1 = true := by decide +kernel
lemma cert223xBlock6_1Mem : ∀ ns ∈ cert223xBlock6_1, Impossible cert223xG 6 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xEmptyOk cert223xBlock6_1Ok
def cert223xNodes6 : List NodeSpec := cert223xBlock6_0 ++ cert223xBlock6_1
def cert223xBucket6 : BT (List (List Nat)) := buildBucketsBT cert223xW cert223xNodes6
lemma cert223xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert223xG 6 xs.toFinset) cert223xBucket6 := buildBucketsBT_of_mem (forall_append cert223xBlock6_0Mem cert223xBlock6_1Mem)
def cert223xBlock7_0Specs : List PoolSpec := [(7,[(2,8,7)])]
def cert223xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_0Specs
def cert223xBlock7_0 : List NodeSpec := [([13,9,2,3,4,5,6,7],[],[]),([13,1,2,4,5,6,17,7],[0],[]),([24,19,2,3,4,5,6,7],[],[])]
lemma cert223xBlock7_0Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_0Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_0 = true := by decide +kernel
lemma cert223xBlock7_0Mem : ∀ ns ∈ cert223xBlock7_0, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_0Ok
def cert223xBlock7_1Specs : List PoolSpec := [(7,[(2,22,7)])]
def cert223xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_1Specs
def cert223xBlock7_1 : List NodeSpec := [([24,0,2,3,5,33,6,7],[0],[]),([43,0,1,3,4,5,6,7],[],[]),([38,0,1,3,4,5,41,7],[],[])]
lemma cert223xBlock7_1Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_1Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_1 = true := by decide +kernel
lemma cert223xBlock7_1Mem : ∀ ns ∈ cert223xBlock7_1, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_1Ok
def cert223xBlock7_2Specs : List PoolSpec := []
def cert223xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_2Specs
def cert223xBlock7_2 : List NodeSpec := [([44,0,1,3,4,5,6,7],[],[]),([40,0,1,3,4,6,41,7],[],[]),([37,11,0,1,3,5,6,7],[],[])]
lemma cert223xBlock7_2Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_2Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_2 = true := by decide +kernel
lemma cert223xBlock7_2Mem : ∀ ns ∈ cert223xBlock7_2, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_2Ok
def cert223xBlock7_3Specs : List PoolSpec := []
def cert223xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_3Specs
def cert223xBlock7_3 : List NodeSpec := [([37,0,1,3,5,31,6,7],[],[]),([26,19,2,3,4,5,6,7],[],[]),([39,11,0,1,4,5,6,7],[],[])]
lemma cert223xBlock7_3Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_3Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_3 = true := by decide +kernel
lemma cert223xBlock7_3Mem : ∀ ns ∈ cert223xBlock7_3, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_3Ok
def cert223xBlock7_4Specs : List PoolSpec := []
def cert223xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_4Specs
def cert223xBlock7_4 : List NodeSpec := [([39,0,1,4,5,6,15,7],[],[]),([30,9,2,3,4,5,6,7],[],[]),([11,9,19,3,4,5,6,7],[],[0])]
lemma cert223xBlock7_4Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_4Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_4 = true := by decide +kernel
lemma cert223xBlock7_4Mem : ∀ ns ∈ cert223xBlock7_4, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_4Ok
def cert223xBlock7_5Specs : List PoolSpec := []
def cert223xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_5Specs
def cert223xBlock7_5 : List NodeSpec := [([11,9,3,8,4,5,6,7],[],[0]),([11,19,3,4,22,5,6,7],[],[0]),([11,0,3,4,25,5,6,7],[],[])]
lemma cert223xBlock7_5Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_5Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_5 = true := by decide +kernel
lemma cert223xBlock7_5Mem : ∀ ns ∈ cert223xBlock7_5, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_5Ok
def cert223xBlock7_6Specs : List PoolSpec := [(7,[(3,2,7)])]
def cert223xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_6Specs
def cert223xBlock7_6 : List NodeSpec := [([11,0,3,22,5,33,6,7],[0],[]),([11,1,3,20,4,5,6,7],[],[]),([11,1,8,4,5,6,17,7],[0],[])]
lemma cert223xBlock7_6Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_6Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_6 = true := by decide +kernel
lemma cert223xBlock7_6Mem : ∀ ns ∈ cert223xBlock7_6, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_6Ok
def cert223xBlock7_7Specs : List PoolSpec := []
def cert223xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_7Specs
def cert223xBlock7_7 : List NodeSpec := [([9,0,3,4,5,32,6,7],[],[]),([9,2,3,20,4,5,6,7],[],[]),([9,2,3,4,5,6,7,21],[],[])]
lemma cert223xBlock7_7Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_7Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_7 = true := by decide +kernel
lemma cert223xBlock7_7Mem : ∀ ns ∈ cert223xBlock7_7, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_7Ok
def cert223xBlock7_8Specs : List PoolSpec := [(1,[(3,1,6)]),(0,[(1,11,9)])]
def cert223xBlock7_8Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_8Specs
def cert223xBlock7_8 : List NodeSpec := [([12,0,3,4,5,6,7],[0,1],[0]),([19,1,3,4,5,6,16,7],[],[]),([19,2,3,4,25,5,6,7],[],[])]
lemma cert223xBlock7_8Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_8Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_8 = true := by decide +kernel
lemma cert223xBlock7_8Mem : ∀ ns ∈ cert223xBlock7_8, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_8Ok
def cert223xBlock7_9Specs : List PoolSpec := [(1,[(3,0,5)]),(0,[(1,11,19)]),(14,[]),(16,[]),(0,[(1,5,6),(0,57,7)])]
def cert223xBlock7_9Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock7_9Specs
def cert223xBlock7_9 : List NodeSpec := [([19,2,3,4,5,6,7,10],[],[]),([23,1,3,4,5,6,7],[0,1],[0]),([0,1,3,4,5,6,41,58],[2,3,4],[])]
lemma cert223xBlock7_9Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_9Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_9 = true := by decide +kernel
lemma cert223xBlock7_9Mem : ∀ ns ∈ cert223xBlock7_9, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_9Ok
def cert223xBlock7_10Specs : List PoolSpec := []
def cert223xBlock7_10Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_10Specs
def cert223xBlock7_10 : List NodeSpec := [([0,1,3,4,5,6,42,7],[],[]),([0,1,3,4,5,16,41,7],[],[]),([0,1,3,4,32,6,41,7],[],[])]
lemma cert223xBlock7_10Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_10Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_10 = true := by decide +kernel
lemma cert223xBlock7_10Mem : ∀ ns ∈ cert223xBlock7_10, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_10Ok
def cert223xBlock7_11Specs : List PoolSpec := []
def cert223xBlock7_11Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_11Specs
def cert223xBlock7_11 : List NodeSpec := [([0,3,4,25,5,31,6,7],[],[]),([0,3,4,22,5,32,6,7],[],[]),([1,3,20,4,5,6,15,7],[],[])]
lemma cert223xBlock7_11Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_11Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_11 = true := by decide +kernel
lemma cert223xBlock7_11Mem : ∀ ns ∈ cert223xBlock7_11, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_11Ok
def cert223xBlock7_12Specs : List PoolSpec := []
def cert223xBlock7_12Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_12Specs
def cert223xBlock7_12 : List NodeSpec := [([1,3,8,4,5,6,16,7],[],[]),([2,3,20,4,5,6,7,14],[],[]),([2,3,8,4,5,6,7,10],[],[])]
lemma cert223xBlock7_12Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_12Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_12 = true := by decide +kernel
lemma cert223xBlock7_12Mem : ∀ ns ∈ cert223xBlock7_12, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_12Ok
def cert223xBlock7_13Specs : List PoolSpec := []
def cert223xBlock7_13Pools : BT (Option BoundPool) := buildPoolsBT 1 cert223xW cert223xR cert223xSlices cert223xBlock7_13Specs
def cert223xBlock7_13 : List NodeSpec := [([2,3,4,25,5,6,7,29],[],[]),([2,3,4,22,5,6,7,21],[],[])]
lemma cert223xBlock7_13Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock7_13Pools cert223xAutos cert223xBucket6 7 cert223xBlock7_13 = true := by decide +kernel
lemma cert223xBlock7_13Mem : ∀ ns ∈ cert223xBlock7_13, Impossible cert223xG 7 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket6Ok cert223xBlock7_13Ok
def cert223xNodes7 : List NodeSpec := cert223xBlock7_0 ++ cert223xBlock7_1 ++ cert223xBlock7_2 ++ cert223xBlock7_3 ++ cert223xBlock7_4 ++ cert223xBlock7_5 ++ cert223xBlock7_6 ++ cert223xBlock7_7 ++ cert223xBlock7_8 ++ cert223xBlock7_9 ++ cert223xBlock7_10 ++ cert223xBlock7_11 ++ cert223xBlock7_12 ++ cert223xBlock7_13
def cert223xBucket7 : BT (List (List Nat)) := buildBucketsBT cert223xW cert223xNodes7
lemma cert223xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert223xG 7 xs.toFinset) cert223xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert223xBlock7_0Mem cert223xBlock7_1Mem) cert223xBlock7_2Mem) cert223xBlock7_3Mem) cert223xBlock7_4Mem) cert223xBlock7_5Mem) cert223xBlock7_6Mem) cert223xBlock7_7Mem) cert223xBlock7_8Mem) cert223xBlock7_9Mem) cert223xBlock7_10Mem) cert223xBlock7_11Mem) cert223xBlock7_12Mem) cert223xBlock7_13Mem)
def cert223xBlock8_0Specs : List PoolSpec := [(0,[]),(1,[(1,0,3)]),(2,[(1,0,3)]),(7,[(2,8,7)]),(10,[]),(6,[]),(0,[(2,8,7)]),(1,[(1,1,4)]),(2,[(1,1,4)]),(7,[(2,22,7)]),(8,[]),(4,[]),(0,[(2,22,7)]),(14,[])]
def cert223xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_0Specs
def cert223xBlock8_0 : List NodeSpec := [([13,1,2,3,4,5,6,7],[1,2,3,4,5,6],[0]),([24,0,2,3,4,5,6,7],[7,8,9,10,11,12],[0]),([46,0,1,2,3,4,5,6,7],[0,13],[])]
lemma cert223xBlock8_0Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_0Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_0 = true := by decide +kernel
lemma cert223xBlock8_0Mem : ∀ ns ∈ cert223xBlock8_0, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_0Ok
def cert223xBlock8_1Specs : List PoolSpec := [(0,[]),(14,[]),(16,[])]
def cert223xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert223xW cert223xR cert223xSlices cert223xBlock8_1Specs
def cert223xBlock8_1 : List NodeSpec := [([52,0,1,2,3,4,5,6,7],[0,1],[]),([48,0,1,2,3,4,5,6,7],[0,2],[]),([54,0,1,2,3,4,5,6,7],[0,2],[])]
lemma cert223xBlock8_1Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_1Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_1 = true := by decide +kernel
lemma cert223xBlock8_1Mem : ∀ ns ∈ cert223xBlock8_1, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_1Ok
def cert223xBlock8_2Specs : List PoolSpec := [(0,[]),(2,[]),(4,[(1,2,5)]),(4,[]),(0,[(2,31,6)]),(6,[(2,31,6)]),(14,[]),(6,[(2,35,6)]),(0,[(1,5,6),(2,41,7)])]
def cert223xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_2Specs
def cert223xBlock8_2 : List NodeSpec := [([60,0,1,2,3,4,5,6,7],[3,6,8],[]),([38,0,1,3,4,5,6,7],[1,2,4,5],[]),([45,0,1,2,3,4,5,6,7],[0,3,7],[])]
lemma cert223xBlock8_2Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_2Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_2 = true := by decide +kernel
lemma cert223xBlock8_2Mem : ∀ ns ∈ cert223xBlock8_2, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_2Ok
def cert223xBlock8_3Specs : List PoolSpec := [(0,[]),(4,[(1,4,5)]),(4,[]),(14,[]),(16,[]),(0,[(1,4,7),(3,6,28)])]
def cert223xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_3Specs
def cert223xBlock8_3 : List NodeSpec := [([51,0,1,2,3,4,5,6,7],[0,1],[]),([50,0,1,2,3,4,5,6,7],[0,2,3],[]),([56,0,1,2,3,4,5,6,7],[4,5],[])]
lemma cert223xBlock8_3Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_3Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_3 = true := by decide +kernel
lemma cert223xBlock8_3Mem : ∀ ns ∈ cert223xBlock8_3, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_3Ok
def cert223xBlock8_4Specs : List PoolSpec := [(0,[]),(6,[(1,2,6)]),(6,[(1,3,6)]),(2,[]),(0,[(3,5,15)]),(4,[(3,5,15)]),(16,[])]
def cert223xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_4Specs
def cert223xBlock8_4 : List NodeSpec := [([61,0,1,2,3,4,5,6,7],[0,6],[]),([40,0,1,3,4,5,6,7],[1,3,4,5],[]),([47,0,1,2,3,4,5,6,7],[0,2],[])]
lemma cert223xBlock8_4Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_4Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_4 = true := by decide +kernel
lemma cert223xBlock8_4Mem : ∀ ns ∈ cert223xBlock8_4, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_4Ok
def cert223xBlock8_5Specs : List PoolSpec := [(0,[]),(6,[]),(4,[]),(14,[]),(0,[(1,3,7),(3,5,36)]),(4,[(3,5,27)])]
def cert223xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_5Specs
def cert223xBlock8_5 : List NodeSpec := [([53,0,1,2,3,4,5,6,7],[0,1,5],[]),([49,0,1,2,3,4,5,6,7],[3,4],[]),([55,0,1,2,3,4,5,6,7],[0,2,3],[])]
lemma cert223xBlock8_5Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_5Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_5 = true := by decide +kernel
lemma cert223xBlock8_5Mem : ∀ ns ∈ cert223xBlock8_5, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_5Ok
def cert223xBlock8_6Specs : List PoolSpec := [(0,[]),(7,[(1,1,7)]),(15,[]),(4,[]),(1,[(3,4,14)]),(0,[(3,4,14)]),(2,[(3,4,14)]),(14,[]),(0,[(1,3,6),(3,4,17)]),(4,[(3,4,17)])]
def cert223xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_6Specs
def cert223xBlock8_6 : List NodeSpec := [([62,0,1,2,3,4,5,6,7],[0,7],[]),([37,0,1,2,3,5,6,7],[2,8,9],[0]),([26,0,2,3,4,5,6,7],[1,3,4,5,6],[0])]
lemma cert223xBlock8_6Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_6Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_6 = true := by decide +kernel
lemma cert223xBlock8_6Mem : ∀ ns ∈ cert223xBlock8_6, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_6Ok
def cert223xBlock8_7Specs : List PoolSpec := [(0,[]),(6,[]),(7,[(1,0,7)]),(1,[(3,1,6)]),(1,[(3,3,29)]),(0,[(3,3,29)]),(2,[(3,3,29)]),(4,[(3,2,7)]),(17,[]),(0,[(1,4,5),(3,3,33)]),(6,[(3,3,33)])]
def cert223xBlock8_7Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_7Specs
def cert223xBlock8_7 : List NodeSpec := [([39,0,1,2,4,5,6,7],[8,9,10],[0]),([30,1,2,3,4,5,6,7],[1,2,4,5,6],[0]),([11,9,0,3,4,5,6,7],[0,3,7],[0])]
lemma cert223xBlock8_7Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_7Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_7 = true := by decide +kernel
lemma cert223xBlock8_7Mem : ∀ ns ∈ cert223xBlock8_7, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_7Ok
def cert223xBlock8_8Specs : List PoolSpec := [(0,[]),(7,[(3,2,7)]),(6,[(3,2,7)]),(1,[(3,0,5)])]
def cert223xBlock8_8Pools : BT (Option BoundPool) := buildPoolsBT 2 cert223xW cert223xR cert223xSlices cert223xBlock8_8Specs
def cert223xBlock8_8 : List NodeSpec := [([11,19,1,3,4,5,6,7],[0,2,3],[0]),([11,0,1,3,4,5,35,6,7],[0,2],[]),([11,0,1,3,4,5,33,6,7],[0,1,2],[0])]
lemma cert223xBlock8_8Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_8Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_8 = true := by decide +kernel
lemma cert223xBlock8_8Mem : ∀ ns ∈ cert223xBlock8_8, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_8Ok
def cert223xBlock8_9Specs : List PoolSpec := [(0,[]),(7,[(3,2,7)]),(4,[(3,2,7)]),(14,[])]
def cert223xBlock8_9Pools : BT (Option BoundPool) := buildPoolsBT 2 cert223xW cert223xR cert223xSlices cert223xBlock8_9Specs
def cert223xBlock8_9 : List NodeSpec := [([11,0,1,3,4,5,6,17,7],[0,1,2],[0]),([11,0,1,3,4,5,6,27,7],[0,2],[]),([11,0,1,3,4,5,6,41,7],[0,2,3],[0])]
lemma cert223xBlock8_9Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_9Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_9 = true := by decide +kernel
lemma cert223xBlock8_9Mem : ∀ ns ∈ cert223xBlock8_9, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_9Ok
def cert223xBlock8_10Specs : List PoolSpec := [(6,[(3,1,6)]),(0,[]),(1,[(1,0,3)]),(7,[(3,2,7)]),(6,[(3,2,7)]),(4,[(3,0,5)]),(1,[(1,1,4)]),(4,[(3,2,7)])]
def cert223xBlock8_10Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_10Specs
def cert223xBlock8_10 : List NodeSpec := [([11,0,3,4,22,5,6,7],[1,3,6,7],[0]),([11,1,3,8,4,5,6,7],[1,2,3,4],[0]),([9,19,2,3,4,5,6,7],[0,1,5],[0])]
lemma cert223xBlock8_10Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_10Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_10 = true := by decide +kernel
lemma cert223xBlock8_10Mem : ∀ ns ∈ cert223xBlock8_10, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_10Ok
def cert223xBlock8_11Specs : List PoolSpec := [(6,[(3,1,6)]),(0,[]),(2,[(3,1,6)])]
def cert223xBlock8_11Pools : BT (Option BoundPool) := buildPoolsBT 2 cert223xW cert223xR cert223xSlices cert223xBlock8_11Specs
def cert223xBlock8_11 : List NodeSpec := [([9,0,2,3,4,5,35,6,7],[0,1],[]),([9,0,2,3,4,5,6,7,36],[0,1,2],[]),([9,0,2,3,4,5,6,7,34],[0,1,2],[])]
lemma cert223xBlock8_11Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_11Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_11 = true := by decide +kernel
lemma cert223xBlock8_11Mem : ∀ ns ∈ cert223xBlock8_11, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_11Ok
def cert223xBlock8_12Specs : List PoolSpec := [(3,[(1,0,3)]),(6,[(3,1,6)]),(7,[(3,1,6)]),(0,[]),(4,[(1,0,7)]),(1,[(3,1,6)]),(4,[(1,2,5)]),(2,[(3,1,6)])]
def cert223xBlock8_12Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_12Specs
def cert223xBlock8_12 : List NodeSpec := [([9,0,3,4,5,31,6,7],[1,3,6,7],[0]),([9,2,3,8,4,5,6,7],[0,1,2,3],[0]),([9,2,3,4,5,6,7,29],[1,4,5],[0])]
lemma cert223xBlock8_12Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_12Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_12 = true := by decide +kernel
lemma cert223xBlock8_12Mem : ∀ ns ∈ cert223xBlock8_12, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_12Ok
def cert223xBlock8_13Specs : List PoolSpec := [(0,[]),(2,[(3,0,5)]),(4,[(3,0,5)])]
def cert223xBlock8_13Pools : BT (Option BoundPool) := buildPoolsBT 2 cert223xW cert223xR cert223xSlices cert223xBlock8_13Specs
def cert223xBlock8_13 : List NodeSpec := [([19,1,2,3,4,5,6,27,7],[0,2],[]),([19,1,2,3,4,5,6,7,28],[0,1,2],[]),([19,1,2,3,4,5,6,7,18],[0,1,2],[])]
lemma cert223xBlock8_13Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_13Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_13 = true := by decide +kernel
lemma cert223xBlock8_13Mem : ∀ ns ∈ cert223xBlock8_13, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_13Ok
def cert223xBlock8_14Specs : List PoolSpec := [(0,[]),(6,[(1,1,7)]),(6,[(1,2,6)]),(7,[(3,0,5)]),(1,[(3,0,5)]),(2,[(3,0,5)]),(5,[(1,1,4)]),(4,[(3,0,5)])]
def cert223xBlock8_14Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_14Specs
def cert223xBlock8_14 : List NodeSpec := [([19,1,3,4,5,6,15,7],[0,2,5,7],[0]),([19,2,3,4,22,5,6,7],[0,3,6,7],[0]),([19,2,3,4,5,6,7,14],[1,4,7],[0])]
lemma cert223xBlock8_14Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_14Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_14 = true := by decide +kernel
lemma cert223xBlock8_14Mem : ∀ ns ∈ cert223xBlock8_14, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_14Ok
def cert223xBlock8_15Specs : List PoolSpec := [(0,[]),(6,[]),(2,[]),(4,[]),(14,[])]
def cert223xBlock8_15Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_15Specs
def cert223xBlock8_15 : List NodeSpec := [([0,1,2,3,4,5,6,7,59],[0,3,4],[]),([0,1,2,3,4,5,6,36,34],[1,2],[]),([0,1,2,3,4,5,6,28,18],[2,3],[])]
lemma cert223xBlock8_15Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_15Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_15 = true := by decide +kernel
lemma cert223xBlock8_15Mem : ∀ ns ∈ cert223xBlock8_15, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_15Ok
def cert223xBlock8_16Specs : List PoolSpec := [(6,[(1,3,6)]),(2,[]),(4,[(1,4,5)]),(4,[])]
def cert223xBlock8_16Pools : BT (Option BoundPool) := buildPoolsBT 2 cert223xW cert223xR cert223xSlices cert223xBlock8_16Specs
def cert223xBlock8_16 : List NodeSpec := [([0,1,2,3,4,5,17,41,7],[0],[]),([0,1,2,3,4,5,41,7,18],[1,3],[]),([0,1,2,3,4,33,6,41,7],[2],[])]
lemma cert223xBlock8_16Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_16Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_16 = true := by decide +kernel
lemma cert223xBlock8_16Mem : ∀ ns ∈ cert223xBlock8_16, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_16Ok
def cert223xBlock8_17Specs : List PoolSpec := [(0,[]),(6,[(3,2,7)]),(6,[(1,3,6)]),(6,[]),(2,[]),(7,[(1,2,5)]),(4,[(1,2,5)]),(0,[(1,11,5)])]
def cert223xBlock8_17Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_17Specs
def cert223xBlock8_17 : List NodeSpec := [([0,1,2,3,4,6,41,7,34],[3,4],[]),([0,1,3,4,5,32,6,7],[1,4,7],[0]),([0,1,3,4,5,31,6,17,7],[0,2,5,6],[0])]
lemma cert223xBlock8_17Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_17Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_17 = true := by decide +kernel
lemma cert223xBlock8_17Mem : ∀ ns ∈ cert223xBlock8_17, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_17Ok
def cert223xBlock8_18Specs : List PoolSpec := [(0,[]),(7,[(1,2,6)]),(6,[(1,2,6)]),(4,[(1,2,5)]),(4,[(1,4,5)])]
def cert223xBlock8_18Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock8_18Specs
def cert223xBlock8_18 : List NodeSpec := [([0,1,3,4,5,31,6,27,7],[0,3],[]),([0,1,3,4,5,35,6,15,7],[0,2],[]),([0,1,3,4,5,33,6,15,7],[0,1,2,4],[0])]
lemma cert223xBlock8_18Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_18Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_18 = true := by decide +kernel
lemma cert223xBlock8_18Mem : ∀ ns ∈ cert223xBlock8_18, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_18Ok
def cert223xBlock8_19Specs : List PoolSpec := [(7,[(3,1,6)]),(2,[]),(4,[(3,2,7)]),(12,[]),(4,[]),(0,[(1,9,4)]),(9,[]),(0,[(1,11,6)]),(14,[]),(16,[]),(0,[(1,5,6)])]
def cert223xBlock8_19Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_19Specs
def cert223xBlock8_19 : List NodeSpec := [([0,1,3,4,5,6,16,7],[1,2,7],[0]),([0,1,3,4,5,6,41,57,7],[8,9,10],[0]),([0,2,3,4,25,5,6,7],[0,3,4,5,6],[0])]
lemma cert223xBlock8_19Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_19Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_19 = true := by decide +kernel
lemma cert223xBlock8_19Mem : ∀ ns ∈ cert223xBlock8_19, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_19Ok
def cert223xBlock8_20Specs : List PoolSpec := [(0,[]),(6,[(1,1,7)]),(6,[(1,1,4)]),(1,[(3,1,6)]),(2,[(1,1,4)]),(4,[]),(17,[]),(0,[(1,9,7)]),(2,[(3,1,6)])]
def cert223xBlock8_20Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_20Specs
def cert223xBlock8_20 : List NodeSpec := [([0,2,3,4,22,5,6,7,34],[0,2,4],[]),([0,2,3,4,5,35,6,7,14],[0,1],[]),([0,2,3,4,5,6,7,10],[3,5,6,7,8],[0])]
lemma cert223xBlock8_20Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_20Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_20 = true := by decide +kernel
lemma cert223xBlock8_20Mem : ∀ ns ∈ cert223xBlock8_20, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_20Ok
def cert223xBlock8_21Specs : List PoolSpec := [(13,[]),(7,[]),(6,[]),(0,[(1,19,3)]),(11,[]),(7,[(3,0,5)]),(5,[(1,1,4)]),(6,[(1,1,4)]),(2,[(1,1,4)]),(7,[(1,2,5)]),(4,[(1,2,5)]),(12,[]),(4,[(1,4,5)]),(0,[(1,4,5)])]
def cert223xBlock8_21Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_21Specs
def cert223xBlock8_21 : List NodeSpec := [([0,2,3,22,5,33,6,7],[1,6,7,11,12,13],[0]),([0,3,4,22,5,31,6,7],[6,8,9,10],[]),([1,2,3,20,4,5,6,7],[0,2,3,4,5],[0])]
lemma cert223xBlock8_21Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_21Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_21 = true := by decide +kernel
lemma cert223xBlock8_21Mem : ∀ ns ∈ cert223xBlock8_21, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_21Ok
def cert223xBlock8_22Specs : List PoolSpec := [(0,[]),(4,[(1,0,3)]),(2,[(1,0,3)]),(6,[]),(1,[(3,0,5)]),(15,[]),(0,[(1,19,7)]),(2,[(3,0,5)]),(4,[(1,0,7)])]
def cert223xBlock8_22Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_22Specs
def cert223xBlock8_22 : List NodeSpec := [([1,2,3,8,4,5,6,7,18],[0,1,2],[]),([1,2,3,4,5,6,27,7,29],[0,8],[]),([1,2,3,4,5,6,7,21],[3,4,5,6,7],[0])]
lemma cert223xBlock8_22Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_22Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_22 = true := by decide +kernel
lemma cert223xBlock8_22Mem : ∀ ns ∈ cert223xBlock8_22, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_22Ok
def cert223xBlock8_23Specs : List PoolSpec := [(3,[(1,0,3)]),(4,[(1,0,3)]),(6,[(1,1,7)]),(1,[(1,0,3)]),(7,[(1,1,7)]),(2,[(1,0,3)]),(7,[(1,2,6)]),(6,[(1,2,6)]),(13,[]),(6,[(1,3,6)]),(7,[]),(0,[(1,3,6)])]
def cert223xBlock8_23Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock8_23Specs
def cert223xBlock8_23 : List NodeSpec := [([1,2,8,4,5,6,17,7],[0,1,8,9,10,11],[0]),([1,3,8,4,5,6,15,7],[0,5,6,7],[]),([2,3,8,4,5,6,7,14],[1,2,3,4],[])]
lemma cert223xBlock8_23Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_23Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_23 = true := by decide +kernel
lemma cert223xBlock8_23Mem : ∀ ns ∈ cert223xBlock8_23, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_23Ok
def cert223xBlock8_24Specs : List PoolSpec := [(6,[(1,1,4)]),(4,[(1,0,7)]),(1,[(1,1,4)]),(7,[(1,0,7)])]
def cert223xBlock8_24Pools : BT (Option BoundPool) := buildPoolsBT 2 cert223xW cert223xR cert223xSlices cert223xBlock8_24Specs
def cert223xBlock8_24 : List NodeSpec := [([2,3,4,22,5,6,7,29],[0,1,2,3],[])]
lemma cert223xBlock8_24Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock8_24Pools cert223xAutos cert223xBucket7 8 cert223xBlock8_24 = true := by decide +kernel
lemma cert223xBlock8_24Mem : ∀ ns ∈ cert223xBlock8_24, Impossible cert223xG 8 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket7Ok cert223xBlock8_24Ok
def cert223xNodes8 : List NodeSpec := cert223xBlock8_0 ++ cert223xBlock8_1 ++ cert223xBlock8_2 ++ cert223xBlock8_3 ++ cert223xBlock8_4 ++ cert223xBlock8_5 ++ cert223xBlock8_6 ++ cert223xBlock8_7 ++ cert223xBlock8_8 ++ cert223xBlock8_9 ++ cert223xBlock8_10 ++ cert223xBlock8_11 ++ cert223xBlock8_12 ++ cert223xBlock8_13 ++ cert223xBlock8_14 ++ cert223xBlock8_15 ++ cert223xBlock8_16 ++ cert223xBlock8_17 ++ cert223xBlock8_18 ++ cert223xBlock8_19 ++ cert223xBlock8_20 ++ cert223xBlock8_21 ++ cert223xBlock8_22 ++ cert223xBlock8_23 ++ cert223xBlock8_24
def cert223xBucket8 : BT (List (List Nat)) := buildBucketsBT cert223xW cert223xNodes8
lemma cert223xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert223xG 8 xs.toFinset) cert223xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert223xBlock8_0Mem cert223xBlock8_1Mem) cert223xBlock8_2Mem) cert223xBlock8_3Mem) cert223xBlock8_4Mem) cert223xBlock8_5Mem) cert223xBlock8_6Mem) cert223xBlock8_7Mem) cert223xBlock8_8Mem) cert223xBlock8_9Mem) cert223xBlock8_10Mem) cert223xBlock8_11Mem) cert223xBlock8_12Mem) cert223xBlock8_13Mem) cert223xBlock8_14Mem) cert223xBlock8_15Mem) cert223xBlock8_16Mem) cert223xBlock8_17Mem) cert223xBlock8_18Mem) cert223xBlock8_19Mem) cert223xBlock8_20Mem) cert223xBlock8_21Mem) cert223xBlock8_22Mem) cert223xBlock8_23Mem) cert223xBlock8_24Mem)
def cert223xBlock9_0Specs : List PoolSpec := [(6,[(3,1,6)]),(7,[(3,1,6)]),(0,[]),(7,[(3,2,7)]),(6,[(3,2,7)]),(6,[]),(7,[(3,0,5)]),(1,[(3,0,5)]),(15,[]),(4,[(3,0,5)]),(1,[(3,1,6)]),(2,[]),(4,[(3,2,7)]),(4,[]),(17,[])]
def cert223xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock9_0Specs
def cert223xBlock9_0 : List NodeSpec := [([11,0,1,3,4,5,6,7],[2,3,4,11,12],[0]),([9,0,2,3,4,5,6,7],[0,1,2,10,13,14],[0]),([19,1,2,3,4,5,6,7],[2,5,6,7,8,9],[0])]
lemma cert223xBlock9_0Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock9_0Pools cert223xAutos cert223xBucket8 9 cert223xBlock9_0 = true := by decide +kernel
lemma cert223xBlock9_0Mem : ∀ ns ∈ cert223xBlock9_0, Impossible cert223xG 9 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket8Ok cert223xBlock9_0Ok
def cert223xBlock9_1Specs : List PoolSpec := [(13,[]),(7,[]),(0,[(1,3,6)]),(6,[]),(15,[]),(2,[]),(12,[]),(0,[(1,4,5)]),(4,[]),(17,[]),(0,[(1,3,5)])]
def cert223xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock9_1Specs
def cert223xBlock9_1 : List NodeSpec := [([0,1,2,3,4,5,35,6,7],[0,1,3,5,8,10],[0]),([0,1,2,3,4,5,33,6,7],[1,3,5,6,7,8,9],[0]),([0,1,2,3,4,5,6,17,7],[0,1,2,3,4,5,8],[0])]
lemma cert223xBlock9_1Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock9_1Pools cert223xAutos cert223xBucket8 9 cert223xBlock9_1 = true := by decide +kernel
lemma cert223xBlock9_1Mem : ∀ ns ∈ cert223xBlock9_1, Impossible cert223xG 9 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket8Ok cert223xBlock9_1Ok
def cert223xBlock9_2Specs : List PoolSpec := [(13,[]),(7,[]),(6,[]),(15,[]),(2,[]),(12,[]),(4,[]),(0,[(1,3,7)]),(0,[(1,4,6)]),(0,[(1,5,6)])]
def cert223xBlock9_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock9_2Specs
def cert223xBlock9_2 : List NodeSpec := [([0,1,2,3,4,5,6,27,7],[1,2,4,5,6,8],[0]),([0,1,2,3,4,5,6,41,7],[0,1,2,4,5,6,9],[0]),([0,1,2,3,4,5,6,7,36],[0,1,2,3,4,6,7],[0])]
lemma cert223xBlock9_2Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock9_2Pools cert223xAutos cert223xBucket8 9 cert223xBlock9_2 = true := by decide +kernel
lemma cert223xBlock9_2Mem : ∀ ns ∈ cert223xBlock9_2, Impossible cert223xG 9 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket8Ok cert223xBlock9_2Ok
def cert223xBlock9_3Specs : List PoolSpec := [(13,[]),(7,[]),(6,[]),(2,[]),(12,[]),(4,[]),(17,[]),(0,[(1,4,7)]),(0,[(1,5,7)]),(0,[(1,6,7)])]
def cert223xBlock9_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock9_3Specs
def cert223xBlock9_3 : List NodeSpec := [([0,1,2,3,4,5,6,7,28],[1,2,3,4,5,6,7],[0]),([0,1,2,3,4,5,6,7,34],[0,1,2,3,4,5,8],[0]),([0,1,2,3,4,5,6,7,18],[0,1,2,3,4,5,9],[0])]
lemma cert223xBlock9_3Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock9_3Pools cert223xAutos cert223xBucket8 9 cert223xBlock9_3 = true := by decide +kernel
lemma cert223xBlock9_3Mem : ∀ ns ∈ cert223xBlock9_3, Impossible cert223xG 9 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket8Ok cert223xBlock9_3Ok
def cert223xBlock9_4Specs : List PoolSpec := [(0,[]),(7,[(1,2,6)]),(6,[(1,2,6)]),(7,[]),(6,[]),(5,[(1,1,4)]),(1,[(1,1,4)]),(2,[]),(7,[(1,2,5)]),(4,[(1,2,5)]),(4,[])]
def cert223xBlock9_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock9_4Specs
def cert223xBlock9_4 : List NodeSpec := [([0,1,3,4,5,31,6,7],[0,4,7,8,9],[0]),([0,1,3,4,5,6,15,7],[0,1,2,7,10],[0]),([0,2,3,4,22,5,6,7],[0,3,5,6,10],[0])]
lemma cert223xBlock9_4Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock9_4Pools cert223xAutos cert223xBucket8 9 cert223xBlock9_4 = true := by decide +kernel
lemma cert223xBlock9_4Mem : ∀ ns ∈ cert223xBlock9_4, Impossible cert223xG 9 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket8Ok cert223xBlock9_4Ok
def cert223xBlock9_5Specs : List PoolSpec := [(3,[(1,0,3)]),(0,[]),(6,[(1,1,7)]),(1,[(1,0,3)]),(7,[(1,1,7)]),(7,[]),(6,[]),(15,[]),(4,[(1,0,7)]),(7,[(1,0,7)]),(2,[]),(4,[]),(17,[])]
def cert223xBlock9_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert223xW cert223xR cert223xSlices cert223xBlock9_5Specs
def cert223xBlock9_5 : List NodeSpec := [([0,2,3,4,5,6,7,14],[1,2,4,10,11,12],[0]),([1,2,3,8,4,5,6,7],[0,1,3,5,6],[0]),([1,2,3,4,5,6,7,29],[1,6,7,8,9,10],[0])]
lemma cert223xBlock9_5Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock9_5Pools cert223xAutos cert223xBucket8 9 cert223xBlock9_5 = true := by decide +kernel
lemma cert223xBlock9_5Mem : ∀ ns ∈ cert223xBlock9_5, Impossible cert223xG 9 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket8Ok cert223xBlock9_5Ok
def cert223xNodes9 : List NodeSpec := cert223xBlock9_0 ++ cert223xBlock9_1 ++ cert223xBlock9_2 ++ cert223xBlock9_3 ++ cert223xBlock9_4 ++ cert223xBlock9_5
def cert223xBucket9 : BT (List (List Nat)) := buildBucketsBT cert223xW cert223xNodes9
lemma cert223xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert223xG 9 xs.toFinset) cert223xBucket9 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append cert223xBlock9_0Mem cert223xBlock9_1Mem) cert223xBlock9_2Mem) cert223xBlock9_3Mem) cert223xBlock9_4Mem) cert223xBlock9_5Mem)
def cert223xBlock10_0Specs : List PoolSpec := [(0,[]),(7,[]),(6,[]),(2,[]),(4,[])]
def cert223xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert223xW cert223xR cert223xSlices cert223xBlock10_0Specs
def cert223xBlock10_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4],[0])]
lemma cert223xBlock10_0Ok : checkNodesBT cert223xW cert223xG cert223xMask cert223xBlock10_0Pools cert223xAutos cert223xBucket9 10 cert223xBlock10_0 = true := by decide +kernel
lemma cert223xBlock10_0Mem : ∀ ns ∈ cert223xBlock10_0, Impossible cert223xG 10 (nodeValsBT cert223xW ns).toFinset := checkNodesBT_mem (by decide) cert223xPairs cert223xWOk (buildPoolsBT_sound cert223xSlicesOk) cert223xAutosOk cert223xBucket9Ok cert223xBlock10_0Ok
def cert223xNodes10 : List NodeSpec := cert223xBlock10_0
def cert223xBucket10 : BT (List (List Nat)) := buildBucketsBT cert223xW cert223xNodes10
lemma cert223xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert223xG 10 xs.toFinset) cert223xBucket10 := buildBucketsBT_of_mem cert223xBlock10_0Mem
lemma cert223xBound : Lower cert223xR cert223xG 11 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 1,64,66),(VAR 2,128,132),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,1,33),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert223xBucket10Ok (by decide +kernel)
namespace Graph16
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,7]⟩,⟨.and,[5,8]⟩,⟨.or,[1,4]⟩,⟨.or,[10,7]⟩,⟨.and,[6,11]⟩,⟨.and,[2,7]⟩,⟨.or,[4,5]⟩,⟨.and,[3,14]⟩,⟨.or,[9,12]⟩,⟨.or,[16,13]⟩,⟨.or,[17,15]⟩],18⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert223xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert223xG ≠ 0 := by decide
  have hlt : cert223xG < 2^256 := by decide
  have hbit : cert223xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert223xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert223xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph16
end Frontier
