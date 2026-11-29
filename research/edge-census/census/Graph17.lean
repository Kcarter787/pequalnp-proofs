import Graph16
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert243xR : List Nat := varsOf 120
def cert243xG : Nat := 0xffffff00ff00ff00ffffff0000000000ffffff00ff00ff00ffffff0000000000
def cert243xPos : List Nat := [40,40,48,72,88,88,112]
def cert243xNeg : List Nat := [8,32,16,8,24,80,80]
def cert243xMask : Nat := fullMask 7
def cert243xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3b,0x19),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x74,0x74),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x47,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x78,0x60)]
def cert243xSteps : List (Nat × Nat × Nat) := []
def cert243xW : BT Decor := buildWiresBT 2 cert243xBase cert243xSteps
def cert243xAutoList : List (List (Nat × Nat)) := [[]]
def cert243xAutos : BT (List (Nat × Nat)) := btOfList 1 cert243xAutoList
lemma cert243xPairs : goodPairs cert243xG cert243xPos cert243xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert243xBaseOk : ∀ x ∈ cert243xBase, faithful cert243xPos cert243xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert243xWOk : btAll (fun x => faithful cert243xPos cert243xNeg x ∧ x.1 < 2^256) cert243xW := buildWiresBT_faithful cert243xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert243xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert243xG = cert243xG) cert243xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert243xSliceList : List (Option (Nat × Nat)) := []
def cert243xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert243xSliceList
lemma cert243xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert243xR cert243xG p.1 p.2) cert243xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert243xR cert243xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert243xEmpty : BT (List (List Nat)) := BT.empty
lemma cert243xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert243xG (3 - 1) xs.toFinset) cert243xEmpty := trivial
def cert243xBlock3_0Specs : List PoolSpec := []
def cert243xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert243xW cert243xR cert243xSlices cert243xBlock3_0Specs
def cert243xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert243xBlock3_0Ok : checkNodesBT cert243xW cert243xG cert243xMask cert243xBlock3_0Pools cert243xAutos cert243xEmpty 3 cert243xBlock3_0 = true := by decide +kernel
lemma cert243xBlock3_0Mem : ∀ ns ∈ cert243xBlock3_0, Impossible cert243xG 3 (nodeValsBT cert243xW ns).toFinset := checkNodesBT_mem (by decide) cert243xPairs cert243xWOk (buildPoolsBT_sound cert243xSlicesOk) cert243xAutosOk cert243xEmptyOk cert243xBlock3_0Ok
def cert243xNodes3 : List NodeSpec := cert243xBlock3_0
def cert243xBucket3 : BT (List (List Nat)) := buildBucketsBT cert243xW cert243xNodes3
lemma cert243xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert243xG 3 xs.toFinset) cert243xBucket3 := buildBucketsBT_of_mem cert243xBlock3_0Mem
lemma cert243xBound : Lower cert243xR cert243xG 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 4,32,48),(VAR 5,8,40),(VAR 6,8,72)]) (by decide +kernel) cert243xBucket3Ok (by decide +kernel)
def cert244xR : List Nat := varsOf 184
def cert244xG : Nat := 0xffffff00ffff0000ffffff00ffff0000ffffff0000000000ffffff0000000000
def cert244xPos : List Nat := [40,40,48,48,144,152,152,168]
def cert244xNeg : List Nat := [8,32,16,32,16,24,136,136]
def cert244xMask : Nat := fullMask 8
def cert244xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xe3,0xe1),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7c,0x34),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert244xSteps : List (Nat × Nat × Nat) := []
def cert244xW : BT Decor := buildWiresBT 2 cert244xBase cert244xSteps
def cert244xAutoList : List (List (Nat × Nat)) := [[]]
def cert244xAutos : BT (List (Nat × Nat)) := btOfList 1 cert244xAutoList
lemma cert244xPairs : goodPairs cert244xG cert244xPos cert244xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert244xBaseOk : ∀ x ∈ cert244xBase, faithful cert244xPos cert244xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert244xWOk : btAll (fun x => faithful cert244xPos cert244xNeg x ∧ x.1 < 2^256) cert244xW := buildWiresBT_faithful cert244xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert244xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert244xG = cert244xG) cert244xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert244xSliceList : List (Option (Nat × Nat)) := []
def cert244xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert244xSliceList
lemma cert244xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert244xR cert244xG p.1 p.2) cert244xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert244xR cert244xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert244xEmpty : BT (List (List Nat)) := BT.empty
lemma cert244xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert244xG (3 - 1) xs.toFinset) cert244xEmpty := trivial
def cert244xBlock3_0Specs : List PoolSpec := []
def cert244xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert244xW cert244xR cert244xSlices cert244xBlock3_0Specs
def cert244xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert244xBlock3_0Ok : checkNodesBT cert244xW cert244xG cert244xMask cert244xBlock3_0Pools cert244xAutos cert244xEmpty 3 cert244xBlock3_0 = true := by decide +kernel
lemma cert244xBlock3_0Mem : ∀ ns ∈ cert244xBlock3_0, Impossible cert244xG 3 (nodeValsBT cert244xW ns).toFinset := checkNodesBT_mem (by decide) cert244xPairs cert244xWOk (buildPoolsBT_sound cert244xSlicesOk) cert244xAutosOk cert244xEmptyOk cert244xBlock3_0Ok
def cert244xNodes3 : List NodeSpec := cert244xBlock3_0
def cert244xBucket3 : BT (List (List Nat)) := buildBucketsBT cert244xW cert244xNodes3
lemma cert244xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert244xG 3 xs.toFinset) cert244xBucket3 := buildBucketsBT_of_mem cert244xBlock3_0Mem
lemma cert244xBound : Lower cert244xR cert244xG 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 4,32,48),(VAR 5,8,40),(VAR 7,16,144)]) (by decide +kernel) cert244xBucket3Ok (by decide +kernel)
def cert245xR : List Nat := varsOf 232
def cert245xG : Nat := 0xffffffffffffffffff00ff0000000000ff00ff00ff00ff00ff00ff0000000000
def cert245xPos : List Nat := [40,40,72,72,168,168,224]
def cert245xNeg : List Nat := [8,32,8,64,136,160,160]
def cert245xMask : Nat := fullMask 7
def cert245xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x73,0x62),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert245xSteps : List (Nat × Nat × Nat) := []
def cert245xW : BT Decor := buildWiresBT 2 cert245xBase cert245xSteps
def cert245xAutoList : List (List (Nat × Nat)) := [[]]
def cert245xAutos : BT (List (Nat × Nat)) := btOfList 1 cert245xAutoList
lemma cert245xPairs : goodPairs cert245xG cert245xPos cert245xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert245xBaseOk : ∀ x ∈ cert245xBase, faithful cert245xPos cert245xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert245xWOk : btAll (fun x => faithful cert245xPos cert245xNeg x ∧ x.1 < 2^256) cert245xW := buildWiresBT_faithful cert245xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert245xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert245xG = cert245xG) cert245xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert245xSliceList : List (Option (Nat × Nat)) := []
def cert245xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert245xSliceList
lemma cert245xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert245xR cert245xG p.1 p.2) cert245xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert245xR cert245xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert245xEmpty : BT (List (List Nat)) := BT.empty
lemma cert245xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert245xG (3 - 1) xs.toFinset) cert245xEmpty := trivial
def cert245xBlock3_0Specs : List PoolSpec := []
def cert245xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert245xW cert245xR cert245xSlices cert245xBlock3_0Specs
def cert245xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert245xBlock3_0Ok : checkNodesBT cert245xW cert245xG cert245xMask cert245xBlock3_0Pools cert245xAutos cert245xEmpty 3 cert245xBlock3_0 = true := by decide +kernel
lemma cert245xBlock3_0Mem : ∀ ns ∈ cert245xBlock3_0, Impossible cert245xG 3 (nodeValsBT cert245xW ns).toFinset := checkNodesBT_mem (by decide) cert245xPairs cert245xWOk (buildPoolsBT_sound cert245xSlicesOk) cert245xAutosOk cert245xEmptyOk cert245xBlock3_0Ok
def cert245xNodes3 : List NodeSpec := cert245xBlock3_0
def cert245xBucket3 : BT (List (List Nat)) := buildBucketsBT cert245xW cert245xNodes3
lemma cert245xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert245xG 3 xs.toFinset) cert245xBucket3 := buildBucketsBT_of_mem cert245xBlock3_0Mem
lemma cert245xBound : Lower cert245xR cert245xG 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 5,8,40),(VAR 6,8,72),(VAR 7,64,192)]) (by decide +kernel) cert245xBucket3Ok (by decide +kernel)
def cert246xR : List Nat := varsOf 240
def cert246xG : Nat := 0xffffffffffffffffffff0000ffff0000ffff000000000000ffff000000000000
def cert246xPos : List Nat := [48,48,112,112,144,144,224]
def cert246xNeg : List Nat := [16,32,80,96,16,128,96]
def cert246xMask : Nat := fullMask 7
def cert246xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x15),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4f,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert246xSteps : List (Nat × Nat × Nat) := []
def cert246xW : BT Decor := buildWiresBT 2 cert246xBase cert246xSteps
def cert246xAutoList : List (List (Nat × Nat)) := [[]]
def cert246xAutos : BT (List (Nat × Nat)) := btOfList 1 cert246xAutoList
lemma cert246xPairs : goodPairs cert246xG cert246xPos cert246xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert246xBaseOk : ∀ x ∈ cert246xBase, faithful cert246xPos cert246xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert246xWOk : btAll (fun x => faithful cert246xPos cert246xNeg x ∧ x.1 < 2^256) cert246xW := buildWiresBT_faithful cert246xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert246xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert246xG = cert246xG) cert246xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert246xSliceList : List (Option (Nat × Nat)) := []
def cert246xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert246xSliceList
lemma cert246xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert246xR cert246xG p.1 p.2) cert246xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert246xR cert246xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert246xEmpty : BT (List (List Nat)) := BT.empty
lemma cert246xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert246xG (3 - 1) xs.toFinset) cert246xEmpty := trivial
def cert246xBlock3_0Specs : List PoolSpec := []
def cert246xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert246xW cert246xR cert246xSlices cert246xBlock3_0Specs
def cert246xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert246xBlock3_0Ok : checkNodesBT cert246xW cert246xG cert246xMask cert246xBlock3_0Pools cert246xAutos cert246xEmpty 3 cert246xBlock3_0 = true := by decide +kernel
lemma cert246xBlock3_0Mem : ∀ ns ∈ cert246xBlock3_0, Impossible cert246xG 3 (nodeValsBT cert246xW ns).toFinset := checkNodesBT_mem (by decide) cert246xPairs cert246xWOk (buildPoolsBT_sound cert246xSlicesOk) cert246xAutosOk cert246xEmptyOk cert246xBlock3_0Ok
def cert246xNodes3 : List NodeSpec := cert246xBlock3_0
def cert246xBucket3 : BT (List (List Nat)) := buildBucketsBT cert246xW cert246xNodes3
lemma cert246xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert246xG 3 xs.toFinset) cert246xBucket3 := buildBucketsBT_of_mem cert246xBlock3_0Mem
lemma cert246xBound : Lower cert246xR cert246xG 4 := lower_of_forestBT (essPairs := [(VAR 4,32,48),(VAR 5,16,48),(VAR 6,128,192),(VAR 7,16,144)]) (by decide +kernel) cert246xBucket3Ok (by decide +kernel)
def cert242xR : List Nat := varsOf 248
def cert242xG : Nat := 0xffffffffffffffffffffff00ffff0000ffffff00ff00ff00ffffff0000000000
def cert242xPos : List Nat := [40,40,40,40,40,48,48,48,48,48,72,72,72,72,72,88,88,112,112,144,144,144,152,152,168,168,192,192,224,224]
def cert242xNeg : List Nat := [8,24,32,96,136,16,24,32,80,160,8,24,64,80,136,24,80,80,96,16,24,128,24,136,136,160,64,128,96,160]
def cert242xMask : Nat := fullMask 30
def cert242xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c1fc1f,0x1d0cc53),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xff83e0,0x5ba962),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x330603ff,0x3204028c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3c07fc00,0x14073108),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff80000,0x2ba04210)]
def cert242xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,2),(1,0,2),(1,0,3),(1,0,4),(3,3,9),(1,1,2),(1,1,3),(2,12,4),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(3,1,17),(1,3,4)]
def cert242xW : BT Decor := buildWiresBT 5 cert242xBase cert242xSteps
def cert242xAutoList : List (List (Nat × Nat)) := [[]]
def cert242xAutos : BT (List (Nat × Nat)) := btOfList 1 cert242xAutoList
lemma cert242xPairs : goodPairs cert242xG cert242xPos cert242xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert242xBaseOk : ∀ x ∈ cert242xBase, faithful cert242xPos cert242xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert242xWOk : btAll (fun x => faithful cert242xPos cert242xNeg x ∧ x.1 < 2^256) cert242xW := buildWiresBT_faithful cert242xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert242xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert242xG = cert242xG) cert242xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert242xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4)]
def cert242xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert242xSliceList
lemma cert242xSlice0 : Slice cert242xR cert242xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert243xR) (qGoal := cert243xG) (by decide +kernel) cert243xBound
lemma cert242xSlice1 : Slice cert242xR cert242xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert244xR) (qGoal := cert244xG) (by decide +kernel) cert244xBound
lemma cert242xSlice2 : Slice cert242xR cert242xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert22xR) (qGoal := cert22xG) (by decide +kernel) cert22xBound
lemma cert242xSlice3 : Slice cert242xR cert242xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert245xR) (qGoal := cert245xG) (by decide +kernel) cert245xBound
lemma cert242xSlice4 : Slice cert242xR cert242xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert246xR) (qGoal := cert246xG) (by decide +kernel) cert246xBound
lemma cert242xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert242xR cert242xG p.1 p.2) cert242xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert242xR cert242xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert242xSlice0) (forall_cons (fun _ h => by cases h; exact cert242xSlice1) (forall_cons (fun _ h => by cases h; exact cert242xSlice2) (forall_cons (fun _ h => by cases h; exact cert242xSlice3) (forall_cons (fun _ h => by cases h; exact cert242xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert242xEmpty : BT (List (List Nat)) := BT.empty
lemma cert242xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert242xG (4 - 1) xs.toFinset) cert242xEmpty := trivial
def cert242xBlock4_0Specs : List PoolSpec := []
def cert242xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert242xW cert242xR cert242xSlices cert242xBlock4_0Specs
def cert242xBlock4_0 : List NodeSpec := [([13,0,1,2,3],[],[]),([10,0,1,2,4],[],[]),([6,0,1,3,4],[],[])]
lemma cert242xBlock4_0Ok : checkNodesBT cert242xW cert242xG cert242xMask cert242xBlock4_0Pools cert242xAutos cert242xEmpty 4 cert242xBlock4_0 = true := by decide +kernel
lemma cert242xBlock4_0Mem : ∀ ns ∈ cert242xBlock4_0, Impossible cert242xG 4 (nodeValsBT cert242xW ns).toFinset := checkNodesBT_mem (by decide) cert242xPairs cert242xWOk (buildPoolsBT_sound cert242xSlicesOk) cert242xAutosOk cert242xEmptyOk cert242xBlock4_0Ok
def cert242xBlock4_1Specs : List PoolSpec := []
def cert242xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert242xW cert242xR cert242xSlices cert242xBlock4_1Specs
def cert242xBlock4_1 : List NodeSpec := [([18,0,2,3,4],[],[]),([16,1,2,3,4],[],[])]
lemma cert242xBlock4_1Ok : checkNodesBT cert242xW cert242xG cert242xMask cert242xBlock4_1Pools cert242xAutos cert242xEmpty 4 cert242xBlock4_1 = true := by decide +kernel
lemma cert242xBlock4_1Mem : ∀ ns ∈ cert242xBlock4_1, Impossible cert242xG 4 (nodeValsBT cert242xW ns).toFinset := checkNodesBT_mem (by decide) cert242xPairs cert242xWOk (buildPoolsBT_sound cert242xSlicesOk) cert242xAutosOk cert242xEmptyOk cert242xBlock4_1Ok
def cert242xNodes4 : List NodeSpec := cert242xBlock4_0 ++ cert242xBlock4_1
def cert242xBucket4 : BT (List (List Nat)) := buildBucketsBT cert242xW cert242xNodes4
lemma cert242xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert242xG 4 xs.toFinset) cert242xBucket4 := buildBucketsBT_of_mem (forall_append cert242xBlock4_0Mem cert242xBlock4_1Mem)
def cert242xBlock5_0Specs : List PoolSpec := [(2,[])]
def cert242xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert242xW cert242xR cert242xSlices cert242xBlock5_0Specs
def cert242xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[],[])]
lemma cert242xBlock5_0Ok : checkNodesBT cert242xW cert242xG cert242xMask cert242xBlock5_0Pools cert242xAutos cert242xBucket4 5 cert242xBlock5_0 = true := by decide +kernel
lemma cert242xBlock5_0Mem : ∀ ns ∈ cert242xBlock5_0, Impossible cert242xG 5 (nodeValsBT cert242xW ns).toFinset := checkNodesBT_mem (by decide) cert242xPairs cert242xWOk (buildPoolsBT_sound cert242xSlicesOk) cert242xAutosOk cert242xBucket4Ok cert242xBlock5_0Ok
def cert242xBlock5_1Specs : List PoolSpec := [(0,[]),(4,[])]
def cert242xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert242xW cert242xR cert242xSlices cert242xBlock5_1Specs
def cert242xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,12,4],[0],[0]),([0,1,2,3,15,4],[1],[0])]
lemma cert242xBlock5_1Ok : checkNodesBT cert242xW cert242xG cert242xMask cert242xBlock5_1Pools cert242xAutos cert242xBucket4 5 cert242xBlock5_1 = true := by decide +kernel
lemma cert242xBlock5_1Mem : ∀ ns ∈ cert242xBlock5_1, Impossible cert242xG 5 (nodeValsBT cert242xW ns).toFinset := checkNodesBT_mem (by decide) cert242xPairs cert242xWOk (buildPoolsBT_sound cert242xSlicesOk) cert242xAutosOk cert242xBucket4Ok cert242xBlock5_1Ok
def cert242xBlock5_2Specs : List PoolSpec := [(1,[]),(3,[])]
def cert242xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert242xW cert242xR cert242xSlices cert242xBlock5_2Specs
def cert242xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,17],[1],[0])]
lemma cert242xBlock5_2Ok : checkNodesBT cert242xW cert242xG cert242xMask cert242xBlock5_2Pools cert242xAutos cert242xBucket4 5 cert242xBlock5_2 = true := by decide +kernel
lemma cert242xBlock5_2Mem : ∀ ns ∈ cert242xBlock5_2, Impossible cert242xG 5 (nodeValsBT cert242xW ns).toFinset := checkNodesBT_mem (by decide) cert242xPairs cert242xWOk (buildPoolsBT_sound cert242xSlicesOk) cert242xAutosOk cert242xBucket4Ok cert242xBlock5_2Ok
def cert242xBlock5_3Specs : List PoolSpec := []
def cert242xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert242xW cert242xR cert242xSlices cert242xBlock5_3Specs
def cert242xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert242xBlock5_3Ok : checkNodesBT cert242xW cert242xG cert242xMask cert242xBlock5_3Pools cert242xAutos cert242xBucket4 5 cert242xBlock5_3 = true := by decide +kernel
lemma cert242xBlock5_3Mem : ∀ ns ∈ cert242xBlock5_3, Impossible cert242xG 5 (nodeValsBT cert242xW ns).toFinset := checkNodesBT_mem (by decide) cert242xPairs cert242xWOk (buildPoolsBT_sound cert242xSlicesOk) cert242xAutosOk cert242xBucket4Ok cert242xBlock5_3Ok
def cert242xNodes5 : List NodeSpec := cert242xBlock5_0 ++ cert242xBlock5_1 ++ cert242xBlock5_2 ++ cert242xBlock5_3
def cert242xBucket5 : BT (List (List Nat)) := buildBucketsBT cert242xW cert242xNodes5
lemma cert242xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert242xG 5 xs.toFinset) cert242xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert242xBlock5_0Mem cert242xBlock5_1Mem) cert242xBlock5_2Mem) cert242xBlock5_3Mem)
def cert242xBlock6_0Specs : List PoolSpec := [(2,[]),(1,[]),(0,[]),(4,[]),(3,[])]
def cert242xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert242xW cert242xR cert242xSlices cert242xBlock6_0Specs
def cert242xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert242xBlock6_0Ok : checkNodesBT cert242xW cert242xG cert242xMask cert242xBlock6_0Pools cert242xAutos cert242xBucket5 6 cert242xBlock6_0 = true := by decide +kernel
lemma cert242xBlock6_0Mem : ∀ ns ∈ cert242xBlock6_0, Impossible cert242xG 6 (nodeValsBT cert242xW ns).toFinset := checkNodesBT_mem (by decide) cert242xPairs cert242xWOk (buildPoolsBT_sound cert242xSlicesOk) cert242xAutosOk cert242xBucket5Ok cert242xBlock6_0Ok
def cert242xNodes6 : List NodeSpec := cert242xBlock6_0
def cert242xBucket6 : BT (List (List Nat)) := buildBucketsBT cert242xW cert242xNodes6
lemma cert242xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert242xG 6 xs.toFinset) cert242xBucket6 := buildBucketsBT_of_mem cert242xBlock6_0Mem
lemma cert242xBound : Lower cert242xR cert242xG 7 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 4,32,48),(VAR 5,8,40),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert242xBucket6Ok (by decide +kernel)
def cert241xR := varsOf 255
def cert241xG : Nat := 0xfffffffffffffffffffffffafffff0f0ffffffeeffccffccffffffaa00000000
lemma cert241xBound : Lower cert241xR cert241xG 10 := lift_of (z := 7) (o := 0) (essPairs := [(VAR 0,32,33),(VAR 1,64,66),(VAR 2,128,132)]) (by decide +kernel) cert242xBound
namespace Graph17
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 5) || (x 4 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[8,4]⟩,⟨.and,[5,9]⟩,⟨.or,[1,3]⟩,⟨.or,[11,7]⟩,⟨.and,[6,12]⟩,⟨.or,[2,4]⟩,⟨.and,[7,14]⟩,⟨.or,[10,13]⟩,⟨.or,[16,15]⟩],17⟩

theorem upperSize : upperCircuit.size = 10 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert241xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    10 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert241xG ≠ 0 := by decide
  have hlt : cert241xG < 2^256 := by decide
  have hbit : cert241xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert241xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert241xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 10 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph17
end Frontier
