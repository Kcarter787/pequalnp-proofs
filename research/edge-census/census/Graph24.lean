import Graph23
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert403xR : List Nat := varsOf 77
def cert403xG : Nat := 0xfafafafafafafafaf000f000f000f000fafafafafafafafaf000f000f000f000
def cert403xPos : List Nat := [12,12,13,13,65,68,68,73]
def cert403xNeg : List Nat := [4,8,5,9,1,4,64,9]
def cert403xMask : Nat := fullMask 8
def cert403xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x9c,0x9c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x6f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def cert403xSteps : List (Nat × Nat × Nat) := []
def cert403xW : BT Decor := buildWiresBT 2 cert403xBase cert403xSteps
def cert403xAutoList : List (List (Nat × Nat)) := [[]]
def cert403xAutos : BT (List (Nat × Nat)) := btOfList 1 cert403xAutoList
lemma cert403xPairs : goodPairs cert403xG cert403xPos cert403xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert403xBaseOk : ∀ x ∈ cert403xBase, faithful cert403xPos cert403xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert403xWOk : btAll (fun x => faithful cert403xPos cert403xNeg x ∧ x.1 < 2^256) cert403xW := buildWiresBT_faithful cert403xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert403xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert403xG = cert403xG) cert403xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert403xSliceList : List (Option (Nat × Nat)) := []
def cert403xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert403xSliceList
lemma cert403xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert403xR cert403xG p.1 p.2) cert403xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert403xR cert403xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert403xEmpty : BT (List (List Nat)) := BT.empty
lemma cert403xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert403xG (3 - 1) xs.toFinset) cert403xEmpty := trivial
def cert403xBlock3_0Specs : List PoolSpec := []
def cert403xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert403xW cert403xR cert403xSlices cert403xBlock3_0Specs
def cert403xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert403xBlock3_0Ok : checkNodesBT cert403xW cert403xG cert403xMask cert403xBlock3_0Pools cert403xAutos cert403xEmpty 3 cert403xBlock3_0 = true := by decide +kernel
lemma cert403xBlock3_0Mem : ∀ ns ∈ cert403xBlock3_0, Impossible cert403xG 3 (nodeValsBT cert403xW ns).toFinset := checkNodesBT_mem (by decide) cert403xPairs cert403xWOk (buildPoolsBT_sound cert403xSlicesOk) cert403xAutosOk cert403xEmptyOk cert403xBlock3_0Ok
def cert403xNodes3 : List NodeSpec := cert403xBlock3_0
def cert403xBucket3 : BT (List (List Nat)) := buildBucketsBT cert403xW cert403xNodes3
lemma cert403xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert403xG 3 xs.toFinset) cert403xBucket3 := buildBucketsBT_of_mem cert403xBlock3_0Mem
lemma cert403xBound : Lower cert403xR cert403xG 4 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,8,12),(VAR 3,4,12),(VAR 6,1,65)]) (by decide +kernel) cert403xBucket3Ok (by decide +kernel)
def cert404xR : List Nat := varsOf 92
def cert404xG : Nat := 0xfffff0f0fffff0f0f000f000f000f000fffff0f0fffff0f0f000f000f000f000
def cert404xPos : List Nat := [12,12,28,28,68,68,88]
def cert404xNeg : List Nat := [4,8,20,24,4,64,24]
def cert404xMask : Nat := fullMask 7
def cert404xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4f,0x4a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert404xSteps : List (Nat × Nat × Nat) := []
def cert404xW : BT Decor := buildWiresBT 2 cert404xBase cert404xSteps
def cert404xAutoList : List (List (Nat × Nat)) := [[]]
def cert404xAutos : BT (List (Nat × Nat)) := btOfList 1 cert404xAutoList
lemma cert404xPairs : goodPairs cert404xG cert404xPos cert404xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert404xBaseOk : ∀ x ∈ cert404xBase, faithful cert404xPos cert404xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert404xWOk : btAll (fun x => faithful cert404xPos cert404xNeg x ∧ x.1 < 2^256) cert404xW := buildWiresBT_faithful cert404xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert404xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert404xG = cert404xG) cert404xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert404xSliceList : List (Option (Nat × Nat)) := []
def cert404xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert404xSliceList
lemma cert404xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert404xR cert404xG p.1 p.2) cert404xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert404xR cert404xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert404xEmpty : BT (List (List Nat)) := BT.empty
lemma cert404xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert404xG (3 - 1) xs.toFinset) cert404xEmpty := trivial
def cert404xBlock3_0Specs : List PoolSpec := []
def cert404xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert404xW cert404xR cert404xSlices cert404xBlock3_0Specs
def cert404xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert404xBlock3_0Ok : checkNodesBT cert404xW cert404xG cert404xMask cert404xBlock3_0Pools cert404xAutos cert404xEmpty 3 cert404xBlock3_0 = true := by decide +kernel
lemma cert404xBlock3_0Mem : ∀ ns ∈ cert404xBlock3_0, Impossible cert404xG 3 (nodeValsBT cert404xW ns).toFinset := checkNodesBT_mem (by decide) cert404xPairs cert404xWOk (buildPoolsBT_sound cert404xSlicesOk) cert404xAutosOk cert404xEmptyOk cert404xBlock3_0Ok
def cert404xNodes3 : List NodeSpec := cert404xBlock3_0
def cert404xBucket3 : BT (List (List Nat)) := buildBucketsBT cert404xW cert404xNodes3
lemma cert404xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert404xG 3 xs.toFinset) cert404xBucket3 := buildBucketsBT_of_mem cert404xBlock3_0Mem
lemma cert404xBound : Lower cert404xR cert404xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,64,80),(VAR 6,4,68)]) (by decide +kernel) cert404xBucket3Ok (by decide +kernel)
def cert405xR : List Nat := varsOf 113
def cert405xG : Nat := 0xffffaaaaffffaaaaffff000000000000ffffaaaaffffaaaaffff000000000000
def cert405xPos : List Nat := [48,48,49,49,65,80,80,97]
def cert405xNeg : List Nat := [16,32,17,33,1,16,64,33]
def cert405xMask : Nat := fullMask 8
def cert405xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x9c,0x9c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x6f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def cert405xSteps : List (Nat × Nat × Nat) := []
def cert405xW : BT Decor := buildWiresBT 2 cert405xBase cert405xSteps
def cert405xAutoList : List (List (Nat × Nat)) := [[]]
def cert405xAutos : BT (List (Nat × Nat)) := btOfList 1 cert405xAutoList
lemma cert405xPairs : goodPairs cert405xG cert405xPos cert405xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert405xBaseOk : ∀ x ∈ cert405xBase, faithful cert405xPos cert405xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert405xWOk : btAll (fun x => faithful cert405xPos cert405xNeg x ∧ x.1 < 2^256) cert405xW := buildWiresBT_faithful cert405xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert405xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert405xG = cert405xG) cert405xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert405xSliceList : List (Option (Nat × Nat)) := []
def cert405xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert405xSliceList
lemma cert405xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert405xR cert405xG p.1 p.2) cert405xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert405xR cert405xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert405xEmpty : BT (List (List Nat)) := BT.empty
lemma cert405xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert405xG (3 - 1) xs.toFinset) cert405xEmpty := trivial
def cert405xBlock3_0Specs : List PoolSpec := []
def cert405xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert405xW cert405xR cert405xSlices cert405xBlock3_0Specs
def cert405xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert405xBlock3_0Ok : checkNodesBT cert405xW cert405xG cert405xMask cert405xBlock3_0Pools cert405xAutos cert405xEmpty 3 cert405xBlock3_0 = true := by decide +kernel
lemma cert405xBlock3_0Mem : ∀ ns ∈ cert405xBlock3_0, Impossible cert405xG 3 (nodeValsBT cert405xW ns).toFinset := checkNodesBT_mem (by decide) cert405xPairs cert405xWOk (buildPoolsBT_sound cert405xSlicesOk) cert405xAutosOk cert405xEmptyOk cert405xBlock3_0Ok
def cert405xNodes3 : List NodeSpec := cert405xBlock3_0
def cert405xBucket3 : BT (List (List Nat)) := buildBucketsBT cert405xW cert405xNodes3
lemma cert405xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert405xG 3 xs.toFinset) cert405xBucket3 := buildBucketsBT_of_mem cert405xBlock3_0Mem
lemma cert405xBound : Lower cert405xR cert405xG 4 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65)]) (by decide +kernel) cert405xBucket3Ok (by decide +kernel)
def cert402xR : List Nat := varsOf 125
def cert402xG : Nat := 0xfffffafafffffafafffff000f000f000fffffafafffffafafffff000f000f000
def cert402xPos : List Nat := [12,12,13,13,28,28,44,44,48,48,49,49,52,52,56,56,65,65,68,68,73,73,80,80,97,97]
def cert402xNeg : List Nat := [4,8,5,9,20,24,36,40,16,32,17,33,20,36,24,40,1,64,4,64,9,72,16,64,33,96]
def cert402xMask : Nat := fullMask 26
def cert402xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3330c0c,0x1110c0c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc30ff,0x43055),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x30c0ff,0x30c0aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc0ff30,0x405530),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x300ffc0,0x300aac0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff0000,0x2aa0000)]
def cert402xSteps : List (Nat × Nat × Nat) := [(3,0,5)]
def cert402xW : BT Decor := buildWiresBT 3 cert402xBase cert402xSteps
def cert402xAutoList : List (List (Nat × Nat)) := [[]]
def cert402xAutos : BT (List (Nat × Nat)) := btOfList 1 cert402xAutoList
lemma cert402xPairs : goodPairs cert402xG cert402xPos cert402xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert402xBaseOk : ∀ x ∈ cert402xBase, faithful cert402xPos cert402xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert402xWOk : btAll (fun x => faithful cert402xPos cert402xNeg x ∧ x.1 < 2^256) cert402xW := buildWiresBT_faithful cert402xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert402xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert402xG = cert402xG) cert402xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert402xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 33 0,4),some (subcubeFast 16 32,4),some (subcubeFast 12 0,4),some (subcubeFast 4 8,4)]
def cert402xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert402xSliceList
lemma cert402xSlice0 : Slice cert402xR cert402xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert403xR) (qGoal := cert403xG) (by decide +kernel) cert403xBound
lemma cert402xSlice1 : Slice cert402xR cert402xG (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert404xR) (qGoal := cert404xG) (by decide +kernel) cert404xBound
lemma cert402xSlice2 : Slice cert402xR cert402xG (subcubeFast 16 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert403xR) (qGoal := cert403xG) (by decide +kernel) cert403xBound
lemma cert402xSlice3 : Slice cert402xR cert402xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert405xR) (qGoal := cert405xG) (by decide +kernel) cert405xBound
lemma cert402xSlice4 : Slice cert402xR cert402xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert405xR) (qGoal := cert405xG) (by decide +kernel) cert405xBound
lemma cert402xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert402xR cert402xG p.1 p.2) cert402xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert402xR cert402xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert402xSlice0) (forall_cons (fun _ h => by cases h; exact cert402xSlice1) (forall_cons (fun _ h => by cases h; exact cert402xSlice2) (forall_cons (fun _ h => by cases h; exact cert402xSlice3) (forall_cons (fun _ h => by cases h; exact cert402xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert402xEmpty : BT (List (List Nat)) := BT.empty
lemma cert402xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert402xG (5 - 1) xs.toFinset) cert402xEmpty := trivial
def cert402xBlock5_0Specs : List PoolSpec := []
def cert402xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert402xW cert402xR cert402xSlices cert402xBlock5_0Specs
def cert402xBlock5_0 : List NodeSpec := [([6,1,2,3,4,5],[],[])]
lemma cert402xBlock5_0Ok : checkNodesBT cert402xW cert402xG cert402xMask cert402xBlock5_0Pools cert402xAutos cert402xEmpty 5 cert402xBlock5_0 = true := by decide +kernel
lemma cert402xBlock5_0Mem : ∀ ns ∈ cert402xBlock5_0, Impossible cert402xG 5 (nodeValsBT cert402xW ns).toFinset := checkNodesBT_mem (by decide) cert402xPairs cert402xWOk (buildPoolsBT_sound cert402xSlicesOk) cert402xAutosOk cert402xEmptyOk cert402xBlock5_0Ok
def cert402xNodes5 : List NodeSpec := cert402xBlock5_0
def cert402xBucket5 : BT (List (List Nat)) := buildBucketsBT cert402xW cert402xNodes5
lemma cert402xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert402xG 5 xs.toFinset) cert402xBucket5 := buildBucketsBT_of_mem cert402xBlock5_0Mem
def cert402xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert402xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert402xW cert402xR cert402xSlices cert402xBlock6_0Specs
def cert402xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert402xBlock6_0Ok : checkNodesBT cert402xW cert402xG cert402xMask cert402xBlock6_0Pools cert402xAutos cert402xBucket5 6 cert402xBlock6_0 = true := by decide +kernel
lemma cert402xBlock6_0Mem : ∀ ns ∈ cert402xBlock6_0, Impossible cert402xG 6 (nodeValsBT cert402xW ns).toFinset := checkNodesBT_mem (by decide) cert402xPairs cert402xWOk (buildPoolsBT_sound cert402xSlicesOk) cert402xAutosOk cert402xBucket5Ok cert402xBlock6_0Ok
def cert402xNodes6 : List NodeSpec := cert402xBlock6_0
def cert402xBucket6 : BT (List (List Nat)) := buildBucketsBT cert402xW cert402xNodes6
lemma cert402xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert402xG 6 xs.toFinset) cert402xBucket6 := buildBucketsBT_of_mem cert402xBlock6_0Mem
lemma cert402xBound : Lower cert402xR cert402xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65)]) (by decide +kernel) cert402xBucket6Ok (by decide +kernel)
def cert407xR : List Nat := varsOf 142
def cert407xG : Nat := 0xffccffccffccffccffccffccffccffccf000f000f000f000f000f000f000f000
def cert407xPos : List Nat := [12,12,14,14,130,134,136,136]
def cert407xNeg : List Nat := [4,8,6,10,2,6,8,128]
def cert407xMask : Nat := fullMask 8
def cert407xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert407xSteps : List (Nat × Nat × Nat) := []
def cert407xW : BT Decor := buildWiresBT 2 cert407xBase cert407xSteps
def cert407xAutoList : List (List (Nat × Nat)) := [[]]
def cert407xAutos : BT (List (Nat × Nat)) := btOfList 1 cert407xAutoList
lemma cert407xPairs : goodPairs cert407xG cert407xPos cert407xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert407xBaseOk : ∀ x ∈ cert407xBase, faithful cert407xPos cert407xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert407xWOk : btAll (fun x => faithful cert407xPos cert407xNeg x ∧ x.1 < 2^256) cert407xW := buildWiresBT_faithful cert407xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert407xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert407xG = cert407xG) cert407xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert407xSliceList : List (Option (Nat × Nat)) := []
def cert407xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert407xSliceList
lemma cert407xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert407xR cert407xG p.1 p.2) cert407xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert407xR cert407xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert407xEmpty : BT (List (List Nat)) := BT.empty
lemma cert407xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert407xG (3 - 1) xs.toFinset) cert407xEmpty := trivial
def cert407xBlock3_0Specs : List PoolSpec := []
def cert407xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert407xW cert407xR cert407xSlices cert407xBlock3_0Specs
def cert407xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert407xBlock3_0Ok : checkNodesBT cert407xW cert407xG cert407xMask cert407xBlock3_0Pools cert407xAutos cert407xEmpty 3 cert407xBlock3_0 = true := by decide +kernel
lemma cert407xBlock3_0Mem : ∀ ns ∈ cert407xBlock3_0, Impossible cert407xG 3 (nodeValsBT cert407xW ns).toFinset := checkNodesBT_mem (by decide) cert407xPairs cert407xWOk (buildPoolsBT_sound cert407xSlicesOk) cert407xAutosOk cert407xEmptyOk cert407xBlock3_0Ok
def cert407xNodes3 : List NodeSpec := cert407xBlock3_0
def cert407xBucket3 : BT (List (List Nat)) := buildBucketsBT cert407xW cert407xNodes3
lemma cert407xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert407xG 3 xs.toFinset) cert407xBucket3 := buildBucketsBT_of_mem cert407xBlock3_0Mem
lemma cert407xBound : Lower cert407xR cert407xG 4 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 7,2,130)]) (by decide +kernel) cert407xBucket3Ok (by decide +kernel)
def cert408xR : List Nat := varsOf 172
def cert408xG : Nat := 0xffffffffff00ff00ffffffffff00ff00f000f000f000f000f000f000f000f000
def cert408xPos : List Nat := [12,12,44,44,136,136,164]
def cert408xNeg : List Nat := [4,8,36,40,8,128,36]
def cert408xMask : Nat := fullMask 7
def cert408xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x45),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert408xSteps : List (Nat × Nat × Nat) := []
def cert408xW : BT Decor := buildWiresBT 2 cert408xBase cert408xSteps
def cert408xAutoList : List (List (Nat × Nat)) := [[]]
def cert408xAutos : BT (List (Nat × Nat)) := btOfList 1 cert408xAutoList
lemma cert408xPairs : goodPairs cert408xG cert408xPos cert408xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert408xBaseOk : ∀ x ∈ cert408xBase, faithful cert408xPos cert408xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert408xWOk : btAll (fun x => faithful cert408xPos cert408xNeg x ∧ x.1 < 2^256) cert408xW := buildWiresBT_faithful cert408xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert408xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert408xG = cert408xG) cert408xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert408xSliceList : List (Option (Nat × Nat)) := []
def cert408xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert408xSliceList
lemma cert408xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert408xR cert408xG p.1 p.2) cert408xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert408xR cert408xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert408xEmpty : BT (List (List Nat)) := BT.empty
lemma cert408xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert408xG (3 - 1) xs.toFinset) cert408xEmpty := trivial
def cert408xBlock3_0Specs : List PoolSpec := []
def cert408xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert408xW cert408xR cert408xSlices cert408xBlock3_0Specs
def cert408xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert408xBlock3_0Ok : checkNodesBT cert408xW cert408xG cert408xMask cert408xBlock3_0Pools cert408xAutos cert408xEmpty 3 cert408xBlock3_0 = true := by decide +kernel
lemma cert408xBlock3_0Mem : ∀ ns ∈ cert408xBlock3_0, Impossible cert408xG 3 (nodeValsBT cert408xW ns).toFinset := checkNodesBT_mem (by decide) cert408xPairs cert408xWOk (buildPoolsBT_sound cert408xSlicesOk) cert408xAutosOk cert408xEmptyOk cert408xBlock3_0Ok
def cert408xNodes3 : List NodeSpec := cert408xBlock3_0
def cert408xBucket3 : BT (List (List Nat)) := buildBucketsBT cert408xW cert408xNodes3
lemma cert408xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert408xG 3 xs.toFinset) cert408xBucket3 := buildBucketsBT_of_mem cert408xBlock3_0Mem
lemma cert408xBound : Lower cert408xR cert408xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,128,160),(VAR 7,8,136)]) (by decide +kernel) cert408xBucket3Ok (by decide +kernel)
def cert409xR : List Nat := varsOf 178
def cert409xG : Nat := 0xffffffffccccccccffffffffccccccccffff000000000000ffff000000000000
def cert409xPos : List Nat := [48,48,50,50,130,146,160,160]
def cert409xNeg : List Nat := [16,32,18,34,2,18,32,128]
def cert409xMask : Nat := fullMask 8
def cert409xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert409xSteps : List (Nat × Nat × Nat) := []
def cert409xW : BT Decor := buildWiresBT 2 cert409xBase cert409xSteps
def cert409xAutoList : List (List (Nat × Nat)) := [[]]
def cert409xAutos : BT (List (Nat × Nat)) := btOfList 1 cert409xAutoList
lemma cert409xPairs : goodPairs cert409xG cert409xPos cert409xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert409xBaseOk : ∀ x ∈ cert409xBase, faithful cert409xPos cert409xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert409xWOk : btAll (fun x => faithful cert409xPos cert409xNeg x ∧ x.1 < 2^256) cert409xW := buildWiresBT_faithful cert409xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert409xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert409xG = cert409xG) cert409xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert409xSliceList : List (Option (Nat × Nat)) := []
def cert409xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert409xSliceList
lemma cert409xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert409xR cert409xG p.1 p.2) cert409xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert409xR cert409xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert409xEmpty : BT (List (List Nat)) := BT.empty
lemma cert409xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert409xG (3 - 1) xs.toFinset) cert409xEmpty := trivial
def cert409xBlock3_0Specs : List PoolSpec := []
def cert409xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert409xW cert409xR cert409xSlices cert409xBlock3_0Specs
def cert409xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert409xBlock3_0Ok : checkNodesBT cert409xW cert409xG cert409xMask cert409xBlock3_0Pools cert409xAutos cert409xEmpty 3 cert409xBlock3_0 = true := by decide +kernel
lemma cert409xBlock3_0Mem : ∀ ns ∈ cert409xBlock3_0, Impossible cert409xG 3 (nodeValsBT cert409xW ns).toFinset := checkNodesBT_mem (by decide) cert409xPairs cert409xWOk (buildPoolsBT_sound cert409xSlicesOk) cert409xAutosOk cert409xEmptyOk cert409xBlock3_0Ok
def cert409xNodes3 : List NodeSpec := cert409xBlock3_0
def cert409xBucket3 : BT (List (List Nat)) := buildBucketsBT cert409xW cert409xNodes3
lemma cert409xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert409xG 3 xs.toFinset) cert409xBucket3 := buildBucketsBT_of_mem cert409xBlock3_0Mem
lemma cert409xBound : Lower cert409xR cert409xG 4 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 4,32,48),(VAR 5,16,48),(VAR 7,2,130)]) (by decide +kernel) cert409xBucket3Ok (by decide +kernel)
def cert406xR : List Nat := varsOf 190
def cert406xG : Nat := 0xffffffffffccffccffffffffffccffccfffff000f000f000fffff000f000f000
def cert406xPos : List Nat := [12,12,14,14,28,28,44,44,48,48,50,50,52,52,56,56,130,130,134,134,136,136,146,146,160,160]
def cert406xNeg : List Nat := [4,8,6,10,20,24,36,40,16,32,18,34,20,36,24,40,2,128,6,132,8,128,18,144,32,128]
def cert406xMask : Nat := fullMask 26
def cert406xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xcf0c0c,0x450c0c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc30ff,0xc3055),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x30c0ff,0x10c0aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc0ff30,0xc05530),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x300ffc0,0x100aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert406xSteps : List (Nat × Nat × Nat) := [(3,0,5)]
def cert406xW : BT Decor := buildWiresBT 3 cert406xBase cert406xSteps
def cert406xAutoList : List (List (Nat × Nat)) := [[]]
def cert406xAutos : BT (List (Nat × Nat)) := btOfList 1 cert406xAutoList
lemma cert406xPairs : goodPairs cert406xG cert406xPos cert406xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert406xBaseOk : ∀ x ∈ cert406xBase, faithful cert406xPos cert406xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert406xWOk : btAll (fun x => faithful cert406xPos cert406xNeg x ∧ x.1 < 2^256) cert406xW := buildWiresBT_faithful cert406xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert406xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert406xG = cert406xG) cert406xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert406xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 32 16,4),some (subcubeFast 18 0,4),some (subcubeFast 12 0,4),some (subcubeFast 8 4,4)]
def cert406xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert406xSliceList
lemma cert406xSlice0 : Slice cert406xR cert406xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert407xR) (qGoal := cert407xG) (by decide +kernel) cert407xBound
lemma cert406xSlice1 : Slice cert406xR cert406xG (subcubeFast 32 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert407xR) (qGoal := cert407xG) (by decide +kernel) cert407xBound
lemma cert406xSlice2 : Slice cert406xR cert406xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert408xR) (qGoal := cert408xG) (by decide +kernel) cert408xBound
lemma cert406xSlice3 : Slice cert406xR cert406xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert409xR) (qGoal := cert409xG) (by decide +kernel) cert409xBound
lemma cert406xSlice4 : Slice cert406xR cert406xG (subcubeFast 8 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert409xR) (qGoal := cert409xG) (by decide +kernel) cert409xBound
lemma cert406xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert406xR cert406xG p.1 p.2) cert406xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert406xR cert406xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert406xSlice0) (forall_cons (fun _ h => by cases h; exact cert406xSlice1) (forall_cons (fun _ h => by cases h; exact cert406xSlice2) (forall_cons (fun _ h => by cases h; exact cert406xSlice3) (forall_cons (fun _ h => by cases h; exact cert406xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert406xEmpty : BT (List (List Nat)) := BT.empty
lemma cert406xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert406xG (5 - 1) xs.toFinset) cert406xEmpty := trivial
def cert406xBlock5_0Specs : List PoolSpec := []
def cert406xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert406xW cert406xR cert406xSlices cert406xBlock5_0Specs
def cert406xBlock5_0 : List NodeSpec := [([6,1,2,3,4,5],[],[])]
lemma cert406xBlock5_0Ok : checkNodesBT cert406xW cert406xG cert406xMask cert406xBlock5_0Pools cert406xAutos cert406xEmpty 5 cert406xBlock5_0 = true := by decide +kernel
lemma cert406xBlock5_0Mem : ∀ ns ∈ cert406xBlock5_0, Impossible cert406xG 5 (nodeValsBT cert406xW ns).toFinset := checkNodesBT_mem (by decide) cert406xPairs cert406xWOk (buildPoolsBT_sound cert406xSlicesOk) cert406xAutosOk cert406xEmptyOk cert406xBlock5_0Ok
def cert406xNodes5 : List NodeSpec := cert406xBlock5_0
def cert406xBucket5 : BT (List (List Nat)) := buildBucketsBT cert406xW cert406xNodes5
lemma cert406xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert406xG 5 xs.toFinset) cert406xBucket5 := buildBucketsBT_of_mem cert406xBlock5_0Mem
def cert406xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert406xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert406xW cert406xR cert406xSlices cert406xBlock6_0Specs
def cert406xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert406xBlock6_0Ok : checkNodesBT cert406xW cert406xG cert406xMask cert406xBlock6_0Pools cert406xAutos cert406xBucket5 6 cert406xBlock6_0 = true := by decide +kernel
lemma cert406xBlock6_0Mem : ∀ ns ∈ cert406xBlock6_0, Impossible cert406xG 6 (nodeValsBT cert406xW ns).toFinset := checkNodesBT_mem (by decide) cert406xPairs cert406xWOk (buildPoolsBT_sound cert406xSlicesOk) cert406xAutosOk cert406xBucket5Ok cert406xBlock6_0Ok
def cert406xNodes6 : List NodeSpec := cert406xBlock6_0
def cert406xBucket6 : BT (List (List Nat)) := buildBucketsBT cert406xW cert406xNodes6
lemma cert406xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert406xG 6 xs.toFinset) cert406xBucket6 := buildBucketsBT_of_mem cert406xBlock6_0Mem
lemma cert406xBound : Lower cert406xR cert406xG 7 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,32,48),(VAR 5,16,48),(VAR 7,2,130)]) (by decide +kernel) cert406xBucket6Ok (by decide +kernel)
def cert411xR : List Nat := varsOf 204
def cert411xG : Nat := 0xfff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f000f000f000f000
def cert411xPos : List Nat := [12,12,68,68,196,196,200]
def cert411xNeg : List Nat := [4,8,4,64,132,192,192]
def cert411xMask : Nat := fullMask 7
def cert411xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert411xSteps : List (Nat × Nat × Nat) := []
def cert411xW : BT Decor := buildWiresBT 2 cert411xBase cert411xSteps
def cert411xAutoList : List (List (Nat × Nat)) := [[]]
def cert411xAutos : BT (List (Nat × Nat)) := btOfList 1 cert411xAutoList
lemma cert411xPairs : goodPairs cert411xG cert411xPos cert411xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert411xBaseOk : ∀ x ∈ cert411xBase, faithful cert411xPos cert411xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert411xWOk : btAll (fun x => faithful cert411xPos cert411xNeg x ∧ x.1 < 2^256) cert411xW := buildWiresBT_faithful cert411xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert411xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert411xG = cert411xG) cert411xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert411xSliceList : List (Option (Nat × Nat)) := []
def cert411xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert411xSliceList
lemma cert411xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert411xR cert411xG p.1 p.2) cert411xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert411xR cert411xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert411xEmpty : BT (List (List Nat)) := BT.empty
lemma cert411xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert411xG (3 - 1) xs.toFinset) cert411xEmpty := trivial
def cert411xBlock3_0Specs : List PoolSpec := []
def cert411xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert411xW cert411xR cert411xSlices cert411xBlock3_0Specs
def cert411xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert411xBlock3_0Ok : checkNodesBT cert411xW cert411xG cert411xMask cert411xBlock3_0Pools cert411xAutos cert411xEmpty 3 cert411xBlock3_0 = true := by decide +kernel
lemma cert411xBlock3_0Mem : ∀ ns ∈ cert411xBlock3_0, Impossible cert411xG 3 (nodeValsBT cert411xW ns).toFinset := checkNodesBT_mem (by decide) cert411xPairs cert411xWOk (buildPoolsBT_sound cert411xSlicesOk) cert411xAutosOk cert411xEmptyOk cert411xBlock3_0Ok
def cert411xNodes3 : List NodeSpec := cert411xBlock3_0
def cert411xBucket3 : BT (List (List Nat)) := buildBucketsBT cert411xW cert411xNodes3
lemma cert411xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert411xG 3 xs.toFinset) cert411xBucket3 := buildBucketsBT_of_mem cert411xBlock3_0Mem
lemma cert411xBound : Lower cert411xR cert411xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert411xBucket3Ok (by decide +kernel)
def cert410xR : List Nat := varsOf 207
def cert410xG : Nat := 0xfffefffefffefffeffccffccffccffccfafafafafafafafaf000f000f000f000
def cert410xPos : List Nat := [12,12,13,13,14,14,65,65,67,67,68,68,73,73,130,130,131,131,134,134,136,136,193,193,194,194,196,200]
def cert410xNeg : List Nat := [4,8,5,9,6,10,1,64,3,66,4,64,9,72,2,128,3,129,6,132,8,128,129,192,66,192,192,192]
def cert410xMask : Nat := fullMask 28
def cert410xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc333cc,0x43114c),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x30fc330,0x1054330),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x40c0c3f,0xc0415),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x830303f,0x10302a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfc03fc0,0xf802a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffc000,0xeea8000)]
def cert410xSteps : List (Nat × Nat × Nat) := []
def cert410xW : BT Decor := buildWiresBT 3 cert410xBase cert410xSteps
def cert410xAutoList : List (List (Nat × Nat)) := [[]]
def cert410xAutos : BT (List (Nat × Nat)) := btOfList 1 cert410xAutoList
lemma cert410xPairs : goodPairs cert410xG cert410xPos cert410xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert410xBaseOk : ∀ x ∈ cert410xBase, faithful cert410xPos cert410xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert410xWOk : btAll (fun x => faithful cert410xPos cert410xNeg x ∧ x.1 < 2^256) cert410xW := buildWiresBT_faithful cert410xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert410xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert410xG = cert410xG) cert410xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert410xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,4),some (subcubeFast 64 1,4),some (subcubeFast 3 0,4)]
def cert410xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert410xSliceList
lemma cert410xSlice0 : Slice cert410xR cert410xG (subcubeFast 128 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert403xR) (qGoal := cert403xG) (by decide +kernel) cert403xBound
lemma cert410xSlice1 : Slice cert410xR cert410xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert407xR) (qGoal := cert407xG) (by decide +kernel) cert407xBound
lemma cert410xSlice2 : Slice cert410xR cert410xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert411xR) (qGoal := cert411xG) (by decide +kernel) cert411xBound
lemma cert410xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert410xR cert410xG p.1 p.2) cert410xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert410xR cert410xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert410xSlice0) (forall_cons (fun _ h => by cases h; exact cert410xSlice1) (forall_cons (fun _ h => by cases h; exact cert410xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert410xEmpty : BT (List (List Nat)) := BT.empty
lemma cert410xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert410xG (6 - 1) xs.toFinset) cert410xEmpty := trivial
def cert410xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert410xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert410xW cert410xR cert410xSlices cert410xBlock6_0Specs
def cert410xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert410xBlock6_0Ok : checkNodesBT cert410xW cert410xG cert410xMask cert410xBlock6_0Pools cert410xAutos cert410xEmpty 6 cert410xBlock6_0 = true := by decide +kernel
lemma cert410xBlock6_0Mem : ∀ ns ∈ cert410xBlock6_0, Impossible cert410xG 6 (nodeValsBT cert410xW ns).toFinset := checkNodesBT_mem (by decide) cert410xPairs cert410xWOk (buildPoolsBT_sound cert410xSlicesOk) cert410xAutosOk cert410xEmptyOk cert410xBlock6_0Ok
def cert410xNodes6 : List NodeSpec := cert410xBlock6_0
def cert410xBucket6 : BT (List (List Nat)) := buildBucketsBT cert410xW cert410xNodes6
lemma cert410xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert410xG 6 xs.toFinset) cert410xBucket6 := buildBucketsBT_of_mem cert410xBlock6_0Mem
lemma cert410xBound : Lower cert410xR cert410xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert410xBucket6Ok (by decide +kernel)
def cert412xR : List Nat := varsOf 222
def cert412xG : Nat := 0xfffffffcfffffffcffccffccffccffccfffff0f0fffff0f0f000f000f000f000
def cert412xPos : List Nat := [12,12,14,14,28,28,68,68,70,80,80,82,88,88,130,130,134,134,136,136,146,146,194,194,196,196,200,208]
def cert412xNeg : List Nat := [4,8,6,10,20,24,4,64,6,16,64,66,24,72,2,128,6,132,8,128,18,144,66,192,132,192,192,192]
def cert412xMask : Nat := fullMask 28
def cert412xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf3c90c,0x51490c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30301ff,0x1030155),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x40c303f,0x4302a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8303e30,0x301230),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfc03fc0,0xec02c80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffc000,0xfaa8000)]
def cert412xSteps : List (Nat × Nat × Nat) := []
def cert412xW : BT Decor := buildWiresBT 3 cert412xBase cert412xSteps
def cert412xAutoList : List (List (Nat × Nat)) := [[]]
def cert412xAutos : BT (List (Nat × Nat)) := btOfList 1 cert412xAutoList
lemma cert412xPairs : goodPairs cert412xG cert412xPos cert412xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert412xBaseOk : ∀ x ∈ cert412xBase, faithful cert412xPos cert412xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert412xWOk : btAll (fun x => faithful cert412xPos cert412xNeg x ∧ x.1 < 2^256) cert412xW := buildWiresBT_faithful cert412xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert412xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert412xG = cert412xG) cert412xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert412xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,4),some (subcubeFast 64 16,4),some (subcubeFast 18 0,4)]
def cert412xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert412xSliceList
lemma cert412xSlice0 : Slice cert412xR cert412xG (subcubeFast 128 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert404xR) (qGoal := cert404xG) (by decide +kernel) cert404xBound
lemma cert412xSlice1 : Slice cert412xR cert412xG (subcubeFast 64 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert407xR) (qGoal := cert407xG) (by decide +kernel) cert407xBound
lemma cert412xSlice2 : Slice cert412xR cert412xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert411xR) (qGoal := cert411xG) (by decide +kernel) cert411xBound
lemma cert412xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert412xR cert412xG p.1 p.2) cert412xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert412xR cert412xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert412xSlice0) (forall_cons (fun _ h => by cases h; exact cert412xSlice1) (forall_cons (fun _ h => by cases h; exact cert412xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert412xEmpty : BT (List (List Nat)) := BT.empty
lemma cert412xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert412xG (6 - 1) xs.toFinset) cert412xEmpty := trivial
def cert412xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert412xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert412xW cert412xR cert412xSlices cert412xBlock6_0Specs
def cert412xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert412xBlock6_0Ok : checkNodesBT cert412xW cert412xG cert412xMask cert412xBlock6_0Pools cert412xAutos cert412xEmpty 6 cert412xBlock6_0 = true := by decide +kernel
lemma cert412xBlock6_0Mem : ∀ ns ∈ cert412xBlock6_0, Impossible cert412xG 6 (nodeValsBT cert412xW ns).toFinset := checkNodesBT_mem (by decide) cert412xPairs cert412xWOk (buildPoolsBT_sound cert412xSlicesOk) cert412xAutosOk cert412xEmptyOk cert412xBlock6_0Ok
def cert412xNodes6 : List NodeSpec := cert412xBlock6_0
def cert412xBucket6 : BT (List (List Nat)) := buildBucketsBT cert412xW cert412xNodes6
lemma cert412xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert412xG 6 xs.toFinset) cert412xBucket6 := buildBucketsBT_of_mem cert412xBlock6_0Mem
lemma cert412xBound : Lower cert412xR cert412xG 7 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,64,80),(VAR 6,4,68),(VAR 7,2,130)]) (by decide +kernel) cert412xBucket6Ok (by decide +kernel)
def cert413xR : List Nat := varsOf 237
def cert413xG : Nat := 0xfffffffffffafffaffffffffff00ff00fafafafafafafafaf000f000f000f000
def cert413xPos : List Nat := [12,12,13,13,44,44,65,65,68,68,73,73,97,97,136,136,137,160,161,164,164,193,193,196,200,200,224]
def cert413xNeg : List Nat := [4,8,5,9,36,40,1,64,4,64,9,72,33,96,8,128,9,128,129,36,132,129,192,192,72,192,192]
def cert413xMask : Nat := fullMask 27
def cert413xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x653ccc,0x25144c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x98033f,0x180115),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x301cc3f,0x1014c2a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x41e3030,0x83030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e03fc0,0x7c02a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x6f68000)]
def cert413xSteps : List (Nat × Nat × Nat) := []
def cert413xW : BT Decor := buildWiresBT 3 cert413xBase cert413xSteps
def cert413xAutoList : List (List (Nat × Nat)) := [[]]
def cert413xAutos : BT (List (Nat × Nat)) := btOfList 1 cert413xAutoList
lemma cert413xPairs : goodPairs cert413xG cert413xPos cert413xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert413xBaseOk : ∀ x ∈ cert413xBase, faithful cert413xPos cert413xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert413xWOk : btAll (fun x => faithful cert413xPos cert413xNeg x ∧ x.1 < 2^256) cert413xW := buildWiresBT_faithful cert413xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert413xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert413xG = cert413xG) cert413xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert413xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 32,4),some (subcubeFast 64 1,4),some (subcubeFast 33 0,4)]
def cert413xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert413xSliceList
lemma cert413xSlice0 : Slice cert413xR cert413xG (subcubeFast 128 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert403xR) (qGoal := cert403xG) (by decide +kernel) cert403xBound
lemma cert413xSlice1 : Slice cert413xR cert413xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert408xR) (qGoal := cert408xG) (by decide +kernel) cert408xBound
lemma cert413xSlice2 : Slice cert413xR cert413xG (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert411xR) (qGoal := cert411xG) (by decide +kernel) cert411xBound
lemma cert413xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert413xR cert413xG p.1 p.2) cert413xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert413xR cert413xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert413xSlice0) (forall_cons (fun _ h => by cases h; exact cert413xSlice1) (forall_cons (fun _ h => by cases h; exact cert413xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert413xEmpty : BT (List (List Nat)) := BT.empty
lemma cert413xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert413xG (6 - 1) xs.toFinset) cert413xEmpty := trivial
def cert413xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert413xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert413xW cert413xR cert413xSlices cert413xBlock6_0Specs
def cert413xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert413xBlock6_0Ok : checkNodesBT cert413xW cert413xG cert413xMask cert413xBlock6_0Pools cert413xAutos cert413xEmpty 6 cert413xBlock6_0 = true := by decide +kernel
lemma cert413xBlock6_0Mem : ∀ ns ∈ cert413xBlock6_0, Impossible cert413xG 6 (nodeValsBT cert413xW ns).toFinset := checkNodesBT_mem (by decide) cert413xPairs cert413xWOk (buildPoolsBT_sound cert413xSlicesOk) cert413xAutosOk cert413xEmptyOk cert413xBlock6_0Ok
def cert413xNodes6 : List NodeSpec := cert413xBlock6_0
def cert413xBucket6 : BT (List (List Nat)) := buildBucketsBT cert413xW cert413xNodes6
lemma cert413xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert413xG 6 xs.toFinset) cert413xBucket6 := buildBucketsBT_of_mem cert413xBlock6_0Mem
lemma cert413xBound : Lower cert413xR cert413xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 2,8,12),(VAR 3,4,12),(VAR 5,128,160),(VAR 6,1,65),(VAR 7,8,136)]) (by decide +kernel) cert413xBucket6Ok (by decide +kernel)
def cert415xR : List Nat := varsOf 240
def cert415xG : Nat := 0xffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000
def cert415xPos : List Nat := [48,48,80,80,208,208,224]
def cert415xNeg : List Nat := [16,32,16,64,144,192,192]
def cert415xMask : Nat := fullMask 7
def cert415xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x15),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert415xSteps : List (Nat × Nat × Nat) := []
def cert415xW : BT Decor := buildWiresBT 2 cert415xBase cert415xSteps
def cert415xAutoList : List (List (Nat × Nat)) := [[]]
def cert415xAutos : BT (List (Nat × Nat)) := btOfList 1 cert415xAutoList
lemma cert415xPairs : goodPairs cert415xG cert415xPos cert415xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert415xBaseOk : ∀ x ∈ cert415xBase, faithful cert415xPos cert415xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert415xWOk : btAll (fun x => faithful cert415xPos cert415xNeg x ∧ x.1 < 2^256) cert415xW := buildWiresBT_faithful cert415xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert415xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert415xG = cert415xG) cert415xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert415xSliceList : List (Option (Nat × Nat)) := []
def cert415xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert415xSliceList
lemma cert415xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert415xR cert415xG p.1 p.2) cert415xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert415xR cert415xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert415xEmpty : BT (List (List Nat)) := BT.empty
lemma cert415xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert415xG (3 - 1) xs.toFinset) cert415xEmpty := trivial
def cert415xBlock3_0Specs : List PoolSpec := []
def cert415xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert415xW cert415xR cert415xSlices cert415xBlock3_0Specs
def cert415xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert415xBlock3_0Ok : checkNodesBT cert415xW cert415xG cert415xMask cert415xBlock3_0Pools cert415xAutos cert415xEmpty 3 cert415xBlock3_0 = true := by decide +kernel
lemma cert415xBlock3_0Mem : ∀ ns ∈ cert415xBlock3_0, Impossible cert415xG 3 (nodeValsBT cert415xW ns).toFinset := checkNodesBT_mem (by decide) cert415xPairs cert415xWOk (buildPoolsBT_sound cert415xSlicesOk) cert415xAutosOk cert415xEmptyOk cert415xBlock3_0Ok
def cert415xNodes3 : List NodeSpec := cert415xBlock3_0
def cert415xBucket3 : BT (List (List Nat)) := buildBucketsBT cert415xW cert415xNodes3
lemma cert415xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert415xG 3 xs.toFinset) cert415xBucket3 := buildBucketsBT_of_mem cert415xBlock3_0Mem
lemma cert415xBound : Lower cert415xR cert415xG 4 := lower_of_forestBT (essPairs := [(VAR 4,32,48),(VAR 5,16,48),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) cert415xBucket3Ok (by decide +kernel)
def cert414xR : List Nat := varsOf 243
def cert414xG : Nat := 0xffffffffffffeeeeffffffffccccccccffffaaaaffffaaaaffff000000000000
def cert414xPos : List Nat := [48,48,49,49,50,50,65,65,67,67,80,80,97,97,130,130,131,131,146,146,160,160,193,193,194,194,208,224]
def cert414xNeg : List Nat := [16,32,17,33,18,34,1,64,3,66,16,64,33,96,2,128,3,129,18,144,32,128,129,192,66,192,192,192]
def cert414xMask : Nat := fullMask 28
def cert414xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc333cc,0x43114c),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x30fc330,0x1054330),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x40c0c3f,0xc0415),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x830303f,0x10302a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfc03fc0,0xf802a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffc000,0xeea8000)]
def cert414xSteps : List (Nat × Nat × Nat) := []
def cert414xW : BT Decor := buildWiresBT 3 cert414xBase cert414xSteps
def cert414xAutoList : List (List (Nat × Nat)) := [[]]
def cert414xAutos : BT (List (Nat × Nat)) := btOfList 1 cert414xAutoList
lemma cert414xPairs : goodPairs cert414xG cert414xPos cert414xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert414xBaseOk : ∀ x ∈ cert414xBase, faithful cert414xPos cert414xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert414xWOk : btAll (fun x => faithful cert414xPos cert414xNeg x ∧ x.1 < 2^256) cert414xW := buildWiresBT_faithful cert414xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert414xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert414xG = cert414xG) cert414xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert414xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,4),some (subcubeFast 64 1,4),some (subcubeFast 3 0,4)]
def cert414xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert414xSliceList
lemma cert414xSlice0 : Slice cert414xR cert414xG (subcubeFast 128 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert405xR) (qGoal := cert405xG) (by decide +kernel) cert405xBound
lemma cert414xSlice1 : Slice cert414xR cert414xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert409xR) (qGoal := cert409xG) (by decide +kernel) cert409xBound
lemma cert414xSlice2 : Slice cert414xR cert414xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert415xR) (qGoal := cert415xG) (by decide +kernel) cert415xBound
lemma cert414xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert414xR cert414xG p.1 p.2) cert414xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert414xR cert414xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert414xSlice0) (forall_cons (fun _ h => by cases h; exact cert414xSlice1) (forall_cons (fun _ h => by cases h; exact cert414xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert414xEmpty : BT (List (List Nat)) := BT.empty
lemma cert414xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert414xG (6 - 1) xs.toFinset) cert414xEmpty := trivial
def cert414xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert414xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert414xW cert414xR cert414xSlices cert414xBlock6_0Specs
def cert414xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert414xBlock6_0Ok : checkNodesBT cert414xW cert414xG cert414xMask cert414xBlock6_0Pools cert414xAutos cert414xEmpty 6 cert414xBlock6_0 = true := by decide +kernel
lemma cert414xBlock6_0Mem : ∀ ns ∈ cert414xBlock6_0, Impossible cert414xG 6 (nodeValsBT cert414xW ns).toFinset := checkNodesBT_mem (by decide) cert414xPairs cert414xWOk (buildPoolsBT_sound cert414xSlicesOk) cert414xAutosOk cert414xEmptyOk cert414xBlock6_0Ok
def cert414xNodes6 : List NodeSpec := cert414xBlock6_0
def cert414xBucket6 : BT (List (List Nat)) := buildBucketsBT cert414xW cert414xNodes6
lemma cert414xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert414xG 6 xs.toFinset) cert414xBucket6 := buildBucketsBT_of_mem cert414xBlock6_0Mem
lemma cert414xBound : Lower cert414xR cert414xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 1,128,130),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert414xBucket6Ok (by decide +kernel)
def cert417xR : List Nat := varsOf 116
def cert417xG : Nat := 0xfffff0f0fffff0f0ffff000000000000fffff0f0fffff0f0ffff000000000000
def cert417xPos : List Nat := [48,48,52,52,68,80,80,100]
def cert417xNeg : List Nat := [16,32,20,36,4,16,64,36]
def cert417xMask : Nat := fullMask 8
def cert417xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c,0x9c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x6f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def cert417xSteps : List (Nat × Nat × Nat) := []
def cert417xW : BT Decor := buildWiresBT 2 cert417xBase cert417xSteps
def cert417xAutoList : List (List (Nat × Nat)) := [[]]
def cert417xAutos : BT (List (Nat × Nat)) := btOfList 1 cert417xAutoList
lemma cert417xPairs : goodPairs cert417xG cert417xPos cert417xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert417xBaseOk : ∀ x ∈ cert417xBase, faithful cert417xPos cert417xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert417xWOk : btAll (fun x => faithful cert417xPos cert417xNeg x ∧ x.1 < 2^256) cert417xW := buildWiresBT_faithful cert417xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert417xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert417xG = cert417xG) cert417xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert417xSliceList : List (Option (Nat × Nat)) := []
def cert417xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert417xSliceList
lemma cert417xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert417xR cert417xG p.1 p.2) cert417xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert417xR cert417xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert417xEmpty : BT (List (List Nat)) := BT.empty
lemma cert417xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert417xG (3 - 1) xs.toFinset) cert417xEmpty := trivial
def cert417xBlock3_0Specs : List PoolSpec := []
def cert417xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert417xW cert417xR cert417xSlices cert417xBlock3_0Specs
def cert417xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert417xBlock3_0Ok : checkNodesBT cert417xW cert417xG cert417xMask cert417xBlock3_0Pools cert417xAutos cert417xEmpty 3 cert417xBlock3_0 = true := by decide +kernel
lemma cert417xBlock3_0Mem : ∀ ns ∈ cert417xBlock3_0, Impossible cert417xG 3 (nodeValsBT cert417xW ns).toFinset := checkNodesBT_mem (by decide) cert417xPairs cert417xWOk (buildPoolsBT_sound cert417xSlicesOk) cert417xAutosOk cert417xEmptyOk cert417xBlock3_0Ok
def cert417xNodes3 : List NodeSpec := cert417xBlock3_0
def cert417xBucket3 : BT (List (List Nat)) := buildBucketsBT cert417xW cert417xNodes3
lemma cert417xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert417xG 3 xs.toFinset) cert417xBucket3 := buildBucketsBT_of_mem cert417xBlock3_0Mem
lemma cert417xBound : Lower cert417xR cert417xG 4 := lower_of_forestBT (essPairs := [(VAR 2,64,68),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,4,68)]) (by decide +kernel) cert417xBucket3Ok (by decide +kernel)
def cert416xR : List Nat := varsOf 246
def cert416xG : Nat := 0xfffffffffffffcfcffffffffccccccccfffff0f0fffff0f0ffff000000000000
def cert416xPos : List Nat := [48,48,50,50,52,52,68,68,70,70,80,80,100,100,130,130,134,134,146,146,160,160,194,194,196,196,208,224]
def cert416xNeg : List Nat := [16,32,18,34,20,36,4,64,6,66,16,64,36,96,2,128,6,132,18,144,32,128,66,192,132,192,192,192]
def cert416xMask : Nat := fullMask 28
def cert416xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xcfc30c,0x45430c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30333f0,0x1031170),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x40c0c3f,0xc0415),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x830303f,0x10302a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfc03fc0,0xec02a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffc000,0xfaa8000)]
def cert416xSteps : List (Nat × Nat × Nat) := []
def cert416xW : BT Decor := buildWiresBT 3 cert416xBase cert416xSteps
def cert416xAutoList : List (List (Nat × Nat)) := [[]]
def cert416xAutos : BT (List (Nat × Nat)) := btOfList 1 cert416xAutoList
lemma cert416xPairs : goodPairs cert416xG cert416xPos cert416xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert416xBaseOk : ∀ x ∈ cert416xBase, faithful cert416xPos cert416xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert416xWOk : btAll (fun x => faithful cert416xPos cert416xNeg x ∧ x.1 < 2^256) cert416xW := buildWiresBT_faithful cert416xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert416xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert416xG = cert416xG) cert416xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert416xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,4),some (subcubeFast 64 4,4),some (subcubeFast 6 0,4)]
def cert416xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert416xSliceList
lemma cert416xSlice0 : Slice cert416xR cert416xG (subcubeFast 128 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert417xR) (qGoal := cert417xG) (by decide +kernel) cert417xBound
lemma cert416xSlice1 : Slice cert416xR cert416xG (subcubeFast 64 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert409xR) (qGoal := cert409xG) (by decide +kernel) cert409xBound
lemma cert416xSlice2 : Slice cert416xR cert416xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert415xR) (qGoal := cert415xG) (by decide +kernel) cert415xBound
lemma cert416xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert416xR cert416xG p.1 p.2) cert416xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert416xR cert416xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert416xSlice0) (forall_cons (fun _ h => by cases h; exact cert416xSlice1) (forall_cons (fun _ h => by cases h; exact cert416xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert416xEmpty : BT (List (List Nat)) := BT.empty
lemma cert416xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert416xG (6 - 1) xs.toFinset) cert416xEmpty := trivial
def cert416xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert416xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert416xW cert416xR cert416xSlices cert416xBlock6_0Specs
def cert416xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert416xBlock6_0Ok : checkNodesBT cert416xW cert416xG cert416xMask cert416xBlock6_0Pools cert416xAutos cert416xEmpty 6 cert416xBlock6_0 = true := by decide +kernel
lemma cert416xBlock6_0Mem : ∀ ns ∈ cert416xBlock6_0, Impossible cert416xG 6 (nodeValsBT cert416xW ns).toFinset := checkNodesBT_mem (by decide) cert416xPairs cert416xWOk (buildPoolsBT_sound cert416xSlicesOk) cert416xAutosOk cert416xEmptyOk cert416xBlock6_0Ok
def cert416xNodes6 : List NodeSpec := cert416xBlock6_0
def cert416xBucket6 : BT (List (List Nat)) := buildBucketsBT cert416xW cert416xNodes6
lemma cert416xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert416xG 6 xs.toFinset) cert416xBucket6 := buildBucketsBT_of_mem cert416xBlock6_0Mem
lemma cert416xBound : Lower cert416xR cert416xG 7 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 2,64,68),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,4,68),(VAR 7,2,130)]) (by decide +kernel) cert416xBucket6Ok (by decide +kernel)
def cert419xR : List Nat := varsOf 184
def cert419xG : Nat := 0xffffffffff00ff00ffffffffff00ff00ffff000000000000ffff000000000000
def cert419xPos : List Nat := [48,48,56,56,136,152,160,160]
def cert419xNeg : List Nat := [16,32,24,40,8,24,32,128]
def cert419xMask : Nat := fullMask 8
def cert419xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert419xSteps : List (Nat × Nat × Nat) := []
def cert419xW : BT Decor := buildWiresBT 2 cert419xBase cert419xSteps
def cert419xAutoList : List (List (Nat × Nat)) := [[]]
def cert419xAutos : BT (List (Nat × Nat)) := btOfList 1 cert419xAutoList
lemma cert419xPairs : goodPairs cert419xG cert419xPos cert419xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert419xBaseOk : ∀ x ∈ cert419xBase, faithful cert419xPos cert419xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert419xWOk : btAll (fun x => faithful cert419xPos cert419xNeg x ∧ x.1 < 2^256) cert419xW := buildWiresBT_faithful cert419xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert419xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert419xG = cert419xG) cert419xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert419xSliceList : List (Option (Nat × Nat)) := []
def cert419xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert419xSliceList
lemma cert419xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert419xR cert419xG p.1 p.2) cert419xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert419xR cert419xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert419xEmpty : BT (List (List Nat)) := BT.empty
lemma cert419xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert419xG (3 - 1) xs.toFinset) cert419xEmpty := trivial
def cert419xBlock3_0Specs : List PoolSpec := []
def cert419xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert419xW cert419xR cert419xSlices cert419xBlock3_0Specs
def cert419xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert419xBlock3_0Ok : checkNodesBT cert419xW cert419xG cert419xMask cert419xBlock3_0Pools cert419xAutos cert419xEmpty 3 cert419xBlock3_0 = true := by decide +kernel
lemma cert419xBlock3_0Mem : ∀ ns ∈ cert419xBlock3_0, Impossible cert419xG 3 (nodeValsBT cert419xW ns).toFinset := checkNodesBT_mem (by decide) cert419xPairs cert419xWOk (buildPoolsBT_sound cert419xSlicesOk) cert419xAutosOk cert419xEmptyOk cert419xBlock3_0Ok
def cert419xNodes3 : List NodeSpec := cert419xBlock3_0
def cert419xBucket3 : BT (List (List Nat)) := buildBucketsBT cert419xW cert419xNodes3
lemma cert419xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert419xG 3 xs.toFinset) cert419xBucket3 := buildBucketsBT_of_mem cert419xBlock3_0Mem
lemma cert419xBound : Lower cert419xR cert419xG 4 := lower_of_forestBT (essPairs := [(VAR 3,128,136),(VAR 4,32,48),(VAR 5,16,48),(VAR 7,8,136)]) (by decide +kernel) cert419xBucket3Ok (by decide +kernel)
def cert418xR : List Nat := varsOf 249
def cert418xG : Nat := 0xffffffffffffffaaffffffffff00ff00ffffaaaaffffaaaaffff000000000000
def cert418xPos : List Nat := [48,48,49,49,56,56,65,65,73,73,80,80,97,97,136,136,137,137,152,152,160,160,193,193,200,200,208,224]
def cert418xNeg : List Nat := [16,32,17,33,24,40,1,64,9,72,16,64,33,96,8,128,9,129,24,144,32,128,129,192,72,192,192,192]
def cert418xMask : Nat := fullMask 28
def cert418xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc333cc,0x43114c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x30fc330,0x1054330),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x40c0c3f,0xc0415),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x830303f,0x10302a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfc03fc0,0xf802a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffc000,0xeea8000)]
def cert418xSteps : List (Nat × Nat × Nat) := []
def cert418xW : BT Decor := buildWiresBT 3 cert418xBase cert418xSteps
def cert418xAutoList : List (List (Nat × Nat)) := [[]]
def cert418xAutos : BT (List (Nat × Nat)) := btOfList 1 cert418xAutoList
lemma cert418xPairs : goodPairs cert418xG cert418xPos cert418xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert418xBaseOk : ∀ x ∈ cert418xBase, faithful cert418xPos cert418xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert418xWOk : btAll (fun x => faithful cert418xPos cert418xNeg x ∧ x.1 < 2^256) cert418xW := buildWiresBT_faithful cert418xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert418xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert418xG = cert418xG) cert418xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert418xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 8,4),some (subcubeFast 64 1,4),some (subcubeFast 9 0,4)]
def cert418xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert418xSliceList
lemma cert418xSlice0 : Slice cert418xR cert418xG (subcubeFast 128 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert405xR) (qGoal := cert405xG) (by decide +kernel) cert405xBound
lemma cert418xSlice1 : Slice cert418xR cert418xG (subcubeFast 64 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert419xR) (qGoal := cert419xG) (by decide +kernel) cert419xBound
lemma cert418xSlice2 : Slice cert418xR cert418xG (subcubeFast 9 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert415xR) (qGoal := cert415xG) (by decide +kernel) cert415xBound
lemma cert418xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert418xR cert418xG p.1 p.2) cert418xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert418xR cert418xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert418xSlice0) (forall_cons (fun _ h => by cases h; exact cert418xSlice1) (forall_cons (fun _ h => by cases h; exact cert418xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert418xEmpty : BT (List (List Nat)) := BT.empty
lemma cert418xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert418xG (6 - 1) xs.toFinset) cert418xEmpty := trivial
def cert418xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert418xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert418xW cert418xR cert418xSlices cert418xBlock6_0Specs
def cert418xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert418xBlock6_0Ok : checkNodesBT cert418xW cert418xG cert418xMask cert418xBlock6_0Pools cert418xAutos cert418xEmpty 6 cert418xBlock6_0 = true := by decide +kernel
lemma cert418xBlock6_0Mem : ∀ ns ∈ cert418xBlock6_0, Impossible cert418xG 6 (nodeValsBT cert418xW ns).toFinset := checkNodesBT_mem (by decide) cert418xPairs cert418xWOk (buildPoolsBT_sound cert418xSlicesOk) cert418xAutosOk cert418xEmptyOk cert418xBlock6_0Ok
def cert418xNodes6 : List NodeSpec := cert418xBlock6_0
def cert418xBucket6 : BT (List (List Nat)) := buildBucketsBT cert418xW cert418xNodes6
lemma cert418xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert418xG 6 xs.toFinset) cert418xBucket6 := buildBucketsBT_of_mem cert418xBlock6_0Mem
lemma cert418xBound : Lower cert418xR cert418xG 7 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 3,128,136),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65),(VAR 7,8,136)]) (by decide +kernel) cert418xBucket6Ok (by decide +kernel)
def cert420xR : List Nat := varsOf 252
def cert420xG : Nat := 0xfffffffffffffff0ffffffffff00ff00fffff0f0fffff0f0fffff000f000f000
def cert420xPos : List Nat := [12,12,12,12,12,12,28,28,44,44,48,48,52,52,56,56,68,68,68,68,80,80,80,88,100,136,136,136,152,160,160,164,196,196,200,200,208,224]
def cert420xNeg : List Nat := [4,8,20,24,36,40,20,24,36,40,16,32,20,36,24,40,4,36,64,132,16,24,64,24,36,8,24,128,24,36,128,36,132,192,72,192,192,192]
def cert420xMask : Nat := fullMask 38
def cert420xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3810f33ff,0x1a10b3155),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc1e80c3ff,0x416a0c2aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1010f0fcc0,0x14b054cc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def cert420xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def cert420xW : BT Decor := buildWiresBT 5 cert420xBase cert420xSteps
def cert420xAutoList : List (List (Nat × Nat)) := [[]]
def cert420xAutos : BT (List (Nat × Nat)) := btOfList 1 cert420xAutoList
lemma cert420xPairs : goodPairs cert420xG cert420xPos cert420xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert420xBaseOk : ∀ x ∈ cert420xBase, faithful cert420xPos cert420xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert420xWOk : btAll (fun x => faithful cert420xPos cert420xNeg x ∧ x.1 < 2^256) cert420xW := buildWiresBT_faithful cert420xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert420xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert420xG = cert420xG) cert420xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert420xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 136 0,4),some (subcubeFast 80 0,4),some (subcubeFast 68 0,4),some (subcubeFast 48 0,4),some (subcubeFast 12 0,4)]
def cert420xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert420xSliceList
lemma cert420xSlice0 : Slice cert420xR cert420xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert404xR) (qGoal := cert404xG) (by decide +kernel) cert404xBound
lemma cert420xSlice1 : Slice cert420xR cert420xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert417xR) (qGoal := cert417xG) (by decide +kernel) cert417xBound
lemma cert420xSlice2 : Slice cert420xR cert420xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert408xR) (qGoal := cert408xG) (by decide +kernel) cert408xBound
lemma cert420xSlice3 : Slice cert420xR cert420xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert419xR) (qGoal := cert419xG) (by decide +kernel) cert419xBound
lemma cert420xSlice4 : Slice cert420xR cert420xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert411xR) (qGoal := cert411xG) (by decide +kernel) cert411xBound
lemma cert420xSlice5 : Slice cert420xR cert420xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert415xR) (qGoal := cert415xG) (by decide +kernel) cert415xBound
lemma cert420xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert420xR cert420xG p.1 p.2) cert420xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert420xR cert420xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert420xSlice0) (forall_cons (fun _ h => by cases h; exact cert420xSlice1) (forall_cons (fun _ h => by cases h; exact cert420xSlice2) (forall_cons (fun _ h => by cases h; exact cert420xSlice3) (forall_cons (fun _ h => by cases h; exact cert420xSlice4) (forall_cons (fun _ h => by cases h; exact cert420xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert420xEmpty : BT (List (List Nat)) := BT.empty
lemma cert420xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert420xG (5 - 1) xs.toFinset) cert420xEmpty := trivial
def cert420xBlock5_0Specs : List PoolSpec := []
def cert420xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert420xW cert420xR cert420xSlices cert420xBlock5_0Specs
def cert420xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma cert420xBlock5_0Ok : checkNodesBT cert420xW cert420xG cert420xMask cert420xBlock5_0Pools cert420xAutos cert420xEmpty 5 cert420xBlock5_0 = true := by decide +kernel
lemma cert420xBlock5_0Mem : ∀ ns ∈ cert420xBlock5_0, Impossible cert420xG 5 (nodeValsBT cert420xW ns).toFinset := checkNodesBT_mem (by decide) cert420xPairs cert420xWOk (buildPoolsBT_sound cert420xSlicesOk) cert420xAutosOk cert420xEmptyOk cert420xBlock5_0Ok
def cert420xBlock5_1Specs : List PoolSpec := []
def cert420xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert420xW cert420xR cert420xSlices cert420xBlock5_1Specs
def cert420xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma cert420xBlock5_1Ok : checkNodesBT cert420xW cert420xG cert420xMask cert420xBlock5_1Pools cert420xAutos cert420xEmpty 5 cert420xBlock5_1 = true := by decide +kernel
lemma cert420xBlock5_1Mem : ∀ ns ∈ cert420xBlock5_1, Impossible cert420xG 5 (nodeValsBT cert420xW ns).toFinset := checkNodesBT_mem (by decide) cert420xPairs cert420xWOk (buildPoolsBT_sound cert420xSlicesOk) cert420xAutosOk cert420xEmptyOk cert420xBlock5_1Ok
def cert420xNodes5 : List NodeSpec := cert420xBlock5_0 ++ cert420xBlock5_1
def cert420xBucket5 : BT (List (List Nat)) := buildBucketsBT cert420xW cert420xNodes5
lemma cert420xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert420xG 5 xs.toFinset) cert420xBucket5 := buildBucketsBT_of_mem (forall_append cert420xBlock5_0Mem cert420xBlock5_1Mem)
def cert420xBlock6_0Specs : List PoolSpec := [(2,[])]
def cert420xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert420xW cert420xR cert420xSlices cert420xBlock6_0Specs
def cert420xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma cert420xBlock6_0Ok : checkNodesBT cert420xW cert420xG cert420xMask cert420xBlock6_0Pools cert420xAutos cert420xBucket5 6 cert420xBlock6_0 = true := by decide +kernel
lemma cert420xBlock6_0Mem : ∀ ns ∈ cert420xBlock6_0, Impossible cert420xG 6 (nodeValsBT cert420xW ns).toFinset := checkNodesBT_mem (by decide) cert420xPairs cert420xWOk (buildPoolsBT_sound cert420xSlicesOk) cert420xAutosOk cert420xBucket5Ok cert420xBlock6_0Ok
def cert420xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def cert420xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert420xW cert420xR cert420xSlices cert420xBlock6_1Specs
def cert420xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma cert420xBlock6_1Ok : checkNodesBT cert420xW cert420xG cert420xMask cert420xBlock6_1Pools cert420xAutos cert420xBucket5 6 cert420xBlock6_1 = true := by decide +kernel
lemma cert420xBlock6_1Mem : ∀ ns ∈ cert420xBlock6_1, Impossible cert420xG 6 (nodeValsBT cert420xW ns).toFinset := checkNodesBT_mem (by decide) cert420xPairs cert420xWOk (buildPoolsBT_sound cert420xSlicesOk) cert420xAutosOk cert420xBucket5Ok cert420xBlock6_1Ok
def cert420xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert420xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert420xW cert420xR cert420xSlices cert420xBlock6_2Specs
def cert420xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma cert420xBlock6_2Ok : checkNodesBT cert420xW cert420xG cert420xMask cert420xBlock6_2Pools cert420xAutos cert420xBucket5 6 cert420xBlock6_2 = true := by decide +kernel
lemma cert420xBlock6_2Mem : ∀ ns ∈ cert420xBlock6_2, Impossible cert420xG 6 (nodeValsBT cert420xW ns).toFinset := checkNodesBT_mem (by decide) cert420xPairs cert420xWOk (buildPoolsBT_sound cert420xSlicesOk) cert420xAutosOk cert420xBucket5Ok cert420xBlock6_2Ok
def cert420xNodes6 : List NodeSpec := cert420xBlock6_0 ++ cert420xBlock6_1 ++ cert420xBlock6_2
def cert420xBucket6 : BT (List (List Nat)) := buildBucketsBT cert420xW cert420xNodes6
lemma cert420xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert420xG 6 xs.toFinset) cert420xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert420xBlock6_0Mem cert420xBlock6_1Mem) cert420xBlock6_2Mem)
def cert420xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def cert420xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert420xW cert420xR cert420xSlices cert420xBlock7_0Specs
def cert420xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert420xBlock7_0Ok : checkNodesBT cert420xW cert420xG cert420xMask cert420xBlock7_0Pools cert420xAutos cert420xBucket6 7 cert420xBlock7_0 = true := by decide +kernel
lemma cert420xBlock7_0Mem : ∀ ns ∈ cert420xBlock7_0, Impossible cert420xG 7 (nodeValsBT cert420xW ns).toFinset := checkNodesBT_mem (by decide) cert420xPairs cert420xWOk (buildPoolsBT_sound cert420xSlicesOk) cert420xAutosOk cert420xBucket6Ok cert420xBlock7_0Ok
def cert420xNodes7 : List NodeSpec := cert420xBlock7_0
def cert420xBucket7 : BT (List (List Nat)) := buildBucketsBT cert420xW cert420xNodes7
lemma cert420xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert420xG 7 xs.toFinset) cert420xBucket7 := buildBucketsBT_of_mem cert420xBlock7_0Mem
lemma cert420xBound : Lower cert420xR cert420xG 8 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert420xBucket7Ok (by decide +kernel)
def cert421xR := varsOf 245
def cert421xG : Nat := 0xfffffffffffffffffffffffffffffffffffffafafffffafafffff0f0f0f0f0f0
lemma cert421xBound : Lower cert421xR cert421xG 6 := lift_of (z := 132) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 7,0,128)]) (by decide +kernel) cert405xBound
def cert422xR := varsOf 250
def cert422xG : Nat := 0xffffffffffffffffffffffffffccffccffffffffffffffffffffff00ff00ff00
lemma cert422xBound : Lower cert422xR cert422xG 6 := lift_of (z := 72) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 6,0,64)]) (by decide +kernel) cert409xBound
def cert423xR := varsOf 238
def cert423xG : Nat := 0xffffffffffffffffffffffffffccffccfffffffffffffffffffffffff000f000
lemma cert423xBound : Lower cert423xR cert423xG 6 := lift_of (z := 96) (o := 0) (essPairs := [(VAR 5,0,32),(VAR 6,0,64)]) (by decide +kernel) cert407xBound
def cert424xR := varsOf 221
def cert424xG : Nat := 0xfffffffffffffffffffffffffffffffffffffafafffffafafffff000fffff000
lemma cert424xBound : Lower cert424xR cert424xG 6 := lift_of (z := 144) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 7,0,128)]) (by decide +kernel) cert403xBound
def cert401xR : List Nat := varsOf 255
def cert401xG : Nat := 0xfffffffffffffffeffffffffffccffccfffffafafffffafafffff000f000f000
def cert401xPos : List Nat := [12,12,12,12,12,12,13,13,14,14,15,15,28,28,29,29,30,30,44,44,45,45,46,46,48,48,49,50,50,51,51,52,52,53,53,54,54,56,56,57,57,58,58,65,65,65,65,65,65,65,67,67,68,68,68,69,70,70,73,73,75,76,80,80,80,81,82,82,84,88,88,97,97,99,100,100,105,112,130,130,130,130,130,130,131,131,134,134,135,136,136,136,137,137,138,140,146,146,147,150,152,152,160,160,160,161,161,162,164,164,168,176,193,193,194,194,196,196,200,200,208,208,224,224]
def cert401xNeg : List Nat := [4,8,20,24,36,40,5,9,6,10,7,11,20,24,21,25,22,26,36,40,37,41,38,42,16,32,33,18,34,19,35,20,36,21,37,22,38,24,40,25,41,26,42,1,5,9,17,33,64,129,3,66,0,4,64,5,6,66,9,72,11,72,0,16,64,17,18,66,20,24,72,33,96,35,36,96,41,96,2,6,10,18,34,128,3,129,6,132,7,0,8,128,9,129,10,132,18,144,19,22,24,144,0,32,128,33,129,34,36,132,40,144,129,192,66,192,132,192,72,192,144,192,96,192]
def cert401xMask : Nat := fullMask 124
def cert401xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x30604313013821c8ff9866430ccc0,0x10604313012821486f9866430ccc0),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc080f41ffc20c130c061878c30f00,0x4080d4157c20c130c061878c30f00),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30300881c00c1023f0001f80ffffff,0x10300881c0841001a0101f80555555),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc04030fe0010603c0007e000ffffff,0x404010540110603c0027e000aaaaaa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x300803f0000207fc00007ffff03f000,0x100803f00020036800042aaa903f00c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xc00ffc000003f80000007fffffc0000,0x4005a8000043f800000855556fc0030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfff000000003ffffffff80000000000,0xeee0000000029492a49000000000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffffffffffc0000000000000000000,0xbbba522a8a800000002000000000000)]
def cert401xSteps : List (Nat × Nat × Nat) := [(1,0,2),(1,1,5),(3,1,7),(1,10,5),(2,8,4),(1,2,7),(1,5,7),(1,0,4),(1,1,3),(1,10,3),(3,2,15),(1,4,7),(1,3,7),(3,0,6),(1,21,2),(1,21,4),(2,16,5),(3,3,9),(1,3,5),(1,3,6),(1,4,6),(1,2,6),(1,5,6),(1,2,4),(2,31,6),(2,31,7),(1,2,5),(2,34,6),(2,34,7),(2,29,7),(3,3,13),(1,6,7),(3,6,13),(1,3,4),(2,41,6),(2,41,7),(2,26,6),(2,26,7),(3,2,27),(2,27,7),(3,6,20),(2,28,7),(3,5,19),(3,6,19),(3,4,30),(2,30,7),(3,6,14)]
def cert401xW : BT Decor := buildWiresBT 6 cert401xBase cert401xSteps
def cert401xAutoList : List (List (Nat × Nat)) := [[]]
def cert401xAutos : BT (List (Nat × Nat)) := btOfList 1 cert401xAutoList
lemma cert401xPairs : goodPairs cert401xG cert401xPos cert401xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert401xBaseOk : ∀ x ∈ cert401xBase, faithful cert401xPos cert401xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert401xWOk : btAll (fun x => faithful cert401xPos cert401xNeg x ∧ x.1 < 2^256) cert401xW := buildWiresBT_faithful cert401xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert401xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert401xG = cert401xG) cert401xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert401xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,7),some (subcubeFast 64 1,7),some (subcubeFast 48 0,7),some (subcubeFast 33 0,7),some (subcubeFast 18 0,7),some (subcubeFast 12 0,7),some (subcubeFast 9 0,7),some (subcubeFast 6 0,7),some (subcubeFast 3 0,8),some (subcubeFast 2 8,6),some (subcubeFast 1 4,6),some (subcubeFast 0 5,6),some (subcubeFast 0 17,6),some (subcubeFast 0 10,6),some (subcubeFast 0 34,6)]
def cert401xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert401xSliceList
lemma cert401xSlice0 : Slice cert401xR cert401xG (subcubeFast 128 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert402xR) (qGoal := cert402xG) (by decide +kernel) cert402xBound
lemma cert401xSlice1 : Slice cert401xR cert401xG (subcubeFast 64 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert406xR) (qGoal := cert406xG) (by decide +kernel) cert406xBound
lemma cert401xSlice2 : Slice cert401xR cert401xG (subcubeFast 48 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert410xR) (qGoal := cert410xG) (by decide +kernel) cert410xBound
lemma cert401xSlice3 : Slice cert401xR cert401xG (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert412xR) (qGoal := cert412xG) (by decide +kernel) cert412xBound
lemma cert401xSlice4 : Slice cert401xR cert401xG (subcubeFast 18 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert413xR) (qGoal := cert413xG) (by decide +kernel) cert413xBound
lemma cert401xSlice5 : Slice cert401xR cert401xG (subcubeFast 12 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert414xR) (qGoal := cert414xG) (by decide +kernel) cert414xBound
lemma cert401xSlice6 : Slice cert401xR cert401xG (subcubeFast 9 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert416xR) (qGoal := cert416xG) (by decide +kernel) cert416xBound
lemma cert401xSlice7 : Slice cert401xR cert401xG (subcubeFast 6 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert418xR) (qGoal := cert418xG) (by decide +kernel) cert418xBound
lemma cert401xSlice8 : Slice cert401xR cert401xG (subcubeFast 3 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert420xR) (qGoal := cert420xG) (by decide +kernel) cert420xBound
lemma cert401xSlice9 : Slice cert401xR cert401xG (subcubeFast 2 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert421xR) (qGoal := cert421xG) (by decide +kernel) cert421xBound
lemma cert401xSlice10 : Slice cert401xR cert401xG (subcubeFast 1 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert422xR) (qGoal := cert422xG) (by decide +kernel) cert422xBound
lemma cert401xSlice11 : Slice cert401xR cert401xG (subcubeFast 0 5) 6 := slice_fast_direct (zDead := 0) (qRoots := cert422xR) (qGoal := cert422xG) (by decide +kernel) cert422xBound
lemma cert401xSlice12 : Slice cert401xR cert401xG (subcubeFast 0 17) 6 := slice_fast_direct (zDead := 0) (qRoots := cert423xR) (qGoal := cert423xG) (by decide +kernel) cert423xBound
lemma cert401xSlice13 : Slice cert401xR cert401xG (subcubeFast 0 10) 6 := slice_fast_direct (zDead := 0) (qRoots := cert421xR) (qGoal := cert421xG) (by decide +kernel) cert421xBound
lemma cert401xSlice14 : Slice cert401xR cert401xG (subcubeFast 0 34) 6 := slice_fast_direct (zDead := 0) (qRoots := cert424xR) (qGoal := cert424xG) (by decide +kernel) cert424xBound
lemma cert401xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert401xR cert401xG p.1 p.2) cert401xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert401xR cert401xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert401xSlice0) (forall_cons (fun _ h => by cases h; exact cert401xSlice1) (forall_cons (fun _ h => by cases h; exact cert401xSlice2) (forall_cons (fun _ h => by cases h; exact cert401xSlice3) (forall_cons (fun _ h => by cases h; exact cert401xSlice4) (forall_cons (fun _ h => by cases h; exact cert401xSlice5) (forall_cons (fun _ h => by cases h; exact cert401xSlice6) (forall_cons (fun _ h => by cases h; exact cert401xSlice7) (forall_cons (fun _ h => by cases h; exact cert401xSlice8) (forall_cons (fun _ h => by cases h; exact cert401xSlice9) (forall_cons (fun _ h => by cases h; exact cert401xSlice10) (forall_cons (fun _ h => by cases h; exact cert401xSlice11) (forall_cons (fun _ h => by cases h; exact cert401xSlice12) (forall_cons (fun _ h => by cases h; exact cert401xSlice13) (forall_cons (fun _ h => by cases h; exact cert401xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert401xEmpty : BT (List (List Nat)) := BT.empty
lemma cert401xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert401xG (7 - 1) xs.toFinset) cert401xEmpty := trivial
def cert401xBlock7_0Specs : List PoolSpec := [(5,[(2,16,5)])]
def cert401xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert401xW cert401xR cert401xSlices cert401xBlock7_0Specs
def cert401xBlock7_0 : List NodeSpec := [([24,21,2,3,4,5,6,7],[],[]),([24,0,2,4,5,6,27,7],[0],[]),([12,10,2,3,4,5,6,7],[],[])]
lemma cert401xBlock7_0Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock7_0Pools cert401xAutos cert401xEmpty 7 cert401xBlock7_0 = true := by decide +kernel
lemma cert401xBlock7_0Mem : ∀ ns ∈ cert401xBlock7_0, Impossible cert401xG 7 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xEmptyOk cert401xBlock7_0Ok
def cert401xBlock7_1Specs : List PoolSpec := [(5,[(2,8,4)]),(2,[(3,3,9)])]
def cert401xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert401xW cert401xR cert401xSlices cert401xBlock7_1Specs
def cert401xBlock7_1 : List NodeSpec := [([12,1,3,4,5,6,7,13],[0],[]),([25,21,2,3,4,5,6,7],[],[]),([25,0,2,3,4,6,30,7],[1],[])]
lemma cert401xBlock7_1Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock7_1Pools cert401xAutos cert401xEmpty 7 cert401xBlock7_1 = true := by decide +kernel
lemma cert401xBlock7_1Mem : ∀ ns ∈ cert401xBlock7_1, Impossible cert401xG 7 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xEmptyOk cert401xBlock7_1Ok
def cert401xBlock7_2Specs : List PoolSpec := [(2,[(3,2,15)])]
def cert401xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert401xW cert401xR cert401xSlices cert401xBlock7_2Specs
def cert401xBlock7_2 : List NodeSpec := [([18,10,2,3,4,5,6,7],[],[]),([18,1,2,3,5,6,7,19],[0],[]),([10,2,22,3,4,5,6,7],[],[])]
lemma cert401xBlock7_2Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock7_2Pools cert401xAutos cert401xEmpty 7 cert401xBlock7_2 = true := by decide +kernel
lemma cert401xBlock7_2Mem : ∀ ns ∈ cert401xBlock7_2, Impossible cert401xG 7 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xEmptyOk cert401xBlock7_2Ok
def cert401xBlock7_3Specs : List PoolSpec := []
def cert401xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert401xW cert401xR cert401xSlices cert401xBlock7_3Specs
def cert401xBlock7_3 : List NodeSpec := [([10,2,3,4,23,5,6,7],[],[]),([21,2,3,17,4,5,6,7],[],[]),([21,2,3,4,5,11,6,7],[],[])]
lemma cert401xBlock7_3Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock7_3Pools cert401xAutos cert401xEmpty 7 cert401xBlock7_3 = true := by decide +kernel
lemma cert401xBlock7_3Mem : ∀ ns ∈ cert401xBlock7_3, Impossible cert401xG 7 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xEmptyOk cert401xBlock7_3Ok
def cert401xBlock7_4Specs : List PoolSpec := []
def cert401xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert401xW cert401xR cert401xSlices cert401xBlock7_4Specs
def cert401xBlock7_4 : List NodeSpec := [([2,22,3,4,5,9,6,7],[],[]),([2,8,3,4,5,11,6,7],[],[]),([2,3,17,4,15,5,6,7],[],[])]
lemma cert401xBlock7_4Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock7_4Pools cert401xAutos cert401xEmpty 7 cert401xBlock7_4 = true := by decide +kernel
lemma cert401xBlock7_4Mem : ∀ ns ∈ cert401xBlock7_4, Impossible cert401xG 7 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xEmptyOk cert401xBlock7_4Ok
def cert401xBlock7_5Specs : List PoolSpec := []
def cert401xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert401xW cert401xR cert401xSlices cert401xBlock7_5Specs
def cert401xBlock7_5 : List NodeSpec := [([2,3,16,4,23,5,6,7],[],[])]
lemma cert401xBlock7_5Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock7_5Pools cert401xAutos cert401xEmpty 7 cert401xBlock7_5 = true := by decide +kernel
lemma cert401xBlock7_5Mem : ∀ ns ∈ cert401xBlock7_5, Impossible cert401xG 7 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xEmptyOk cert401xBlock7_5Ok
def cert401xNodes7 : List NodeSpec := cert401xBlock7_0 ++ cert401xBlock7_1 ++ cert401xBlock7_2 ++ cert401xBlock7_3 ++ cert401xBlock7_4 ++ cert401xBlock7_5
def cert401xBucket7 : BT (List (List Nat)) := buildBucketsBT cert401xW cert401xNodes7
lemma cert401xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert401xG 7 xs.toFinset) cert401xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append cert401xBlock7_0Mem cert401xBlock7_1Mem) cert401xBlock7_2Mem) cert401xBlock7_3Mem) cert401xBlock7_4Mem) cert401xBlock7_5Mem)
def cert401xBlock8_0Specs : List PoolSpec := [(1,[]),(4,[]),(8,[]),(0,[])]
def cert401xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert401xW cert401xR cert401xSlices cert401xBlock8_0Specs
def cert401xBlock8_0 : List NodeSpec := [([33,0,1,2,3,4,5,6,7],[0,2,3],[]),([43,0,1,2,3,4,5,6,7],[1,3],[]),([36,0,1,2,3,4,5,6,7],[1,3],[])]
lemma cert401xBlock8_0Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_0Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_0 = true := by decide +kernel
lemma cert401xBlock8_0Mem : ∀ ns ∈ cert401xBlock8_0, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_0Ok
def cert401xBlock8_1Specs : List PoolSpec := [(4,[]),(9,[]),(0,[(1,3,6)]),(0,[]),(1,[(2,29,7)])]
def cert401xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_1Specs
def cert401xBlock8_1 : List NodeSpec := [([45,0,1,2,3,4,5,6,7],[1,3],[]),([37,0,1,2,3,4,5,6,7],[0,3,4],[]),([47,0,1,2,3,4,5,6,7],[0,2],[])]
lemma cert401xBlock8_1Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_1Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_1 = true := by decide +kernel
lemma cert401xBlock8_1Mem : ∀ ns ∈ cert401xBlock8_1, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_1Ok
def cert401xBlock8_2Specs : List PoolSpec := [(10,[]),(1,[]),(4,[]),(0,[]),(0,[(1,5,6)]),(1,[(2,28,7)])]
def cert401xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_2Specs
def cert401xBlock8_2 : List NodeSpec := [([49,0,1,2,3,4,5,6,7],[2,3,5],[]),([53,0,1,2,3,4,5,6,7],[2,4],[]),([32,0,1,2,3,4,5,6,7],[0,1],[])]
lemma cert401xBlock8_2Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_2Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_2 = true := by decide +kernel
lemma cert401xBlock8_2Mem : ∀ ns ∈ cert401xBlock8_2, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_2Ok
def cert401xBlock8_3Specs : List PoolSpec := [(1,[]),(8,[]),(0,[]),(3,[])]
def cert401xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert401xW cert401xR cert401xSlices cert401xBlock8_3Specs
def cert401xBlock8_3 : List NodeSpec := [([42,0,1,2,3,4,5,6,7],[0,3],[]),([35,0,1,2,3,4,5,6,7],[0,3],[]),([44,0,1,2,3,4,5,6,7],[0,1,2],[])]
lemma cert401xBlock8_3Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_3Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_3 = true := by decide +kernel
lemma cert401xBlock8_3Mem : ∀ ns ∈ cert401xBlock8_3, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_3Ok
def cert401xBlock8_4Specs : List PoolSpec := [(1,[(1,2,7)]),(1,[]),(1,[(1,4,7)]),(3,[]),(0,[(3,6,20)])]
def cert401xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_4Specs
def cert401xBlock8_4 : List NodeSpec := [([40,0,1,2,3,4,5,6,7],[0,3],[]),([48,0,1,2,3,4,5,6,7],[1,3,4],[]),([51,0,1,2,3,4,5,6,7],[2,3],[])]
lemma cert401xBlock8_4Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_4Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_4 = true := by decide +kernel
lemma cert401xBlock8_4Mem : ∀ ns ∈ cert401xBlock8_4, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_4Ok
def cert401xBlock8_5Specs : List PoolSpec := [(1,[]),(12,[]),(2,[(1,1,3)]),(5,[(2,16,5)]),(0,[]),(3,[(1,1,3)]),(14,[]),(3,[]),(8,[(1,4,7),(3,5,19)]),(0,[(3,6,14)])]
def cert401xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock8_5Specs
def cert401xBlock8_5 : List NodeSpec := [([54,0,1,2,3,4,5,6,7],[0,7,9],[]),([24,0,2,3,4,5,6,7],[2,3,4,5],[0]),([50,0,1,2,3,4,6,7],[1,6,8],[])]
lemma cert401xBlock8_5Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_5Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_5 = true := by decide +kernel
lemma cert401xBlock8_5Mem : ∀ ns ∈ cert401xBlock8_5, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_5Ok
def cert401xBlock8_6Specs : List PoolSpec := [(2,[(1,0,2)]),(5,[(1,1,5)]),(5,[(2,8,4)]),(1,[]),(4,[(1,0,2)]),(12,[]),(0,[]),(14,[]),(2,[(3,3,9)]),(3,[(3,3,9)]),(8,[(1,5,6),(3,4,30)])]
def cert401xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock8_6Specs
def cert401xBlock8_6 : List NodeSpec := [([12,1,2,3,4,5,6,7],[0,2,3,4],[0]),([52,0,1,2,3,5,6,7],[5,7,10],[]),([25,0,2,3,4,5,6,7],[1,6,8,9],[0])]
lemma cert401xBlock8_6Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_6Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_6 = true := by decide +kernel
lemma cert401xBlock8_6Mem : ∀ ns ∈ cert401xBlock8_6, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_6Ok
def cert401xBlock8_7Specs : List PoolSpec := [(1,[]),(5,[(1,0,4)]),(2,[(3,2,15)]),(4,[(3,2,15)]),(11,[]),(13,[]),(8,[(1,2,7),(3,3,13)]),(8,[(1,3,6),(3,2,27)])]
def cert401xBlock8_7Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_7Specs
def cert401xBlock8_7 : List NodeSpec := [([38,0,1,2,4,5,6,7],[4,5,6],[]),([18,1,2,3,4,5,6,7],[0,1,2,3],[0]),([46,0,1,3,4,5,6,7],[4,5,7],[])]
lemma cert401xBlock8_7Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_7Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_7 = true := by decide +kernel
lemma cert401xBlock8_7Mem : ∀ ns ∈ cert401xBlock8_7, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_7Ok
def cert401xBlock8_8Specs : List PoolSpec := [(1,[(3,1,7)]),(0,[(3,0,6)]),(8,[])]
def cert401xBlock8_8Pools : BT (Option BoundPool) := buildPoolsBT 2 cert401xW cert401xR cert401xSlices cert401xBlock8_8Specs
def cert401xBlock8_8 : List NodeSpec := [([10,21,2,3,4,5,6,7],[0,1],[0]),([10,0,2,3,4,31,5,6,7],[0,2],[]),([10,0,2,3,4,5,6,29,7],[0,2],[])]
lemma cert401xBlock8_8Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_8Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_8 = true := by decide +kernel
lemma cert401xBlock8_8Mem : ∀ ns ∈ cert401xBlock8_8, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_8Ok
def cert401xBlock8_9Specs : List PoolSpec := [(0,[(1,0,2)]),(1,[(3,1,7)]),(5,[(3,1,7)]),(0,[(1,0,4)]),(2,[(3,1,7)]),(8,[])]
def cert401xBlock8_9Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_9Specs
def cert401xBlock8_9 : List NodeSpec := [([10,0,2,3,4,5,6,28,7],[1,5],[]),([10,2,8,3,4,5,6,7],[0,1,2],[0]),([10,2,3,4,15,5,6,7],[1,3,4],[0])]
lemma cert401xBlock8_9Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_9Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_9 = true := by decide +kernel
lemma cert401xBlock8_9Mem : ∀ ns ∈ cert401xBlock8_9, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_9Ok
def cert401xBlock8_10Specs : List PoolSpec := [(4,[(3,0,6)]),(0,[(3,0,6)])]
def cert401xBlock8_10Pools : BT (Option BoundPool) := buildPoolsBT 1 cert401xW cert401xR cert401xSlices cert401xBlock8_10Specs
def cert401xBlock8_10 : List NodeSpec := [([21,1,2,3,4,5,26,6,7],[0,1],[]),([21,1,2,3,4,5,6,7,20],[0,1],[]),([21,1,2,3,4,5,6,7,14],[0,1],[])]
lemma cert401xBlock8_10Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_10Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_10 = true := by decide +kernel
lemma cert401xBlock8_10Mem : ∀ ns ∈ cert401xBlock8_10, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_10Ok
def cert401xBlock8_11Specs : List PoolSpec := [(1,[(1,1,5)]),(1,[(1,2,7)]),(1,[(1,1,3)]),(5,[(3,0,6)]),(2,[(3,0,6)]),(0,[(3,0,6)])]
def cert401xBlock8_11Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_11Specs
def cert401xBlock8_11 : List NodeSpec := [([21,2,3,16,4,5,6,7],[2,3,5],[0]),([21,2,3,4,5,9,6,7],[0,4,5],[0]),([0,1,2,3,4,5,6,13,39],[1],[])]
lemma cert401xBlock8_11Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_11Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_11 = true := by decide +kernel
lemma cert401xBlock8_11Mem : ∀ ns ∈ cert401xBlock8_11, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_11Ok
def cert401xBlock8_12Specs : List PoolSpec := [(1,[(1,4,7)]),(0,[(1,3,6)]),(0,[(1,5,6)])]
def cert401xBlock8_12Pools : BT (Option BoundPool) := buildPoolsBT 2 cert401xW cert401xR cert401xSlices cert401xBlock8_12Specs
def cert401xBlock8_12 : List NodeSpec := [([0,1,2,3,4,5,6,19,39],[0],[]),([0,1,2,3,4,5,27,7,39],[1],[]),([0,1,2,3,4,5,30,7,39],[2],[])]
lemma cert401xBlock8_12Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_12Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_12 = true := by decide +kernel
lemma cert401xBlock8_12Mem : ∀ ns ∈ cert401xBlock8_12, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_12Ok
def cert401xBlock8_13Specs : List PoolSpec := [(5,[(3,1,7)]),(1,[(1,1,3)]),(2,[(3,1,7)]),(9,[]),(6,[]),(14,[]),(6,[(3,1,7)]),(3,[(3,1,7)])]
def cert401xBlock8_13Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_13Specs
def cert401xBlock8_13 : List NodeSpec := [([0,2,3,17,4,5,6,7],[0,3,5,6],[0]),([0,2,3,16,4,5,6,28,7],[1,4],[]),([0,2,3,4,5,11,6,7],[2,3,5,7],[0])]
lemma cert401xBlock8_13Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_13Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_13 = true := by decide +kernel
lemma cert401xBlock8_13Mem : ∀ ns ∈ cert401xBlock8_13, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_13Ok
def cert401xBlock8_14Specs : List PoolSpec := [(1,[(1,1,5)]),(5,[]),(1,[(1,1,3)]),(2,[]),(8,[]),(9,[]),(0,[(1,3,6)]),(6,[]),(14,[]),(0,[(1,5,6)]),(3,[])]
def cert401xBlock8_14Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock8_14Specs
def cert401xBlock8_14 : List NodeSpec := [([0,2,3,4,5,9,6,29,7],[0,4],[]),([0,2,3,4,9,6,30,7],[0,3,8,9,10],[0]),([0,2,16,4,5,6,27,7],[1,2,5,6,7],[0])]
lemma cert401xBlock8_14Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_14Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_14 = true := by decide +kernel
lemma cert401xBlock8_14Mem : ∀ ns ∈ cert401xBlock8_14, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_14Ok
def cert401xBlock8_15Specs : List PoolSpec := [(0,[(1,0,2)]),(10,[]),(7,[]),(12,[]),(7,[(3,0,6)]),(5,[(3,0,6)]),(4,[(3,0,6)]),(2,[(3,0,6)])]
def cert401xBlock8_15Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_15Specs
def cert401xBlock8_15 : List NodeSpec := [([1,2,22,3,4,5,6,7],[1,3,4,5],[0]),([1,2,8,3,4,5,6,7,14],[0,2],[]),([1,2,3,4,23,5,6,7],[1,3,6,7],[0])]
lemma cert401xBlock8_15Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_15Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_15 = true := by decide +kernel
lemma cert401xBlock8_15Mem : ∀ ns ∈ cert401xBlock8_15, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_15Ok
def cert401xBlock8_16Specs : List PoolSpec := [(0,[(1,0,2)]),(10,[]),(5,[]),(1,[(1,2,7)]),(7,[]),(12,[]),(0,[(1,0,4)]),(4,[]),(2,[]),(1,[(1,4,7)])]
def cert401xBlock8_16Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock8_16Specs
def cert401xBlock8_16 : List NodeSpec := [([1,2,3,4,15,5,6,7,20],[6,7],[]),([1,2,3,15,5,6,7,19],[5,6,7,8,9],[0]),([1,8,3,4,5,6,7,13],[0,1,2,3,4],[0])]
lemma cert401xBlock8_16Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_16Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_16 = true := by decide +kernel
lemma cert401xBlock8_16Mem : ∀ ns ∈ cert401xBlock8_16, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_16Ok
def cert401xBlock8_17Specs : List PoolSpec := [(0,[(1,0,2)]),(1,[(1,1,5)]),(2,[(1,0,2)]),(5,[(1,1,5)]),(0,[(1,0,4)]),(1,[(1,1,3)]),(2,[(1,1,3)]),(5,[(1,0,4)])]
def cert401xBlock8_17Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock8_17Specs
def cert401xBlock8_17 : List NodeSpec := [([2,8,3,4,5,9,6,7],[0,1,2,3],[]),([2,3,16,4,15,5,6,7],[4,5,6,7],[])]
lemma cert401xBlock8_17Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock8_17Pools cert401xAutos cert401xBucket7 8 cert401xBlock8_17 = true := by decide +kernel
lemma cert401xBlock8_17Mem : ∀ ns ∈ cert401xBlock8_17, Impossible cert401xG 8 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket7Ok cert401xBlock8_17Ok
def cert401xNodes8 : List NodeSpec := cert401xBlock8_0 ++ cert401xBlock8_1 ++ cert401xBlock8_2 ++ cert401xBlock8_3 ++ cert401xBlock8_4 ++ cert401xBlock8_5 ++ cert401xBlock8_6 ++ cert401xBlock8_7 ++ cert401xBlock8_8 ++ cert401xBlock8_9 ++ cert401xBlock8_10 ++ cert401xBlock8_11 ++ cert401xBlock8_12 ++ cert401xBlock8_13 ++ cert401xBlock8_14 ++ cert401xBlock8_15 ++ cert401xBlock8_16 ++ cert401xBlock8_17
def cert401xBucket8 : BT (List (List Nat)) := buildBucketsBT cert401xW cert401xNodes8
lemma cert401xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert401xG 8 xs.toFinset) cert401xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert401xBlock8_0Mem cert401xBlock8_1Mem) cert401xBlock8_2Mem) cert401xBlock8_3Mem) cert401xBlock8_4Mem) cert401xBlock8_5Mem) cert401xBlock8_6Mem) cert401xBlock8_7Mem) cert401xBlock8_8Mem) cert401xBlock8_9Mem) cert401xBlock8_10Mem) cert401xBlock8_11Mem) cert401xBlock8_12Mem) cert401xBlock8_13Mem) cert401xBlock8_14Mem) cert401xBlock8_15Mem) cert401xBlock8_16Mem) cert401xBlock8_17Mem)
def cert401xBlock9_0Specs : List PoolSpec := [(1,[(3,1,7)]),(5,[(3,1,7)]),(10,[]),(5,[]),(1,[]),(12,[]),(2,[(3,1,7)]),(2,[]),(11,[]),(5,[(3,0,6)]),(2,[(3,0,6)]),(0,[(3,0,6)]),(8,[]),(0,[]),(14,[]),(13,[]),(8,[(1,2,4)])]
def cert401xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 5 cert401xW cert401xR cert401xSlices cert401xBlock9_0Specs
def cert401xBlock9_0 : List NodeSpec := [([10,0,2,3,4,5,6,7],[0,1,6,12,13,14,15],[0]),([21,1,2,3,4,5,6,7],[4,5,8,9,10,11,12],[0]),([0,1,2,3,4,31,5,6,7],[2,3,4,5,7,13,16],[0])]
lemma cert401xBlock9_0Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock9_0Pools cert401xAutos cert401xBucket8 9 cert401xBlock9_0 = true := by decide +kernel
lemma cert401xBlock9_0Mem : ∀ ns ∈ cert401xBlock9_0, Impossible cert401xG 9 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket8Ok cert401xBlock9_0Ok
def cert401xBlock9_1Specs : List PoolSpec := [(10,[]),(5,[]),(7,[]),(1,[]),(12,[]),(2,[]),(11,[]),(9,[]),(6,[]),(0,[]),(14,[]),(13,[]),(8,[(1,3,5)])]
def cert401xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock9_1Specs
def cert401xBlock9_1 : List NodeSpec := [([0,1,2,3,4,41,5,6,7],[1,3,4,5,7,8,9,11],[0]),([0,1,2,3,4,5,34,6,7],[0,1,2,3,5,6,9,10],[0]),([0,1,2,3,4,5,26,6,7],[1,3,5,7,9,10,12],[0])]
lemma cert401xBlock9_1Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock9_1Pools cert401xAutos cert401xBucket8 9 cert401xBlock9_1 = true := by decide +kernel
lemma cert401xBlock9_1Mem : ∀ ns ∈ cert401xBlock9_1, Impossible cert401xG 9 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket8Ok cert401xBlock9_1Ok
def cert401xBlock9_2Specs : List PoolSpec := [(10,[]),(5,[]),(1,[]),(12,[]),(2,[]),(9,[]),(6,[]),(0,[]),(14,[]),(13,[]),(8,[(1,2,6)]),(8,[(1,4,6)])]
def cert401xBlock9_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock9_2Specs
def cert401xBlock9_2 : List NodeSpec := [([0,1,2,3,4,5,6,29,7],[0,1,2,3,4,7,8,10],[0]),([0,1,2,3,4,5,6,27,7],[1,2,3,4,5,6,7,8,9],[0]),([0,1,2,3,4,5,6,28,7],[0,1,2,3,4,5,7,11],[0])]
lemma cert401xBlock9_2Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock9_2Pools cert401xAutos cert401xBucket8 9 cert401xBlock9_2 = true := by decide +kernel
lemma cert401xBlock9_2Mem : ∀ ns ∈ cert401xBlock9_2, Impossible cert401xG 9 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket8Ok cert401xBlock9_2Ok
def cert401xBlock9_3Specs : List PoolSpec := [(10,[]),(5,[]),(7,[]),(1,[]),(12,[]),(2,[]),(11,[]),(9,[]),(0,[]),(14,[]),(8,[(1,3,7)]),(8,[(1,5,6)])]
def cert401xBlock9_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock9_3Specs
def cert401xBlock9_3 : List NodeSpec := [([0,1,2,3,4,5,6,30,7],[0,1,3,5,7,8,9,11],[0]),([0,1,2,3,4,5,6,7,13],[0,1,2,3,4,5,6,8,9],[0]),([0,1,2,3,4,5,6,7,20],[1,3,4,5,7,8,9,10],[0])]
lemma cert401xBlock9_3Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock9_3Pools cert401xAutos cert401xBucket8 9 cert401xBlock9_3 = true := by decide +kernel
lemma cert401xBlock9_3Mem : ∀ ns ∈ cert401xBlock9_3, Impossible cert401xG 9 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket8Ok cert401xBlock9_3Ok
def cert401xBlock9_4Specs : List PoolSpec := [(10,[]),(5,[]),(1,[]),(12,[]),(2,[]),(9,[]),(0,[]),(14,[]),(8,[(1,4,7)]),(8,[(1,5,7)]),(8,[(1,6,7)])]
def cert401xBlock9_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock9_4Specs
def cert401xBlock9_4 : List NodeSpec := [([0,1,2,3,4,5,6,7,19],[0,1,2,3,4,5,6,8],[0]),([0,1,2,3,4,5,6,7,14],[0,1,2,4,5,6,7,9],[0]),([0,1,2,3,4,5,6,7,39],[0,1,2,3,4,5,6,7,10],[0])]
lemma cert401xBlock9_4Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock9_4Pools cert401xAutos cert401xBucket8 9 cert401xBlock9_4 = true := by decide +kernel
lemma cert401xBlock9_4Mem : ∀ ns ∈ cert401xBlock9_4, Impossible cert401xG 9 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket8Ok cert401xBlock9_4Ok
def cert401xBlock9_5Specs : List PoolSpec := [(0,[(1,0,2)]),(1,[(1,1,5)]),(2,[(1,0,2)]),(5,[(1,1,5)]),(5,[]),(7,[]),(1,[]),(12,[]),(1,[(1,1,3)]),(2,[(1,1,3)]),(2,[]),(6,[]),(0,[]),(14,[]),(3,[]),(13,[])]
def cert401xBlock9_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert401xW cert401xR cert401xSlices cert401xBlock9_5Specs
def cert401xBlock9_5 : List NodeSpec := [([0,2,3,16,4,5,6,7],[4,8,9,11,12,13],[0]),([0,2,3,4,5,9,6,7],[1,3,10,12,14,15],[0]),([1,2,8,3,4,5,6,7],[0,2,4,5,6,7],[0])]
lemma cert401xBlock9_5Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock9_5Pools cert401xAutos cert401xBucket8 9 cert401xBlock9_5 = true := by decide +kernel
lemma cert401xBlock9_5Mem : ∀ ns ∈ cert401xBlock9_5, Impossible cert401xG 9 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket8Ok cert401xBlock9_5Ok
def cert401xBlock9_6Specs : List PoolSpec := [(1,[]),(0,[(1,0,4)]),(5,[(1,0,4)]),(4,[]),(2,[]),(11,[])]
def cert401xBlock9_6Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock9_6Specs
def cert401xBlock9_6 : List NodeSpec := [([1,2,3,4,15,5,6,7],[0,1,2,3,4,5],[0])]
lemma cert401xBlock9_6Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock9_6Pools cert401xAutos cert401xBucket8 9 cert401xBlock9_6 = true := by decide +kernel
lemma cert401xBlock9_6Mem : ∀ ns ∈ cert401xBlock9_6, Impossible cert401xG 9 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket8Ok cert401xBlock9_6Ok
def cert401xNodes9 : List NodeSpec := cert401xBlock9_0 ++ cert401xBlock9_1 ++ cert401xBlock9_2 ++ cert401xBlock9_3 ++ cert401xBlock9_4 ++ cert401xBlock9_5 ++ cert401xBlock9_6
def cert401xBucket9 : BT (List (List Nat)) := buildBucketsBT cert401xW cert401xNodes9
lemma cert401xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert401xG 9 xs.toFinset) cert401xBucket9 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert401xBlock9_0Mem cert401xBlock9_1Mem) cert401xBlock9_2Mem) cert401xBlock9_3Mem) cert401xBlock9_4Mem) cert401xBlock9_5Mem) cert401xBlock9_6Mem)
def cert401xBlock10_0Specs : List PoolSpec := [(5,[]),(1,[]),(2,[]),(8,[]),(0,[])]
def cert401xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert401xW cert401xR cert401xSlices cert401xBlock10_0Specs
def cert401xBlock10_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4],[0])]
lemma cert401xBlock10_0Ok : checkNodesBT cert401xW cert401xG cert401xMask cert401xBlock10_0Pools cert401xAutos cert401xBucket9 10 cert401xBlock10_0 = true := by decide +kernel
lemma cert401xBlock10_0Mem : ∀ ns ∈ cert401xBlock10_0, Impossible cert401xG 10 (nodeValsBT cert401xW ns).toFinset := checkNodesBT_mem (by decide) cert401xPairs cert401xWOk (buildPoolsBT_sound cert401xSlicesOk) cert401xAutosOk cert401xBucket9Ok cert401xBlock10_0Ok
def cert401xNodes10 : List NodeSpec := cert401xBlock10_0
def cert401xBucket10 : BT (List (List Nat)) := buildBucketsBT cert401xW cert401xNodes10
lemma cert401xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert401xG 10 xs.toFinset) cert401xBucket10 := buildBucketsBT_of_mem cert401xBlock10_0Mem
lemma cert401xBound : Lower cert401xR cert401xG 11 := lower_of_forestBT (essPairs := [(VAR 0,64,65),(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,32,48),(VAR 5,16,48),(VAR 6,1,65),(VAR 7,2,130)]) (by decide +kernel) cert401xBucket10Ok (by decide +kernel)
namespace Graph24
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 6) || (x 1 && x 7) || (x 2 && x 3) || (x 2 && x 6) || (x 3 && x 7) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,2]⟩,⟨.or,[8,4]⟩,⟨.and,[6,9]⟩,⟨.and,[1,7]⟩,⟨.or,[2,7]⟩,⟨.and,[3,12]⟩,⟨.or,[4,7]⟩,⟨.and,[5,14]⟩,⟨.or,[10,11]⟩,⟨.or,[16,13]⟩,⟨.or,[17,15]⟩],18⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert401xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert401xG ≠ 0 := by decide
  have hlt : cert401xG < 2^256 := by decide
  have hbit : cert401xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert401xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert401xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph24
end Frontier
