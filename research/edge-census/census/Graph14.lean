import Graph13
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert108xR : List Nat := varsOf 75
def cert108xG : Nat := 0xffccffccffccffcc8888888888888888ffccffccffccffcc8888888888888888
def cert108xPos : List Nat := [3,3,11,11,66,66,73]
def cert108xNeg : List Nat := [1,2,9,10,2,64,9]
def cert108xMask : Nat := fullMask 7
def cert108xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert108xSteps : List (Nat × Nat × Nat) := []
def cert108xW : BT Decor := buildWiresBT 2 cert108xBase cert108xSteps
def cert108xAutoList : List (List (Nat × Nat)) := [[]]
def cert108xAutos : BT (List (Nat × Nat)) := btOfList 1 cert108xAutoList
lemma cert108xPairs : goodPairs cert108xG cert108xPos cert108xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert108xBaseOk : ∀ x ∈ cert108xBase, faithful cert108xPos cert108xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert108xWOk : btAll (fun x => faithful cert108xPos cert108xNeg x ∧ x.1 < 2^256) cert108xW := buildWiresBT_faithful cert108xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert108xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert108xG = cert108xG) cert108xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert108xSliceList : List (Option (Nat × Nat)) := []
def cert108xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert108xSliceList
lemma cert108xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert108xR cert108xG p.1 p.2) cert108xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert108xR cert108xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert108xEmpty : BT (List (List Nat)) := BT.empty
lemma cert108xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert108xG (3 - 1) xs.toFinset) cert108xEmpty := trivial
def cert108xBlock3_0Specs : List PoolSpec := []
def cert108xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert108xW cert108xR cert108xSlices cert108xBlock3_0Specs
def cert108xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert108xBlock3_0Ok : checkNodesBT cert108xW cert108xG cert108xMask cert108xBlock3_0Pools cert108xAutos cert108xEmpty 3 cert108xBlock3_0 = true := by decide +kernel
lemma cert108xBlock3_0Mem : ∀ ns ∈ cert108xBlock3_0, Impossible cert108xG 3 (nodeValsBT cert108xW ns).toFinset := checkNodesBT_mem (by decide) cert108xPairs cert108xWOk (buildPoolsBT_sound cert108xSlicesOk) cert108xAutosOk cert108xEmptyOk cert108xBlock3_0Ok
def cert108xNodes3 : List NodeSpec := cert108xBlock3_0
def cert108xBucket3 : BT (List (List Nat)) := buildBucketsBT cert108xW cert108xNodes3
lemma cert108xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert108xG 3 xs.toFinset) cert108xBucket3 := buildBucketsBT_of_mem cert108xBlock3_0Mem
lemma cert108xBound : Lower cert108xR cert108xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,64,72),(VAR 6,2,66)]) (by decide +kernel) cert108xBucket3Ok (by decide +kernel)
def cert109xR : List Nat := varsOf 71
def cert109xG : Nat := 0xececececececececa8a8a8a8a8a8a8a8ececececececececa8a8a8a8a8a8a8a8
def cert109xPos : List Nat := [3,3,5,5,69,69,70]
def cert109xNeg : List Nat := [1,2,1,4,65,68,68]
def cert109xMask : Nat := fullMask 7
def cert109xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x43,0x2),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7c,0x68),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert109xSteps : List (Nat × Nat × Nat) := []
def cert109xW : BT Decor := buildWiresBT 2 cert109xBase cert109xSteps
def cert109xAutoList : List (List (Nat × Nat)) := [[]]
def cert109xAutos : BT (List (Nat × Nat)) := btOfList 1 cert109xAutoList
lemma cert109xPairs : goodPairs cert109xG cert109xPos cert109xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert109xBaseOk : ∀ x ∈ cert109xBase, faithful cert109xPos cert109xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert109xWOk : btAll (fun x => faithful cert109xPos cert109xNeg x ∧ x.1 < 2^256) cert109xW := buildWiresBT_faithful cert109xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert109xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert109xG = cert109xG) cert109xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert109xSliceList : List (Option (Nat × Nat)) := []
def cert109xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert109xSliceList
lemma cert109xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert109xR cert109xG p.1 p.2) cert109xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert109xR cert109xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert109xEmpty : BT (List (List Nat)) := BT.empty
lemma cert109xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert109xG (3 - 1) xs.toFinset) cert109xEmpty := trivial
def cert109xBlock3_0Specs : List PoolSpec := []
def cert109xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert109xW cert109xR cert109xSlices cert109xBlock3_0Specs
def cert109xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert109xBlock3_0Ok : checkNodesBT cert109xW cert109xG cert109xMask cert109xBlock3_0Pools cert109xAutos cert109xEmpty 3 cert109xBlock3_0 = true := by decide +kernel
lemma cert109xBlock3_0Mem : ∀ ns ∈ cert109xBlock3_0, Impossible cert109xG 3 (nodeValsBT cert109xW ns).toFinset := checkNodesBT_mem (by decide) cert109xPairs cert109xWOk (buildPoolsBT_sound cert109xSlicesOk) cert109xAutosOk cert109xEmptyOk cert109xBlock3_0Ok
def cert109xNodes3 : List NodeSpec := cert109xBlock3_0
def cert109xBucket3 : BT (List (List Nat)) := buildBucketsBT cert109xW cert109xNodes3
lemma cert109xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert109xG 3 xs.toFinset) cert109xBucket3 := buildBucketsBT_of_mem cert109xBlock3_0Mem
lemma cert109xBound : Lower cert109xR cert109xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 6,2,66)]) (by decide +kernel) cert109xBucket3Ok (by decide +kernel)
def cert110xR : List Nat := varsOf 90
def cert110xG : Nat := 0xffccffccffccffccff000000ff000000ffccffccffccffccff000000ff000000
def cert110xPos : List Nat := [24,24,26,26,66,72,72,82]
def cert110xNeg : List Nat := [8,16,10,18,2,8,64,18]
def cert110xMask : Nat := fullMask 8
def cert110xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x9c,0x9c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def cert110xSteps : List (Nat × Nat × Nat) := []
def cert110xW : BT Decor := buildWiresBT 2 cert110xBase cert110xSteps
def cert110xAutoList : List (List (Nat × Nat)) := [[]]
def cert110xAutos : BT (List (Nat × Nat)) := btOfList 1 cert110xAutoList
lemma cert110xPairs : goodPairs cert110xG cert110xPos cert110xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert110xBaseOk : ∀ x ∈ cert110xBase, faithful cert110xPos cert110xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert110xWOk : btAll (fun x => faithful cert110xPos cert110xNeg x ∧ x.1 < 2^256) cert110xW := buildWiresBT_faithful cert110xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert110xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert110xG = cert110xG) cert110xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert110xSliceList : List (Option (Nat × Nat)) := []
def cert110xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert110xSliceList
lemma cert110xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert110xR cert110xG p.1 p.2) cert110xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert110xR cert110xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert110xEmpty : BT (List (List Nat)) := BT.empty
lemma cert110xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert110xG (3 - 1) xs.toFinset) cert110xEmpty := trivial
def cert110xBlock3_0Specs : List PoolSpec := []
def cert110xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert110xW cert110xR cert110xSlices cert110xBlock3_0Specs
def cert110xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert110xBlock3_0Ok : checkNodesBT cert110xW cert110xG cert110xMask cert110xBlock3_0Pools cert110xAutos cert110xEmpty 3 cert110xBlock3_0 = true := by decide +kernel
lemma cert110xBlock3_0Mem : ∀ ns ∈ cert110xBlock3_0, Impossible cert110xG 3 (nodeValsBT cert110xW ns).toFinset := checkNodesBT_mem (by decide) cert110xPairs cert110xWOk (buildPoolsBT_sound cert110xSlicesOk) cert110xAutosOk cert110xEmptyOk cert110xBlock3_0Ok
def cert110xNodes3 : List NodeSpec := cert110xBlock3_0
def cert110xBucket3 : BT (List (List Nat)) := buildBucketsBT cert110xW cert110xNodes3
lemma cert110xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert110xG 3 xs.toFinset) cert110xBucket3 := buildBucketsBT_of_mem cert110xBlock3_0Mem
lemma cert110xBound : Lower cert110xR cert110xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66)]) (by decide +kernel) cert110xBucket3Ok (by decide +kernel)
def cert107xR : List Nat := varsOf 95
def cert107xG : Nat := 0xffecffecffecffecffa8a8a8ffa8a8a8ffecffecffecffecffa8a8a8ffa8a8a8
def cert107xPos : List Nat := [3,3,5,5,11,11,13,19,19,21,24,24,25,25,26,26,28,28,66,66,69,69,70,70,72,73,82]
def cert107xNeg : List Nat := [1,2,1,4,9,10,9,17,18,17,8,16,9,17,10,18,12,20,2,64,65,68,6,68,64,9,18]
def cert107xMask : Nat := fullMask 27
def cert107xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x23033ff,0x21032d5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4ccc1b3,0x444c122),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xf3024c,0xe30008),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x303fc70,0x2015470),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x403ff80,0x402ab80),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fc0000,0x1b80000)]
def cert107xSteps : List (Nat × Nat × Nat) := []
def cert107xW : BT Decor := buildWiresBT 3 cert107xBase cert107xSteps
def cert107xAutoList : List (List (Nat × Nat)) := [[]]
def cert107xAutos : BT (List (Nat × Nat)) := btOfList 1 cert107xAutoList
lemma cert107xPairs : goodPairs cert107xG cert107xPos cert107xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert107xBaseOk : ∀ x ∈ cert107xBase, faithful cert107xPos cert107xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert107xWOk : btAll (fun x => faithful cert107xPos cert107xNeg x ∧ x.1 < 2^256) cert107xW := buildWiresBT_faithful cert107xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert107xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert107xG = cert107xG) cert107xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert107xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 20 0,4),some (subcubeFast 8 16,4),some (subcubeFast 1 4,4)]
def cert107xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert107xSliceList
lemma cert107xSlice0 : Slice cert107xR cert107xG (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert108xR) (qGoal := cert108xG) (by decide +kernel) cert108xBound
lemma cert107xSlice1 : Slice cert107xR cert107xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert109xR) (qGoal := cert109xG) (by decide +kernel) cert109xBound
lemma cert107xSlice2 : Slice cert107xR cert107xG (subcubeFast 1 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert110xR) (qGoal := cert110xG) (by decide +kernel) cert110xBound
lemma cert107xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert107xR cert107xG p.1 p.2) cert107xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert107xR cert107xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert107xSlice0) (forall_cons (fun _ h => by cases h; exact cert107xSlice1) (forall_cons (fun _ h => by cases h; exact cert107xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert107xEmpty : BT (List (List Nat)) := BT.empty
lemma cert107xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert107xG (6 - 1) xs.toFinset) cert107xEmpty := trivial
def cert107xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert107xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert107xW cert107xR cert107xSlices cert107xBlock6_0Specs
def cert107xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert107xBlock6_0Ok : checkNodesBT cert107xW cert107xG cert107xMask cert107xBlock6_0Pools cert107xAutos cert107xEmpty 6 cert107xBlock6_0 = true := by decide +kernel
lemma cert107xBlock6_0Mem : ∀ ns ∈ cert107xBlock6_0, Impossible cert107xG 6 (nodeValsBT cert107xW ns).toFinset := checkNodesBT_mem (by decide) cert107xPairs cert107xWOk (buildPoolsBT_sound cert107xSlicesOk) cert107xAutosOk cert107xEmptyOk cert107xBlock6_0Ok
def cert107xNodes6 : List NodeSpec := cert107xBlock6_0
def cert107xBucket6 : BT (List (List Nat)) := buildBucketsBT cert107xW cert107xNodes6
lemma cert107xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert107xG 6 xs.toFinset) cert107xBucket6 := buildBucketsBT_of_mem cert107xBlock6_0Mem
lemma cert107xBound : Lower cert107xR cert107xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66)]) (by decide +kernel) cert107xBucket6Ok (by decide +kernel)
def cert112xR : List Nat := varsOf 99
def cert112xG : Nat := 0xffffffffcccccccc8888888888888888ffffffffcccccccc8888888888888888
def cert112xPos : List Nat := [3,3,35,35,66,66,97]
def cert112xNeg : List Nat := [1,2,33,34,2,64,33]
def cert112xMask : Nat := fullMask 7
def cert112xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert112xSteps : List (Nat × Nat × Nat) := []
def cert112xW : BT Decor := buildWiresBT 2 cert112xBase cert112xSteps
def cert112xAutoList : List (List (Nat × Nat)) := [[]]
def cert112xAutos : BT (List (Nat × Nat)) := btOfList 1 cert112xAutoList
lemma cert112xPairs : goodPairs cert112xG cert112xPos cert112xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert112xBaseOk : ∀ x ∈ cert112xBase, faithful cert112xPos cert112xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert112xWOk : btAll (fun x => faithful cert112xPos cert112xNeg x ∧ x.1 < 2^256) cert112xW := buildWiresBT_faithful cert112xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert112xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert112xG = cert112xG) cert112xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert112xSliceList : List (Option (Nat × Nat)) := []
def cert112xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert112xSliceList
lemma cert112xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert112xR cert112xG p.1 p.2) cert112xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert112xR cert112xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert112xEmpty : BT (List (List Nat)) := BT.empty
lemma cert112xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert112xG (3 - 1) xs.toFinset) cert112xEmpty := trivial
def cert112xBlock3_0Specs : List PoolSpec := []
def cert112xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert112xW cert112xR cert112xSlices cert112xBlock3_0Specs
def cert112xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert112xBlock3_0Ok : checkNodesBT cert112xW cert112xG cert112xMask cert112xBlock3_0Pools cert112xAutos cert112xEmpty 3 cert112xBlock3_0 = true := by decide +kernel
lemma cert112xBlock3_0Mem : ∀ ns ∈ cert112xBlock3_0, Impossible cert112xG 3 (nodeValsBT cert112xW ns).toFinset := checkNodesBT_mem (by decide) cert112xPairs cert112xWOk (buildPoolsBT_sound cert112xSlicesOk) cert112xAutosOk cert112xEmptyOk cert112xBlock3_0Ok
def cert112xNodes3 : List NodeSpec := cert112xBlock3_0
def cert112xBucket3 : BT (List (List Nat)) := buildBucketsBT cert112xW cert112xNodes3
lemma cert112xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert112xG 3 xs.toFinset) cert112xBucket3 := buildBucketsBT_of_mem cert112xBlock3_0Mem
lemma cert112xBound : Lower cert112xR cert112xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert112xBucket3Ok (by decide +kernel)
def cert111xR : List Nat := varsOf 123
def cert111xG : Nat := 0xffffffffffccffccff888888ff888888ffffffffffccffccff888888ff888888
def cert111xPos : List Nat := [3,3,11,11,19,19,24,24,25,25,26,26,35,35,56,56,66,66,72,73,82,96,96,97,97,112,112]
def cert111xNeg : List Nat := [1,2,9,10,17,18,8,16,9,17,10,18,33,34,40,48,2,64,64,9,18,32,64,33,65,48,80]
def cert111xMask : Nat := fullMask 27
def cert111xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x188333f,0x1881315),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x133c3f,0x112c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xccfcc,0x8454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x610cff0,0x6108ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e0f000,0x2a0f000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7ff0000,0x5460000)]
def cert111xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert111xW : BT Decor := buildWiresBT 3 cert111xBase cert111xSteps
def cert111xAutoList : List (List (Nat × Nat)) := [[]]
def cert111xAutos : BT (List (Nat × Nat)) := btOfList 1 cert111xAutoList
lemma cert111xPairs : goodPairs cert111xG cert111xPos cert111xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert111xBaseOk : ∀ x ∈ cert111xBase, faithful cert111xPos cert111xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert111xWOk : btAll (fun x => faithful cert111xPos cert111xNeg x ∧ x.1 < 2^256) cert111xW := buildWiresBT_faithful cert111xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert111xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert111xG = cert111xG) cert111xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert111xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 8 16,4),some (subcubeFast 3 0,4),some (subcubeFast 2 1,4)]
def cert111xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert111xSliceList
lemma cert111xSlice0 : Slice cert111xR cert111xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert108xR) (qGoal := cert108xG) (by decide +kernel) cert108xBound
lemma cert111xSlice1 : Slice cert111xR cert111xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert112xR) (qGoal := cert112xG) (by decide +kernel) cert112xBound
lemma cert111xSlice2 : Slice cert111xR cert111xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert85xR) (qGoal := cert85xG) (by decide +kernel) cert85xBound
lemma cert111xSlice3 : Slice cert111xR cert111xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert85xR) (qGoal := cert85xG) (by decide +kernel) cert85xBound
lemma cert111xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert111xR cert111xG p.1 p.2) cert111xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert111xR cert111xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert111xSlice0) (forall_cons (fun _ h => by cases h; exact cert111xSlice1) (forall_cons (fun _ h => by cases h; exact cert111xSlice2) (forall_cons (fun _ h => by cases h; exact cert111xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert111xEmpty : BT (List (List Nat)) := BT.empty
lemma cert111xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert111xG (5 - 1) xs.toFinset) cert111xEmpty := trivial
def cert111xBlock5_0Specs : List PoolSpec := []
def cert111xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert111xW cert111xR cert111xSlices cert111xBlock5_0Specs
def cert111xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert111xBlock5_0Ok : checkNodesBT cert111xW cert111xG cert111xMask cert111xBlock5_0Pools cert111xAutos cert111xEmpty 5 cert111xBlock5_0 = true := by decide +kernel
lemma cert111xBlock5_0Mem : ∀ ns ∈ cert111xBlock5_0, Impossible cert111xG 5 (nodeValsBT cert111xW ns).toFinset := checkNodesBT_mem (by decide) cert111xPairs cert111xWOk (buildPoolsBT_sound cert111xSlicesOk) cert111xAutosOk cert111xEmptyOk cert111xBlock5_0Ok
def cert111xNodes5 : List NodeSpec := cert111xBlock5_0
def cert111xBucket5 : BT (List (List Nat)) := buildBucketsBT cert111xW cert111xNodes5
lemma cert111xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert111xG 5 xs.toFinset) cert111xBucket5 := buildBucketsBT_of_mem cert111xBlock5_0Mem
def cert111xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert111xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert111xW cert111xR cert111xSlices cert111xBlock6_0Specs
def cert111xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert111xBlock6_0Ok : checkNodesBT cert111xW cert111xG cert111xMask cert111xBlock6_0Pools cert111xAutos cert111xBucket5 6 cert111xBlock6_0 = true := by decide +kernel
lemma cert111xBlock6_0Mem : ∀ ns ∈ cert111xBlock6_0, Impossible cert111xG 6 (nodeValsBT cert111xW ns).toFinset := checkNodesBT_mem (by decide) cert111xPairs cert111xWOk (buildPoolsBT_sound cert111xSlicesOk) cert111xAutosOk cert111xBucket5Ok cert111xBlock6_0Ok
def cert111xNodes6 : List NodeSpec := cert111xBlock6_0
def cert111xBucket6 : BT (List (List Nat)) := buildBucketsBT cert111xW cert111xNodes6
lemma cert111xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert111xG 6 xs.toFinset) cert111xBucket6 := buildBucketsBT_of_mem cert111xBlock6_0Mem
lemma cert111xBound : Lower cert111xR cert111xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert111xBucket6Ok (by decide +kernel)
def cert114xR : List Nat := varsOf 135
def cert114xG : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def cert114xPos : List Nat := [3,3,5,5,131,131,134]
def cert114xNeg : List Nat := [1,2,1,4,129,130,130]
def cert114xMask : Nat := fullMask 7
def cert114xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x73,0x62),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert114xSteps : List (Nat × Nat × Nat) := []
def cert114xW : BT Decor := buildWiresBT 2 cert114xBase cert114xSteps
def cert114xAutoList : List (List (Nat × Nat)) := [[]]
def cert114xAutos : BT (List (Nat × Nat)) := btOfList 1 cert114xAutoList
lemma cert114xPairs : goodPairs cert114xG cert114xPos cert114xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert114xBaseOk : ∀ x ∈ cert114xBase, faithful cert114xPos cert114xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert114xWOk : btAll (fun x => faithful cert114xPos cert114xNeg x ∧ x.1 < 2^256) cert114xW := buildWiresBT_faithful cert114xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert114xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert114xG = cert114xG) cert114xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert114xSliceList : List (Option (Nat × Nat)) := []
def cert114xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert114xSliceList
lemma cert114xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert114xR cert114xG p.1 p.2) cert114xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert114xR cert114xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert114xEmpty : BT (List (List Nat)) := BT.empty
lemma cert114xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert114xG (3 - 1) xs.toFinset) cert114xEmpty := trivial
def cert114xBlock3_0Specs : List PoolSpec := []
def cert114xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert114xW cert114xR cert114xSlices cert114xBlock3_0Specs
def cert114xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert114xBlock3_0Ok : checkNodesBT cert114xW cert114xG cert114xMask cert114xBlock3_0Pools cert114xAutos cert114xEmpty 3 cert114xBlock3_0 = true := by decide +kernel
lemma cert114xBlock3_0Mem : ∀ ns ∈ cert114xBlock3_0, Impossible cert114xG 3 (nodeValsBT cert114xW ns).toFinset := checkNodesBT_mem (by decide) cert114xPairs cert114xWOk (buildPoolsBT_sound cert114xSlicesOk) cert114xAutosOk cert114xEmptyOk cert114xBlock3_0Ok
def cert114xNodes3 : List NodeSpec := cert114xBlock3_0
def cert114xBucket3 : BT (List (List Nat)) := buildBucketsBT cert114xW cert114xNodes3
lemma cert114xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert114xG 3 xs.toFinset) cert114xBucket3 := buildBucketsBT_of_mem cert114xBlock3_0Mem
lemma cert114xBound : Lower cert114xR cert114xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 7,4,132)]) (by decide +kernel) cert114xBucket3Ok (by decide +kernel)
def cert113xR : List Nat := varsOf 159
def cert113xG : Nat := 0xfffff8f8fffff8f8fffff8f8fffff8f8ffa8a8a8ffa8a8a8ffa8a8a8ffa8a8a8
def cert113xPos : List Nat := [3,3,5,5,11,11,13,19,19,21,24,24,25,25,26,26,28,28,131,131,132,132,134,134,140,144,145]
def cert113xNeg : List Nat := [1,2,1,4,9,10,9,17,18,17,8,16,9,17,10,18,12,20,129,130,4,128,6,130,12,128,17]
def cert113xMask : Nat := fullMask 27
def cert113xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x40c33ff,0x40432d5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xccc1b3,0xc8c122),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1f3024c,0x1530008),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x103fc70,0x1015470),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x603ff80,0x402ab80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x2ac0000)]
def cert113xSteps : List (Nat × Nat × Nat) := []
def cert113xW : BT Decor := buildWiresBT 3 cert113xBase cert113xSteps
def cert113xAutoList : List (List (Nat × Nat)) := [[]]
def cert113xAutos : BT (List (Nat × Nat)) := btOfList 1 cert113xAutoList
lemma cert113xPairs : goodPairs cert113xG cert113xPos cert113xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert113xBaseOk : ∀ x ∈ cert113xBase, faithful cert113xPos cert113xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert113xWOk : btAll (fun x => faithful cert113xPos cert113xNeg x ∧ x.1 < 2^256) cert113xW := buildWiresBT_faithful cert113xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert113xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert113xG = cert113xG) cert113xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert113xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 8,4),some (subcubeFast 10 0,4),some (subcubeFast 1 2,4)]
def cert113xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert113xSliceList
lemma cert113xSlice0 : Slice cert113xR cert113xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert114xR) (qGoal := cert114xG) (by decide +kernel) cert114xBound
lemma cert113xSlice1 : Slice cert113xR cert113xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert88xR) (qGoal := cert88xG) (by decide +kernel) cert88xBound
lemma cert113xSlice2 : Slice cert113xR cert113xG (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert101xR) (qGoal := cert101xG) (by decide +kernel) cert101xBound
lemma cert113xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert113xR cert113xG p.1 p.2) cert113xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert113xR cert113xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert113xSlice0) (forall_cons (fun _ h => by cases h; exact cert113xSlice1) (forall_cons (fun _ h => by cases h; exact cert113xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert113xEmpty : BT (List (List Nat)) := BT.empty
lemma cert113xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert113xG (6 - 1) xs.toFinset) cert113xEmpty := trivial
def cert113xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert113xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert113xW cert113xR cert113xSlices cert113xBlock6_0Specs
def cert113xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert113xBlock6_0Ok : checkNodesBT cert113xW cert113xG cert113xMask cert113xBlock6_0Pools cert113xAutos cert113xEmpty 6 cert113xBlock6_0 = true := by decide +kernel
lemma cert113xBlock6_0Mem : ∀ ns ∈ cert113xBlock6_0, Impossible cert113xG 6 (nodeValsBT cert113xW ns).toFinset := checkNodesBT_mem (by decide) cert113xPairs cert113xWOk (buildPoolsBT_sound cert113xSlicesOk) cert113xAutosOk cert113xEmptyOk cert113xBlock6_0Ok
def cert113xNodes6 : List NodeSpec := cert113xBlock6_0
def cert113xBucket6 : BT (List (List Nat)) := buildBucketsBT cert113xW cert113xNodes6
lemma cert113xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert113xG 6 xs.toFinset) cert113xBucket6 := buildBucketsBT_of_mem cert113xBlock6_0Mem
lemma cert113xBound : Lower cert113xR cert113xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 7,4,132)]) (by decide +kernel) cert113xBucket6Ok (by decide +kernel)
def cert116xR : List Nat := varsOf 226
def cert116xG : Nat := 0xffffffffccccccccffffffff00000000ffffffffcccccccc0000000000000000
def cert116xPos : List Nat := [66,66,96,96,160,162,162,194]
def cert116xNeg : List Nat := [2,64,32,64,32,34,130,130]
def cert116xMask : Nat := fullMask 8
def cert116xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xe3,0xe1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert116xSteps : List (Nat × Nat × Nat) := []
def cert116xW : BT Decor := buildWiresBT 2 cert116xBase cert116xSteps
def cert116xAutoList : List (List (Nat × Nat)) := [[]]
def cert116xAutos : BT (List (Nat × Nat)) := btOfList 1 cert116xAutoList
lemma cert116xPairs : goodPairs cert116xG cert116xPos cert116xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert116xBaseOk : ∀ x ∈ cert116xBase, faithful cert116xPos cert116xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert116xWOk : btAll (fun x => faithful cert116xPos cert116xNeg x ∧ x.1 < 2^256) cert116xW := buildWiresBT_faithful cert116xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert116xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert116xG = cert116xG) cert116xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert116xSliceList : List (Option (Nat × Nat)) := []
def cert116xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert116xSliceList
lemma cert116xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert116xR cert116xG p.1 p.2) cert116xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert116xR cert116xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert116xEmpty : BT (List (List Nat)) := BT.empty
lemma cert116xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert116xG (3 - 1) xs.toFinset) cert116xEmpty := trivial
def cert116xBlock3_0Specs : List PoolSpec := []
def cert116xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert116xW cert116xR cert116xSlices cert116xBlock3_0Specs
def cert116xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert116xBlock3_0Ok : checkNodesBT cert116xW cert116xG cert116xMask cert116xBlock3_0Pools cert116xAutos cert116xEmpty 3 cert116xBlock3_0 = true := by decide +kernel
lemma cert116xBlock3_0Mem : ∀ ns ∈ cert116xBlock3_0, Impossible cert116xG 3 (nodeValsBT cert116xW ns).toFinset := checkNodesBT_mem (by decide) cert116xPairs cert116xWOk (buildPoolsBT_sound cert116xSlicesOk) cert116xAutosOk cert116xEmptyOk cert116xBlock3_0Ok
def cert116xNodes3 : List NodeSpec := cert116xBlock3_0
def cert116xBucket3 : BT (List (List Nat)) := buildBucketsBT cert116xW cert116xNodes3
lemma cert116xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert116xG 3 xs.toFinset) cert116xBucket3 := buildBucketsBT_of_mem cert116xBlock3_0Mem
lemma cert116xBound : Lower cert116xR cert116xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,32,160)]) (by decide +kernel) cert116xBucket3Ok (by decide +kernel)
def cert115xR : List Nat := varsOf 231
def cert115xG : Nat := 0xfffffffffcfcfcfcfffffffff8f8f8f8ffffffffececececa8a8a8a8a8a8a8a8
def cert115xPos : List Nat := [3,3,3,3,3,3,5,5,5,5,5,35,35,37,66,66,66,66,69,69,70,70,96,97,97,100,131,131,132,132,134,134,160,161,162,194,196]
def cert115xNeg : List Nat := [1,2,33,34,129,130,1,4,33,65,68,33,34,33,2,64,68,130,65,68,6,68,64,33,65,68,129,130,4,128,6,130,128,33,130,130,68]
def cert115xMask : Nat := fullMask 37
def cert115xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x20d8c3fff,0x205842b55),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xccc33d83f,0xcc812502a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x10f23c27c0,0x1052390480),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x703c03800,0x20080390c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1803ffc000,0x10036d8600),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1ffc000000,0xdac020030)]
def cert115xSteps : List (Nat × Nat × Nat) := [(1,0,3),(1,0,4),(3,1,7),(1,0,5),(3,2,9),(1,1,2),(3,0,11),(1,1,3),(2,13,4),(1,1,5),(1,2,3),(2,16,5),(1,2,4),(1,4,5),(3,3,19)]
def cert115xW : BT Decor := buildWiresBT 5 cert115xBase cert115xSteps
def cert115xAutoList : List (List (Nat × Nat)) := [[]]
def cert115xAutos : BT (List (Nat × Nat)) := btOfList 1 cert115xAutoList
lemma cert115xPairs : goodPairs cert115xG cert115xPos cert115xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert115xBaseOk : ∀ x ∈ cert115xBase, faithful cert115xPos cert115xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert115xWOk : btAll (fun x => faithful cert115xPos cert115xNeg x ∧ x.1 < 2^256) cert115xW := buildWiresBT_faithful cert115xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert115xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert115xG = cert115xG) cert115xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert115xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 132 0,4),some (subcubeFast 96 0,4),some (subcubeFast 66 0,4),some (subcubeFast 5 0,4),some (subcubeFast 3 0,4)]
def cert115xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert115xSliceList
lemma cert115xSlice0 : Slice cert115xR cert115xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert109xR) (qGoal := cert109xG) (by decide +kernel) cert109xBound
lemma cert115xSlice1 : Slice cert115xR cert115xG (subcubeFast 132 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert112xR) (qGoal := cert112xG) (by decide +kernel) cert112xBound
lemma cert115xSlice2 : Slice cert115xR cert115xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert114xR) (qGoal := cert114xG) (by decide +kernel) cert114xBound
lemma cert115xSlice3 : Slice cert115xR cert115xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert115xSlice4 : Slice cert115xR cert115xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert116xR) (qGoal := cert116xG) (by decide +kernel) cert116xBound
lemma cert115xSlice5 : Slice cert115xR cert115xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert103xR) (qGoal := cert103xG) (by decide +kernel) cert103xBound
lemma cert115xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert115xR cert115xG p.1 p.2) cert115xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert115xR cert115xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert115xSlice0) (forall_cons (fun _ h => by cases h; exact cert115xSlice1) (forall_cons (fun _ h => by cases h; exact cert115xSlice2) (forall_cons (fun _ h => by cases h; exact cert115xSlice3) (forall_cons (fun _ h => by cases h; exact cert115xSlice4) (forall_cons (fun _ h => by cases h; exact cert115xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert115xEmpty : BT (List (List Nat)) := BT.empty
lemma cert115xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert115xG (5 - 1) xs.toFinset) cert115xEmpty := trivial
def cert115xBlock5_0Specs : List PoolSpec := []
def cert115xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert115xW cert115xR cert115xSlices cert115xBlock5_0Specs
def cert115xBlock5_0 : List NodeSpec := [([17,0,1,2,3,4],[],[]),([14,0,1,2,3,5],[],[]),([20,0,1,2,4,5],[],[])]
lemma cert115xBlock5_0Ok : checkNodesBT cert115xW cert115xG cert115xMask cert115xBlock5_0Pools cert115xAutos cert115xEmpty 5 cert115xBlock5_0 = true := by decide +kernel
lemma cert115xBlock5_0Mem : ∀ ns ∈ cert115xBlock5_0, Impossible cert115xG 5 (nodeValsBT cert115xW ns).toFinset := checkNodesBT_mem (by decide) cert115xPairs cert115xWOk (buildPoolsBT_sound cert115xSlicesOk) cert115xAutosOk cert115xEmptyOk cert115xBlock5_0Ok
def cert115xBlock5_1Specs : List PoolSpec := []
def cert115xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert115xW cert115xR cert115xSlices cert115xBlock5_1Specs
def cert115xBlock5_1 : List NodeSpec := [([10,0,1,3,4,5],[],[]),([8,0,2,3,4,5],[],[]),([12,1,2,3,4,5],[],[])]
lemma cert115xBlock5_1Ok : checkNodesBT cert115xW cert115xG cert115xMask cert115xBlock5_1Pools cert115xAutos cert115xEmpty 5 cert115xBlock5_1 = true := by decide +kernel
lemma cert115xBlock5_1Mem : ∀ ns ∈ cert115xBlock5_1, Impossible cert115xG 5 (nodeValsBT cert115xW ns).toFinset := checkNodesBT_mem (by decide) cert115xPairs cert115xWOk (buildPoolsBT_sound cert115xSlicesOk) cert115xAutosOk cert115xEmptyOk cert115xBlock5_1Ok
def cert115xNodes5 : List NodeSpec := cert115xBlock5_0 ++ cert115xBlock5_1
def cert115xBucket5 : BT (List (List Nat)) := buildBucketsBT cert115xW cert115xNodes5
lemma cert115xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert115xG 5 xs.toFinset) cert115xBucket5 := buildBucketsBT_of_mem (forall_append cert115xBlock5_0Mem cert115xBlock5_1Mem)
def cert115xBlock6_0Specs : List PoolSpec := [(3,[]),(4,[])]
def cert115xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert115xW cert115xR cert115xSlices cert115xBlock6_0Specs
def cert115xBlock6_0 : List NodeSpec := [([0,1,2,11,3,4,5],[1],[0]),([0,1,2,3,6,4,5],[],[]),([0,1,2,3,13,4,5],[0],[0])]
lemma cert115xBlock6_0Ok : checkNodesBT cert115xW cert115xG cert115xMask cert115xBlock6_0Pools cert115xAutos cert115xBucket5 6 cert115xBlock6_0 = true := by decide +kernel
lemma cert115xBlock6_0Mem : ∀ ns ∈ cert115xBlock6_0, Impossible cert115xG 6 (nodeValsBT cert115xW ns).toFinset := checkNodesBT_mem (by decide) cert115xPairs cert115xWOk (buildPoolsBT_sound cert115xSlicesOk) cert115xAutosOk cert115xBucket5Ok cert115xBlock6_0Ok
def cert115xBlock6_1Specs : List PoolSpec := [(3,[]),(1,[])]
def cert115xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert115xW cert115xR cert115xSlices cert115xBlock6_1Specs
def cert115xBlock6_1 : List NodeSpec := [([0,1,2,3,16,4,5],[1],[0]),([0,1,2,3,4,7,5],[0],[0]),([0,1,2,3,4,18,5],[],[])]
lemma cert115xBlock6_1Ok : checkNodesBT cert115xW cert115xG cert115xMask cert115xBlock6_1Pools cert115xAutos cert115xBucket5 6 cert115xBlock6_1 = true := by decide +kernel
lemma cert115xBlock6_1Mem : ∀ ns ∈ cert115xBlock6_1, Impossible cert115xG 6 (nodeValsBT cert115xW ns).toFinset := checkNodesBT_mem (by decide) cert115xPairs cert115xWOk (buildPoolsBT_sound cert115xSlicesOk) cert115xAutosOk cert115xBucket5Ok cert115xBlock6_1Ok
def cert115xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert115xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert115xW cert115xR cert115xSlices cert115xBlock6_2Specs
def cert115xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,15],[],[]),([0,1,2,3,4,5,19],[1],[0])]
lemma cert115xBlock6_2Ok : checkNodesBT cert115xW cert115xG cert115xMask cert115xBlock6_2Pools cert115xAutos cert115xBucket5 6 cert115xBlock6_2 = true := by decide +kernel
lemma cert115xBlock6_2Mem : ∀ ns ∈ cert115xBlock6_2, Impossible cert115xG 6 (nodeValsBT cert115xW ns).toFinset := checkNodesBT_mem (by decide) cert115xPairs cert115xWOk (buildPoolsBT_sound cert115xSlicesOk) cert115xAutosOk cert115xBucket5Ok cert115xBlock6_2Ok
def cert115xNodes6 : List NodeSpec := cert115xBlock6_0 ++ cert115xBlock6_1 ++ cert115xBlock6_2
def cert115xBucket6 : BT (List (List Nat)) := buildBucketsBT cert115xW cert115xNodes6
lemma cert115xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert115xG 6 xs.toFinset) cert115xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert115xBlock6_0Mem cert115xBlock6_1Mem) cert115xBlock6_2Mem)
def cert115xBlock7_0Specs : List PoolSpec := [(3,[]),(1,[]),(4,[]),(0,[]),(2,[]),(5,[])]
def cert115xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert115xW cert115xR cert115xSlices cert115xBlock7_0Specs
def cert115xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert115xBlock7_0Ok : checkNodesBT cert115xW cert115xG cert115xMask cert115xBlock7_0Pools cert115xAutos cert115xBucket6 7 cert115xBlock7_0 = true := by decide +kernel
lemma cert115xBlock7_0Mem : ∀ ns ∈ cert115xBlock7_0, Impossible cert115xG 7 (nodeValsBT cert115xW ns).toFinset := checkNodesBT_mem (by decide) cert115xPairs cert115xWOk (buildPoolsBT_sound cert115xSlicesOk) cert115xAutosOk cert115xBucket6Ok cert115xBlock7_0Ok
def cert115xNodes7 : List NodeSpec := cert115xBlock7_0
def cert115xBucket7 : BT (List (List Nat)) := buildBucketsBT cert115xW cert115xNodes7
lemma cert115xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert115xG 7 xs.toFinset) cert115xBucket7 := buildBucketsBT_of_mem cert115xBlock7_0Mem
lemma cert115xBound : Lower cert115xR cert115xG 8 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert115xBucket7Ok (by decide +kernel)
def cert118xR := varsOf 79
def cert118xG : Nat := 0xffecffecffecffeca8a8a8a8a8a8a8a8ffecffecffecffeca8a8a8a8a8a8a8a8
lemma cert118xBound : Lower cert118xR cert118xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,64,72)]) (by decide +kernel) cert109xBound
def cert119xR := varsOf 91
def cert119xG : Nat := 0xffccffccffccffccff888888ff888888ffccffccffccffccff888888ff888888
lemma cert119xBound : Lower cert119xR cert119xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,8,24)]) (by decide +kernel) cert108xBound
def cert120xR := varsOf 91
def cert120xG : Nat := 0xffeeffeeffeeffeeffaaaaaaffaaaaaaffeeffeeffeeffeeffaaaaaaffaaaaaa
lemma cert120xBound : Lower cert120xR cert120xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert110xBound
def cert121xR := varsOf 79
def cert121xG : Nat := 0xffecffecffecffecffa8ffa8ffa8ffa8ffecffecffecffecffa8ffa8ffa8ffa8
lemma cert121xBound : Lower cert121xR cert121xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert109xBound
def cert122xR := varsOf 151
def cert122xG : Nat := 0xfffff8f8fffff8f8fffff8f8fffff8f8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
lemma cert122xBound : Lower cert122xR cert122xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,128,144)]) (by decide +kernel) cert114xBound
def cert123xR := varsOf 157
def cert123xG : Nat := 0xfffffafafffffafafffffafafffffafaffaaaaaaffaaaaaaffaaaaaaffaaaaaa
lemma cert123xBound : Lower cert123xR cert123xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert101xBound
def cert124xR := varsOf 151
def cert124xG : Nat := 0xfffff8f8fffff8f8fffff8f8fffff8f8ffffa8a8ffffa8a8ffffa8a8ffffa8a8
lemma cert124xBound : Lower cert124xR cert124xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert114xBound
def cert125xR := varsOf 199
def cert125xG : Nat := 0xfcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8ececececececececa8a8a8a8a8a8a8a8
lemma cert125xBound : Lower cert125xR cert125xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,4,132)]) (by decide +kernel) cert109xBound
def cert126xR := varsOf 199
def cert126xG : Nat := 0xfffffffffffffffff8f8f8f8f8f8f8f8ffffffffffffffffa8a8a8a8a8a8a8a8
lemma cert126xBound : Lower cert126xR cert126xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert114xBound
def cert127xR := varsOf 79
def cert127xG : Nat := 0xfffcfffcfffcfffcf8f8f8f8f8f8f8f8fffcfffcfffcfffcf8f8f8f8f8f8f8f8
lemma cert127xBound : Lower cert127xR cert127xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert108xBound
def cert128xR := varsOf 199
def cert128xG : Nat := 0xffffffffffffffffffffffffffffffffececececececececa8a8a8a8a8a8a8a8
lemma cert128xBound : Lower cert128xR cert128xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert109xBound
def cert129xR := varsOf 151
def cert129xG : Nat := 0xfffffcfcfffffcfcfffffcfcfffffcfcecececececececececececececececec
lemma cert129xBound : Lower cert129xR cert129xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert88xBound
def cert130xR := varsOf 218
def cert130xG : Nat := 0xffffffccffffffccffff0000ffff0000ffccffccffccffccff000000ff000000
lemma cert130xBound : Lower cert130xR cert130xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,16,144)]) (by decide +kernel) cert110xBound
def cert131xR := varsOf 218
def cert131xG : Nat := 0xffffffccffffffccffffccccffffccccffccffccffccffccffccccccffcccccc
lemma cert131xBound : Lower cert131xR cert131xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert96xBound
def cert132xR := varsOf 91
def cert132xG : Nat := 0xffffffccffffffccffff8888ffff8888ffffffccffffffccffff8888ffff8888
lemma cert132xBound : Lower cert132xR cert132xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert108xBound
def cert133xR := varsOf 220
def cert133xG : Nat := 0xfffffff0fffffff0fffff0f0fffff0f0ff00ff00ff00ff00ff000000ff000000
lemma cert133xBound : Lower cert133xR cert133xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,8,72)]) (by decide +kernel) cert101xBound
def cert134xR := varsOf 220
def cert134xG : Nat := 0xfffffff0fffffff0fffff0f0fffff0f0fff0fff0fff0fff0fff0f0f0fff0f0f0
lemma cert134xBound : Lower cert134xR cert134xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert96xBound
def cert135xR := varsOf 220
def cert135xG : Nat := 0xfffffffffffffffffffff0f0fffff0f0ffffffffffffffffff000000ff000000
lemma cert135xBound : Lower cert135xR cert135xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert101xBound
def cert136xR := varsOf 218
def cert136xG : Nat := 0xffffffffffffffffffffffffffffffffffccffccffccffccff000000ff000000
lemma cert136xBound : Lower cert136xR cert136xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert110xBound
def cert137xR : List Nat := varsOf 207
def cert137xG : Nat := 0xfffcfffcfffcfffcf8f8f8f8f8f8f8f8ffecffecffecffeca8a8a8a8a8a8a8a8
def cert137xPos : List Nat := [3,3,5,5,11,11,13,66,66,69,69,70,70,72,73,73,76,131,131,132,132,134,134,140,194,196,200]
def cert137xNeg : List Nat := [1,2,1,4,9,10,9,2,64,65,68,6,68,64,9,65,68,129,130,4,128,6,130,12,130,68,192]
def cert137xMask : Nat := fullMask 27
def cert137xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x6c67f,0x2c255),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x16619b3,0x16408a2),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f91e4c,0x2a91c08),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x481e070,0x804070),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x701ff80,0x601b700),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe0000,0x5560000)]
def cert137xSteps : List (Nat × Nat × Nat) := []
def cert137xW : BT Decor := buildWiresBT 3 cert137xBase cert137xSteps
def cert137xAutoList : List (List (Nat × Nat)) := [[]]
def cert137xAutos : BT (List (Nat × Nat)) := btOfList 1 cert137xAutoList
lemma cert137xPairs : goodPairs cert137xG cert137xPos cert137xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert137xBaseOk : ∀ x ∈ cert137xBase, faithful cert137xPos cert137xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert137xWOk : btAll (fun x => faithful cert137xPos cert137xNeg x ∧ x.1 < 2^256) cert137xW := buildWiresBT_faithful cert137xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert137xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert137xG = cert137xG) cert137xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert137xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 136 0,4),some (subcubeFast 64 8,4),some (subcubeFast 4 128,4)]
def cert137xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert137xSliceList
lemma cert137xSlice0 : Slice cert137xR cert137xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert109xR) (qGoal := cert109xG) (by decide +kernel) cert109xBound
lemma cert137xSlice1 : Slice cert137xR cert137xG (subcubeFast 64 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert114xR) (qGoal := cert114xG) (by decide +kernel) cert114xBound
lemma cert137xSlice2 : Slice cert137xR cert137xG (subcubeFast 4 128) 4 := slice_fast_direct (zDead := 0) (qRoots := cert108xR) (qGoal := cert108xG) (by decide +kernel) cert108xBound
lemma cert137xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert137xR cert137xG p.1 p.2) cert137xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert137xR cert137xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert137xSlice0) (forall_cons (fun _ h => by cases h; exact cert137xSlice1) (forall_cons (fun _ h => by cases h; exact cert137xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert137xEmpty : BT (List (List Nat)) := BT.empty
lemma cert137xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert137xG (6 - 1) xs.toFinset) cert137xEmpty := trivial
def cert137xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert137xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert137xW cert137xR cert137xSlices cert137xBlock6_0Specs
def cert137xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert137xBlock6_0Ok : checkNodesBT cert137xW cert137xG cert137xMask cert137xBlock6_0Pools cert137xAutos cert137xEmpty 6 cert137xBlock6_0 = true := by decide +kernel
lemma cert137xBlock6_0Mem : ∀ ns ∈ cert137xBlock6_0, Impossible cert137xG 6 (nodeValsBT cert137xW ns).toFinset := checkNodesBT_mem (by decide) cert137xPairs cert137xWOk (buildPoolsBT_sound cert137xSlicesOk) cert137xAutosOk cert137xEmptyOk cert137xBlock6_0Ok
def cert137xNodes6 : List NodeSpec := cert137xBlock6_0
def cert137xBucket6 : BT (List (List Nat)) := buildBucketsBT cert137xW cert137xNodes6
lemma cert137xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert137xG 6 xs.toFinset) cert137xBucket6 := buildBucketsBT_of_mem cert137xBlock6_0Mem
lemma cert137xBound : Lower cert137xR cert137xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,64,72),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert137xBucket6Ok (by decide +kernel)
def cert138xR : List Nat := varsOf 215
def cert138xG : Nat := 0xfffffcfcfffffcfcfffff8f8fffff8f8ececececececececa8a8a8a8a8a8a8a8
def cert138xPos : List Nat := [3,3,5,5,19,19,21,66,66,69,69,70,70,82,131,131,132,132,134,134,144,145,145,146,194,196,208]
def cert138xNeg : List Nat := [1,2,1,4,17,18,17,2,64,65,68,6,68,18,129,130,4,128,6,130,128,17,129,130,130,68,192]
def cert138xMask : Nat := fullMask 27
def cert138xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x60c67f,0x604255),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x18cf9b3,0x18ca8a2),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x20f1e4c,0x2051c08),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4f02070,0x202070),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7003f80,0x6001700),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x5dac000)]
def cert138xSteps : List (Nat × Nat × Nat) := []
def cert138xW : BT Decor := buildWiresBT 3 cert138xBase cert138xSteps
def cert138xAutoList : List (List (Nat × Nat)) := [[]]
def cert138xAutos : BT (List (Nat × Nat)) := btOfList 1 cert138xAutoList
lemma cert138xPairs : goodPairs cert138xG cert138xPos cert138xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert138xBaseOk : ∀ x ∈ cert138xBase, faithful cert138xPos cert138xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert138xWOk : btAll (fun x => faithful cert138xPos cert138xNeg x ∧ x.1 < 2^256) cert138xW := buildWiresBT_faithful cert138xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert138xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert138xG = cert138xG) cert138xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert138xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 16,4),some (subcubeFast 80 0,4),some (subcubeFast 2 64,4)]
def cert138xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert138xSliceList
lemma cert138xSlice0 : Slice cert138xR cert138xG (subcubeFast 128 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert109xR) (qGoal := cert109xG) (by decide +kernel) cert109xBound
lemma cert138xSlice1 : Slice cert138xR cert138xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert114xR) (qGoal := cert114xG) (by decide +kernel) cert114xBound
lemma cert138xSlice2 : Slice cert138xR cert138xG (subcubeFast 2 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert88xR) (qGoal := cert88xG) (by decide +kernel) cert88xBound
lemma cert138xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert138xR cert138xG p.1 p.2) cert138xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert138xR cert138xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert138xSlice0) (forall_cons (fun _ h => by cases h; exact cert138xSlice1) (forall_cons (fun _ h => by cases h; exact cert138xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert138xEmpty : BT (List (List Nat)) := BT.empty
lemma cert138xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert138xG (6 - 1) xs.toFinset) cert138xEmpty := trivial
def cert138xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert138xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert138xW cert138xR cert138xSlices cert138xBlock6_0Specs
def cert138xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert138xBlock6_0Ok : checkNodesBT cert138xW cert138xG cert138xMask cert138xBlock6_0Pools cert138xAutos cert138xEmpty 6 cert138xBlock6_0 = true := by decide +kernel
lemma cert138xBlock6_0Mem : ∀ ns ∈ cert138xBlock6_0, Impossible cert138xG 6 (nodeValsBT cert138xW ns).toFinset := checkNodesBT_mem (by decide) cert138xPairs cert138xWOk (buildPoolsBT_sound cert138xSlicesOk) cert138xAutosOk cert138xEmptyOk cert138xBlock6_0Ok
def cert138xNodes6 : List NodeSpec := cert138xBlock6_0
def cert138xBucket6 : BT (List (List Nat)) := buildBucketsBT cert138xW cert138xNodes6
lemma cert138xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert138xG 6 xs.toFinset) cert138xBucket6 := buildBucketsBT_of_mem cert138xBlock6_0Mem
lemma cert138xBound : Lower cert138xR cert138xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 4,128,144),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert138xBucket6Ok (by decide +kernel)
def cert139xR : List Nat := varsOf 219
def cert139xG : Nat := 0xffffffccffffffccffff8888ffff8888ffccffccffccffccff888888ff888888
def cert139xPos : List Nat := [3,3,11,11,19,19,24,24,25,25,26,26,66,66,72,73,82,131,131,144,144,145,146,194,200,208,208]
def cert139xNeg : List Nat := [1,2,9,10,17,18,8,16,9,17,10,18,2,64,64,9,18,129,130,16,128,17,18,130,192,80,192]
def cert139xMask : Nat := fullMask 27
def cert139xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x26833f,0x228315),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc73c3f,0xc51c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x100cfcc,0x854c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x6790ff0,0x2690ab0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x781f000,0x7006000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe0000,0x5960000)]
def cert139xSteps : List (Nat × Nat × Nat) := []
def cert139xW : BT Decor := buildWiresBT 3 cert139xBase cert139xSteps
def cert139xAutoList : List (List (Nat × Nat)) := [[]]
def cert139xAutos : BT (List (Nat × Nat)) := btOfList 1 cert139xAutoList
lemma cert139xPairs : goodPairs cert139xG cert139xPos cert139xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert139xBaseOk : ∀ x ∈ cert139xBase, faithful cert139xPos cert139xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert139xWOk : btAll (fun x => faithful cert139xPos cert139xNeg x ∧ x.1 < 2^256) cert139xW := buildWiresBT_faithful cert139xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert139xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert139xG = cert139xG) cert139xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert139xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 129 0,4),some (subcubeFast 16 128,4),some (subcubeFast 2 1,4)]
def cert139xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert139xSliceList
lemma cert139xSlice0 : Slice cert139xR cert139xG (subcubeFast 129 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert110xR) (qGoal := cert110xG) (by decide +kernel) cert110xBound
lemma cert139xSlice1 : Slice cert139xR cert139xG (subcubeFast 16 128) 4 := slice_fast_direct (zDead := 0) (qRoots := cert108xR) (qGoal := cert108xG) (by decide +kernel) cert108xBound
lemma cert139xSlice2 : Slice cert139xR cert139xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert96xR) (qGoal := cert96xG) (by decide +kernel) cert96xBound
lemma cert139xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert139xR cert139xG p.1 p.2) cert139xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert139xR cert139xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert139xSlice0) (forall_cons (fun _ h => by cases h; exact cert139xSlice1) (forall_cons (fun _ h => by cases h; exact cert139xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert139xEmpty : BT (List (List Nat)) := BT.empty
lemma cert139xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert139xG (6 - 1) xs.toFinset) cert139xEmpty := trivial
def cert139xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert139xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert139xW cert139xR cert139xSlices cert139xBlock6_0Specs
def cert139xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert139xBlock6_0Ok : checkNodesBT cert139xW cert139xG cert139xMask cert139xBlock6_0Pools cert139xAutos cert139xEmpty 6 cert139xBlock6_0 = true := by decide +kernel
lemma cert139xBlock6_0Mem : ∀ ns ∈ cert139xBlock6_0, Impossible cert139xG 6 (nodeValsBT cert139xW ns).toFinset := checkNodesBT_mem (by decide) cert139xPairs cert139xWOk (buildPoolsBT_sound cert139xSlicesOk) cert139xAutosOk cert139xEmptyOk cert139xBlock6_0Ok
def cert139xNodes6 : List NodeSpec := cert139xBlock6_0
def cert139xBucket6 : BT (List (List Nat)) := buildBucketsBT cert139xW cert139xNodes6
lemma cert139xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert139xG 6 xs.toFinset) cert139xBucket6 := buildBucketsBT_of_mem cert139xBlock6_0Mem
lemma cert139xBound : Lower cert139xR cert139xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66),(VAR 7,16,144)]) (by decide +kernel) cert139xBucket6Ok (by decide +kernel)
def cert140xR : List Nat := varsOf 222
def cert140xG : Nat := 0xfffffffcfffffffcfffff0f0fffff0f0ffccffccffccffccff000000ff000000
def cert140xPos : List Nat := [24,24,26,26,28,28,66,66,70,70,72,72,82,82,132,132,134,134,140,140,144,144,194,194,196,196,200,208]
def cert140xNeg : List Nat := [8,16,10,18,12,20,2,64,6,68,8,64,18,80,4,128,6,130,12,136,16,128,130,192,68,192,192,192]
def cert140xMask : Nat := fullMask 28
def cert140xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc333cc,0x43114c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30fc330,0x1054330),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x40c0c3f,0xc0415),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x830303f,0x10302a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfc03fc0,0xf802a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffc000,0xeea8000)]
def cert140xSteps : List (Nat × Nat × Nat) := []
def cert140xW : BT Decor := buildWiresBT 3 cert140xBase cert140xSteps
def cert140xAutoList : List (List (Nat × Nat)) := [[]]
def cert140xAutos : BT (List (Nat × Nat)) := btOfList 1 cert140xAutoList
lemma cert140xPairs : goodPairs cert140xG cert140xPos cert140xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert140xBaseOk : ∀ x ∈ cert140xBase, faithful cert140xPos cert140xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert140xWOk : btAll (fun x => faithful cert140xPos cert140xNeg x ∧ x.1 < 2^256) cert140xW := buildWiresBT_faithful cert140xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert140xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert140xG = cert140xG) cert140xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert140xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 4,4),some (subcubeFast 64 2,4),some (subcubeFast 6 0,4)]
def cert140xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert140xSliceList
lemma cert140xSlice0 : Slice cert140xR cert140xG (subcubeFast 128 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert110xR) (qGoal := cert110xG) (by decide +kernel) cert110xBound
lemma cert140xSlice1 : Slice cert140xR cert140xG (subcubeFast 64 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert101xR) (qGoal := cert101xG) (by decide +kernel) cert101xBound
lemma cert140xSlice2 : Slice cert140xR cert140xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert96xR) (qGoal := cert96xG) (by decide +kernel) cert96xBound
lemma cert140xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert140xR cert140xG p.1 p.2) cert140xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert140xR cert140xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert140xSlice0) (forall_cons (fun _ h => by cases h; exact cert140xSlice1) (forall_cons (fun _ h => by cases h; exact cert140xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert140xEmpty : BT (List (List Nat)) := BT.empty
lemma cert140xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert140xG (6 - 1) xs.toFinset) cert140xEmpty := trivial
def cert140xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert140xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert140xW cert140xR cert140xSlices cert140xBlock6_0Specs
def cert140xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert140xBlock6_0Ok : checkNodesBT cert140xW cert140xG cert140xMask cert140xBlock6_0Pools cert140xAutos cert140xEmpty 6 cert140xBlock6_0 = true := by decide +kernel
lemma cert140xBlock6_0Mem : ∀ ns ∈ cert140xBlock6_0, Impossible cert140xG 6 (nodeValsBT cert140xW ns).toFinset := checkNodesBT_mem (by decide) cert140xPairs cert140xWOk (buildPoolsBT_sound cert140xSlicesOk) cert140xAutosOk cert140xEmptyOk cert140xBlock6_0Ok
def cert140xNodes6 : List NodeSpec := cert140xBlock6_0
def cert140xBucket6 : BT (List (List Nat)) := buildBucketsBT cert140xW cert140xNodes6
lemma cert140xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert140xG 6 xs.toFinset) cert140xBucket6 := buildBucketsBT_of_mem cert140xBlock6_0Mem
lemma cert140xBound : Lower cert140xR cert140xG 7 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 2,128,132),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert140xBucket6Ok (by decide +kernel)
def cert117xR : List Nat := varsOf 223
def cert117xG : Nat := 0xfffffffcfffffffcfffff8f8fffff8f8ffecffecffecffecffa8a8a8ffa8a8a8
def cert117xPos : List Nat := [3,3,3,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5,7,11,11,13,13,19,19,21,21,24,24,25,25,26,26,28,28,30,30,66,66,66,66,66,66,67,69,69,70,70,72,72,72,73,73,74,76,76,82,85,85,86,86,88,131,131,132,132,132,132,133,134,134,139,139,140,142,142,144,144,145,145,146,146,148,152,194,194,196,196,200,201,201,208,209,209]
def cert117xNeg : List Nat := [1,2,6,9,10,17,18,65,129,130,1,4,6,9,17,65,68,129,6,9,10,9,12,17,18,17,20,8,16,9,17,10,18,12,20,14,22,2,10,18,64,68,130,65,65,68,6,68,8,64,80,9,65,10,12,68,18,81,84,22,84,80,129,130,4,12,20,128,129,6,130,137,138,12,14,138,16,128,17,129,18,130,20,136,130,192,68,192,192,137,193,192,81,193]
def cert117xMask : Nat := fullMask 94
def cert117xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3600c190c618380067ffffff,0x3600c0904218180062aae5a9),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x330de0d920cff9819c03ff,0x130d60892044f981141256),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc40e7f1ec0f01e0667fc00,0x4406271cc0e21e04451804),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7080f8020ff001ff8780000,0x2080f820069004aa8782018),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x380ff0003f00001fff800000,0x100550043f04009557804060),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff000003fffffe000000000,0x3de000003696bb0000018080),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fffffffc000000000000000,0x2fbaa9d8c000040000020300)]
def cert117xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(1,0,4),(1,0,5),(3,1,11),(1,0,6),(3,2,13),(1,1,2),(3,0,15),(1,1,3),(2,17,5),(1,1,4),(1,1,5),(1,1,6),(1,2,3),(1,2,4),(2,23,6),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(3,4,29),(1,4,5),(3,3,31),(1,4,6),(1,5,6)]
def cert117xW : BT Decor := buildWiresBT 6 cert117xBase cert117xSteps
def cert117xAutoList : List (List (Nat × Nat)) := [[]]
def cert117xAutos : BT (List (Nat × Nat)) := btOfList 1 cert117xAutoList
lemma cert117xPairs : goodPairs cert117xG cert117xPos cert117xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert117xBaseOk : ∀ x ∈ cert117xBase, faithful cert117xPos cert117xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert117xWOk : btAll (fun x => faithful cert117xPos cert117xNeg x ∧ x.1 < 2^256) cert117xW := buildWiresBT_faithful cert117xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert117xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert117xG = cert117xG) cert117xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert117xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 144 0,5),some (subcubeFast 132 0,5),some (subcubeFast 128 4,5),some (subcubeFast 128 16,5),some (subcubeFast 72 0,5),some (subcubeFast 66 0,5),some (subcubeFast 64 2,5),some (subcubeFast 64 8,5),some (subcubeFast 24 0,5),some (subcubeFast 16 8,5),some (subcubeFast 16 128,5),some (subcubeFast 8 16,5),some (subcubeFast 8 64,5),some (subcubeFast 5 0,5),some (subcubeFast 4 1,5),some (subcubeFast 4 128,5),some (subcubeFast 3 0,5),some (subcubeFast 2 1,5),some (subcubeFast 2 64,5),some (subcubeFast 1 2,5),some (subcubeFast 1 4,5),some (subcubeFast 128 0,7),some (subcubeFast 64 0,7),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7),some (subcubeFast 2 0,7),some (subcubeFast 1 0,7)]
def cert117xSlices : BT (Option (Nat × Nat)) := btOfList 5 cert117xSliceList
lemma cert117xSlice0 : Slice cert117xR cert117xG (subcubeFast 144 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert118xR) (qGoal := cert118xG) (by decide +kernel) cert118xBound
lemma cert117xSlice1 : Slice cert117xR cert117xG (subcubeFast 132 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert119xR) (qGoal := cert119xG) (by decide +kernel) cert119xBound
lemma cert117xSlice2 : Slice cert117xR cert117xG (subcubeFast 128 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert120xR) (qGoal := cert120xG) (by decide +kernel) cert120xBound
lemma cert117xSlice3 : Slice cert117xR cert117xG (subcubeFast 128 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert121xR) (qGoal := cert121xG) (by decide +kernel) cert121xBound
lemma cert117xSlice4 : Slice cert117xR cert117xG (subcubeFast 72 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert122xR) (qGoal := cert122xG) (by decide +kernel) cert122xBound
lemma cert117xSlice5 : Slice cert117xR cert117xG (subcubeFast 66 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert87xR) (qGoal := cert87xG) (by decide +kernel) cert87xBound
lemma cert117xSlice6 : Slice cert117xR cert117xG (subcubeFast 64 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert123xR) (qGoal := cert123xG) (by decide +kernel) cert123xBound
lemma cert117xSlice7 : Slice cert117xR cert117xG (subcubeFast 64 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert124xR) (qGoal := cert124xG) (by decide +kernel) cert124xBound
lemma cert117xSlice8 : Slice cert117xR cert117xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert125xR) (qGoal := cert125xG) (by decide +kernel) cert125xBound
lemma cert117xSlice9 : Slice cert117xR cert117xG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert126xR) (qGoal := cert126xG) (by decide +kernel) cert126xBound
lemma cert117xSlice10 : Slice cert117xR cert117xG (subcubeFast 16 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert127xR) (qGoal := cert127xG) (by decide +kernel) cert127xBound
lemma cert117xSlice11 : Slice cert117xR cert117xG (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert128xR) (qGoal := cert128xG) (by decide +kernel) cert128xBound
lemma cert117xSlice12 : Slice cert117xR cert117xG (subcubeFast 8 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert129xR) (qGoal := cert129xG) (by decide +kernel) cert129xBound
lemma cert117xSlice13 : Slice cert117xR cert117xG (subcubeFast 5 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert130xR) (qGoal := cert130xG) (by decide +kernel) cert130xBound
lemma cert117xSlice14 : Slice cert117xR cert117xG (subcubeFast 4 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert131xR) (qGoal := cert131xG) (by decide +kernel) cert131xBound
lemma cert117xSlice15 : Slice cert117xR cert117xG (subcubeFast 4 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert132xR) (qGoal := cert132xG) (by decide +kernel) cert132xBound
lemma cert117xSlice16 : Slice cert117xR cert117xG (subcubeFast 3 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert133xR) (qGoal := cert133xG) (by decide +kernel) cert133xBound
lemma cert117xSlice17 : Slice cert117xR cert117xG (subcubeFast 2 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert134xR) (qGoal := cert134xG) (by decide +kernel) cert134xBound
lemma cert117xSlice18 : Slice cert117xR cert117xG (subcubeFast 2 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert91xR) (qGoal := cert91xG) (by decide +kernel) cert91xBound
lemma cert117xSlice19 : Slice cert117xR cert117xG (subcubeFast 1 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert135xR) (qGoal := cert135xG) (by decide +kernel) cert135xBound
lemma cert117xSlice20 : Slice cert117xR cert117xG (subcubeFast 1 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert136xR) (qGoal := cert136xG) (by decide +kernel) cert136xBound
lemma cert117xSlice21 : Slice cert117xR cert117xG (subcubeFast 128 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert107xR) (qGoal := cert107xG) (by decide +kernel) cert107xBound
lemma cert117xSlice22 : Slice cert117xR cert117xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert113xR) (qGoal := cert113xG) (by decide +kernel) cert113xBound
lemma cert117xSlice23 : Slice cert117xR cert117xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert137xR) (qGoal := cert137xG) (by decide +kernel) cert137xBound
lemma cert117xSlice24 : Slice cert117xR cert117xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert138xR) (qGoal := cert138xG) (by decide +kernel) cert138xBound
lemma cert117xSlice25 : Slice cert117xR cert117xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert139xR) (qGoal := cert139xG) (by decide +kernel) cert139xBound
lemma cert117xSlice26 : Slice cert117xR cert117xG (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert100xR) (qGoal := cert100xG) (by decide +kernel) cert100xBound
lemma cert117xSlice27 : Slice cert117xR cert117xG (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert140xR) (qGoal := cert140xG) (by decide +kernel) cert140xBound
lemma cert117xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert117xR cert117xG p.1 p.2) cert117xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert117xR cert117xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert117xSlice0) (forall_cons (fun _ h => by cases h; exact cert117xSlice1) (forall_cons (fun _ h => by cases h; exact cert117xSlice2) (forall_cons (fun _ h => by cases h; exact cert117xSlice3) (forall_cons (fun _ h => by cases h; exact cert117xSlice4) (forall_cons (fun _ h => by cases h; exact cert117xSlice5) (forall_cons (fun _ h => by cases h; exact cert117xSlice6) (forall_cons (fun _ h => by cases h; exact cert117xSlice7) (forall_cons (fun _ h => by cases h; exact cert117xSlice8) (forall_cons (fun _ h => by cases h; exact cert117xSlice9) (forall_cons (fun _ h => by cases h; exact cert117xSlice10) (forall_cons (fun _ h => by cases h; exact cert117xSlice11) (forall_cons (fun _ h => by cases h; exact cert117xSlice12) (forall_cons (fun _ h => by cases h; exact cert117xSlice13) (forall_cons (fun _ h => by cases h; exact cert117xSlice14) (forall_cons (fun _ h => by cases h; exact cert117xSlice15) (forall_cons (fun _ h => by cases h; exact cert117xSlice16) (forall_cons (fun _ h => by cases h; exact cert117xSlice17) (forall_cons (fun _ h => by cases h; exact cert117xSlice18) (forall_cons (fun _ h => by cases h; exact cert117xSlice19) (forall_cons (fun _ h => by cases h; exact cert117xSlice20) (forall_cons (fun _ h => by cases h; exact cert117xSlice21) (forall_cons (fun _ h => by cases h; exact cert117xSlice22) (forall_cons (fun _ h => by cases h; exact cert117xSlice23) (forall_cons (fun _ h => by cases h; exact cert117xSlice24) (forall_cons (fun _ h => by cases h; exact cert117xSlice25) (forall_cons (fun _ h => by cases h; exact cert117xSlice26) (forall_cons (fun _ h => by cases h; exact cert117xSlice27) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))
def cert117xEmpty : BT (List (List Nat)) := BT.empty
lemma cert117xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert117xG (7 - 1) xs.toFinset) cert117xEmpty := trivial
def cert117xBlock7_0Specs : List PoolSpec := []
def cert117xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert117xW cert117xR cert117xSlices cert117xBlock7_0Specs
def cert117xBlock7_0 : List NodeSpec := [([24,0,1,2,3,4,5],[],[]),([18,0,1,2,3,4,6],[],[]),([30,0,1,2,3,5,6],[],[])]
lemma cert117xBlock7_0Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock7_0Pools cert117xAutos cert117xEmpty 7 cert117xBlock7_0 = true := by decide +kernel
lemma cert117xBlock7_0Mem : ∀ ns ∈ cert117xBlock7_0, Impossible cert117xG 7 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xEmptyOk cert117xBlock7_0Ok
def cert117xBlock7_1Specs : List PoolSpec := []
def cert117xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert117xW cert117xR cert117xSlices cert117xBlock7_1Specs
def cert117xBlock7_1 : List NodeSpec := [([32,0,1,2,4,5,6],[],[]),([14,0,1,3,4,5,6],[],[]),([12,0,2,3,4,5,6],[],[])]
lemma cert117xBlock7_1Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock7_1Pools cert117xAutos cert117xEmpty 7 cert117xBlock7_1 = true := by decide +kernel
lemma cert117xBlock7_1Mem : ∀ ns ∈ cert117xBlock7_1, Impossible cert117xG 7 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xEmptyOk cert117xBlock7_1Ok
def cert117xBlock7_2Specs : List PoolSpec := []
def cert117xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert117xW cert117xR cert117xSlices cert117xBlock7_2Specs
def cert117xBlock7_2 : List NodeSpec := [([16,1,2,3,4,5,6],[],[])]
lemma cert117xBlock7_2Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock7_2Pools cert117xAutos cert117xEmpty 7 cert117xBlock7_2 = true := by decide +kernel
lemma cert117xBlock7_2Mem : ∀ ns ∈ cert117xBlock7_2, Impossible cert117xG 7 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xEmptyOk cert117xBlock7_2Ok
def cert117xNodes7 : List NodeSpec := cert117xBlock7_0 ++ cert117xBlock7_1 ++ cert117xBlock7_2
def cert117xBucket7 : BT (List (List Nat)) := buildBucketsBT cert117xW cert117xNodes7
lemma cert117xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert117xG 7 xs.toFinset) cert117xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append cert117xBlock7_0Mem cert117xBlock7_1Mem) cert117xBlock7_2Mem)
def cert117xBlock8_0Specs : List PoolSpec := [(6,[]),(16,[]),(2,[]),(13,[]),(9,[]),(11,[]),(26,[]),(27,[]),(25,[]),(19,[])]
def cert117xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert117xW cert117xR cert117xSlices cert117xBlock8_0Specs
def cert117xBlock8_0 : List NodeSpec := [([0,1,7,2,3,4,5,6],[0,1],[]),([0,1,2,8,3,4,5,6],[2,3],[]),([0,1,2,15,3,4,5,6],[0,2,4,5,6,7,8,9],[0])]
lemma cert117xBlock8_0Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock8_0Pools cert117xAutos cert117xBucket7 8 cert117xBlock8_0 = true := by decide +kernel
lemma cert117xBlock8_0Mem : ∀ ns ∈ cert117xBlock8_0, Impossible cert117xG 8 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xBucket7Ok cert117xBlock8_0Ok
def cert117xBlock8_1Specs : List PoolSpec := [(6,[]),(2,[]),(7,[]),(14,[]),(9,[]),(17,[]),(10,[]),(22,[]),(26,[]),(19,[]),(15,[]),(24,[]),(5,[]),(20,[])]
def cert117xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert117xW cert117xR cert117xSlices cert117xBlock8_1Specs
def cert117xBlock8_1 : List NodeSpec := [([0,1,2,3,9,4,5,6],[1,2,3,4,5,6],[]),([0,1,2,3,17,4,5,6],[0,1,4,7,8,9,10,11],[0]),([0,1,2,3,22,4,5,6],[0,1,2,4,12,13],[])]
lemma cert117xBlock8_1Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock8_1Pools cert117xAutos cert117xBucket7 8 cert117xBlock8_1 = true := by decide +kernel
lemma cert117xBlock8_1Mem : ∀ ns ∈ cert117xBlock8_1, Impossible cert117xG 8 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xBucket7Ok cert117xBlock8_1Ok
def cert117xBlock8_2Specs : List PoolSpec := [(6,[]),(2,[]),(13,[]),(14,[]),(17,[]),(3,[]),(11,[]),(12,[]),(21,[]),(25,[]),(19,[]),(5,[]),(20,[]),(23,[])]
def cert117xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert117xW cert117xR cert117xSlices cert117xBlock8_2Specs
def cert117xBlock8_2 : List NodeSpec := [([0,1,2,3,4,10,5,6],[0,3,4,5,6,7],[]),([0,1,2,3,4,19,5,6],[0,1,2,5,6,10],[]),([0,1,2,3,4,23,5,6],[0,1,6,7,8,9,11,12,13],[0])]
lemma cert117xBlock8_2Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock8_2Pools cert117xAutos cert117xBucket7 8 cert117xBlock8_2 = true := by decide +kernel
lemma cert117xBlock8_2Mem : ∀ ns ∈ cert117xBlock8_2, Impossible cert117xG 8 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xBucket7Ok cert117xBlock8_2Ok
def cert117xBlock8_3Specs : List PoolSpec := [(14,[]),(17,[]),(10,[]),(3,[]),(12,[]),(22,[]),(26,[]),(27,[]),(5,[]),(8,[])]
def cert117xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert117xW cert117xR cert117xSlices cert117xBlock8_3Specs
def cert117xBlock8_3 : List NodeSpec := [([0,1,2,3,4,27,5,6],[3,9],[]),([0,1,2,3,4,5,11,6],[0,1,2,3,4,5,6,7],[0]),([0,1,2,3,4,5,20,6],[4,8],[])]
lemma cert117xBlock8_3Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock8_3Pools cert117xAutos cert117xBucket7 8 cert117xBlock8_3 = true := by decide +kernel
lemma cert117xBlock8_3Mem : ∀ ns ∈ cert117xBlock8_3, Impossible cert117xG 8 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xBucket7Ok cert117xBlock8_3Ok
def cert117xBlock8_4Specs : List PoolSpec := [(2,[]),(13,[]),(14,[]),(9,[]),(3,[]),(12,[]),(22,[]),(24,[]),(20,[]),(23,[]),(18,[]),(4,[])]
def cert117xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert117xW cert117xR cert117xSlices cert117xBlock8_4Specs
def cert117xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,25,6],[0,3,4,5,8,10],[]),([0,1,2,3,4,5,28,6],[3,11],[]),([0,1,2,3,4,5,31,6],[0,1,2,4,5,6,7,9,10],[0])]
lemma cert117xBlock8_4Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock8_4Pools cert117xAutos cert117xBucket7 8 cert117xBlock8_4 = true := by decide +kernel
lemma cert117xBlock8_4Mem : ∀ ns ∈ cert117xBlock8_4, Impossible cert117xG 8 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xBucket7Ok cert117xBlock8_4Ok
def cert117xBlock8_5Specs : List PoolSpec := [(6,[]),(7,[]),(14,[]),(17,[]),(10,[]),(11,[]),(12,[]),(27,[]),(21,[]),(25,[]),(19,[]),(15,[]),(1,[])]
def cert117xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert117xW cert117xR cert117xSlices cert117xBlock8_5Specs
def cert117xBlock8_5 : List NodeSpec := [([0,1,2,3,4,5,6,13],[1,2,3,4,6,7,8,9],[0]),([0,1,2,3,4,5,6,21],[0,1,4,5,10,11],[]),([0,1,2,3,4,5,6,26],[4,12],[])]
lemma cert117xBlock8_5Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock8_5Pools cert117xAutos cert117xBucket7 8 cert117xBlock8_5 = true := by decide +kernel
lemma cert117xBlock8_5Mem : ∀ ns ∈ cert117xBlock8_5, Impossible cert117xG 8 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xBucket7Ok cert117xBlock8_5Ok
def cert117xBlock8_6Specs : List PoolSpec := [(6,[]),(16,[]),(13,[]),(7,[]),(14,[]),(10,[]),(11,[]),(12,[]),(21,[]),(15,[]),(24,[]),(23,[]),(18,[]),(0,[])]
def cert117xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 4 cert117xW cert117xR cert117xSlices cert117xBlock8_6Specs
def cert117xBlock8_6 : List NodeSpec := [([0,1,2,3,4,5,6,29],[0,1,3,4,5,8,9,10,11],[0]),([0,1,2,3,4,5,6,33],[6,13],[]),([0,1,2,3,4,5,6,34],[2,4,5,7,9,12],[])]
lemma cert117xBlock8_6Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock8_6Pools cert117xAutos cert117xBucket7 8 cert117xBlock8_6 = true := by decide +kernel
lemma cert117xBlock8_6Mem : ∀ ns ∈ cert117xBlock8_6, Impossible cert117xG 8 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xBucket7Ok cert117xBlock8_6Ok
def cert117xNodes8 : List NodeSpec := cert117xBlock8_0 ++ cert117xBlock8_1 ++ cert117xBlock8_2 ++ cert117xBlock8_3 ++ cert117xBlock8_4 ++ cert117xBlock8_5 ++ cert117xBlock8_6
def cert117xBucket8 : BT (List (List Nat)) := buildBucketsBT cert117xW cert117xNodes8
lemma cert117xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert117xG 8 xs.toFinset) cert117xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert117xBlock8_0Mem cert117xBlock8_1Mem) cert117xBlock8_2Mem) cert117xBlock8_3Mem) cert117xBlock8_4Mem) cert117xBlock8_5Mem) cert117xBlock8_6Mem)
def cert117xBlock9_0Specs : List PoolSpec := [(22,[]),(26,[]),(27,[]),(21,[]),(25,[]),(24,[]),(23,[])]
def cert117xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert117xW cert117xR cert117xSlices cert117xBlock9_0Specs
def cert117xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[0])]
lemma cert117xBlock9_0Ok : checkNodesBT cert117xW cert117xG cert117xMask cert117xBlock9_0Pools cert117xAutos cert117xBucket8 9 cert117xBlock9_0 = true := by decide +kernel
lemma cert117xBlock9_0Mem : ∀ ns ∈ cert117xBlock9_0, Impossible cert117xG 9 (nodeValsBT cert117xW ns).toFinset := checkNodesBT_mem (by decide) cert117xPairs cert117xWOk (buildPoolsBT_sound cert117xSlicesOk) cert117xAutosOk cert117xBucket8Ok cert117xBlock9_0Ok
def cert117xNodes9 : List NodeSpec := cert117xBlock9_0
def cert117xBucket9 : BT (List (List Nat)) := buildBucketsBT cert117xW cert117xNodes9
lemma cert117xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert117xG 9 xs.toFinset) cert117xBucket9 := buildBucketsBT_of_mem cert117xBlock9_0Mem
lemma cert117xBound : Lower cert117xR cert117xG 10 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert117xBucket9Ok (by decide +kernel)
def cert142xR := varsOf 107
def cert142xG : Nat := 0xffffffffffccffcc8888888888888888ffffffffffccffcc8888888888888888
lemma cert142xBound : Lower cert142xR cert142xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,64,96)]) (by decide +kernel) cert108xBound
def cert143xR := varsOf 107
def cert143xG : Nat := 0xffffffffffccffccff88ff88ff88ff88ffffffffffccffccff88ff88ff88ff88
lemma cert143xBound : Lower cert143xR cert143xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert112xBound
def cert144xR := varsOf 186
def cert144xG : Nat := 0xffffffffffffccccffffffffffffccccffccccccffccccccffccccccffcccccc
lemma cert144xBound : Lower cert144xR cert144xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert95xBound
def cert145xR := varsOf 185
def cert145xG : Nat := 0xffffffffffffaaaaffffffffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaa
lemma cert145xBound : Lower cert145xR cert145xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert95xBound
def cert146xR := varsOf 227
def cert146xG : Nat := 0xffffffffccccccccffffffff88888888ffffffffcccccccc8888888888888888
lemma cert146xBound : Lower cert146xR cert146xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,32,160)]) (by decide +kernel) cert112xBound
def cert147xR := varsOf 107
def cert147xG : Nat := 0xffffffffffccffccffffffff88888888ffffffffffccffccffffffff88888888
lemma cert147xBound : Lower cert147xR cert147xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert108xBound
def cert148xR := varsOf 227
def cert148xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffcccccccc8888888888888888
lemma cert148xBound : Lower cert148xR cert148xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert112xBound
def cert149xR : List Nat := varsOf 235
def cert149xG : Nat := 0xffffffffffccffccffffffff88888888ffffffffffccffcc8888888888888888
def cert149xPos : List Nat := [3,3,11,11,35,35,66,66,72,72,73,73,96,96,97,131,131,160,161,162,162,168,168,200,200]
def cert149xNeg : List Nat := [1,2,9,10,33,34,2,64,8,64,9,65,32,64,65,129,130,32,33,34,130,40,136,136,192]
def cert149xMask : Nat := fullMask 25
def cert149xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x5cc3f,0x4cc15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1980ff,0x19006a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1e00f0c,0xe0050c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e7030,0x2e1030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1807fc0,0x1006a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1ff8000,0x1d18000)]
def cert149xSteps : List (Nat × Nat × Nat) := [(3,2,4)]
def cert149xW : BT Decor := buildWiresBT 3 cert149xBase cert149xSteps
def cert149xAutoList : List (List (Nat × Nat)) := [[]]
def cert149xAutos : BT (List (Nat × Nat)) := btOfList 1 cert149xAutoList
lemma cert149xPairs : goodPairs cert149xG cert149xPos cert149xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert149xBaseOk : ∀ x ∈ cert149xBase, faithful cert149xPos cert149xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert149xWOk : btAll (fun x => faithful cert149xPos cert149xNeg x ∧ x.1 < 2^256) cert149xW := buildWiresBT_faithful cert149xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert149xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert149xG = cert149xG) cert149xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert149xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 136 0,4),some (subcubeFast 32 128,4),some (subcubeFast 3 0,4),some (subcubeFast 2 1,4)]
def cert149xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert149xSliceList
lemma cert149xSlice0 : Slice cert149xR cert149xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert108xR) (qGoal := cert108xG) (by decide +kernel) cert108xBound
lemma cert149xSlice1 : Slice cert149xR cert149xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert112xR) (qGoal := cert112xG) (by decide +kernel) cert112xBound
lemma cert149xSlice2 : Slice cert149xR cert149xG (subcubeFast 32 128) 4 := slice_fast_direct (zDead := 0) (qRoots := cert108xR) (qGoal := cert108xG) (by decide +kernel) cert108xBound
lemma cert149xSlice3 : Slice cert149xR cert149xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert97xR) (qGoal := cert97xG) (by decide +kernel) cert97xBound
lemma cert149xSlice4 : Slice cert149xR cert149xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert97xR) (qGoal := cert97xG) (by decide +kernel) cert97xBound
lemma cert149xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert149xR cert149xG p.1 p.2) cert149xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert149xR cert149xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert149xSlice0) (forall_cons (fun _ h => by cases h; exact cert149xSlice1) (forall_cons (fun _ h => by cases h; exact cert149xSlice2) (forall_cons (fun _ h => by cases h; exact cert149xSlice3) (forall_cons (fun _ h => by cases h; exact cert149xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert149xEmpty : BT (List (List Nat)) := BT.empty
lemma cert149xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert149xG (5 - 1) xs.toFinset) cert149xEmpty := trivial
def cert149xBlock5_0Specs : List PoolSpec := []
def cert149xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert149xW cert149xR cert149xSlices cert149xBlock5_0Specs
def cert149xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert149xBlock5_0Ok : checkNodesBT cert149xW cert149xG cert149xMask cert149xBlock5_0Pools cert149xAutos cert149xEmpty 5 cert149xBlock5_0 = true := by decide +kernel
lemma cert149xBlock5_0Mem : ∀ ns ∈ cert149xBlock5_0, Impossible cert149xG 5 (nodeValsBT cert149xW ns).toFinset := checkNodesBT_mem (by decide) cert149xPairs cert149xWOk (buildPoolsBT_sound cert149xSlicesOk) cert149xAutosOk cert149xEmptyOk cert149xBlock5_0Ok
def cert149xNodes5 : List NodeSpec := cert149xBlock5_0
def cert149xBucket5 : BT (List (List Nat)) := buildBucketsBT cert149xW cert149xNodes5
lemma cert149xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert149xG 5 xs.toFinset) cert149xBucket5 := buildBucketsBT_of_mem cert149xBlock5_0Mem
def cert149xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert149xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert149xW cert149xR cert149xSlices cert149xBlock6_0Specs
def cert149xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert149xBlock6_0Ok : checkNodesBT cert149xW cert149xG cert149xMask cert149xBlock6_0Pools cert149xAutos cert149xBucket5 6 cert149xBlock6_0 = true := by decide +kernel
lemma cert149xBlock6_0Mem : ∀ ns ∈ cert149xBlock6_0, Impossible cert149xG 6 (nodeValsBT cert149xW ns).toFinset := checkNodesBT_mem (by decide) cert149xPairs cert149xWOk (buildPoolsBT_sound cert149xSlicesOk) cert149xAutosOk cert149xBucket5Ok cert149xBlock6_0Ok
def cert149xNodes6 : List NodeSpec := cert149xBlock6_0
def cert149xBucket6 : BT (List (List Nat)) := buildBucketsBT cert149xW cert149xNodes6
lemma cert149xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert149xG 6 xs.toFinset) cert149xBucket6 := buildBucketsBT_of_mem cert149xBlock6_0Mem
lemma cert149xBound : Lower cert149xR cert149xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,64,72),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,32,160)]) (by decide +kernel) cert149xBucket6Ok (by decide +kernel)
def cert150xR : List Nat := varsOf 243
def cert150xG : Nat := 0xffffffffffffccccffffffffffff8888ffffffffcccccccc8888888888888888
def cert150xPos : List Nat := [3,3,19,19,35,35,66,66,82,96,97,97,112,131,131,144,144,145,145,146,146,160,162,194,208,208]
def cert150xNeg : List Nat := [1,2,17,18,33,34,2,64,18,64,33,65,80,129,130,16,128,17,129,18,130,32,130,130,80,192]
def cert150xMask : Nat := fullMask 26
def cert150xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x66c3f,0x62c15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xd861ff,0xd8416a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x31f910c,0x10a910c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x601e30,0x200430),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3801fc0,0x3001a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000,0x2d56000)]
def cert150xSteps : List (Nat × Nat × Nat) := []
def cert150xW : BT Decor := buildWiresBT 3 cert150xBase cert150xSteps
def cert150xAutoList : List (List (Nat × Nat)) := [[]]
def cert150xAutos : BT (List (Nat × Nat)) := btOfList 1 cert150xAutoList
lemma cert150xPairs : goodPairs cert150xG cert150xPos cert150xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert150xBaseOk : ∀ x ∈ cert150xBase, faithful cert150xPos cert150xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert150xWOk : btAll (fun x => faithful cert150xPos cert150xNeg x ∧ x.1 < 2^256) cert150xW := buildWiresBT_faithful cert150xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert150xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert150xG = cert150xG) cert150xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert150xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 16,4),some (subcubeFast 17 0,4),some (subcubeFast 2 1,4)]
def cert150xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert150xSliceList
lemma cert150xSlice0 : Slice cert150xR cert150xG (subcubeFast 128 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert112xR) (qGoal := cert112xG) (by decide +kernel) cert112xBound
lemma cert150xSlice1 : Slice cert150xR cert150xG (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert116xR) (qGoal := cert116xG) (by decide +kernel) cert116xBound
lemma cert150xSlice2 : Slice cert150xR cert150xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert98xR) (qGoal := cert98xG) (by decide +kernel) cert98xBound
lemma cert150xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert150xR cert150xG p.1 p.2) cert150xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert150xR cert150xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert150xSlice0) (forall_cons (fun _ h => by cases h; exact cert150xSlice1) (forall_cons (fun _ h => by cases h; exact cert150xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert150xEmpty : BT (List (List Nat)) := BT.empty
lemma cert150xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert150xG (6 - 1) xs.toFinset) cert150xEmpty := trivial
def cert150xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert150xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert150xW cert150xR cert150xSlices cert150xBlock6_0Specs
def cert150xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert150xBlock6_0Ok : checkNodesBT cert150xW cert150xG cert150xMask cert150xBlock6_0Pools cert150xAutos cert150xEmpty 6 cert150xBlock6_0 = true := by decide +kernel
lemma cert150xBlock6_0Mem : ∀ ns ∈ cert150xBlock6_0, Impossible cert150xG 6 (nodeValsBT cert150xW ns).toFinset := checkNodesBT_mem (by decide) cert150xPairs cert150xWOk (buildPoolsBT_sound cert150xSlicesOk) cert150xAutosOk cert150xEmptyOk cert150xBlock6_0Ok
def cert150xNodes6 : List NodeSpec := cert150xBlock6_0
def cert150xBucket6 : BT (List (List Nat)) := buildBucketsBT cert150xW cert150xNodes6
lemma cert150xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert150xG 6 xs.toFinset) cert150xBucket6 := buildBucketsBT_of_mem cert150xBlock6_0Mem
lemma cert150xBound : Lower cert150xR cert150xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,128,144),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,16,144)]) (by decide +kernel) cert150xBucket6Ok (by decide +kernel)
def cert141xR : List Nat := varsOf 251
def cert141xG : Nat := 0xffffffffffffffccffffffffffff8888ffffffffffccffccff888888ff888888
def cert141xPos : List Nat := [3,3,11,11,19,19,24,24,24,24,24,25,25,26,26,35,35,56,56,57,57,58,58,66,66,66,66,66,66,72,72,72,72,72,73,73,74,82,82,88,96,96,96,96,97,97,98,104,112,112,113,113,131,131,144,144,144,145,146,146,152,160,162,168,168,169,169,170,170,176,194,194,200,200,201,201,208,208,209,209,224]
def cert141xNeg : List Nat := [1,2,9,10,17,18,8,16,40,48,136,9,17,10,18,33,34,40,48,41,49,42,50,2,10,18,34,64,130,0,8,64,80,192,9,65,10,2,18,80,0,32,64,80,33,65,34,40,48,80,49,81,129,130,16,48,128,17,18,130,136,32,130,40,136,41,137,42,138,48,2,130,136,192,137,193,80,192,81,193,192]
def cert141xMask : Nat := fullMask 81
def cert141xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcc06023c300c0019983f,0xcc06021c300c00189815),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xd84c3040701fe1e03f,0xd84c20407017e1602a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xf1f9000809fe07e7fcc,0x51f90008014412a2d4c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf0201fcf00e0007e7ff0,0x502006cf08c1025452b0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1003fe00fff00007f8000,0x2aa085d200047f8300),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1ffc0000fffffff800000,0x1fa00000a2c8b88000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1fffffff0000000000000,0x1af955930000210000400)]
def cert141xSteps : List (Nat × Nat × Nat) := [(1,2,3),(1,2,4),(1,2,5),(1,4,5),(1,8,5),(2,8,5),(3,4,9),(3,2,5),(1,14,4),(1,2,6),(3,3,16),(3,5,16),(1,3,4),(3,4,5),(0,19,6),(2,19,5),(2,19,6),(1,3,5),(3,2,24),(3,4,24),(3,3,5),(1,27,4),(1,27,6),(1,3,6),(3,2,10),(1,20,2),(1,4,6),(1,5,6),(3,2,34),(3,4,34),(2,5,6),(1,37,2),(1,37,3)]
def cert141xW : BT Decor := buildWiresBT 6 cert141xBase cert141xSteps
def cert141xAutoList : List (List (Nat × Nat)) := [[]]
def cert141xAutos : BT (List (Nat × Nat)) := btOfList 1 cert141xAutoList
lemma cert141xPairs : goodPairs cert141xG cert141xPos cert141xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert141xBaseOk : ∀ x ∈ cert141xBase, faithful cert141xPos cert141xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert141xWOk : btAll (fun x => faithful cert141xPos cert141xNeg x ∧ x.1 < 2^256) cert141xW := buildWiresBT_faithful cert141xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert141xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert141xG = cert141xG) cert141xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert141xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,5),some (subcubeFast 144 0,5),some (subcubeFast 128 16,5),some (subcubeFast 64 1,5),some (subcubeFast 64 2,5),some (subcubeFast 32 128,5),some (subcubeFast 24 0,5),some (subcubeFast 16 128,5),some (subcubeFast 8 16,5),some (subcubeFast 3 0,7),some (subcubeFast 2 1,7),some (subcubeFast 128 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7)]
def cert141xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert141xSliceList
lemma cert141xSlice0 : Slice cert141xR cert141xG (subcubeFast 160 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert119xR) (qGoal := cert119xG) (by decide +kernel) cert119xBound
lemma cert141xSlice1 : Slice cert141xR cert141xG (subcubeFast 144 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert142xR) (qGoal := cert142xG) (by decide +kernel) cert142xBound
lemma cert141xSlice2 : Slice cert141xR cert141xG (subcubeFast 128 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert143xR) (qGoal := cert143xG) (by decide +kernel) cert143xBound
lemma cert141xSlice3 : Slice cert141xR cert141xG (subcubeFast 64 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert144xR) (qGoal := cert144xG) (by decide +kernel) cert144xBound
lemma cert141xSlice4 : Slice cert141xR cert141xG (subcubeFast 64 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert145xR) (qGoal := cert145xG) (by decide +kernel) cert145xBound
lemma cert141xSlice5 : Slice cert141xR cert141xG (subcubeFast 32 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert132xR) (qGoal := cert132xG) (by decide +kernel) cert132xBound
lemma cert141xSlice6 : Slice cert141xR cert141xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert146xR) (qGoal := cert146xG) (by decide +kernel) cert146xBound
lemma cert141xSlice7 : Slice cert141xR cert141xG (subcubeFast 16 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert147xR) (qGoal := cert147xG) (by decide +kernel) cert147xBound
lemma cert141xSlice8 : Slice cert141xR cert141xG (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert148xR) (qGoal := cert148xG) (by decide +kernel) cert148xBound
lemma cert141xSlice9 : Slice cert141xR cert141xG (subcubeFast 3 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert94xR) (qGoal := cert94xG) (by decide +kernel) cert94xBound
lemma cert141xSlice10 : Slice cert141xR cert141xG (subcubeFast 2 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert94xR) (qGoal := cert94xG) (by decide +kernel) cert94xBound
lemma cert141xSlice11 : Slice cert141xR cert141xG (subcubeFast 128 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert111xR) (qGoal := cert111xG) (by decide +kernel) cert111xBound
lemma cert141xSlice12 : Slice cert141xR cert141xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert139xR) (qGoal := cert139xG) (by decide +kernel) cert139xBound
lemma cert141xSlice13 : Slice cert141xR cert141xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert149xR) (qGoal := cert149xG) (by decide +kernel) cert149xBound
lemma cert141xSlice14 : Slice cert141xR cert141xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert150xR) (qGoal := cert150xG) (by decide +kernel) cert150xBound
lemma cert141xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert141xR cert141xG p.1 p.2) cert141xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert141xR cert141xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert141xSlice0) (forall_cons (fun _ h => by cases h; exact cert141xSlice1) (forall_cons (fun _ h => by cases h; exact cert141xSlice2) (forall_cons (fun _ h => by cases h; exact cert141xSlice3) (forall_cons (fun _ h => by cases h; exact cert141xSlice4) (forall_cons (fun _ h => by cases h; exact cert141xSlice5) (forall_cons (fun _ h => by cases h; exact cert141xSlice6) (forall_cons (fun _ h => by cases h; exact cert141xSlice7) (forall_cons (fun _ h => by cases h; exact cert141xSlice8) (forall_cons (fun _ h => by cases h; exact cert141xSlice9) (forall_cons (fun _ h => by cases h; exact cert141xSlice10) (forall_cons (fun _ h => by cases h; exact cert141xSlice11) (forall_cons (fun _ h => by cases h; exact cert141xSlice12) (forall_cons (fun _ h => by cases h; exact cert141xSlice13) (forall_cons (fun _ h => by cases h; exact cert141xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert141xEmpty : BT (List (List Nat)) := BT.empty
lemma cert141xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert141xG (6 - 1) xs.toFinset) cert141xEmpty := trivial
def cert141xBlock6_0Specs : List PoolSpec := []
def cert141xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert141xW cert141xR cert141xSlices cert141xBlock6_0Specs
def cert141xBlock6_0 : List NodeSpec := [([20,0,1,2,3,21,5],[],[])]
lemma cert141xBlock6_0Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock6_0Pools cert141xAutos cert141xEmpty 6 cert141xBlock6_0 = true := by decide +kernel
lemma cert141xBlock6_0Mem : ∀ ns ∈ cert141xBlock6_0, Impossible cert141xG 6 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xEmptyOk cert141xBlock6_0Ok
def cert141xNodes6 : List NodeSpec := cert141xBlock6_0
def cert141xBucket6 : BT (List (List Nat)) := buildBucketsBT cert141xW cert141xNodes6
lemma cert141xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert141xG 6 xs.toFinset) cert141xBucket6 := buildBucketsBT_of_mem cert141xBlock6_0Mem
def cert141xBlock7_0Specs : List PoolSpec := [(10,[(1,2,4),(2,8,5)]),(1,[]),(9,[(1,3,4),(2,19,6)]),(10,[(1,3,4),(2,19,6)])]
def cert141xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert141xW cert141xR cert141xSlices cert141xBlock7_0Specs
def cert141xBlock7_0 : List NodeSpec := [([23,0,1,2,3,4,5],[2,3],[]),([12,0,1,2,3,4,5,6],[0],[]),([22,0,1,2,3,4,5,6],[1],[])]
lemma cert141xBlock7_0Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock7_0Pools cert141xAutos cert141xBucket6 7 cert141xBlock7_0 = true := by decide +kernel
lemma cert141xBlock7_0Mem : ∀ ns ∈ cert141xBlock7_0, Impossible cert141xG 7 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket6Ok cert141xBlock7_0Ok
def cert141xBlock7_1Specs : List PoolSpec := [(0,[]),(1,[])]
def cert141xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert141xW cert141xR cert141xSlices cert141xBlock7_1Specs
def cert141xBlock7_1 : List NodeSpec := [([18,0,1,2,3,4,5,6],[0],[]),([20,0,1,2,3,19,5,6],[1],[0]),([13,0,1,2,3,4,5,6],[],[])]
lemma cert141xBlock7_1Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock7_1Pools cert141xAutos cert141xBucket6 7 cert141xBlock7_1 = true := by decide +kernel
lemma cert141xBlock7_1Mem : ∀ ns ∈ cert141xBlock7_1, Impossible cert141xG 7 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket6Ok cert141xBlock7_1Ok
def cert141xBlock7_2Specs : List PoolSpec := [(9,[(1,2,6),(3,3,16)]),(10,[(1,2,6),(3,3,16)]),(9,[(1,5,6),(3,4,34)]),(10,[(1,5,6),(3,4,34)])]
def cert141xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert141xW cert141xR cert141xSlices cert141xBlock7_2Specs
def cert141xBlock7_2 : List NodeSpec := [([26,0,1,2,3,4,5,6],[],[]),([36,0,1,2,3,5,6],[2,3],[]),([17,0,1,2,4,5,6],[0,1],[])]
lemma cert141xBlock7_2Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock7_2Pools cert141xAutos cert141xBucket6 7 cert141xBlock7_2 = true := by decide +kernel
lemma cert141xBlock7_2Mem : ∀ ns ∈ cert141xBlock7_2, Impossible cert141xG 7 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket6Ok cert141xBlock7_2Ok
def cert141xBlock7_3Specs : List PoolSpec := [(0,[]),(13,[(3,2,5)]),(9,[(1,3,5),(3,2,24)]),(10,[(1,3,5),(3,2,24)])]
def cert141xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert141xW cert141xR cert141xSlices cert141xBlock7_3Specs
def cert141xBlock7_3 : List NodeSpec := [([14,0,1,3,4,5,6,16],[0,1],[]),([25,0,1,3,4,5,6],[2,3],[]),([31,0,1,2,3,4,5,6],[],[])]
lemma cert141xBlock7_3Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock7_3Pools cert141xAutos cert141xBucket6 7 cert141xBlock7_3 = true := by decide +kernel
lemma cert141xBlock7_3Mem : ∀ ns ∈ cert141xBlock7_3, Impossible cert141xG 7 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket6Ok cert141xBlock7_3Ok
def cert141xBlock7_4Specs : List PoolSpec := []
def cert141xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert141xW cert141xR cert141xSlices cert141xBlock7_4Specs
def cert141xBlock7_4 : List NodeSpec := [([35,0,1,2,3,4,5,6],[],[]),([0,1,2,38,3,4,5,6],[],[]),([0,1,2,32,3,4,5,6],[],[])]
lemma cert141xBlock7_4Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock7_4Pools cert141xAutos cert141xBucket6 7 cert141xBlock7_4 = true := by decide +kernel
lemma cert141xBlock7_4Mem : ∀ ns ∈ cert141xBlock7_4, Impossible cert141xG 7 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket6Ok cert141xBlock7_4Ok
def cert141xBlock7_5Specs : List PoolSpec := []
def cert141xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert141xW cert141xR cert141xSlices cert141xBlock7_5Specs
def cert141xBlock7_5 : List NodeSpec := [([0,1,2,3,4,28,5,6],[],[]),([0,1,2,3,4,15,5,6],[],[]),([0,1,2,3,4,5,11,6],[],[])]
lemma cert141xBlock7_5Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock7_5Pools cert141xAutos cert141xBucket6 7 cert141xBlock7_5 = true := by decide +kernel
lemma cert141xBlock7_5Mem : ∀ ns ∈ cert141xBlock7_5, Impossible cert141xG 7 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket6Ok cert141xBlock7_5Ok
def cert141xBlock7_6Specs : List PoolSpec := [(6,[]),(4,[])]
def cert141xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert141xW cert141xR cert141xSlices cert141xBlock7_6Specs
def cert141xBlock7_6 : List NodeSpec := [([0,1,2,3,4,5,29],[1],[]),([0,1,2,3,8,5,10,6],[0],[]),([0,1,2,39,4,5,6],[1],[])]
lemma cert141xBlock7_6Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock7_6Pools cert141xAutos cert141xBucket6 7 cert141xBlock7_6 = true := by decide +kernel
lemma cert141xBlock7_6Mem : ∀ ns ∈ cert141xBlock7_6, Impossible cert141xG 7 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket6Ok cert141xBlock7_6Ok
def cert141xBlock7_7Specs : List PoolSpec := [(0,[])]
def cert141xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert141xW cert141xR cert141xSlices cert141xBlock7_7Specs
def cert141xBlock7_7 : List NodeSpec := [([0,1,3,4,8,5,9,6],[0],[])]
lemma cert141xBlock7_7Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock7_7Pools cert141xAutos cert141xBucket6 7 cert141xBlock7_7 = true := by decide +kernel
lemma cert141xBlock7_7Mem : ∀ ns ∈ cert141xBlock7_7, Impossible cert141xG 7 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket6Ok cert141xBlock7_7Ok
def cert141xNodes7 : List NodeSpec := cert141xBlock7_0 ++ cert141xBlock7_1 ++ cert141xBlock7_2 ++ cert141xBlock7_3 ++ cert141xBlock7_4 ++ cert141xBlock7_5 ++ cert141xBlock7_6 ++ cert141xBlock7_7
def cert141xBucket7 : BT (List (List Nat)) := buildBucketsBT cert141xW cert141xNodes7
lemma cert141xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert141xG 7 xs.toFinset) cert141xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert141xBlock7_0Mem cert141xBlock7_1Mem) cert141xBlock7_2Mem) cert141xBlock7_3Mem) cert141xBlock7_4Mem) cert141xBlock7_5Mem) cert141xBlock7_6Mem) cert141xBlock7_7Mem)
def cert141xBlock8_0Specs : List PoolSpec := [(2,[]),(6,[]),(0,[]),(12,[]),(8,[]),(1,[]),(5,[]),(7,[]),(4,[]),(10,[]),(11,[]),(13,[]),(9,[(3,3,5)]),(9,[(3,4,5)]),(11,[(3,4,5)]),(9,[(2,5,6)])]
def cert141xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert141xW cert141xR cert141xSlices cert141xBlock8_0Specs
def cert141xBlock8_0 : List NodeSpec := [([37,0,1,2,3,4,5,6],[1,6,7,8,9,11,15],[0]),([20,0,1,2,3,4,5,6],[3,4,5,6,8,9,13,14],[0]),([27,0,1,2,3,4,5,6],[0,2,4,8,9,10,12],[0])]
lemma cert141xBlock8_0Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock8_0Pools cert141xAutos cert141xBucket7 8 cert141xBlock8_0 = true := by decide +kernel
lemma cert141xBlock8_0Mem : ∀ ns ∈ cert141xBlock8_0, Impossible cert141xG 8 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket7Ok cert141xBlock8_0Ok
def cert141xBlock8_1Specs : List PoolSpec := [(2,[]),(6,[]),(9,[(1,2,3)]),(10,[(1,2,3)]),(0,[]),(9,[(1,2,4)]),(12,[]),(8,[]),(1,[]),(5,[]),(3,[]),(14,[]),(10,[(1,2,4)]),(11,[(1,2,4)]),(13,[(1,2,4)]),(7,[]),(13,[(3,2,5)]),(4,[]),(9,[(3,2,5)]),(10,[])]
def cert141xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 5 cert141xW cert141xR cert141xSlices cert141xBlock8_1Specs
def cert141xBlock8_1 : List NodeSpec := [([14,0,1,2,3,4,5,6],[4,7,11,15,16,17,18,19],[0]),([0,1,2,3,7,4,5,6],[0,1,2,3],[]),([0,1,2,3,4,8,5,6],[5,6,7,8,9,10,11,12,13,14],[0])]
lemma cert141xBlock8_1Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock8_1Pools cert141xAutos cert141xBucket7 8 cert141xBlock8_1 = true := by decide +kernel
lemma cert141xBlock8_1Mem : ∀ ns ∈ cert141xBlock8_1, Impossible cert141xG 8 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket7Ok cert141xBlock8_1Ok
def cert141xBlock8_2Specs : List PoolSpec := [(2,[]),(0,[]),(12,[]),(8,[]),(3,[]),(14,[]),(9,[(1,2,5)]),(7,[]),(10,[(1,2,5)]),(11,[]),(13,[]),(9,[(1,3,4)]),(10,[(1,3,4)]),(9,[(1,3,5)]),(10,[(1,3,5)])]
def cert141xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert141xW cert141xR cert141xSlices cert141xBlock8_2Specs
def cert141xBlock8_2 : List NodeSpec := [([0,1,2,3,4,19,5,6],[0,2,3,4,9,10,11,12],[0]),([0,1,2,3,4,5,9,6],[1,3,4,5,6,7,8],[0]),([0,1,2,3,4,5,24,6],[0,1,3,5,10,13,14],[0])]
lemma cert141xBlock8_2Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock8_2Pools cert141xAutos cert141xBucket7 8 cert141xBlock8_2 = true := by decide +kernel
lemma cert141xBlock8_2Mem : ∀ ns ∈ cert141xBlock8_2, Impossible cert141xG 8 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket7Ok cert141xBlock8_2Ok
def cert141xBlock8_3Specs : List PoolSpec := [(12,[]),(8,[]),(1,[]),(5,[]),(3,[]),(14,[]),(7,[]),(9,[(1,2,6)]),(11,[]),(13,[]),(10,[(1,2,6)]),(9,[(1,3,6)]),(10,[(1,3,6)]),(9,[(1,4,5)]),(10,[(1,4,5)])]
def cert141xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert141xW cert141xR cert141xSlices cert141xBlock8_3Specs
def cert141xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,10,6],[0,1,2,3,4,13,14],[0]),([0,1,2,3,4,5,6,16],[3,4,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,30],[2,3,11,12],[])]
lemma cert141xBlock8_3Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock8_3Pools cert141xAutos cert141xBucket7 8 cert141xBlock8_3 = true := by decide +kernel
lemma cert141xBlock8_3Mem : ∀ ns ∈ cert141xBlock8_3, Impossible cert141xG 8 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket7Ok cert141xBlock8_3Ok
def cert141xBlock8_4Specs : List PoolSpec := [(6,[]),(0,[]),(12,[]),(5,[]),(7,[]),(11,[]),(9,[(1,4,6)]),(10,[(1,4,6)]),(9,[(1,5,6)]),(10,[(1,5,6)])]
def cert141xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert141xW cert141xR cert141xSlices cert141xBlock8_4Specs
def cert141xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,33],[1,4,6,7],[]),([0,1,2,3,4,5,6,34],[0,2,3,4,5,8,9],[0])]
lemma cert141xBlock8_4Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock8_4Pools cert141xAutos cert141xBucket7 8 cert141xBlock8_4 = true := by decide +kernel
lemma cert141xBlock8_4Mem : ∀ ns ∈ cert141xBlock8_4, Impossible cert141xG 8 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket7Ok cert141xBlock8_4Ok
def cert141xNodes8 : List NodeSpec := cert141xBlock8_0 ++ cert141xBlock8_1 ++ cert141xBlock8_2 ++ cert141xBlock8_3 ++ cert141xBlock8_4
def cert141xBucket8 : BT (List (List Nat)) := buildBucketsBT cert141xW cert141xNodes8
lemma cert141xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert141xG 8 xs.toFinset) cert141xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert141xBlock8_0Mem cert141xBlock8_1Mem) cert141xBlock8_2Mem) cert141xBlock8_3Mem) cert141xBlock8_4Mem)
def cert141xBlock9_0Specs : List PoolSpec := [(12,[]),(14,[]),(10,[]),(11,[]),(13,[]),(9,[])]
def cert141xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert141xW cert141xR cert141xSlices cert141xBlock9_0Specs
def cert141xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert141xBlock9_0Ok : checkNodesBT cert141xW cert141xG cert141xMask cert141xBlock9_0Pools cert141xAutos cert141xBucket8 9 cert141xBlock9_0 = true := by decide +kernel
lemma cert141xBlock9_0Mem : ∀ ns ∈ cert141xBlock9_0, Impossible cert141xG 9 (nodeValsBT cert141xW ns).toFinset := checkNodesBT_mem (by decide) cert141xPairs cert141xWOk (buildPoolsBT_sound cert141xSlicesOk) cert141xAutosOk cert141xBucket8Ok cert141xBlock9_0Ok
def cert141xNodes9 : List NodeSpec := cert141xBlock9_0
def cert141xBucket9 : BT (List (List Nat)) := buildBucketsBT cert141xW cert141xNodes9
lemma cert141xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert141xG 9 xs.toFinset) cert141xBucket9 := buildBucketsBT_of_mem cert141xBlock9_0Mem
lemma cert141xBound : Lower cert141xR cert141xG 10 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,16,144)]) (by decide +kernel) cert141xBucket9Ok (by decide +kernel)
def cert151xR := varsOf 253
def cert151xG : Nat := 0xfffffffffffffffffffffffffffffafaffffffffffffffffffaaaaaaffaaaaaa
lemma cert151xBound : Lower cert151xR cert151xG 7 := lift_of (z := 97) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 5,128,160),(VAR 6,0,64)]) (by decide +kernel) cert101xBound
def cert152xR := varsOf 251
def cert152xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffeeffeeffaaaaaaffaaaaaa
lemma cert152xBound : Lower cert152xR cert152xG 7 := lift_of (z := 161) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 5,64,96),(VAR 7,0,128)]) (by decide +kernel) cert110xBound
def cert153xR := varsOf 247
def cert153xG : Nat := 0xfffffffffffffffffffffffffffff8f8ffffffffffffffffffffa8a8ffffa8a8
lemma cert153xBound : Lower cert153xR cert153xG 7 := lift_of (z := 112) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 5,128,160),(VAR 6,0,64)]) (by decide +kernel) cert114xBound
def cert154xR := varsOf 239
def cert154xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffecffecffa8ffa8ffa8ffa8
lemma cert154xBound : Lower cert154xR cert154xG 7 := lift_of (z := 168) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 5,64,96),(VAR 7,0,128)]) (by decide +kernel) cert109xBound
def cert155xR := varsOf 191
def cert155xG : Nat := 0xfffffffffffffffcfffffffffffffffcffffffffffecffecffffffffffecffec
lemma cert155xBound : Lower cert155xR cert155xG 7 := lift_of (z := 42) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 3,0,8),(VAR 5,0,32)]) (by decide +kernel) cert88xBound
def cert156xR := varsOf 127
def cert156xG : Nat := 0xfffffffffffffffcfffffffffffff8f8fffffffffffffffcfffffffffffff8f8
lemma cert156xBound : Lower cert156xR cert156xG 7 := lift_of (z := 52) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 4,0,16),(VAR 5,0,32)]) (by decide +kernel) cert108xBound
def cert106xR : List Nat := varsOf 255
def cert106xG : Nat := 0xfffffffffffffffcfffffffffffff8f8ffffffffffecffecffa8a8a8ffa8a8a8
def cert106xPos : List Nat := [3,3,5,5,11,11,13,19,19,21,24,24,24,25,25,26,26,28,28,35,35,37,56,56,58,60,66,66,66,66,69,69,70,70,72,72,72,72,72,73,73,74,76,76,82,85,86,88,88,88,96,96,97,97,100,100,104,104,112,112,112,113,131,131,132,132,132,132,134,134,139,139,140,140,140,142,144,144,144,145,145,146,146,148,152,152,152,160,160,162,162,168,169,176,194,194,194,196,196,200,200,201,201,208,208,209,209,224]
def cert106xNeg : List Nat := [1,2,1,4,9,10,9,17,18,17,0,8,16,9,17,10,18,12,20,33,34,33,40,48,50,44,2,10,18,64,65,68,6,68,0,8,64,136,192,9,65,10,12,68,18,84,22,8,16,80,64,80,33,65,36,68,40,64,48,64,80,49,129,130,4,12,20,128,6,130,137,138,4,12,136,14,80,128,192,17,129,18,130,20,8,16,136,32,136,34,130,136,41,48,2,130,192,68,192,136,192,137,193,80,192,81,193,192]
def cert106xMask : Nat := fullMask 108
def cert106xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x660100180c0e0302180c03863ff,0x6601001804060300180402862d5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1c60608f0c00052033d1981b3,0xc60608b0800052011d118122),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x600080f3f00c06c03c226024c,0x200080b1700c06c0382060008),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7818700fc003038ffc03c7fc70,0x2819500ec2010086a80a42a870),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x780207ff0003c03f00003c7ff80,0x280202a9004340b700011855380),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8003f8000003ffc000003f80000,0x328000002550000003f80000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfffc00000003ffffffffc000000,0xfd7000050001aae2952e0000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffffffffffc000000000000000,0xd7d8d4564e8c000006000000000)]
def cert106xSteps : List (Nat × Nat × Nat) := [(1,3,6),(0,8,7),(2,8,7),(1,8,7),(3,4,11),(3,5,11),(3,3,6),(1,14,7),(3,5,15),(1,3,7),(3,4,17),(3,6,7),(0,6,17),(3,6,17),(1,18,6),(3,5,22),(3,18,6),(1,6,7),(3,19,17),(3,3,7),(1,27,6),(3,27,25),(3,5,25),(1,4,6),(3,3,31),(2,6,7),(0,31,7),(2,31,7),(1,32,7),(3,5,36),(3,32,7),(3,4,7),(3,33,31),(1,31,7),(3,3,41),(3,5,41),(3,4,6),(1,44,7),(3,44,25),(1,4,7),(0,6,47),(3,6,47),(1,39,6),(3,5,50),(0,6,7),(1,3,52),(1,4,52),(3,3,25),(3,4,25),(1,30,3),(2,57,4),(2,30,3),(1,30,4),(3,3,60),(2,30,4),(1,33,3),(1,33,4),(3,3,64),(1,19,3),(2,66,4),(1,19,4)]
def cert106xW : BT Decor := buildWiresBT 7 cert106xBase cert106xSteps
def cert106xAutoList : List (List (Nat × Nat)) := [[]]
def cert106xAutos : BT (List (Nat × Nat)) := btOfList 1 cert106xAutoList
lemma cert106xPairs : goodPairs cert106xG cert106xPos cert106xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert106xBaseOk : ∀ x ∈ cert106xBase, faithful cert106xPos cert106xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert106xWOk : btAll (fun x => faithful cert106xPos cert106xNeg x ∧ x.1 < 2^256) cert106xW := buildWiresBT_faithful cert106xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert106xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert106xG = cert106xG) cert106xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert106xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 7 0,7),some (subcubeFast 6 1,7),some (subcubeFast 160 0,7),some (subcubeFast 132 0,7),some (subcubeFast 96 0,7),some (subcubeFast 66 0,7),some (subcubeFast 24 0,8),some (subcubeFast 32 0,10),some (subcubeFast 4 0,10),some (subcubeFast 2 0,10),some (subcubeFast 0 2,7),some (subcubeFast 0 4,7),some (subcubeFast 0 8,7),some (subcubeFast 0 16,7),some (subcubeFast 0 64,7),some (subcubeFast 0 128,7)]
def cert106xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert106xSliceList
lemma cert106xSlice0 : Slice cert106xR cert106xG (subcubeFast 7 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert94xR) (qGoal := cert94xG) (by decide +kernel) cert94xBound
lemma cert106xSlice1 : Slice cert106xR cert106xG (subcubeFast 6 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert94xR) (qGoal := cert94xG) (by decide +kernel) cert94xBound
lemma cert106xSlice2 : Slice cert106xR cert106xG (subcubeFast 160 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert107xR) (qGoal := cert107xG) (by decide +kernel) cert107xBound
lemma cert106xSlice3 : Slice cert106xR cert106xG (subcubeFast 132 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert111xR) (qGoal := cert111xG) (by decide +kernel) cert111xBound
lemma cert106xSlice4 : Slice cert106xR cert106xG (subcubeFast 96 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert113xR) (qGoal := cert113xG) (by decide +kernel) cert113xBound
lemma cert106xSlice5 : Slice cert106xR cert106xG (subcubeFast 66 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert99xR) (qGoal := cert99xG) (by decide +kernel) cert99xBound
lemma cert106xSlice6 : Slice cert106xR cert106xG (subcubeFast 24 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert115xR) (qGoal := cert115xG) (by decide +kernel) cert115xBound
lemma cert106xSlice7 : Slice cert106xR cert106xG (subcubeFast 32 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert117xR) (qGoal := cert117xG) (by decide +kernel) cert117xBound
lemma cert106xSlice8 : Slice cert106xR cert106xG (subcubeFast 4 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert141xR) (qGoal := cert141xG) (by decide +kernel) cert141xBound
lemma cert106xSlice9 : Slice cert106xR cert106xG (subcubeFast 2 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert83xR) (qGoal := cert83xG) (by decide +kernel) cert83xBound
lemma cert106xSlice10 : Slice cert106xR cert106xG (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert151xR) (qGoal := cert151xG) (by decide +kernel) cert151xBound
lemma cert106xSlice11 : Slice cert106xR cert106xG (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := cert152xR) (qGoal := cert152xG) (by decide +kernel) cert152xBound
lemma cert106xSlice12 : Slice cert106xR cert106xG (subcubeFast 0 8) 7 := slice_fast_direct (zDead := 0) (qRoots := cert153xR) (qGoal := cert153xG) (by decide +kernel) cert153xBound
lemma cert106xSlice13 : Slice cert106xR cert106xG (subcubeFast 0 16) 7 := slice_fast_direct (zDead := 0) (qRoots := cert154xR) (qGoal := cert154xG) (by decide +kernel) cert154xBound
lemma cert106xSlice14 : Slice cert106xR cert106xG (subcubeFast 0 64) 7 := slice_fast_direct (zDead := 0) (qRoots := cert155xR) (qGoal := cert155xG) (by decide +kernel) cert155xBound
lemma cert106xSlice15 : Slice cert106xR cert106xG (subcubeFast 0 128) 7 := slice_fast_direct (zDead := 0) (qRoots := cert156xR) (qGoal := cert156xG) (by decide +kernel) cert156xBound
lemma cert106xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert106xR cert106xG p.1 p.2) cert106xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert106xR cert106xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert106xSlice0) (forall_cons (fun _ h => by cases h; exact cert106xSlice1) (forall_cons (fun _ h => by cases h; exact cert106xSlice2) (forall_cons (fun _ h => by cases h; exact cert106xSlice3) (forall_cons (fun _ h => by cases h; exact cert106xSlice4) (forall_cons (fun _ h => by cases h; exact cert106xSlice5) (forall_cons (fun _ h => by cases h; exact cert106xSlice6) (forall_cons (fun _ h => by cases h; exact cert106xSlice7) (forall_cons (fun _ h => by cases h; exact cert106xSlice8) (forall_cons (fun _ h => by cases h; exact cert106xSlice9) (forall_cons (fun _ h => by cases h; exact cert106xSlice10) (forall_cons (fun _ h => by cases h; exact cert106xSlice11) (forall_cons (fun _ h => by cases h; exact cert106xSlice12) (forall_cons (fun _ h => by cases h; exact cert106xSlice13) (forall_cons (fun _ h => by cases h; exact cert106xSlice14) (forall_cons (fun _ h => by cases h; exact cert106xSlice15) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))
def cert106xEmpty : BT (List (List Nat)) := BT.empty
lemma cert106xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert106xG (7 - 1) xs.toFinset) cert106xEmpty := trivial
def cert106xBlock7_0Specs : List PoolSpec := []
def cert106xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock7_0Specs
def cert106xBlock7_0 : List NodeSpec := [([23,18,0,1,2,3,6,7],[],[]),([37,32,0,1,2,4,6,7],[],[]),([30,58,0,1,2,3,6,7],[],[])]
lemma cert106xBlock7_0Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock7_0Pools cert106xAutos cert106xEmpty 7 cert106xBlock7_0 = true := by decide +kernel
lemma cert106xBlock7_0Mem : ∀ ns ∈ cert106xBlock7_0, Impossible cert106xG 7 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xEmptyOk cert106xBlock7_0Ok
def cert106xBlock7_1Specs : List PoolSpec := []
def cert106xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock7_1Specs
def cert106xBlock7_1 : List NodeSpec := [([30,61,0,1,2,4,6,7],[],[])]
lemma cert106xBlock7_1Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock7_1Pools cert106xAutos cert106xEmpty 7 cert106xBlock7_1 = true := by decide +kernel
lemma cert106xBlock7_1Mem : ∀ ns ∈ cert106xBlock7_1, Impossible cert106xG 7 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xEmptyOk cert106xBlock7_1Ok
def cert106xNodes7 : List NodeSpec := cert106xBlock7_0 ++ cert106xBlock7_1
def cert106xBucket7 : BT (List (List Nat)) := buildBucketsBT cert106xW cert106xNodes7
lemma cert106xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert106xG 7 xs.toFinset) cert106xBucket7 := buildBucketsBT_of_mem (forall_append cert106xBlock7_0Mem cert106xBlock7_1Mem)
def cert106xBlock8_0Specs : List PoolSpec := [(6,[]),(13,[])]
def cert106xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_0Specs
def cert106xBlock8_0 : List NodeSpec := [([33,32,0,1,2,4,5,31,7],[0],[]),([35,32,0,1,2,4,5,6,7],[1],[]),([19,18,0,1,2,3,5,6,17],[0],[])]
lemma cert106xBlock8_0Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_0Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_0 = true := by decide +kernel
lemma cert106xBlock8_0Mem : ∀ ns ∈ cert106xBlock8_0, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_0Ok
def cert106xBlock8_1Specs : List PoolSpec := [(12,[])]
def cert106xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_1Specs
def cert106xBlock8_1 : List NodeSpec := [([21,18,0,1,2,3,5,6,7],[0],[]),([62,30,0,1,2,3,4,6,7],[],[]),([59,30,0,1,2,3,4,6,7],[],[])]
lemma cert106xBlock8_1Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_1Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_1 = true := by decide +kernel
lemma cert106xBlock8_1Mem : ∀ ns ∈ cert106xBlock8_1, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_1Ok
def cert106xBlock8_2Specs : List PoolSpec := []
def cert106xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_2Specs
def cert106xBlock8_2 : List NodeSpec := [([51,0,1,2,3,4,6,7],[],[]),([16,0,1,2,3,4,6,7],[],[]),([30,44,0,1,2,3,4,7,25],[],[])]
lemma cert106xBlock8_2Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_2Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_2 = true := by decide +kernel
lemma cert106xBlock8_2Mem : ∀ ns ∈ cert106xBlock8_2, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_2Ok
def cert106xBlock8_3Specs : List PoolSpec := []
def cert106xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_3Specs
def cert106xBlock8_3 : List NodeSpec := [([30,56,0,1,2,3,4,6,7],[],[]),([30,27,0,1,2,3,4,6,25],[],[]),([30,55,0,1,2,3,4,6,7],[],[])]
lemma cert106xBlock8_3Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_3Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_3 = true := by decide +kernel
lemma cert106xBlock8_3Mem : ∀ ns ∈ cert106xBlock8_3, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_3Ok
def cert106xBlock8_4Specs : List PoolSpec := [(6,[(1,6,7),(3,5,25)])]
def cert106xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_4Specs
def cert106xBlock8_4 : List NodeSpec := [([30,0,1,2,3,57,4,6,7],[0],[0]),([30,0,1,2,3,4,60,6,7],[0],[0]),([30,0,1,2,3,4,6,7],[],[])]
lemma cert106xBlock8_4Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_4Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_4 = true := by decide +kernel
lemma cert106xBlock8_4Mem : ∀ ns ∈ cert106xBlock8_4, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_4Ok
def cert106xBlock8_5Specs : List PoolSpec := []
def cert106xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_5Specs
def cert106xBlock8_5 : List NodeSpec := [([13,0,1,2,3,4,6,7],[],[]),([43,0,1,2,3,4,6,7],[],[]),([67,0,1,2,66,4,5,6,7],[],[])]
lemma cert106xBlock8_5Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_5Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_5 = true := by decide +kernel
lemma cert106xBlock8_5Mem : ∀ ns ∈ cert106xBlock8_5, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_5Ok
def cert106xBlock8_6Specs : List PoolSpec := [(6,[]),(0,[(1,3,7),(3,4,17)]),(1,[(1,3,7),(3,4,17)]),(7,[(1,3,7),(3,4,17)])]
def cert106xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 2 cert106xW cert106xR cert106xSlices cert106xBlock8_6Specs
def cert106xBlock8_6 : List NodeSpec := [([18,0,1,2,3,24,5,6,7],[],[]),([18,0,1,2,3,5,20,6,7],[0,1,2],[]),([18,0,1,2,3,5,6,22,7],[3],[0])]
lemma cert106xBlock8_6Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_6Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_6 = true := by decide +kernel
lemma cert106xBlock8_6Mem : ∀ ns ∈ cert106xBlock8_6, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_6Ok
def cert106xBlock8_7Specs : List PoolSpec := []
def cert106xBlock8_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_7Specs
def cert106xBlock8_7 : List NodeSpec := [([12,0,1,2,3,5,6,7],[],[]),([65,0,1,2,3,64,5,6,7],[],[]),([32,0,1,2,38,4,5,6,7],[],[])]
lemma cert106xBlock8_7Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_7Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_7 = true := by decide +kernel
lemma cert106xBlock8_7Mem : ∀ ns ∈ cert106xBlock8_7, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_7Ok
def cert106xBlock8_8Specs : List PoolSpec := [(6,[]),(0,[(1,4,6),(3,3,31)]),(1,[(1,4,6),(3,3,31)]),(7,[(1,4,6),(3,3,31)])]
def cert106xBlock8_8Pools : BT (Option BoundPool) := buildPoolsBT 2 cert106xW cert106xR cert106xSlices cert106xBlock8_8Specs
def cert106xBlock8_8 : List NodeSpec := [([32,0,1,2,4,5,6,34,7],[0,1,2],[]),([32,0,1,2,4,5,6,7,36],[3],[0]),([42,0,1,2,4,5,6,7],[],[])]
lemma cert106xBlock8_8Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_8Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_8 = true := by decide +kernel
lemma cert106xBlock8_8Mem : ∀ ns ∈ cert106xBlock8_8, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_8Ok
def cert106xBlock8_9Specs : List PoolSpec := [(2,[])]
def cert106xBlock8_9Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_9Specs
def cert106xBlock8_9 : List NodeSpec := [([0,1,2,3,29,4,5,6,25],[],[]),([0,1,2,3,4,46,5,7,25],[],[]),([0,1,2,3,4,5,26,6,17],[0],[])]
lemma cert106xBlock8_9Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_9Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_9 = true := by decide +kernel
lemma cert106xBlock8_9Mem : ∀ ns ∈ cert106xBlock8_9, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_9Ok
def cert106xBlock8_10Specs : List PoolSpec := [(4,[])]
def cert106xBlock8_10Pools : BT (Option BoundPool) := buildPoolsBT 1 cert106xW cert106xR cert106xSlices cert106xBlock8_10Specs
def cert106xBlock8_10 : List NodeSpec := [([0,1,2,3,4,5,40,31,7],[0],[])]
lemma cert106xBlock8_10Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock8_10Pools cert106xAutos cert106xBucket7 8 cert106xBlock8_10 = true := by decide +kernel
lemma cert106xBlock8_10Mem : ∀ ns ∈ cert106xBlock8_10, Impossible cert106xG 8 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket7Ok cert106xBlock8_10Ok
def cert106xNodes8 : List NodeSpec := cert106xBlock8_0 ++ cert106xBlock8_1 ++ cert106xBlock8_2 ++ cert106xBlock8_3 ++ cert106xBlock8_4 ++ cert106xBlock8_5 ++ cert106xBlock8_6 ++ cert106xBlock8_7 ++ cert106xBlock8_8 ++ cert106xBlock8_9 ++ cert106xBlock8_10
def cert106xBucket8 : BT (List (List Nat)) := buildBucketsBT cert106xW cert106xNodes8
lemma cert106xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert106xG 8 xs.toFinset) cert106xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert106xBlock8_0Mem cert106xBlock8_1Mem) cert106xBlock8_2Mem) cert106xBlock8_3Mem) cert106xBlock8_4Mem) cert106xBlock8_5Mem) cert106xBlock8_6Mem) cert106xBlock8_7Mem) cert106xBlock8_8Mem) cert106xBlock8_9Mem) cert106xBlock8_10Mem)
def cert106xBlock9_0Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(4,[(2,8,7)]),(0,[]),(1,[]),(11,[]),(14,[]),(6,[(2,8,7)]),(7,[(1,3,6),(2,8,7)]),(9,[(1,3,6),(2,8,7)]),(4,[]),(5,[]),(2,[(1,4,6)]),(6,[(2,6,7)]),(8,[(1,4,6),(2,6,7)])]
def cert106xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_0Specs
def cert106xBlock9_0 : List NodeSpec := [([33,0,1,2,3,4,5,31,7],[7,11,12,13,14,15],[0]),([10,0,1,2,3,4,5,6,8,7],[0,2,3],[]),([10,0,1,2,3,4,5,6,7],[1,3,4,5,6,7,8,9,10],[])]
lemma cert106xBlock9_0Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_0Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_0 = true := by decide +kernel
lemma cert106xBlock9_0Mem : ∀ ns ∈ cert106xBlock9_0, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_0Ok
def cert106xBlock9_1Specs : List PoolSpec := [(15,[]),(2,[]),(0,[]),(1,[]),(10,[]),(14,[]),(4,[]),(4,[(1,3,7)]),(13,[]),(6,[(3,6,7)]),(9,[(1,3,7),(3,6,7)]),(3,[]),(6,[(2,31,7)]),(7,[(1,4,6),(2,31,7)]),(8,[(1,4,6),(2,31,7)])]
def cert106xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_1Specs
def cert106xBlock9_1 : List NodeSpec := [([35,0,1,2,3,4,5,6,31,7],[1,5,8,12],[0]),([35,0,1,2,3,4,5,6,7],[0,2,3,4,5,6,12,13,14],[]),([19,0,1,2,3,4,5,6,17],[0,1,7,9,10,11],[0])]
lemma cert106xBlock9_1Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_1Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_1 = true := by decide +kernel
lemma cert106xBlock9_1Mem : ∀ ns ∈ cert106xBlock9_1, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_1Ok
def cert106xBlock9_2Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(0,[]),(1,[]),(10,[]),(11,[]),(14,[]),(4,[]),(6,[(3,6,17)]),(7,[(1,3,7),(3,6,17)]),(9,[(1,3,7),(3,6,17)]),(2,[(3,6,47)]),(6,[(3,6,47)]),(7,[(1,4,7),(3,6,47)]),(8,[(1,4,7),(3,6,47)])]
def cert106xBlock9_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_2Specs
def cert106xBlock9_2 : List NodeSpec := [([21,0,1,2,3,4,5,6,7],[1,2,3,4,6,7,9,10,11],[]),([21,0,1,2,3,4,5,6,7,17],[0,1,8,9],[0]),([49,0,1,2,3,4,5,6,7],[1,3,4,5,7,12,13,14,15],[])]
lemma cert106xBlock9_2Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_2Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_2 = true := by decide +kernel
lemma cert106xBlock9_2Mem : ∀ ns ∈ cert106xBlock9_2, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_2Ok
def cert106xBlock9_3Specs : List PoolSpec := [(15,[]),(2,[]),(14,[]),(4,[]),(13,[]),(2,[(3,6,47)]),(7,[(1,6,7)]),(0,[(1,6,7),(3,5,25)]),(6,[(1,6,7),(3,5,25)]),(8,[(1,6,7),(3,5,25)]),(9,[(1,6,7),(3,5,25)]),(1,[(1,6,7),(3,5,25)]),(5,[(3,5,25)])]
def cert106xBlock9_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_3Specs
def cert106xBlock9_3 : List NodeSpec := [([49,0,1,2,3,4,5,6,7,47],[3,4,5],[]),([30,0,1,2,3,4,6,7],[0,1,2,7,8,9,10,11,12],[0]),([30,0,1,2,3,4,6,7,25],[0,2,6,7,8,9,10,11],[0])]
lemma cert106xBlock9_3Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_3Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_3 = true := by decide +kernel
lemma cert106xBlock9_3Mem : ∀ ns ∈ cert106xBlock9_3, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_3Ok
def cert106xBlock9_4Specs : List PoolSpec := [(15,[]),(2,[]),(6,[]),(4,[]),(5,[]),(0,[(1,3,7),(3,4,17)]),(1,[(1,3,7),(3,4,17)]),(7,[(1,3,7),(3,4,17)]),(8,[(1,3,7),(3,4,17)]),(9,[(1,3,7),(3,4,17)]),(13,[]),(2,[(3,4,17)]),(6,[(1,6,7)]),(2,[(1,4,6)]),(3,[(1,4,6)]),(9,[(1,4,6),(3,4,7)]),(8,[(3,4,6),(1,6,7)])]
def cert106xBlock9_4Pools : BT (Option BoundPool) := buildPoolsBT 5 cert106xW cert106xR cert106xSlices cert106xBlock9_4Specs
def cert106xBlock9_4 : List NodeSpec := [([44,0,1,2,3,4,5,7,25],[1,3,4,12,16],[0]),([39,0,1,2,3,5,6,31,7],[2,3,10,13,14,15],[]),([18,0,1,2,3,5,6,7],[0,2,5,6,7,8,9,10,11],[0])]
lemma cert106xBlock9_4Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_4Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_4 = true := by decide +kernel
lemma cert106xBlock9_4Mem : ∀ ns ∈ cert106xBlock9_4, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_4Ok
def cert106xBlock9_5Specs : List PoolSpec := [(12,[]),(15,[]),(0,[]),(1,[]),(10,[]),(11,[]),(14,[]),(6,[]),(0,[(1,3,7),(3,4,17)]),(1,[(1,3,7),(3,4,17)]),(7,[(1,3,7),(3,4,17)]),(8,[(1,3,7),(3,4,17)]),(9,[(1,3,7),(3,4,17)]),(13,[]),(6,[(1,6,7)]),(7,[(1,6,7),(3,4,25)])]
def cert106xBlock9_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_5Specs
def cert106xBlock9_5 : List NodeSpec := [([18,0,1,2,3,5,6,7,17],[0,1,7,8,9,10,11,12],[0]),([56,0,1,2,3,4,5,6,7],[2,3,4,5,13,14,15],[]),([56,0,1,2,3,4,5,6,7,25],[6,14,15],[0])]
lemma cert106xBlock9_5Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_5Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_5 = true := by decide +kernel
lemma cert106xBlock9_5Mem : ∀ ns ∈ cert106xBlock9_5, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_5Ok
def cert106xBlock9_6Specs : List PoolSpec := [(12,[]),(2,[]),(14,[]),(6,[]),(4,[(1,3,7)]),(5,[(1,3,7)]),(8,[(3,3,6),(1,3,7)]),(13,[]),(0,[(1,4,6),(3,3,31)]),(1,[(1,4,6),(3,3,31)]),(7,[(1,4,6),(3,3,31)]),(8,[(1,4,6),(3,3,31)]),(9,[(1,4,6),(3,3,31)]),(4,[(3,3,31)])]
def cert106xBlock9_6Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_6Specs
def cert106xBlock9_6 : List NodeSpec := [([14,0,1,2,4,5,6,7,17],[0,1,3,4,5,6],[]),([32,0,1,2,4,5,6,31,7],[2,3,7,8,9,10,11,12],[0]),([32,0,1,2,4,5,6,7],[0,2,3,8,9,10,11,12,13],[0])]
lemma cert106xBlock9_6Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_6Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_6 = true := by decide +kernel
lemma cert106xBlock9_6Mem : ∀ ns ∈ cert106xBlock9_6, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_6Ok
def cert106xBlock9_7Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(0,[]),(1,[]),(10,[]),(11,[]),(4,[]),(6,[(1,6,7)]),(3,[]),(9,[(3,3,7),(1,6,7)]),(7,[(1,6,7),(3,3,25)])]
def cert106xBlock9_7Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_7Specs
def cert106xBlock9_7 : List NodeSpec := [([27,0,1,2,3,4,5,6,25],[2,7,8,9,10],[0]),([55,0,1,2,3,4,5,6,7],[0,3,4,5,6,8,11],[]),([55,0,1,2,3,4,5,6,7,25],[1,8,11],[0])]
lemma cert106xBlock9_7Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_7Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_7 = true := by decide +kernel
lemma cert106xBlock9_7Mem : ∀ ns ∈ cert106xBlock9_7, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_7Ok
def cert106xBlock9_8Specs : List PoolSpec := [(12,[]),(2,[]),(0,[]),(1,[]),(10,[]),(11,[]),(4,[]),(5,[]),(13,[]),(6,[(3,6,7)]),(3,[]),(6,[(2,6,7)])]
def cert106xBlock9_8Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_8Specs
def cert106xBlock9_8 : List NodeSpec := [([0,1,2,3,63,4,5,6,7],[0,2,3,5,6,7,11],[]),([0,1,2,3,66,4,5,6,7],[0,1,2,3,4,9,10],[]),([0,1,2,3,4,64,5,6,7],[2,3,5,6,7,8,11],[])]
lemma cert106xBlock9_8Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_8Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_8 = true := by decide +kernel
lemma cert106xBlock9_8Mem : ∀ ns ∈ cert106xBlock9_8, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_8Ok
def cert106xBlock9_9Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(0,[]),(1,[]),(10,[]),(14,[]),(13,[]),(6,[(3,6,7)]),(3,[]),(6,[(0,6,17)]),(0,[(1,3,7)]),(1,[(1,3,7)])]
def cert106xBlock9_9Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_9Specs
def cert106xBlock9_9 : List NodeSpec := [([0,1,2,3,4,68,5,6,7],[2,3,4,5,7,8,9],[]),([0,1,2,3,4,5,20,6,7,17],[0,1,2,6,10,11,12],[0]),([0,1,2,3,4,5,48,6,7,47],[6,7],[])]
lemma cert106xBlock9_9Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_9Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_9 = true := by decide +kernel
lemma cert106xBlock9_9Mem : ∀ ns ∈ cert106xBlock9_9, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_9Ok
def cert106xBlock9_10Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(0,[]),(1,[]),(10,[]),(14,[]),(3,[]),(6,[(1,27,6)]),(1,[(3,3,7),(1,27,6)]),(6,[(1,39,6)])]
def cert106xBlock9_10Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_10Specs
def cert106xBlock9_10 : List NodeSpec := [([0,1,2,3,4,5,6,50,7],[2,3,4,5,6,7,10],[0]),([0,1,2,3,4,5,6,28,7],[2,3,5,6,7,8,9],[]),([0,1,2,3,4,5,6,9,8,7],[0,1],[])]
lemma cert106xBlock9_10Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_10Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_10 = true := by decide +kernel
lemma cert106xBlock9_10Mem : ∀ ns ∈ cert106xBlock9_10, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_10Ok
def cert106xBlock9_11Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(0,[]),(1,[]),(14,[]),(4,[]),(5,[]),(13,[]),(3,[]),(6,[(0,31,7)]),(0,[(1,4,6)]),(1,[(1,4,6)]),(6,[(0,6,7)])]
def cert106xBlock9_11Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_11Specs
def cert106xBlock9_11 : List NodeSpec := [([0,1,2,3,4,5,6,53,7],[0,3,4,6,7,9,13],[]),([0,1,2,3,4,5,6,34,31,7],[1,5,6,8,10,11,12],[0]),([0,1,2,3,4,5,6,54,7],[2,3,4,7,8,9,13],[])]
lemma cert106xBlock9_11Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_11Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_11 = true := by decide +kernel
lemma cert106xBlock9_11Mem : ∀ ns ∈ cert106xBlock9_11, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_11Ok
def cert106xBlock9_12Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(0,[]),(1,[]),(11,[]),(14,[]),(6,[]),(4,[]),(6,[(1,14,7)]),(5,[]),(13,[]),(3,[]),(6,[(1,44,7)]),(1,[(3,4,6),(1,44,7)])]
def cert106xBlock9_12Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock9_12Specs
def cert106xBlock9_12 : List NodeSpec := [([0,1,2,3,4,5,6,7,45],[1,3,5,8,10,13,14],[]),([0,1,2,3,4,5,6,7,15],[1,3,4,5,8,9,10],[0]),([0,1,2,3,4,5,6,7,25],[0,1,2,3,4,6,7,10,11,12],[0])]
lemma cert106xBlock9_12Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_12Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_12 = true := by decide +kernel
lemma cert106xBlock9_12Mem : ∀ ns ∈ cert106xBlock9_12, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_12Ok
def cert106xBlock9_13Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(6,[(1,8,7)]),(0,[]),(7,[(1,3,6),(1,8,7)]),(1,[]),(10,[]),(11,[]),(14,[]),(4,[(1,3,7)]),(13,[]),(6,[(1,6,7)]),(7,[(1,3,7),(1,6,7)]),(8,[(1,3,7),(1,6,7)]),(9,[(1,3,7),(1,6,7)]),(6,[(1,31,7)]),(7,[(1,4,6),(1,31,7)])]
def cert106xBlock9_13Pools : BT (Option BoundPool) := buildPoolsBT 5 cert106xW cert106xR cert106xSlices cert106xBlock9_13Specs
def cert106xBlock9_13 : List NodeSpec := [([0,1,2,3,4,5,6,7,11],[0,1,3,4,5,6,7,8,9],[0]),([0,1,2,3,4,5,6,7,41],[1,4,6,7,8,9,11,16,17],[0]),([0,1,2,3,4,5,6,17,25],[1,2,10,12,13,14,15],[])]
lemma cert106xBlock9_13Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_13Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_13 = true := by decide +kernel
lemma cert106xBlock9_13Mem : ∀ ns ∈ cert106xBlock9_13, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_13Ok
def cert106xBlock9_14Specs : List PoolSpec := [(12,[]),(15,[]),(2,[]),(14,[]),(4,[]),(5,[]),(13,[]),(6,[(1,6,7)]),(6,[(3,6,7)]),(3,[]),(2,[(1,4,6)]),(7,[(1,4,6),(1,6,7)]),(9,[(1,4,6),(1,6,7)]),(8,[(1,4,6),(1,6,7)]),(6,[(2,6,7)]),(0,[(2,6,7),(1,33,4)]),(2,[(1,33,4)]),(1,[(2,6,7),(1,33,4)]),(8,[(2,6,7),(1,33,4)]),(0,[(3,6,7),(1,19,3)]),(4,[(1,19,3)]),(1,[(3,6,7),(1,19,3)]),(9,[(3,6,7),(1,19,3)])]
def cert106xBlock9_14Pools : BT (Option BoundPool) := buildPoolsBT 5 cert106xW cert106xR cert106xSlices cert106xBlock9_14Specs
def cert106xBlock9_14 : List NodeSpec := [([0,1,2,3,4,5,31,7,25],[3,4,7,10,11,12,13],[]),([0,1,2,3,64,5,6,7],[1,4,5,6,14,15,16,17,18],[0]),([0,1,2,66,4,5,6,7],[0,2,3,8,9,19,20,21,22],[0])]
lemma cert106xBlock9_14Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock9_14Pools cert106xAutos cert106xBucket8 9 cert106xBlock9_14 = true := by decide +kernel
lemma cert106xBlock9_14Mem : ∀ ns ∈ cert106xBlock9_14, Impossible cert106xG 9 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket8Ok cert106xBlock9_14Ok
def cert106xNodes9 : List NodeSpec := cert106xBlock9_0 ++ cert106xBlock9_1 ++ cert106xBlock9_2 ++ cert106xBlock9_3 ++ cert106xBlock9_4 ++ cert106xBlock9_5 ++ cert106xBlock9_6 ++ cert106xBlock9_7 ++ cert106xBlock9_8 ++ cert106xBlock9_9 ++ cert106xBlock9_10 ++ cert106xBlock9_11 ++ cert106xBlock9_12 ++ cert106xBlock9_13 ++ cert106xBlock9_14
def cert106xBucket9 : BT (List (List Nat)) := buildBucketsBT cert106xW cert106xNodes9
lemma cert106xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert106xG 9 xs.toFinset) cert106xBucket9 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert106xBlock9_0Mem cert106xBlock9_1Mem) cert106xBlock9_2Mem) cert106xBlock9_3Mem) cert106xBlock9_4Mem) cert106xBlock9_5Mem) cert106xBlock9_6Mem) cert106xBlock9_7Mem) cert106xBlock9_8Mem) cert106xBlock9_9Mem) cert106xBlock9_10Mem) cert106xBlock9_11Mem) cert106xBlock9_12Mem) cert106xBlock9_13Mem) cert106xBlock9_14Mem)
def cert106xBlock10_0Specs : List PoolSpec := [(15,[]),(2,[]),(14,[]),(6,[]),(4,[]),(5,[]),(6,[(3,6,7)]),(3,[]),(6,[(2,6,7)]),(0,[(3,4,6)]),(1,[(3,4,6)]),(8,[(3,4,6)]),(0,[(2,6,7)]),(1,[(2,6,7)]),(8,[(2,6,7)]),(0,[(3,6,7)]),(1,[(3,6,7)]),(9,[(3,6,7)])]
def cert106xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 5 cert106xW cert106xR cert106xSlices cert106xBlock10_0Specs
def cert106xBlock10_0 : List NodeSpec := [([33,0,1,2,3,4,5,6,7],[0,3,4,5,7,8,12,13,14],[0]),([19,0,1,2,3,4,5,6,7],[1,2,3,5,6,7,15,16,17],[0]),([44,0,1,2,3,4,5,6,7],[1,3,4,5,9,10,11],[0])]
lemma cert106xBlock10_0Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock10_0Pools cert106xAutos cert106xBucket9 10 cert106xBlock10_0 = true := by decide +kernel
lemma cert106xBlock10_0Mem : ∀ ns ∈ cert106xBlock10_0, Impossible cert106xG 10 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket9Ok cert106xBlock10_0Ok
def cert106xBlock10_1Specs : List PoolSpec := [(2,[]),(6,[]),(4,[]),(5,[]),(0,[(3,3,6)]),(1,[(3,3,6)]),(8,[(3,3,6)]),(3,[]),(0,[(3,3,7)]),(1,[(3,3,7)]),(9,[(3,3,7)]),(0,[(3,4,7)]),(1,[(3,4,7)]),(9,[(3,4,7)])]
def cert106xBlock10_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert106xW cert106xR cert106xSlices cert106xBlock10_1Specs
def cert106xBlock10_1 : List NodeSpec := [([39,0,1,2,3,4,5,6,7],[0,1,2,7,11,12,13],[0]),([14,0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0]),([27,0,1,2,3,4,5,6,7],[0,1,2,7,8,9,10],[0])]
lemma cert106xBlock10_1Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock10_1Pools cert106xAutos cert106xBucket9 10 cert106xBlock10_1 = true := by decide +kernel
lemma cert106xBlock10_1Mem : ∀ ns ∈ cert106xBlock10_1, Impossible cert106xG 10 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket9Ok cert106xBlock10_1Ok
def cert106xBlock10_2Specs : List PoolSpec := [(2,[]),(0,[]),(1,[]),(14,[]),(6,[]),(0,[(1,3,6)]),(7,[(1,3,6)]),(4,[]),(9,[(1,3,6)]),(1,[(1,3,6)]),(8,[(1,3,6)]),(5,[]),(3,[]),(0,[(1,4,6)]),(1,[(1,4,6)]),(7,[(1,4,6)]),(8,[(1,4,6)]),(9,[(1,4,6)]),(6,[(0,6,7)]),(0,[(0,6,7)]),(1,[(0,6,7)])]
def cert106xBlock10_2Pools : BT (Option BoundPool) := buildPoolsBT 5 cert106xW cert106xR cert106xSlices cert106xBlock10_2Specs
def cert106xBlock10_2 : List NodeSpec := [([0,1,2,3,4,5,52,6,7],[0,1,2,11,12,18,19,20],[0]),([0,1,2,3,4,5,6,8,7],[0,3,4,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,31,7],[0,3,4,7,13,14,15,16,17],[0])]
lemma cert106xBlock10_2Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock10_2Pools cert106xAutos cert106xBucket9 10 cert106xBlock10_2 = true := by decide +kernel
lemma cert106xBlock10_2Mem : ∀ ns ∈ cert106xBlock10_2, Impossible cert106xG 10 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket9Ok cert106xBlock10_2Ok
def cert106xBlock10_3Specs : List PoolSpec := [(15,[]),(2,[]),(14,[]),(6,[]),(4,[]),(5,[]),(6,[(1,6,7)]),(3,[]),(0,[(1,3,7)]),(1,[(1,3,7)]),(7,[(1,3,7)]),(8,[(1,3,7)]),(9,[(1,3,7)]),(0,[(1,4,7)]),(7,[(1,4,7)]),(8,[(1,4,7)]),(1,[(1,4,7)]),(9,[(1,4,7)]),(7,[(1,6,7)]),(0,[(1,6,7)]),(9,[(1,6,7)]),(8,[(1,6,7)]),(1,[(1,6,7)])]
def cert106xBlock10_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert106xW cert106xR cert106xSlices cert106xBlock10_3Specs
def cert106xBlock10_3 : List NodeSpec := [([0,1,2,3,4,5,6,7,17],[0,1,3,4,8,9,10,11,12],[0]),([0,1,2,3,4,5,6,7,47],[0,1,3,4,13,14,15,16,17],[0]),([0,1,2,3,4,5,6,7,25],[0,2,5,6,7,18,19,20,21,22],[0])]
lemma cert106xBlock10_3Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock10_3Pools cert106xAutos cert106xBucket9 10 cert106xBlock10_3 = true := by decide +kernel
lemma cert106xBlock10_3Mem : ∀ ns ∈ cert106xBlock10_3, Impossible cert106xG 10 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket9Ok cert106xBlock10_3Ok
def cert106xNodes10 : List NodeSpec := cert106xBlock10_0 ++ cert106xBlock10_1 ++ cert106xBlock10_2 ++ cert106xBlock10_3
def cert106xBucket10 : BT (List (List Nat)) := buildBucketsBT cert106xW cert106xNodes10
lemma cert106xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert106xG 10 xs.toFinset) cert106xBucket10 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert106xBlock10_0Mem cert106xBlock10_1Mem) cert106xBlock10_2Mem) cert106xBlock10_3Mem)
def cert106xBlock11_0Specs : List PoolSpec := [(0,[]),(1,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def cert106xBlock11_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert106xW cert106xR cert106xSlices cert106xBlock11_0Specs
def cert106xBlock11_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4,5],[0])]
lemma cert106xBlock11_0Ok : checkNodesBT cert106xW cert106xG cert106xMask cert106xBlock11_0Pools cert106xAutos cert106xBucket10 11 cert106xBlock11_0 = true := by decide +kernel
lemma cert106xBlock11_0Mem : ∀ ns ∈ cert106xBlock11_0, Impossible cert106xG 11 (nodeValsBT cert106xW ns).toFinset := checkNodesBT_mem (by decide) cert106xPairs cert106xWOk (buildPoolsBT_sound cert106xSlicesOk) cert106xAutosOk cert106xBucket10Ok cert106xBlock11_0Ok
def cert106xNodes11 : List NodeSpec := cert106xBlock11_0
def cert106xBucket11 : BT (List (List Nat)) := buildBucketsBT cert106xW cert106xNodes11
lemma cert106xBucket11Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert106xG 11 xs.toFinset) cert106xBucket11 := buildBucketsBT_of_mem cert106xBlock11_0Mem
lemma cert106xBound : Lower cert106xR cert106xG 12 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert106xBucket11Ok (by decide +kernel)
namespace Graph14
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 6) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[1,2]⟩,⟨.and,[0,8]⟩,⟨.or,[1,5]⟩,⟨.and,[6,10]⟩,⟨.or,[2,4]⟩,⟨.or,[12,5]⟩,⟨.and,[7,13]⟩,⟨.or,[4,6]⟩,⟨.and,[3,15]⟩,⟨.or,[9,11]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩

theorem upperSize : upperCircuit.size = 12 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert106xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    12 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert106xG ≠ 0 := by decide
  have hlt : cert106xG < 2^256 := by decide
  have hbit : cert106xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert106xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert106xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 12 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph14
end Frontier
