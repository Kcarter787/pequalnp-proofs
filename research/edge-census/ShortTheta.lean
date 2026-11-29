import CycleLeaves

namespace ShortTheta
open CycleLeaves
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def cert2xR : List Nat := varsOf 15
def cert2xG : Nat := 0xf8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8
def cert2xPos : List Nat := [3,3,5,5,11,11,14]
def cert2xNeg : List Nat := [1,2,1,4,9,10,10]
def cert2xMask : Nat := fullMask 7
def cert2xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x73,0x62),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4c,0x8),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x70,0x70)]
def cert2xSteps : List (Nat × Nat × Nat) := []
def cert2xW : BT Decor := buildWiresBT 2 cert2xBase cert2xSteps
def cert2xAutoList : List (List (Nat × Nat)) := [[]]
def cert2xAutos : BT (List (Nat × Nat)) := btOfList 1 cert2xAutoList
lemma cert2xPairs : goodPairs cert2xG cert2xPos cert2xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert2xBaseOk : ∀ x ∈ cert2xBase, faithful cert2xPos cert2xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert2xWOk : btAll (fun x => faithful cert2xPos cert2xNeg x ∧ x.1 < 2^256) cert2xW := buildWiresBT_faithful cert2xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert2xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert2xG = cert2xG) cert2xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert2xSliceList : List (Option (Nat × Nat)) := []
def cert2xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert2xSliceList
lemma cert2xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert2xR cert2xG p.1 p.2) cert2xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert2xR cert2xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert2xEmpty : BT (List (List Nat)) := BT.empty
lemma cert2xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert2xG (3 - 1) xs.toFinset) cert2xEmpty := trivial
def cert2xBlock3_0Specs : List PoolSpec := []
def cert2xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert2xW cert2xR cert2xSlices cert2xBlock3_0Specs
def cert2xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert2xBlock3_0Ok : checkNodesBT cert2xW cert2xG cert2xMask cert2xBlock3_0Pools cert2xAutos cert2xEmpty 3 cert2xBlock3_0 = true := by decide +kernel
lemma cert2xBlock3_0Mem : ∀ ns ∈ cert2xBlock3_0, Impossible cert2xG 3 (nodeValsBT cert2xW ns).toFinset := checkNodesBT_mem (by decide) cert2xPairs cert2xWOk (buildPoolsBT_sound cert2xSlicesOk) cert2xAutosOk cert2xEmptyOk cert2xBlock3_0Ok
def cert2xNodes3 : List NodeSpec := cert2xBlock3_0
def cert2xBucket3 : BT (List (List Nat)) := buildBucketsBT cert2xW cert2xNodes3
lemma cert2xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert2xG 3 xs.toFinset) cert2xBucket3 := buildBucketsBT_of_mem cert2xBlock3_0Mem
lemma cert2xBound : Lower cert2xR cert2xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12)]) (by decide +kernel) cert2xBucket3Ok (by decide +kernel)
def cert3xR : List Nat := varsOf 23
def cert3xG : Nat := 0xececa8a8ececa8a8ececa8a8ececa8a8ececa8a8ececa8a8ececa8a8ececa8a8
def cert3xPos : List Nat := [3,3,5,5,21,21,22]
def cert3xNeg : List Nat := [1,2,1,4,17,20,20]
def cert3xMask : Nat := fullMask 7
def cert3xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x43,0x2),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7c,0x68),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x70,0x70)]
def cert3xSteps : List (Nat × Nat × Nat) := []
def cert3xW : BT Decor := buildWiresBT 2 cert3xBase cert3xSteps
def cert3xAutoList : List (List (Nat × Nat)) := [[]]
def cert3xAutos : BT (List (Nat × Nat)) := btOfList 1 cert3xAutoList
lemma cert3xPairs : goodPairs cert3xG cert3xPos cert3xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert3xBaseOk : ∀ x ∈ cert3xBase, faithful cert3xPos cert3xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert3xWOk : btAll (fun x => faithful cert3xPos cert3xNeg x ∧ x.1 < 2^256) cert3xW := buildWiresBT_faithful cert3xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert3xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert3xG = cert3xG) cert3xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert3xSliceList : List (Option (Nat × Nat)) := []
def cert3xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert3xSliceList
lemma cert3xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert3xR cert3xG p.1 p.2) cert3xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert3xR cert3xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert3xEmpty : BT (List (List Nat)) := BT.empty
lemma cert3xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert3xG (3 - 1) xs.toFinset) cert3xEmpty := trivial
def cert3xBlock3_0Specs : List PoolSpec := []
def cert3xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert3xW cert3xR cert3xSlices cert3xBlock3_0Specs
def cert3xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert3xBlock3_0Ok : checkNodesBT cert3xW cert3xG cert3xMask cert3xBlock3_0Pools cert3xAutos cert3xEmpty 3 cert3xBlock3_0 = true := by decide +kernel
lemma cert3xBlock3_0Mem : ∀ ns ∈ cert3xBlock3_0, Impossible cert3xG 3 (nodeValsBT cert3xW ns).toFinset := checkNodesBT_mem (by decide) cert3xPairs cert3xWOk (buildPoolsBT_sound cert3xSlicesOk) cert3xAutosOk cert3xEmptyOk cert3xBlock3_0Ok
def cert3xNodes3 : List NodeSpec := cert3xBlock3_0
def cert3xBucket3 : BT (List (List Nat)) := buildBucketsBT cert3xW cert3xNodes3
lemma cert3xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert3xG 3 xs.toFinset) cert3xBucket3 := buildBucketsBT_of_mem cert3xBlock3_0Mem
lemma cert3xBound : Lower cert3xR cert3xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 4,2,18)]) (by decide +kernel) cert3xBucket3Ok (by decide +kernel)
def cert4xR : List Nat := varsOf 27
def cert4xG : Nat := 0xffcc8888ffcc8888ffcc8888ffcc8888ffcc8888ffcc8888ffcc8888ffcc8888
def cert4xPos : List Nat := [3,3,11,11,18,18,25]
def cert4xNeg : List Nat := [1,2,9,10,2,16,9]
def cert4xMask : Nat := fullMask 7
def cert4xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x4c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x70,0x20)]
def cert4xSteps : List (Nat × Nat × Nat) := []
def cert4xW : BT Decor := buildWiresBT 2 cert4xBase cert4xSteps
def cert4xAutoList : List (List (Nat × Nat)) := [[]]
def cert4xAutos : BT (List (Nat × Nat)) := btOfList 1 cert4xAutoList
lemma cert4xPairs : goodPairs cert4xG cert4xPos cert4xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert4xBaseOk : ∀ x ∈ cert4xBase, faithful cert4xPos cert4xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert4xWOk : btAll (fun x => faithful cert4xPos cert4xNeg x ∧ x.1 < 2^256) cert4xW := buildWiresBT_faithful cert4xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert4xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert4xG = cert4xG) cert4xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert4xSliceList : List (Option (Nat × Nat)) := []
def cert4xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert4xSliceList
lemma cert4xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert4xR cert4xG p.1 p.2) cert4xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert4xR cert4xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert4xEmpty : BT (List (List Nat)) := BT.empty
lemma cert4xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert4xG (3 - 1) xs.toFinset) cert4xEmpty := trivial
def cert4xBlock3_0Specs : List PoolSpec := []
def cert4xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert4xW cert4xR cert4xSlices cert4xBlock3_0Specs
def cert4xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert4xBlock3_0Ok : checkNodesBT cert4xW cert4xG cert4xMask cert4xBlock3_0Pools cert4xAutos cert4xEmpty 3 cert4xBlock3_0 = true := by decide +kernel
lemma cert4xBlock3_0Mem : ∀ ns ∈ cert4xBlock3_0, Impossible cert4xG 3 (nodeValsBT cert4xW ns).toFinset := checkNodesBT_mem (by decide) cert4xPairs cert4xWOk (buildPoolsBT_sound cert4xSlicesOk) cert4xAutosOk cert4xEmptyOk cert4xBlock3_0Ok
def cert4xNodes3 : List NodeSpec := cert4xBlock3_0
def cert4xBucket3 : BT (List (List Nat)) := buildBucketsBT cert4xW cert4xNodes3
lemma cert4xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert4xG 3 xs.toFinset) cert4xBucket3 := buildBucketsBT_of_mem cert4xBlock3_0Mem
lemma cert4xBound : Lower cert4xR cert4xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,16,24),(VAR 4,2,18)]) (by decide +kernel) cert4xBucket3Ok (by decide +kernel)
def cert5xR : List Nat := varsOf 29
def cert5xG : Nat := 0xffa0f0a0ffa0f0a0ffa0f0a0ffa0f0a0ffa0f0a0ffa0f0a0ffa0f0a0ffa0f0a0
def cert5xPos : List Nat := [5,5,12,12,21,21,25]
def cert5xNeg : List Nat := [1,4,4,8,17,20,17]
def cert5xMask : Nat := fullMask 7
def cert5xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x73,0x51),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x26),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x8),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x70,0x70)]
def cert5xSteps : List (Nat × Nat × Nat) := []
def cert5xW : BT Decor := buildWiresBT 2 cert5xBase cert5xSteps
def cert5xAutoList : List (List (Nat × Nat)) := [[]]
def cert5xAutos : BT (List (Nat × Nat)) := btOfList 1 cert5xAutoList
lemma cert5xPairs : goodPairs cert5xG cert5xPos cert5xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert5xBaseOk : ∀ x ∈ cert5xBase, faithful cert5xPos cert5xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert5xWOk : btAll (fun x => faithful cert5xPos cert5xNeg x ∧ x.1 < 2^256) cert5xW := buildWiresBT_faithful cert5xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert5xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert5xG = cert5xG) cert5xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert5xSliceList : List (Option (Nat × Nat)) := []
def cert5xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert5xSliceList
lemma cert5xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert5xR cert5xG p.1 p.2) cert5xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert5xR cert5xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert5xEmpty : BT (List (List Nat)) := BT.empty
lemma cert5xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert5xG (3 - 1) xs.toFinset) cert5xEmpty := trivial
def cert5xBlock3_0Specs : List PoolSpec := []
def cert5xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert5xW cert5xR cert5xSlices cert5xBlock3_0Specs
def cert5xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert5xBlock3_0Ok : checkNodesBT cert5xW cert5xG cert5xMask cert5xBlock3_0Pools cert5xAutos cert5xEmpty 3 cert5xBlock3_0 = true := by decide +kernel
lemma cert5xBlock3_0Mem : ∀ ns ∈ cert5xBlock3_0, Impossible cert5xG 3 (nodeValsBT cert5xW ns).toFinset := checkNodesBT_mem (by decide) cert5xPairs cert5xWOk (buildPoolsBT_sound cert5xSlicesOk) cert5xAutosOk cert5xEmptyOk cert5xBlock3_0Ok
def cert5xNodes3 : List NodeSpec := cert5xBlock3_0
def cert5xBucket3 : BT (List (List Nat)) := buildBucketsBT cert5xW cert5xNodes3
lemma cert5xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert5xG 3 xs.toFinset) cert5xBucket3 := buildBucketsBT_of_mem cert5xBlock3_0Mem
lemma cert5xBound : Lower cert5xR cert5xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,4,12),(VAR 4,8,24)]) (by decide +kernel) cert5xBucket3Ok (by decide +kernel)
def cert6xR : List Nat := varsOf 30
def cert6xG : Nat := 0xffccf000ffccf000ffccf000ffccf000ffccf000ffccf000ffccf000ffccf000
def cert6xPos : List Nat := [12,12,14,14,18,22,24,24]
def cert6xNeg : List Nat := [4,8,6,10,2,6,8,16]
def cert6xMask : Nat := fullMask 8
def cert6xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcf,0x4a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf0,0x80)]
def cert6xSteps : List (Nat × Nat × Nat) := []
def cert6xW : BT Decor := buildWiresBT 2 cert6xBase cert6xSteps
def cert6xAutoList : List (List (Nat × Nat)) := [[]]
def cert6xAutos : BT (List (Nat × Nat)) := btOfList 1 cert6xAutoList
lemma cert6xPairs : goodPairs cert6xG cert6xPos cert6xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert6xBaseOk : ∀ x ∈ cert6xBase, faithful cert6xPos cert6xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert6xWOk : btAll (fun x => faithful cert6xPos cert6xNeg x ∧ x.1 < 2^256) cert6xW := buildWiresBT_faithful cert6xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert6xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert6xG = cert6xG) cert6xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert6xSliceList : List (Option (Nat × Nat)) := []
def cert6xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert6xSliceList
lemma cert6xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert6xR cert6xG p.1 p.2) cert6xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert6xR cert6xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert6xEmpty : BT (List (List Nat)) := BT.empty
lemma cert6xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert6xG (3 - 1) xs.toFinset) cert6xEmpty := trivial
def cert6xBlock3_0Specs : List PoolSpec := []
def cert6xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert6xW cert6xR cert6xSlices cert6xBlock3_0Specs
def cert6xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert6xBlock3_0Ok : checkNodesBT cert6xW cert6xG cert6xMask cert6xBlock3_0Pools cert6xAutos cert6xEmpty 3 cert6xBlock3_0 = true := by decide +kernel
lemma cert6xBlock3_0Mem : ∀ ns ∈ cert6xBlock3_0, Impossible cert6xG 3 (nodeValsBT cert6xW ns).toFinset := checkNodesBT_mem (by decide) cert6xPairs cert6xWOk (buildPoolsBT_sound cert6xSlicesOk) cert6xAutosOk cert6xEmptyOk cert6xBlock3_0Ok
def cert6xNodes3 : List NodeSpec := cert6xBlock3_0
def cert6xBucket3 : BT (List (List Nat)) := buildBucketsBT cert6xW cert6xNodes3
lemma cert6xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert6xG 3 xs.toFinset) cert6xBucket3 := buildBucketsBT_of_mem cert6xBlock3_0Mem
lemma cert6xBound : Lower cert6xR cert6xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,2,18)]) (by decide +kernel) cert6xBucket3Ok (by decide +kernel)
def cert1xR : List Nat := varsOf 31
def cert1xG : Nat := 0xffecf8a8ffecf8a8ffecf8a8ffecf8a8ffecf8a8ffecf8a8ffecf8a8ffecf8a8
def cert1xPos : List Nat := [3,3,3,3,3,3,5,5,5,5,5,5,7,11,11,12,12,12,14,14,18,18,18,21,21,22,22,24,24,25,25]
def cert1xNeg : List Nat := [1,2,6,9,10,17,1,4,6,9,17,20,6,9,10,4,8,10,6,10,2,10,16,17,20,6,20,8,16,9,17]
def cert1xMask : Nat := fullMask 31
def cert1xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x61807fff,0x60802669),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x67c703f,0x23e5116),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x78f9fc0,0x7049984),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x780fe000,0x282b6218),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7ff00000,0x55c00c20)]
def cert1xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,2,7),(1,0,4),(3,1,9),(1,1,2),(3,0,11),(1,1,3),(2,13,4),(1,1,4),(1,2,3),(1,2,4),(3,3,17),(1,3,4)]
def cert1xW : BT Decor := buildWiresBT 5 cert1xBase cert1xSteps
def cert1xAutoList : List (List (Nat × Nat)) := [[]]
def cert1xAutos : BT (List (Nat × Nat)) := btOfList 1 cert1xAutoList
lemma cert1xPairs : goodPairs cert1xG cert1xPos cert1xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert1xBaseOk : ∀ x ∈ cert1xBase, faithful cert1xPos cert1xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert1xWOk : btAll (fun x => faithful cert1xPos cert1xNeg x ∧ x.1 < 2^256) cert1xW := buildWiresBT_faithful cert1xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert1xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert1xG = cert1xG) cert1xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert1xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 0,4),some (subcubeFast 8 0,4),some (subcubeFast 4 0,4),some (subcubeFast 2 0,4),some (subcubeFast 1 0,4)]
def cert1xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert1xSliceList
lemma cert1xSlice0 : Slice cert1xR cert1xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert1xSlice1 : Slice cert1xR cert1xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert1xSlice2 : Slice cert1xR cert1xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert1xSlice3 : Slice cert1xR cert1xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert5xR) (qGoal := cert5xG) (by decide +kernel) cert5xBound
lemma cert1xSlice4 : Slice cert1xR cert1xG (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert6xR) (qGoal := cert6xG) (by decide +kernel) cert6xBound
lemma cert1xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert1xR cert1xG p.1 p.2) cert1xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert1xR cert1xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert1xSlice0) (forall_cons (fun _ h => by cases h; exact cert1xSlice1) (forall_cons (fun _ h => by cases h; exact cert1xSlice2) (forall_cons (fun _ h => by cases h; exact cert1xSlice3) (forall_cons (fun _ h => by cases h; exact cert1xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert1xEmpty : BT (List (List Nat)) := BT.empty
lemma cert1xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG (4 - 1) xs.toFinset) cert1xEmpty := trivial
def cert1xBlock4_0Specs : List PoolSpec := []
def cert1xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock4_0Specs
def cert1xBlock4_0 : List NodeSpec := [([14,0,1,2,3],[],[]),([18,0,1,2,4],[],[]),([8,0,1,3,4],[],[])]
lemma cert1xBlock4_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock4_0Pools cert1xAutos cert1xEmpty 4 cert1xBlock4_0 = true := by decide +kernel
lemma cert1xBlock4_0Mem : ∀ ns ∈ cert1xBlock4_0, Impossible cert1xG 4 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xEmptyOk cert1xBlock4_0Ok
def cert1xBlock4_1Specs : List PoolSpec := []
def cert1xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock4_1Specs
def cert1xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([12,1,2,3,4],[],[])]
lemma cert1xBlock4_1Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock4_1Pools cert1xAutos cert1xEmpty 4 cert1xBlock4_1 = true := by decide +kernel
lemma cert1xBlock4_1Mem : ∀ ns ∈ cert1xBlock4_1, Impossible cert1xG 4 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xEmptyOk cert1xBlock4_1Ok
def cert1xNodes4 : List NodeSpec := cert1xBlock4_0 ++ cert1xBlock4_1
def cert1xBucket4 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes4
lemma cert1xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 4 xs.toFinset) cert1xBucket4 := buildBucketsBT_of_mem (forall_append cert1xBlock4_0Mem cert1xBlock4_1Mem)
def cert1xBlock5_0Specs : List PoolSpec := [(4,[])]
def cert1xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock5_0Specs
def cert1xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[],[]),([0,1,2,11,3,4],[0],[0])]
lemma cert1xBlock5_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock5_0Pools cert1xAutos cert1xBucket4 5 cert1xBlock5_0 = true := by decide +kernel
lemma cert1xBlock5_0Mem : ∀ ns ∈ cert1xBlock5_0, Impossible cert1xG 5 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket4Ok cert1xBlock5_0Ok
def cert1xBlock5_1Specs : List PoolSpec := [(2,[]),(0,[])]
def cert1xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock5_1Specs
def cert1xBlock5_1 : List NodeSpec := [([0,1,2,3,7,4],[0],[0]),([0,1,2,3,13,4],[1],[0]),([0,1,2,3,16,4],[],[])]
lemma cert1xBlock5_1Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock5_1Pools cert1xAutos cert1xBucket4 5 cert1xBlock5_1 = true := by decide +kernel
lemma cert1xBlock5_1Mem : ∀ ns ∈ cert1xBlock5_1, Impossible cert1xG 5 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket4Ok cert1xBlock5_1Ok
def cert1xBlock5_2Specs : List PoolSpec := [(3,[]),(1,[])]
def cert1xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock5_2Specs
def cert1xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[1],[0])]
lemma cert1xBlock5_2Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock5_2Pools cert1xAutos cert1xBucket4 5 cert1xBlock5_2 = true := by decide +kernel
lemma cert1xBlock5_2Mem : ∀ ns ∈ cert1xBlock5_2, Impossible cert1xG 5 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket4Ok cert1xBlock5_2Ok
def cert1xBlock5_3Specs : List PoolSpec := []
def cert1xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock5_3Specs
def cert1xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert1xBlock5_3Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock5_3Pools cert1xAutos cert1xBucket4 5 cert1xBlock5_3 = true := by decide +kernel
lemma cert1xBlock5_3Mem : ∀ ns ∈ cert1xBlock5_3, Impossible cert1xG 5 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket4Ok cert1xBlock5_3Ok
def cert1xNodes5 : List NodeSpec := cert1xBlock5_0 ++ cert1xBlock5_1 ++ cert1xBlock5_2 ++ cert1xBlock5_3
def cert1xBucket5 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes5
lemma cert1xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 5 xs.toFinset) cert1xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert1xBlock5_0Mem cert1xBlock5_1Mem) cert1xBlock5_2Mem) cert1xBlock5_3Mem)
def cert1xBlock6_0Specs : List PoolSpec := [(2,[]),(3,[]),(4,[]),(0,[]),(1,[])]
def cert1xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert1xW cert1xR cert1xSlices cert1xBlock6_0Specs
def cert1xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert1xBlock6_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock6_0Pools cert1xAutos cert1xBucket5 6 cert1xBlock6_0 = true := by decide +kernel
lemma cert1xBlock6_0Mem : ∀ ns ∈ cert1xBlock6_0, Impossible cert1xG 6 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket5Ok cert1xBlock6_0Ok
def cert1xNodes6 : List NodeSpec := cert1xBlock6_0
def cert1xBucket6 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes6
lemma cert1xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 6 xs.toFinset) cert1xBucket6 := buildBucketsBT_of_mem cert1xBlock6_0Mem
lemma cert1xBound : Lower cert1xR cert1xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12),(VAR 4,2,18)]) (by decide +kernel) cert1xBucket6Ok (by decide +kernel)
def cert8xR : List Nat := varsOf 99
def cert8xG : Nat := 0xffffffff88888888aaaaaaaa88888888ffffffff88888888aaaaaaaa88888888
def cert8xPos : List Nat := [3,3,33,33,67,67,98]
def cert8xNeg : List Nat := [1,2,1,32,65,66,66]
def cert8xMask : Nat := fullMask 7
def cert8xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert8xSteps : List (Nat × Nat × Nat) := []
def cert8xW : BT Decor := buildWiresBT 2 cert8xBase cert8xSteps
def cert8xAutoList : List (List (Nat × Nat)) := [[]]
def cert8xAutos : BT (List (Nat × Nat)) := btOfList 1 cert8xAutoList
lemma cert8xPairs : goodPairs cert8xG cert8xPos cert8xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert8xBaseOk : ∀ x ∈ cert8xBase, faithful cert8xPos cert8xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert8xWOk : btAll (fun x => faithful cert8xPos cert8xNeg x ∧ x.1 < 2^256) cert8xW := buildWiresBT_faithful cert8xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert8xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert8xG = cert8xG) cert8xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert8xSliceList : List (Option (Nat × Nat)) := []
def cert8xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert8xSliceList
lemma cert8xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert8xR cert8xG p.1 p.2) cert8xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert8xR cert8xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert8xEmpty : BT (List (List Nat)) := BT.empty
lemma cert8xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert8xG (3 - 1) xs.toFinset) cert8xEmpty := trivial
def cert8xBlock3_0Specs : List PoolSpec := []
def cert8xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert8xW cert8xR cert8xSlices cert8xBlock3_0Specs
def cert8xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert8xBlock3_0Ok : checkNodesBT cert8xW cert8xG cert8xMask cert8xBlock3_0Pools cert8xAutos cert8xEmpty 3 cert8xBlock3_0 = true := by decide +kernel
lemma cert8xBlock3_0Mem : ∀ ns ∈ cert8xBlock3_0, Impossible cert8xG 3 (nodeValsBT cert8xW ns).toFinset := checkNodesBT_mem (by decide) cert8xPairs cert8xWOk (buildPoolsBT_sound cert8xSlicesOk) cert8xAutosOk cert8xEmptyOk cert8xBlock3_0Ok
def cert8xNodes3 : List NodeSpec := cert8xBlock3_0
def cert8xBucket3 : BT (List (List Nat)) := buildBucketsBT cert8xW cert8xNodes3
lemma cert8xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert8xG 3 xs.toFinset) cert8xBucket3 := buildBucketsBT_of_mem cert8xBlock3_0Mem
lemma cert8xBound : Lower cert8xR cert8xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert8xBucket3Ok (by decide +kernel)
def cert9xR : List Nat := varsOf 163
def cert9xG : Nat := 0xeeeeeeeecccccccceeeeeeeeccccccccaaaaaaaa88888888aaaaaaaa88888888
def cert9xPos : List Nat := [3,3,33,33,161,161,162]
def cert9xNeg : List Nat := [1,2,1,32,129,160,160]
def cert9xMask : Nat := fullMask 7
def cert9xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x43,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert9xSteps : List (Nat × Nat × Nat) := []
def cert9xW : BT Decor := buildWiresBT 2 cert9xBase cert9xSteps
def cert9xAutoList : List (List (Nat × Nat)) := [[]]
def cert9xAutos : BT (List (Nat × Nat)) := btOfList 1 cert9xAutoList
lemma cert9xPairs : goodPairs cert9xG cert9xPos cert9xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert9xBaseOk : ∀ x ∈ cert9xBase, faithful cert9xPos cert9xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert9xWOk : btAll (fun x => faithful cert9xPos cert9xNeg x ∧ x.1 < 2^256) cert9xW := buildWiresBT_faithful cert9xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert9xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert9xG = cert9xG) cert9xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert9xSliceList : List (Option (Nat × Nat)) := []
def cert9xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert9xSliceList
lemma cert9xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert9xR cert9xG p.1 p.2) cert9xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert9xR cert9xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert9xEmpty : BT (List (List Nat)) := BT.empty
lemma cert9xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert9xG (3 - 1) xs.toFinset) cert9xEmpty := trivial
def cert9xBlock3_0Specs : List PoolSpec := []
def cert9xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert9xW cert9xR cert9xSlices cert9xBlock3_0Specs
def cert9xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert9xBlock3_0Ok : checkNodesBT cert9xW cert9xG cert9xMask cert9xBlock3_0Pools cert9xAutos cert9xEmpty 3 cert9xBlock3_0 = true := by decide +kernel
lemma cert9xBlock3_0Mem : ∀ ns ∈ cert9xBlock3_0, Impossible cert9xG 3 (nodeValsBT cert9xW ns).toFinset := checkNodesBT_mem (by decide) cert9xPairs cert9xWOk (buildPoolsBT_sound cert9xSlicesOk) cert9xAutosOk cert9xEmptyOk cert9xBlock3_0Ok
def cert9xNodes3 : List NodeSpec := cert9xBlock3_0
def cert9xBucket3 : BT (List (List Nat)) := buildBucketsBT cert9xW cert9xNodes3
lemma cert9xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert9xG 3 xs.toFinset) cert9xBucket3 := buildBucketsBT_of_mem cert9xBlock3_0Mem
lemma cert9xBound : Lower cert9xR cert9xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,1,33),(VAR 7,2,130)]) (by decide +kernel) cert9xBucket3Ok (by decide +kernel)
def cert10xR : List Nat := varsOf 195
def cert10xG : Nat := 0xffffffffffffffffcccccccccccccccc88888888888888888888888888888888
def cert10xPos : List Nat := [3,3,67,67,130,130,193]
def cert10xNeg : List Nat := [1,2,65,66,2,128,65]
def cert10xMask : Nat := fullMask 7
def cert10xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert10xSteps : List (Nat × Nat × Nat) := []
def cert10xW : BT Decor := buildWiresBT 2 cert10xBase cert10xSteps
def cert10xAutoList : List (List (Nat × Nat)) := [[]]
def cert10xAutos : BT (List (Nat × Nat)) := btOfList 1 cert10xAutoList
lemma cert10xPairs : goodPairs cert10xG cert10xPos cert10xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert10xBaseOk : ∀ x ∈ cert10xBase, faithful cert10xPos cert10xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert10xWOk : btAll (fun x => faithful cert10xPos cert10xNeg x ∧ x.1 < 2^256) cert10xW := buildWiresBT_faithful cert10xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert10xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert10xG = cert10xG) cert10xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert10xSliceList : List (Option (Nat × Nat)) := []
def cert10xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert10xSliceList
lemma cert10xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert10xR cert10xG p.1 p.2) cert10xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert10xR cert10xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert10xEmpty : BT (List (List Nat)) := BT.empty
lemma cert10xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert10xG (3 - 1) xs.toFinset) cert10xEmpty := trivial
def cert10xBlock3_0Specs : List PoolSpec := []
def cert10xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert10xW cert10xR cert10xSlices cert10xBlock3_0Specs
def cert10xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert10xBlock3_0Ok : checkNodesBT cert10xW cert10xG cert10xMask cert10xBlock3_0Pools cert10xAutos cert10xEmpty 3 cert10xBlock3_0 = true := by decide +kernel
lemma cert10xBlock3_0Mem : ∀ ns ∈ cert10xBlock3_0, Impossible cert10xG 3 (nodeValsBT cert10xW ns).toFinset := checkNodesBT_mem (by decide) cert10xPairs cert10xWOk (buildPoolsBT_sound cert10xSlicesOk) cert10xAutosOk cert10xEmptyOk cert10xBlock3_0Ok
def cert10xNodes3 : List NodeSpec := cert10xBlock3_0
def cert10xBucket3 : BT (List (List Nat)) := buildBucketsBT cert10xW cert10xNodes3
lemma cert10xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert10xG 3 xs.toFinset) cert10xBucket3 := buildBucketsBT_of_mem cert10xBlock3_0Mem
lemma cert10xBound : Lower cert10xR cert10xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert10xBucket3Ok (by decide +kernel)
def cert11xR : List Nat := varsOf 225
def cert11xG : Nat := 0xffffffffffffffffaaaaaaaa00000000ffffffff00000000aaaaaaaa00000000
def cert11xPos : List Nat := [33,33,96,96,161,161,193]
def cert11xNeg : List Nat := [1,32,32,64,129,160,129]
def cert11xMask : Nat := fullMask 7
def cert11xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x73,0x51),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f,0x26),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert11xSteps : List (Nat × Nat × Nat) := []
def cert11xW : BT Decor := buildWiresBT 2 cert11xBase cert11xSteps
def cert11xAutoList : List (List (Nat × Nat)) := [[]]
def cert11xAutos : BT (List (Nat × Nat)) := btOfList 1 cert11xAutoList
lemma cert11xPairs : goodPairs cert11xG cert11xPos cert11xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert11xBaseOk : ∀ x ∈ cert11xBase, faithful cert11xPos cert11xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert11xWOk : btAll (fun x => faithful cert11xPos cert11xNeg x ∧ x.1 < 2^256) cert11xW := buildWiresBT_faithful cert11xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert11xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert11xG = cert11xG) cert11xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert11xSliceList : List (Option (Nat × Nat)) := []
def cert11xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert11xSliceList
lemma cert11xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert11xR cert11xG p.1 p.2) cert11xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert11xR cert11xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert11xEmpty : BT (List (List Nat)) := BT.empty
lemma cert11xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert11xG (3 - 1) xs.toFinset) cert11xEmpty := trivial
def cert11xBlock3_0Specs : List PoolSpec := []
def cert11xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert11xW cert11xR cert11xSlices cert11xBlock3_0Specs
def cert11xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert11xBlock3_0Ok : checkNodesBT cert11xW cert11xG cert11xMask cert11xBlock3_0Pools cert11xAutos cert11xEmpty 3 cert11xBlock3_0 = true := by decide +kernel
lemma cert11xBlock3_0Mem : ∀ ns ∈ cert11xBlock3_0, Impossible cert11xG 3 (nodeValsBT cert11xW ns).toFinset := checkNodesBT_mem (by decide) cert11xPairs cert11xWOk (buildPoolsBT_sound cert11xSlicesOk) cert11xAutosOk cert11xEmptyOk cert11xBlock3_0Ok
def cert11xNodes3 : List NodeSpec := cert11xBlock3_0
def cert11xBucket3 : BT (List (List Nat)) := buildBucketsBT cert11xW cert11xNodes3
lemma cert11xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert11xG 3 xs.toFinset) cert11xBucket3 := buildBucketsBT_of_mem cert11xBlock3_0Mem
lemma cert11xBound : Lower cert11xR cert11xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,64,192)]) (by decide +kernel) cert11xBucket3Ok (by decide +kernel)
def cert12xR : List Nat := varsOf 226
def cert12xG : Nat := 0xffffffffffffffffccccccccccccccccffffffff000000000000000000000000
def cert12xPos : List Nat := [96,96,98,98,130,162,192,192]
def cert12xNeg : List Nat := [32,64,34,66,2,34,64,128]
def cert12xMask : Nat := fullMask 8
def cert12xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x2f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert12xSteps : List (Nat × Nat × Nat) := []
def cert12xW : BT Decor := buildWiresBT 2 cert12xBase cert12xSteps
def cert12xAutoList : List (List (Nat × Nat)) := [[]]
def cert12xAutos : BT (List (Nat × Nat)) := btOfList 1 cert12xAutoList
lemma cert12xPairs : goodPairs cert12xG cert12xPos cert12xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert12xBaseOk : ∀ x ∈ cert12xBase, faithful cert12xPos cert12xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert12xWOk : btAll (fun x => faithful cert12xPos cert12xNeg x ∧ x.1 < 2^256) cert12xW := buildWiresBT_faithful cert12xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert12xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert12xG = cert12xG) cert12xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert12xSliceList : List (Option (Nat × Nat)) := []
def cert12xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert12xSliceList
lemma cert12xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert12xR cert12xG p.1 p.2) cert12xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert12xR cert12xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert12xEmpty : BT (List (List Nat)) := BT.empty
lemma cert12xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert12xG (3 - 1) xs.toFinset) cert12xEmpty := trivial
def cert12xBlock3_0Specs : List PoolSpec := []
def cert12xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert12xW cert12xR cert12xSlices cert12xBlock3_0Specs
def cert12xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert12xBlock3_0Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock3_0Pools cert12xAutos cert12xEmpty 3 cert12xBlock3_0 = true := by decide +kernel
lemma cert12xBlock3_0Mem : ∀ ns ∈ cert12xBlock3_0, Impossible cert12xG 3 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xEmptyOk cert12xBlock3_0Ok
def cert12xNodes3 : List NodeSpec := cert12xBlock3_0
def cert12xBucket3 : BT (List (List Nat)) := buildBucketsBT cert12xW cert12xNodes3
lemma cert12xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert12xG 3 xs.toFinset) cert12xBucket3 := buildBucketsBT_of_mem cert12xBlock3_0Mem
lemma cert12xBound : Lower cert12xR cert12xG 4 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert12xBucket3Ok (by decide +kernel)
def cert7xR : List Nat := varsOf 227
def cert7xG : Nat := 0xffffffffffffffffeeeeeeeeccccccccffffffff88888888aaaaaaaa88888888
def cert7xPos : List Nat := [3,3,3,3,3,3,33,33,33,33,33,33,35,67,67,96,96,96,98,98,130,130,130,161,161,162,162,192,192,193,193]
def cert7xNeg : List Nat := [1,2,34,65,66,129,1,32,34,65,129,160,34,65,66,32,64,66,34,66,2,66,128,129,160,34,160,64,128,65,129]
def cert7xMask : Nat := fullMask 31
def cert7xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x61807fff,0x60802669),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x67c703f,0x23e5116),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78f9fc0,0x7049984),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x780fe000,0x282b6218),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff00000,0x55c00c20)]
def cert7xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,2,7),(1,0,4),(3,1,9),(1,1,2),(3,0,11),(1,1,3),(2,13,4),(1,1,4),(1,2,3),(1,2,4),(3,3,17),(1,3,4)]
def cert7xW : BT Decor := buildWiresBT 5 cert7xBase cert7xSteps
def cert7xAutoList : List (List (Nat × Nat)) := [[]]
def cert7xAutos : BT (List (Nat × Nat)) := btOfList 1 cert7xAutoList
lemma cert7xPairs : goodPairs cert7xG cert7xPos cert7xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert7xBaseOk : ∀ x ∈ cert7xBase, faithful cert7xPos cert7xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert7xWOk : btAll (fun x => faithful cert7xPos cert7xNeg x ∧ x.1 < 2^256) cert7xW := buildWiresBT_faithful cert7xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert7xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert7xG = cert7xG) cert7xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert7xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 2 0,4),some (subcubeFast 1 0,4)]
def cert7xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert7xSliceList
lemma cert7xSlice0 : Slice cert7xR cert7xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert7xSlice1 : Slice cert7xR cert7xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert7xSlice2 : Slice cert7xR cert7xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert10xR) (qGoal := cert10xG) (by decide +kernel) cert10xBound
lemma cert7xSlice3 : Slice cert7xR cert7xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert7xSlice4 : Slice cert7xR cert7xG (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert12xR) (qGoal := cert12xG) (by decide +kernel) cert12xBound
lemma cert7xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert7xR cert7xG p.1 p.2) cert7xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert7xR cert7xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert7xSlice0) (forall_cons (fun _ h => by cases h; exact cert7xSlice1) (forall_cons (fun _ h => by cases h; exact cert7xSlice2) (forall_cons (fun _ h => by cases h; exact cert7xSlice3) (forall_cons (fun _ h => by cases h; exact cert7xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert7xEmpty : BT (List (List Nat)) := BT.empty
lemma cert7xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG (4 - 1) xs.toFinset) cert7xEmpty := trivial
def cert7xBlock4_0Specs : List PoolSpec := []
def cert7xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock4_0Specs
def cert7xBlock4_0 : List NodeSpec := [([14,0,1,2,3],[],[]),([18,0,1,2,4],[],[]),([8,0,1,3,4],[],[])]
lemma cert7xBlock4_0Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock4_0Pools cert7xAutos cert7xEmpty 4 cert7xBlock4_0 = true := by decide +kernel
lemma cert7xBlock4_0Mem : ∀ ns ∈ cert7xBlock4_0, Impossible cert7xG 4 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xEmptyOk cert7xBlock4_0Ok
def cert7xBlock4_1Specs : List PoolSpec := []
def cert7xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock4_1Specs
def cert7xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([12,1,2,3,4],[],[])]
lemma cert7xBlock4_1Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock4_1Pools cert7xAutos cert7xEmpty 4 cert7xBlock4_1 = true := by decide +kernel
lemma cert7xBlock4_1Mem : ∀ ns ∈ cert7xBlock4_1, Impossible cert7xG 4 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xEmptyOk cert7xBlock4_1Ok
def cert7xNodes4 : List NodeSpec := cert7xBlock4_0 ++ cert7xBlock4_1
def cert7xBucket4 : BT (List (List Nat)) := buildBucketsBT cert7xW cert7xNodes4
lemma cert7xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG 4 xs.toFinset) cert7xBucket4 := buildBucketsBT_of_mem (forall_append cert7xBlock4_0Mem cert7xBlock4_1Mem)
def cert7xBlock5_0Specs : List PoolSpec := [(4,[])]
def cert7xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock5_0Specs
def cert7xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[],[]),([0,1,2,11,3,4],[0],[0])]
lemma cert7xBlock5_0Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock5_0Pools cert7xAutos cert7xBucket4 5 cert7xBlock5_0 = true := by decide +kernel
lemma cert7xBlock5_0Mem : ∀ ns ∈ cert7xBlock5_0, Impossible cert7xG 5 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xBucket4Ok cert7xBlock5_0Ok
def cert7xBlock5_1Specs : List PoolSpec := [(2,[]),(0,[])]
def cert7xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock5_1Specs
def cert7xBlock5_1 : List NodeSpec := [([0,1,2,3,7,4],[0],[0]),([0,1,2,3,13,4],[1],[0]),([0,1,2,3,16,4],[],[])]
lemma cert7xBlock5_1Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock5_1Pools cert7xAutos cert7xBucket4 5 cert7xBlock5_1 = true := by decide +kernel
lemma cert7xBlock5_1Mem : ∀ ns ∈ cert7xBlock5_1, Impossible cert7xG 5 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xBucket4Ok cert7xBlock5_1Ok
def cert7xBlock5_2Specs : List PoolSpec := [(3,[]),(1,[])]
def cert7xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock5_2Specs
def cert7xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[1],[0])]
lemma cert7xBlock5_2Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock5_2Pools cert7xAutos cert7xBucket4 5 cert7xBlock5_2 = true := by decide +kernel
lemma cert7xBlock5_2Mem : ∀ ns ∈ cert7xBlock5_2, Impossible cert7xG 5 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xBucket4Ok cert7xBlock5_2Ok
def cert7xBlock5_3Specs : List PoolSpec := []
def cert7xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock5_3Specs
def cert7xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert7xBlock5_3Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock5_3Pools cert7xAutos cert7xBucket4 5 cert7xBlock5_3 = true := by decide +kernel
lemma cert7xBlock5_3Mem : ∀ ns ∈ cert7xBlock5_3, Impossible cert7xG 5 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xBucket4Ok cert7xBlock5_3Ok
def cert7xNodes5 : List NodeSpec := cert7xBlock5_0 ++ cert7xBlock5_1 ++ cert7xBlock5_2 ++ cert7xBlock5_3
def cert7xBucket5 : BT (List (List Nat)) := buildBucketsBT cert7xW cert7xNodes5
lemma cert7xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG 5 xs.toFinset) cert7xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert7xBlock5_0Mem cert7xBlock5_1Mem) cert7xBlock5_2Mem) cert7xBlock5_3Mem)
def cert7xBlock6_0Specs : List PoolSpec := [(2,[]),(3,[]),(4,[]),(0,[]),(1,[])]
def cert7xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert7xW cert7xR cert7xSlices cert7xBlock6_0Specs
def cert7xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert7xBlock6_0Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock6_0Pools cert7xAutos cert7xBucket5 6 cert7xBlock6_0 = true := by decide +kernel
lemma cert7xBlock6_0Mem : ∀ ns ∈ cert7xBlock6_0, Impossible cert7xG 6 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xBucket5Ok cert7xBlock6_0Ok
def cert7xNodes6 : List NodeSpec := cert7xBlock6_0
def cert7xBucket6 : BT (List (List Nat)) := buildBucketsBT cert7xW cert7xNodes6
lemma cert7xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG 6 xs.toFinset) cert7xBucket6 := buildBucketsBT_of_mem cert7xBlock6_0Mem
lemma cert7xBound : Lower cert7xR cert7xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert7xBucket6Ok (by decide +kernel)
def cert14xR : List Nat := varsOf 45
def cert14xG : Nat := 0xfaaafaaaf0a0f0a0faaafaaaf0a0f0a0faaafaaaf0a0f0a0faaafaaaf0a0f0a0
def cert14xPos : List Nat := [5,5,12,33,41,41,44]
def cert14xNeg : List Nat := [1,4,8,1,9,40,40]
def cert14xMask : Nat := fullMask 7
def cert14xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3b,0x19),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x47,0x2),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x74,0x74),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78,0x60)]
def cert14xSteps : List (Nat × Nat × Nat) := []
def cert14xW : BT Decor := buildWiresBT 2 cert14xBase cert14xSteps
def cert14xAutoList : List (List (Nat × Nat)) := [[]]
def cert14xAutos : BT (List (Nat × Nat)) := btOfList 1 cert14xAutoList
lemma cert14xPairs : goodPairs cert14xG cert14xPos cert14xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert14xBaseOk : ∀ x ∈ cert14xBase, faithful cert14xPos cert14xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert14xWOk : btAll (fun x => faithful cert14xPos cert14xNeg x ∧ x.1 < 2^256) cert14xW := buildWiresBT_faithful cert14xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert14xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert14xG = cert14xG) cert14xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert14xSliceList : List (Option (Nat × Nat)) := []
def cert14xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert14xSliceList
lemma cert14xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert14xR cert14xG p.1 p.2) cert14xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert14xR cert14xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert14xEmpty : BT (List (List Nat)) := BT.empty
lemma cert14xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert14xG (3 - 1) xs.toFinset) cert14xEmpty := trivial
def cert14xBlock3_0Specs : List PoolSpec := []
def cert14xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert14xW cert14xR cert14xSlices cert14xBlock3_0Specs
def cert14xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert14xBlock3_0Ok : checkNodesBT cert14xW cert14xG cert14xMask cert14xBlock3_0Pools cert14xAutos cert14xEmpty 3 cert14xBlock3_0 = true := by decide +kernel
lemma cert14xBlock3_0Mem : ∀ ns ∈ cert14xBlock3_0, Impossible cert14xG 3 (nodeValsBT cert14xW ns).toFinset := checkNodesBT_mem (by decide) cert14xPairs cert14xWOk (buildPoolsBT_sound cert14xSlicesOk) cert14xAutosOk cert14xEmptyOk cert14xBlock3_0Ok
def cert14xNodes3 : List NodeSpec := cert14xBlock3_0
def cert14xBucket3 : BT (List (List Nat)) := buildBucketsBT cert14xW cert14xNodes3
lemma cert14xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert14xG 3 xs.toFinset) cert14xBucket3 := buildBucketsBT_of_mem cert14xBlock3_0Mem
lemma cert14xBound : Lower cert14xR cert14xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,4,12),(VAR 5,1,33)]) (by decide +kernel) cert14xBucket3Ok (by decide +kernel)
def cert15xR : List Nat := varsOf 101
def cert15xG : Nat := 0xffffffffa0a0a0a0aaaaaaaaa0a0a0a0ffffffffa0a0a0a0aaaaaaaaa0a0a0a0
def cert15xPos : List Nat := [5,5,33,33,69,69,100]
def cert15xNeg : List Nat := [1,4,1,32,65,68,68]
def cert15xMask : Nat := fullMask 7
def cert15xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert15xSteps : List (Nat × Nat × Nat) := []
def cert15xW : BT Decor := buildWiresBT 2 cert15xBase cert15xSteps
def cert15xAutoList : List (List (Nat × Nat)) := [[]]
def cert15xAutos : BT (List (Nat × Nat)) := btOfList 1 cert15xAutoList
lemma cert15xPairs : goodPairs cert15xG cert15xPos cert15xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert15xBaseOk : ∀ x ∈ cert15xBase, faithful cert15xPos cert15xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert15xWOk : btAll (fun x => faithful cert15xPos cert15xNeg x ∧ x.1 < 2^256) cert15xW := buildWiresBT_faithful cert15xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert15xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert15xG = cert15xG) cert15xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert15xSliceList : List (Option (Nat × Nat)) := []
def cert15xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert15xSliceList
lemma cert15xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert15xR cert15xG p.1 p.2) cert15xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert15xR cert15xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert15xEmpty : BT (List (List Nat)) := BT.empty
lemma cert15xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert15xG (3 - 1) xs.toFinset) cert15xEmpty := trivial
def cert15xBlock3_0Specs : List PoolSpec := []
def cert15xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert15xW cert15xR cert15xSlices cert15xBlock3_0Specs
def cert15xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert15xBlock3_0Ok : checkNodesBT cert15xW cert15xG cert15xMask cert15xBlock3_0Pools cert15xAutos cert15xEmpty 3 cert15xBlock3_0 = true := by decide +kernel
lemma cert15xBlock3_0Mem : ∀ ns ∈ cert15xBlock3_0, Impossible cert15xG 3 (nodeValsBT cert15xW ns).toFinset := checkNodesBT_mem (by decide) cert15xPairs cert15xWOk (buildPoolsBT_sound cert15xSlicesOk) cert15xAutosOk cert15xEmptyOk cert15xBlock3_0Ok
def cert15xNodes3 : List NodeSpec := cert15xBlock3_0
def cert15xBucket3 : BT (List (List Nat)) := buildBucketsBT cert15xW cert15xNodes3
lemma cert15xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert15xG 3 xs.toFinset) cert15xBucket3 := buildBucketsBT_of_mem cert15xBlock3_0Mem
lemma cert15xBound : Lower cert15xR cert15xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert15xBucket3Ok (by decide +kernel)
def cert13xR : List Nat := varsOf 125
def cert13xG : Nat := 0xffffffffffa0f0a0ffaafaaaffa0f0a0ffffffffffa0f0a0ffaafaaaffa0f0a0
def cert13xPos : List Nat := [5,5,12,12,21,21,24,25,25,33,33,41,41,44,44,49,56,69,69,76,88,96,96,100,100,104,112]
def cert13xNeg : List Nat := [1,4,4,8,17,20,8,9,17,1,32,9,40,36,40,17,40,65,68,68,72,32,64,36,68,40,48]
def cert13xMask : Nat := fullMask 27
def cert13xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x69fb3,0x28b91),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x18e603f,0x18c2026),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x21979cc,0x21158c8),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x41181f0,0x4008130),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e1fe00,0x6a17400),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fe0000,0x15e0000)]
def cert13xSteps : List (Nat × Nat × Nat) := []
def cert13xW : BT Decor := buildWiresBT 3 cert13xBase cert13xSteps
def cert13xAutoList : List (List (Nat × Nat)) := [[]]
def cert13xAutos : BT (List (Nat × Nat)) := btOfList 1 cert13xAutoList
lemma cert13xPairs : goodPairs cert13xG cert13xPos cert13xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert13xBaseOk : ∀ x ∈ cert13xBase, faithful cert13xPos cert13xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert13xWOk : btAll (fun x => faithful cert13xPos cert13xNeg x ∧ x.1 < 2^256) cert13xW := buildWiresBT_faithful cert13xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert13xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert13xG = cert13xG) cert13xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert13xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 80 0,4),some (subcubeFast 32 64,4),some (subcubeFast 8 16,4)]
def cert13xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert13xSliceList
lemma cert13xSlice0 : Slice cert13xR cert13xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert13xSlice1 : Slice cert13xR cert13xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert5xR) (qGoal := cert5xG) (by decide +kernel) cert5xBound
lemma cert13xSlice2 : Slice cert13xR cert13xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert13xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert13xR cert13xG p.1 p.2) cert13xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert13xR cert13xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert13xSlice0) (forall_cons (fun _ h => by cases h; exact cert13xSlice1) (forall_cons (fun _ h => by cases h; exact cert13xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert13xEmpty : BT (List (List Nat)) := BT.empty
lemma cert13xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert13xG (6 - 1) xs.toFinset) cert13xEmpty := trivial
def cert13xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert13xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert13xW cert13xR cert13xSlices cert13xBlock6_0Specs
def cert13xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert13xBlock6_0Ok : checkNodesBT cert13xW cert13xG cert13xMask cert13xBlock6_0Pools cert13xAutos cert13xEmpty 6 cert13xBlock6_0 = true := by decide +kernel
lemma cert13xBlock6_0Mem : ∀ ns ∈ cert13xBlock6_0, Impossible cert13xG 6 (nodeValsBT cert13xW ns).toFinset := checkNodesBT_mem (by decide) cert13xPairs cert13xWOk (buildPoolsBT_sound cert13xSlicesOk) cert13xAutosOk cert13xEmptyOk cert13xBlock6_0Ok
def cert13xNodes6 : List NodeSpec := cert13xBlock6_0
def cert13xBucket6 : BT (List (List Nat)) := buildBucketsBT cert13xW cert13xNodes6
lemma cert13xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert13xG 6 xs.toFinset) cert13xBucket6 := buildBucketsBT_of_mem cert13xBlock6_0Mem
lemma cert13xBound : Lower cert13xR cert13xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,4,12),(VAR 4,8,24),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert13xBucket6Ok (by decide +kernel)
def cert17xR : List Nat := varsOf 154
def cert17xG : Nat := 0xffccccccffccccccffccccccffccccccffcc0000ffcc0000ffcc0000ffcc0000
def cert17xPos : List Nat := [18,18,24,130,138,138,152]
def cert17xNeg : List Nat := [2,16,8,2,10,136,136]
def cert17xMask : Nat := fullMask 7
def cert17xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3b,0x19),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x74,0x74),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x47,0x2),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x78,0x60)]
def cert17xSteps : List (Nat × Nat × Nat) := []
def cert17xW : BT Decor := buildWiresBT 2 cert17xBase cert17xSteps
def cert17xAutoList : List (List (Nat × Nat)) := [[]]
def cert17xAutos : BT (List (Nat × Nat)) := btOfList 1 cert17xAutoList
lemma cert17xPairs : goodPairs cert17xG cert17xPos cert17xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert17xBaseOk : ∀ x ∈ cert17xBase, faithful cert17xPos cert17xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert17xWOk : btAll (fun x => faithful cert17xPos cert17xNeg x ∧ x.1 < 2^256) cert17xW := buildWiresBT_faithful cert17xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert17xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert17xG = cert17xG) cert17xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert17xSliceList : List (Option (Nat × Nat)) := []
def cert17xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert17xSliceList
lemma cert17xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert17xR cert17xG p.1 p.2) cert17xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert17xR cert17xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert17xEmpty : BT (List (List Nat)) := BT.empty
lemma cert17xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert17xG (3 - 1) xs.toFinset) cert17xEmpty := trivial
def cert17xBlock3_0Specs : List PoolSpec := []
def cert17xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert17xW cert17xR cert17xSlices cert17xBlock3_0Specs
def cert17xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert17xBlock3_0Ok : checkNodesBT cert17xW cert17xG cert17xMask cert17xBlock3_0Pools cert17xAutos cert17xEmpty 3 cert17xBlock3_0 = true := by decide +kernel
lemma cert17xBlock3_0Mem : ∀ ns ∈ cert17xBlock3_0, Impossible cert17xG 3 (nodeValsBT cert17xW ns).toFinset := checkNodesBT_mem (by decide) cert17xPairs cert17xWOk (buildPoolsBT_sound cert17xSlicesOk) cert17xAutosOk cert17xEmptyOk cert17xBlock3_0Ok
def cert17xNodes3 : List NodeSpec := cert17xBlock3_0
def cert17xBucket3 : BT (List (List Nat)) := buildBucketsBT cert17xW cert17xNodes3
lemma cert17xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert17xG 3 xs.toFinset) cert17xBucket3 := buildBucketsBT_of_mem cert17xBlock3_0Mem
lemma cert17xBound : Lower cert17xR cert17xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,16,24),(VAR 4,2,18),(VAR 7,2,130)]) (by decide +kernel) cert17xBucket3Ok (by decide +kernel)
def cert18xR : List Nat := varsOf 210
def cert18xG : Nat := 0xffffffffffffffffcccccccccccccccccccc0000cccc0000cccc0000cccc0000
def cert18xPos : List Nat := [18,18,82,82,130,130,208]
def cert18xNeg : List Nat := [2,16,66,80,2,128,80]
def cert18xMask : Nat := fullMask 7
def cert18xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4f,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert18xSteps : List (Nat × Nat × Nat) := []
def cert18xW : BT Decor := buildWiresBT 2 cert18xBase cert18xSteps
def cert18xAutoList : List (List (Nat × Nat)) := [[]]
def cert18xAutos : BT (List (Nat × Nat)) := btOfList 1 cert18xAutoList
lemma cert18xPairs : goodPairs cert18xG cert18xPos cert18xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert18xBaseOk : ∀ x ∈ cert18xBase, faithful cert18xPos cert18xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert18xWOk : btAll (fun x => faithful cert18xPos cert18xNeg x ∧ x.1 < 2^256) cert18xW := buildWiresBT_faithful cert18xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert18xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert18xG = cert18xG) cert18xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert18xSliceList : List (Option (Nat × Nat)) := []
def cert18xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert18xSliceList
lemma cert18xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert18xR cert18xG p.1 p.2) cert18xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert18xR cert18xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert18xEmpty : BT (List (List Nat)) := BT.empty
lemma cert18xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert18xG (3 - 1) xs.toFinset) cert18xEmpty := trivial
def cert18xBlock3_0Specs : List PoolSpec := []
def cert18xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert18xW cert18xR cert18xSlices cert18xBlock3_0Specs
def cert18xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert18xBlock3_0Ok : checkNodesBT cert18xW cert18xG cert18xMask cert18xBlock3_0Pools cert18xAutos cert18xEmpty 3 cert18xBlock3_0 = true := by decide +kernel
lemma cert18xBlock3_0Mem : ∀ ns ∈ cert18xBlock3_0, Impossible cert18xG 3 (nodeValsBT cert18xW ns).toFinset := checkNodesBT_mem (by decide) cert18xPairs cert18xWOk (buildPoolsBT_sound cert18xSlicesOk) cert18xAutosOk cert18xEmptyOk cert18xBlock3_0Ok
def cert18xNodes3 : List NodeSpec := cert18xBlock3_0
def cert18xBucket3 : BT (List (List Nat)) := buildBucketsBT cert18xW cert18xNodes3
lemma cert18xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert18xG 3 xs.toFinset) cert18xBucket3 := buildBucketsBT_of_mem cert18xBlock3_0Mem
lemma cert18xBound : Lower cert18xR cert18xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert18xBucket3Ok (by decide +kernel)
def cert16xR : List Nat := varsOf 222
def cert16xG : Nat := 0xffffffffffffffffffccfcccffccfcccffccf000ffccf000ffccf000ffccf000
def cert16xPos : List Nat := [12,12,14,14,18,18,22,22,24,24,76,76,82,82,130,134,138,138,140,140,152,192,192,196,200,208,208]
def cert16xNeg : List Nat := [4,8,6,10,2,16,6,20,8,16,68,72,66,80,2,6,10,136,132,136,136,64,128,132,136,80,144]
def cert16xMask : Nat := fullMask 27
def cert16xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f0fc,0x1d05c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x8c8ccf,0x8484c5),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x11f0f0f,0x11b090a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x61033f0,0x60022a0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e03c00,0x2203c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x5de0000)]
def cert16xSteps : List (Nat × Nat × Nat) := []
def cert16xW : BT Decor := buildWiresBT 3 cert16xBase cert16xSteps
def cert16xAutoList : List (List (Nat × Nat)) := [[]]
def cert16xAutos : BT (List (Nat × Nat)) := btOfList 1 cert16xAutoList
lemma cert16xPairs : goodPairs cert16xG cert16xPos cert16xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert16xBaseOk : ∀ x ∈ cert16xBase, faithful cert16xPos cert16xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert16xWOk : btAll (fun x => faithful cert16xPos cert16xNeg x ∧ x.1 < 2^256) cert16xW := buildWiresBT_faithful cert16xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert16xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert16xG = cert16xG) cert16xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert16xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 64,4),some (subcubeFast 68 0,4),some (subcubeFast 8 4,4)]
def cert16xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert16xSliceList
lemma cert16xSlice0 : Slice cert16xR cert16xG (subcubeFast 128 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert6xR) (qGoal := cert6xG) (by decide +kernel) cert6xBound
lemma cert16xSlice1 : Slice cert16xR cert16xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert16xSlice2 : Slice cert16xR cert16xG (subcubeFast 8 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert16xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert16xR cert16xG p.1 p.2) cert16xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert16xR cert16xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert16xSlice0) (forall_cons (fun _ h => by cases h; exact cert16xSlice1) (forall_cons (fun _ h => by cases h; exact cert16xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert16xEmpty : BT (List (List Nat)) := BT.empty
lemma cert16xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert16xG (6 - 1) xs.toFinset) cert16xEmpty := trivial
def cert16xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert16xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert16xW cert16xR cert16xSlices cert16xBlock6_0Specs
def cert16xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert16xBlock6_0Ok : checkNodesBT cert16xW cert16xG cert16xMask cert16xBlock6_0Pools cert16xAutos cert16xEmpty 6 cert16xBlock6_0 = true := by decide +kernel
lemma cert16xBlock6_0Mem : ∀ ns ∈ cert16xBlock6_0, Impossible cert16xG 6 (nodeValsBT cert16xW ns).toFinset := checkNodesBT_mem (by decide) cert16xPairs cert16xWOk (buildPoolsBT_sound cert16xSlicesOk) cert16xAutosOk cert16xEmptyOk cert16xBlock6_0Ok
def cert16xNodes6 : List NodeSpec := cert16xBlock6_0
def cert16xBucket6 : BT (List (List Nat)) := buildBucketsBT cert16xW cert16xNodes6
lemma cert16xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert16xG 6 xs.toFinset) cert16xBucket6 := buildBucketsBT_of_mem cert16xBlock6_0Mem
lemma cert16xBound : Lower cert16xR cert16xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert16xBucket6Ok (by decide +kernel)
def cert19xR : List Nat := varsOf 237
def cert19xG : Nat := 0xfffffffffffffffffaaafaaaf0a0f0a0fffffffff0a0f0a0faaafaaaf0a0f0a0
def cert19xPos : List Nat := [5,5,12,12,33,33,41,41,44,44,69,69,76,96,96,100,100,104,133,133,140,161,192,193,193,196,200]
def cert19xNeg : List Nat := [1,4,4,8,1,32,9,40,36,40,65,68,68,32,64,36,68,40,129,132,132,129,64,65,129,68,72]
def cert19xMask : Nat := fullMask 27
def cert19xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1ac0cf3,0x1a40451),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x21d9f0f,0x2199906),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x41213cc,0x40202c8),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x23e3f0,0x2a3a0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c3fc00,0x6c15c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x13c0000)]
def cert19xSteps : List (Nat × Nat × Nat) := []
def cert19xW : BT Decor := buildWiresBT 3 cert19xBase cert19xSteps
def cert19xAutoList : List (List (Nat × Nat)) := [[]]
def cert19xAutos : BT (List (Nat × Nat)) := btOfList 1 cert19xAutoList
lemma cert19xPairs : goodPairs cert19xG cert19xPos cert19xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert19xBaseOk : ∀ x ∈ cert19xBase, faithful cert19xPos cert19xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert19xWOk : btAll (fun x => faithful cert19xPos cert19xNeg x ∧ x.1 < 2^256) cert19xW := buildWiresBT_faithful cert19xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert19xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert19xG = cert19xG) cert19xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert19xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 136 0,4),some (subcubeFast 64 128,4),some (subcubeFast 4 8,4)]
def cert19xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert19xSliceList
lemma cert19xSlice0 : Slice cert19xR cert19xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert19xSlice1 : Slice cert19xR cert19xG (subcubeFast 64 128) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert19xSlice2 : Slice cert19xR cert19xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert19xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert19xR cert19xG p.1 p.2) cert19xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert19xR cert19xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert19xSlice0) (forall_cons (fun _ h => by cases h; exact cert19xSlice1) (forall_cons (fun _ h => by cases h; exact cert19xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert19xEmpty : BT (List (List Nat)) := BT.empty
lemma cert19xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert19xG (6 - 1) xs.toFinset) cert19xEmpty := trivial
def cert19xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert19xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert19xW cert19xR cert19xSlices cert19xBlock6_0Specs
def cert19xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert19xBlock6_0Ok : checkNodesBT cert19xW cert19xG cert19xMask cert19xBlock6_0Pools cert19xAutos cert19xEmpty 6 cert19xBlock6_0 = true := by decide +kernel
lemma cert19xBlock6_0Mem : ∀ ns ∈ cert19xBlock6_0, Impossible cert19xG 6 (nodeValsBT cert19xW ns).toFinset := checkNodesBT_mem (by decide) cert19xPairs cert19xWOk (buildPoolsBT_sound cert19xSlicesOk) cert19xAutosOk cert19xEmptyOk cert19xBlock6_0Ok
def cert19xNodes6 : List NodeSpec := cert19xBlock6_0
def cert19xBucket6 : BT (List (List Nat)) := buildBucketsBT cert19xW cert19xNodes6
lemma cert19xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert19xG 6 xs.toFinset) cert19xBucket6 := buildBucketsBT_of_mem cert19xBlock6_0Mem
lemma cert19xBound : Lower cert19xR cert19xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,4,12),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,64,192)]) (by decide +kernel) cert19xBucket6Ok (by decide +kernel)
def cert20xR : List Nat := varsOf 250
def cert20xG : Nat := 0xffffffffffffffffffccccccffccccccffffffffffcc0000ffcc0000ffcc0000
def cert20xPos : List Nat := [18,18,24,24,50,50,56,82,82,88,96,96,98,98,104,104,112,112,130,138,138,152,152,162,192,192,208]
def cert20xNeg : List Nat := [2,16,8,16,34,48,48,66,80,80,32,64,34,66,40,72,48,80,2,10,136,136,144,34,64,128,80]
def cert20xMask : Nat := fullMask 27
def cert20xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x9c31b3,0x8c3091),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x78c24c,0x38c004),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x46303ff,0x443036a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x83fc70,0x815470),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x703ff80,0x502ab80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x2700000)]
def cert20xSteps : List (Nat × Nat × Nat) := []
def cert20xW : BT Decor := buildWiresBT 3 cert20xBase cert20xSteps
def cert20xAutoList : List (List (Nat × Nat)) := [[]]
def cert20xAutos : BT (List (Nat × Nat)) := btOfList 1 cert20xAutoList
lemma cert20xPairs : goodPairs cert20xG cert20xPos cert20xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert20xBaseOk : ∀ x ∈ cert20xBase, faithful cert20xPos cert20xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert20xWOk : btAll (fun x => faithful cert20xPos cert20xNeg x ∧ x.1 < 2^256) cert20xW := buildWiresBT_faithful cert20xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert20xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert20xG = cert20xG) cert20xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert20xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 32,4),some (subcubeFast 40 0,4),some (subcubeFast 16 8,4)]
def cert20xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert20xSliceList
lemma cert20xSlice0 : Slice cert20xR cert20xG (subcubeFast 64 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert20xSlice1 : Slice cert20xR cert20xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert20xSlice2 : Slice cert20xR cert20xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert12xR) (qGoal := cert12xG) (by decide +kernel) cert12xBound
lemma cert20xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert20xR cert20xG p.1 p.2) cert20xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert20xR cert20xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert20xSlice0) (forall_cons (fun _ h => by cases h; exact cert20xSlice1) (forall_cons (fun _ h => by cases h; exact cert20xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert20xEmpty : BT (List (List Nat)) := BT.empty
lemma cert20xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert20xG (6 - 1) xs.toFinset) cert20xEmpty := trivial
def cert20xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert20xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert20xW cert20xR cert20xSlices cert20xBlock6_0Specs
def cert20xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert20xBlock6_0Ok : checkNodesBT cert20xW cert20xG cert20xMask cert20xBlock6_0Pools cert20xAutos cert20xEmpty 6 cert20xBlock6_0 = true := by decide +kernel
lemma cert20xBlock6_0Mem : ∀ ns ∈ cert20xBlock6_0, Impossible cert20xG 6 (nodeValsBT cert20xW ns).toFinset := checkNodesBT_mem (by decide) cert20xPairs cert20xWOk (buildPoolsBT_sound cert20xSlicesOk) cert20xAutosOk cert20xEmptyOk cert20xBlock6_0Ok
def cert20xNodes6 : List NodeSpec := cert20xBlock6_0
def cert20xBucket6 : BT (List (List Nat)) := buildBucketsBT cert20xW cert20xNodes6
lemma cert20xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert20xG 6 xs.toFinset) cert20xBucket6 := buildBucketsBT_of_mem cert20xBlock6_0Mem
lemma cert20xBound : Lower cert20xR cert20xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,16,24),(VAR 4,2,18),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert20xBucket6Ok (by decide +kernel)
def cert22xR := varsOf 59
def cert22xG : Nat := 0xffeeaaaaffcc8888ffeeaaaaffcc8888ffeeaaaaffcc8888ffeeaaaaffcc8888
lemma cert22xBound : Lower cert22xR cert22xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) cert4xBound
def cert23xR := varsOf 103
def cert23xG : Nat := 0xffffffffa8a8a8a8aaaaaaaaa8a8a8a8ffffffffa8a8a8a8aaaaaaaaa8a8a8a8
lemma cert23xBound : Lower cert23xR cert23xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,1,5)]) (by decide +kernel) cert8xBound
def cert24xR := varsOf 109
def cert24xG : Nat := 0xfffffffff0a0f0a0faaafaaaf0a0f0a0fffffffff0a0f0a0faaafaaaf0a0f0a0
lemma cert24xBound : Lower cert24xR cert24xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,32,96)]) (by decide +kernel) cert14xBound
def cert25xR := varsOf 103
def cert25xG : Nat := 0xfffffffff8f8f8f8fafafafaf8f8f8f8fffffffff8f8f8f8fafafafaf8f8f8f8
lemma cert25xBound : Lower cert25xR cert25xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert8xBound
def cert27xR : List Nat := varsOf 51
def cert27xG : Nat := 0xeeeeaaaacccc8888eeeeaaaacccc8888eeeeaaaacccc8888eeeeaaaacccc8888
def cert27xPos : List Nat := [3,3,18,33,49,49,50]
def cert27xNeg : List Nat := [1,2,16,1,17,48,48]
def cert27xMask : Nat := fullMask 7
def cert27xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3b,0x19),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x47,0x2),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x74,0x74),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78,0x60)]
def cert27xSteps : List (Nat × Nat × Nat) := []
def cert27xW : BT Decor := buildWiresBT 2 cert27xBase cert27xSteps
def cert27xAutoList : List (List (Nat × Nat)) := [[]]
def cert27xAutos : BT (List (Nat × Nat)) := btOfList 1 cert27xAutoList
lemma cert27xPairs : goodPairs cert27xG cert27xPos cert27xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert27xBaseOk : ∀ x ∈ cert27xBase, faithful cert27xPos cert27xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert27xWOk : btAll (fun x => faithful cert27xPos cert27xNeg x ∧ x.1 < 2^256) cert27xW := buildWiresBT_faithful cert27xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert27xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert27xG = cert27xG) cert27xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert27xSliceList : List (Option (Nat × Nat)) := []
def cert27xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert27xSliceList
lemma cert27xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert27xR cert27xG p.1 p.2) cert27xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert27xR cert27xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert27xEmpty : BT (List (List Nat)) := BT.empty
lemma cert27xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert27xG (3 - 1) xs.toFinset) cert27xEmpty := trivial
def cert27xBlock3_0Specs : List PoolSpec := []
def cert27xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert27xW cert27xR cert27xSlices cert27xBlock3_0Specs
def cert27xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert27xBlock3_0Ok : checkNodesBT cert27xW cert27xG cert27xMask cert27xBlock3_0Pools cert27xAutos cert27xEmpty 3 cert27xBlock3_0 = true := by decide +kernel
lemma cert27xBlock3_0Mem : ∀ ns ∈ cert27xBlock3_0, Impossible cert27xG 3 (nodeValsBT cert27xW ns).toFinset := checkNodesBT_mem (by decide) cert27xPairs cert27xWOk (buildPoolsBT_sound cert27xSlicesOk) cert27xAutosOk cert27xEmptyOk cert27xBlock3_0Ok
def cert27xNodes3 : List NodeSpec := cert27xBlock3_0
def cert27xBucket3 : BT (List (List Nat)) := buildBucketsBT cert27xW cert27xNodes3
lemma cert27xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert27xG 3 xs.toFinset) cert27xBucket3 := buildBucketsBT_of_mem cert27xBlock3_0Mem
lemma cert27xBound : Lower cert27xR cert27xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,2,18),(VAR 5,1,33)]) (by decide +kernel) cert27xBucket3Ok (by decide +kernel)
def cert26xR := varsOf 115
def cert26xG : Nat := 0xffffffffcccc8888eeeeaaaacccc8888ffffffffcccc8888eeeeaaaacccc8888
lemma cert26xBound : Lower cert26xR cert26xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,32,96)]) (by decide +kernel) cert27xBound
def cert28xR := varsOf 103
def cert28xG : Nat := 0xffffffffececececeeeeeeeeececececffffffffececececeeeeeeeeecececec
lemma cert28xBound : Lower cert28xR cert28xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert15xBound
def cert29xR := varsOf 115
def cert29xG : Nat := 0xffffffffffff8888ffffaaaaffff8888ffffffffffff8888ffffaaaaffff8888
lemma cert29xBound : Lower cert29xR cert29xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert8xBound
def cert30xR := varsOf 109
def cert30xG : Nat := 0xffffffffffa0ffa0ffaaffaaffa0ffa0ffffffffffa0ffa0ffaaffaaffa0ffa0
lemma cert30xBound : Lower cert30xR cert30xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert15xBound
def cert31xR := varsOf 94
def cert31xG : Nat := 0xffffffffffffffffffccf000ffccf000ffffffffffffffffffccf000ffccf000
lemma cert31xBound : Lower cert31xR cert31xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert6xBound
def cert32xR : List Nat := varsOf 111
def cert32xG : Nat := 0xfffffffff8a8f8a8faaafaaaf8a8f8a8fffffffff8a8f8a8faaafaaaf8a8f8a8
def cert32xPos : List Nat := [3,3,5,5,11,11,12,12,14,14,33,33,41,44,44,67,67,69,76,96,96,98,98,100,100,104]
def cert32xNeg : List Nat := [1,2,1,4,9,10,4,8,6,10,1,32,9,36,40,65,66,65,68,32,64,34,66,36,68,40]
def cert32xMask : Nat := fullMask 26
def cert32xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x39c3f,0x29415),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x618333,0x610322),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x18663cc,0x1842148),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x20473f0,0x20052b0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f87c00,0x2a86800),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff8000,0x1578000)]
def cert32xSteps : List (Nat × Nat × Nat) := [(2,0,1)]
def cert32xW : BT Decor := buildWiresBT 3 cert32xBase cert32xSteps
def cert32xAutoList : List (List (Nat × Nat)) := [[]]
def cert32xAutos : BT (List (Nat × Nat)) := btOfList 1 cert32xAutoList
lemma cert32xPairs : goodPairs cert32xG cert32xPos cert32xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert32xBaseOk : ∀ x ∈ cert32xBase, faithful cert32xPos cert32xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert32xWOk : btAll (fun x => faithful cert32xPos cert32xNeg x ∧ x.1 < 2^256) cert32xW := buildWiresBT_faithful cert32xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert32xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert32xG = cert32xG) cert32xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert32xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 96 0,4),some (subcubeFast 66 0,4),some (subcubeFast 32 64,4),some (subcubeFast 12 0,4),some (subcubeFast 4 8,4)]
def cert32xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert32xSliceList
lemma cert32xSlice0 : Slice cert32xR cert32xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert32xSlice1 : Slice cert32xR cert32xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert32xSlice2 : Slice cert32xR cert32xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert32xSlice3 : Slice cert32xR cert32xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert32xSlice4 : Slice cert32xR cert32xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert32xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert32xR cert32xG p.1 p.2) cert32xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert32xR cert32xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert32xSlice0) (forall_cons (fun _ h => by cases h; exact cert32xSlice1) (forall_cons (fun _ h => by cases h; exact cert32xSlice2) (forall_cons (fun _ h => by cases h; exact cert32xSlice3) (forall_cons (fun _ h => by cases h; exact cert32xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert32xEmpty : BT (List (List Nat)) := BT.empty
lemma cert32xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG (5 - 1) xs.toFinset) cert32xEmpty := trivial
def cert32xBlock5_0Specs : List PoolSpec := []
def cert32xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert32xW cert32xR cert32xSlices cert32xBlock5_0Specs
def cert32xBlock5_0 : List NodeSpec := [([6,0,2,3,4,5],[],[])]
lemma cert32xBlock5_0Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock5_0Pools cert32xAutos cert32xEmpty 5 cert32xBlock5_0 = true := by decide +kernel
lemma cert32xBlock5_0Mem : ∀ ns ∈ cert32xBlock5_0, Impossible cert32xG 5 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xEmptyOk cert32xBlock5_0Ok
def cert32xNodes5 : List NodeSpec := cert32xBlock5_0
def cert32xBucket5 : BT (List (List Nat)) := buildBucketsBT cert32xW cert32xNodes5
lemma cert32xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG 5 xs.toFinset) cert32xBucket5 := buildBucketsBT_of_mem cert32xBlock5_0Mem
def cert32xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert32xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert32xW cert32xR cert32xSlices cert32xBlock6_0Specs
def cert32xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert32xBlock6_0Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock6_0Pools cert32xAutos cert32xBucket5 6 cert32xBlock6_0 = true := by decide +kernel
lemma cert32xBlock6_0Mem : ∀ ns ∈ cert32xBlock6_0, Impossible cert32xG 6 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xBucket5Ok cert32xBlock6_0Ok
def cert32xNodes6 : List NodeSpec := cert32xBlock6_0
def cert32xBucket6 : BT (List (List Nat)) := buildBucketsBT cert32xW cert32xNodes6
lemma cert32xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG 6 xs.toFinset) cert32xBucket6 := buildBucketsBT_of_mem cert32xBlock6_0Mem
lemma cert32xBound : Lower cert32xR cert32xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert32xBucket6Ok (by decide +kernel)
def cert33xR : List Nat := varsOf 119
def cert33xG : Nat := 0xffffffffececa8a8eeeeaaaaececa8a8ffffffffececa8a8eeeeaaaaececa8a8
def cert33xPos : List Nat := [3,3,5,5,18,18,21,21,22,22,33,33,49,50,50,67,69,69,82,96,96,98,98,100,100,112]
def cert33xNeg : List Nat := [1,2,1,4,2,16,17,20,6,20,1,32,17,34,48,65,65,68,66,32,64,34,66,36,68,48]
def cert33xMask : Nat := fullMask 26
def cert33xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x39ccf,0x19445),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x64e333,0x642112),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x18303cc,0x1820388),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x20473f0,0x20052e0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f87c00,0x2a86800),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff8000,0x1578000)]
def cert33xSteps : List (Nat × Nat × Nat) := [(2,0,2)]
def cert33xW : BT Decor := buildWiresBT 3 cert33xBase cert33xSteps
def cert33xAutoList : List (List (Nat × Nat)) := [[]]
def cert33xAutos : BT (List (Nat × Nat)) := btOfList 1 cert33xAutoList
lemma cert33xPairs : goodPairs cert33xG cert33xPos cert33xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert33xBaseOk : ∀ x ∈ cert33xBase, faithful cert33xPos cert33xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert33xWOk : btAll (fun x => faithful cert33xPos cert33xNeg x ∧ x.1 < 2^256) cert33xW := buildWiresBT_faithful cert33xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert33xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert33xG = cert33xG) cert33xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert33xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 96 0,4),some (subcubeFast 68 0,4),some (subcubeFast 32 64,4),some (subcubeFast 18 0,4),some (subcubeFast 2 16,4)]
def cert33xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert33xSliceList
lemma cert33xSlice0 : Slice cert33xR cert33xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert33xSlice1 : Slice cert33xR cert33xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert27xR) (qGoal := cert27xG) (by decide +kernel) cert27xBound
lemma cert33xSlice2 : Slice cert33xR cert33xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert33xSlice3 : Slice cert33xR cert33xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert33xSlice4 : Slice cert33xR cert33xG (subcubeFast 2 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert33xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert33xR cert33xG p.1 p.2) cert33xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert33xR cert33xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert33xSlice0) (forall_cons (fun _ h => by cases h; exact cert33xSlice1) (forall_cons (fun _ h => by cases h; exact cert33xSlice2) (forall_cons (fun _ h => by cases h; exact cert33xSlice3) (forall_cons (fun _ h => by cases h; exact cert33xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert33xEmpty : BT (List (List Nat)) := BT.empty
lemma cert33xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert33xG (5 - 1) xs.toFinset) cert33xEmpty := trivial
def cert33xBlock5_0Specs : List PoolSpec := []
def cert33xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert33xW cert33xR cert33xSlices cert33xBlock5_0Specs
def cert33xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert33xBlock5_0Ok : checkNodesBT cert33xW cert33xG cert33xMask cert33xBlock5_0Pools cert33xAutos cert33xEmpty 5 cert33xBlock5_0 = true := by decide +kernel
lemma cert33xBlock5_0Mem : ∀ ns ∈ cert33xBlock5_0, Impossible cert33xG 5 (nodeValsBT cert33xW ns).toFinset := checkNodesBT_mem (by decide) cert33xPairs cert33xWOk (buildPoolsBT_sound cert33xSlicesOk) cert33xAutosOk cert33xEmptyOk cert33xBlock5_0Ok
def cert33xNodes5 : List NodeSpec := cert33xBlock5_0
def cert33xBucket5 : BT (List (List Nat)) := buildBucketsBT cert33xW cert33xNodes5
lemma cert33xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert33xG 5 xs.toFinset) cert33xBucket5 := buildBucketsBT_of_mem cert33xBlock5_0Mem
def cert33xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert33xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert33xW cert33xR cert33xSlices cert33xBlock6_0Specs
def cert33xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert33xBlock6_0Ok : checkNodesBT cert33xW cert33xG cert33xMask cert33xBlock6_0Pools cert33xAutos cert33xBucket5 6 cert33xBlock6_0 = true := by decide +kernel
lemma cert33xBlock6_0Mem : ∀ ns ∈ cert33xBlock6_0, Impossible cert33xG 6 (nodeValsBT cert33xW ns).toFinset := checkNodesBT_mem (by decide) cert33xPairs cert33xWOk (buildPoolsBT_sound cert33xSlicesOk) cert33xAutosOk cert33xBucket5Ok cert33xBlock6_0Ok
def cert33xNodes6 : List NodeSpec := cert33xBlock6_0
def cert33xBucket6 : BT (List (List Nat)) := buildBucketsBT cert33xW cert33xNodes6
lemma cert33xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert33xG 6 xs.toFinset) cert33xBucket6 := buildBucketsBT_of_mem cert33xBlock6_0Mem
lemma cert33xBound : Lower cert33xR cert33xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert33xBucket6Ok (by decide +kernel)
def cert34xR : List Nat := varsOf 123
def cert34xG : Nat := 0xffffffffffcc8888ffeeaaaaffcc8888ffffffffffcc8888ffeeaaaaffcc8888
def cert34xPos : List Nat := [3,3,11,11,18,18,24,25,25,33,33,41,49,49,50,50,56,67,67,82,88,96,96,98,98,104,112]
def cert34xNeg : List Nat := [1,2,9,10,2,16,16,9,17,1,32,9,17,48,34,48,48,65,66,66,80,32,64,34,66,40,48]
def cert34xMask : Nat := fullMask 27
def cert34xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x63f8f,0x21b85),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x18ec03f,0x18c401a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x21109cc,0x200088c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x419f1f0,0x411b160),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e1fe00,0x6a1e400),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fe0000,0x15e0000)]
def cert34xSteps : List (Nat × Nat × Nat) := []
def cert34xW : BT Decor := buildWiresBT 3 cert34xBase cert34xSteps
def cert34xAutoList : List (List (Nat × Nat)) := [[]]
def cert34xAutos : BT (List (Nat × Nat)) := btOfList 1 cert34xAutoList
lemma cert34xPairs : goodPairs cert34xG cert34xPos cert34xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert34xBaseOk : ∀ x ∈ cert34xBase, faithful cert34xPos cert34xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert34xWOk : btAll (fun x => faithful cert34xPos cert34xNeg x ∧ x.1 < 2^256) cert34xW := buildWiresBT_faithful cert34xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert34xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert34xG = cert34xG) cert34xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert34xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 72 0,4),some (subcubeFast 32 64,4),some (subcubeFast 16 8,4)]
def cert34xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert34xSliceList
lemma cert34xSlice0 : Slice cert34xR cert34xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert27xR) (qGoal := cert27xG) (by decide +kernel) cert27xBound
lemma cert34xSlice1 : Slice cert34xR cert34xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert34xSlice2 : Slice cert34xR cert34xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert34xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert34xR cert34xG p.1 p.2) cert34xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert34xR cert34xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert34xSlice0) (forall_cons (fun _ h => by cases h; exact cert34xSlice1) (forall_cons (fun _ h => by cases h; exact cert34xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert34xEmpty : BT (List (List Nat)) := BT.empty
lemma cert34xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert34xG (6 - 1) xs.toFinset) cert34xEmpty := trivial
def cert34xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert34xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert34xW cert34xR cert34xSlices cert34xBlock6_0Specs
def cert34xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert34xBlock6_0Ok : checkNodesBT cert34xW cert34xG cert34xMask cert34xBlock6_0Pools cert34xAutos cert34xEmpty 6 cert34xBlock6_0 = true := by decide +kernel
lemma cert34xBlock6_0Mem : ∀ ns ∈ cert34xBlock6_0, Impossible cert34xG 6 (nodeValsBT cert34xW ns).toFinset := checkNodesBT_mem (by decide) cert34xPairs cert34xWOk (buildPoolsBT_sound cert34xSlicesOk) cert34xAutosOk cert34xEmptyOk cert34xBlock6_0Ok
def cert34xNodes6 : List NodeSpec := cert34xBlock6_0
def cert34xBucket6 : BT (List (List Nat)) := buildBucketsBT cert34xW cert34xNodes6
lemma cert34xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert34xG 6 xs.toFinset) cert34xBucket6 := buildBucketsBT_of_mem cert34xBlock6_0Mem
lemma cert34xBound : Lower cert34xR cert34xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,16,24),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert34xBucket6Ok (by decide +kernel)
def cert21xR : List Nat := varsOf 127
def cert21xG : Nat := 0xffffffffffecf8a8ffeefaaaffecf8a8ffffffffffecf8a8ffeefaaaffecf8a8
def cert21xPos : List Nat := [3,3,3,3,3,3,3,5,5,5,5,5,5,5,7,11,11,11,12,12,12,12,13,14,14,18,18,18,18,19,19,21,21,22,22,24,24,25,25,26,28,33,33,35,37,41,41,44,44,46,46,49,49,50,50,54,54,56,56,67,67,69,69,75,75,76,76,78,78,82,85,85,86,86,89,89,96,96,98,98,100,100,104,112]
def cert21xNeg : List Nat := [0,1,2,6,9,10,17,0,1,4,6,9,17,20,6,2,9,10,4,8,9,10,9,6,10,2,10,16,17,2,17,17,20,6,20,8,16,9,17,10,20,1,32,34,36,9,40,36,40,38,42,17,48,34,48,38,52,40,48,65,66,65,68,73,74,68,72,70,74,66,81,84,70,84,73,81,32,64,34,66,36,68,40,48]
def cert21xMask : Nat := fullMask 84
def cert21xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcc1f8187e61e043ffff,0xc40a8082260d0511952),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc33999e608867f83c07f,0xc13910a6088227a2c42c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x303de6187910781fc7f80,0x3038a4182910700846608),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x40c1f8607e1f801ff8000,0x40415820560a8057b0830),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x80fe007f801fffe000000,0x80ac005580155d8003040),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xff00007fffe0000000000,0xd500007f7dc0000000000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffff800000000000000,0x2affff800000000000000)]
def cert21xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,1,2),(1,7,2),(2,7,2),(2,0,1),(1,11,2),(1,1,3),(1,0,2),(3,1,14),(2,0,2),(1,16,1),(1,2,4),(1,0,3),(3,1,19),(3,2,19),(2,0,3),(1,22,1),(1,22,4),(1,0,4),(3,1,25),(3,2,25),(2,0,4),(1,28,2),(1,28,3),(3,0,8),(3,0,13),(2,13,4),(1,1,4),(1,2,3),(3,0,18),(3,3,18),(1,3,4)]
def cert21xW : BT Decor := buildWiresBT 6 cert21xBase cert21xSteps
def cert21xAutoList : List (List (Nat × Nat)) := [[]]
def cert21xAutos : BT (List (Nat × Nat)) := btOfList 1 cert21xAutoList
lemma cert21xPairs : goodPairs cert21xG cert21xPos cert21xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert21xBaseOk : ∀ x ∈ cert21xBase, faithful cert21xPos cert21xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert21xWOk : btAll (fun x => faithful cert21xPos cert21xNeg x ∧ x.1 < 2^256) cert21xW := buildWiresBT_faithful cert21xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert21xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert21xG = cert21xG) cert21xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert21xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 96 0,7),some (subcubeFast 68 0,5),some (subcubeFast 32 64,7),some (subcubeFast 24 0,5),some (subcubeFast 18 0,5),some (subcubeFast 16 8,5),some (subcubeFast 12 0,5),some (subcubeFast 8 16,5),some (subcubeFast 4 8,5),some (subcubeFast 2 16,5),some (subcubeFast 1 32,5),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7),some (subcubeFast 2 0,7)]
def cert21xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert21xSliceList
lemma cert21xSlice0 : Slice cert21xR cert21xG (subcubeFast 96 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert1xR) (qGoal := cert1xG) (by decide +kernel) cert1xBound
lemma cert21xSlice1 : Slice cert21xR cert21xG (subcubeFast 68 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert22xR) (qGoal := cert22xG) (by decide +kernel) cert22xBound
lemma cert21xSlice2 : Slice cert21xR cert21xG (subcubeFast 32 64) 7 := slice_fast_direct (zDead := 0) (qRoots := cert1xR) (qGoal := cert1xG) (by decide +kernel) cert1xBound
lemma cert21xSlice3 : Slice cert21xR cert21xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert23xR) (qGoal := cert23xG) (by decide +kernel) cert23xBound
lemma cert21xSlice4 : Slice cert21xR cert21xG (subcubeFast 18 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert24xR) (qGoal := cert24xG) (by decide +kernel) cert24xBound
lemma cert21xSlice5 : Slice cert21xR cert21xG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert25xR) (qGoal := cert25xG) (by decide +kernel) cert25xBound
lemma cert21xSlice6 : Slice cert21xR cert21xG (subcubeFast 12 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert26xR) (qGoal := cert26xG) (by decide +kernel) cert26xBound
lemma cert21xSlice7 : Slice cert21xR cert21xG (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert28xR) (qGoal := cert28xG) (by decide +kernel) cert28xBound
lemma cert21xSlice8 : Slice cert21xR cert21xG (subcubeFast 4 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert29xR) (qGoal := cert29xG) (by decide +kernel) cert29xBound
lemma cert21xSlice9 : Slice cert21xR cert21xG (subcubeFast 2 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert30xR) (qGoal := cert30xG) (by decide +kernel) cert30xBound
lemma cert21xSlice10 : Slice cert21xR cert21xG (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert31xR) (qGoal := cert31xG) (by decide +kernel) cert31xBound
lemma cert21xSlice11 : Slice cert21xR cert21xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert21xSlice12 : Slice cert21xR cert21xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert21xSlice13 : Slice cert21xR cert21xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert21xSlice14 : Slice cert21xR cert21xG (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert13xR) (qGoal := cert13xG) (by decide +kernel) cert13xBound
lemma cert21xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert21xR cert21xG p.1 p.2) cert21xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert21xR cert21xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert21xSlice0) (forall_cons (fun _ h => by cases h; exact cert21xSlice1) (forall_cons (fun _ h => by cases h; exact cert21xSlice2) (forall_cons (fun _ h => by cases h; exact cert21xSlice3) (forall_cons (fun _ h => by cases h; exact cert21xSlice4) (forall_cons (fun _ h => by cases h; exact cert21xSlice5) (forall_cons (fun _ h => by cases h; exact cert21xSlice6) (forall_cons (fun _ h => by cases h; exact cert21xSlice7) (forall_cons (fun _ h => by cases h; exact cert21xSlice8) (forall_cons (fun _ h => by cases h; exact cert21xSlice9) (forall_cons (fun _ h => by cases h; exact cert21xSlice10) (forall_cons (fun _ h => by cases h; exact cert21xSlice11) (forall_cons (fun _ h => by cases h; exact cert21xSlice12) (forall_cons (fun _ h => by cases h; exact cert21xSlice13) (forall_cons (fun _ h => by cases h; exact cert21xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert21xEmpty : BT (List (List Nat)) := BT.empty
lemma cert21xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert21xG (7 - 1) xs.toFinset) cert21xEmpty := trivial
def cert21xBlock7_0Specs : List PoolSpec := [(3,[]),(12,[(2,0,2)]),(0,[(1,1,3),(2,13,4)]),(2,[(1,1,3),(2,13,4)]),(0,[(1,2,4),(3,3,18)]),(2,[(1,2,4),(3,3,18)])]
def cert21xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert21xW cert21xR cert21xSlices cert21xBlock7_0Specs
def cert21xBlock7_0 : List NodeSpec := [([33,0,1,2,3,5,6],[2,3],[]),([37,0,1,2,4,5,6],[4,5],[]),([16,0,1,3,4,18,5,6],[0,1],[])]
lemma cert21xBlock7_0Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock7_0Pools cert21xAutos cert21xEmpty 7 cert21xBlock7_0 = true := by decide +kernel
lemma cert21xBlock7_0Mem : ∀ ns ∈ cert21xBlock7_0, Impossible cert21xG 7 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock7_0Ok
def cert21xBlock7_1Specs : List PoolSpec := [(0,[(1,0,3),(3,2,19)]),(2,[(1,0,3),(3,2,19)])]
def cert21xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert21xW cert21xR cert21xSlices cert21xBlock7_1Specs
def cert21xBlock7_1 : List NodeSpec := [([10,0,1,2,3,4,5,6],[],[]),([21,0,1,3,4,5,6],[0,1],[]),([27,0,1,2,3,4,5,6],[],[])]
lemma cert21xBlock7_1Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock7_1Pools cert21xAutos cert21xEmpty 7 cert21xBlock7_1 = true := by decide +kernel
lemma cert21xBlock7_1Mem : ∀ ns ∈ cert21xBlock7_1, Impossible cert21xG 7 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock7_1Ok
def cert21xBlock7_2Specs : List PoolSpec := [(3,[]),(11,[(2,0,1)])]
def cert21xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert21xW cert21xR cert21xSlices cert21xBlock7_2Specs
def cert21xBlock7_2 : List NodeSpec := [([11,0,2,3,13,4,5,6],[0,1],[]),([15,0,1,2,3,4,5,6],[],[]),([20,0,1,2,3,4,5,6],[],[])]
lemma cert21xBlock7_2Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock7_2Pools cert21xAutos cert21xEmpty 7 cert21xBlock7_2 = true := by decide +kernel
lemma cert21xBlock7_2Mem : ∀ ns ∈ cert21xBlock7_2, Impossible cert21xG 7 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock7_2Ok
def cert21xBlock7_3Specs : List PoolSpec := [(3,[]),(0,[(1,0,4),(3,1,25)]),(2,[(1,0,4),(3,1,25)]),(2,[(1,1,2),(3,0,8)])]
def cert21xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert21xW cert21xR cert21xSlices cert21xBlock7_3Specs
def cert21xBlock7_3 : List NodeSpec := [([26,0,2,3,4,5,6],[1,2],[]),([31,0,1,2,3,4,5,6],[3],[]),([32,0,1,2,3,4,5,6],[0],[])]
lemma cert21xBlock7_3Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock7_3Pools cert21xAutos cert21xEmpty 7 cert21xBlock7_3 = true := by decide +kernel
lemma cert21xBlock7_3Mem : ∀ ns ∈ cert21xBlock7_3, Impossible cert21xG 7 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock7_3Ok
def cert21xBlock7_4Specs : List PoolSpec := [(3,[])]
def cert21xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert21xW cert21xR cert21xSlices cert21xBlock7_4Specs
def cert21xBlock7_4 : List NodeSpec := [([36,0,1,2,3,4,5,6],[0],[]),([0,1,23,2,3,4,5,6],[],[]),([0,1,17,2,3,4,5,6],[],[])]
lemma cert21xBlock7_4Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock7_4Pools cert21xAutos cert21xEmpty 7 cert21xBlock7_4 = true := by decide +kernel
lemma cert21xBlock7_4Mem : ∀ ns ∈ cert21xBlock7_4, Impossible cert21xG 7 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock7_4Ok
def cert21xBlock7_5Specs : List PoolSpec := []
def cert21xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert21xW cert21xR cert21xSlices cert21xBlock7_5Specs
def cert21xBlock7_5 : List NodeSpec := [([0,1,2,29,3,4,5,6],[],[]),([0,1,2,12,3,4,5,6],[],[]),([0,1,2,9,3,4,5,6],[],[])]
lemma cert21xBlock7_5Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock7_5Pools cert21xAutos cert21xEmpty 7 cert21xBlock7_5 = true := by decide +kernel
lemma cert21xBlock7_5Mem : ∀ ns ∈ cert21xBlock7_5, Impossible cert21xG 7 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock7_5Ok
def cert21xBlock7_6Specs : List PoolSpec := [(9,[]),(10,[])]
def cert21xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert21xW cert21xR cert21xSlices cert21xBlock7_6Specs
def cert21xBlock7_6 : List NodeSpec := [([0,1,2,3,24,5,6],[1],[]),([0,1,2,30,4,5,6],[1],[]),([0,1,14,8,3,4,5,6],[0],[])]
lemma cert21xBlock7_6Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock7_6Pools cert21xAutos cert21xEmpty 7 cert21xBlock7_6 = true := by decide +kernel
lemma cert21xBlock7_6Mem : ∀ ns ∈ cert21xBlock7_6, Impossible cert21xG 7 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock7_6Ok
def cert21xBlock7_7Specs : List PoolSpec := [(1,[])]
def cert21xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert21xW cert21xR cert21xSlices cert21xBlock7_7Specs
def cert21xBlock7_7 : List NodeSpec := [([0,7,2,8,3,4,5,6],[0],[])]
lemma cert21xBlock7_7Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock7_7Pools cert21xAutos cert21xEmpty 7 cert21xBlock7_7 = true := by decide +kernel
lemma cert21xBlock7_7Mem : ∀ ns ∈ cert21xBlock7_7, Impossible cert21xG 7 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock7_7Ok
def cert21xNodes7 : List NodeSpec := cert21xBlock7_0 ++ cert21xBlock7_1 ++ cert21xBlock7_2 ++ cert21xBlock7_3 ++ cert21xBlock7_4 ++ cert21xBlock7_5 ++ cert21xBlock7_6 ++ cert21xBlock7_7
def cert21xBucket7 : BT (List (List Nat)) := buildBucketsBT cert21xW cert21xNodes7
lemma cert21xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert21xG 7 xs.toFinset) cert21xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert21xBlock7_0Mem cert21xBlock7_1Mem) cert21xBlock7_2Mem) cert21xBlock7_3Mem) cert21xBlock7_4Mem) cert21xBlock7_5Mem) cert21xBlock7_6Mem) cert21xBlock7_7Mem)
def cert21xBlock8_0Specs : List PoolSpec := [(1,[]),(9,[]),(3,[]),(8,[]),(10,[]),(2,[]),(13,[]),(12,[(2,0,2)]),(0,[(2,0,2)]),(5,[]),(12,[]),(0,[(2,0,3)]),(11,[]),(7,[]),(0,[(2,0,4)])]
def cert21xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert21xW cert21xR cert21xSlices cert21xBlock8_0Specs
def cert21xBlock8_0 : List NodeSpec := [([28,0,1,2,3,4,5,6],[0,1,4,5,10,13,14],[0]),([22,0,1,2,3,4,5,6],[1,3,4,5,9,11,12],[0]),([16,0,1,2,3,4,5,6],[1,2,3,4,5,6,7,8],[0])]
lemma cert21xBlock8_0Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock8_0Pools cert21xAutos cert21xBucket7 8 cert21xBlock8_0 = true := by decide +kernel
lemma cert21xBlock8_0Mem : ∀ ns ∈ cert21xBlock8_0, Impossible cert21xG 8 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xBucket7Ok cert21xBlock8_0Ok
def cert21xBlock8_1Specs : List PoolSpec := [(0,[(1,0,1)]),(9,[]),(3,[]),(8,[]),(10,[]),(14,[]),(2,[(1,0,1)]),(11,[(2,0,1)]),(0,[(2,0,1)]),(2,[]),(0,[(1,0,2)]),(13,[]),(2,[(1,0,2)])]
def cert21xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert21xW cert21xR cert21xSlices cert21xBlock8_1Specs
def cert21xBlock8_1 : List NodeSpec := [([11,0,1,2,3,4,5,6],[1,2,3,4,5,7,8,9],[0]),([0,1,7,2,3,4,5,6],[0,1,2,3,4,5,6],[0]),([0,1,2,14,3,4,5,6],[1,2,3,4,10,11,12],[0])]
lemma cert21xBlock8_1Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock8_1Pools cert21xAutos cert21xBucket7 8 cert21xBlock8_1 = true := by decide +kernel
lemma cert21xBlock8_1Mem : ∀ ns ∈ cert21xBlock8_1, Impossible cert21xG 8 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xBucket7Ok cert21xBlock8_1Ok
def cert21xBlock8_2Specs : List PoolSpec := [(9,[]),(3,[]),(8,[]),(10,[]),(14,[]),(13,[]),(0,[(1,0,3)]),(5,[]),(12,[]),(2,[(1,0,3)]),(11,[]),(0,[(1,1,2)]),(2,[(1,1,2)]),(11,[(1,1,2)]),(12,[(1,1,2)]),(0,[(1,1,3)]),(2,[(1,1,3)])]
def cert21xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 5 cert21xW cert21xR cert21xSlices cert21xBlock8_2Specs
def cert21xBlock8_2 : List NodeSpec := [([0,1,2,8,3,4,5,6],[0,1,2,3,4,5,11,12,13,14],[0]),([0,1,2,3,19,4,5,6],[0,2,5,6,7,8,9],[0]),([0,1,2,3,13,4,5,6],[2,3,4,7,8,10,15,16],[0])]
lemma cert21xBlock8_2Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock8_2Pools cert21xAutos cert21xBucket7 8 cert21xBlock8_2 = true := by decide +kernel
lemma cert21xBlock8_2Mem : ∀ ns ∈ cert21xBlock8_2, Impossible cert21xG 8 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xBucket7Ok cert21xBlock8_2Ok
def cert21xBlock8_3Specs : List PoolSpec := [(1,[]),(9,[]),(14,[]),(5,[]),(11,[]),(0,[(1,0,4)]),(7,[]),(2,[(1,0,4)]),(4,[]),(0,[(1,1,4)]),(2,[(1,1,4)]),(6,[]),(0,[(1,2,3)]),(2,[(1,2,3)])]
def cert21xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert21xW cert21xR cert21xSlices cert21xBlock8_3Specs
def cert21xBlock8_3 : List NodeSpec := [([0,1,2,3,35,4,5,6],[3,11,12,13],[]),([0,1,2,3,4,25,5,6],[0,1,2,4,5,6,7],[0]),([0,1,2,3,4,34,5,6],[6,8,9,10],[])]
lemma cert21xBlock8_3Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock8_3Pools cert21xAutos cert21xBucket7 8 cert21xBlock8_3 = true := by decide +kernel
lemma cert21xBlock8_3Mem : ∀ ns ∈ cert21xBlock8_3, Impossible cert21xG 8 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xBucket7Ok cert21xBlock8_3Ok
def cert21xBlock8_4Specs : List PoolSpec := [(9,[]),(3,[]),(8,[]),(10,[]),(13,[]),(12,[]),(11,[]),(7,[]),(0,[(1,2,4)]),(2,[(1,2,4)]),(0,[(1,3,4)]),(2,[(1,3,4)])]
def cert21xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert21xW cert21xR cert21xSlices cert21xBlock8_4Specs
def cert21xBlock8_4 : List NodeSpec := [([0,1,2,3,4,18,5,6],[0,3,4,5,6,7,8,9],[0]),([0,1,2,3,4,38,5,6],[1,2,10,11],[])]
lemma cert21xBlock8_4Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock8_4Pools cert21xAutos cert21xBucket7 8 cert21xBlock8_4 = true := by decide +kernel
lemma cert21xBlock8_4Mem : ∀ ns ∈ cert21xBlock8_4, Impossible cert21xG 8 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xBucket7Ok cert21xBlock8_4Ok
def cert21xNodes8 : List NodeSpec := cert21xBlock8_0 ++ cert21xBlock8_1 ++ cert21xBlock8_2 ++ cert21xBlock8_3 ++ cert21xBlock8_4
def cert21xBucket8 : BT (List (List Nat)) := buildBucketsBT cert21xW cert21xNodes8
lemma cert21xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert21xG 8 xs.toFinset) cert21xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert21xBlock8_0Mem cert21xBlock8_1Mem) cert21xBlock8_2Mem) cert21xBlock8_3Mem) cert21xBlock8_4Mem)
def cert21xBlock9_0Specs : List PoolSpec := [(14,[]),(2,[]),(13,[]),(12,[]),(11,[]),(0,[])]
def cert21xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert21xW cert21xR cert21xSlices cert21xBlock9_0Specs
def cert21xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert21xBlock9_0Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock9_0Pools cert21xAutos cert21xBucket8 9 cert21xBlock9_0 = true := by decide +kernel
lemma cert21xBlock9_0Mem : ∀ ns ∈ cert21xBlock9_0, Impossible cert21xG 9 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xBucket8Ok cert21xBlock9_0Ok
def cert21xNodes9 : List NodeSpec := cert21xBlock9_0
def cert21xBucket9 : BT (List (List Nat)) := buildBucketsBT cert21xW cert21xNodes9
lemma cert21xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert21xG 9 xs.toFinset) cert21xBucket9 := buildBucketsBT_of_mem cert21xBlock9_0Mem
lemma cert21xBound : Lower cert21xR cert21xG 10 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert21xBucket9Ok (by decide +kernel)
def cert36xR := varsOf 143
def cert36xG : Nat := 0xfcecfcecfcecfcecfcecfcecfcecfcecf8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8
lemma cert36xBound : Lower cert36xR cert36xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,2,130)]) (by decide +kernel) cert2xBound
def cert38xR : List Nat := varsOf 135
def cert38xG : Nat := 0xececececececececececececececececa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def cert38xPos : List Nat := [3,3,5,5,133,133,134]
def cert38xNeg : List Nat := [1,2,1,4,129,132,132]
def cert38xMask : Nat := fullMask 7
def cert38xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x43,0x2),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert38xSteps : List (Nat × Nat × Nat) := []
def cert38xW : BT Decor := buildWiresBT 2 cert38xBase cert38xSteps
def cert38xAutoList : List (List (Nat × Nat)) := [[]]
def cert38xAutos : BT (List (Nat × Nat)) := btOfList 1 cert38xAutoList
lemma cert38xPairs : goodPairs cert38xG cert38xPos cert38xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert38xBaseOk : ∀ x ∈ cert38xBase, faithful cert38xPos cert38xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert38xWOk : btAll (fun x => faithful cert38xPos cert38xNeg x ∧ x.1 < 2^256) cert38xW := buildWiresBT_faithful cert38xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert38xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert38xG = cert38xG) cert38xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert38xSliceList : List (Option (Nat × Nat)) := []
def cert38xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert38xSliceList
lemma cert38xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert38xR cert38xG p.1 p.2) cert38xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert38xR cert38xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert38xEmpty : BT (List (List Nat)) := BT.empty
lemma cert38xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert38xG (3 - 1) xs.toFinset) cert38xEmpty := trivial
def cert38xBlock3_0Specs : List PoolSpec := []
def cert38xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert38xW cert38xR cert38xSlices cert38xBlock3_0Specs
def cert38xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert38xBlock3_0Ok : checkNodesBT cert38xW cert38xG cert38xMask cert38xBlock3_0Pools cert38xAutos cert38xEmpty 3 cert38xBlock3_0 = true := by decide +kernel
lemma cert38xBlock3_0Mem : ∀ ns ∈ cert38xBlock3_0, Impossible cert38xG 3 (nodeValsBT cert38xW ns).toFinset := checkNodesBT_mem (by decide) cert38xPairs cert38xWOk (buildPoolsBT_sound cert38xSlicesOk) cert38xAutosOk cert38xEmptyOk cert38xBlock3_0Ok
def cert38xNodes3 : List NodeSpec := cert38xBlock3_0
def cert38xBucket3 : BT (List (List Nat)) := buildBucketsBT cert38xW cert38xNodes3
lemma cert38xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert38xG 3 xs.toFinset) cert38xBucket3 := buildBucketsBT_of_mem cert38xBlock3_0Mem
lemma cert38xBound : Lower cert38xR cert38xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 7,2,130)]) (by decide +kernel) cert38xBucket3Ok (by decide +kernel)
def cert37xR := varsOf 199
def cert37xG : Nat := 0xffffffffffffffffececececececececa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
lemma cert37xBound : Lower cert37xR cert37xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,128,192)]) (by decide +kernel) cert38xBound
def cert39xR := varsOf 199
def cert39xG : Nat := 0xfffffffffffffffffcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
lemma cert39xBound : Lower cert39xR cert39xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert10xBound
def cert40xR := varsOf 211
def cert40xG : Nat := 0xffffffffffffffffcccccccccccccccccccc8888cccc8888cccc8888cccc8888
lemma cert40xBound : Lower cert40xR cert40xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) cert10xBound
def cert41xR := varsOf 211
def cert41xG : Nat := 0xffffffffffffffffeeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
lemma cert41xBound : Lower cert41xR cert41xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert18xBound
def cert42xR := varsOf 218
def cert42xG : Nat := 0xffffffffffffffffffccccccffccccccffcc0000ffcc0000ffcc0000ffcc0000
lemma cert42xBound : Lower cert42xR cert42xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,128,192)]) (by decide +kernel) cert17xBound
def cert43xR := varsOf 211
def cert43xG : Nat := 0xffffffffffffffffffffccccffffccccffff8888ffff8888ffff8888ffff8888
lemma cert43xBound : Lower cert43xR cert43xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert10xBound
def cert44xR := varsOf 157
def cert44xG : Nat := 0xffffffffffffffffffffffffffffffffffa0f0a0ffa0f0a0ffa0f0a0ffa0f0a0
lemma cert44xBound : Lower cert44xR cert44xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert5xBound
def cert45xR := varsOf 93
def cert45xG : Nat := 0xffffffffffffffffffa0f0a0ffa0f0a0ffffffffffffffffffa0f0a0ffa0f0a0
lemma cert45xBound : Lower cert45xR cert45xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert5xBound
def cert46xR := varsOf 218
def cert46xG : Nat := 0xffffffffffffffffffccffccffccffccffccff00ffccff00ffccff00ffccff00
lemma cert46xBound : Lower cert46xR cert46xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert18xBound
def cert47xR : List Nat := varsOf 207
def cert47xG : Nat := 0xfffffffffffffffffcecfcecfcecfcecf8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8
def cert47xPos : List Nat := [3,3,5,5,11,11,12,12,14,14,67,67,69,76,130,130,133,133,134,134,138,140,192,193,193,196,200]
def cert47xNeg : List Nat := [1,2,1,4,9,10,4,8,6,10,65,66,65,68,2,128,129,132,6,132,10,132,128,65,129,132,136]
def cert47xMask : Nat := fullMask 27
def cert47xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1831c3f,0x1811415),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1ccf33,0x144b22),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x22f33cc,0x22e2148),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x43023f0,0x41002b0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c03c00,0x803c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x76b8000)]
def cert47xSteps : List (Nat × Nat × Nat) := []
def cert47xW : BT Decor := buildWiresBT 3 cert47xBase cert47xSteps
def cert47xAutoList : List (List (Nat × Nat)) := [[]]
def cert47xAutos : BT (List (Nat × Nat)) := btOfList 1 cert47xAutoList
lemma cert47xPairs : goodPairs cert47xG cert47xPos cert47xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert47xBaseOk : ∀ x ∈ cert47xBase, faithful cert47xPos cert47xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert47xWOk : btAll (fun x => faithful cert47xPos cert47xNeg x ∧ x.1 < 2^256) cert47xW := buildWiresBT_faithful cert47xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert47xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert47xG = cert47xG) cert47xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert47xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 64,4),some (subcubeFast 72 0,4),some (subcubeFast 4 8,4)]
def cert47xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert47xSliceList
lemma cert47xSlice0 : Slice cert47xR cert47xG (subcubeFast 128 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert47xSlice1 : Slice cert47xR cert47xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert38xR) (qGoal := cert38xG) (by decide +kernel) cert38xBound
lemma cert47xSlice2 : Slice cert47xR cert47xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert10xR) (qGoal := cert10xG) (by decide +kernel) cert10xBound
lemma cert47xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert47xR cert47xG p.1 p.2) cert47xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert47xR cert47xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert47xSlice0) (forall_cons (fun _ h => by cases h; exact cert47xSlice1) (forall_cons (fun _ h => by cases h; exact cert47xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert47xEmpty : BT (List (List Nat)) := BT.empty
lemma cert47xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert47xG (6 - 1) xs.toFinset) cert47xEmpty := trivial
def cert47xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert47xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert47xW cert47xR cert47xSlices cert47xBlock6_0Specs
def cert47xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert47xBlock6_0Ok : checkNodesBT cert47xW cert47xG cert47xMask cert47xBlock6_0Pools cert47xAutos cert47xEmpty 6 cert47xBlock6_0 = true := by decide +kernel
lemma cert47xBlock6_0Mem : ∀ ns ∈ cert47xBlock6_0, Impossible cert47xG 6 (nodeValsBT cert47xW ns).toFinset := checkNodesBT_mem (by decide) cert47xPairs cert47xWOk (buildPoolsBT_sound cert47xSlicesOk) cert47xAutosOk cert47xEmptyOk cert47xBlock6_0Ok
def cert47xNodes6 : List NodeSpec := cert47xBlock6_0
def cert47xBucket6 : BT (List (List Nat)) := buildBucketsBT cert47xW cert47xNodes6
lemma cert47xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert47xG 6 xs.toFinset) cert47xBucket6 := buildBucketsBT_of_mem cert47xBlock6_0Mem
lemma cert47xBound : Lower cert47xR cert47xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert47xBucket6Ok (by decide +kernel)
def cert48xR : List Nat := varsOf 215
def cert48xG : Nat := 0xffffffffffffffffececececececececececa8a8ececa8a8ececa8a8ececa8a8
def cert48xPos : List Nat := [3,3,5,5,18,18,21,21,22,22,67,69,82,82,130,130,133,133,134,192,193,193,196,208,208]
def cert48xNeg : List Nat := [1,2,1,4,2,16,17,20,6,20,66,65,66,80,2,128,129,132,6,128,65,129,132,80,144]
def cert48xMask : Nat := fullMask 25
def cert48xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x330ccf,0x310845),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f733,0x45512),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x470bcc,0x460388),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x18033f0,0x18022e0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1f83c00,0x903c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1ffc000,0x16b8000)]
def cert48xSteps : List (Nat × Nat × Nat) := [(2,1,3)]
def cert48xW : BT Decor := buildWiresBT 3 cert48xBase cert48xSteps
def cert48xAutoList : List (List (Nat × Nat)) := [[]]
def cert48xAutos : BT (List (Nat × Nat)) := btOfList 1 cert48xAutoList
lemma cert48xPairs : goodPairs cert48xG cert48xPos cert48xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert48xBaseOk : ∀ x ∈ cert48xBase, faithful cert48xPos cert48xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert48xWOk : btAll (fun x => faithful cert48xPos cert48xNeg x ∧ x.1 < 2^256) cert48xW := buildWiresBT_faithful cert48xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert48xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert48xG = cert48xG) cert48xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert48xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,4),some (subcubeFast 128 64,4),some (subcubeFast 80 0,4),some (subcubeFast 5 0,4),some (subcubeFast 1 4,4)]
def cert48xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert48xSliceList
lemma cert48xSlice0 : Slice cert48xR cert48xG (subcubeFast 192 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert48xSlice1 : Slice cert48xR cert48xG (subcubeFast 128 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert48xSlice2 : Slice cert48xR cert48xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert38xR) (qGoal := cert38xG) (by decide +kernel) cert38xBound
lemma cert48xSlice3 : Slice cert48xR cert48xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert48xSlice4 : Slice cert48xR cert48xG (subcubeFast 1 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert48xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert48xR cert48xG p.1 p.2) cert48xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert48xR cert48xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert48xSlice0) (forall_cons (fun _ h => by cases h; exact cert48xSlice1) (forall_cons (fun _ h => by cases h; exact cert48xSlice2) (forall_cons (fun _ h => by cases h; exact cert48xSlice3) (forall_cons (fun _ h => by cases h; exact cert48xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert48xEmpty : BT (List (List Nat)) := BT.empty
lemma cert48xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG (5 - 1) xs.toFinset) cert48xEmpty := trivial
def cert48xBlock5_0Specs : List PoolSpec := []
def cert48xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert48xW cert48xR cert48xSlices cert48xBlock5_0Specs
def cert48xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert48xBlock5_0Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock5_0Pools cert48xAutos cert48xEmpty 5 cert48xBlock5_0 = true := by decide +kernel
lemma cert48xBlock5_0Mem : ∀ ns ∈ cert48xBlock5_0, Impossible cert48xG 5 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xEmptyOk cert48xBlock5_0Ok
def cert48xNodes5 : List NodeSpec := cert48xBlock5_0
def cert48xBucket5 : BT (List (List Nat)) := buildBucketsBT cert48xW cert48xNodes5
lemma cert48xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG 5 xs.toFinset) cert48xBucket5 := buildBucketsBT_of_mem cert48xBlock5_0Mem
def cert48xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert48xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert48xW cert48xR cert48xSlices cert48xBlock6_0Specs
def cert48xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert48xBlock6_0Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock6_0Pools cert48xAutos cert48xBucket5 6 cert48xBlock6_0 = true := by decide +kernel
lemma cert48xBlock6_0Mem : ∀ ns ∈ cert48xBlock6_0, Impossible cert48xG 6 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xBucket5Ok cert48xBlock6_0Ok
def cert48xNodes6 : List NodeSpec := cert48xBlock6_0
def cert48xBucket6 : BT (List (List Nat)) := buildBucketsBT cert48xW cert48xNodes6
lemma cert48xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG 6 xs.toFinset) cert48xBucket6 := buildBucketsBT_of_mem cert48xBlock6_0Mem
lemma cert48xBound : Lower cert48xR cert48xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert48xBucket6Ok (by decide +kernel)
def cert49xR : List Nat := varsOf 219
def cert49xG : Nat := 0xffffffffffffffffffccccccffccccccffcc8888ffcc8888ffcc8888ffcc8888
def cert49xPos : List Nat := [3,3,11,11,18,18,24,24,25,25,67,67,82,88,130,130,138,152,152,192,192,193,193,200,208,208]
def cert49xNeg : List Nat := [1,2,9,10,2,16,8,16,9,17,65,66,66,80,2,128,10,136,144,64,128,65,129,136,80,144]
def cert49xMask : Nat := fullMask 26
def cert49xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x600f0f,0x600705),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1dc3f,0x1581a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8723cc,0x83014c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x30633f0,0x30422a0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f83c00,0x1283c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2d68000)]
def cert49xSteps : List (Nat × Nat × Nat) := [(3,0,1)]
def cert49xW : BT Decor := buildWiresBT 3 cert49xBase cert49xSteps
def cert49xAutoList : List (List (Nat × Nat)) := [[]]
def cert49xAutos : BT (List (Nat × Nat)) := btOfList 1 cert49xAutoList
lemma cert49xPairs : goodPairs cert49xG cert49xPos cert49xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert49xBaseOk : ∀ x ∈ cert49xBase, faithful cert49xPos cert49xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert49xWOk : btAll (fun x => faithful cert49xPos cert49xNeg x ∧ x.1 < 2^256) cert49xW := buildWiresBT_faithful cert49xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert49xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert49xG = cert49xG) cert49xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert49xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,4),some (subcubeFast 128 64,4),some (subcubeFast 65 0,4),some (subcubeFast 24 0,4),some (subcubeFast 16 8,4)]
def cert49xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert49xSliceList
lemma cert49xSlice0 : Slice cert49xR cert49xG (subcubeFast 192 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert49xSlice1 : Slice cert49xR cert49xG (subcubeFast 128 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert49xSlice2 : Slice cert49xR cert49xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert49xSlice3 : Slice cert49xR cert49xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert10xR) (qGoal := cert10xG) (by decide +kernel) cert10xBound
lemma cert49xSlice4 : Slice cert49xR cert49xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert10xR) (qGoal := cert10xG) (by decide +kernel) cert10xBound
lemma cert49xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert49xR cert49xG p.1 p.2) cert49xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert49xR cert49xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert49xSlice0) (forall_cons (fun _ h => by cases h; exact cert49xSlice1) (forall_cons (fun _ h => by cases h; exact cert49xSlice2) (forall_cons (fun _ h => by cases h; exact cert49xSlice3) (forall_cons (fun _ h => by cases h; exact cert49xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert49xEmpty : BT (List (List Nat)) := BT.empty
lemma cert49xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert49xG (5 - 1) xs.toFinset) cert49xEmpty := trivial
def cert49xBlock5_0Specs : List PoolSpec := []
def cert49xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert49xW cert49xR cert49xSlices cert49xBlock5_0Specs
def cert49xBlock5_0 : List NodeSpec := [([6,1,2,3,4,5],[],[])]
lemma cert49xBlock5_0Ok : checkNodesBT cert49xW cert49xG cert49xMask cert49xBlock5_0Pools cert49xAutos cert49xEmpty 5 cert49xBlock5_0 = true := by decide +kernel
lemma cert49xBlock5_0Mem : ∀ ns ∈ cert49xBlock5_0, Impossible cert49xG 5 (nodeValsBT cert49xW ns).toFinset := checkNodesBT_mem (by decide) cert49xPairs cert49xWOk (buildPoolsBT_sound cert49xSlicesOk) cert49xAutosOk cert49xEmptyOk cert49xBlock5_0Ok
def cert49xNodes5 : List NodeSpec := cert49xBlock5_0
def cert49xBucket5 : BT (List (List Nat)) := buildBucketsBT cert49xW cert49xNodes5
lemma cert49xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert49xG 5 xs.toFinset) cert49xBucket5 := buildBucketsBT_of_mem cert49xBlock5_0Mem
def cert49xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert49xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert49xW cert49xR cert49xSlices cert49xBlock6_0Specs
def cert49xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert49xBlock6_0Ok : checkNodesBT cert49xW cert49xG cert49xMask cert49xBlock6_0Pools cert49xAutos cert49xBucket5 6 cert49xBlock6_0 = true := by decide +kernel
lemma cert49xBlock6_0Mem : ∀ ns ∈ cert49xBlock6_0, Impossible cert49xG 6 (nodeValsBT cert49xW ns).toFinset := checkNodesBT_mem (by decide) cert49xPairs cert49xWOk (buildPoolsBT_sound cert49xSlicesOk) cert49xAutosOk cert49xBucket5Ok cert49xBlock6_0Ok
def cert49xNodes6 : List NodeSpec := cert49xBlock6_0
def cert49xBucket6 : BT (List (List Nat)) := buildBucketsBT cert49xW cert49xNodes6
lemma cert49xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert49xG 6 xs.toFinset) cert49xBucket6 := buildBucketsBT_of_mem cert49xBlock6_0Mem
lemma cert49xBound : Lower cert49xR cert49xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,16,24),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert49xBucket6Ok (by decide +kernel)
def cert35xR : List Nat := varsOf 223
def cert35xG : Nat := 0xffffffffffffffffffecfcecffecfcecffecf8a8ffecf8a8ffecf8a8ffecf8a8
def cert35xPos : List Nat := [3,3,3,3,3,3,5,5,5,5,5,7,7,11,11,11,12,12,12,13,14,14,18,18,18,18,18,19,21,21,22,22,24,24,24,25,25,26,28,67,67,69,75,75,76,78,78,82,82,85,85,86,86,88,89,89,130,130,131,133,134,134,138,138,140,140,146,149,149,152,153,153,192,192,193,193,196,200,208,208]
def cert35xNeg : List Nat := [0,1,2,6,9,10,1,4,6,9,20,1,6,1,9,10,4,8,10,9,6,10,0,2,6,10,16,17,17,20,6,20,8,10,16,9,17,10,20,65,66,65,73,74,68,70,74,66,80,81,84,70,84,72,73,81,2,128,129,129,6,132,10,136,132,136,144,145,148,136,137,145,64,128,65,129,132,136,80,144]
def cert35xMask : Nat := fullMask 80
def cert35xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcd80cc60f983808ffff,0xcc80cc2069818086a52),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f719eda0cff0f83f,0x5108e92243b4912c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x101b381e7240f03f1fc0,0x1011301c3040e1111588),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x20e3c0e07c7f003fe000,0x2062c0604c2b022ec230),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc0fc00ff807fffc00000,0xc09c00970054bc000400),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xff0000ffff8000000000,0x450000ffff8000000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffff00000000000000,0xbaffae00000000000000)]
def cert35xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,4),(1,7,4),(2,7,4),(3,0,1),(1,11,4),(1,0,3),(1,0,2),(3,1,13),(3,2,13),(1,1,4),(3,1,8),(1,1,2),(3,0,19),(2,19,4),(2,1,2),(1,22,3),(1,22,4),(1,1,3),(3,0,25),(2,25,4),(2,1,3),(1,28,0),(1,28,2),(3,0,17),(2,1,4),(1,32,0),(1,2,4),(1,2,3),(3,1,34),(3,3,34),(1,3,4)]
def cert35xW : BT Decor := buildWiresBT 6 cert35xBase cert35xSteps
def cert35xAutoList : List (List (Nat × Nat)) := [[]]
def cert35xAutos : BT (List (Nat × Nat)) := btOfList 1 cert35xAutoList
lemma cert35xPairs : goodPairs cert35xG cert35xPos cert35xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert35xBaseOk : ∀ x ∈ cert35xBase, faithful cert35xPos cert35xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert35xWOk : btAll (fun x => faithful cert35xPos cert35xNeg x ∧ x.1 < 2^256) cert35xW := buildWiresBT_faithful cert35xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert35xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert35xG = cert35xG) cert35xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert35xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,7),some (subcubeFast 128 64,7),some (subcubeFast 80 0,5),some (subcubeFast 24 0,5),some (subcubeFast 16 8,5),some (subcubeFast 12 0,5),some (subcubeFast 8 4,5),some (subcubeFast 5 0,5),some (subcubeFast 4 8,5),some (subcubeFast 2 64,5),some (subcubeFast 2 128,5),some (subcubeFast 1 4,5),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7),some (subcubeFast 1 0,7)]
def cert35xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert35xSliceList
lemma cert35xSlice0 : Slice cert35xR cert35xG (subcubeFast 192 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert1xR) (qGoal := cert1xG) (by decide +kernel) cert1xBound
lemma cert35xSlice1 : Slice cert35xR cert35xG (subcubeFast 128 64) 7 := slice_fast_direct (zDead := 0) (qRoots := cert1xR) (qGoal := cert1xG) (by decide +kernel) cert1xBound
lemma cert35xSlice2 : Slice cert35xR cert35xG (subcubeFast 80 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert36xR) (qGoal := cert36xG) (by decide +kernel) cert36xBound
lemma cert35xSlice3 : Slice cert35xR cert35xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert37xR) (qGoal := cert37xG) (by decide +kernel) cert37xBound
lemma cert35xSlice4 : Slice cert35xR cert35xG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert39xR) (qGoal := cert39xG) (by decide +kernel) cert39xBound
lemma cert35xSlice5 : Slice cert35xR cert35xG (subcubeFast 12 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert40xR) (qGoal := cert40xG) (by decide +kernel) cert40xBound
lemma cert35xSlice6 : Slice cert35xR cert35xG (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert41xR) (qGoal := cert41xG) (by decide +kernel) cert41xBound
lemma cert35xSlice7 : Slice cert35xR cert35xG (subcubeFast 5 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert35xSlice8 : Slice cert35xR cert35xG (subcubeFast 4 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert43xR) (qGoal := cert43xG) (by decide +kernel) cert43xBound
lemma cert35xSlice9 : Slice cert35xR cert35xG (subcubeFast 2 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert44xR) (qGoal := cert44xG) (by decide +kernel) cert44xBound
lemma cert35xSlice10 : Slice cert35xR cert35xG (subcubeFast 2 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert45xR) (qGoal := cert45xG) (by decide +kernel) cert45xBound
lemma cert35xSlice11 : Slice cert35xR cert35xG (subcubeFast 1 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert46xR) (qGoal := cert46xG) (by decide +kernel) cert46xBound
lemma cert35xSlice12 : Slice cert35xR cert35xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert47xR) (qGoal := cert47xG) (by decide +kernel) cert47xBound
lemma cert35xSlice13 : Slice cert35xR cert35xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert35xSlice14 : Slice cert35xR cert35xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert49xR) (qGoal := cert49xG) (by decide +kernel) cert49xBound
lemma cert35xSlice15 : Slice cert35xR cert35xG (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert35xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert35xR cert35xG p.1 p.2) cert35xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert35xR cert35xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert35xSlice0) (forall_cons (fun _ h => by cases h; exact cert35xSlice1) (forall_cons (fun _ h => by cases h; exact cert35xSlice2) (forall_cons (fun _ h => by cases h; exact cert35xSlice3) (forall_cons (fun _ h => by cases h; exact cert35xSlice4) (forall_cons (fun _ h => by cases h; exact cert35xSlice5) (forall_cons (fun _ h => by cases h; exact cert35xSlice6) (forall_cons (fun _ h => by cases h; exact cert35xSlice7) (forall_cons (fun _ h => by cases h; exact cert35xSlice8) (forall_cons (fun _ h => by cases h; exact cert35xSlice9) (forall_cons (fun _ h => by cases h; exact cert35xSlice10) (forall_cons (fun _ h => by cases h; exact cert35xSlice11) (forall_cons (fun _ h => by cases h; exact cert35xSlice12) (forall_cons (fun _ h => by cases h; exact cert35xSlice13) (forall_cons (fun _ h => by cases h; exact cert35xSlice14) (forall_cons (fun _ h => by cases h; exact cert35xSlice15) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))
def cert35xEmpty : BT (List (List Nat)) := BT.empty
lemma cert35xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert35xG (7 - 1) xs.toFinset) cert35xEmpty := trivial
def cert35xBlock7_0Specs : List PoolSpec := [(7,[]),(13,[(2,1,4)])]
def cert35xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert35xW cert35xR cert35xSlices cert35xBlock7_0Specs
def cert35xBlock7_0 : List NodeSpec := [([32,0,1,2,3,34,5,6],[0,1],[]),([10,0,1,2,3,4,5,6],[],[]),([21,0,1,2,3,4,5,6],[],[])]
lemma cert35xBlock7_0Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock7_0Pools cert35xAutos cert35xEmpty 7 cert35xBlock7_0 = true := by decide +kernel
lemma cert35xBlock7_0Mem : ∀ ns ∈ cert35xBlock7_0, Impossible cert35xG 7 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock7_0Ok
def cert35xBlock7_1Specs : List PoolSpec := [(0,[(1,0,3),(3,2,13)]),(1,[(1,0,3),(3,2,13)]),(0,[(1,1,3),(2,25,4)]),(1,[(1,1,3),(2,25,4)]),(0,[(1,2,4),(3,3,34)]),(1,[(1,2,4),(3,3,34)])]
def cert35xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 3 cert35xW cert35xR cert35xSlices cert35xBlock7_1Specs
def cert35xBlock7_1 : List NodeSpec := [([27,0,1,2,3,5,6],[2,3],[]),([37,0,1,2,4,5,6],[4,5],[]),([16,0,1,3,4,5,6],[0,1],[])]
lemma cert35xBlock7_1Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock7_1Pools cert35xAutos cert35xEmpty 7 cert35xBlock7_1 = true := by decide +kernel
lemma cert35xBlock7_1Mem : ∀ ns ∈ cert35xBlock7_1, Impossible cert35xG 7 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock7_1Ok
def cert35xBlock7_2Specs : List PoolSpec := [(3,[]),(1,[(1,0,4),(3,1,8)]),(5,[])]
def cert35xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert35xW cert35xR cert35xSlices cert35xBlock7_2Specs
def cert35xBlock7_2 : List NodeSpec := [([15,0,1,2,3,4,5,6],[0],[]),([18,0,1,2,3,4,5,6],[1],[]),([36,0,1,2,3,4,5,6],[2],[])]
lemma cert35xBlock7_2Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock7_2Pools cert35xAutos cert35xEmpty 7 cert35xBlock7_2 = true := by decide +kernel
lemma cert35xBlock7_2Mem : ∀ ns ∈ cert35xBlock7_2, Impossible cert35xG 7 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock7_2Ok
def cert35xBlock7_3Specs : List PoolSpec := [(3,[]),(14,[(3,0,1)]),(0,[(1,1,2),(3,0,19)]),(1,[(1,1,2),(3,0,19)])]
def cert35xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert35xW cert35xR cert35xSlices cert35xBlock7_3Specs
def cert35xBlock7_3 : List NodeSpec := [([11,1,2,3,13,4,5,6],[0,1],[]),([20,1,2,3,4,5,6],[2,3],[]),([26,0,1,2,3,4,5,6],[],[])]
lemma cert35xBlock7_3Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock7_3Pools cert35xAutos cert35xEmpty 7 cert35xBlock7_3 = true := by decide +kernel
lemma cert35xBlock7_3Mem : ∀ ns ∈ cert35xBlock7_3, Impossible cert35xG 7 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock7_3Ok
def cert35xBlock7_4Specs : List PoolSpec := []
def cert35xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert35xW cert35xR cert35xSlices cert35xBlock7_4Specs
def cert35xBlock7_4 : List NodeSpec := [([31,0,1,2,3,4,5,6],[],[]),([0,33,1,2,3,4,5,6],[],[]),([0,29,1,2,3,4,5,6],[],[])]
lemma cert35xBlock7_4Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock7_4Pools cert35xAutos cert35xEmpty 7 cert35xBlock7_4 = true := by decide +kernel
lemma cert35xBlock7_4Mem : ∀ ns ∈ cert35xBlock7_4, Impossible cert35xG 7 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock7_4Ok
def cert35xBlock7_5Specs : List PoolSpec := []
def cert35xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert35xW cert35xR cert35xSlices cert35xBlock7_5Specs
def cert35xBlock7_5 : List NodeSpec := [([0,1,2,3,4,24,5,6],[],[]),([0,1,2,3,4,12,5,6],[],[]),([0,1,2,3,4,9,5,6],[],[])]
lemma cert35xBlock7_5Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock7_5Pools cert35xAutos cert35xEmpty 7 cert35xBlock7_5 = true := by decide +kernel
lemma cert35xBlock7_5Mem : ∀ ns ∈ cert35xBlock7_5, Impossible cert35xG 7 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock7_5Ok
def cert35xBlock7_6Specs : List PoolSpec := [(10,[]),(7,[])]
def cert35xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert35xW cert35xR cert35xSlices cert35xBlock7_6Specs
def cert35xBlock7_6 : List NodeSpec := [([0,1,2,3,8,17,5,6],[1],[]),([0,1,2,23,4,5,6],[0],[]),([0,1,30,3,4,5,6],[0],[])]
lemma cert35xBlock7_6Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock7_6Pools cert35xAutos cert35xEmpty 7 cert35xBlock7_6 = true := by decide +kernel
lemma cert35xBlock7_6Mem : ∀ ns ∈ cert35xBlock7_6, Impossible cert35xG 7 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock7_6Ok
def cert35xBlock7_7Specs : List PoolSpec := [(2,[])]
def cert35xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert35xW cert35xR cert35xSlices cert35xBlock7_7Specs
def cert35xBlock7_7 : List NodeSpec := [([1,7,2,3,4,8,5,6],[0],[])]
lemma cert35xBlock7_7Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock7_7Pools cert35xAutos cert35xEmpty 7 cert35xBlock7_7 = true := by decide +kernel
lemma cert35xBlock7_7Mem : ∀ ns ∈ cert35xBlock7_7, Impossible cert35xG 7 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock7_7Ok
def cert35xNodes7 : List NodeSpec := cert35xBlock7_0 ++ cert35xBlock7_1 ++ cert35xBlock7_2 ++ cert35xBlock7_3 ++ cert35xBlock7_4 ++ cert35xBlock7_5 ++ cert35xBlock7_6 ++ cert35xBlock7_7
def cert35xBucket7 : BT (List (List Nat)) := buildBucketsBT cert35xW cert35xNodes7
lemma cert35xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert35xG 7 xs.toFinset) cert35xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert35xBlock7_0Mem cert35xBlock7_1Mem) cert35xBlock7_2Mem) cert35xBlock7_3Mem) cert35xBlock7_4Mem) cert35xBlock7_5Mem) cert35xBlock7_6Mem) cert35xBlock7_7Mem)
def cert35xBlock8_0Specs : List PoolSpec := [(2,[]),(11,[]),(8,[]),(10,[]),(1,[]),(6,[]),(7,[]),(4,[]),(13,[]),(14,[]),(12,[]),(0,[(2,1,2)]),(0,[(2,1,3)]),(13,[(2,1,4)]),(0,[(2,1,4)])]
def cert35xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert35xW cert35xR cert35xSlices cert35xBlock8_0Specs
def cert35xBlock8_0 : List NodeSpec := [([32,0,1,2,3,4,5,6],[3,4,5,6,7,10,13,14],[0]),([28,0,1,2,3,4,5,6],[2,3,4,6,7,9,12],[0]),([22,0,1,2,3,4,5,6],[0,1,3,4,5,8,11],[0])]
lemma cert35xBlock8_0Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock8_0Pools cert35xAutos cert35xBucket7 8 cert35xBlock8_0 = true := by decide +kernel
lemma cert35xBlock8_0Mem : ∀ ns ∈ cert35xBlock8_0, Impossible cert35xG 8 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xBucket7Ok cert35xBlock8_0Ok
def cert35xBlock8_1Specs : List PoolSpec := [(0,[(1,0,1)]),(11,[]),(3,[]),(8,[]),(9,[]),(15,[]),(1,[(1,0,1)]),(14,[(3,0,1)]),(10,[]),(0,[(3,0,1)]),(1,[]),(6,[]),(7,[]),(0,[(1,0,2)]),(1,[(1,0,2)])]
def cert35xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert35xW cert35xR cert35xSlices cert35xBlock8_1Specs
def cert35xBlock8_1 : List NodeSpec := [([11,0,1,2,3,4,5,6],[1,2,3,5,7,8,9,10],[0]),([0,1,7,2,3,4,5,6],[0,1,2,3,4,5,6],[0]),([0,1,2,14,3,4,5,6],[11,12,13,14],[])]
lemma cert35xBlock8_1Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock8_1Pools cert35xAutos cert35xBucket7 8 cert35xBlock8_1 = true := by decide +kernel
lemma cert35xBlock8_1Mem : ∀ ns ∈ cert35xBlock8_1, Impossible cert35xG 8 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xBucket7Ok cert35xBlock8_1Ok
def cert35xBlock8_2Specs : List PoolSpec := [(2,[]),(11,[]),(8,[]),(9,[]),(15,[]),(6,[]),(7,[]),(0,[(1,0,3)]),(4,[]),(13,[]),(14,[]),(1,[(1,0,3)]),(12,[]),(0,[(1,1,2)]),(1,[(1,1,2)]),(0,[(1,1,3)]),(1,[(1,1,3)])]
def cert35xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 5 cert35xW cert35xR cert35xSlices cert35xBlock8_2Specs
def cert35xBlock8_2 : List NodeSpec := [([0,1,2,19,3,4,5,6],[0,1,4,5,10,13,14],[0]),([0,1,2,3,13,4,5,6],[2,3,4,7,8,9,10,11],[0]),([0,1,2,3,25,4,5,6],[2,6,8,9,12,15,16],[0])]
lemma cert35xBlock8_2Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock8_2Pools cert35xAutos cert35xBucket7 8 cert35xBlock8_2 = true := by decide +kernel
lemma cert35xBlock8_2Mem : ∀ ns ∈ cert35xBlock8_2, Impossible cert35xG 8 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xBucket7Ok cert35xBlock8_2Ok
def cert35xBlock8_3Specs : List PoolSpec := [(11,[]),(9,[]),(15,[]),(6,[]),(7,[]),(4,[]),(0,[(1,0,4)]),(12,[]),(14,[(1,0,4)]),(1,[(1,0,4)]),(13,[(1,0,4)]),(0,[(1,1,4)]),(1,[(1,1,4)]),(5,[]),(0,[(1,2,3)]),(1,[(1,2,3)])]
def cert35xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert35xW cert35xR cert35xSlices cert35xBlock8_3Specs
def cert35xBlock8_3 : List NodeSpec := [([0,1,2,3,35,4,5,6],[5,13,14,15],[]),([0,1,2,3,4,8,5,6],[0,1,2,3,5,6,7,8,9,10],[0]),([0,1,2,3,4,17,5,6],[1,3,4,5,7,11,12],[0])]
lemma cert35xBlock8_3Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock8_3Pools cert35xAutos cert35xBucket7 8 cert35xBlock8_3 = true := by decide +kernel
lemma cert35xBlock8_3Mem : ∀ ns ∈ cert35xBlock8_3, Impossible cert35xG 8 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xBucket7Ok cert35xBlock8_3Ok
def cert35xBlock8_4Specs : List PoolSpec := [(11,[]),(3,[]),(8,[]),(9,[]),(6,[]),(13,[]),(14,[]),(12,[]),(0,[(1,2,4)]),(1,[(1,2,4)]),(0,[(1,3,4)]),(1,[(1,3,4)])]
def cert35xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert35xW cert35xR cert35xSlices cert35xBlock8_4Specs
def cert35xBlock8_4 : List NodeSpec := [([0,1,2,3,4,34,5,6],[0,3,4,5,6,7,8,9],[0]),([0,1,2,3,4,38,5,6],[1,2,10,11],[])]
lemma cert35xBlock8_4Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock8_4Pools cert35xAutos cert35xBucket7 8 cert35xBlock8_4 = true := by decide +kernel
lemma cert35xBlock8_4Mem : ∀ ns ∈ cert35xBlock8_4, Impossible cert35xG 8 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xBucket7Ok cert35xBlock8_4Ok
def cert35xNodes8 : List NodeSpec := cert35xBlock8_0 ++ cert35xBlock8_1 ++ cert35xBlock8_2 ++ cert35xBlock8_3 ++ cert35xBlock8_4
def cert35xBucket8 : BT (List (List Nat)) := buildBucketsBT cert35xW cert35xNodes8
lemma cert35xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert35xG 8 xs.toFinset) cert35xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert35xBlock8_0Mem cert35xBlock8_1Mem) cert35xBlock8_2Mem) cert35xBlock8_3Mem) cert35xBlock8_4Mem)
def cert35xBlock9_0Specs : List PoolSpec := [(15,[]),(1,[]),(13,[]),(14,[]),(12,[]),(0,[])]
def cert35xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert35xW cert35xR cert35xSlices cert35xBlock9_0Specs
def cert35xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert35xBlock9_0Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock9_0Pools cert35xAutos cert35xBucket8 9 cert35xBlock9_0 = true := by decide +kernel
lemma cert35xBlock9_0Mem : ∀ ns ∈ cert35xBlock9_0, Impossible cert35xG 9 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xBucket8Ok cert35xBlock9_0Ok
def cert35xNodes9 : List NodeSpec := cert35xBlock9_0
def cert35xBucket9 : BT (List (List Nat)) := buildBucketsBT cert35xW cert35xNodes9
lemma cert35xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert35xG 9 xs.toFinset) cert35xBucket9 := buildBucketsBT_of_mem cert35xBlock9_0Mem
lemma cert35xBound : Lower cert35xR cert35xG 10 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert35xBucket9Ok (by decide +kernel)
def cert51xR := varsOf 47
def cert51xG : Nat := 0xfaaafaaaf8a8f8a8faaafaaaf8a8f8a8faaafaaaf8a8f8a8faaafaaaf8a8f8a8
lemma cert51xBound : Lower cert51xR cert51xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) cert2xBound
def cert52xR := varsOf 47
def cert52xG : Nat := 0xfffffffff8a8f8a8fffffffff8a8f8a8fffffffff8a8f8a8fffffffff8a8f8a8
lemma cert52xBound : Lower cert52xR cert52xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert2xBound
def cert53xR := varsOf 47
def cert53xG : Nat := 0xfeeefeeefcecfcecfeeefeeefcecfcecfeeefeeefcecfcecfeeefeeefcecfcec
lemma cert53xBound : Lower cert53xR cert53xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert14xBound
def cert54xR := varsOf 143
def cert54xG : Nat := 0xfffffffffffffffffffffffffffffffff8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8
lemma cert54xBound : Lower cert54xR cert54xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert2xBound
def cert55xR := varsOf 109
def cert55xG : Nat := 0xfffffffffffffffffaaafaaaf0a0f0a0fffffffffffffffffaaafaaaf0a0f0a0
lemma cert55xBound : Lower cert55xR cert55xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert14xBound
def cert56xR := varsOf 234
def cert56xG : Nat := 0xffffffffffffffffffccffccffccffccffffffffff00ff00ff00ff00ff00ff00
lemma cert56xBound : Lower cert56xR cert56xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert12xBound
def cert57xR : List Nat := varsOf 175
def cert57xG : Nat := 0xfeeefeeefcecfcecfeeefeeefcecfcecfaaafaaaf8a8f8a8faaafaaaf8a8f8a8
def cert57xPos : List Nat := [3,3,5,5,11,11,12,12,14,14,33,33,41,41,44,44,130,130,133,134,134,138,140,161,161,162,162]
def cert57xNeg : List Nat := [1,2,1,4,9,10,4,8,6,10,1,32,9,40,36,40,2,128,129,6,132,10,132,129,160,34,160]
def cert57xMask : Nat := fullMask 27
def cert57xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1843c3f,0x841415),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x63b0333,0x2290322),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x5cc3cc,0x584148),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x60f3f0,0x20b2b0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x780fc00,0x700e800),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x5d60000)]
def cert57xSteps : List (Nat × Nat × Nat) := [(2,0,4)]
def cert57xW : BT Decor := buildWiresBT 3 cert57xBase cert57xSteps
def cert57xAutoList : List (List (Nat × Nat)) := [[]]
def cert57xAutos : BT (List (Nat × Nat)) := btOfList 1 cert57xAutoList
lemma cert57xPairs : goodPairs cert57xG cert57xPos cert57xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert57xBaseOk : ∀ x ∈ cert57xBase, faithful cert57xPos cert57xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert57xWOk : btAll (fun x => faithful cert57xPos cert57xNeg x ∧ x.1 < 2^256) cert57xW := buildWiresBT_faithful cert57xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert57xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert57xG = cert57xG) cert57xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert57xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 12 0,4),some (subcubeFast 4 8,4),some (subcubeFast 2 128,4)]
def cert57xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert57xSliceList
lemma cert57xSlice0 : Slice cert57xR cert57xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert57xSlice1 : Slice cert57xR cert57xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert57xSlice2 : Slice cert57xR cert57xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert57xSlice3 : Slice cert57xR cert57xG (subcubeFast 2 128) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert57xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert57xR cert57xG p.1 p.2) cert57xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert57xR cert57xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert57xSlice0) (forall_cons (fun _ h => by cases h; exact cert57xSlice1) (forall_cons (fun _ h => by cases h; exact cert57xSlice2) (forall_cons (fun _ h => by cases h; exact cert57xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert57xEmpty : BT (List (List Nat)) := BT.empty
lemma cert57xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert57xG (5 - 1) xs.toFinset) cert57xEmpty := trivial
def cert57xBlock5_0Specs : List PoolSpec := []
def cert57xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert57xW cert57xR cert57xSlices cert57xBlock5_0Specs
def cert57xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert57xBlock5_0Ok : checkNodesBT cert57xW cert57xG cert57xMask cert57xBlock5_0Pools cert57xAutos cert57xEmpty 5 cert57xBlock5_0 = true := by decide +kernel
lemma cert57xBlock5_0Mem : ∀ ns ∈ cert57xBlock5_0, Impossible cert57xG 5 (nodeValsBT cert57xW ns).toFinset := checkNodesBT_mem (by decide) cert57xPairs cert57xWOk (buildPoolsBT_sound cert57xSlicesOk) cert57xAutosOk cert57xEmptyOk cert57xBlock5_0Ok
def cert57xNodes5 : List NodeSpec := cert57xBlock5_0
def cert57xBucket5 : BT (List (List Nat)) := buildBucketsBT cert57xW cert57xNodes5
lemma cert57xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert57xG 5 xs.toFinset) cert57xBucket5 := buildBucketsBT_of_mem cert57xBlock5_0Mem
def cert57xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(3,[]),(2,[])]
def cert57xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert57xW cert57xR cert57xSlices cert57xBlock6_0Specs
def cert57xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert57xBlock6_0Ok : checkNodesBT cert57xW cert57xG cert57xMask cert57xBlock6_0Pools cert57xAutos cert57xBucket5 6 cert57xBlock6_0 = true := by decide +kernel
lemma cert57xBlock6_0Mem : ∀ ns ∈ cert57xBlock6_0, Impossible cert57xG 6 (nodeValsBT cert57xW ns).toFinset := checkNodesBT_mem (by decide) cert57xPairs cert57xWOk (buildPoolsBT_sound cert57xSlicesOk) cert57xAutosOk cert57xBucket5Ok cert57xBlock6_0Ok
def cert57xNodes6 : List NodeSpec := cert57xBlock6_0
def cert57xBucket6 : BT (List (List Nat)) := buildBucketsBT cert57xW cert57xNodes6
lemma cert57xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert57xG 6 xs.toFinset) cert57xBucket6 := buildBucketsBT_of_mem cert57xBlock6_0Mem
lemma cert57xBound : Lower cert57xR cert57xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12),(VAR 5,1,33),(VAR 7,2,130)]) (by decide +kernel) cert57xBucket6Ok (by decide +kernel)
def cert50xR : List Nat := varsOf 239
def cert50xG : Nat := 0xfffffffffffffffffeeefeeefcecfcecfffffffff8a8f8a8faaafaaaf8a8f8a8
def cert50xPos : List Nat := [3,3,3,3,3,3,3,5,5,5,5,5,7,11,11,12,12,14,14,33,33,33,33,33,35,37,41,41,44,46,46,67,67,67,69,69,75,75,76,96,96,96,97,98,98,100,100,102,102,104,104,106,106,130,130,130,131,131,133,133,134,134,138,138,140,161,161,162,162,166,166,169,169,170,170,192,192,193,193,194,196,196,201,201,224]
def cert50xNeg : List Nat := [0,1,2,34,65,66,129,1,4,6,36,132,6,9,10,4,8,6,10,0,1,32,65,129,34,36,9,40,36,38,42,2,65,66,65,68,73,74,68,32,64,66,65,34,66,36,68,38,70,40,72,42,74,2,66,128,2,129,129,132,6,132,10,136,132,129,160,34,160,38,164,137,168,42,168,64,128,65,129,66,68,132,73,137,160]
def cert50xMask : Nat := fullMask 85
def cert50xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc61860f00043f8ff87fff,0xc60820600041504d020d2),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x8678f3f99833e106707f,0x822851799a22e106522c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x300613c01e04c72079f80,0x300613801e04832029f00),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc0781c01e00707c07e000,0xc0780c01e00304c056000),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1007fe001fff807ff80000,0x10077c000aa8807b200408),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1ff800001fffff80000000,0x5a8000055577f00400030),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1fffffffe0000000000000,0x1a55d7ae80000000800840)]
def cert50xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,1,4),(1,7,4),(2,7,4),(2,0,1),(1,11,4),(1,1,5),(1,0,4),(3,1,14),(2,0,4),(1,16,1),(1,4,6),(1,0,5),(3,1,19),(3,4,19),(2,0,5),(1,22,1),(1,22,6),(1,0,6),(3,1,25),(3,4,25),(2,0,6),(1,28,4),(1,28,5),(3,0,8),(3,0,13),(2,13,6),(1,1,6),(1,4,5),(3,0,18),(3,5,18),(1,5,6)]
def cert50xW : BT Decor := buildWiresBT 6 cert50xBase cert50xSteps
def cert50xAutoList : List (List (Nat × Nat)) := [[]]
def cert50xAutos : BT (List (Nat × Nat)) := btOfList 1 cert50xAutoList
lemma cert50xPairs : goodPairs cert50xG cert50xPos cert50xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert50xBaseOk : ∀ x ∈ cert50xBase, faithful cert50xPos cert50xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert50xWOk : btAll (fun x => faithful cert50xPos cert50xNeg x ∧ x.1 < 2^256) cert50xW := buildWiresBT_faithful cert50xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert50xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert50xG = cert50xG) cert50xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert50xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,5),some (subcubeFast 130 0,5),some (subcubeFast 128 64,5),some (subcubeFast 96 0,5),some (subcubeFast 64 128,5),some (subcubeFast 32 64,5),some (subcubeFast 12 0,7),some (subcubeFast 4 8,7),some (subcubeFast 2 128,5),some (subcubeFast 1 4,5),some (subcubeFast 128 0,7),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 2 0,7)]
def cert50xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert50xSliceList
lemma cert50xSlice0 : Slice cert50xR cert50xG (subcubeFast 192 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert51xR) (qGoal := cert51xG) (by decide +kernel) cert51xBound
lemma cert50xSlice1 : Slice cert50xR cert50xG (subcubeFast 130 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert24xR) (qGoal := cert24xG) (by decide +kernel) cert24xBound
lemma cert50xSlice2 : Slice cert50xR cert50xG (subcubeFast 128 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert50xSlice3 : Slice cert50xR cert50xG (subcubeFast 96 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert36xR) (qGoal := cert36xG) (by decide +kernel) cert36xBound
lemma cert50xSlice4 : Slice cert50xR cert50xG (subcubeFast 64 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert53xR) (qGoal := cert53xG) (by decide +kernel) cert53xBound
lemma cert50xSlice5 : Slice cert50xR cert50xG (subcubeFast 32 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert54xR) (qGoal := cert54xG) (by decide +kernel) cert54xBound
lemma cert50xSlice6 : Slice cert50xR cert50xG (subcubeFast 12 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert50xSlice7 : Slice cert50xR cert50xG (subcubeFast 4 8) 7 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert50xSlice8 : Slice cert50xR cert50xG (subcubeFast 2 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert55xR) (qGoal := cert55xG) (by decide +kernel) cert55xBound
lemma cert50xSlice9 : Slice cert50xR cert50xG (subcubeFast 1 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert56xR) (qGoal := cert56xG) (by decide +kernel) cert56xBound
lemma cert50xSlice10 : Slice cert50xR cert50xG (subcubeFast 128 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert50xSlice11 : Slice cert50xR cert50xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert57xR) (qGoal := cert57xG) (by decide +kernel) cert57xBound
lemma cert50xSlice12 : Slice cert50xR cert50xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert47xR) (qGoal := cert47xG) (by decide +kernel) cert47xBound
lemma cert50xSlice13 : Slice cert50xR cert50xG (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert19xR) (qGoal := cert19xG) (by decide +kernel) cert19xBound
lemma cert50xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert50xR cert50xG p.1 p.2) cert50xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert50xR cert50xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert50xSlice0) (forall_cons (fun _ h => by cases h; exact cert50xSlice1) (forall_cons (fun _ h => by cases h; exact cert50xSlice2) (forall_cons (fun _ h => by cases h; exact cert50xSlice3) (forall_cons (fun _ h => by cases h; exact cert50xSlice4) (forall_cons (fun _ h => by cases h; exact cert50xSlice5) (forall_cons (fun _ h => by cases h; exact cert50xSlice6) (forall_cons (fun _ h => by cases h; exact cert50xSlice7) (forall_cons (fun _ h => by cases h; exact cert50xSlice8) (forall_cons (fun _ h => by cases h; exact cert50xSlice9) (forall_cons (fun _ h => by cases h; exact cert50xSlice10) (forall_cons (fun _ h => by cases h; exact cert50xSlice11) (forall_cons (fun _ h => by cases h; exact cert50xSlice12) (forall_cons (fun _ h => by cases h; exact cert50xSlice13) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))
def cert50xEmpty : BT (List (List Nat)) := BT.empty
lemma cert50xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert50xG (7 - 1) xs.toFinset) cert50xEmpty := trivial
def cert50xBlock7_0Specs : List PoolSpec := [(0,[]),(11,[(2,0,4)]),(6,[(1,1,5),(2,13,6)]),(7,[(1,1,5),(2,13,6)]),(6,[(1,4,6),(3,5,18)]),(7,[(1,4,6),(3,5,18)])]
def cert50xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert50xW cert50xR cert50xSlices cert50xBlock7_0Specs
def cert50xBlock7_0 : List NodeSpec := [([33,0,1,2,3,4,5],[2,3],[]),([37,0,1,2,3,4,6],[4,5],[]),([16,0,1,2,3,5,6,18],[0,1],[])]
lemma cert50xBlock7_0Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock7_0Pools cert50xAutos cert50xEmpty 7 cert50xBlock7_0 = true := by decide +kernel
lemma cert50xBlock7_0Mem : ∀ ns ∈ cert50xBlock7_0, Impossible cert50xG 7 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock7_0Ok
def cert50xBlock7_1Specs : List PoolSpec := [(6,[(1,0,5),(3,4,19)]),(7,[(1,0,5),(3,4,19)])]
def cert50xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert50xW cert50xR cert50xSlices cert50xBlock7_1Specs
def cert50xBlock7_1 : List NodeSpec := [([10,0,1,2,3,4,5,6],[],[]),([21,0,1,2,3,5,6],[0,1],[]),([27,0,1,2,3,4,5,6],[],[])]
lemma cert50xBlock7_1Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock7_1Pools cert50xAutos cert50xEmpty 7 cert50xBlock7_1 = true := by decide +kernel
lemma cert50xBlock7_1Mem : ∀ ns ∈ cert50xBlock7_1, Impossible cert50xG 7 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock7_1Ok
def cert50xBlock7_2Specs : List PoolSpec := [(3,[]),(10,[(2,0,1)])]
def cert50xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert50xW cert50xR cert50xSlices cert50xBlock7_2Specs
def cert50xBlock7_2 : List NodeSpec := [([11,0,2,3,4,5,13,6],[0,1],[]),([15,0,1,2,3,4,5,6],[],[]),([20,0,1,2,3,4,5,6],[],[])]
lemma cert50xBlock7_2Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock7_2Pools cert50xAutos cert50xEmpty 7 cert50xBlock7_2 = true := by decide +kernel
lemma cert50xBlock7_2Mem : ∀ ns ∈ cert50xBlock7_2, Impossible cert50xG 7 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock7_2Ok
def cert50xBlock7_3Specs : List PoolSpec := [(0,[]),(6,[(1,0,6),(3,1,25)]),(7,[(1,0,6),(3,1,25)]),(7,[(1,1,4),(3,0,8)])]
def cert50xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert50xW cert50xR cert50xSlices cert50xBlock7_3Specs
def cert50xBlock7_3 : List NodeSpec := [([26,0,2,3,4,5,6],[1,2],[]),([31,0,1,2,3,4,5,6],[3],[]),([32,0,1,2,3,4,5,6],[0],[])]
lemma cert50xBlock7_3Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock7_3Pools cert50xAutos cert50xEmpty 7 cert50xBlock7_3 = true := by decide +kernel
lemma cert50xBlock7_3Mem : ∀ ns ∈ cert50xBlock7_3, Impossible cert50xG 7 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock7_3Ok
def cert50xBlock7_4Specs : List PoolSpec := [(0,[])]
def cert50xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert50xW cert50xR cert50xSlices cert50xBlock7_4Specs
def cert50xBlock7_4 : List NodeSpec := [([36,0,1,2,3,4,5,6],[0],[]),([0,1,23,2,3,4,5,6],[],[]),([0,1,17,2,3,4,5,6],[],[])]
lemma cert50xBlock7_4Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock7_4Pools cert50xAutos cert50xEmpty 7 cert50xBlock7_4 = true := by decide +kernel
lemma cert50xBlock7_4Mem : ∀ ns ∈ cert50xBlock7_4, Impossible cert50xG 7 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock7_4Ok
def cert50xBlock7_5Specs : List PoolSpec := []
def cert50xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert50xW cert50xR cert50xSlices cert50xBlock7_5Specs
def cert50xBlock7_5 : List NodeSpec := [([0,1,2,3,4,29,5,6],[],[]),([0,1,2,3,4,12,5,6],[],[]),([0,1,2,3,4,9,5,6],[],[])]
lemma cert50xBlock7_5Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock7_5Pools cert50xAutos cert50xEmpty 7 cert50xBlock7_5 = true := by decide +kernel
lemma cert50xBlock7_5Mem : ∀ ns ∈ cert50xBlock7_5, Impossible cert50xG 7 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock7_5Ok
def cert50xBlock7_6Specs : List PoolSpec := [(8,[]),(9,[])]
def cert50xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert50xW cert50xR cert50xSlices cert50xBlock7_6Specs
def cert50xBlock7_6 : List NodeSpec := [([0,1,2,3,4,5,24],[1],[]),([0,1,2,3,4,30,6],[1],[]),([0,1,2,3,14,8,5,6],[0],[])]
lemma cert50xBlock7_6Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock7_6Pools cert50xAutos cert50xEmpty 7 cert50xBlock7_6 = true := by decide +kernel
lemma cert50xBlock7_6Mem : ∀ ns ∈ cert50xBlock7_6, Impossible cert50xG 7 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock7_6Ok
def cert50xBlock7_7Specs : List PoolSpec := [(3,[])]
def cert50xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert50xW cert50xR cert50xSlices cert50xBlock7_7Specs
def cert50xBlock7_7 : List NodeSpec := [([0,7,2,3,4,8,5,6],[0],[])]
lemma cert50xBlock7_7Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock7_7Pools cert50xAutos cert50xEmpty 7 cert50xBlock7_7 = true := by decide +kernel
lemma cert50xBlock7_7Mem : ∀ ns ∈ cert50xBlock7_7, Impossible cert50xG 7 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock7_7Ok
def cert50xNodes7 : List NodeSpec := cert50xBlock7_0 ++ cert50xBlock7_1 ++ cert50xBlock7_2 ++ cert50xBlock7_3 ++ cert50xBlock7_4 ++ cert50xBlock7_5 ++ cert50xBlock7_6 ++ cert50xBlock7_7
def cert50xBucket7 : BT (List (List Nat)) := buildBucketsBT cert50xW cert50xNodes7
lemma cert50xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert50xG 7 xs.toFinset) cert50xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert50xBlock7_0Mem cert50xBlock7_1Mem) cert50xBlock7_2Mem) cert50xBlock7_3Mem) cert50xBlock7_4Mem) cert50xBlock7_5Mem) cert50xBlock7_6Mem) cert50xBlock7_7Mem)
def cert50xBlock8_0Specs : List PoolSpec := [(3,[]),(8,[]),(2,[]),(9,[]),(7,[]),(5,[]),(0,[]),(12,[]),(11,[(2,0,4)]),(6,[(2,0,4)]),(11,[]),(6,[(2,0,5)]),(10,[]),(4,[]),(6,[(2,0,6)])]
def cert50xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert50xW cert50xR cert50xSlices cert50xBlock8_0Specs
def cert50xBlock8_0 : List NodeSpec := [([28,0,1,2,3,4,5,6],[0,1,3,4,10,13,14],[0]),([22,0,1,2,3,4,5,6],[1,2,3,4,5,11,12],[0]),([16,0,1,2,3,4,5,6],[1,3,4,5,6,7,8,9],[0])]
lemma cert50xBlock8_0Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock8_0Pools cert50xAutos cert50xBucket7 8 cert50xBlock8_0 = true := by decide +kernel
lemma cert50xBlock8_0Mem : ∀ ns ∈ cert50xBlock8_0, Impossible cert50xG 8 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xBucket7Ok cert50xBlock8_0Ok
def cert50xBlock8_1Specs : List PoolSpec := [(3,[]),(6,[(1,0,1)]),(8,[]),(2,[]),(9,[]),(13,[]),(7,[(1,0,1)]),(10,[(2,0,1)]),(6,[(2,0,1)]),(7,[]),(6,[(1,0,4)]),(5,[]),(0,[]),(12,[]),(7,[(1,0,4)])]
def cert50xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert50xW cert50xR cert50xSlices cert50xBlock8_1Specs
def cert50xBlock8_1 : List NodeSpec := [([11,0,1,2,3,4,5,6],[0,2,3,4,5,7,8,9],[0]),([0,1,7,2,3,4,5,6],[0,1,2,3,4,5,6],[0]),([0,1,2,3,4,14,5,6],[2,4,10,11,12,13,14],[0])]
lemma cert50xBlock8_1Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock8_1Pools cert50xAutos cert50xBucket7 8 cert50xBlock8_1 = true := by decide +kernel
lemma cert50xBlock8_1Mem : ∀ ns ∈ cert50xBlock8_1, Impossible cert50xG 8 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xBucket7Ok cert50xBlock8_1Ok
def cert50xBlock8_2Specs : List PoolSpec := [(8,[]),(2,[]),(9,[]),(13,[]),(5,[]),(0,[]),(12,[]),(6,[(1,0,5)]),(11,[]),(7,[(1,0,5)]),(10,[]),(6,[(1,1,4)]),(7,[(1,1,4)]),(10,[(1,1,4)]),(11,[(1,1,4)]),(6,[(1,1,5)]),(7,[(1,1,5)])]
def cert50xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 5 cert50xW cert50xR cert50xSlices cert50xBlock8_2Specs
def cert50xBlock8_2 : List NodeSpec := [([0,1,2,3,4,8,5,6],[0,2,3,4,5,6,11,12,13,14],[0]),([0,1,2,3,4,5,19,6],[0,1,4,6,7,8,9],[0]),([0,1,2,3,4,5,13,6],[1,2,3,4,8,10,15,16],[0])]
lemma cert50xBlock8_2Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock8_2Pools cert50xAutos cert50xBucket7 8 cert50xBlock8_2 = true := by decide +kernel
lemma cert50xBlock8_2Mem : ∀ ns ∈ cert50xBlock8_2, Impossible cert50xG 8 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xBucket7Ok cert50xBlock8_2Ok
def cert50xBlock8_3Specs : List PoolSpec := [(3,[]),(8,[]),(2,[]),(13,[]),(10,[]),(6,[(1,0,6)]),(4,[]),(7,[(1,0,6)]),(1,[]),(6,[(1,1,6)]),(7,[(1,1,6)]),(6,[(1,4,5)]),(7,[(1,4,5)])]
def cert50xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert50xW cert50xR cert50xSlices cert50xBlock8_3Specs
def cert50xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,35,6],[0,2,11,12],[]),([0,1,2,3,4,5,6,25],[0,1,3,4,5,6,7],[0]),([0,1,2,3,4,5,6,34],[6,8,9,10],[])]
lemma cert50xBlock8_3Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock8_3Pools cert50xAutos cert50xBucket7 8 cert50xBlock8_3 = true := by decide +kernel
lemma cert50xBlock8_3Mem : ∀ ns ∈ cert50xBlock8_3, Impossible cert50xG 8 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xBucket7Ok cert50xBlock8_3Ok
def cert50xBlock8_4Specs : List PoolSpec := [(8,[]),(9,[]),(5,[]),(0,[]),(12,[]),(11,[]),(10,[]),(4,[]),(6,[(1,4,6)]),(7,[(1,4,6)]),(6,[(1,5,6)]),(7,[(1,5,6)])]
def cert50xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert50xW cert50xR cert50xSlices cert50xBlock8_4Specs
def cert50xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,18],[0,1,4,5,6,7,8,9],[0]),([0,1,2,3,4,5,6,38],[2,3,10,11],[])]
lemma cert50xBlock8_4Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock8_4Pools cert50xAutos cert50xBucket7 8 cert50xBlock8_4 = true := by decide +kernel
lemma cert50xBlock8_4Mem : ∀ ns ∈ cert50xBlock8_4, Impossible cert50xG 8 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xBucket7Ok cert50xBlock8_4Ok
def cert50xNodes8 : List NodeSpec := cert50xBlock8_0 ++ cert50xBlock8_1 ++ cert50xBlock8_2 ++ cert50xBlock8_3 ++ cert50xBlock8_4
def cert50xBucket8 : BT (List (List Nat)) := buildBucketsBT cert50xW cert50xNodes8
lemma cert50xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert50xG 8 xs.toFinset) cert50xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert50xBlock8_0Mem cert50xBlock8_1Mem) cert50xBlock8_2Mem) cert50xBlock8_3Mem) cert50xBlock8_4Mem)
def cert50xBlock9_0Specs : List PoolSpec := [(13,[]),(7,[]),(12,[]),(11,[]),(10,[]),(6,[])]
def cert50xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert50xW cert50xR cert50xSlices cert50xBlock9_0Specs
def cert50xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert50xBlock9_0Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock9_0Pools cert50xAutos cert50xBucket8 9 cert50xBlock9_0 = true := by decide +kernel
lemma cert50xBlock9_0Mem : ∀ ns ∈ cert50xBlock9_0, Impossible cert50xG 9 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xBucket8Ok cert50xBlock9_0Ok
def cert50xNodes9 : List NodeSpec := cert50xBlock9_0
def cert50xBucket9 : BT (List (List Nat)) := buildBucketsBT cert50xW cert50xNodes9
lemma cert50xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert50xG 9 xs.toFinset) cert50xBucket9 := buildBucketsBT_of_mem cert50xBlock9_0Mem
lemma cert50xBound : Lower cert50xR cert50xG 10 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert50xBucket9Ok (by decide +kernel)
def cert59xR := varsOf 59
def cert59xG : Nat := 0xffffffffffcc8888ffffffffffcc8888ffffffffffcc8888ffffffffffcc8888
lemma cert59xBound : Lower cert59xR cert59xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert4xBound
def cert60xR := varsOf 155
def cert60xG : Nat := 0xffccccccffccccccffccccccffccccccffcc8888ffcc8888ffcc8888ffcc8888
lemma cert60xBound : Lower cert60xR cert60xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,2,130)]) (by decide +kernel) cert4xBound
def cert61xR := varsOf 155
def cert61xG : Nat := 0xffeeeeeeffeeeeeeffeeeeeeffeeeeeeffeeaaaaffeeaaaaffeeaaaaffeeaaaa
lemma cert61xBound : Lower cert61xR cert61xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert17xBound
def cert62xR := varsOf 155
def cert62xG : Nat := 0xffffffffffffffffffffffffffffffffffcc8888ffcc8888ffcc8888ffcc8888
lemma cert62xBound : Lower cert62xR cert62xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert4xBound
def cert63xR := varsOf 241
def cert63xG : Nat := 0xffffffffffffffffffffaaaaffff0000ffffffffffff0000ffffaaaaffff0000
lemma cert63xBound : Lower cert63xR cert63xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert11xBound
def cert64xR := varsOf 233
def cert64xG : Nat := 0xffffffffffffffffffaaffaaff00ff00ffffffffff00ff00ffaaffaaff00ff00
lemma cert64xBound : Lower cert64xR cert64xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert11xBound
def cert65xR := varsOf 218
def cert65xG : Nat := 0xffffffffffffffffffccccccffccccccffffffffffffffffffcc0000ffcc0000
lemma cert65xBound : Lower cert65xR cert65xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert17xBound
def cert66xR : List Nat := varsOf 187
def cert66xG : Nat := 0xffeeeeeeffccccccffeeeeeeffccccccffeeaaaaffcc8888ffeeaaaaffcc8888
def cert66xPos : List Nat := [3,3,11,11,18,18,24,25,25,33,33,41,49,49,50,50,56,130,130,138,138,152,152,161,161,162,162]
def cert66xNeg : List Nat := [1,2,9,10,2,16,16,9,17,1,32,9,17,48,34,48,48,2,128,10,136,136,144,129,160,34,160]
def cert66xMask : Nat := fullMask 27
def cert66xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1803f8f,0x801b85),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x61ec03f,0x20a401a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7909cc,0x38088c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x61f1f0,0x41b160),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x781fe00,0x701e400),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe0000,0x5f40000)]
def cert66xSteps : List (Nat × Nat × Nat) := [(2,1,5)]
def cert66xW : BT Decor := buildWiresBT 3 cert66xBase cert66xSteps
def cert66xAutoList : List (List (Nat × Nat)) := [[]]
def cert66xAutos : BT (List (Nat × Nat)) := btOfList 1 cert66xAutoList
lemma cert66xPairs : goodPairs cert66xG cert66xPos cert66xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert66xBaseOk : ∀ x ∈ cert66xBase, faithful cert66xPos cert66xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert66xWOk : btAll (fun x => faithful cert66xPos cert66xNeg x ∧ x.1 < 2^256) cert66xW := buildWiresBT_faithful cert66xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert66xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert66xG = cert66xG) cert66xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert66xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 24 0,4),some (subcubeFast 16 8,4),some (subcubeFast 1 32,4)]
def cert66xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert66xSliceList
lemma cert66xSlice0 : Slice cert66xR cert66xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert66xSlice1 : Slice cert66xR cert66xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert66xSlice2 : Slice cert66xR cert66xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert66xSlice3 : Slice cert66xR cert66xG (subcubeFast 1 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert66xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert66xR cert66xG p.1 p.2) cert66xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert66xR cert66xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert66xSlice0) (forall_cons (fun _ h => by cases h; exact cert66xSlice1) (forall_cons (fun _ h => by cases h; exact cert66xSlice2) (forall_cons (fun _ h => by cases h; exact cert66xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert66xEmpty : BT (List (List Nat)) := BT.empty
lemma cert66xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert66xG (5 - 1) xs.toFinset) cert66xEmpty := trivial
def cert66xBlock5_0Specs : List PoolSpec := []
def cert66xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert66xW cert66xR cert66xSlices cert66xBlock5_0Specs
def cert66xBlock5_0 : List NodeSpec := [([6,0,1,2,3,4],[],[])]
lemma cert66xBlock5_0Ok : checkNodesBT cert66xW cert66xG cert66xMask cert66xBlock5_0Pools cert66xAutos cert66xEmpty 5 cert66xBlock5_0 = true := by decide +kernel
lemma cert66xBlock5_0Mem : ∀ ns ∈ cert66xBlock5_0, Impossible cert66xG 5 (nodeValsBT cert66xW ns).toFinset := checkNodesBT_mem (by decide) cert66xPairs cert66xWOk (buildPoolsBT_sound cert66xSlicesOk) cert66xAutosOk cert66xEmptyOk cert66xBlock5_0Ok
def cert66xNodes5 : List NodeSpec := cert66xBlock5_0
def cert66xBucket5 : BT (List (List Nat)) := buildBucketsBT cert66xW cert66xNodes5
lemma cert66xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert66xG 5 xs.toFinset) cert66xBucket5 := buildBucketsBT_of_mem cert66xBlock5_0Mem
def cert66xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(3,[]),(2,[])]
def cert66xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert66xW cert66xR cert66xSlices cert66xBlock6_0Specs
def cert66xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert66xBlock6_0Ok : checkNodesBT cert66xW cert66xG cert66xMask cert66xBlock6_0Pools cert66xAutos cert66xBucket5 6 cert66xBlock6_0 = true := by decide +kernel
lemma cert66xBlock6_0Mem : ∀ ns ∈ cert66xBlock6_0, Impossible cert66xG 6 (nodeValsBT cert66xW ns).toFinset := checkNodesBT_mem (by decide) cert66xPairs cert66xWOk (buildPoolsBT_sound cert66xSlicesOk) cert66xAutosOk cert66xBucket5Ok cert66xBlock6_0Ok
def cert66xNodes6 : List NodeSpec := cert66xBlock6_0
def cert66xBucket6 : BT (List (List Nat)) := buildBucketsBT cert66xW cert66xNodes6
lemma cert66xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert66xG 6 xs.toFinset) cert66xBucket6 := buildBucketsBT_of_mem cert66xBlock6_0Mem
lemma cert66xBound : Lower cert66xR cert66xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,16,24),(VAR 4,2,18),(VAR 5,1,33),(VAR 7,2,130)]) (by decide +kernel) cert66xBucket6Ok (by decide +kernel)
def cert58xR : List Nat := varsOf 251
def cert58xG : Nat := 0xffffffffffffffffffeeeeeeffccccccffffffffffcc8888ffeeaaaaffcc8888
def cert58xPos : List Nat := [3,3,3,3,3,3,11,11,18,18,18,18,18,19,24,24,25,25,33,33,33,33,35,35,41,41,49,49,50,50,56,67,67,67,75,75,82,82,88,96,96,97,98,98,104,106,106,112,112,130,130,130,130,130,131,138,138,146,152,153,153,161,161,162,169,169,170,170,177,177,192,192,193,193,194,201,201,208,209,209,224]
def cert58xNeg : List Nat := [0,1,2,34,65,66,9,10,2,16,17,48,144,17,8,16,9,17,1,32,65,160,1,34,9,40,17,48,34,48,48,1,65,66,73,74,66,80,80,32,64,65,34,66,40,42,74,48,80,0,2,34,66,128,129,10,136,144,144,137,145,129,160,34,137,168,42,168,145,176,64,128,65,129,66,73,137,80,81,145,160]
def cert58xMask : Nat := fullMask 81
def cert58xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xdb337840020f8fff20ff,0xdb113840020585572452),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x40c83fe6c3fb0c03fff,0x404809c6c1a108001ac),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x180f1d80704c4303c0c0,0x180f0980700c030140c0),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xe0301e0180707c03ff00,0xe030160180606c02be00),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1003fe001ff807ffc0000,0x1002ec008b4807aa80808),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1ffc00001ffff80000000,0x6d4000114b7f00100030),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1fffffffe000000000000,0x192bb7f60000000201000)]
def cert58xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,6),(1,7,6),(2,7,6),(3,0,1),(1,11,6),(1,0,5),(1,0,4),(3,1,13),(3,4,13),(1,1,6),(3,1,8),(1,1,4),(3,0,19),(2,19,6),(2,1,4),(1,22,5),(1,22,6),(1,1,5),(3,0,25),(2,25,6),(2,1,5),(1,28,0),(1,28,4),(3,0,17),(2,1,6),(1,32,0),(1,4,6),(1,4,5),(3,1,34),(3,5,34),(1,5,6)]
def cert58xW : BT Decor := buildWiresBT 6 cert58xBase cert58xSteps
def cert58xAutoList : List (List (Nat × Nat)) := [[]]
def cert58xAutos : BT (List (Nat × Nat)) := btOfList 1 cert58xAutoList
lemma cert58xPairs : goodPairs cert58xG cert58xPos cert58xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert58xBaseOk : ∀ x ∈ cert58xBase, faithful cert58xPos cert58xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert58xWOk : btAll (fun x => faithful cert58xPos cert58xNeg x ∧ x.1 < 2^256) cert58xW := buildWiresBT_faithful cert58xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert58xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert58xG = cert58xG) cert58xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert58xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,5),some (subcubeFast 128 64,5),some (subcubeFast 96 0,5),some (subcubeFast 64 32,5),some (subcubeFast 33 0,5),some (subcubeFast 32 64,5),some (subcubeFast 24 0,7),some (subcubeFast 16 8,7),some (subcubeFast 2 8,5),some (subcubeFast 2 16,5),some (subcubeFast 1 32,5),some (subcubeFast 128 0,7),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 1 0,7)]
def cert58xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert58xSliceList
lemma cert58xSlice0 : Slice cert58xR cert58xG (subcubeFast 192 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert22xR) (qGoal := cert22xG) (by decide +kernel) cert22xBound
lemma cert58xSlice1 : Slice cert58xR cert58xG (subcubeFast 128 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert59xR) (qGoal := cert59xG) (by decide +kernel) cert59xBound
lemma cert58xSlice2 : Slice cert58xR cert58xG (subcubeFast 96 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert60xR) (qGoal := cert60xG) (by decide +kernel) cert60xBound
lemma cert58xSlice3 : Slice cert58xR cert58xG (subcubeFast 64 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert61xR) (qGoal := cert61xG) (by decide +kernel) cert61xBound
lemma cert58xSlice4 : Slice cert58xR cert58xG (subcubeFast 33 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert58xSlice5 : Slice cert58xR cert58xG (subcubeFast 32 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert62xR) (qGoal := cert62xG) (by decide +kernel) cert62xBound
lemma cert58xSlice6 : Slice cert58xR cert58xG (subcubeFast 24 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert58xSlice7 : Slice cert58xR cert58xG (subcubeFast 16 8) 7 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert58xSlice8 : Slice cert58xR cert58xG (subcubeFast 2 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert63xR) (qGoal := cert63xG) (by decide +kernel) cert63xBound
lemma cert58xSlice9 : Slice cert58xR cert58xG (subcubeFast 2 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert64xR) (qGoal := cert64xG) (by decide +kernel) cert64xBound
lemma cert58xSlice10 : Slice cert58xR cert58xG (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert58xSlice11 : Slice cert58xR cert58xG (subcubeFast 128 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert58xSlice12 : Slice cert58xR cert58xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert66xR) (qGoal := cert66xG) (by decide +kernel) cert66xBound
lemma cert58xSlice13 : Slice cert58xR cert58xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert49xR) (qGoal := cert49xG) (by decide +kernel) cert49xBound
lemma cert58xSlice14 : Slice cert58xR cert58xG (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert20xR) (qGoal := cert20xG) (by decide +kernel) cert20xBound
lemma cert58xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert58xR cert58xG p.1 p.2) cert58xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert58xR cert58xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert58xSlice0) (forall_cons (fun _ h => by cases h; exact cert58xSlice1) (forall_cons (fun _ h => by cases h; exact cert58xSlice2) (forall_cons (fun _ h => by cases h; exact cert58xSlice3) (forall_cons (fun _ h => by cases h; exact cert58xSlice4) (forall_cons (fun _ h => by cases h; exact cert58xSlice5) (forall_cons (fun _ h => by cases h; exact cert58xSlice6) (forall_cons (fun _ h => by cases h; exact cert58xSlice7) (forall_cons (fun _ h => by cases h; exact cert58xSlice8) (forall_cons (fun _ h => by cases h; exact cert58xSlice9) (forall_cons (fun _ h => by cases h; exact cert58xSlice10) (forall_cons (fun _ h => by cases h; exact cert58xSlice11) (forall_cons (fun _ h => by cases h; exact cert58xSlice12) (forall_cons (fun _ h => by cases h; exact cert58xSlice13) (forall_cons (fun _ h => by cases h; exact cert58xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert58xEmpty : BT (List (List Nat)) := BT.empty
lemma cert58xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert58xG (7 - 1) xs.toFinset) cert58xEmpty := trivial
def cert58xBlock7_0Specs : List PoolSpec := [(4,[]),(12,[(2,1,6)])]
def cert58xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert58xW cert58xR cert58xSlices cert58xBlock7_0Specs
def cert58xBlock7_0 : List NodeSpec := [([32,0,1,2,3,4,5,34],[0,1],[]),([10,0,1,2,3,4,5,6],[],[]),([21,0,1,2,3,4,5,6],[],[])]
lemma cert58xBlock7_0Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock7_0Pools cert58xAutos cert58xEmpty 7 cert58xBlock7_0 = true := by decide +kernel
lemma cert58xBlock7_0Mem : ∀ ns ∈ cert58xBlock7_0, Impossible cert58xG 7 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xEmptyOk cert58xBlock7_0Ok
def cert58xBlock7_1Specs : List PoolSpec := [(6,[(1,0,5),(3,4,13)]),(7,[(1,0,5),(3,4,13)]),(6,[(1,1,5),(2,25,6)]),(7,[(1,1,5),(2,25,6)]),(6,[(1,4,6),(3,5,34)]),(7,[(1,4,6),(3,5,34)])]
def cert58xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 3 cert58xW cert58xR cert58xSlices cert58xBlock7_1Specs
def cert58xBlock7_1 : List NodeSpec := [([27,0,1,2,3,4,5],[2,3],[]),([37,0,1,2,3,4,6],[4,5],[]),([16,0,1,2,3,5,6],[0,1],[])]
lemma cert58xBlock7_1Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock7_1Pools cert58xAutos cert58xEmpty 7 cert58xBlock7_1 = true := by decide +kernel
lemma cert58xBlock7_1Mem : ∀ ns ∈ cert58xBlock7_1, Impossible cert58xG 7 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xEmptyOk cert58xBlock7_1Ok
def cert58xBlock7_2Specs : List PoolSpec := [(0,[]),(7,[(1,0,6),(3,1,8)]),(2,[])]
def cert58xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert58xW cert58xR cert58xSlices cert58xBlock7_2Specs
def cert58xBlock7_2 : List NodeSpec := [([15,0,1,2,3,4,5,6],[0],[]),([18,0,1,2,3,4,5,6],[1],[]),([36,0,1,2,3,4,5,6],[2],[])]
lemma cert58xBlock7_2Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock7_2Pools cert58xAutos cert58xEmpty 7 cert58xBlock7_2 = true := by decide +kernel
lemma cert58xBlock7_2Mem : ∀ ns ∈ cert58xBlock7_2, Impossible cert58xG 7 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xEmptyOk cert58xBlock7_2Ok
def cert58xBlock7_3Specs : List PoolSpec := [(0,[]),(13,[(3,0,1)]),(6,[(1,1,4),(3,0,19)]),(7,[(1,1,4),(3,0,19)])]
def cert58xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert58xW cert58xR cert58xSlices cert58xBlock7_3Specs
def cert58xBlock7_3 : List NodeSpec := [([11,1,2,3,4,5,13,6],[0,1],[]),([20,1,2,3,4,5,6],[2,3],[]),([26,0,1,2,3,4,5,6],[],[])]
lemma cert58xBlock7_3Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock7_3Pools cert58xAutos cert58xEmpty 7 cert58xBlock7_3 = true := by decide +kernel
lemma cert58xBlock7_3Mem : ∀ ns ∈ cert58xBlock7_3, Impossible cert58xG 7 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xEmptyOk cert58xBlock7_3Ok
def cert58xBlock7_4Specs : List PoolSpec := []
def cert58xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert58xW cert58xR cert58xSlices cert58xBlock7_4Specs
def cert58xBlock7_4 : List NodeSpec := [([31,0,1,2,3,4,5,6],[],[]),([0,33,1,2,3,4,5,6],[],[]),([0,29,1,2,3,4,5,6],[],[])]
lemma cert58xBlock7_4Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock7_4Pools cert58xAutos cert58xEmpty 7 cert58xBlock7_4 = true := by decide +kernel
lemma cert58xBlock7_4Mem : ∀ ns ∈ cert58xBlock7_4, Impossible cert58xG 7 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xEmptyOk cert58xBlock7_4Ok
def cert58xBlock7_5Specs : List PoolSpec := []
def cert58xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert58xW cert58xR cert58xSlices cert58xBlock7_5Specs
def cert58xBlock7_5 : List NodeSpec := [([0,1,2,3,4,5,6,24],[],[]),([0,1,2,3,4,5,6,12],[],[]),([0,1,2,3,4,5,6,9],[],[])]
lemma cert58xBlock7_5Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock7_5Pools cert58xAutos cert58xEmpty 7 cert58xBlock7_5 = true := by decide +kernel
lemma cert58xBlock7_5Mem : ∀ ns ∈ cert58xBlock7_5, Impossible cert58xG 7 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xEmptyOk cert58xBlock7_5Ok
def cert58xBlock7_6Specs : List PoolSpec := [(9,[]),(4,[])]
def cert58xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert58xW cert58xR cert58xSlices cert58xBlock7_6Specs
def cert58xBlock7_6 : List NodeSpec := [([0,1,2,3,4,5,8,17],[1],[]),([0,1,2,3,4,23,6],[0],[]),([0,1,2,3,30,5,6],[0],[])]
lemma cert58xBlock7_6Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock7_6Pools cert58xAutos cert58xEmpty 7 cert58xBlock7_6 = true := by decide +kernel
lemma cert58xBlock7_6Mem : ∀ ns ∈ cert58xBlock7_6, Impossible cert58xG 7 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xEmptyOk cert58xBlock7_6Ok
def cert58xBlock7_7Specs : List PoolSpec := [(0,[])]
def cert58xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert58xW cert58xR cert58xSlices cert58xBlock7_7Specs
def cert58xBlock7_7 : List NodeSpec := [([1,7,2,3,4,5,6,8],[0],[])]
lemma cert58xBlock7_7Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock7_7Pools cert58xAutos cert58xEmpty 7 cert58xBlock7_7 = true := by decide +kernel
lemma cert58xBlock7_7Mem : ∀ ns ∈ cert58xBlock7_7, Impossible cert58xG 7 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xEmptyOk cert58xBlock7_7Ok
def cert58xNodes7 : List NodeSpec := cert58xBlock7_0 ++ cert58xBlock7_1 ++ cert58xBlock7_2 ++ cert58xBlock7_3 ++ cert58xBlock7_4 ++ cert58xBlock7_5 ++ cert58xBlock7_6 ++ cert58xBlock7_7
def cert58xBucket7 : BT (List (List Nat)) := buildBucketsBT cert58xW cert58xNodes7
lemma cert58xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert58xG 7 xs.toFinset) cert58xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert58xBlock7_0Mem cert58xBlock7_1Mem) cert58xBlock7_2Mem) cert58xBlock7_3Mem) cert58xBlock7_4Mem) cert58xBlock7_5Mem) cert58xBlock7_6Mem) cert58xBlock7_7Mem)
def cert58xBlock8_0Specs : List PoolSpec := [(0,[]),(10,[]),(5,[]),(9,[]),(7,[]),(3,[]),(4,[]),(1,[]),(12,[]),(13,[]),(11,[]),(6,[(2,1,4)]),(6,[(2,1,5)]),(12,[(2,1,6)]),(6,[(2,1,6)])]
def cert58xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert58xW cert58xR cert58xSlices cert58xBlock8_0Specs
def cert58xBlock8_0 : List NodeSpec := [([32,0,1,2,3,4,5,6],[3,4,5,6,7,10,13,14],[0]),([28,0,1,2,3,4,5,6],[2,3,4,6,7,9,12],[0]),([22,0,1,2,3,4,5,6],[0,1,3,4,5,8,11],[0])]
lemma cert58xBlock8_0Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock8_0Pools cert58xAutos cert58xBucket7 8 cert58xBlock8_0 = true := by decide +kernel
lemma cert58xBlock8_0Mem : ∀ ns ∈ cert58xBlock8_0, Impossible cert58xG 8 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xBucket7Ok cert58xBlock8_0Ok
def cert58xBlock8_1Specs : List PoolSpec := [(0,[]),(6,[(1,0,1)]),(10,[]),(5,[]),(8,[]),(14,[]),(7,[(1,0,1)]),(13,[(3,0,1)]),(9,[]),(6,[(3,0,1)]),(7,[]),(3,[]),(4,[]),(6,[(1,0,4)]),(7,[(1,0,4)])]
def cert58xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert58xW cert58xR cert58xSlices cert58xBlock8_1Specs
def cert58xBlock8_1 : List NodeSpec := [([11,0,1,2,3,4,5,6],[0,2,3,5,7,8,9,10],[0]),([0,1,7,2,3,4,5,6],[0,1,2,3,4,5,6],[0]),([0,1,2,3,4,14,5,6],[11,12,13,14],[])]
lemma cert58xBlock8_1Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock8_1Pools cert58xAutos cert58xBucket7 8 cert58xBlock8_1 = true := by decide +kernel
lemma cert58xBlock8_1Mem : ∀ ns ∈ cert58xBlock8_1, Impossible cert58xG 8 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xBucket7Ok cert58xBlock8_1Ok
def cert58xBlock8_2Specs : List PoolSpec := [(0,[]),(10,[]),(5,[]),(8,[]),(14,[]),(3,[]),(4,[]),(6,[(1,0,5)]),(1,[]),(12,[]),(13,[]),(7,[(1,0,5)]),(11,[]),(6,[(1,1,4)]),(7,[(1,1,4)]),(6,[(1,1,5)]),(7,[(1,1,5)])]
def cert58xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 5 cert58xW cert58xR cert58xSlices cert58xBlock8_2Specs
def cert58xBlock8_2 : List NodeSpec := [([0,1,2,3,4,19,5,6],[0,1,4,5,10,13,14],[0]),([0,1,2,3,4,5,13,6],[2,3,4,7,8,9,10,11],[0]),([0,1,2,3,4,5,25,6],[2,6,8,9,12,15,16],[0])]
lemma cert58xBlock8_2Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock8_2Pools cert58xAutos cert58xBucket7 8 cert58xBlock8_2 = true := by decide +kernel
lemma cert58xBlock8_2Mem : ∀ ns ∈ cert58xBlock8_2, Impossible cert58xG 8 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xBucket7Ok cert58xBlock8_2Ok
def cert58xBlock8_3Specs : List PoolSpec := [(10,[]),(8,[]),(14,[]),(3,[]),(4,[]),(1,[]),(6,[(1,0,6)]),(11,[]),(13,[(1,0,6)]),(7,[(1,0,6)]),(12,[(1,0,6)]),(6,[(1,1,6)]),(7,[(1,1,6)]),(2,[]),(6,[(1,4,5)]),(7,[(1,4,5)])]
def cert58xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert58xW cert58xR cert58xSlices cert58xBlock8_3Specs
def cert58xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,35,6],[5,13,14,15],[]),([0,1,2,3,4,5,6,8],[0,1,2,3,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,17],[1,3,4,5,7,11,12],[0])]
lemma cert58xBlock8_3Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock8_3Pools cert58xAutos cert58xBucket7 8 cert58xBlock8_3 = true := by decide +kernel
lemma cert58xBlock8_3Mem : ∀ ns ∈ cert58xBlock8_3, Impossible cert58xG 8 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xBucket7Ok cert58xBlock8_3Ok
def cert58xBlock8_4Specs : List PoolSpec := [(0,[]),(10,[]),(5,[]),(8,[]),(3,[]),(12,[]),(13,[]),(11,[]),(6,[(1,4,6)]),(7,[(1,4,6)]),(6,[(1,5,6)]),(7,[(1,5,6)])]
def cert58xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert58xW cert58xR cert58xSlices cert58xBlock8_4Specs
def cert58xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,34],[1,3,4,5,6,7,8,9],[0]),([0,1,2,3,4,5,6,38],[0,2,10,11],[])]
lemma cert58xBlock8_4Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock8_4Pools cert58xAutos cert58xBucket7 8 cert58xBlock8_4 = true := by decide +kernel
lemma cert58xBlock8_4Mem : ∀ ns ∈ cert58xBlock8_4, Impossible cert58xG 8 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xBucket7Ok cert58xBlock8_4Ok
def cert58xNodes8 : List NodeSpec := cert58xBlock8_0 ++ cert58xBlock8_1 ++ cert58xBlock8_2 ++ cert58xBlock8_3 ++ cert58xBlock8_4
def cert58xBucket8 : BT (List (List Nat)) := buildBucketsBT cert58xW cert58xNodes8
lemma cert58xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert58xG 8 xs.toFinset) cert58xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert58xBlock8_0Mem cert58xBlock8_1Mem) cert58xBlock8_2Mem) cert58xBlock8_3Mem) cert58xBlock8_4Mem)
def cert58xBlock9_0Specs : List PoolSpec := [(14,[]),(7,[]),(12,[]),(13,[]),(11,[]),(6,[])]
def cert58xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert58xW cert58xR cert58xSlices cert58xBlock9_0Specs
def cert58xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert58xBlock9_0Ok : checkNodesBT cert58xW cert58xG cert58xMask cert58xBlock9_0Pools cert58xAutos cert58xBucket8 9 cert58xBlock9_0 = true := by decide +kernel
lemma cert58xBlock9_0Mem : ∀ ns ∈ cert58xBlock9_0, Impossible cert58xG 9 (nodeValsBT cert58xW ns).toFinset := checkNodesBT_mem (by decide) cert58xPairs cert58xWOk (buildPoolsBT_sound cert58xSlicesOk) cert58xAutosOk cert58xBucket8Ok cert58xBlock9_0Ok
def cert58xNodes9 : List NodeSpec := cert58xBlock9_0
def cert58xBucket9 : BT (List (List Nat)) := buildBucketsBT cert58xW cert58xNodes9
lemma cert58xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert58xG 9 xs.toFinset) cert58xBucket9 := buildBucketsBT_of_mem cert58xBlock9_0Mem
lemma cert58xBound : Lower cert58xR cert58xG 10 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,16,24),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert58xBucket9Ok (by decide +kernel)
def cert0xR : List Nat := varsOf 255
def cert0xG : Nat := 0xffffffffffffffffffeefeeeffecfcecffffffffffecf8a8ffeefaaaffecf8a8
def cert0xPos : List Nat := [3,3,3,5,5,5,7,11,11,12,12,14,14,18,18,19,21,21,22,22,25,25,33,33,35,41,41,44,44,49,50,50,67,69,69,71,76,82,82,96,96,98,98,100,100,104,112,130,131,133,133,134,138,138,140,152,161,162,193,193,208]
def cert0xNeg : List Nat := [0,1,2,1,4,6,6,9,10,4,8,6,10,2,16,17,17,20,6,20,9,17,1,32,34,9,40,36,40,17,34,48,65,65,68,70,68,66,80,32,64,34,66,36,68,40,48,2,129,129,132,6,10,136,132,136,129,34,65,129,80]
def cert0xMask : Nat := fullMask 61
def cert0xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xd07000f27f381ff,0xd0300032271808a),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2398669c10cf9c7,0x218862841043964),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4e181e180f1e78,0x4c181c080e0a70),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xf020101e301f80,0xb0200016101580),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x10804060e03fe000,0x10004040a02bc000),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3007f80ffc00000,0x2006a80dd800000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1c007fff00000000,0x1400157f00000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1fff800000000000,0x9e7000000000000)]
def cert0xSteps : List (Nat × Nat × Nat) := [(0,0,1),(1,8,2),(1,8,4),(1,8,5),(1,8,7),(1,0,1),(2,0,1),(3,0,1)]
def cert0xW : BT Decor := buildWiresBT 4 cert0xBase cert0xSteps
def cert0xAutoList : List (List (Nat × Nat)) := [[]]
def cert0xAutos : BT (List (Nat × Nat)) := btOfList 1 cert0xAutoList
lemma cert0xPairs : goodPairs cert0xG cert0xPos cert0xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert0xBaseOk : ∀ x ∈ cert0xBase, faithful cert0xPos cert0xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert0xWOk : btAll (fun x => faithful cert0xPos cert0xNeg x ∧ x.1 < 2^256) cert0xW := buildWiresBT_faithful cert0xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert0xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert0xG = cert0xG) cert0xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert0xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 224 0,7),some (subcubeFast 160 64,7),some (subcubeFast 28 0,7),some (subcubeFast 20 8,7),some (subcubeFast 130 0,7),some (subcubeFast 33 0,7),some (subcubeFast 18 0,7),some (subcubeFast 5 0,7),some (subcubeFast 128 0,10),some (subcubeFast 32 0,10),some (subcubeFast 16 0,10),some (subcubeFast 4 0,10)]
def cert0xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert0xSliceList
lemma cert0xSlice0 : Slice cert0xR cert0xG (subcubeFast 224 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert1xR) (qGoal := cert1xG) (by decide +kernel) cert1xBound
lemma cert0xSlice1 : Slice cert0xR cert0xG (subcubeFast 160 64) 7 := slice_fast_direct (zDead := 0) (qRoots := cert1xR) (qGoal := cert1xG) (by decide +kernel) cert1xBound
lemma cert0xSlice2 : Slice cert0xR cert0xG (subcubeFast 28 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert0xSlice3 : Slice cert0xR cert0xG (subcubeFast 20 8) 7 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert0xSlice4 : Slice cert0xR cert0xG (subcubeFast 130 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert13xR) (qGoal := cert13xG) (by decide +kernel) cert13xBound
lemma cert0xSlice5 : Slice cert0xR cert0xG (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert0xSlice6 : Slice cert0xR cert0xG (subcubeFast 18 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert19xR) (qGoal := cert19xG) (by decide +kernel) cert19xBound
lemma cert0xSlice7 : Slice cert0xR cert0xG (subcubeFast 5 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert20xR) (qGoal := cert20xG) (by decide +kernel) cert20xBound
lemma cert0xSlice8 : Slice cert0xR cert0xG (subcubeFast 128 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert21xR) (qGoal := cert21xG) (by decide +kernel) cert21xBound
lemma cert0xSlice9 : Slice cert0xR cert0xG (subcubeFast 32 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert35xR) (qGoal := cert35xG) (by decide +kernel) cert35xBound
lemma cert0xSlice10 : Slice cert0xR cert0xG (subcubeFast 16 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert50xR) (qGoal := cert50xG) (by decide +kernel) cert50xBound
lemma cert0xSlice11 : Slice cert0xR cert0xG (subcubeFast 4 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert58xR) (qGoal := cert58xG) (by decide +kernel) cert58xBound
lemma cert0xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert0xR cert0xG p.1 p.2) cert0xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert0xR cert0xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert0xSlice0) (forall_cons (fun _ h => by cases h; exact cert0xSlice1) (forall_cons (fun _ h => by cases h; exact cert0xSlice2) (forall_cons (fun _ h => by cases h; exact cert0xSlice3) (forall_cons (fun _ h => by cases h; exact cert0xSlice4) (forall_cons (fun _ h => by cases h; exact cert0xSlice5) (forall_cons (fun _ h => by cases h; exact cert0xSlice6) (forall_cons (fun _ h => by cases h; exact cert0xSlice7) (forall_cons (fun _ h => by cases h; exact cert0xSlice8) (forall_cons (fun _ h => by cases h; exact cert0xSlice9) (forall_cons (fun _ h => by cases h; exact cert0xSlice10) (forall_cons (fun _ h => by cases h; exact cert0xSlice11) (fun _ h => (List.not_mem_nil h).elim)))))))))))))
def cert0xEmpty : BT (List (List Nat)) := BT.empty
lemma cert0xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG (9 - 1) xs.toFinset) cert0xEmpty := trivial
def cert0xBlock9_0Specs : List PoolSpec := [(5,[]),(4,[]),(6,[]),(7,[]),(2,[(0,0,1),(1,8,5)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(2,[(0,0,1),(1,8,7)]),(3,[]),(0,[]),(1,[]),(2,[])]
def cert0xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert0xW cert0xR cert0xSlices cert0xBlock9_0Specs
def cert0xBlock9_0 : List NodeSpec := [([0,1,13,2,3,4,5,6,7],[0,1,2,3,8,9,10,11],[]),([0,1,2,3,4,5,6,12],[0,1,5,6,7],[]),([0,1,2,3,4,11,6,7],[0,1,4,5,6],[])]
lemma cert0xBlock9_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock9_0Pools cert0xAutos cert0xEmpty 9 cert0xBlock9_0 = true := by decide +kernel
lemma cert0xBlock9_0Mem : ∀ ns ∈ cert0xBlock9_0, Impossible cert0xG 9 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xEmptyOk cert0xBlock9_0Ok
def cert0xBlock9_1Specs : List PoolSpec := [(5,[]),(4,[]),(6,[]),(7,[]),(2,[(0,0,1)]),(3,[(0,0,1)])]
def cert0xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock9_1Specs
def cert0xBlock9_1 : List NodeSpec := [([0,1,2,3,10,5,6,7],[0,1,2,3,4,5],[]),([0,1,9,3,4,5,6,7],[0,1,2,3,4,5],[])]
lemma cert0xBlock9_1Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock9_1Pools cert0xAutos cert0xEmpty 9 cert0xBlock9_1 = true := by decide +kernel
lemma cert0xBlock9_1Mem : ∀ ns ∈ cert0xBlock9_1, Impossible cert0xG 9 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xEmptyOk cert0xBlock9_1Ok
def cert0xNodes9 : List NodeSpec := cert0xBlock9_0 ++ cert0xBlock9_1
def cert0xBucket9 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes9
lemma cert0xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 9 xs.toFinset) cert0xBucket9 := buildBucketsBT_of_mem (forall_append cert0xBlock9_0Mem cert0xBlock9_1Mem)
def cert0xBlock10_0Specs : List PoolSpec := [(5,[]),(4,[]),(6,[]),(7,[]),(2,[(0,0,1)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(3,[]),(0,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(8,[(2,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(3,[(2,0,1)]),(10,[(2,0,1)]),(2,[(3,0,1)]),(9,[(3,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(3,[(3,0,1)]),(11,[(3,0,1)])]
def cert0xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock10_0Specs
def cert0xBlock10_0 : List NodeSpec := [([14,0,1,2,3,4,5,6,7],[0,2,3,11,12,13,14,15,16],[0]),([15,0,1,2,3,4,5,6,7],[1,2,3,17,18,19,20,21,22],[0]),([8,0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8,9,10],[0])]
lemma cert0xBlock10_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock10_0Pools cert0xAutos cert0xBucket9 10 cert0xBlock10_0 = true := by decide +kernel
lemma cert0xBlock10_0Mem : ∀ ns ∈ cert0xBlock10_0, Impossible cert0xG 10 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket9Ok cert0xBlock10_0Ok
def cert0xBlock10_1Specs : List PoolSpec := [(5,[]),(4,[]),(0,[(1,0,1)]),(2,[(1,0,1)]),(10,[(1,0,1)]),(11,[(1,0,1)]),(3,[(1,0,1)]),(8,[(1,0,1)]),(9,[(1,0,1)]),(1,[(1,0,1)])]
def cert0xBlock10_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert0xW cert0xR cert0xSlices cert0xBlock10_1Specs
def cert0xBlock10_1 : List NodeSpec := [([0,1,13,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8,9],[])]
lemma cert0xBlock10_1Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock10_1Pools cert0xAutos cert0xBucket9 10 cert0xBlock10_1 = true := by decide +kernel
lemma cert0xBlock10_1Mem : ∀ ns ∈ cert0xBlock10_1, Impossible cert0xG 10 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket9Ok cert0xBlock10_1Ok
def cert0xNodes10 : List NodeSpec := cert0xBlock10_0 ++ cert0xBlock10_1
def cert0xBucket10 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes10
lemma cert0xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 10 xs.toFinset) cert0xBucket10 := buildBucketsBT_of_mem (forall_append cert0xBlock10_0Mem cert0xBlock10_1Mem)
def cert0xBlock11_0Specs : List PoolSpec := [(3,[]),(0,[]),(1,[]),(2,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def cert0xBlock11_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock11_0Specs
def cert0xBlock11_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7],[0])]
lemma cert0xBlock11_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock11_0Pools cert0xAutos cert0xBucket10 11 cert0xBlock11_0 = true := by decide +kernel
lemma cert0xBlock11_0Mem : ∀ ns ∈ cert0xBlock11_0, Impossible cert0xG 11 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket10Ok cert0xBlock11_0Ok
def cert0xNodes11 : List NodeSpec := cert0xBlock11_0
def cert0xBucket11 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes11
lemma cert0xBucket11Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 11 xs.toFinset) cert0xBucket11 := buildBucketsBT_of_mem cert0xBlock11_0Mem
lemma cert0xBound : Lower cert0xR cert0xG 12 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,4,12),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert0xBucket11Ok (by decide +kernel)
def cert69xR : List Nat := varsOf 15
def cert69xG : Nat := 0xeae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eae0
def cert69xPos : List Nat := [5,5,6,9,11,11,14]
def cert69xNeg : List Nat := [1,4,2,1,3,10,10]
def cert69xMask : Nat := fullMask 7
def cert69xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3b,0x19),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x74,0x74),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x47,0x2),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x78,0x60)]
def cert69xSteps : List (Nat × Nat × Nat) := []
def cert69xW : BT Decor := buildWiresBT 2 cert69xBase cert69xSteps
def cert69xAutoList : List (List (Nat × Nat)) := [[]]
def cert69xAutos : BT (List (Nat × Nat)) := btOfList 1 cert69xAutoList
lemma cert69xPairs : goodPairs cert69xG cert69xPos cert69xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert69xBaseOk : ∀ x ∈ cert69xBase, faithful cert69xPos cert69xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert69xWOk : btAll (fun x => faithful cert69xPos cert69xNeg x ∧ x.1 < 2^256) cert69xW := buildWiresBT_faithful cert69xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert69xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert69xG = cert69xG) cert69xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert69xSliceList : List (Option (Nat × Nat)) := []
def cert69xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert69xSliceList
lemma cert69xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert69xR cert69xG p.1 p.2) cert69xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert69xR cert69xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert69xEmpty : BT (List (List Nat)) := BT.empty
lemma cert69xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert69xG (3 - 1) xs.toFinset) cert69xEmpty := trivial
def cert69xBlock3_0Specs : List PoolSpec := []
def cert69xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert69xW cert69xR cert69xSlices cert69xBlock3_0Specs
def cert69xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert69xBlock3_0Ok : checkNodesBT cert69xW cert69xG cert69xMask cert69xBlock3_0Pools cert69xAutos cert69xEmpty 3 cert69xBlock3_0 = true := by decide +kernel
lemma cert69xBlock3_0Mem : ∀ ns ∈ cert69xBlock3_0, Impossible cert69xG 3 (nodeValsBT cert69xW ns).toFinset := checkNodesBT_mem (by decide) cert69xPairs cert69xWOk (buildPoolsBT_sound cert69xSlicesOk) cert69xAutosOk cert69xEmptyOk cert69xBlock3_0Ok
def cert69xNodes3 : List NodeSpec := cert69xBlock3_0
def cert69xBucket3 : BT (List (List Nat)) := buildBucketsBT cert69xW cert69xNodes3
lemma cert69xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert69xG 3 xs.toFinset) cert69xBucket3 := buildBucketsBT_of_mem cert69xBlock3_0Mem
lemma cert69xBound : Lower cert69xR cert69xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 3,1,9)]) (by decide +kernel) cert69xBucket3Ok (by decide +kernel)
def cert70xR : List Nat := varsOf 23
def cert70xG : Nat := 0xecece0e0ecece0e0ecece0e0ecece0e0ecece0e0ecece0e0ecece0e0ecece0e0
def cert70xPos : List Nat := [5,5,6,6,18,19,19,21]
def cert70xNeg : List Nat := [1,4,2,4,2,3,17,17]
def cert70xMask : Nat := fullMask 8
def cert70xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xe3,0xe1),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x7c,0x34),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x8f,0xa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf0,0xc0)]
def cert70xSteps : List (Nat × Nat × Nat) := []
def cert70xW : BT Decor := buildWiresBT 2 cert70xBase cert70xSteps
def cert70xAutoList : List (List (Nat × Nat)) := [[]]
def cert70xAutos : BT (List (Nat × Nat)) := btOfList 1 cert70xAutoList
lemma cert70xPairs : goodPairs cert70xG cert70xPos cert70xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert70xBaseOk : ∀ x ∈ cert70xBase, faithful cert70xPos cert70xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert70xWOk : btAll (fun x => faithful cert70xPos cert70xNeg x ∧ x.1 < 2^256) cert70xW := buildWiresBT_faithful cert70xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert70xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert70xG = cert70xG) cert70xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert70xSliceList : List (Option (Nat × Nat)) := []
def cert70xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert70xSliceList
lemma cert70xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert70xR cert70xG p.1 p.2) cert70xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert70xR cert70xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert70xEmpty : BT (List (List Nat)) := BT.empty
lemma cert70xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert70xG (3 - 1) xs.toFinset) cert70xEmpty := trivial
def cert70xBlock3_0Specs : List PoolSpec := []
def cert70xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert70xW cert70xR cert70xSlices cert70xBlock3_0Specs
def cert70xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert70xBlock3_0Ok : checkNodesBT cert70xW cert70xG cert70xMask cert70xBlock3_0Pools cert70xAutos cert70xEmpty 3 cert70xBlock3_0 = true := by decide +kernel
lemma cert70xBlock3_0Mem : ∀ ns ∈ cert70xBlock3_0, Impossible cert70xG 3 (nodeValsBT cert70xW ns).toFinset := checkNodesBT_mem (by decide) cert70xPairs cert70xWOk (buildPoolsBT_sound cert70xSlicesOk) cert70xAutosOk cert70xEmptyOk cert70xBlock3_0Ok
def cert70xNodes3 : List NodeSpec := cert70xBlock3_0
def cert70xBucket3 : BT (List (List Nat)) := buildBucketsBT cert70xW cert70xNodes3
lemma cert70xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert70xG 3 xs.toFinset) cert70xBucket3 := buildBucketsBT_of_mem cert70xBlock3_0Mem
lemma cert70xBound : Lower cert70xR cert70xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 4,2,18)]) (by decide +kernel) cert70xBucket3Ok (by decide +kernel)
def cert71xR : List Nat := varsOf 27
def cert71xG : Nat := 0xffccaa00ffccaa00ffccaa00ffccaa00ffccaa00ffccaa00ffccaa00ffccaa00
def cert71xPos : List Nat := [9,9,11,11,18,19,24,24]
def cert71xNeg : List Nat := [1,8,3,10,2,3,8,16]
def cert71xMask : Nat := fullMask 8
def cert71xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcf,0x4a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf0,0x80)]
def cert71xSteps : List (Nat × Nat × Nat) := []
def cert71xW : BT Decor := buildWiresBT 2 cert71xBase cert71xSteps
def cert71xAutoList : List (List (Nat × Nat)) := [[]]
def cert71xAutos : BT (List (Nat × Nat)) := btOfList 1 cert71xAutoList
lemma cert71xPairs : goodPairs cert71xG cert71xPos cert71xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert71xBaseOk : ∀ x ∈ cert71xBase, faithful cert71xPos cert71xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert71xWOk : btAll (fun x => faithful cert71xPos cert71xNeg x ∧ x.1 < 2^256) cert71xW := buildWiresBT_faithful cert71xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert71xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert71xG = cert71xG) cert71xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert71xSliceList : List (Option (Nat × Nat)) := []
def cert71xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert71xSliceList
lemma cert71xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert71xR cert71xG p.1 p.2) cert71xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert71xR cert71xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert71xEmpty : BT (List (List Nat)) := BT.empty
lemma cert71xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert71xG (3 - 1) xs.toFinset) cert71xEmpty := trivial
def cert71xBlock3_0Specs : List PoolSpec := []
def cert71xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert71xW cert71xR cert71xSlices cert71xBlock3_0Specs
def cert71xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert71xBlock3_0Ok : checkNodesBT cert71xW cert71xG cert71xMask cert71xBlock3_0Pools cert71xAutos cert71xEmpty 3 cert71xBlock3_0 = true := by decide +kernel
lemma cert71xBlock3_0Mem : ∀ ns ∈ cert71xBlock3_0, Impossible cert71xG 3 (nodeValsBT cert71xW ns).toFinset := checkNodesBT_mem (by decide) cert71xPairs cert71xWOk (buildPoolsBT_sound cert71xSlicesOk) cert71xAutosOk cert71xEmptyOk cert71xBlock3_0Ok
def cert71xNodes3 : List NodeSpec := cert71xBlock3_0
def cert71xBucket3 : BT (List (List Nat)) := buildBucketsBT cert71xW cert71xNodes3
lemma cert71xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert71xG 3 xs.toFinset) cert71xBucket3 := buildBucketsBT_of_mem cert71xBlock3_0Mem
lemma cert71xBound : Lower cert71xR cert71xG 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18)]) (by decide +kernel) cert71xBucket3Ok (by decide +kernel)
def cert72xR : List Nat := varsOf 29
def cert72xG : Nat := 0xffa0aaa0ffa0aaa0ffa0aaa0ffa0aaa0ffa0aaa0ffa0aaa0ffa0aaa0ffa0aaa0
def cert72xPos : List Nat := [5,5,9,9,21,21,28]
def cert72xNeg : List Nat := [1,4,1,8,17,20,20]
def cert72xMask : Nat := fullMask 7
def cert72xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73,0x62),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x8),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x70,0x70)]
def cert72xSteps : List (Nat × Nat × Nat) := []
def cert72xW : BT Decor := buildWiresBT 2 cert72xBase cert72xSteps
def cert72xAutoList : List (List (Nat × Nat)) := [[]]
def cert72xAutos : BT (List (Nat × Nat)) := btOfList 1 cert72xAutoList
lemma cert72xPairs : goodPairs cert72xG cert72xPos cert72xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert72xBaseOk : ∀ x ∈ cert72xBase, faithful cert72xPos cert72xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert72xWOk : btAll (fun x => faithful cert72xPos cert72xNeg x ∧ x.1 < 2^256) cert72xW := buildWiresBT_faithful cert72xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert72xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert72xG = cert72xG) cert72xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert72xSliceList : List (Option (Nat × Nat)) := []
def cert72xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert72xSliceList
lemma cert72xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert72xR cert72xG p.1 p.2) cert72xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert72xR cert72xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert72xEmpty : BT (List (List Nat)) := BT.empty
lemma cert72xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert72xG (3 - 1) xs.toFinset) cert72xEmpty := trivial
def cert72xBlock3_0Specs : List PoolSpec := []
def cert72xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert72xW cert72xR cert72xSlices cert72xBlock3_0Specs
def cert72xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert72xBlock3_0Ok : checkNodesBT cert72xW cert72xG cert72xMask cert72xBlock3_0Pools cert72xAutos cert72xEmpty 3 cert72xBlock3_0 = true := by decide +kernel
lemma cert72xBlock3_0Mem : ∀ ns ∈ cert72xBlock3_0, Impossible cert72xG 3 (nodeValsBT cert72xW ns).toFinset := checkNodesBT_mem (by decide) cert72xPairs cert72xWOk (buildPoolsBT_sound cert72xSlicesOk) cert72xAutosOk cert72xEmptyOk cert72xBlock3_0Ok
def cert72xNodes3 : List NodeSpec := cert72xBlock3_0
def cert72xBucket3 : BT (List (List Nat)) := buildBucketsBT cert72xW cert72xNodes3
lemma cert72xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert72xG 3 xs.toFinset) cert72xBucket3 := buildBucketsBT_of_mem cert72xBlock3_0Mem
lemma cert72xBound : Lower cert72xR cert72xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,8,24)]) (by decide +kernel) cert72xBucket3Ok (by decide +kernel)
def cert73xR : List Nat := varsOf 30
def cert73xG : Nat := 0xffccc0c0ffccc0c0ffccc0c0ffccc0c0ffccc0c0ffccc0c0ffccc0c0ffccc0c0
def cert73xPos : List Nat := [6,6,14,14,18,18,28]
def cert73xNeg : List Nat := [2,4,10,12,2,16,12]
def cert73xMask : Nat := fullMask 7
def cert73xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x4c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x70,0x20)]
def cert73xSteps : List (Nat × Nat × Nat) := []
def cert73xW : BT Decor := buildWiresBT 2 cert73xBase cert73xSteps
def cert73xAutoList : List (List (Nat × Nat)) := [[]]
def cert73xAutos : BT (List (Nat × Nat)) := btOfList 1 cert73xAutoList
lemma cert73xPairs : goodPairs cert73xG cert73xPos cert73xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert73xBaseOk : ∀ x ∈ cert73xBase, faithful cert73xPos cert73xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert73xWOk : btAll (fun x => faithful cert73xPos cert73xNeg x ∧ x.1 < 2^256) cert73xW := buildWiresBT_faithful cert73xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert73xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert73xG = cert73xG) cert73xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert73xSliceList : List (Option (Nat × Nat)) := []
def cert73xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert73xSliceList
lemma cert73xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert73xR cert73xG p.1 p.2) cert73xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert73xR cert73xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert73xEmpty : BT (List (List Nat)) := BT.empty
lemma cert73xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert73xG (3 - 1) xs.toFinset) cert73xEmpty := trivial
def cert73xBlock3_0Specs : List PoolSpec := []
def cert73xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert73xW cert73xR cert73xSlices cert73xBlock3_0Specs
def cert73xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert73xBlock3_0Ok : checkNodesBT cert73xW cert73xG cert73xMask cert73xBlock3_0Pools cert73xAutos cert73xEmpty 3 cert73xBlock3_0 = true := by decide +kernel
lemma cert73xBlock3_0Mem : ∀ ns ∈ cert73xBlock3_0, Impossible cert73xG 3 (nodeValsBT cert73xW ns).toFinset := checkNodesBT_mem (by decide) cert73xPairs cert73xWOk (buildPoolsBT_sound cert73xSlicesOk) cert73xAutosOk cert73xEmptyOk cert73xBlock3_0Ok
def cert73xNodes3 : List NodeSpec := cert73xBlock3_0
def cert73xBucket3 : BT (List (List Nat)) := buildBucketsBT cert73xW cert73xNodes3
lemma cert73xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert73xG 3 xs.toFinset) cert73xBucket3 := buildBucketsBT_of_mem cert73xBlock3_0Mem
lemma cert73xBound : Lower cert73xR cert73xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,2,18)]) (by decide +kernel) cert73xBucket3Ok (by decide +kernel)
def cert68xR : List Nat := varsOf 31
def cert68xG : Nat := 0xffeceae0ffeceae0ffeceae0ffeceae0ffeceae0ffeceae0ffeceae0ffeceae0
def cert68xPos : List Nat := [5,5,5,5,5,6,6,6,6,6,9,9,9,9,9,11,11,14,14,18,18,18,19,19,21,21,24,24,28,28]
def cert68xNeg : List Nat := [1,3,4,12,17,2,3,4,10,20,1,3,8,10,17,3,10,10,12,2,3,16,3,17,17,20,8,16,12,20]
def cert68xMask : Nat := fullMask 30
def cert68xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3c1fc1f,0x1d0cc53),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xff83e0,0x5ba962),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x330603ff,0x3204028c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c07fc00,0x14073108),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3ff80000,0x2ba04210)]
def cert68xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,2),(1,0,2),(1,0,3),(1,0,4),(3,3,9),(1,1,2),(1,1,3),(2,12,4),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(3,1,17),(1,3,4)]
def cert68xW : BT Decor := buildWiresBT 5 cert68xBase cert68xSteps
def cert68xAutoList : List (List (Nat × Nat)) := [[]]
def cert68xAutos : BT (List (Nat × Nat)) := btOfList 1 cert68xAutoList
lemma cert68xPairs : goodPairs cert68xG cert68xPos cert68xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert68xBaseOk : ∀ x ∈ cert68xBase, faithful cert68xPos cert68xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert68xWOk : btAll (fun x => faithful cert68xPos cert68xNeg x ∧ x.1 < 2^256) cert68xW := buildWiresBT_faithful cert68xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert68xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert68xG = cert68xG) cert68xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert68xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 0,4),some (subcubeFast 8 0,4),some (subcubeFast 4 0,4),some (subcubeFast 2 0,4),some (subcubeFast 1 0,4)]
def cert68xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert68xSliceList
lemma cert68xSlice0 : Slice cert68xR cert68xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert69xR) (qGoal := cert69xG) (by decide +kernel) cert69xBound
lemma cert68xSlice1 : Slice cert68xR cert68xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert70xR) (qGoal := cert70xG) (by decide +kernel) cert70xBound
lemma cert68xSlice2 : Slice cert68xR cert68xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert71xR) (qGoal := cert71xG) (by decide +kernel) cert71xBound
lemma cert68xSlice3 : Slice cert68xR cert68xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert72xR) (qGoal := cert72xG) (by decide +kernel) cert72xBound
lemma cert68xSlice4 : Slice cert68xR cert68xG (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert73xR) (qGoal := cert73xG) (by decide +kernel) cert73xBound
lemma cert68xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert68xR cert68xG p.1 p.2) cert68xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert68xR cert68xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert68xSlice0) (forall_cons (fun _ h => by cases h; exact cert68xSlice1) (forall_cons (fun _ h => by cases h; exact cert68xSlice2) (forall_cons (fun _ h => by cases h; exact cert68xSlice3) (forall_cons (fun _ h => by cases h; exact cert68xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert68xEmpty : BT (List (List Nat)) := BT.empty
lemma cert68xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert68xG (4 - 1) xs.toFinset) cert68xEmpty := trivial
def cert68xBlock4_0Specs : List PoolSpec := []
def cert68xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert68xW cert68xR cert68xSlices cert68xBlock4_0Specs
def cert68xBlock4_0 : List NodeSpec := [([13,0,1,2,3],[],[]),([10,0,1,2,4],[],[]),([6,0,1,3,4],[],[])]
lemma cert68xBlock4_0Ok : checkNodesBT cert68xW cert68xG cert68xMask cert68xBlock4_0Pools cert68xAutos cert68xEmpty 4 cert68xBlock4_0 = true := by decide +kernel
lemma cert68xBlock4_0Mem : ∀ ns ∈ cert68xBlock4_0, Impossible cert68xG 4 (nodeValsBT cert68xW ns).toFinset := checkNodesBT_mem (by decide) cert68xPairs cert68xWOk (buildPoolsBT_sound cert68xSlicesOk) cert68xAutosOk cert68xEmptyOk cert68xBlock4_0Ok
def cert68xBlock4_1Specs : List PoolSpec := []
def cert68xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert68xW cert68xR cert68xSlices cert68xBlock4_1Specs
def cert68xBlock4_1 : List NodeSpec := [([18,0,2,3,4],[],[]),([16,1,2,3,4],[],[])]
lemma cert68xBlock4_1Ok : checkNodesBT cert68xW cert68xG cert68xMask cert68xBlock4_1Pools cert68xAutos cert68xEmpty 4 cert68xBlock4_1 = true := by decide +kernel
lemma cert68xBlock4_1Mem : ∀ ns ∈ cert68xBlock4_1, Impossible cert68xG 4 (nodeValsBT cert68xW ns).toFinset := checkNodesBT_mem (by decide) cert68xPairs cert68xWOk (buildPoolsBT_sound cert68xSlicesOk) cert68xAutosOk cert68xEmptyOk cert68xBlock4_1Ok
def cert68xNodes4 : List NodeSpec := cert68xBlock4_0 ++ cert68xBlock4_1
def cert68xBucket4 : BT (List (List Nat)) := buildBucketsBT cert68xW cert68xNodes4
lemma cert68xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert68xG 4 xs.toFinset) cert68xBucket4 := buildBucketsBT_of_mem (forall_append cert68xBlock4_0Mem cert68xBlock4_1Mem)
def cert68xBlock5_0Specs : List PoolSpec := [(2,[])]
def cert68xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert68xW cert68xR cert68xSlices cert68xBlock5_0Specs
def cert68xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[],[])]
lemma cert68xBlock5_0Ok : checkNodesBT cert68xW cert68xG cert68xMask cert68xBlock5_0Pools cert68xAutos cert68xBucket4 5 cert68xBlock5_0 = true := by decide +kernel
lemma cert68xBlock5_0Mem : ∀ ns ∈ cert68xBlock5_0, Impossible cert68xG 5 (nodeValsBT cert68xW ns).toFinset := checkNodesBT_mem (by decide) cert68xPairs cert68xWOk (buildPoolsBT_sound cert68xSlicesOk) cert68xAutosOk cert68xBucket4Ok cert68xBlock5_0Ok
def cert68xBlock5_1Specs : List PoolSpec := [(0,[]),(4,[])]
def cert68xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert68xW cert68xR cert68xSlices cert68xBlock5_1Specs
def cert68xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,12,4],[0],[0]),([0,1,2,3,15,4],[1],[0])]
lemma cert68xBlock5_1Ok : checkNodesBT cert68xW cert68xG cert68xMask cert68xBlock5_1Pools cert68xAutos cert68xBucket4 5 cert68xBlock5_1 = true := by decide +kernel
lemma cert68xBlock5_1Mem : ∀ ns ∈ cert68xBlock5_1, Impossible cert68xG 5 (nodeValsBT cert68xW ns).toFinset := checkNodesBT_mem (by decide) cert68xPairs cert68xWOk (buildPoolsBT_sound cert68xSlicesOk) cert68xAutosOk cert68xBucket4Ok cert68xBlock5_1Ok
def cert68xBlock5_2Specs : List PoolSpec := [(1,[]),(3,[])]
def cert68xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert68xW cert68xR cert68xSlices cert68xBlock5_2Specs
def cert68xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,17],[1],[0])]
lemma cert68xBlock5_2Ok : checkNodesBT cert68xW cert68xG cert68xMask cert68xBlock5_2Pools cert68xAutos cert68xBucket4 5 cert68xBlock5_2 = true := by decide +kernel
lemma cert68xBlock5_2Mem : ∀ ns ∈ cert68xBlock5_2, Impossible cert68xG 5 (nodeValsBT cert68xW ns).toFinset := checkNodesBT_mem (by decide) cert68xPairs cert68xWOk (buildPoolsBT_sound cert68xSlicesOk) cert68xAutosOk cert68xBucket4Ok cert68xBlock5_2Ok
def cert68xBlock5_3Specs : List PoolSpec := []
def cert68xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert68xW cert68xR cert68xSlices cert68xBlock5_3Specs
def cert68xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert68xBlock5_3Ok : checkNodesBT cert68xW cert68xG cert68xMask cert68xBlock5_3Pools cert68xAutos cert68xBucket4 5 cert68xBlock5_3 = true := by decide +kernel
lemma cert68xBlock5_3Mem : ∀ ns ∈ cert68xBlock5_3, Impossible cert68xG 5 (nodeValsBT cert68xW ns).toFinset := checkNodesBT_mem (by decide) cert68xPairs cert68xWOk (buildPoolsBT_sound cert68xSlicesOk) cert68xAutosOk cert68xBucket4Ok cert68xBlock5_3Ok
def cert68xNodes5 : List NodeSpec := cert68xBlock5_0 ++ cert68xBlock5_1 ++ cert68xBlock5_2 ++ cert68xBlock5_3
def cert68xBucket5 : BT (List (List Nat)) := buildBucketsBT cert68xW cert68xNodes5
lemma cert68xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert68xG 5 xs.toFinset) cert68xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert68xBlock5_0Mem cert68xBlock5_1Mem) cert68xBlock5_2Mem) cert68xBlock5_3Mem)
def cert68xBlock6_0Specs : List PoolSpec := [(2,[]),(1,[]),(0,[]),(4,[]),(3,[])]
def cert68xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert68xW cert68xR cert68xSlices cert68xBlock6_0Specs
def cert68xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert68xBlock6_0Ok : checkNodesBT cert68xW cert68xG cert68xMask cert68xBlock6_0Pools cert68xAutos cert68xBucket5 6 cert68xBlock6_0 = true := by decide +kernel
lemma cert68xBlock6_0Mem : ∀ ns ∈ cert68xBlock6_0, Impossible cert68xG 6 (nodeValsBT cert68xW ns).toFinset := checkNodesBT_mem (by decide) cert68xPairs cert68xWOk (buildPoolsBT_sound cert68xSlicesOk) cert68xAutosOk cert68xBucket5Ok cert68xBlock6_0Ok
def cert68xNodes6 : List NodeSpec := cert68xBlock6_0
def cert68xBucket6 : BT (List (List Nat)) := buildBucketsBT cert68xW cert68xNodes6
lemma cert68xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert68xG 6 xs.toFinset) cert68xBucket6 := buildBucketsBT_of_mem cert68xBlock6_0Mem
lemma cert68xBound : Lower cert68xR cert68xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,2,18)]) (by decide +kernel) cert68xBucket6Ok (by decide +kernel)
def cert75xR : List Nat := varsOf 57
def cert75xG : Nat := 0xffaaaaaaff00aa00ffaaaaaaff00aa00ffaaaaaaff00aa00ffaaaaaaff00aa00
def cert75xPos : List Nat := [9,9,24,33,49,49,56]
def cert75xNeg : List Nat := [1,8,16,1,17,48,48]
def cert75xMask : Nat := fullMask 7
def cert75xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3b,0x19),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x47,0x2),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x74,0x74),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78,0x60)]
def cert75xSteps : List (Nat × Nat × Nat) := []
def cert75xW : BT Decor := buildWiresBT 2 cert75xBase cert75xSteps
def cert75xAutoList : List (List (Nat × Nat)) := [[]]
def cert75xAutos : BT (List (Nat × Nat)) := btOfList 1 cert75xAutoList
lemma cert75xPairs : goodPairs cert75xG cert75xPos cert75xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert75xBaseOk : ∀ x ∈ cert75xBase, faithful cert75xPos cert75xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert75xWOk : btAll (fun x => faithful cert75xPos cert75xNeg x ∧ x.1 < 2^256) cert75xW := buildWiresBT_faithful cert75xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert75xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert75xG = cert75xG) cert75xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert75xSliceList : List (Option (Nat × Nat)) := []
def cert75xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert75xSliceList
lemma cert75xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert75xR cert75xG p.1 p.2) cert75xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert75xR cert75xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert75xEmpty : BT (List (List Nat)) := BT.empty
lemma cert75xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert75xG (3 - 1) xs.toFinset) cert75xEmpty := trivial
def cert75xBlock3_0Specs : List PoolSpec := []
def cert75xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert75xW cert75xR cert75xSlices cert75xBlock3_0Specs
def cert75xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert75xBlock3_0Ok : checkNodesBT cert75xW cert75xG cert75xMask cert75xBlock3_0Pools cert75xAutos cert75xEmpty 3 cert75xBlock3_0 = true := by decide +kernel
lemma cert75xBlock3_0Mem : ∀ ns ∈ cert75xBlock3_0, Impossible cert75xG 3 (nodeValsBT cert75xW ns).toFinset := checkNodesBT_mem (by decide) cert75xPairs cert75xWOk (buildPoolsBT_sound cert75xSlicesOk) cert75xAutosOk cert75xEmptyOk cert75xBlock3_0Ok
def cert75xNodes3 : List NodeSpec := cert75xBlock3_0
def cert75xBucket3 : BT (List (List Nat)) := buildBucketsBT cert75xW cert75xNodes3
lemma cert75xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert75xG 3 xs.toFinset) cert75xBucket3 := buildBucketsBT_of_mem cert75xBlock3_0Mem
lemma cert75xBound : Lower cert75xR cert75xG 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 4,8,24),(VAR 5,1,33)]) (by decide +kernel) cert75xBucket3Ok (by decide +kernel)
def cert74xR : List Nat := varsOf 125
def cert74xG : Nat := 0xffffffffffa0aaa0ffaaaaaaffa0aaa0ffffffffffa0aaa0ffaaaaaaffa0aaa0
def cert74xPos : List Nat := [5,5,9,9,21,21,24,24,28,28,33,33,49,56,56,69,69,73,88,96,96,100,100,104,104,112]
def cert74xNeg : List Nat := [1,4,1,8,17,20,8,16,12,20,1,32,17,40,48,65,68,65,72,32,64,36,68,40,72,48]
def cert74xMask : Nat := fullMask 26
def cert74xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x39c3f,0x29415),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x618333,0x610322),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x18663cc,0x1842148),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x20473f0,0x20052b0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f87c00,0x2a86800),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff8000,0x1578000)]
def cert74xSteps : List (Nat × Nat × Nat) := [(2,0,1)]
def cert74xW : BT Decor := buildWiresBT 3 cert74xBase cert74xSteps
def cert74xAutoList : List (List (Nat × Nat)) := [[]]
def cert74xAutos : BT (List (Nat × Nat)) := btOfList 1 cert74xAutoList
lemma cert74xPairs : goodPairs cert74xG cert74xPos cert74xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert74xBaseOk : ∀ x ∈ cert74xBase, faithful cert74xPos cert74xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert74xWOk : btAll (fun x => faithful cert74xPos cert74xNeg x ∧ x.1 < 2^256) cert74xW := buildWiresBT_faithful cert74xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert74xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert74xG = cert74xG) cert74xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert74xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 96 0,4),some (subcubeFast 68 0,4),some (subcubeFast 32 64,4),some (subcubeFast 24 0,4),some (subcubeFast 8 16,4)]
def cert74xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert74xSliceList
lemma cert74xSlice0 : Slice cert74xR cert74xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert72xR) (qGoal := cert72xG) (by decide +kernel) cert72xBound
lemma cert74xSlice1 : Slice cert74xR cert74xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert75xR) (qGoal := cert75xG) (by decide +kernel) cert75xBound
lemma cert74xSlice2 : Slice cert74xR cert74xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert72xR) (qGoal := cert72xG) (by decide +kernel) cert72xBound
lemma cert74xSlice3 : Slice cert74xR cert74xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert74xSlice4 : Slice cert74xR cert74xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert74xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert74xR cert74xG p.1 p.2) cert74xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert74xR cert74xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert74xSlice0) (forall_cons (fun _ h => by cases h; exact cert74xSlice1) (forall_cons (fun _ h => by cases h; exact cert74xSlice2) (forall_cons (fun _ h => by cases h; exact cert74xSlice3) (forall_cons (fun _ h => by cases h; exact cert74xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert74xEmpty : BT (List (List Nat)) := BT.empty
lemma cert74xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert74xG (5 - 1) xs.toFinset) cert74xEmpty := trivial
def cert74xBlock5_0Specs : List PoolSpec := []
def cert74xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert74xW cert74xR cert74xSlices cert74xBlock5_0Specs
def cert74xBlock5_0 : List NodeSpec := [([6,0,2,3,4,5],[],[])]
lemma cert74xBlock5_0Ok : checkNodesBT cert74xW cert74xG cert74xMask cert74xBlock5_0Pools cert74xAutos cert74xEmpty 5 cert74xBlock5_0 = true := by decide +kernel
lemma cert74xBlock5_0Mem : ∀ ns ∈ cert74xBlock5_0, Impossible cert74xG 5 (nodeValsBT cert74xW ns).toFinset := checkNodesBT_mem (by decide) cert74xPairs cert74xWOk (buildPoolsBT_sound cert74xSlicesOk) cert74xAutosOk cert74xEmptyOk cert74xBlock5_0Ok
def cert74xNodes5 : List NodeSpec := cert74xBlock5_0
def cert74xBucket5 : BT (List (List Nat)) := buildBucketsBT cert74xW cert74xNodes5
lemma cert74xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert74xG 5 xs.toFinset) cert74xBucket5 := buildBucketsBT_of_mem cert74xBlock5_0Mem
def cert74xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert74xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert74xW cert74xR cert74xSlices cert74xBlock6_0Specs
def cert74xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert74xBlock6_0Ok : checkNodesBT cert74xW cert74xG cert74xMask cert74xBlock6_0Pools cert74xAutos cert74xBucket5 6 cert74xBlock6_0 = true := by decide +kernel
lemma cert74xBlock6_0Mem : ∀ ns ∈ cert74xBlock6_0, Impossible cert74xG 6 (nodeValsBT cert74xW ns).toFinset := checkNodesBT_mem (by decide) cert74xPairs cert74xWOk (buildPoolsBT_sound cert74xSlicesOk) cert74xAutosOk cert74xBucket5Ok cert74xBlock6_0Ok
def cert74xNodes6 : List NodeSpec := cert74xBlock6_0
def cert74xBucket6 : BT (List (List Nat)) := buildBucketsBT cert74xW cert74xNodes6
lemma cert74xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert74xG 6 xs.toFinset) cert74xBucket6 := buildBucketsBT_of_mem cert74xBlock6_0Mem
lemma cert74xBound : Lower cert74xR cert74xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,8,24),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert74xBucket6Ok (by decide +kernel)
def cert77xR : List Nat := varsOf 198
def cert77xG : Nat := 0xffffffffffffffffccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cert77xPos : List Nat := [6,6,70,70,130,130,196]
def cert77xNeg : List Nat := [2,4,66,68,2,128,68]
def cert77xMask : Nat := fullMask 7
def cert77xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert77xSteps : List (Nat × Nat × Nat) := []
def cert77xW : BT Decor := buildWiresBT 2 cert77xBase cert77xSteps
def cert77xAutoList : List (List (Nat × Nat)) := [[]]
def cert77xAutos : BT (List (Nat × Nat)) := btOfList 1 cert77xAutoList
lemma cert77xPairs : goodPairs cert77xG cert77xPos cert77xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert77xBaseOk : ∀ x ∈ cert77xBase, faithful cert77xPos cert77xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert77xWOk : btAll (fun x => faithful cert77xPos cert77xNeg x ∧ x.1 < 2^256) cert77xW := buildWiresBT_faithful cert77xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert77xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert77xG = cert77xG) cert77xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert77xSliceList : List (Option (Nat × Nat)) := []
def cert77xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert77xSliceList
lemma cert77xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert77xR cert77xG p.1 p.2) cert77xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert77xR cert77xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert77xEmpty : BT (List (List Nat)) := BT.empty
lemma cert77xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert77xG (3 - 1) xs.toFinset) cert77xEmpty := trivial
def cert77xBlock3_0Specs : List PoolSpec := []
def cert77xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert77xW cert77xR cert77xSlices cert77xBlock3_0Specs
def cert77xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert77xBlock3_0Ok : checkNodesBT cert77xW cert77xG cert77xMask cert77xBlock3_0Pools cert77xAutos cert77xEmpty 3 cert77xBlock3_0 = true := by decide +kernel
lemma cert77xBlock3_0Mem : ∀ ns ∈ cert77xBlock3_0, Impossible cert77xG 3 (nodeValsBT cert77xW ns).toFinset := checkNodesBT_mem (by decide) cert77xPairs cert77xWOk (buildPoolsBT_sound cert77xSlicesOk) cert77xAutosOk cert77xEmptyOk cert77xBlock3_0Ok
def cert77xNodes3 : List NodeSpec := cert77xBlock3_0
def cert77xBucket3 : BT (List (List Nat)) := buildBucketsBT cert77xW cert77xNodes3
lemma cert77xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert77xG 3 xs.toFinset) cert77xBucket3 := buildBucketsBT_of_mem cert77xBlock3_0Mem
lemma cert77xBound : Lower cert77xR cert77xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert77xBucket3Ok (by decide +kernel)
def cert76xR : List Nat := varsOf 222
def cert76xG : Nat := 0xffffffffffffffffffccccccffccccccffccc0c0ffccc0c0ffccc0c0ffccc0c0
def cert76xPos : List Nat := [6,6,14,14,18,18,24,24,28,28,70,70,82,88,130,130,138,152,152,192,192,196,196,200,208,208]
def cert76xNeg : List Nat := [2,4,10,12,2,16,8,16,12,20,66,68,66,80,2,128,10,136,144,64,128,68,132,136,80,144]
def cert76xMask : Nat := fullMask 26
def cert76xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1dc3f,0x15415),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x600f0f,0x600b0a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8723cc,0x83014c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x30633f0,0x30422a0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f83c00,0x1283c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2d68000)]
def cert76xSteps : List (Nat × Nat × Nat) := [(2,0,1)]
def cert76xW : BT Decor := buildWiresBT 3 cert76xBase cert76xSteps
def cert76xAutoList : List (List (Nat × Nat)) := [[]]
def cert76xAutos : BT (List (Nat × Nat)) := btOfList 1 cert76xAutoList
lemma cert76xPairs : goodPairs cert76xG cert76xPos cert76xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert76xBaseOk : ∀ x ∈ cert76xBase, faithful cert76xPos cert76xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert76xWOk : btAll (fun x => faithful cert76xPos cert76xNeg x ∧ x.1 < 2^256) cert76xW := buildWiresBT_faithful cert76xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert76xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert76xG = cert76xG) cert76xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert76xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,4),some (subcubeFast 128 64,4),some (subcubeFast 68 0,4),some (subcubeFast 24 0,4),some (subcubeFast 16 8,4)]
def cert76xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert76xSliceList
lemma cert76xSlice0 : Slice cert76xR cert76xG (subcubeFast 192 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert73xR) (qGoal := cert73xG) (by decide +kernel) cert73xBound
lemma cert76xSlice1 : Slice cert76xR cert76xG (subcubeFast 128 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert73xR) (qGoal := cert73xG) (by decide +kernel) cert73xBound
lemma cert76xSlice2 : Slice cert76xR cert76xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert76xSlice3 : Slice cert76xR cert76xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert77xR) (qGoal := cert77xG) (by decide +kernel) cert77xBound
lemma cert76xSlice4 : Slice cert76xR cert76xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert77xR) (qGoal := cert77xG) (by decide +kernel) cert77xBound
lemma cert76xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert76xR cert76xG p.1 p.2) cert76xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert76xR cert76xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert76xSlice0) (forall_cons (fun _ h => by cases h; exact cert76xSlice1) (forall_cons (fun _ h => by cases h; exact cert76xSlice2) (forall_cons (fun _ h => by cases h; exact cert76xSlice3) (forall_cons (fun _ h => by cases h; exact cert76xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert76xEmpty : BT (List (List Nat)) := BT.empty
lemma cert76xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert76xG (5 - 1) xs.toFinset) cert76xEmpty := trivial
def cert76xBlock5_0Specs : List PoolSpec := []
def cert76xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert76xW cert76xR cert76xSlices cert76xBlock5_0Specs
def cert76xBlock5_0 : List NodeSpec := [([6,0,2,3,4,5],[],[])]
lemma cert76xBlock5_0Ok : checkNodesBT cert76xW cert76xG cert76xMask cert76xBlock5_0Pools cert76xAutos cert76xEmpty 5 cert76xBlock5_0 = true := by decide +kernel
lemma cert76xBlock5_0Mem : ∀ ns ∈ cert76xBlock5_0, Impossible cert76xG 5 (nodeValsBT cert76xW ns).toFinset := checkNodesBT_mem (by decide) cert76xPairs cert76xWOk (buildPoolsBT_sound cert76xSlicesOk) cert76xAutosOk cert76xEmptyOk cert76xBlock5_0Ok
def cert76xNodes5 : List NodeSpec := cert76xBlock5_0
def cert76xBucket5 : BT (List (List Nat)) := buildBucketsBT cert76xW cert76xNodes5
lemma cert76xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert76xG 5 xs.toFinset) cert76xBucket5 := buildBucketsBT_of_mem cert76xBlock5_0Mem
def cert76xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert76xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert76xW cert76xR cert76xSlices cert76xBlock6_0Specs
def cert76xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert76xBlock6_0Ok : checkNodesBT cert76xW cert76xG cert76xMask cert76xBlock6_0Pools cert76xAutos cert76xBucket5 6 cert76xBlock6_0 = true := by decide +kernel
lemma cert76xBlock6_0Mem : ∀ ns ∈ cert76xBlock6_0, Impossible cert76xG 6 (nodeValsBT cert76xW ns).toFinset := checkNodesBT_mem (by decide) cert76xPairs cert76xWOk (buildPoolsBT_sound cert76xSlicesOk) cert76xAutosOk cert76xBucket5Ok cert76xBlock6_0Ok
def cert76xNodes6 : List NodeSpec := cert76xBlock6_0
def cert76xBucket6 : BT (List (List Nat)) := buildBucketsBT cert76xW cert76xNodes6
lemma cert76xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert76xG 6 xs.toFinset) cert76xBucket6 := buildBucketsBT_of_mem cert76xBlock6_0Mem
lemma cert76xBound : Lower cert76xR cert76xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert76xBucket6Ok (by decide +kernel)
def cert79xR : List Nat := varsOf 39
def cert79xG : Nat := 0xeaeaeaeae0e0e0e0eaeaeaeae0e0e0e0eaeaeaeae0e0e0e0eaeaeaeae0e0e0e0
def cert79xPos : List Nat := [5,5,6,33,35,35,38]
def cert79xNeg : List Nat := [1,4,2,1,3,34,34]
def cert79xMask : Nat := fullMask 7
def cert79xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3b,0x19),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x74,0x74),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x47,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78,0x60)]
def cert79xSteps : List (Nat × Nat × Nat) := []
def cert79xW : BT Decor := buildWiresBT 2 cert79xBase cert79xSteps
def cert79xAutoList : List (List (Nat × Nat)) := [[]]
def cert79xAutos : BT (List (Nat × Nat)) := btOfList 1 cert79xAutoList
lemma cert79xPairs : goodPairs cert79xG cert79xPos cert79xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert79xBaseOk : ∀ x ∈ cert79xBase, faithful cert79xPos cert79xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert79xWOk : btAll (fun x => faithful cert79xPos cert79xNeg x ∧ x.1 < 2^256) cert79xW := buildWiresBT_faithful cert79xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert79xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert79xG = cert79xG) cert79xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert79xSliceList : List (Option (Nat × Nat)) := []
def cert79xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert79xSliceList
lemma cert79xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert79xR cert79xG p.1 p.2) cert79xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert79xR cert79xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert79xEmpty : BT (List (List Nat)) := BT.empty
lemma cert79xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert79xG (3 - 1) xs.toFinset) cert79xEmpty := trivial
def cert79xBlock3_0Specs : List PoolSpec := []
def cert79xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert79xW cert79xR cert79xSlices cert79xBlock3_0Specs
def cert79xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert79xBlock3_0Ok : checkNodesBT cert79xW cert79xG cert79xMask cert79xBlock3_0Pools cert79xAutos cert79xEmpty 3 cert79xBlock3_0 = true := by decide +kernel
lemma cert79xBlock3_0Mem : ∀ ns ∈ cert79xBlock3_0, Impossible cert79xG 3 (nodeValsBT cert79xW ns).toFinset := checkNodesBT_mem (by decide) cert79xPairs cert79xWOk (buildPoolsBT_sound cert79xSlicesOk) cert79xAutosOk cert79xEmptyOk cert79xBlock3_0Ok
def cert79xNodes3 : List NodeSpec := cert79xBlock3_0
def cert79xBucket3 : BT (List (List Nat)) := buildBucketsBT cert79xW cert79xNodes3
lemma cert79xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert79xG 3 xs.toFinset) cert79xBucket3 := buildBucketsBT_of_mem cert79xBlock3_0Mem
lemma cert79xBound : Lower cert79xR cert79xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 5,1,33)]) (by decide +kernel) cert79xBucket3Ok (by decide +kernel)
def cert80xR : List Nat := varsOf 135
def cert80xG : Nat := 0xecececececececececececececececece0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def cert80xPos : List Nat := [5,5,6,6,130,131,131,133]
def cert80xNeg : List Nat := [1,4,2,4,2,3,129,129]
def cert80xMask : Nat := fullMask 8
def cert80xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xe3,0xe1),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x7c,0x34),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert80xSteps : List (Nat × Nat × Nat) := []
def cert80xW : BT Decor := buildWiresBT 2 cert80xBase cert80xSteps
def cert80xAutoList : List (List (Nat × Nat)) := [[]]
def cert80xAutos : BT (List (Nat × Nat)) := btOfList 1 cert80xAutoList
lemma cert80xPairs : goodPairs cert80xG cert80xPos cert80xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert80xBaseOk : ∀ x ∈ cert80xBase, faithful cert80xPos cert80xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert80xWOk : btAll (fun x => faithful cert80xPos cert80xNeg x ∧ x.1 < 2^256) cert80xW := buildWiresBT_faithful cert80xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert80xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert80xG = cert80xG) cert80xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert80xSliceList : List (Option (Nat × Nat)) := []
def cert80xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert80xSliceList
lemma cert80xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert80xR cert80xG p.1 p.2) cert80xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert80xR cert80xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert80xEmpty : BT (List (List Nat)) := BT.empty
lemma cert80xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert80xG (3 - 1) xs.toFinset) cert80xEmpty := trivial
def cert80xBlock3_0Specs : List PoolSpec := []
def cert80xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert80xW cert80xR cert80xSlices cert80xBlock3_0Specs
def cert80xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert80xBlock3_0Ok : checkNodesBT cert80xW cert80xG cert80xMask cert80xBlock3_0Pools cert80xAutos cert80xEmpty 3 cert80xBlock3_0 = true := by decide +kernel
lemma cert80xBlock3_0Mem : ∀ ns ∈ cert80xBlock3_0, Impossible cert80xG 3 (nodeValsBT cert80xW ns).toFinset := checkNodesBT_mem (by decide) cert80xPairs cert80xWOk (buildPoolsBT_sound cert80xSlicesOk) cert80xAutosOk cert80xEmptyOk cert80xBlock3_0Ok
def cert80xNodes3 : List NodeSpec := cert80xBlock3_0
def cert80xBucket3 : BT (List (List Nat)) := buildBucketsBT cert80xW cert80xNodes3
lemma cert80xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert80xG 3 xs.toFinset) cert80xBucket3 := buildBucketsBT_of_mem cert80xBlock3_0Mem
lemma cert80xBound : Lower cert80xR cert80xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 7,2,130)]) (by decide +kernel) cert80xBucket3Ok (by decide +kernel)
def cert78xR : List Nat := varsOf 231
def cert78xG : Nat := 0xffffffffffffffffeeeeeeeeececececffffffffe0e0e0e0eaeaeaeae0e0e0e0
def cert78xPos : List Nat := [5,5,5,5,5,6,6,6,6,33,33,33,33,35,35,38,38,69,69,70,96,96,98,100,100,130,130,131,131,133,133,161,162,192,193,196]
def cert78xNeg : List Nat := [1,4,65,68,129,2,4,34,68,1,3,34,129,3,34,34,36,65,68,68,32,64,34,36,68,2,3,3,129,129,132,129,34,64,129,68]
def cert78xMask : Nat := fullMask 36
def cert78xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f8067e1f,0x4bc023615),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x11e49e1e0,0x10e40eca0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x8618f81ff,0x8418d014a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x181f1fe00,0x100d1c880),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xe01fe0000,0xa012e010c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffe000000,0x4f0001010)]
def cert78xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,6,2),(1,0,4),(3,3,8),(1,0,5),(1,1,3),(1,1,4),(2,12,5),(1,2,3),(3,0,14),(1,2,4),(1,2,5),(3,1,17),(1,3,5),(3,4,19)]
def cert78xW : BT Decor := buildWiresBT 5 cert78xBase cert78xSteps
def cert78xAutoList : List (List (Nat × Nat)) := [[]]
def cert78xAutos : BT (List (Nat × Nat)) := btOfList 1 cert78xAutoList
lemma cert78xPairs : goodPairs cert78xG cert78xPos cert78xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert78xBaseOk : ∀ x ∈ cert78xBase, faithful cert78xPos cert78xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert78xWOk : btAll (fun x => faithful cert78xPos cert78xNeg x ∧ x.1 < 2^256) cert78xW := buildWiresBT_faithful cert78xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert78xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert78xG = cert78xG) cert78xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert78xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,4),some (subcubeFast 130 0,4),some (subcubeFast 96 0,4),some (subcubeFast 33 0,4),some (subcubeFast 6 0,4),some (subcubeFast 5 0,4)]
def cert78xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert78xSliceList
lemma cert78xSlice0 : Slice cert78xR cert78xG (subcubeFast 192 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert79xR) (qGoal := cert79xG) (by decide +kernel) cert79xBound
lemma cert78xSlice1 : Slice cert78xR cert78xG (subcubeFast 130 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert78xSlice2 : Slice cert78xR cert78xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert80xR) (qGoal := cert80xG) (by decide +kernel) cert80xBound
lemma cert78xSlice3 : Slice cert78xR cert78xG (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert77xR) (qGoal := cert77xG) (by decide +kernel) cert77xBound
lemma cert78xSlice4 : Slice cert78xR cert78xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert78xSlice5 : Slice cert78xR cert78xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert12xR) (qGoal := cert12xG) (by decide +kernel) cert12xBound
lemma cert78xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert78xR cert78xG p.1 p.2) cert78xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert78xR cert78xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert78xSlice0) (forall_cons (fun _ h => by cases h; exact cert78xSlice1) (forall_cons (fun _ h => by cases h; exact cert78xSlice2) (forall_cons (fun _ h => by cases h; exact cert78xSlice3) (forall_cons (fun _ h => by cases h; exact cert78xSlice4) (forall_cons (fun _ h => by cases h; exact cert78xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert78xEmpty : BT (List (List Nat)) := BT.empty
lemma cert78xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert78xG (5 - 1) xs.toFinset) cert78xEmpty := trivial
def cert78xBlock5_0Specs : List PoolSpec := []
def cert78xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert78xW cert78xR cert78xSlices cert78xBlock5_0Specs
def cert78xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([20,0,1,2,3,5],[],[]),([9,0,1,2,4,5],[],[])]
lemma cert78xBlock5_0Ok : checkNodesBT cert78xW cert78xG cert78xMask cert78xBlock5_0Pools cert78xAutos cert78xEmpty 5 cert78xBlock5_0 = true := by decide +kernel
lemma cert78xBlock5_0Mem : ∀ ns ∈ cert78xBlock5_0, Impossible cert78xG 5 (nodeValsBT cert78xW ns).toFinset := checkNodesBT_mem (by decide) cert78xPairs cert78xWOk (buildPoolsBT_sound cert78xSlicesOk) cert78xAutosOk cert78xEmptyOk cert78xBlock5_0Ok
def cert78xBlock5_1Specs : List PoolSpec := []
def cert78xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert78xW cert78xR cert78xSlices cert78xBlock5_1Specs
def cert78xBlock5_1 : List NodeSpec := [([7,0,1,3,4,5],[],[]),([18,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma cert78xBlock5_1Ok : checkNodesBT cert78xW cert78xG cert78xMask cert78xBlock5_1Pools cert78xAutos cert78xEmpty 5 cert78xBlock5_1 = true := by decide +kernel
lemma cert78xBlock5_1Mem : ∀ ns ∈ cert78xBlock5_1, Impossible cert78xG 5 (nodeValsBT cert78xW ns).toFinset := checkNodesBT_mem (by decide) cert78xPairs cert78xWOk (buildPoolsBT_sound cert78xSlicesOk) cert78xAutosOk cert78xEmptyOk cert78xBlock5_1Ok
def cert78xNodes5 : List NodeSpec := cert78xBlock5_0 ++ cert78xBlock5_1
def cert78xBucket5 : BT (List (List Nat)) := buildBucketsBT cert78xW cert78xNodes5
lemma cert78xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert78xG 5 xs.toFinset) cert78xBucket5 := buildBucketsBT_of_mem (forall_append cert78xBlock5_0Mem cert78xBlock5_1Mem)
def cert78xBlock6_0Specs : List PoolSpec := [(4,[]),(3,[])]
def cert78xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert78xW cert78xR cert78xSlices cert78xBlock6_0Specs
def cert78xBlock6_0 : List NodeSpec := [([0,1,6,2,3,4,5],[0],[0]),([0,1,2,3,11,4,5],[],[]),([0,1,2,3,14,4,5],[1],[0])]
lemma cert78xBlock6_0Ok : checkNodesBT cert78xW cert78xG cert78xMask cert78xBlock6_0Pools cert78xAutos cert78xBucket5 6 cert78xBlock6_0 = true := by decide +kernel
lemma cert78xBlock6_0Mem : ∀ ns ∈ cert78xBlock6_0, Impossible cert78xG 6 (nodeValsBT cert78xW ns).toFinset := checkNodesBT_mem (by decide) cert78xPairs cert78xWOk (buildPoolsBT_sound cert78xSlicesOk) cert78xAutosOk cert78xBucket5Ok cert78xBlock6_0Ok
def cert78xBlock6_1Specs : List PoolSpec := [(2,[]),(0,[])]
def cert78xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert78xW cert78xR cert78xSlices cert78xBlock6_1Specs
def cert78xBlock6_1 : List NodeSpec := [([0,1,2,3,4,8,5],[0],[0]),([0,1,2,3,4,12,5],[1],[0]),([0,1,2,3,4,16,5],[],[])]
lemma cert78xBlock6_1Ok : checkNodesBT cert78xW cert78xG cert78xMask cert78xBlock6_1Pools cert78xAutos cert78xBucket5 6 cert78xBlock6_1 = true := by decide +kernel
lemma cert78xBlock6_1Mem : ∀ ns ∈ cert78xBlock6_1, Impossible cert78xG 6 (nodeValsBT cert78xW ns).toFinset := checkNodesBT_mem (by decide) cert78xPairs cert78xWOk (buildPoolsBT_sound cert78xSlicesOk) cert78xAutosOk cert78xBucket5Ok cert78xBlock6_1Ok
def cert78xBlock6_2Specs : List PoolSpec := [(4,[]),(0,[])]
def cert78xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert78xW cert78xR cert78xSlices cert78xBlock6_2Specs
def cert78xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,10],[],[]),([0,1,2,3,4,5,17],[0],[0]),([0,1,2,3,4,5,19],[1],[0])]
lemma cert78xBlock6_2Ok : checkNodesBT cert78xW cert78xG cert78xMask cert78xBlock6_2Pools cert78xAutos cert78xBucket5 6 cert78xBlock6_2 = true := by decide +kernel
lemma cert78xBlock6_2Mem : ∀ ns ∈ cert78xBlock6_2, Impossible cert78xG 6 (nodeValsBT cert78xW ns).toFinset := checkNodesBT_mem (by decide) cert78xPairs cert78xWOk (buildPoolsBT_sound cert78xSlicesOk) cert78xAutosOk cert78xBucket5Ok cert78xBlock6_2Ok
def cert78xNodes6 : List NodeSpec := cert78xBlock6_0 ++ cert78xBlock6_1 ++ cert78xBlock6_2
def cert78xBucket6 : BT (List (List Nat)) := buildBucketsBT cert78xW cert78xNodes6
lemma cert78xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert78xG 6 xs.toFinset) cert78xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert78xBlock6_0Mem cert78xBlock6_1Mem) cert78xBlock6_2Mem)
def cert78xBlock7_0Specs : List PoolSpec := [(4,[]),(2,[]),(0,[]),(3,[]),(1,[]),(5,[])]
def cert78xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert78xW cert78xR cert78xSlices cert78xBlock7_0Specs
def cert78xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert78xBlock7_0Ok : checkNodesBT cert78xW cert78xG cert78xMask cert78xBlock7_0Pools cert78xAutos cert78xBucket6 7 cert78xBlock7_0 = true := by decide +kernel
lemma cert78xBlock7_0Mem : ∀ ns ∈ cert78xBlock7_0, Impossible cert78xG 7 (nodeValsBT cert78xW ns).toFinset := checkNodesBT_mem (by decide) cert78xPairs cert78xWOk (buildPoolsBT_sound cert78xSlicesOk) cert78xAutosOk cert78xBucket6Ok cert78xBlock7_0Ok
def cert78xNodes7 : List NodeSpec := cert78xBlock7_0
def cert78xBucket7 : BT (List (List Nat)) := buildBucketsBT cert78xW cert78xNodes7
lemma cert78xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert78xG 7 xs.toFinset) cert78xBucket7 := buildBucketsBT_of_mem cert78xBlock7_0Mem
lemma cert78xBound : Lower cert78xR cert78xG 8 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert78xBucket7Ok (by decide +kernel)
def cert82xR : List Nat := varsOf 105
def cert82xG : Nat := 0xffffffffaa00aa00aaaaaaaaaa00aa00ffffffffaa00aa00aaaaaaaaaa00aa00
def cert82xPos : List Nat := [9,9,33,33,73,73,104]
def cert82xNeg : List Nat := [1,8,1,32,65,72,72]
def cert82xMask : Nat := fullMask 7
def cert82xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert82xSteps : List (Nat × Nat × Nat) := []
def cert82xW : BT Decor := buildWiresBT 2 cert82xBase cert82xSteps
def cert82xAutoList : List (List (Nat × Nat)) := [[]]
def cert82xAutos : BT (List (Nat × Nat)) := btOfList 1 cert82xAutoList
lemma cert82xPairs : goodPairs cert82xG cert82xPos cert82xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert82xBaseOk : ∀ x ∈ cert82xBase, faithful cert82xPos cert82xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert82xWOk : btAll (fun x => faithful cert82xPos cert82xNeg x ∧ x.1 < 2^256) cert82xW := buildWiresBT_faithful cert82xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert82xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert82xG = cert82xG) cert82xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert82xSliceList : List (Option (Nat × Nat)) := []
def cert82xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert82xSliceList
lemma cert82xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert82xR cert82xG p.1 p.2) cert82xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert82xR cert82xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert82xEmpty : BT (List (List Nat)) := BT.empty
lemma cert82xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert82xG (3 - 1) xs.toFinset) cert82xEmpty := trivial
def cert82xBlock3_0Specs : List PoolSpec := []
def cert82xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert82xW cert82xR cert82xSlices cert82xBlock3_0Specs
def cert82xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert82xBlock3_0Ok : checkNodesBT cert82xW cert82xG cert82xMask cert82xBlock3_0Pools cert82xAutos cert82xEmpty 3 cert82xBlock3_0 = true := by decide +kernel
lemma cert82xBlock3_0Mem : ∀ ns ∈ cert82xBlock3_0, Impossible cert82xG 3 (nodeValsBT cert82xW ns).toFinset := checkNodesBT_mem (by decide) cert82xPairs cert82xWOk (buildPoolsBT_sound cert82xSlicesOk) cert82xAutosOk cert82xEmptyOk cert82xBlock3_0Ok
def cert82xNodes3 : List NodeSpec := cert82xBlock3_0
def cert82xBucket3 : BT (List (List Nat)) := buildBucketsBT cert82xW cert82xNodes3
lemma cert82xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert82xG 3 xs.toFinset) cert82xBucket3 := buildBucketsBT_of_mem cert82xBlock3_0Mem
lemma cert82xBound : Lower cert82xR cert82xG 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert82xBucket3Ok (by decide +kernel)
def cert81xR : List Nat := varsOf 249
def cert81xG : Nat := 0xffffffffffffffffffaaaaaaff00aa00ffffffffff00aa00ffaaaaaaff00aa00
def cert81xPos : List Nat := [9,9,24,24,33,33,49,49,56,56,73,73,88,96,96,104,104,112,137,137,152,161,192,193,193,200,208]
def cert81xNeg : List Nat := [1,8,8,16,1,32,17,48,40,48,65,72,72,32,64,40,72,48,129,136,136,129,64,65,129,72,80]
def cert81xMask : Nat := fullMask 27
def cert81xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1ac0cf3,0x1a40451),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x21d9f0f,0x2199906),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x41213cc,0x40202c8),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x23e3f0,0x2a3a0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c3fc00,0x6c15c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x13c0000)]
def cert81xSteps : List (Nat × Nat × Nat) := []
def cert81xW : BT Decor := buildWiresBT 3 cert81xBase cert81xSteps
def cert81xAutoList : List (List (Nat × Nat)) := [[]]
def cert81xAutos : BT (List (Nat × Nat)) := btOfList 1 cert81xAutoList
lemma cert81xPairs : goodPairs cert81xG cert81xPos cert81xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert81xBaseOk : ∀ x ∈ cert81xBase, faithful cert81xPos cert81xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert81xWOk : btAll (fun x => faithful cert81xPos cert81xNeg x ∧ x.1 < 2^256) cert81xW := buildWiresBT_faithful cert81xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert81xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert81xG = cert81xG) cert81xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert81xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 144 0,4),some (subcubeFast 64 128,4),some (subcubeFast 8 16,4)]
def cert81xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert81xSliceList
lemma cert81xSlice0 : Slice cert81xR cert81xG (subcubeFast 144 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert82xR) (qGoal := cert82xG) (by decide +kernel) cert82xBound
lemma cert81xSlice1 : Slice cert81xR cert81xG (subcubeFast 64 128) 4 := slice_fast_direct (zDead := 0) (qRoots := cert75xR) (qGoal := cert75xG) (by decide +kernel) cert75xBound
lemma cert81xSlice2 : Slice cert81xR cert81xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert81xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert81xR cert81xG p.1 p.2) cert81xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert81xR cert81xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert81xSlice0) (forall_cons (fun _ h => by cases h; exact cert81xSlice1) (forall_cons (fun _ h => by cases h; exact cert81xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert81xEmpty : BT (List (List Nat)) := BT.empty
lemma cert81xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert81xG (6 - 1) xs.toFinset) cert81xEmpty := trivial
def cert81xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert81xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert81xW cert81xR cert81xSlices cert81xBlock6_0Specs
def cert81xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert81xBlock6_0Ok : checkNodesBT cert81xW cert81xG cert81xMask cert81xBlock6_0Pools cert81xAutos cert81xEmpty 6 cert81xBlock6_0 = true := by decide +kernel
lemma cert81xBlock6_0Mem : ∀ ns ∈ cert81xBlock6_0, Impossible cert81xG 6 (nodeValsBT cert81xW ns).toFinset := checkNodesBT_mem (by decide) cert81xPairs cert81xWOk (buildPoolsBT_sound cert81xSlicesOk) cert81xAutosOk cert81xEmptyOk cert81xBlock6_0Ok
def cert81xNodes6 : List NodeSpec := cert81xBlock6_0
def cert81xBucket6 : BT (List (List Nat)) := buildBucketsBT cert81xW cert81xNodes6
lemma cert81xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert81xG 6 xs.toFinset) cert81xBucket6 := buildBucketsBT_of_mem cert81xBlock6_0Mem
lemma cert81xBound : Lower cert81xR cert81xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 4,8,24),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,64,192)]) (by decide +kernel) cert81xBucket6Ok (by decide +kernel)
def cert84xR := varsOf 55
def cert84xG : Nat := 0xeeeeeaeaecece0e0eeeeeaeaecece0e0eeeeeaeaecece0e0eeeeeaeaecece0e0
lemma cert84xBound : Lower cert84xR cert84xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) cert70xBound
def cert85xR := varsOf 103
def cert85xG : Nat := 0xffffffffe0e0e0e0eaeaeaeae0e0e0e0ffffffffe0e0e0e0eaeaeaeae0e0e0e0
lemma cert85xBound : Lower cert85xR cert85xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,32,96)]) (by decide +kernel) cert79xBound
def cert86xR := varsOf 109
def cert86xG : Nat := 0xffffffffaaa0aaa0aaaaaaaaaaa0aaa0ffffffffaaa0aaa0aaaaaaaaaaa0aaa0
lemma cert86xBound : Lower cert86xR cert86xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,1,9)]) (by decide +kernel) cert15xBound
def cert87xR := varsOf 109
def cert87xG : Nat := 0xfffffffffaf0faf0fafafafafaf0faf0fffffffffaf0faf0fafafafafaf0faf0
lemma cert87xBound : Lower cert87xR cert87xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert82xBound
def cert88xR := varsOf 121
def cert88xG : Nat := 0xffffffffff00aa00ffaaaaaaff00aa00ffffffffff00aa00ffaaaaaaff00aa00
lemma cert88xBound : Lower cert88xR cert88xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,32,96)]) (by decide +kernel) cert75xBound
def cert89xR := varsOf 121
def cert89xG : Nat := 0xffffffffffffaa00ffffaaaaffffaa00ffffffffffffaa00ffffaaaaffffaa00
lemma cert89xBound : Lower cert89xR cert89xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert82xBound
def cert90xR := varsOf 94
def cert90xG : Nat := 0xffffffffffffffffffccc0c0ffccc0c0ffffffffffffffffffccc0c0ffccc0c0
lemma cert90xBound : Lower cert90xR cert90xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert73xBound
def cert91xR : List Nat := varsOf 111
def cert91xG : Nat := 0xffffffffeae0eae0eaeaeaeaeae0eae0ffffffffeae0eae0eaeaeaeaeae0eae0
def cert91xPos : List Nat := [5,5,6,6,9,9,11,11,14,14,33,33,35,38,38,69,70,73,73,96,96,98,100,100,104,104]
def cert91xNeg : List Nat := [1,4,2,4,1,8,3,10,10,12,1,32,3,34,36,65,68,65,72,32,64,34,36,68,40,72]
def cert91xMask : Nat := fullMask 26
def cert91xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x69cf3,0x29451),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2173cc,0x2031c4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc1e30f,0xc1420a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x30603f0,0x30403a0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f87c00,0x1686800),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff8000,0x2978000)]
def cert91xSteps : List (Nat × Nat × Nat) := [(2,0,3)]
def cert91xW : BT Decor := buildWiresBT 3 cert91xBase cert91xSteps
def cert91xAutoList : List (List (Nat × Nat)) := [[]]
def cert91xAutos : BT (List (Nat × Nat)) := btOfList 1 cert91xAutoList
lemma cert91xPairs : goodPairs cert91xG cert91xPos cert91xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert91xBaseOk : ∀ x ∈ cert91xBase, faithful cert91xPos cert91xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert91xWOk : btAll (fun x => faithful cert91xPos cert91xNeg x ∧ x.1 < 2^256) cert91xW := buildWiresBT_faithful cert91xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert91xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert91xG = cert91xG) cert91xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert91xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 96 0,4),some (subcubeFast 72 0,4),some (subcubeFast 32 64,4),some (subcubeFast 6 0,4),some (subcubeFast 4 2,4)]
def cert91xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert91xSliceList
lemma cert91xSlice0 : Slice cert91xR cert91xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert69xR) (qGoal := cert69xG) (by decide +kernel) cert69xBound
lemma cert91xSlice1 : Slice cert91xR cert91xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert79xR) (qGoal := cert79xG) (by decide +kernel) cert79xBound
lemma cert91xSlice2 : Slice cert91xR cert91xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert69xR) (qGoal := cert69xG) (by decide +kernel) cert69xBound
lemma cert91xSlice3 : Slice cert91xR cert91xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert82xR) (qGoal := cert82xG) (by decide +kernel) cert82xBound
lemma cert91xSlice4 : Slice cert91xR cert91xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert82xR) (qGoal := cert82xG) (by decide +kernel) cert82xBound
lemma cert91xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert91xR cert91xG p.1 p.2) cert91xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert91xR cert91xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert91xSlice0) (forall_cons (fun _ h => by cases h; exact cert91xSlice1) (forall_cons (fun _ h => by cases h; exact cert91xSlice2) (forall_cons (fun _ h => by cases h; exact cert91xSlice3) (forall_cons (fun _ h => by cases h; exact cert91xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert91xEmpty : BT (List (List Nat)) := BT.empty
lemma cert91xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert91xG (5 - 1) xs.toFinset) cert91xEmpty := trivial
def cert91xBlock5_0Specs : List PoolSpec := []
def cert91xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert91xW cert91xR cert91xSlices cert91xBlock5_0Specs
def cert91xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert91xBlock5_0Ok : checkNodesBT cert91xW cert91xG cert91xMask cert91xBlock5_0Pools cert91xAutos cert91xEmpty 5 cert91xBlock5_0 = true := by decide +kernel
lemma cert91xBlock5_0Mem : ∀ ns ∈ cert91xBlock5_0, Impossible cert91xG 5 (nodeValsBT cert91xW ns).toFinset := checkNodesBT_mem (by decide) cert91xPairs cert91xWOk (buildPoolsBT_sound cert91xSlicesOk) cert91xAutosOk cert91xEmptyOk cert91xBlock5_0Ok
def cert91xNodes5 : List NodeSpec := cert91xBlock5_0
def cert91xBucket5 : BT (List (List Nat)) := buildBucketsBT cert91xW cert91xNodes5
lemma cert91xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert91xG 5 xs.toFinset) cert91xBucket5 := buildBucketsBT_of_mem cert91xBlock5_0Mem
def cert91xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert91xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert91xW cert91xR cert91xSlices cert91xBlock6_0Specs
def cert91xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert91xBlock6_0Ok : checkNodesBT cert91xW cert91xG cert91xMask cert91xBlock6_0Pools cert91xAutos cert91xBucket5 6 cert91xBlock6_0 = true := by decide +kernel
lemma cert91xBlock6_0Mem : ∀ ns ∈ cert91xBlock6_0, Impossible cert91xG 6 (nodeValsBT cert91xW ns).toFinset := checkNodesBT_mem (by decide) cert91xPairs cert91xWOk (buildPoolsBT_sound cert91xSlicesOk) cert91xAutosOk cert91xBucket5Ok cert91xBlock6_0Ok
def cert91xNodes6 : List NodeSpec := cert91xBlock6_0
def cert91xBucket6 : BT (List (List Nat)) := buildBucketsBT cert91xW cert91xNodes6
lemma cert91xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert91xG 6 xs.toFinset) cert91xBucket6 := buildBucketsBT_of_mem cert91xBlock6_0Mem
lemma cert91xBound : Lower cert91xR cert91xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 3,1,9),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert91xBucket6Ok (by decide +kernel)
def cert92xR : List Nat := varsOf 119
def cert92xG : Nat := 0xffffffffecece0e0eeeeeaeaecece0e0ffffffffecece0e0eeeeeaeaecece0e0
def cert92xPos : List Nat := [5,5,6,6,18,19,19,21,21,33,35,35,38,38,49,50,69,69,70,82,96,96,98,100,100,112]
def cert92xNeg : List Nat := [1,4,2,4,2,3,17,17,20,1,3,34,34,36,17,34,65,68,68,66,32,64,34,36,68,48]
def cert92xMask : Nat := fullMask 26
def cert92xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x34fe3,0x146e1),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4cbc7c,0x489c34),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x187318f,0x186210a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x208c1f0,0x20041c0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f0fe00,0x2d0b800),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff0000,0x12f0000)]
def cert92xSteps : List (Nat × Nat × Nat) := []
def cert92xW : BT Decor := buildWiresBT 3 cert92xBase cert92xSteps
def cert92xAutoList : List (List (Nat × Nat)) := [[]]
def cert92xAutos : BT (List (Nat × Nat)) := btOfList 1 cert92xAutoList
lemma cert92xPairs : goodPairs cert92xG cert92xPos cert92xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert92xBaseOk : ∀ x ∈ cert92xBase, faithful cert92xPos cert92xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert92xWOk : btAll (fun x => faithful cert92xPos cert92xNeg x ∧ x.1 < 2^256) cert92xW := buildWiresBT_faithful cert92xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert92xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert92xG = cert92xG) cert92xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert92xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 80 0,4),some (subcubeFast 32 64,4),some (subcubeFast 2 16,4)]
def cert92xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert92xSliceList
lemma cert92xSlice0 : Slice cert92xR cert92xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert79xR) (qGoal := cert79xG) (by decide +kernel) cert79xBound
lemma cert92xSlice1 : Slice cert92xR cert92xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert70xR) (qGoal := cert70xG) (by decide +kernel) cert70xBound
lemma cert92xSlice2 : Slice cert92xR cert92xG (subcubeFast 2 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert92xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert92xR cert92xG p.1 p.2) cert92xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert92xR cert92xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert92xSlice0) (forall_cons (fun _ h => by cases h; exact cert92xSlice1) (forall_cons (fun _ h => by cases h; exact cert92xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert92xEmpty : BT (List (List Nat)) := BT.empty
lemma cert92xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert92xG (6 - 1) xs.toFinset) cert92xEmpty := trivial
def cert92xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert92xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert92xW cert92xR cert92xSlices cert92xBlock6_0Specs
def cert92xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert92xBlock6_0Ok : checkNodesBT cert92xW cert92xG cert92xMask cert92xBlock6_0Pools cert92xAutos cert92xEmpty 6 cert92xBlock6_0 = true := by decide +kernel
lemma cert92xBlock6_0Mem : ∀ ns ∈ cert92xBlock6_0, Impossible cert92xG 6 (nodeValsBT cert92xW ns).toFinset := checkNodesBT_mem (by decide) cert92xPairs cert92xWOk (buildPoolsBT_sound cert92xSlicesOk) cert92xAutosOk cert92xEmptyOk cert92xBlock6_0Ok
def cert92xNodes6 : List NodeSpec := cert92xBlock6_0
def cert92xBucket6 : BT (List (List Nat)) := buildBucketsBT cert92xW cert92xNodes6
lemma cert92xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert92xG 6 xs.toFinset) cert92xBucket6 := buildBucketsBT_of_mem cert92xBlock6_0Mem
lemma cert92xBound : Lower cert92xR cert92xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert92xBucket6Ok (by decide +kernel)
def cert93xR : List Nat := varsOf 123
def cert93xG : Nat := 0xffffffffffccaa00ffeeaaaaffccaa00ffffffffffccaa00ffeeaaaaffccaa00
def cert93xPos : List Nat := [9,9,11,11,18,18,19,19,24,24,33,33,35,49,49,50,50,56,73,73,82,82,96,96,98,104,104,112]
def cert93xNeg : List Nat := [1,8,3,10,2,16,3,17,8,16,1,32,3,17,48,34,48,48,65,72,66,80,32,64,34,40,72,48]
def cert93xMask : Nat := fullMask 28
def cert93xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc7ccf,0x434c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x13190fc,0x110905c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x60e030f,0x608010a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x833e3f0,0x82362a0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xfc3fc00,0xb43c800),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffc0000,0x4bc0000)]
def cert93xSteps : List (Nat × Nat × Nat) := []
def cert93xW : BT Decor := buildWiresBT 3 cert93xBase cert93xSteps
def cert93xAutoList : List (List (Nat × Nat)) := [[]]
def cert93xAutos : BT (List (Nat × Nat)) := btOfList 1 cert93xAutoList
lemma cert93xPairs : goodPairs cert93xG cert93xPos cert93xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert93xBaseOk : ∀ x ∈ cert93xBase, faithful cert93xPos cert93xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert93xWOk : btAll (fun x => faithful cert93xPos cert93xNeg x ∧ x.1 < 2^256) cert93xW := buildWiresBT_faithful cert93xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert93xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert93xG = cert93xG) cert93xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert93xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 66 0,4),some (subcubeFast 32 64,4),some (subcubeFast 16 2,4)]
def cert93xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert93xSliceList
lemma cert93xSlice0 : Slice cert93xR cert93xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert75xR) (qGoal := cert75xG) (by decide +kernel) cert75xBound
lemma cert93xSlice1 : Slice cert93xR cert93xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert71xR) (qGoal := cert71xG) (by decide +kernel) cert71xBound
lemma cert93xSlice2 : Slice cert93xR cert93xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert82xR) (qGoal := cert82xG) (by decide +kernel) cert82xBound
lemma cert93xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert93xR cert93xG p.1 p.2) cert93xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert93xR cert93xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert93xSlice0) (forall_cons (fun _ h => by cases h; exact cert93xSlice1) (forall_cons (fun _ h => by cases h; exact cert93xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert93xEmpty : BT (List (List Nat)) := BT.empty
lemma cert93xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert93xG (6 - 1) xs.toFinset) cert93xEmpty := trivial
def cert93xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert93xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert93xW cert93xR cert93xSlices cert93xBlock6_0Specs
def cert93xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert93xBlock6_0Ok : checkNodesBT cert93xW cert93xG cert93xMask cert93xBlock6_0Pools cert93xAutos cert93xEmpty 6 cert93xBlock6_0 = true := by decide +kernel
lemma cert93xBlock6_0Mem : ∀ ns ∈ cert93xBlock6_0, Impossible cert93xG 6 (nodeValsBT cert93xW ns).toFinset := checkNodesBT_mem (by decide) cert93xPairs cert93xWOk (buildPoolsBT_sound cert93xSlicesOk) cert93xAutosOk cert93xEmptyOk cert93xBlock6_0Ok
def cert93xNodes6 : List NodeSpec := cert93xBlock6_0
def cert93xBucket6 : BT (List (List Nat)) := buildBucketsBT cert93xW cert93xNodes6
lemma cert93xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert93xG 6 xs.toFinset) cert93xBucket6 := buildBucketsBT_of_mem cert93xBlock6_0Mem
lemma cert93xBound : Lower cert93xR cert93xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert93xBucket6Ok (by decide +kernel)
def cert83xR : List Nat := varsOf 127
def cert83xG : Nat := 0xffffffffffeceae0ffeeeaeaffeceae0ffffffffffeceae0ffeeeaeaffeceae0
def cert83xPos : List Nat := [5,5,5,5,5,5,6,6,6,6,6,7,7,9,9,9,9,9,9,11,11,13,14,14,18,18,18,19,19,19,21,21,22,24,24,24,25,26,28,28,33,35,35,37,38,38,41,46,46,49,49,50,50,56,56,60,60,69,69,70,70,73,75,75,78,78,82,83,83,85,85,88,88,92,92,96,96,98,100,100,104,104,112]
def cert83xNeg : List Nat := [0,1,3,4,12,17,2,3,4,10,20,3,4,0,1,3,8,10,17,3,10,12,10,12,2,3,16,2,3,17,17,20,20,8,16,17,17,10,12,20,1,3,34,36,34,36,40,42,44,17,48,34,48,40,48,44,52,65,68,66,68,65,67,74,74,76,66,67,81,81,84,72,80,76,84,32,64,34,36,68,40,72,48]
def cert83xMask : Nat := fullMask 83
def cert83xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x78e6064f10f83ff83f,0x3862020318720cc8a6),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x201fd819b6213fd81fc0,0x200dc80896201b5a8ac4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc6631f81b8c1c0e01fff,0xc642158128c180a01518),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x30783e1e1c0fe00ffe000,0x3028380a1c06200f30210),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x407fc01fe00ffff000000,0x405700156009de4040420),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7f80001ffff0000000000,0x5680001fdfc0000000000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fffffe00000000000000,0x297fffe00000000000000)]
def cert83xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,7,2),(2,7,3),(2,0,1),(1,10,3),(1,10,4),(1,0,2),(1,2,3),(1,13,3),(2,13,3),(2,0,2),(1,17,3),(1,2,4),(1,0,3),(3,2,20),(2,0,3),(1,22,2),(1,1,3),(1,0,4),(3,2,25),(3,3,25),(2,0,4),(1,28,1),(1,28,2),(1,1,2),(3,0,24),(2,24,4),(1,1,4),(3,0,14),(3,0,19),(3,1,19),(1,3,4)]
def cert83xW : BT Decor := buildWiresBT 6 cert83xBase cert83xSteps
def cert83xAutoList : List (List (Nat × Nat)) := [[]]
def cert83xAutos : BT (List (Nat × Nat)) := btOfList 1 cert83xAutoList
lemma cert83xPairs : goodPairs cert83xG cert83xPos cert83xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert83xBaseOk : ∀ x ∈ cert83xBase, faithful cert83xPos cert83xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert83xWOk : btAll (fun x => faithful cert83xPos cert83xNeg x ∧ x.1 < 2^256) cert83xW := buildWiresBT_faithful cert83xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert83xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert83xG = cert83xG) cert83xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert83xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 96 0,7),some (subcubeFast 72 0,5),some (subcubeFast 32 64,7),some (subcubeFast 24 0,5),some (subcubeFast 18 0,5),some (subcubeFast 16 2,5),some (subcubeFast 8 16,5),some (subcubeFast 6 0,5),some (subcubeFast 4 2,5),some (subcubeFast 2 16,5),some (subcubeFast 1 32,5),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7),some (subcubeFast 2 0,7)]
def cert83xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert83xSliceList
lemma cert83xSlice0 : Slice cert83xR cert83xG (subcubeFast 96 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert83xSlice1 : Slice cert83xR cert83xG (subcubeFast 72 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert84xR) (qGoal := cert84xG) (by decide +kernel) cert84xBound
lemma cert83xSlice2 : Slice cert83xR cert83xG (subcubeFast 32 64) 7 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert83xSlice3 : Slice cert83xR cert83xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert85xR) (qGoal := cert85xG) (by decide +kernel) cert85xBound
lemma cert83xSlice4 : Slice cert83xR cert83xG (subcubeFast 18 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert86xR) (qGoal := cert86xG) (by decide +kernel) cert86xBound
lemma cert83xSlice5 : Slice cert83xR cert83xG (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert87xR) (qGoal := cert87xG) (by decide +kernel) cert87xBound
lemma cert83xSlice6 : Slice cert83xR cert83xG (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert28xR) (qGoal := cert28xG) (by decide +kernel) cert28xBound
lemma cert83xSlice7 : Slice cert83xR cert83xG (subcubeFast 6 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert88xR) (qGoal := cert88xG) (by decide +kernel) cert88xBound
lemma cert83xSlice8 : Slice cert83xR cert83xG (subcubeFast 4 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert89xR) (qGoal := cert89xG) (by decide +kernel) cert89xBound
lemma cert83xSlice9 : Slice cert83xR cert83xG (subcubeFast 2 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert30xR) (qGoal := cert30xG) (by decide +kernel) cert30xBound
lemma cert83xSlice10 : Slice cert83xR cert83xG (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert90xR) (qGoal := cert90xG) (by decide +kernel) cert90xBound
lemma cert83xSlice11 : Slice cert83xR cert83xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert91xR) (qGoal := cert91xG) (by decide +kernel) cert91xBound
lemma cert83xSlice12 : Slice cert83xR cert83xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert92xR) (qGoal := cert92xG) (by decide +kernel) cert92xBound
lemma cert83xSlice13 : Slice cert83xR cert83xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert93xR) (qGoal := cert93xG) (by decide +kernel) cert93xBound
lemma cert83xSlice14 : Slice cert83xR cert83xG (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert74xR) (qGoal := cert74xG) (by decide +kernel) cert74xBound
lemma cert83xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert83xR cert83xG p.1 p.2) cert83xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert83xR cert83xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert83xSlice0) (forall_cons (fun _ h => by cases h; exact cert83xSlice1) (forall_cons (fun _ h => by cases h; exact cert83xSlice2) (forall_cons (fun _ h => by cases h; exact cert83xSlice3) (forall_cons (fun _ h => by cases h; exact cert83xSlice4) (forall_cons (fun _ h => by cases h; exact cert83xSlice5) (forall_cons (fun _ h => by cases h; exact cert83xSlice6) (forall_cons (fun _ h => by cases h; exact cert83xSlice7) (forall_cons (fun _ h => by cases h; exact cert83xSlice8) (forall_cons (fun _ h => by cases h; exact cert83xSlice9) (forall_cons (fun _ h => by cases h; exact cert83xSlice10) (forall_cons (fun _ h => by cases h; exact cert83xSlice11) (forall_cons (fun _ h => by cases h; exact cert83xSlice12) (forall_cons (fun _ h => by cases h; exact cert83xSlice13) (forall_cons (fun _ h => by cases h; exact cert83xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert83xEmpty : BT (List (List Nat)) := BT.empty
lemma cert83xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG (7 - 1) xs.toFinset) cert83xEmpty := trivial
def cert83xBlock7_0Specs : List PoolSpec := [(7,[]),(11,[(2,0,3)]),(0,[(1,1,3),(2,24,4)]),(2,[(1,1,3),(2,24,4)])]
def cert83xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert83xW cert83xR cert83xSlices cert83xBlock7_0Specs
def cert83xBlock7_0 : List NodeSpec := [([33,0,1,2,3,5,6],[2,3],[]),([22,0,1,2,24,4,5,6],[0,1],[]),([9,0,1,2,3,4,5,6],[],[])]
lemma cert83xBlock7_0Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_0Pools cert83xAutos cert83xEmpty 7 cert83xBlock7_0 = true := by decide +kernel
lemma cert83xBlock7_0Mem : ∀ ns ∈ cert83xBlock7_0, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock7_0Ok
def cert83xBlock7_1Specs : List PoolSpec := [(3,[]),(14,[(2,0,2)]),(0,[(1,0,4),(3,3,25)]),(2,[(1,0,4),(3,3,25)])]
def cert83xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert83xW cert83xR cert83xSlices cert83xBlock7_1Specs
def cert83xBlock7_1 : List NodeSpec := [([16,0,1,2,3,4,5,6],[],[]),([27,0,1,2,4,5,6],[2,3],[]),([17,0,1,3,4,19,5,6],[0,1],[])]
lemma cert83xBlock7_1Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_1Pools cert83xAutos cert83xEmpty 7 cert83xBlock7_1 = true := by decide +kernel
lemma cert83xBlock7_1Mem : ∀ ns ∈ cert83xBlock7_1, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock7_1Ok
def cert83xBlock7_2Specs : List PoolSpec := [(0,[(1,0,1),(2,7,2)]),(2,[(1,0,1),(2,7,2)])]
def cert83xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_2Specs
def cert83xBlock7_2 : List NodeSpec := [([8,0,1,3,4,5,6],[0,1],[]),([21,0,1,2,3,4,5,6],[],[]),([26,0,1,2,3,4,5,6],[],[])]
lemma cert83xBlock7_2Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_2Pools cert83xAutos cert83xEmpty 7 cert83xBlock7_2 = true := by decide +kernel
lemma cert83xBlock7_2Mem : ∀ ns ∈ cert83xBlock7_2, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock7_2Ok
def cert83xBlock7_3Specs : List PoolSpec := [(7,[]),(2,[(1,2,3),(3,0,14)]),(0,[(1,2,4),(3,1,19)]),(2,[(1,2,4),(3,1,19)])]
def cert83xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert83xW cert83xR cert83xSlices cert83xBlock7_3Specs
def cert83xBlock7_3 : List NodeSpec := [([37,0,2,3,4,5,6],[2,3],[]),([32,0,1,2,3,4,5,6],[0],[]),([35,0,1,2,3,4,5,6],[1],[])]
lemma cert83xBlock7_3Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_3Pools cert83xAutos cert83xEmpty 7 cert83xBlock7_3 = true := by decide +kernel
lemma cert83xBlock7_3Mem : ∀ ns ∈ cert83xBlock7_3, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock7_3Ok
def cert83xBlock7_4Specs : List PoolSpec := [(3,[])]
def cert83xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_4Specs
def cert83xBlock7_4 : List NodeSpec := [([36,0,1,2,3,4,5,6],[0],[]),([0,1,2,30,3,4,5,6],[],[]),([0,1,2,23,3,4,5,6],[],[])]
lemma cert83xBlock7_4Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_4Pools cert83xAutos cert83xEmpty 7 cert83xBlock7_4 = true := by decide +kernel
lemma cert83xBlock7_4Mem : ∀ ns ∈ cert83xBlock7_4, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock7_4Ok
def cert83xBlock7_5Specs : List PoolSpec := []
def cert83xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_5Specs
def cert83xBlock7_5 : List NodeSpec := [([0,1,2,3,18,4,5,6],[],[]),([0,1,2,3,11,4,5,6],[],[]),([0,1,2,3,15,4,5,6],[],[])]
lemma cert83xBlock7_5Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_5Pools cert83xAutos cert83xEmpty 7 cert83xBlock7_5 = true := by decide +kernel
lemma cert83xBlock7_5Mem : ∀ ns ∈ cert83xBlock7_5, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock7_5Ok
def cert83xBlock7_6Specs : List PoolSpec := [(8,[]),(1,[]),(10,[])]
def cert83xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 2 cert83xW cert83xR cert83xSlices cert83xBlock7_6Specs
def cert83xBlock7_6 : List NodeSpec := [([0,1,2,3,12,5,6],[2],[]),([0,1,2,20,14,4,5,6],[0],[]),([0,1,13,3,14,4,5,6],[1],[])]
lemma cert83xBlock7_6Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_6Pools cert83xAutos cert83xEmpty 7 cert83xBlock7_6 = true := by decide +kernel
lemma cert83xBlock7_6Mem : ∀ ns ∈ cert83xBlock7_6, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock7_6Ok
def cert83xBlock7_7Specs : List PoolSpec := [(10,[])]
def cert83xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_7Specs
def cert83xBlock7_7 : List NodeSpec := [([0,29,2,3,4,5,6],[0],[])]
lemma cert83xBlock7_7Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_7Pools cert83xAutos cert83xEmpty 7 cert83xBlock7_7 = true := by decide +kernel
lemma cert83xBlock7_7Mem : ∀ ns ∈ cert83xBlock7_7, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock7_7Ok
def cert83xNodes7 : List NodeSpec := cert83xBlock7_0 ++ cert83xBlock7_1 ++ cert83xBlock7_2 ++ cert83xBlock7_3 ++ cert83xBlock7_4 ++ cert83xBlock7_5 ++ cert83xBlock7_6 ++ cert83xBlock7_7
def cert83xBucket7 : BT (List (List Nat)) := buildBucketsBT cert83xW cert83xNodes7
lemma cert83xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG 7 xs.toFinset) cert83xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert83xBlock7_0Mem cert83xBlock7_1Mem) cert83xBlock7_2Mem) cert83xBlock7_3Mem) cert83xBlock7_4Mem) cert83xBlock7_5Mem) cert83xBlock7_6Mem) cert83xBlock7_7Mem)
def cert83xBlock8_0Specs : List PoolSpec := [(5,[]),(8,[]),(14,[]),(13,[]),(10,[]),(2,[]),(3,[]),(9,[]),(14,[(2,0,2)]),(0,[(2,0,2)]),(6,[]),(7,[]),(12,[]),(11,[(2,0,3)]),(0,[(2,0,3)]),(0,[(2,0,4)])]
def cert83xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert83xW cert83xR cert83xSlices cert83xBlock8_0Specs
def cert83xBlock8_0 : List NodeSpec := [([28,0,1,2,3,4,5,6],[2,4,5,7,10,11,15],[0]),([22,0,1,2,3,4,5,6],[0,4,5,10,11,12,13,14],[0]),([17,0,1,2,3,4,5,6],[1,3,4,5,6,7,8,9],[0])]
lemma cert83xBlock8_0Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_0Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_0 = true := by decide +kernel
lemma cert83xBlock8_0Mem : ∀ ns ∈ cert83xBlock8_0, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_0Ok
def cert83xBlock8_1Specs : List PoolSpec := [(5,[]),(0,[(1,0,1)]),(8,[]),(14,[]),(1,[]),(13,[]),(2,[(1,0,1)]),(10,[]),(0,[(2,0,1)]),(2,[]),(11,[]),(0,[(1,0,2)]),(3,[]),(9,[]),(2,[(1,0,2)])]
def cert83xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert83xW cert83xR cert83xSlices cert83xBlock8_1Specs
def cert83xBlock8_1 : List NodeSpec := [([10,0,1,2,3,4,5,6],[0,2,4,7,8,9,10],[0]),([0,1,7,2,3,4,5,6],[0,1,2,3,4,5,6],[0]),([0,1,2,13,3,4,5,6],[2,5,7,11,12,13,14],[0])]
lemma cert83xBlock8_1Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_1Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_1 = true := by decide +kernel
lemma cert83xBlock8_1Mem : ∀ ns ∈ cert83xBlock8_1, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_1Ok
def cert83xBlock8_2Specs : List PoolSpec := [(5,[]),(8,[]),(14,[]),(10,[]),(11,[]),(0,[(1,0,3)]),(6,[]),(7,[]),(12,[]),(2,[(1,0,3)]),(0,[(1,1,2)]),(2,[(1,1,2)]),(0,[(1,1,3)]),(2,[(1,1,3)])]
def cert83xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert83xW cert83xR cert83xSlices cert83xBlock8_2Specs
def cert83xBlock8_2 : List NodeSpec := [([0,1,2,31,3,4,5,6],[0,7,10,11],[]),([0,1,2,3,20,4,5,6],[0,3,5,6,7,8,9],[0]),([0,1,2,3,24,4,5,6],[0,1,2,3,4,8,12,13],[0])]
lemma cert83xBlock8_2Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_2Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_2 = true := by decide +kernel
lemma cert83xBlock8_2Mem : ∀ ns ∈ cert83xBlock8_2, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_2Ok
def cert83xBlock8_3Specs : List PoolSpec := [(8,[]),(13,[]),(10,[]),(11,[]),(9,[]),(6,[]),(7,[]),(12,[]),(0,[(1,0,4)]),(2,[(1,0,4)]),(4,[]),(0,[(1,1,4)]),(2,[(1,1,4)]),(0,[(1,2,3)]),(2,[(1,2,3)]),(11,[(1,2,3)]),(14,[(1,2,3)])]
def cert83xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert83xW cert83xR cert83xSlices cert83xBlock8_3Specs
def cert83xBlock8_3 : List NodeSpec := [([0,1,2,3,14,4,5,6],[0,1,2,5,7,10,13,14,15,16],[0]),([0,1,2,3,4,25,5,6],[3,4,5,6,7,8,9],[0]),([0,1,2,3,4,34,5,6],[5,10,11,12],[])]
lemma cert83xBlock8_3Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_3Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_3 = true := by decide +kernel
lemma cert83xBlock8_3Mem : ∀ ns ∈ cert83xBlock8_3, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_3Ok
def cert83xBlock8_4Specs : List PoolSpec := [(14,[]),(13,[]),(10,[]),(11,[]),(3,[]),(9,[]),(6,[]),(0,[(1,2,4)]),(2,[(1,2,4)]),(0,[(1,3,4)]),(2,[(1,3,4)])]
def cert83xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert83xW cert83xR cert83xSlices cert83xBlock8_4Specs
def cert83xBlock8_4 : List NodeSpec := [([0,1,2,3,4,19,5,6],[0,1,2,3,5,6,7,8],[0]),([0,1,2,3,4,38,5,6],[4,5,9,10],[])]
lemma cert83xBlock8_4Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_4Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_4 = true := by decide +kernel
lemma cert83xBlock8_4Mem : ∀ ns ∈ cert83xBlock8_4, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_4Ok
def cert83xNodes8 : List NodeSpec := cert83xBlock8_0 ++ cert83xBlock8_1 ++ cert83xBlock8_2 ++ cert83xBlock8_3 ++ cert83xBlock8_4
def cert83xBucket8 : BT (List (List Nat)) := buildBucketsBT cert83xW cert83xNodes8
lemma cert83xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG 8 xs.toFinset) cert83xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert83xBlock8_0Mem cert83xBlock8_1Mem) cert83xBlock8_2Mem) cert83xBlock8_3Mem) cert83xBlock8_4Mem)
def cert83xBlock9_0Specs : List PoolSpec := [(14,[]),(13,[]),(2,[]),(11,[]),(12,[]),(0,[])]
def cert83xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert83xW cert83xR cert83xSlices cert83xBlock9_0Specs
def cert83xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert83xBlock9_0Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock9_0Pools cert83xAutos cert83xBucket8 9 cert83xBlock9_0 = true := by decide +kernel
lemma cert83xBlock9_0Mem : ∀ ns ∈ cert83xBlock9_0, Impossible cert83xG 9 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket8Ok cert83xBlock9_0Ok
def cert83xNodes9 : List NodeSpec := cert83xBlock9_0
def cert83xBucket9 : BT (List (List Nat)) := buildBucketsBT cert83xW cert83xNodes9
lemma cert83xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG 9 xs.toFinset) cert83xBucket9 := buildBucketsBT_of_mem cert83xBlock9_0Mem
lemma cert83xBound : Lower cert83xR cert83xG 10 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert83xBucket9Ok (by decide +kernel)
def cert95xR := varsOf 143
def cert95xG : Nat := 0xeeeceeeceeeceeeceeeceeeceeeceeeceae0eae0eae0eae0eae0eae0eae0eae0
lemma cert95xBound : Lower cert95xR cert95xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,2,130)]) (by decide +kernel) cert69xBound
def cert96xR := varsOf 199
def cert96xG : Nat := 0xffffffffffffffffecececececececece0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
lemma cert96xBound : Lower cert96xR cert96xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,128,192)]) (by decide +kernel) cert80xBound
def cert97xR := varsOf 199
def cert97xG : Nat := 0xffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
lemma cert97xBound : Lower cert97xR cert97xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert77xBound
def cert98xR := varsOf 214
def cert98xG : Nat := 0xffffffffffffffffccccccccccccccccccccc0c0ccccc0c0ccccc0c0ccccc0c0
lemma cert98xBound : Lower cert98xR cert98xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) cert77xBound
def cert99xR := varsOf 214
def cert99xG : Nat := 0xfffffffffffffffffcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
lemma cert99xBound : Lower cert99xR cert99xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert18xBound
def cert100xR := varsOf 93
def cert100xG : Nat := 0xffffffffffffffffffa0aaa0ffa0aaa0ffffffffffffffffffa0aaa0ffa0aaa0
lemma cert100xBound : Lower cert100xR cert100xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert72xBound
def cert101xR := varsOf 214
def cert101xG : Nat := 0xffffffffffffffffffffccccffffccccffffc0c0ffffc0c0ffffc0c0ffffc0c0
lemma cert101xBound : Lower cert101xR cert101xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert77xBound
def cert102xR : List Nat := varsOf 207
def cert102xG : Nat := 0xffffffffffffffffeeeceeeceeeceeeceae0eae0eae0eae0eae0eae0eae0eae0
def cert102xPos : List Nat := [5,5,6,6,9,11,11,14,14,69,69,70,73,130,131,131,133,133,137,138,192,192,193,196,196,200]
def cert102xNeg : List Nat := [1,4,2,4,1,3,10,10,12,65,68,68,65,2,3,129,129,132,129,10,64,128,129,68,132,136]
def cert102xMask : Nat := fullMask 26
def cert102xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x47d673,0x45d231),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x8e9ec,0x860e4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1830f8f,0x1820d0a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x20c11f0,0x20801c0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01e00,0x901e00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000,0x3678000)]
def cert102xSteps : List (Nat × Nat × Nat) := []
def cert102xW : BT Decor := buildWiresBT 3 cert102xBase cert102xSteps
def cert102xAutoList : List (List (Nat × Nat)) := [[]]
def cert102xAutos : BT (List (Nat × Nat)) := btOfList 1 cert102xAutoList
lemma cert102xPairs : goodPairs cert102xG cert102xPos cert102xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert102xBaseOk : ∀ x ∈ cert102xBase, faithful cert102xPos cert102xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert102xWOk : btAll (fun x => faithful cert102xPos cert102xNeg x ∧ x.1 < 2^256) cert102xW := buildWiresBT_faithful cert102xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert102xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert102xG = cert102xG) cert102xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert102xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 64,4),some (subcubeFast 72 0,4),some (subcubeFast 1 8,4)]
def cert102xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert102xSliceList
lemma cert102xSlice0 : Slice cert102xR cert102xG (subcubeFast 128 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert69xR) (qGoal := cert69xG) (by decide +kernel) cert69xBound
lemma cert102xSlice1 : Slice cert102xR cert102xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert80xR) (qGoal := cert80xG) (by decide +kernel) cert80xBound
lemma cert102xSlice2 : Slice cert102xR cert102xG (subcubeFast 1 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert77xR) (qGoal := cert77xG) (by decide +kernel) cert77xBound
lemma cert102xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert102xR cert102xG p.1 p.2) cert102xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert102xR cert102xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert102xSlice0) (forall_cons (fun _ h => by cases h; exact cert102xSlice1) (forall_cons (fun _ h => by cases h; exact cert102xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert102xEmpty : BT (List (List Nat)) := BT.empty
lemma cert102xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert102xG (6 - 1) xs.toFinset) cert102xEmpty := trivial
def cert102xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert102xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert102xW cert102xR cert102xSlices cert102xBlock6_0Specs
def cert102xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert102xBlock6_0Ok : checkNodesBT cert102xW cert102xG cert102xMask cert102xBlock6_0Pools cert102xAutos cert102xEmpty 6 cert102xBlock6_0 = true := by decide +kernel
lemma cert102xBlock6_0Mem : ∀ ns ∈ cert102xBlock6_0, Impossible cert102xG 6 (nodeValsBT cert102xW ns).toFinset := checkNodesBT_mem (by decide) cert102xPairs cert102xWOk (buildPoolsBT_sound cert102xSlicesOk) cert102xAutosOk cert102xEmptyOk cert102xBlock6_0Ok
def cert102xNodes6 : List NodeSpec := cert102xBlock6_0
def cert102xBucket6 : BT (List (List Nat)) := buildBucketsBT cert102xW cert102xNodes6
lemma cert102xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert102xG 6 xs.toFinset) cert102xBucket6 := buildBucketsBT_of_mem cert102xBlock6_0Mem
lemma cert102xBound : Lower cert102xR cert102xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 3,1,9),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert102xBucket6Ok (by decide +kernel)
def cert103xR : List Nat := varsOf 215
def cert103xG : Nat := 0xffffffffffffffffecececececececececece0e0ecece0e0ecece0e0ecece0e0
def cert103xPos : List Nat := [5,5,6,6,18,18,19,19,21,21,69,69,82,82,130,130,131,133,133,192,192,193,196,196,208,208]
def cert103xNeg : List Nat := [1,4,2,4,2,16,3,17,17,20,65,68,66,80,2,128,3,129,132,64,128,129,68,132,80,144]
def cert103xMask : Nat := fullMask 26
def cert103xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x270fc3,0x2305c1),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1f0fc,0x15054),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc60f0f,0xc40a0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x30033f0,0x30023a0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f83c00,0x1483c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2b68000)]
def cert103xSteps : List (Nat × Nat × Nat) := [(2,1,3)]
def cert103xW : BT Decor := buildWiresBT 3 cert103xBase cert103xSteps
def cert103xAutoList : List (List (Nat × Nat)) := [[]]
def cert103xAutos : BT (List (Nat × Nat)) := btOfList 1 cert103xAutoList
lemma cert103xPairs : goodPairs cert103xG cert103xPos cert103xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert103xBaseOk : ∀ x ∈ cert103xBase, faithful cert103xPos cert103xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert103xWOk : btAll (fun x => faithful cert103xPos cert103xNeg x ∧ x.1 < 2^256) cert103xW := buildWiresBT_faithful cert103xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert103xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert103xG = cert103xG) cert103xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert103xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,4),some (subcubeFast 128 64,4),some (subcubeFast 80 0,4),some (subcubeFast 5 0,4),some (subcubeFast 4 1,4)]
def cert103xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert103xSliceList
lemma cert103xSlice0 : Slice cert103xR cert103xG (subcubeFast 192 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert70xR) (qGoal := cert70xG) (by decide +kernel) cert70xBound
lemma cert103xSlice1 : Slice cert103xR cert103xG (subcubeFast 128 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert70xR) (qGoal := cert70xG) (by decide +kernel) cert70xBound
lemma cert103xSlice2 : Slice cert103xR cert103xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert80xR) (qGoal := cert80xG) (by decide +kernel) cert80xBound
lemma cert103xSlice3 : Slice cert103xR cert103xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert103xSlice4 : Slice cert103xR cert103xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert103xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert103xR cert103xG p.1 p.2) cert103xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert103xR cert103xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert103xSlice0) (forall_cons (fun _ h => by cases h; exact cert103xSlice1) (forall_cons (fun _ h => by cases h; exact cert103xSlice2) (forall_cons (fun _ h => by cases h; exact cert103xSlice3) (forall_cons (fun _ h => by cases h; exact cert103xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert103xEmpty : BT (List (List Nat)) := BT.empty
lemma cert103xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert103xG (5 - 1) xs.toFinset) cert103xEmpty := trivial
def cert103xBlock5_0Specs : List PoolSpec := []
def cert103xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert103xW cert103xR cert103xSlices cert103xBlock5_0Specs
def cert103xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert103xBlock5_0Ok : checkNodesBT cert103xW cert103xG cert103xMask cert103xBlock5_0Pools cert103xAutos cert103xEmpty 5 cert103xBlock5_0 = true := by decide +kernel
lemma cert103xBlock5_0Mem : ∀ ns ∈ cert103xBlock5_0, Impossible cert103xG 5 (nodeValsBT cert103xW ns).toFinset := checkNodesBT_mem (by decide) cert103xPairs cert103xWOk (buildPoolsBT_sound cert103xSlicesOk) cert103xAutosOk cert103xEmptyOk cert103xBlock5_0Ok
def cert103xNodes5 : List NodeSpec := cert103xBlock5_0
def cert103xBucket5 : BT (List (List Nat)) := buildBucketsBT cert103xW cert103xNodes5
lemma cert103xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert103xG 5 xs.toFinset) cert103xBucket5 := buildBucketsBT_of_mem cert103xBlock5_0Mem
def cert103xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert103xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert103xW cert103xR cert103xSlices cert103xBlock6_0Specs
def cert103xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert103xBlock6_0Ok : checkNodesBT cert103xW cert103xG cert103xMask cert103xBlock6_0Pools cert103xAutos cert103xBucket5 6 cert103xBlock6_0 = true := by decide +kernel
lemma cert103xBlock6_0Mem : ∀ ns ∈ cert103xBlock6_0, Impossible cert103xG 6 (nodeValsBT cert103xW ns).toFinset := checkNodesBT_mem (by decide) cert103xPairs cert103xWOk (buildPoolsBT_sound cert103xSlicesOk) cert103xAutosOk cert103xBucket5Ok cert103xBlock6_0Ok
def cert103xNodes6 : List NodeSpec := cert103xBlock6_0
def cert103xBucket6 : BT (List (List Nat)) := buildBucketsBT cert103xW cert103xNodes6
lemma cert103xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert103xG 6 xs.toFinset) cert103xBucket6 := buildBucketsBT_of_mem cert103xBlock6_0Mem
lemma cert103xBound : Lower cert103xR cert103xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert103xBucket6Ok (by decide +kernel)
def cert104xR : List Nat := varsOf 219
def cert104xG : Nat := 0xffffffffffffffffffcceeccffcceeccffccaa00ffccaa00ffccaa00ffccaa00
def cert104xPos : List Nat := [9,9,11,11,18,18,19,19,24,24,73,73,82,82,130,131,137,137,138,138,152,192,192,193,200,208,208]
def cert104xNeg : List Nat := [1,8,3,10,2,16,3,17,8,16,65,72,66,80,2,3,129,136,10,136,136,64,128,129,136,80,144]
def cert104xMask : Nat := fullMask 27
def cert104xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x838ccf,0x8184c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xcf0fc,0x4d05c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x11f0f0f,0x11e090a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x61033f0,0x60022a0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e03c00,0x2203c00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x5db0000)]
def cert104xSteps : List (Nat × Nat × Nat) := []
def cert104xW : BT Decor := buildWiresBT 3 cert104xBase cert104xSteps
def cert104xAutoList : List (List (Nat × Nat)) := [[]]
def cert104xAutos : BT (List (Nat × Nat)) := btOfList 1 cert104xAutoList
lemma cert104xPairs : goodPairs cert104xG cert104xPos cert104xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert104xBaseOk : ∀ x ∈ cert104xBase, faithful cert104xPos cert104xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert104xWOk : btAll (fun x => faithful cert104xPos cert104xNeg x ∧ x.1 < 2^256) cert104xW := buildWiresBT_faithful cert104xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert104xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert104xG = cert104xG) cert104xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert104xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 64,4),some (subcubeFast 65 0,4),some (subcubeFast 8 1,4)]
def cert104xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert104xSliceList
lemma cert104xSlice0 : Slice cert104xR cert104xG (subcubeFast 128 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert71xR) (qGoal := cert71xG) (by decide +kernel) cert71xBound
lemma cert104xSlice1 : Slice cert104xR cert104xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert104xSlice2 : Slice cert104xR cert104xG (subcubeFast 8 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert104xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert104xR cert104xG p.1 p.2) cert104xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert104xR cert104xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert104xSlice0) (forall_cons (fun _ h => by cases h; exact cert104xSlice1) (forall_cons (fun _ h => by cases h; exact cert104xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert104xEmpty : BT (List (List Nat)) := BT.empty
lemma cert104xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert104xG (6 - 1) xs.toFinset) cert104xEmpty := trivial
def cert104xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert104xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert104xW cert104xR cert104xSlices cert104xBlock6_0Specs
def cert104xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert104xBlock6_0Ok : checkNodesBT cert104xW cert104xG cert104xMask cert104xBlock6_0Pools cert104xAutos cert104xEmpty 6 cert104xBlock6_0 = true := by decide +kernel
lemma cert104xBlock6_0Mem : ∀ ns ∈ cert104xBlock6_0, Impossible cert104xG 6 (nodeValsBT cert104xW ns).toFinset := checkNodesBT_mem (by decide) cert104xPairs cert104xWOk (buildPoolsBT_sound cert104xSlicesOk) cert104xAutosOk cert104xEmptyOk cert104xBlock6_0Ok
def cert104xNodes6 : List NodeSpec := cert104xBlock6_0
def cert104xBucket6 : BT (List (List Nat)) := buildBucketsBT cert104xW cert104xNodes6
lemma cert104xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert104xG 6 xs.toFinset) cert104xBucket6 := buildBucketsBT_of_mem cert104xBlock6_0Mem
lemma cert104xBound : Lower cert104xR cert104xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert104xBucket6Ok (by decide +kernel)
def cert94xR : List Nat := varsOf 223
def cert94xG : Nat := 0xffffffffffffffffffeceeecffeceeecffeceae0ffeceae0ffeceae0ffeceae0
def cert94xPos : List Nat := [5,5,5,5,5,6,6,6,6,6,6,7,7,9,9,9,9,9,11,11,11,13,14,14,18,18,18,18,19,19,21,21,22,24,24,24,25,26,28,28,69,69,70,70,73,75,75,78,78,82,83,83,85,85,88,92,92,130,131,131,133,133,134,137,137,138,138,146,149,149,152,152,156,156,192,192,193,196,196,200,208,208]
def cert94xNeg : List Nat := [1,3,4,12,17,0,2,3,4,10,20,3,4,1,3,8,10,17,1,3,10,12,10,12,0,2,3,16,3,17,17,20,20,8,10,16,17,10,12,20,65,68,66,68,65,67,74,74,76,66,67,81,81,84,72,76,84,2,3,129,129,132,132,129,136,10,136,144,145,148,136,144,140,148,64,128,129,68,132,136,80,144]
def cert94xMask : Nat := fullMask 82
def cert94xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1031bc3c7310f03ff81f,0x10109c1c3110740e6893),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xe4e0fec213fdc1fe0,0x20606e42416594ac2),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x633071b18fc1c0e01fff,0x632061a10ac180a0150c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x83c781c1f0fe00ffe000,0x814700c1c06600f18208),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x303f801fe00ffff000000,0x302b801380099e8020410),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3fc0001ffff0000000000,0x1240001ffff0000000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fffffe00000000000000,0x2dbfdf800000000000000)]
def cert94xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,7,2),(2,7,4),(3,0,1),(1,10,3),(1,10,4),(1,0,2),(1,0,3),(1,0,4),(2,1,4),(0,3,15),(3,1,15),(3,3,15),(1,1,2),(1,2,4),(1,20,4),(2,20,4),(2,1,2),(1,24,4),(1,2,3),(1,1,3),(3,2,27),(2,27,4),(2,1,3),(1,30,0),(1,30,2),(1,1,4),(3,2,33),(1,16,2),(3,0,26),(3,1,26),(3,1,21),(1,3,4)]
def cert94xW : BT Decor := buildWiresBT 6 cert94xBase cert94xSteps
def cert94xAutoList : List (List (Nat × Nat)) := [[]]
def cert94xAutos : BT (List (Nat × Nat)) := btOfList 1 cert94xAutoList
lemma cert94xPairs : goodPairs cert94xG cert94xPos cert94xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert94xBaseOk : ∀ x ∈ cert94xBase, faithful cert94xPos cert94xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert94xWOk : btAll (fun x => faithful cert94xPos cert94xNeg x ∧ x.1 < 2^256) cert94xW := buildWiresBT_faithful cert94xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert94xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert94xG = cert94xG) cert94xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert94xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,7),some (subcubeFast 128 64,7),some (subcubeFast 80 0,5),some (subcubeFast 24 0,5),some (subcubeFast 16 8,5),some (subcubeFast 9 0,5),some (subcubeFast 8 1,5),some (subcubeFast 5 0,5),some (subcubeFast 4 1,5),some (subcubeFast 2 128,5),some (subcubeFast 1 8,5),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7),some (subcubeFast 1 0,7)]
def cert94xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert94xSliceList
lemma cert94xSlice0 : Slice cert94xR cert94xG (subcubeFast 192 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert94xSlice1 : Slice cert94xR cert94xG (subcubeFast 128 64) 7 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert94xSlice2 : Slice cert94xR cert94xG (subcubeFast 80 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert95xR) (qGoal := cert95xG) (by decide +kernel) cert95xBound
lemma cert94xSlice3 : Slice cert94xR cert94xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert96xR) (qGoal := cert96xG) (by decide +kernel) cert96xBound
lemma cert94xSlice4 : Slice cert94xR cert94xG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert97xR) (qGoal := cert97xG) (by decide +kernel) cert97xBound
lemma cert94xSlice5 : Slice cert94xR cert94xG (subcubeFast 9 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert98xR) (qGoal := cert98xG) (by decide +kernel) cert98xBound
lemma cert94xSlice6 : Slice cert94xR cert94xG (subcubeFast 8 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert99xR) (qGoal := cert99xG) (by decide +kernel) cert99xBound
lemma cert94xSlice7 : Slice cert94xR cert94xG (subcubeFast 5 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert94xSlice8 : Slice cert94xR cert94xG (subcubeFast 4 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert46xR) (qGoal := cert46xG) (by decide +kernel) cert46xBound
lemma cert94xSlice9 : Slice cert94xR cert94xG (subcubeFast 2 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert100xR) (qGoal := cert100xG) (by decide +kernel) cert100xBound
lemma cert94xSlice10 : Slice cert94xR cert94xG (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert101xR) (qGoal := cert101xG) (by decide +kernel) cert101xBound
lemma cert94xSlice11 : Slice cert94xR cert94xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert102xR) (qGoal := cert102xG) (by decide +kernel) cert102xBound
lemma cert94xSlice12 : Slice cert94xR cert94xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert103xR) (qGoal := cert103xG) (by decide +kernel) cert103xBound
lemma cert94xSlice13 : Slice cert94xR cert94xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert104xR) (qGoal := cert104xG) (by decide +kernel) cert104xBound
lemma cert94xSlice14 : Slice cert94xR cert94xG (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert76xR) (qGoal := cert76xG) (by decide +kernel) cert76xBound
lemma cert94xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert94xR cert94xG p.1 p.2) cert94xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert94xR cert94xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert94xSlice0) (forall_cons (fun _ h => by cases h; exact cert94xSlice1) (forall_cons (fun _ h => by cases h; exact cert94xSlice2) (forall_cons (fun _ h => by cases h; exact cert94xSlice3) (forall_cons (fun _ h => by cases h; exact cert94xSlice4) (forall_cons (fun _ h => by cases h; exact cert94xSlice5) (forall_cons (fun _ h => by cases h; exact cert94xSlice6) (forall_cons (fun _ h => by cases h; exact cert94xSlice7) (forall_cons (fun _ h => by cases h; exact cert94xSlice8) (forall_cons (fun _ h => by cases h; exact cert94xSlice9) (forall_cons (fun _ h => by cases h; exact cert94xSlice10) (forall_cons (fun _ h => by cases h; exact cert94xSlice11) (forall_cons (fun _ h => by cases h; exact cert94xSlice12) (forall_cons (fun _ h => by cases h; exact cert94xSlice13) (forall_cons (fun _ h => by cases h; exact cert94xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert94xEmpty : BT (List (List Nat)) := BT.empty
lemma cert94xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG (6 - 1) xs.toFinset) cert94xEmpty := trivial
def cert94xBlock6_0Specs : List PoolSpec := []
def cert94xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock6_0Specs
def cert94xBlock6_0 : List NodeSpec := [([16,0,1,2,17,5,6],[],[])]
lemma cert94xBlock6_0Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock6_0Pools cert94xAutos cert94xEmpty 6 cert94xBlock6_0 = true := by decide +kernel
lemma cert94xBlock6_0Mem : ∀ ns ∈ cert94xBlock6_0, Impossible cert94xG 6 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xEmptyOk cert94xBlock6_0Ok
def cert94xNodes6 : List NodeSpec := cert94xBlock6_0
def cert94xBucket6 : BT (List (List Nat)) := buildBucketsBT cert94xW cert94xNodes6
lemma cert94xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG 6 xs.toFinset) cert94xBucket6 := buildBucketsBT_of_mem cert94xBlock6_0Mem
def cert94xBlock7_0Specs : List PoolSpec := [(5,[])]
def cert94xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock7_0Specs
def cert94xBlock7_0 : List NodeSpec := [([16,0,1,2,3,15,5,6],[0],[0]),([9,0,1,2,3,4,5,6],[],[]),([23,0,1,2,3,4,5,6],[],[])]
lemma cert94xBlock7_0Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock7_0Pools cert94xAutos cert94xBucket6 7 cert94xBlock7_0 = true := by decide +kernel
lemma cert94xBlock7_0Mem : ∀ ns ∈ cert94xBlock7_0, Impossible cert94xG 7 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket6Ok cert94xBlock7_0Ok
def cert94xBlock7_1Specs : List PoolSpec := [(5,[]),(0,[(1,0,4),(3,3,15)]),(1,[(1,0,4),(3,3,15)]),(14,[(2,1,2)]),(0,[(1,1,3),(2,27,4)]),(1,[(1,1,3),(2,27,4)])]
def cert94xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 3 cert94xW cert94xR cert94xSlices cert94xBlock7_1Specs
def cert94xBlock7_1 : List NodeSpec := [([29,0,1,2,3,5,6],[4,5],[]),([19,0,1,2,4,5,6],[1,2],[]),([24,0,1,3,26,4,5,6],[0,3],[])]
lemma cert94xBlock7_1Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock7_1Pools cert94xAutos cert94xBucket6 7 cert94xBlock7_1 = true := by decide +kernel
lemma cert94xBlock7_1Mem : ∀ ns ∈ cert94xBlock7_1, Impossible cert94xG 7 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket6Ok cert94xBlock7_1Ok
def cert94xBlock7_2Specs : List PoolSpec := [(0,[(1,0,1),(2,7,2)]),(1,[(1,0,1),(2,7,2)])]
def cert94xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock7_2Specs
def cert94xBlock7_2 : List NodeSpec := [([8,0,1,3,4,5,6],[0,1],[]),([28,0,1,2,3,4,5,6],[],[]),([34,0,1,2,3,4,5,6],[],[])]
lemma cert94xBlock7_2Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock7_2Pools cert94xAutos cert94xBucket6 7 cert94xBlock7_2 = true := by decide +kernel
lemma cert94xBlock7_2Mem : ∀ ns ∈ cert94xBlock7_2, Impossible cert94xG 7 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket6Ok cert94xBlock7_2Ok
def cert94xBlock7_3Specs : List PoolSpec := [(5,[]),(1,[(1,2,4),(3,1,21)])]
def cert94xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock7_3Specs
def cert94xBlock7_3 : List NodeSpec := [([37,0,1,2,3,4,5,6],[0],[]),([18,0,1,2,3,4,5,6],[0],[]),([38,0,1,2,3,4,5,6],[1],[])]
lemma cert94xBlock7_3Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock7_3Pools cert94xAutos cert94xBucket6 7 cert94xBlock7_3 = true := by decide +kernel
lemma cert94xBlock7_3Mem : ∀ ns ∈ cert94xBlock7_3, Impossible cert94xG 7 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket6Ok cert94xBlock7_3Ok
def cert94xBlock7_4Specs : List PoolSpec := [(0,[(1,2,3),(3,0,26)]),(1,[(1,2,3),(3,0,26)])]
def cert94xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock7_4Specs
def cert94xBlock7_4 : List NodeSpec := [([36,1,2,3,4,5,6],[0,1],[]),([0,1,2,35,3,4,5,6],[],[]),([0,1,2,32,3,4,5,6],[],[])]
lemma cert94xBlock7_4Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock7_4Pools cert94xAutos cert94xBucket6 7 cert94xBlock7_4 = true := by decide +kernel
lemma cert94xBlock7_4Mem : ∀ ns ∈ cert94xBlock7_4, Impossible cert94xG 7 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket6Ok cert94xBlock7_4Ok
def cert94xBlock7_5Specs : List PoolSpec := []
def cert94xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock7_5Specs
def cert94xBlock7_5 : List NodeSpec := [([0,1,2,3,4,25,5,6],[],[]),([0,1,2,3,4,12,5,6],[],[]),([0,1,2,3,4,22,5,6],[],[])]
lemma cert94xBlock7_5Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock7_5Pools cert94xAutos cert94xBucket6 7 cert94xBlock7_5 = true := by decide +kernel
lemma cert94xBlock7_5Mem : ∀ ns ∈ cert94xBlock7_5, Impossible cert94xG 7 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket6Ok cert94xBlock7_5Ok
def cert94xBlock7_6Specs : List PoolSpec := [(2,[]),(9,[]),(7,[])]
def cert94xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 2 cert94xW cert94xR cert94xSlices cert94xBlock7_6Specs
def cert94xBlock7_6 : List NodeSpec := [([0,1,2,3,33,21,5,6],[2],[]),([0,1,2,11,4,5,6],[1],[]),([0,1,20,3,4,21,5,6],[0],[])]
lemma cert94xBlock7_6Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock7_6Pools cert94xAutos cert94xBucket6 7 cert94xBlock7_6 = true := by decide +kernel
lemma cert94xBlock7_6Mem : ∀ ns ∈ cert94xBlock7_6, Impossible cert94xG 7 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket6Ok cert94xBlock7_6Ok
def cert94xBlock7_7Specs : List PoolSpec := [(9,[])]
def cert94xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock7_7Specs
def cert94xBlock7_7 : List NodeSpec := [([31,1,2,3,4,5,6],[0],[])]
lemma cert94xBlock7_7Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock7_7Pools cert94xAutos cert94xBucket6 7 cert94xBlock7_7 = true := by decide +kernel
lemma cert94xBlock7_7Mem : ∀ ns ∈ cert94xBlock7_7, Impossible cert94xG 7 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket6Ok cert94xBlock7_7Ok
def cert94xNodes7 : List NodeSpec := cert94xBlock7_0 ++ cert94xBlock7_1 ++ cert94xBlock7_2 ++ cert94xBlock7_3 ++ cert94xBlock7_4 ++ cert94xBlock7_5 ++ cert94xBlock7_6 ++ cert94xBlock7_7
def cert94xBucket7 : BT (List (List Nat)) := buildBucketsBT cert94xW cert94xNodes7
lemma cert94xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG 7 xs.toFinset) cert94xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert94xBlock7_0Mem cert94xBlock7_1Mem) cert94xBlock7_2Mem) cert94xBlock7_3Mem) cert94xBlock7_4Mem) cert94xBlock7_5Mem) cert94xBlock7_6Mem) cert94xBlock7_7Mem)
def cert94xBlock8_0Specs : List PoolSpec := [(8,[]),(14,[]),(13,[]),(9,[]),(1,[]),(7,[]),(5,[]),(11,[]),(4,[]),(14,[(2,1,2)]),(0,[(2,1,2)]),(10,[]),(0,[(2,1,3)]),(0,[(2,1,4)]),(12,[(2,1,4)])]
def cert94xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert94xW cert94xR cert94xSlices cert94xBlock8_0Specs
def cert94xBlock8_0 : List NodeSpec := [([16,0,1,2,3,4,5,6],[0,3,4,6,7,8,13,14],[0]),([30,0,1,2,3,4,5,6],[1,3,4,5,8,11,12],[0]),([24,0,1,2,3,4,5,6],[0,2,3,4,6,8,9,10],[0])]
lemma cert94xBlock8_0Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock8_0Pools cert94xAutos cert94xBucket7 8 cert94xBlock8_0 = true := by decide +kernel
lemma cert94xBlock8_0Mem : ∀ ns ∈ cert94xBlock8_0, Impossible cert94xG 8 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket7Ok cert94xBlock8_0Ok
def cert94xBlock8_1Specs : List PoolSpec := [(6,[]),(0,[(1,0,1)]),(8,[]),(14,[]),(2,[]),(13,[]),(1,[(1,0,1)]),(9,[]),(0,[(3,0,1)]),(1,[]),(12,[]),(7,[]),(0,[(1,0,2)]),(1,[(1,0,2)])]
def cert94xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert94xW cert94xR cert94xSlices cert94xBlock8_1Specs
def cert94xBlock8_1 : List NodeSpec := [([10,0,1,2,3,4,5,6],[0,2,4,7,8,9,10],[0]),([0,1,7,2,3,4,5,6],[0,1,2,3,4,5,6],[0]),([0,1,2,13,3,4,5,6],[0,11,12,13],[])]
lemma cert94xBlock8_1Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock8_1Pools cert94xAutos cert94xBucket7 8 cert94xBlock8_1 = true := by decide +kernel
lemma cert94xBlock8_1Mem : ∀ ns ∈ cert94xBlock8_1, Impossible cert94xG 8 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket7Ok cert94xBlock8_1Ok
def cert94xBlock8_2Specs : List PoolSpec := [(8,[]),(13,[]),(9,[]),(12,[]),(7,[]),(5,[]),(0,[(1,0,3)]),(1,[(1,0,3)]),(11,[]),(0,[(1,1,2)]),(4,[]),(1,[(1,1,2)]),(0,[(1,1,3)]),(10,[]),(1,[(1,1,3)])]
def cert94xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert94xW cert94xR cert94xSlices cert94xBlock8_2Specs
def cert94xBlock8_2 : List NodeSpec := [([0,1,2,20,3,4,5,6],[0,1,2,5,9,10,11],[0]),([0,1,2,3,14,4,5,6],[0,5,6,7],[]),([0,1,2,3,27,4,5,6],[3,4,8,10,12,13,14],[0])]
lemma cert94xBlock8_2Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock8_2Pools cert94xAutos cert94xBucket7 8 cert94xBlock8_2 = true := by decide +kernel
lemma cert94xBlock8_2Mem : ∀ ns ∈ cert94xBlock8_2, Impossible cert94xG 8 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket7Ok cert94xBlock8_2Ok
def cert94xBlock8_3Specs : List PoolSpec := [(6,[]),(8,[]),(14,[]),(13,[]),(9,[]),(12,[]),(5,[]),(0,[(1,0,4)]),(11,[]),(1,[(1,0,4)]),(4,[]),(10,[]),(0,[(1,1,4)]),(1,[(1,1,4)]),(0,[(1,2,3)]),(1,[(1,2,3)])]
def cert94xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert94xW cert94xR cert94xSlices cert94xBlock8_3Specs
def cert94xBlock8_3 : List NodeSpec := [([0,1,2,3,26,4,5,6],[2,3,4,5,10,11,14,15],[0]),([0,1,2,3,4,15,5,6],[0,1,2,4,5,7,8,9],[0]),([0,1,2,3,4,33,5,6],[1,4,6,8,10,12,13],[0])]
lemma cert94xBlock8_3Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock8_3Pools cert94xAutos cert94xBucket7 8 cert94xBlock8_3 = true := by decide +kernel
lemma cert94xBlock8_3Mem : ∀ ns ∈ cert94xBlock8_3, Impossible cert94xG 8 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket7Ok cert94xBlock8_3Ok
def cert94xBlock8_4Specs : List PoolSpec := [(8,[]),(13,[]),(9,[]),(5,[]),(11,[]),(4,[]),(10,[]),(0,[(1,2,4)]),(1,[(1,2,4)]),(12,[(1,2,4)]),(14,[(1,2,4)]),(3,[]),(0,[(1,3,4)]),(1,[(1,3,4)])]
def cert94xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert94xW cert94xR cert94xSlices cert94xBlock8_4Specs
def cert94xBlock8_4 : List NodeSpec := [([0,1,2,3,4,21,5,6],[0,1,2,3,4,5,7,8,9,10],[0]),([0,1,2,3,4,39,5,6],[6,11,12,13],[])]
lemma cert94xBlock8_4Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock8_4Pools cert94xAutos cert94xBucket7 8 cert94xBlock8_4 = true := by decide +kernel
lemma cert94xBlock8_4Mem : ∀ ns ∈ cert94xBlock8_4, Impossible cert94xG 8 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket7Ok cert94xBlock8_4Ok
def cert94xNodes8 : List NodeSpec := cert94xBlock8_0 ++ cert94xBlock8_1 ++ cert94xBlock8_2 ++ cert94xBlock8_3 ++ cert94xBlock8_4
def cert94xBucket8 : BT (List (List Nat)) := buildBucketsBT cert94xW cert94xNodes8
lemma cert94xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG 8 xs.toFinset) cert94xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert94xBlock8_0Mem cert94xBlock8_1Mem) cert94xBlock8_2Mem) cert94xBlock8_3Mem) cert94xBlock8_4Mem)
def cert94xBlock9_0Specs : List PoolSpec := [(14,[]),(13,[]),(1,[]),(12,[]),(11,[]),(0,[])]
def cert94xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert94xW cert94xR cert94xSlices cert94xBlock9_0Specs
def cert94xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert94xBlock9_0Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock9_0Pools cert94xAutos cert94xBucket8 9 cert94xBlock9_0 = true := by decide +kernel
lemma cert94xBlock9_0Mem : ∀ ns ∈ cert94xBlock9_0, Impossible cert94xG 9 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket8Ok cert94xBlock9_0Ok
def cert94xNodes9 : List NodeSpec := cert94xBlock9_0
def cert94xBucket9 : BT (List (List Nat)) := buildBucketsBT cert94xW cert94xNodes9
lemma cert94xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG 9 xs.toFinset) cert94xBucket9 := buildBucketsBT_of_mem cert94xBlock9_0Mem
lemma cert94xBound : Lower cert94xR cert94xG 10 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert94xBucket9Ok (by decide +kernel)
def cert106xR := varsOf 59
def cert106xG : Nat := 0xffeeaaaaffccaa00ffeeaaaaffccaa00ffeeaaaaffccaa00ffeeaaaaffccaa00
lemma cert106xBound : Lower cert106xR cert106xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) cert71xBound
def cert107xR := varsOf 59
def cert107xG : Nat := 0xffffffffffccaa00ffffffffffccaa00ffffffffffccaa00ffffffffffccaa00
lemma cert107xBound : Lower cert107xR cert107xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert71xBound
def cert108xR := varsOf 155
def cert108xG : Nat := 0xffcceeccffcceeccffcceeccffcceeccffccaa00ffccaa00ffccaa00ffccaa00
lemma cert108xBound : Lower cert108xR cert108xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,2,130)]) (by decide +kernel) cert71xBound
def cert109xR := varsOf 59
def cert109xG : Nat := 0xffeeeeeeffcceeccffeeeeeeffcceeccffeeeeeeffcceeccffeeeeeeffcceecc
lemma cert109xBound : Lower cert109xR cert109xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert75xBound
def cert110xR := varsOf 155
def cert110xG : Nat := 0xffffffffffffffffffffffffffffffffffccaa00ffccaa00ffccaa00ffccaa00
lemma cert110xBound : Lower cert110xR cert110xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert71xBound
def cert111xR := varsOf 227
def cert111xG : Nat := 0xffffffffffffffffeeeeeeeeccccccccffffffff00000000aaaaaaaa00000000
lemma cert111xBound : Lower cert111xR cert111xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,128,130)]) (by decide +kernel) cert11xBound
def cert112xR := varsOf 233
def cert112xG : Nat := 0xffffffffffffffffaaaaaaaaaa00aa00ffffffffaa00aa00aaaaaaaaaa00aa00
lemma cert112xBound : Lower cert112xR cert112xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,64,192)]) (by decide +kernel) cert82xBound
def cert113xR := varsOf 233
def cert113xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffaa00aa00aaaaaaaaaa00aa00
lemma cert113xBound : Lower cert113xR cert113xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert82xBound
def cert114xR := varsOf 227
def cert114xG : Nat := 0xffffffffffffffffeeeeeeeeeeeeeeeeffffffffaaaaaaaaaaaaaaaaaaaaaaaa
lemma cert114xBound : Lower cert114xR cert114xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert12xBound
def cert115xR := varsOf 242
def cert115xG : Nat := 0xffffffffffffffffccccccccccccccccffffffffcccc0000cccc0000cccc0000
lemma cert115xBound : Lower cert115xR cert115xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,64,96)]) (by decide +kernel) cert18xBound
def cert116xR := varsOf 242
def cert116xG : Nat := 0xffffffffffffffffffffffffccccccccffffffffcccc0000ffffffffcccc0000
lemma cert116xBound : Lower cert116xR cert116xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert18xBound
def cert117xR := varsOf 227
def cert117xG : Nat := 0xffffffffffffffffeeeeeeeeccccccccffffffffcccccccceeeeeeeecccccccc
lemma cert117xBound : Lower cert117xR cert117xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert11xBound
def cert118xR := varsOf 121
def cert118xG : Nat := 0xffffffffffffffffffaaaaaaff00aa00ffffffffffffffffffaaaaaaff00aa00
lemma cert118xBound : Lower cert118xR cert118xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert75xBound
def cert119xR := varsOf 242
def cert119xG : Nat := 0xffffffffffffffffffffccccffffccccffffffffffff0000ffff0000ffff0000
lemma cert119xBound : Lower cert119xR cert119xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert12xBound
def cert120xR : List Nat := varsOf 187
def cert120xG : Nat := 0xffeeeeeeffcceeccffeeeeeeffcceeccffeeaaaaffccaa00ffeeaaaaffccaa00
def cert120xPos : List Nat := [9,9,11,11,18,18,19,19,24,24,33,33,35,49,49,50,50,56,130,131,137,137,138,138,152,161,162]
def cert120xNeg : List Nat := [1,8,3,10,2,16,3,17,8,16,1,32,3,17,48,34,48,48,2,3,129,136,10,136,136,129,34]
def cert120xMask : Nat := fullMask 27
def cert120xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2387ccf,0x21834c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4cd90fc,0x44c905c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1f2030f,0x1e0010a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x103e3f0,0x362a0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x603fc00,0x403c800),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x3b00000)]
def cert120xSteps : List (Nat × Nat × Nat) := []
def cert120xW : BT Decor := buildWiresBT 3 cert120xBase cert120xSteps
def cert120xAutoList : List (List (Nat × Nat)) := [[]]
def cert120xAutos : BT (List (Nat × Nat)) := btOfList 1 cert120xAutoList
lemma cert120xPairs : goodPairs cert120xG cert120xPos cert120xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert120xBaseOk : ∀ x ∈ cert120xBase, faithful cert120xPos cert120xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert120xWOk : btAll (fun x => faithful cert120xPos cert120xNeg x ∧ x.1 < 2^256) cert120xW := buildWiresBT_faithful cert120xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert120xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert120xG = cert120xG) cert120xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert120xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 2 128,4),some (subcubeFast 1 32,4)]
def cert120xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert120xSliceList
lemma cert120xSlice0 : Slice cert120xR cert120xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert71xR) (qGoal := cert71xG) (by decide +kernel) cert71xBound
lemma cert120xSlice1 : Slice cert120xR cert120xG (subcubeFast 2 128) 4 := slice_fast_direct (zDead := 0) (qRoots := cert75xR) (qGoal := cert75xG) (by decide +kernel) cert75xBound
lemma cert120xSlice2 : Slice cert120xR cert120xG (subcubeFast 1 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert120xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert120xR cert120xG p.1 p.2) cert120xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert120xR cert120xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert120xSlice0) (forall_cons (fun _ h => by cases h; exact cert120xSlice1) (forall_cons (fun _ h => by cases h; exact cert120xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert120xEmpty : BT (List (List Nat)) := BT.empty
lemma cert120xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert120xG (6 - 1) xs.toFinset) cert120xEmpty := trivial
def cert120xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert120xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert120xW cert120xR cert120xSlices cert120xBlock6_0Specs
def cert120xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert120xBlock6_0Ok : checkNodesBT cert120xW cert120xG cert120xMask cert120xBlock6_0Pools cert120xAutos cert120xEmpty 6 cert120xBlock6_0 = true := by decide +kernel
lemma cert120xBlock6_0Mem : ∀ ns ∈ cert120xBlock6_0, Impossible cert120xG 6 (nodeValsBT cert120xW ns).toFinset := checkNodesBT_mem (by decide) cert120xPairs cert120xWOk (buildPoolsBT_sound cert120xSlicesOk) cert120xAutosOk cert120xEmptyOk cert120xBlock6_0Ok
def cert120xNodes6 : List NodeSpec := cert120xBlock6_0
def cert120xBucket6 : BT (List (List Nat)) := buildBucketsBT cert120xW cert120xNodes6
lemma cert120xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert120xG 6 xs.toFinset) cert120xBucket6 := buildBucketsBT_of_mem cert120xBlock6_0Mem
lemma cert120xBound : Lower cert120xR cert120xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,1,33),(VAR 7,2,130)]) (by decide +kernel) cert120xBucket6Ok (by decide +kernel)
def cert121xR : List Nat := varsOf 235
def cert121xG : Nat := 0xffffffffffffffffeeeeeeeeeecceeccffffffffaa00aa00aaaaaaaaaa00aa00
def cert121xPos : List Nat := [9,9,11,11,33,33,35,73,73,96,96,98,104,104,130,130,131,131,137,137,138,138,161,162,162,192,193]
def cert121xNeg : List Nat := [1,8,3,10,1,32,3,65,72,32,64,34,40,72,2,128,3,129,129,136,10,136,129,34,160,64,129]
def cert121xMask : Nat := fullMask 27
def cert121xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x44f01ff,0x44700d5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1b3c84c,0x91484c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c318f,0x38310a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1c03e70,0x1801a20),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x6003f80,0x2002580),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x56e8000)]
def cert121xSteps : List (Nat × Nat × Nat) := []
def cert121xW : BT Decor := buildWiresBT 3 cert121xBase cert121xSteps
def cert121xAutoList : List (List (Nat × Nat)) := [[]]
def cert121xAutos : BT (List (Nat × Nat)) := btOfList 1 cert121xAutoList
lemma cert121xPairs : goodPairs cert121xG cert121xPos cert121xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert121xBaseOk : ∀ x ∈ cert121xBase, faithful cert121xPos cert121xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert121xWOk : btAll (fun x => faithful cert121xPos cert121xNeg x ∧ x.1 < 2^256) cert121xW := buildWiresBT_faithful cert121xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert121xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert121xG = cert121xG) cert121xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert121xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,4),some (subcubeFast 10 0,4),some (subcubeFast 1 8,4)]
def cert121xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert121xSliceList
lemma cert121xSlice0 : Slice cert121xR cert121xG (subcubeFast 128 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert82xR) (qGoal := cert82xG) (by decide +kernel) cert82xBound
lemma cert121xSlice1 : Slice cert121xR cert121xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert121xSlice2 : Slice cert121xR cert121xG (subcubeFast 1 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert12xR) (qGoal := cert12xG) (by decide +kernel) cert12xBound
lemma cert121xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert121xR cert121xG p.1 p.2) cert121xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert121xR cert121xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert121xSlice0) (forall_cons (fun _ h => by cases h; exact cert121xSlice1) (forall_cons (fun _ h => by cases h; exact cert121xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert121xEmpty : BT (List (List Nat)) := BT.empty
lemma cert121xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert121xG (6 - 1) xs.toFinset) cert121xEmpty := trivial
def cert121xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert121xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert121xW cert121xR cert121xSlices cert121xBlock6_0Specs
def cert121xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert121xBlock6_0Ok : checkNodesBT cert121xW cert121xG cert121xMask cert121xBlock6_0Pools cert121xAutos cert121xEmpty 6 cert121xBlock6_0 = true := by decide +kernel
lemma cert121xBlock6_0Mem : ∀ ns ∈ cert121xBlock6_0, Impossible cert121xG 6 (nodeValsBT cert121xW ns).toFinset := checkNodesBT_mem (by decide) cert121xPairs cert121xWOk (buildPoolsBT_sound cert121xSlicesOk) cert121xAutosOk cert121xEmptyOk cert121xBlock6_0Ok
def cert121xNodes6 : List NodeSpec := cert121xBlock6_0
def cert121xBucket6 : BT (List (List Nat)) := buildBucketsBT cert121xW cert121xNodes6
lemma cert121xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert121xG 6 xs.toFinset) cert121xBucket6 := buildBucketsBT_of_mem cert121xBlock6_0Mem
lemma cert121xBound : Lower cert121xR cert121xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,128,130),(VAR 3,1,9),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert121xBucket6Ok (by decide +kernel)
def cert122xR : List Nat := varsOf 243
def cert122xG : Nat := 0xffffffffffffffffeeeeeeeeccccccccffffffffcccc0000eeeeaaaacccc0000
def cert122xPos : List Nat := [18,18,19,19,33,33,35,35,49,49,50,50,82,82,96,96,98,112,130,130,131,161,161,162,192,193,208]
def cert122xNeg : List Nat := [2,16,3,17,1,32,3,34,17,48,34,48,66,80,32,64,34,48,2,128,3,129,160,34,64,129,80]
def cert122xMask : Nat := fullMask 27
def cert122xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x27003fc,0x230015c),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x9d3ccf,0x9514c5),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4023f0f,0x4022b0a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xe3cff0,0xc34ea0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x703f000,0x500b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x2680000)]
def cert122xSteps : List (Nat × Nat × Nat) := []
def cert122xW : BT Decor := buildWiresBT 3 cert122xBase cert122xSteps
def cert122xAutoList : List (List (Nat × Nat)) := [[]]
def cert122xAutos : BT (List (Nat × Nat)) := btOfList 1 cert122xAutoList
lemma cert122xPairs : goodPairs cert122xG cert122xPos cert122xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert122xBaseOk : ∀ x ∈ cert122xBase, faithful cert122xPos cert122xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert122xWOk : btAll (fun x => faithful cert122xPos cert122xNeg x ∧ x.1 < 2^256) cert122xW := buildWiresBT_faithful cert122xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert122xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert122xG = cert122xG) cert122xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert122xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 1,4),some (subcubeFast 17 0,4),some (subcubeFast 2 16,4)]
def cert122xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert122xSliceList
lemma cert122xSlice0 : Slice cert122xR cert122xG (subcubeFast 32 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert122xSlice1 : Slice cert122xR cert122xG (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert12xR) (qGoal := cert12xG) (by decide +kernel) cert12xBound
lemma cert122xSlice2 : Slice cert122xR cert122xG (subcubeFast 2 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert122xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert122xR cert122xG p.1 p.2) cert122xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert122xR cert122xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert122xSlice0) (forall_cons (fun _ h => by cases h; exact cert122xSlice1) (forall_cons (fun _ h => by cases h; exact cert122xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert122xEmpty : BT (List (List Nat)) := BT.empty
lemma cert122xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert122xG (6 - 1) xs.toFinset) cert122xEmpty := trivial
def cert122xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert122xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert122xW cert122xR cert122xSlices cert122xBlock6_0Specs
def cert122xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert122xBlock6_0Ok : checkNodesBT cert122xW cert122xG cert122xMask cert122xBlock6_0Pools cert122xAutos cert122xEmpty 6 cert122xBlock6_0 = true := by decide +kernel
lemma cert122xBlock6_0Mem : ∀ ns ∈ cert122xBlock6_0, Impossible cert122xG 6 (nodeValsBT cert122xW ns).toFinset := checkNodesBT_mem (by decide) cert122xPairs cert122xWOk (buildPoolsBT_sound cert122xSlicesOk) cert122xAutosOk cert122xEmptyOk cert122xBlock6_0Ok
def cert122xNodes6 : List NodeSpec := cert122xBlock6_0
def cert122xBucket6 : BT (List (List Nat)) := buildBucketsBT cert122xW cert122xNodes6
lemma cert122xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert122xG 6 xs.toFinset) cert122xBucket6 := buildBucketsBT_of_mem cert122xBlock6_0Mem
lemma cert122xBound : Lower cert122xR cert122xG 7 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 1,16,18),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert122xBucket6Ok (by decide +kernel)
def cert105xR : List Nat := varsOf 251
def cert105xG : Nat := 0xffffffffffffffffffeeeeeeffcceeccffffffffffccaa00ffeeaaaaffccaa00
def cert105xPos : List Nat := [9,9,9,9,9,9,9,9,9,11,11,18,18,18,18,18,18,19,19,24,24,24,24,24,24,25,26,33,33,33,33,33,35,35,41,49,49,50,50,56,56,73,73,75,75,82,82,83,83,88,88,96,96,97,98,98,104,104,106,106,112,112,130,130,130,131,131,137,137,138,138,146,152,152,161,162,170,170,177,177,184,184,192,192,193,193,194,200,200,208,209,209,224]
def cert105xNeg : List Nat := [1,3,8,10,17,40,65,72,129,3,10,2,3,16,66,80,144,3,17,8,10,16,17,48,136,17,10,1,3,17,65,129,3,34,40,17,48,34,48,40,48,65,72,67,74,66,80,67,81,72,80,32,64,65,34,66,40,72,42,74,48,80,2,3,66,3,129,129,136,10,136,144,136,144,129,34,42,168,145,176,168,176,64,128,65,129,66,72,136,80,81,145,160]
def cert105xMask : Nat := fullMask 93
def cert105xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc30c41e00219e1ffa0607ff,0xc30440e80218a09fa461353),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4038e7ccc1f8630407fe00,0x401823ccc0b82314125e0a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x18333780f061f8407f807ff,0x18131700f021484051804ac),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xe03c3803007e1f807fff800,0xe02c2803005415822e5a010),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1003fc003ff801fff8000000,0x1003b800154801f600800020),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1ffc00003ffffe0000000000,0x6d400012ab7fe004000c0c0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1fffffffc000000000000000,0x192be7dc0000000081010100)]
def cert105xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,2,9),(1,0,4),(1,0,5),(3,4,12),(1,0,6),(1,1,2),(2,15,3),(1,1,3),(1,1,4),(1,1,5),(2,19,6),(1,1,6),(1,2,3),(1,2,4),(3,0,23),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(3,1,29),(1,4,5),(1,4,6),(3,5,32),(1,5,6)]
def cert105xW : BT Decor := buildWiresBT 6 cert105xBase cert105xSteps
def cert105xAutoList : List (List (Nat × Nat)) := [[]]
def cert105xAutos : BT (List (Nat × Nat)) := btOfList 1 cert105xAutoList
lemma cert105xPairs : goodPairs cert105xG cert105xPos cert105xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert105xBaseOk : ∀ x ∈ cert105xBase, faithful cert105xPos cert105xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert105xWOk : btAll (fun x => faithful cert105xPos cert105xNeg x ∧ x.1 < 2^256) cert105xW := buildWiresBT_faithful cert105xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert105xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert105xG = cert105xG) cert105xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert105xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,5),some (subcubeFast 130 0,5),some (subcubeFast 128 2,5),some (subcubeFast 128 64,5),some (subcubeFast 96 0,5),some (subcubeFast 64 32,5),some (subcubeFast 64 128,5),some (subcubeFast 33 0,5),some (subcubeFast 32 1,5),some (subcubeFast 32 64,5),some (subcubeFast 24 0,5),some (subcubeFast 18 0,5),some (subcubeFast 16 2,5),some (subcubeFast 16 8,5),some (subcubeFast 9 0,5),some (subcubeFast 8 1,5),some (subcubeFast 8 16,5),some (subcubeFast 2 16,5),some (subcubeFast 2 128,5),some (subcubeFast 1 8,5),some (subcubeFast 1 32,5),some (subcubeFast 128 0,7),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7),some (subcubeFast 2 0,7),some (subcubeFast 1 0,7)]
def cert105xSlices : BT (Option (Nat × Nat)) := btOfList 5 cert105xSliceList
lemma cert105xSlice0 : Slice cert105xR cert105xG (subcubeFast 192 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert106xR) (qGoal := cert106xG) (by decide +kernel) cert106xBound
lemma cert105xSlice1 : Slice cert105xR cert105xG (subcubeFast 130 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert88xR) (qGoal := cert88xG) (by decide +kernel) cert88xBound
lemma cert105xSlice2 : Slice cert105xR cert105xG (subcubeFast 128 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert89xR) (qGoal := cert89xG) (by decide +kernel) cert89xBound
lemma cert105xSlice3 : Slice cert105xR cert105xG (subcubeFast 128 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert107xR) (qGoal := cert107xG) (by decide +kernel) cert107xBound
lemma cert105xSlice4 : Slice cert105xR cert105xG (subcubeFast 96 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert108xR) (qGoal := cert108xG) (by decide +kernel) cert108xBound
lemma cert105xSlice5 : Slice cert105xR cert105xG (subcubeFast 64 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert61xR) (qGoal := cert61xG) (by decide +kernel) cert61xBound
lemma cert105xSlice6 : Slice cert105xR cert105xG (subcubeFast 64 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert109xR) (qGoal := cert109xG) (by decide +kernel) cert109xBound
lemma cert105xSlice7 : Slice cert105xR cert105xG (subcubeFast 33 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert105xSlice8 : Slice cert105xR cert105xG (subcubeFast 32 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert46xR) (qGoal := cert46xG) (by decide +kernel) cert46xBound
lemma cert105xSlice9 : Slice cert105xR cert105xG (subcubeFast 32 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert110xR) (qGoal := cert110xG) (by decide +kernel) cert110xBound
lemma cert105xSlice10 : Slice cert105xR cert105xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert111xR) (qGoal := cert111xG) (by decide +kernel) cert111xBound
lemma cert105xSlice11 : Slice cert105xR cert105xG (subcubeFast 18 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert112xR) (qGoal := cert112xG) (by decide +kernel) cert112xBound
lemma cert105xSlice12 : Slice cert105xR cert105xG (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert113xR) (qGoal := cert113xG) (by decide +kernel) cert113xBound
lemma cert105xSlice13 : Slice cert105xR cert105xG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert114xR) (qGoal := cert114xG) (by decide +kernel) cert114xBound
lemma cert105xSlice14 : Slice cert105xR cert105xG (subcubeFast 9 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert115xR) (qGoal := cert115xG) (by decide +kernel) cert115xBound
lemma cert105xSlice15 : Slice cert105xR cert105xG (subcubeFast 8 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert116xR) (qGoal := cert116xG) (by decide +kernel) cert116xBound
lemma cert105xSlice16 : Slice cert105xR cert105xG (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert117xR) (qGoal := cert117xG) (by decide +kernel) cert117xBound
lemma cert105xSlice17 : Slice cert105xR cert105xG (subcubeFast 2 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert64xR) (qGoal := cert64xG) (by decide +kernel) cert64xBound
lemma cert105xSlice18 : Slice cert105xR cert105xG (subcubeFast 2 128) 5 := slice_fast_direct (zDead := 0) (qRoots := cert118xR) (qGoal := cert118xG) (by decide +kernel) cert118xBound
lemma cert105xSlice19 : Slice cert105xR cert105xG (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert119xR) (qGoal := cert119xG) (by decide +kernel) cert119xBound
lemma cert105xSlice20 : Slice cert105xR cert105xG (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert105xSlice21 : Slice cert105xR cert105xG (subcubeFast 128 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert93xR) (qGoal := cert93xG) (by decide +kernel) cert93xBound
lemma cert105xSlice22 : Slice cert105xR cert105xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert120xR) (qGoal := cert120xG) (by decide +kernel) cert120xBound
lemma cert105xSlice23 : Slice cert105xR cert105xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert104xR) (qGoal := cert104xG) (by decide +kernel) cert104xBound
lemma cert105xSlice24 : Slice cert105xR cert105xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert121xR) (qGoal := cert121xG) (by decide +kernel) cert121xBound
lemma cert105xSlice25 : Slice cert105xR cert105xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert122xR) (qGoal := cert122xG) (by decide +kernel) cert122xBound
lemma cert105xSlice26 : Slice cert105xR cert105xG (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert81xR) (qGoal := cert81xG) (by decide +kernel) cert81xBound
lemma cert105xSlice27 : Slice cert105xR cert105xG (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert20xR) (qGoal := cert20xG) (by decide +kernel) cert20xBound
lemma cert105xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert105xR cert105xG p.1 p.2) cert105xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert105xR cert105xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert105xSlice0) (forall_cons (fun _ h => by cases h; exact cert105xSlice1) (forall_cons (fun _ h => by cases h; exact cert105xSlice2) (forall_cons (fun _ h => by cases h; exact cert105xSlice3) (forall_cons (fun _ h => by cases h; exact cert105xSlice4) (forall_cons (fun _ h => by cases h; exact cert105xSlice5) (forall_cons (fun _ h => by cases h; exact cert105xSlice6) (forall_cons (fun _ h => by cases h; exact cert105xSlice7) (forall_cons (fun _ h => by cases h; exact cert105xSlice8) (forall_cons (fun _ h => by cases h; exact cert105xSlice9) (forall_cons (fun _ h => by cases h; exact cert105xSlice10) (forall_cons (fun _ h => by cases h; exact cert105xSlice11) (forall_cons (fun _ h => by cases h; exact cert105xSlice12) (forall_cons (fun _ h => by cases h; exact cert105xSlice13) (forall_cons (fun _ h => by cases h; exact cert105xSlice14) (forall_cons (fun _ h => by cases h; exact cert105xSlice15) (forall_cons (fun _ h => by cases h; exact cert105xSlice16) (forall_cons (fun _ h => by cases h; exact cert105xSlice17) (forall_cons (fun _ h => by cases h; exact cert105xSlice18) (forall_cons (fun _ h => by cases h; exact cert105xSlice19) (forall_cons (fun _ h => by cases h; exact cert105xSlice20) (forall_cons (fun _ h => by cases h; exact cert105xSlice21) (forall_cons (fun _ h => by cases h; exact cert105xSlice22) (forall_cons (fun _ h => by cases h; exact cert105xSlice23) (forall_cons (fun _ h => by cases h; exact cert105xSlice24) (forall_cons (fun _ h => by cases h; exact cert105xSlice25) (forall_cons (fun _ h => by cases h; exact cert105xSlice26) (forall_cons (fun _ h => by cases h; exact cert105xSlice27) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))
def cert105xEmpty : BT (List (List Nat)) := BT.empty
lemma cert105xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert105xG (7 - 1) xs.toFinset) cert105xEmpty := trivial
def cert105xBlock7_0Specs : List PoolSpec := []
def cert105xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert105xW cert105xR cert105xSlices cert105xBlock7_0Specs
def cert105xBlock7_0 : List NodeSpec := [([20,0,1,2,3,4,5],[],[]),([33,0,1,2,3,4,6],[],[]),([13,0,1,2,3,5,6],[],[])]
lemma cert105xBlock7_0Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock7_0Pools cert105xAutos cert105xEmpty 7 cert105xBlock7_0 = true := by decide +kernel
lemma cert105xBlock7_0Mem : ∀ ns ∈ cert105xBlock7_0, Impossible cert105xG 7 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xEmptyOk cert105xBlock7_0Ok
def cert105xBlock7_1Specs : List PoolSpec := []
def cert105xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert105xW cert105xR cert105xSlices cert105xBlock7_1Specs
def cert105xBlock7_1 : List NodeSpec := [([16,0,1,2,4,5,6],[],[]),([10,0,1,3,4,5,6],[],[]),([30,0,2,3,4,5,6],[],[])]
lemma cert105xBlock7_1Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock7_1Pools cert105xAutos cert105xEmpty 7 cert105xBlock7_1 = true := by decide +kernel
lemma cert105xBlock7_1Mem : ∀ ns ∈ cert105xBlock7_1, Impossible cert105xG 7 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xEmptyOk cert105xBlock7_1Ok
def cert105xBlock7_2Specs : List PoolSpec := []
def cert105xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert105xW cert105xR cert105xSlices cert105xBlock7_2Specs
def cert105xBlock7_2 : List NodeSpec := [([24,1,2,3,4,5,6],[],[])]
lemma cert105xBlock7_2Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock7_2Pools cert105xAutos cert105xEmpty 7 cert105xBlock7_2 = true := by decide +kernel
lemma cert105xBlock7_2Mem : ∀ ns ∈ cert105xBlock7_2, Impossible cert105xG 7 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xEmptyOk cert105xBlock7_2Ok
def cert105xNodes7 : List NodeSpec := cert105xBlock7_0 ++ cert105xBlock7_1 ++ cert105xBlock7_2
def cert105xBucket7 : BT (List (List Nat)) := buildBucketsBT cert105xW cert105xNodes7
lemma cert105xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert105xG 7 xs.toFinset) cert105xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append cert105xBlock7_0Mem cert105xBlock7_1Mem) cert105xBlock7_2Mem)
def cert105xBlock8_0Specs : List PoolSpec := [(2,[]),(8,[]),(12,[]),(15,[]),(0,[]),(3,[]),(14,[]),(24,[]),(25,[]),(13,[]),(19,[]),(4,[]),(5,[]),(26,[])]
def cert105xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert105xW cert105xR cert105xSlices cert105xBlock8_0Specs
def cert105xBlock8_0 : List NodeSpec := [([0,1,7,2,3,4,5,6],[0,1,2,3,4,5],[]),([0,1,2,8,3,4,5,6],[1,6],[]),([0,1,2,15,3,4,5,6],[0,5,7,8,9,10,11,12,13],[0])]
lemma cert105xBlock8_0Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock8_0Pools cert105xAutos cert105xBucket7 8 cert105xBlock8_0 = true := by decide +kernel
lemma cert105xBlock8_0Mem : ∀ ns ∈ cert105xBlock8_0, Impossible cert105xG 8 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xBucket7Ok cert105xBlock8_0Ok
def cert105xBlock8_1Specs : List PoolSpec := [(2,[]),(8,[]),(0,[]),(3,[]),(16,[]),(17,[]),(6,[]),(24,[]),(25,[]),(27,[]),(11,[]),(10,[])]
def cert105xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert105xW cert105xR cert105xSlices cert105xBlock8_1Specs
def cert105xBlock8_1 : List NodeSpec := [([0,1,2,3,9,4,5,6],[1,2,3,4,5,6,7,8,9],[0]),([0,1,2,3,17,4,5,6],[0,10],[]),([0,1,2,3,22,4,5,6],[5,11],[])]
lemma cert105xBlock8_1Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock8_1Pools cert105xAutos cert105xBucket7 8 cert105xBlock8_1 = true := by decide +kernel
lemma cert105xBlock8_1Mem : ∀ ns ∈ cert105xBlock8_1, Impossible cert105xG 8 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xBucket7Ok cert105xBlock8_1Ok
def cert105xBlock8_2Specs : List PoolSpec := [(2,[]),(12,[]),(15,[]),(14,[]),(6,[]),(25,[]),(27,[]),(7,[]),(23,[]),(13,[]),(19,[]),(5,[]),(20,[]),(1,[])]
def cert105xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert105xW cert105xR cert105xSlices cert105xBlock8_2Specs
def cert105xBlock8_2 : List NodeSpec := [([0,1,2,3,4,11,5,6],[2,7],[]),([0,1,2,3,4,18,5,6],[0,1,3,9,11,12],[]),([0,1,2,3,4,23,5,6],[0,4,5,6,8,9,10,11,13],[0])]
lemma cert105xBlock8_2Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock8_2Pools cert105xAutos cert105xBucket7 8 cert105xBlock8_2 = true := by decide +kernel
lemma cert105xBlock8_2Mem : ∀ ns ∈ cert105xBlock8_2, Impossible cert105xG 8 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xBucket7Ok cert105xBlock8_2Ok
def cert105xBlock8_3Specs : List PoolSpec := [(2,[]),(8,[]),(12,[]),(15,[]),(0,[]),(3,[]),(14,[]),(16,[]),(17,[]),(6,[]),(27,[]),(22,[]),(23,[]),(13,[]),(5,[]),(26,[]),(20,[]),(9,[]),(21,[])]
def cert105xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert105xW cert105xR cert105xSlices cert105xBlock8_3Specs
def cert105xBlock8_3 : List NodeSpec := [([0,1,2,3,4,27,5,6],[4,7,8,9,14,16],[]),([0,1,2,3,4,5,12,6],[1,2,3,5,8,10,11,12],[0]),([0,1,2,3,4,5,19,6],[0,1,2,6,11,13,15,17,18],[0])]
lemma cert105xBlock8_3Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock8_3Pools cert105xAutos cert105xBucket7 8 cert105xBlock8_3 = true := by decide +kernel
lemma cert105xBlock8_3Mem : ∀ ns ∈ cert105xBlock8_3, Impossible cert105xG 8 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xBucket7Ok cert105xBlock8_3Ok
def cert105xBlock8_4Specs : List PoolSpec := [(2,[]),(8,[]),(3,[]),(16,[]),(17,[]),(7,[]),(13,[]),(19,[]),(4,[]),(9,[]),(1,[])]
def cert105xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert105xW cert105xR cert105xSlices cert105xBlock8_4Specs
def cert105xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,25,6],[0,2,6,7,9,10],[]),([0,1,2,3,4,5,28,6],[1,2,3,4,5,9],[]),([0,1,2,3,4,5,31,6],[2,8],[])]
lemma cert105xBlock8_4Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock8_4Pools cert105xAutos cert105xBucket7 8 cert105xBlock8_4 = true := by decide +kernel
lemma cert105xBlock8_4Mem : ∀ ns ∈ cert105xBlock8_4, Impossible cert105xG 8 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xBucket7Ok cert105xBlock8_4Ok
def cert105xBlock8_5Specs : List PoolSpec := [(8,[]),(12,[]),(15,[]),(16,[]),(6,[]),(18,[]),(13,[]),(19,[]),(4,[]),(5,[]),(1,[])]
def cert105xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert105xW cert105xR cert105xSlices cert105xBlock8_5Specs
def cert105xBlock8_5 : List NodeSpec := [([0,1,2,3,4,5,6,14],[0,1,2,3,4,5],[]),([0,1,2,3,4,5,6,21],[4,10],[]),([0,1,2,3,4,5,6,26],[4,5,6,7,8,9],[])]
lemma cert105xBlock8_5Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock8_5Pools cert105xAutos cert105xBucket7 8 cert105xBlock8_5 = true := by decide +kernel
lemma cert105xBlock8_5Mem : ∀ ns ∈ cert105xBlock8_5, Impossible cert105xG 8 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xBucket7Ok cert105xBlock8_5Ok
def cert105xBlock8_6Specs : List PoolSpec := [(8,[]),(0,[]),(16,[]),(17,[]),(6,[]),(24,[]),(7,[]),(22,[]),(23,[]),(18,[]),(13,[]),(5,[]),(26,[]),(20,[]),(9,[]),(21,[]),(10,[])]
def cert105xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 5 cert105xW cert105xR cert105xSlices cert105xBlock8_6Specs
def cert105xBlock8_6 : List NodeSpec := [([0,1,2,3,4,5,6,29],[0,2,3,4,5,6,11,12,15],[0]),([0,1,2,3,4,5,6,32],[2,7,8,9,10,11,13,15,16],[0]),([0,1,2,3,4,5,6,34],[1,14],[])]
lemma cert105xBlock8_6Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock8_6Pools cert105xAutos cert105xBucket7 8 cert105xBlock8_6 = true := by decide +kernel
lemma cert105xBlock8_6Mem : ∀ ns ∈ cert105xBlock8_6, Impossible cert105xG 8 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xBucket7Ok cert105xBlock8_6Ok
def cert105xNodes8 : List NodeSpec := cert105xBlock8_0 ++ cert105xBlock8_1 ++ cert105xBlock8_2 ++ cert105xBlock8_3 ++ cert105xBlock8_4 ++ cert105xBlock8_5 ++ cert105xBlock8_6
def cert105xBucket8 : BT (List (List Nat)) := buildBucketsBT cert105xW cert105xNodes8
lemma cert105xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert105xG 8 xs.toFinset) cert105xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert105xBlock8_0Mem cert105xBlock8_1Mem) cert105xBlock8_2Mem) cert105xBlock8_3Mem) cert105xBlock8_4Mem) cert105xBlock8_5Mem) cert105xBlock8_6Mem)
def cert105xBlock9_0Specs : List PoolSpec := [(24,[]),(25,[]),(27,[]),(22,[]),(23,[]),(26,[]),(21,[])]
def cert105xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert105xW cert105xR cert105xSlices cert105xBlock9_0Specs
def cert105xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[0])]
lemma cert105xBlock9_0Ok : checkNodesBT cert105xW cert105xG cert105xMask cert105xBlock9_0Pools cert105xAutos cert105xBucket8 9 cert105xBlock9_0 = true := by decide +kernel
lemma cert105xBlock9_0Mem : ∀ ns ∈ cert105xBlock9_0, Impossible cert105xG 9 (nodeValsBT cert105xW ns).toFinset := checkNodesBT_mem (by decide) cert105xPairs cert105xWOk (buildPoolsBT_sound cert105xSlicesOk) cert105xAutosOk cert105xBucket8Ok cert105xBlock9_0Ok
def cert105xNodes9 : List NodeSpec := cert105xBlock9_0
def cert105xBucket9 : BT (List (List Nat)) := buildBucketsBT cert105xW cert105xNodes9
lemma cert105xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert105xG 9 xs.toFinset) cert105xBucket9 := buildBucketsBT_of_mem cert105xBlock9_0Mem
lemma cert105xBound : Lower cert105xR cert105xG 10 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert105xBucket9Ok (by decide +kernel)
def cert123xR := varsOf 254
def cert123xG : Nat := 0xfffffffffffffffffffffffffffcfffcfffffffffffcfff0fffffffffffcfff0
lemma cert123xBound : Lower cert123xR cert123xG 7 := lift_of (z := 44) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 3,0,8),(VAR 5,0,32)]) (by decide +kernel) cert18xBound
def cert124xR := varsOf 253
def cert124xG : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffaf0fffffafafffffaf0
lemma cert124xBound : Lower cert124xR cert124xG 7 := lift_of (z := 148) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 4,0,16),(VAR 7,0,128)]) (by decide +kernel) cert82xBound
def cert125xR := varsOf 247
def cert125xG : Nat := 0xffffffffffffffffffffeeeeffffeeeeffffffffffffeaeaffffeaeaffffeaea
lemma cert125xBound : Lower cert125xR cert125xG 7 := lift_of (z := 49) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 4,0,16),(VAR 5,64,96)]) (by decide +kernel) cert77xBound
def cert126xR := varsOf 239
def cert126xG : Nat := 0xffffffffffffffffffeeffeeffecffecffffffffffecffecffeeffeeffecffec
lemma cert126xBound : Lower cert126xR cert126xG 7 := lift_of (z := 138) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 3,0,8),(VAR 7,64,192)]) (by decide +kernel) cert15xBound
def cert127xR := varsOf 223
def cert127xG : Nat := 0xffffffffffffffffffeeeeeeffeeeeeeffffffffffffffffffeeeaeaffeeeaea
lemma cert127xBound : Lower cert127xR cert127xG 7 := lift_of (z := 193) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 6,0,64),(VAR 7,2,130)]) (by decide +kernel) cert73xBound
def cert128xR := varsOf 127
def cert128xG : Nat := 0xffffffffffffffffffeeeeeeffeceeecffffffffffffffffffeeeeeeffeceeec
lemma cert128xBound : Lower cert128xR cert128xG 7 := lift_of (z := 98) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 5,1,33),(VAR 6,0,64)]) (by decide +kernel) cert72xBound
def cert67xR : List Nat := varsOf 255
def cert67xG : Nat := 0xffffffffffffffffffeeeeeeffeceeecffffffffffeceae0ffeeeaeaffeceae0
def cert67xPos : List Nat := [5,5,5,5,5,6,6,6,6,6,7,7,9,9,9,9,9,11,11,11,13,13,14,14,14,18,18,18,18,18,19,19,19,21,21,21,21,22,24,24,24,25,25,26,26,28,28,33,33,35,35,38,38,41,46,49,49,50,50,56,56,60,69,69,70,73,75,75,78,82,83,83,85,88,88,96,96,98,98,100,100,104,104,106,112,130,130,131,131,133,133,137,137,138,138,147,149,152,152,156,161,162,192,193,193,196,208,209]
def cert67xNeg : List Nat := [1,4,12,17,20,2,4,10,12,20,3,4,0,1,3,8,10,1,3,10,1,12,4,10,12,0,2,3,16,17,2,3,17,1,4,17,20,20,0,8,16,16,17,8,10,12,20,1,32,3,34,34,36,40,44,17,48,34,48,40,48,52,65,68,68,65,67,74,76,66,67,81,84,72,80,32,64,34,66,36,68,40,72,42,48,2,128,3,129,129,132,129,136,10,136,145,148,136,144,140,129,34,64,65,129,68,80,145]
def cert67xMask : Nat := fullMask 108
def cert67xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x9919f8001cec1a7861fc03ffc1f,0x9908b8000c64082840ba8166409),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x20e1e860fd065e1821ffce0fe0,0x2020a8606c020e1000cc8d44a0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x20906018111e058603e01f00fff,0x20904018111a050603401600b56),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xe780e061e38607fc001fff000,0xa700e02180860388001a98184),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc0f801007e03f807ffffe000000,0xc05801005803580473930000218),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x30001ff8003fff800000000000,0x20001aa8003f7d000000000000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfc0001fffffc000000000000000,0x6c0000557ffc000000000000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffffe000000000000000000000,0x91fdf4000000000000000000000)]
def cert67xSteps : List (Nat × Nat × Nat) := [(0,0,1),(1,8,3),(1,8,4),(1,0,1),(1,0,4),(2,0,4),(3,13,11),(2,11,2),(1,1,3),(2,1,3),(3,17,11),(2,11,3),(2,11,4),(1,15,3),(2,21,4),(2,15,3),(1,15,4),(3,3,24),(2,15,4),(1,11,3),(3,2,27),(2,27,4),(1,11,4),(3,2,30),(3,3,30),(2,0,1),(1,33,3),(1,33,4),(3,3,35),(3,33,12),(3,3,12),(3,0,1),(1,39,3),(2,40,4),(1,39,4),(3,39,16),(2,16,4),(1,0,3),(0,1,45),(3,1,45),(2,0,3),(1,48,1),(2,49,2),(2,1,4),(0,1,12),(1,52,6),(3,52,6),(3,1,12),(1,38,1),(2,56,2),(3,38,1),(1,13,1),(0,0,16),(1,60,6),(3,60,6),(3,0,16),(1,44,0),(2,64,2),(3,44,0),(1,17,0),(1,1,4),(0,0,68),(3,0,68),(1,51,0),(2,71,2)]
def cert67xW : BT Decor := buildWiresBT 7 cert67xBase cert67xSteps
def cert67xAutoList : List (List (Nat × Nat)) := [[]]
def cert67xAutos : BT (List (Nat × Nat)) := btOfList 1 cert67xAutoList
lemma cert67xPairs : goodPairs cert67xG cert67xPos cert67xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert67xBaseOk : ∀ x ∈ cert67xBase, faithful cert67xPos cert67xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert67xWOk : btAll (fun x => faithful cert67xPos cert67xNeg x ∧ x.1 < 2^256) cert67xW := buildWiresBT_faithful cert67xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert67xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert67xG = cert67xG) cert67xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert67xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 224 0,7),some (subcubeFast 160 64,7),some (subcubeFast 130 0,7),some (subcubeFast 33 0,7),some (subcubeFast 24 0,8),some (subcubeFast 6 0,7),some (subcubeFast 5 0,7),some (subcubeFast 128 0,10),some (subcubeFast 32 0,10),some (subcubeFast 4 0,10),some (subcubeFast 0 1,7),some (subcubeFast 0 2,7),some (subcubeFast 0 8,7),some (subcubeFast 0 16,7),some (subcubeFast 0 32,7),some (subcubeFast 0 128,7)]
def cert67xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert67xSliceList
lemma cert67xSlice0 : Slice cert67xR cert67xG (subcubeFast 224 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert67xSlice1 : Slice cert67xR cert67xG (subcubeFast 160 64) 7 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert67xSlice2 : Slice cert67xR cert67xG (subcubeFast 130 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert74xR) (qGoal := cert74xG) (by decide +kernel) cert74xBound
lemma cert67xSlice3 : Slice cert67xR cert67xG (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert76xR) (qGoal := cert76xG) (by decide +kernel) cert76xBound
lemma cert67xSlice4 : Slice cert67xR cert67xG (subcubeFast 24 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert78xR) (qGoal := cert78xG) (by decide +kernel) cert78xBound
lemma cert67xSlice5 : Slice cert67xR cert67xG (subcubeFast 6 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert81xR) (qGoal := cert81xG) (by decide +kernel) cert81xBound
lemma cert67xSlice6 : Slice cert67xR cert67xG (subcubeFast 5 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert20xR) (qGoal := cert20xG) (by decide +kernel) cert20xBound
lemma cert67xSlice7 : Slice cert67xR cert67xG (subcubeFast 128 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert83xR) (qGoal := cert83xG) (by decide +kernel) cert83xBound
lemma cert67xSlice8 : Slice cert67xR cert67xG (subcubeFast 32 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert94xR) (qGoal := cert94xG) (by decide +kernel) cert94xBound
lemma cert67xSlice9 : Slice cert67xR cert67xG (subcubeFast 4 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert105xR) (qGoal := cert105xG) (by decide +kernel) cert105xBound
lemma cert67xSlice10 : Slice cert67xR cert67xG (subcubeFast 0 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert123xR) (qGoal := cert123xG) (by decide +kernel) cert123xBound
lemma cert67xSlice11 : Slice cert67xR cert67xG (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert124xR) (qGoal := cert124xG) (by decide +kernel) cert124xBound
lemma cert67xSlice12 : Slice cert67xR cert67xG (subcubeFast 0 8) 7 := slice_fast_direct (zDead := 0) (qRoots := cert125xR) (qGoal := cert125xG) (by decide +kernel) cert125xBound
lemma cert67xSlice13 : Slice cert67xR cert67xG (subcubeFast 0 16) 7 := slice_fast_direct (zDead := 0) (qRoots := cert126xR) (qGoal := cert126xG) (by decide +kernel) cert126xBound
lemma cert67xSlice14 : Slice cert67xR cert67xG (subcubeFast 0 32) 7 := slice_fast_direct (zDead := 0) (qRoots := cert127xR) (qGoal := cert127xG) (by decide +kernel) cert127xBound
lemma cert67xSlice15 : Slice cert67xR cert67xG (subcubeFast 0 128) 7 := slice_fast_direct (zDead := 0) (qRoots := cert128xR) (qGoal := cert128xG) (by decide +kernel) cert128xBound
lemma cert67xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert67xR cert67xG p.1 p.2) cert67xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert67xR cert67xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert67xSlice0) (forall_cons (fun _ h => by cases h; exact cert67xSlice1) (forall_cons (fun _ h => by cases h; exact cert67xSlice2) (forall_cons (fun _ h => by cases h; exact cert67xSlice3) (forall_cons (fun _ h => by cases h; exact cert67xSlice4) (forall_cons (fun _ h => by cases h; exact cert67xSlice5) (forall_cons (fun _ h => by cases h; exact cert67xSlice6) (forall_cons (fun _ h => by cases h; exact cert67xSlice7) (forall_cons (fun _ h => by cases h; exact cert67xSlice8) (forall_cons (fun _ h => by cases h; exact cert67xSlice9) (forall_cons (fun _ h => by cases h; exact cert67xSlice10) (forall_cons (fun _ h => by cases h; exact cert67xSlice11) (forall_cons (fun _ h => by cases h; exact cert67xSlice12) (forall_cons (fun _ h => by cases h; exact cert67xSlice13) (forall_cons (fun _ h => by cases h; exact cert67xSlice14) (forall_cons (fun _ h => by cases h; exact cert67xSlice15) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))
def cert67xEmpty : BT (List (List Nat)) := BT.empty
lemma cert67xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert67xG (7 - 1) xs.toFinset) cert67xEmpty := trivial
def cert67xBlock7_0Specs : List PoolSpec := []
def cert67xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock7_0Specs
def cert67xBlock7_0 : List NodeSpec := [([22,15,0,1,3,5,6,7],[],[]),([44,65,0,1,3,5,6,7],[],[]),([44,62,0,1,2,3,5,7],[],[])]
lemma cert67xBlock7_0Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock7_0Pools cert67xAutos cert67xEmpty 7 cert67xBlock7_0 = true := by decide +kernel
lemma cert67xBlock7_0Mem : ∀ ns ∈ cert67xBlock7_0, Impossible cert67xG 7 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xEmptyOk cert67xBlock7_0Ok
def cert67xBlock7_1Specs : List PoolSpec := []
def cert67xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock7_1Specs
def cert67xBlock7_1 : List NodeSpec := [([44,0,1,2,3,5,61,7],[],[]),([25,15,0,1,4,5,6,7],[],[]),([38,57,0,1,4,5,6,7],[],[])]
lemma cert67xBlock7_1Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock7_1Pools cert67xAutos cert67xEmpty 7 cert67xBlock7_1 = true := by decide +kernel
lemma cert67xBlock7_1Mem : ∀ ns ∈ cert67xBlock7_1, Impossible cert67xG 7 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xEmptyOk cert67xBlock7_1Ok
def cert67xBlock7_2Specs : List PoolSpec := []
def cert67xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock7_2Specs
def cert67xBlock7_2 : List NodeSpec := [([38,54,0,1,2,4,5,7],[],[]),([38,0,1,2,4,5,53,7],[],[])]
lemma cert67xBlock7_2Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock7_2Pools cert67xAutos cert67xEmpty 7 cert67xBlock7_2 = true := by decide +kernel
lemma cert67xBlock7_2Mem : ∀ ns ∈ cert67xBlock7_2, Impossible cert67xG 7 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xEmptyOk cert67xBlock7_2Ok
def cert67xNodes7 : List NodeSpec := cert67xBlock7_0 ++ cert67xBlock7_1 ++ cert67xBlock7_2
def cert67xBucket7 : BT (List (List Nat)) := buildBucketsBT cert67xW cert67xNodes7
lemma cert67xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert67xG 7 xs.toFinset) cert67xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append cert67xBlock7_0Mem cert67xBlock7_1Mem) cert67xBlock7_2Mem)
def cert67xBlock8_0Specs : List PoolSpec := []
def cert67xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_0Specs
def cert67xBlock8_0 : List NodeSpec := [([26,15,0,1,3,4,5,6,7],[],[]),([13,15,1,11,3,4,5,6,7],[],[]),([20,15,0,1,3,4,5,6,7],[],[])]
lemma cert67xBlock8_0Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_0Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_0 = true := by decide +kernel
lemma cert67xBlock8_0Mem : ∀ ns ∈ cert67xBlock8_0, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_0Ok
def cert67xBlock8_1Specs : List PoolSpec := [(12,[]),(4,[])]
def cert67xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_1Specs
def cert67xBlock8_1 : List NodeSpec := [([41,0,1,2,40,4,5,6,7],[],[]),([44,39,0,2,3,16,5,6,7],[1],[]),([44,63,0,1,2,3,5,6,7],[0],[])]
lemma cert67xBlock8_1Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_1Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_1 = true := by decide +kernel
lemma cert67xBlock8_1Mem : ∀ ns ∈ cert67xBlock8_1, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_1Ok
def cert67xBlock8_2Specs : List PoolSpec := [(4,[]),(9,[(1,1,3),(2,16,4)])]
def cert67xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_2Specs
def cert67xBlock8_2 : List NodeSpec := [([44,60,0,1,2,3,5,6,7],[0],[0]),([44,66,0,1,2,3,5,6,7],[],[]),([44,0,64,1,2,3,5,6,7],[1],[0])]
lemma cert67xBlock8_2Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_2Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_2 = true := by decide +kernel
lemma cert67xBlock8_2Mem : ∀ ns ∈ cert67xBlock8_2, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_2Ok
def cert67xBlock8_3Specs : List PoolSpec := []
def cert67xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_3Specs
def cert67xBlock8_3 : List NodeSpec := [([29,0,1,2,3,5,6,7],[],[]),([23,15,0,1,3,4,5,6,7],[],[]),([17,15,0,11,3,4,5,6,7],[],[])]
lemma cert67xBlock8_3Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_3Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_3 = true := by decide +kernel
lemma cert67xBlock8_3Mem : ∀ ns ∈ cert67xBlock8_3, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_3Ok
def cert67xBlock8_4Specs : List PoolSpec := [(4,[])]
def cert67xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_4Specs
def cert67xBlock8_4 : List NodeSpec := [([19,15,0,1,3,4,5,6,7],[],[]),([36,0,1,2,3,35,5,6,7],[],[]),([38,33,1,2,4,12,5,6,7],[0],[])]
lemma cert67xBlock8_4Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_4Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_4 = true := by decide +kernel
lemma cert67xBlock8_4Mem : ∀ ns ∈ cert67xBlock8_4, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_4Ok
def cert67xBlock8_5Specs : List PoolSpec := [(13,[]),(4,[])]
def cert67xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_5Specs
def cert67xBlock8_5 : List NodeSpec := [([38,55,0,1,2,4,5,6,7],[0],[]),([38,0,58,1,2,4,5,6,7],[],[]),([38,0,52,1,2,4,5,6,7],[1],[0])]
lemma cert67xBlock8_5Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_5Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_5 = true := by decide +kernel
lemma cert67xBlock8_5Mem : ∀ ns ∈ cert67xBlock8_5, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_5Ok
def cert67xBlock8_6Specs : List PoolSpec := [(9,[(1,0,4),(3,3,12)])]
def cert67xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_6Specs
def cert67xBlock8_6 : List NodeSpec := [([38,0,1,56,2,4,5,6,7],[0],[0]),([32,0,1,2,4,5,6,7],[],[]),([72,0,1,3,4,5,6,7],[],[])]
lemma cert67xBlock8_6Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_6Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_6 = true := by decide +kernel
lemma cert67xBlock8_6Mem : ∀ ns ∈ cert67xBlock8_6, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_6Ok
def cert67xBlock8_7Specs : List PoolSpec := [(4,[(1,0,1),(2,11,2)])]
def cert67xBlock8_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_7Specs
def cert67xBlock8_7 : List NodeSpec := [([50,0,1,3,4,5,6,7],[],[]),([15,0,1,3,21,4,5,6,7],[0],[0]),([15,0,1,3,4,24,5,6,7],[0],[0])]
lemma cert67xBlock8_7Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_7Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_7 = true := by decide +kernel
lemma cert67xBlock8_7Mem : ∀ ns ∈ cert67xBlock8_7, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_7Ok
def cert67xBlock8_8Specs : List PoolSpec := []
def cert67xBlock8_8Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_8Specs
def cert67xBlock8_8 : List NodeSpec := [([15,0,1,3,4,5,6,7],[],[]),([28,0,1,3,4,5,6,7],[],[]),([31,0,1,3,4,5,6,7],[],[])]
lemma cert67xBlock8_8Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_8Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_8 = true := by decide +kernel
lemma cert67xBlock8_8Mem : ∀ ns ∈ cert67xBlock8_8, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_8Ok
def cert67xBlock8_9Specs : List PoolSpec := [(3,[]),(2,[])]
def cert67xBlock8_9Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_9Specs
def cert67xBlock8_9 : List NodeSpec := [([0,43,2,3,16,4,5,6,7],[1],[]),([0,18,11,2,3,4,5,6,7],[],[]),([1,37,2,3,4,12,5,6,7],[0],[])]
lemma cert67xBlock8_9Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_9Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_9 = true := by decide +kernel
lemma cert67xBlock8_9Mem : ∀ ns ∈ cert67xBlock8_9, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_9Ok
def cert67xBlock8_10Specs : List PoolSpec := []
def cert67xBlock8_10Pools : BT (Option BoundPool) := buildPoolsBT 1 cert67xW cert67xR cert67xSlices cert67xBlock8_10Specs
def cert67xBlock8_10 : List NodeSpec := [([1,14,11,2,3,4,5,6,7],[],[])]
lemma cert67xBlock8_10Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock8_10Pools cert67xAutos cert67xBucket7 8 cert67xBlock8_10 = true := by decide +kernel
lemma cert67xBlock8_10Mem : ∀ ns ∈ cert67xBlock8_10, Impossible cert67xG 8 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket7Ok cert67xBlock8_10Ok
def cert67xNodes8 : List NodeSpec := cert67xBlock8_0 ++ cert67xBlock8_1 ++ cert67xBlock8_2 ++ cert67xBlock8_3 ++ cert67xBlock8_4 ++ cert67xBlock8_5 ++ cert67xBlock8_6 ++ cert67xBlock8_7 ++ cert67xBlock8_8 ++ cert67xBlock8_9 ++ cert67xBlock8_10
def cert67xBucket8 : BT (List (List Nat)) := buildBucketsBT cert67xW cert67xNodes8
lemma cert67xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert67xG 8 xs.toFinset) cert67xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert67xBlock8_0Mem cert67xBlock8_1Mem) cert67xBlock8_2Mem) cert67xBlock8_3Mem) cert67xBlock8_4Mem) cert67xBlock8_5Mem) cert67xBlock8_6Mem) cert67xBlock8_7Mem) cert67xBlock8_8Mem) cert67xBlock8_9Mem) cert67xBlock8_10Mem)
def cert67xBlock9_0Specs : List PoolSpec := [(3,[]),(2,[]),(13,[]),(10,[]),(4,[(1,0,1)]),(2,[(1,0,4)]),(6,[]),(7,[(1,0,1),(2,0,4)]),(9,[(1,0,1),(2,11,4)]),(4,[]),(5,[(1,0,4)]),(8,[(1,0,4),(2,1,4)])]
def cert67xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_0Specs
def cert67xBlock9_0 : List NodeSpec := [([13,1,11,2,3,4,5,6,7],[0,1,4,6,7],[0]),([51,0,1,2,3,12,5,6,7],[0,2,5,9,10,11],[]),([20,0,1,11,2,3,4,5,6,7],[3,4,8],[0])]
lemma cert67xBlock9_0Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_0Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_0 = true := by decide +kernel
lemma cert67xBlock9_0Mem : ∀ ns ∈ cert67xBlock9_0, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_0Ok
def cert67xBlock9_1Specs : List PoolSpec := [(12,[]),(0,[]),(1,[]),(13,[]),(4,[(1,0,1)]),(11,[]),(15,[]),(14,[]),(9,[(1,0,1),(2,11,4)]),(4,[]),(0,[(1,1,3),(2,16,4)]),(9,[(1,1,3),(2,16,4)]),(1,[(1,1,3),(2,16,4)]),(7,[(1,1,3),(2,16,4)]),(8,[(1,1,3),(2,16,4)]),(2,[(2,16,4)])]
def cert67xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_1Specs
def cert67xBlock9_1 : List NodeSpec := [([20,0,1,2,3,4,5,6,7],[1,2,3,4,6,7,8],[]),([44,0,1,2,3,16,5,6,7],[0,5,9,10,11,12,13,14],[0]),([44,0,1,2,3,5,6,7],[3,5,9,10,11,12,13,14,15],[0])]
lemma cert67xBlock9_1Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_1Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_1 = true := by decide +kernel
lemma cert67xBlock9_1Mem : ∀ ns ∈ cert67xBlock9_1, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_1Ok
def cert67xBlock9_2Specs : List PoolSpec := [(12,[]),(3,[]),(5,[]),(2,[]),(4,[(1,0,1)]),(11,[]),(3,[(1,1,3)]),(8,[(1,0,1),(2,1,3)]),(9,[(1,0,1),(2,11,3)]),(4,[]),(6,[(1,1,3)]),(7,[(2,0,3),(1,1,3)])]
def cert67xBlock9_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_2Specs
def cert67xBlock9_2 : List NodeSpec := [([48,0,1,2,16,4,5,6,7],[0,3,6,9,10,11],[]),([17,0,11,2,3,4,5,6,7],[1,2,3,4,7],[0]),([19,0,1,11,2,3,4,5,6,7],[4,5,8],[0])]
lemma cert67xBlock9_2Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_2Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_2 = true := by decide +kernel
lemma cert67xBlock9_2Mem : ∀ ns ∈ cert67xBlock9_2, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_2Ok
def cert67xBlock9_3Specs : List PoolSpec := [(12,[]),(0,[]),(1,[]),(13,[]),(10,[]),(4,[(1,0,1)]),(9,[(1,0,1),(2,11,3)]),(15,[]),(14,[]),(4,[]),(0,[(1,0,4),(3,3,12)]),(9,[(1,0,4),(3,3,12)]),(1,[(1,0,4),(3,3,12)]),(7,[(1,0,4),(3,3,12)]),(8,[(1,0,4),(3,3,12)]),(3,[(3,3,12)])]
def cert67xBlock9_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_3Specs
def cert67xBlock9_3 : List NodeSpec := [([19,0,1,2,3,4,5,6,7],[0,1,2,5,6,7,8],[]),([38,0,1,2,4,12,5,6,7],[3,4,9,10,11,12,13,14],[0]),([38,0,1,2,4,5,6,7],[0,4,9,10,11,12,13,14,15],[0])]
lemma cert67xBlock9_3Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_3Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_3 = true := by decide +kernel
lemma cert67xBlock9_3Mem : ∀ ns ∈ cert67xBlock9_3, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_3Ok
def cert67xBlock9_4Specs : List PoolSpec := [(3,[]),(5,[]),(10,[]),(2,[(1,0,4)]),(6,[]),(11,[]),(9,[(1,0,1)]),(0,[(1,0,1),(2,11,2)]),(4,[(1,0,1),(2,11,2)]),(7,[(1,0,1),(2,11,2)]),(8,[(1,0,1),(2,11,2)]),(1,[(1,0,1),(2,11,2)]),(3,[(2,11,2)]),(4,[(2,0,1)]),(7,[(2,0,1),(1,0,4)])]
def cert67xBlock9_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_4Specs
def cert67xBlock9_4 : List NodeSpec := [([15,0,1,11,3,4,5,6,7],[2,5,6,7,8,9,10,11],[0]),([15,0,1,3,4,5,6,7],[1,2,5,7,8,9,10,11,12],[0]),([33,1,2,3,4,12,5,6,7],[0,2,3,4,13,14],[0])]
lemma cert67xBlock9_4Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_4Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_4 = true := by decide +kernel
lemma cert67xBlock9_4Mem : ∀ ns ∈ cert67xBlock9_4, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_4Ok
def cert67xBlock9_5Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(13,[]),(10,[]),(11,[]),(15,[]),(3,[(3,1,45)]),(4,[(3,1,45)]),(6,[(3,1,45)]),(8,[(1,0,3),(3,1,45)]),(9,[(1,0,3),(3,1,45)]),(4,[(3,1,12)])]
def cert67xBlock9_5Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_5Specs
def cert67xBlock9_5 : List NodeSpec := [([47,0,1,2,3,45,4,5,6,7],[2,4,7],[]),([47,0,1,2,3,4,5,6,7],[0,1,4,5,6,8,9,10,11],[]),([55,0,1,2,3,4,12,5,6,7],[2,3,4,12],[0])]
lemma cert67xBlock9_5Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_5Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_5 = true := by decide +kernel
lemma cert67xBlock9_5Mem : ∀ ns ∈ cert67xBlock9_5, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_5Ok
def cert67xBlock9_6Specs : List PoolSpec := [(12,[]),(3,[]),(0,[]),(5,[]),(1,[]),(2,[]),(10,[]),(6,[]),(11,[]),(3,[(1,1,3)]),(14,[]),(4,[(3,0,1)]),(8,[(3,0,1),(1,1,3)]),(4,[(3,1,12)]),(7,[(1,0,4),(3,1,12)]),(9,[(1,0,4),(3,1,12)]),(4,[(3,0,16)])]
def cert67xBlock9_6Pools : BT (Option BoundPool) := buildPoolsBT 5 cert67xW cert67xR cert67xSlices cert67xBlock9_6Specs
def cert67xBlock9_6 : List NodeSpec := [([55,0,1,2,3,4,5,6,7],[2,4,6,7,8,10,13,14,15],[]),([39,0,2,3,16,4,5,6,7],[3,5,8,9,11,12],[0]),([63,0,1,2,3,16,4,5,6,7],[0,1,8,16],[0])]
lemma cert67xBlock9_6Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_6Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_6 = true := by decide +kernel
lemma cert67xBlock9_6Mem : ∀ ns ∈ cert67xBlock9_6, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_6Ok
def cert67xBlock9_7Specs : List PoolSpec := [(3,[]),(0,[]),(5,[]),(1,[]),(10,[]),(11,[]),(15,[]),(14,[]),(4,[(3,0,16)]),(8,[(1,1,3),(3,0,16)]),(9,[(1,1,3),(3,0,16)]),(2,[(3,0,68)]),(4,[(3,0,68)]),(5,[(3,0,68)]),(7,[(1,1,4),(3,0,68)]),(9,[(1,1,4),(3,0,68)])]
def cert67xBlock9_7Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_7Specs
def cert67xBlock9_7 : List NodeSpec := [([63,0,1,2,3,4,5,6,7],[1,2,3,4,5,6,8,9,10],[]),([70,0,1,2,3,4,68,5,6,7],[0,5,11],[]),([70,0,1,2,3,4,5,6,7],[1,3,4,5,7,12,13,14,15],[])]
lemma cert67xBlock9_7Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_7Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_7 = true := by decide +kernel
lemma cert67xBlock9_7Mem : ∀ ns ∈ cert67xBlock9_7, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_7Ok
def cert67xBlock9_8Specs : List PoolSpec := [(0,[]),(5,[]),(1,[]),(2,[]),(10,[]),(11,[]),(3,[(1,1,3)]),(14,[]),(0,[(1,1,3)]),(1,[(1,1,3)]),(4,[(0,0,16)]),(4,[(1,51,0)])]
def cert67xBlock9_8Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_8Specs
def cert67xBlock9_8 : List NodeSpec := [([60,0,1,2,3,16,4,5,6,7],[3,4,5,6,8,9,10],[0]),([69,0,1,2,3,4,68,5,6,7],[4,5],[]),([0,71,1,2,3,4,5,6,7],[0,1,2,3,4,7,11],[0])]
lemma cert67xBlock9_8Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_8Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_8 = true := by decide +kernel
lemma cert67xBlock9_8Mem : ∀ ns ∈ cert67xBlock9_8, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_8Ok
def cert67xBlock9_9Specs : List PoolSpec := [(3,[]),(0,[]),(5,[]),(2,[]),(10,[]),(2,[(1,0,4)]),(11,[]),(14,[]),(0,[(1,0,4)]),(1,[(1,0,4)]),(4,[(0,1,12)]),(4,[(1,17,0)]),(1,[(2,1,3),(1,17,0)])]
def cert67xBlock9_9Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_9Specs
def cert67xBlock9_9 : List NodeSpec := [([0,67,1,2,3,4,5,6,7],[1,2,3,4,7,11,12],[]),([0,46,1,2,3,45,4,5,6,7],[4,6],[]),([0,52,1,2,3,4,12,5,6,7],[0,4,5,6,8,9,10],[0])]
lemma cert67xBlock9_9Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_9Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_9 = true := by decide +kernel
lemma cert67xBlock9_9Mem : ∀ ns ∈ cert67xBlock9_9, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_9Ok
def cert67xBlock9_10Specs : List PoolSpec := [(12,[]),(3,[]),(0,[]),(5,[]),(1,[]),(2,[]),(13,[]),(10,[]),(6,[]),(11,[]),(15,[]),(4,[]),(4,[(1,48,1)]),(4,[(1,13,1)]),(1,[(2,0,4),(1,13,1)])]
def cert67xBlock9_10Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_10Specs
def cert67xBlock9_10 : List NodeSpec := [([0,1,59,2,3,4,5,6,7],[1,2,8,9,10,13,14],[]),([0,1,49,2,3,4,5,6,7],[1,2,4,8,9,10,12],[0]),([0,1,11,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,9,11],[0])]
lemma cert67xBlock9_10Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_10Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_10 = true := by decide +kernel
lemma cert67xBlock9_10Mem : ∀ ns ∈ cert67xBlock9_10, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_10Ok
def cert67xBlock9_11Specs : List PoolSpec := [(12,[]),(4,[(0,0,1)]),(3,[]),(0,[]),(5,[]),(1,[]),(2,[]),(6,[]),(15,[]),(14,[]),(4,[(2,0,1)]),(4,[(3,0,1)])]
def cert67xBlock9_11Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_11Specs
def cert67xBlock9_11 : List NodeSpec := [([0,1,2,3,34,4,5,6,7],[0,2,3,5,7,8,10],[]),([0,1,2,3,40,4,5,6,7],[0,3,4,5,6,9,11],[]),([0,1,2,3,9,4,5,6,7],[0,1,2,3,4,5,6],[])]
lemma cert67xBlock9_11Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_11Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_11 = true := by decide +kernel
lemma cert67xBlock9_11Mem : ∀ ns ∈ cert67xBlock9_11, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_11Ok
def cert67xBlock9_12Specs : List PoolSpec := [(3,[]),(0,[]),(5,[]),(1,[]),(2,[]),(13,[]),(10,[]),(4,[(1,0,1)]),(6,[]),(11,[]),(9,[(1,0,1),(1,11,3)]),(8,[(1,0,1),(1,11,3)]),(15,[]),(14,[]),(4,[(2,0,1)]),(4,[(3,0,1)])]
def cert67xBlock9_12Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock9_12Specs
def cert67xBlock9_12 : List NodeSpec := [([0,1,2,3,27,4,5,6,7],[1,3,6,7,9,10,11,12],[0]),([0,1,2,3,4,35,5,6,7],[0,1,3,5,8,12,14],[]),([0,1,2,3,4,42,5,6,7],[1,2,3,4,5,13,15],[])]
lemma cert67xBlock9_12Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_12Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_12 = true := by decide +kernel
lemma cert67xBlock9_12Mem : ∀ ns ∈ cert67xBlock9_12, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_12Ok
def cert67xBlock9_13Specs : List PoolSpec := [(4,[(0,0,1)]),(3,[]),(0,[]),(5,[]),(1,[]),(2,[]),(13,[]),(10,[]),(4,[(1,0,1)]),(6,[]),(11,[]),(14,[]),(9,[(1,0,1),(1,11,4)]),(7,[(1,0,1),(1,11,4)]),(4,[(2,0,1)]),(2,[(1,33,4)]),(0,[(2,0,1),(1,33,4)]),(1,[(2,0,1),(1,33,4)]),(7,[(2,0,1),(1,33,4)])]
def cert67xBlock9_13Pools : BT (Option BoundPool) := buildPoolsBT 5 cert67xW cert67xR cert67xSlices cert67xBlock9_13Specs
def cert67xBlock9_13 : List NodeSpec := [([0,1,2,3,4,10,5,6,7],[0,1,2,3,4,5,6],[]),([0,1,2,3,4,30,5,6,7],[2,4,7,8,10,11,12,13],[0]),([0,1,2,3,35,5,6,7],[1,6,9,10,14,15,16,17,18],[0])]
lemma cert67xBlock9_13Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_13Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_13 = true := by decide +kernel
lemma cert67xBlock9_13Mem : ∀ ns ∈ cert67xBlock9_13, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_13Ok
def cert67xBlock9_14Specs : List PoolSpec := [(12,[]),(3,[]),(5,[]),(2,[]),(10,[]),(4,[(1,0,1)]),(9,[(1,0,1),(1,0,4)]),(8,[(1,0,1),(1,0,4)]),(2,[(1,0,4)]),(7,[(1,0,1),(1,0,4)]),(11,[]),(9,[(1,0,1),(1,1,3)]),(7,[(1,0,1),(1,1,3)]),(3,[(1,1,3)]),(8,[(1,0,1),(1,1,3)]),(4,[(3,0,1)]),(3,[(1,39,3)]),(0,[(3,0,1),(1,39,3)]),(1,[(3,0,1),(1,39,3)]),(8,[(3,0,1),(1,39,3)])]
def cert67xBlock9_14Pools : BT (Option BoundPool) := buildPoolsBT 5 cert67xW cert67xR cert67xSlices cert67xBlock9_14Specs
def cert67xBlock9_14 : List NodeSpec := [([0,1,2,40,4,5,6,7],[0,2,3,4,15,16,17,18,19],[0]),([0,11,2,3,16,4,5,6,7],[3,5,10,11,12,13,14],[]),([1,11,2,3,4,12,5,6,7],[1,4,5,6,7,8,9],[])]
lemma cert67xBlock9_14Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock9_14Pools cert67xAutos cert67xBucket8 9 cert67xBlock9_14 = true := by decide +kernel
lemma cert67xBlock9_14Mem : ∀ ns ∈ cert67xBlock9_14, Impossible cert67xG 9 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket8Ok cert67xBlock9_14Ok
def cert67xNodes9 : List NodeSpec := cert67xBlock9_0 ++ cert67xBlock9_1 ++ cert67xBlock9_2 ++ cert67xBlock9_3 ++ cert67xBlock9_4 ++ cert67xBlock9_5 ++ cert67xBlock9_6 ++ cert67xBlock9_7 ++ cert67xBlock9_8 ++ cert67xBlock9_9 ++ cert67xBlock9_10 ++ cert67xBlock9_11 ++ cert67xBlock9_12 ++ cert67xBlock9_13 ++ cert67xBlock9_14
def cert67xBucket9 : BT (List (List Nat)) := buildBucketsBT cert67xW cert67xNodes9
lemma cert67xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert67xG 9 xs.toFinset) cert67xBucket9 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert67xBlock9_0Mem cert67xBlock9_1Mem) cert67xBlock9_2Mem) cert67xBlock9_3Mem) cert67xBlock9_4Mem) cert67xBlock9_5Mem) cert67xBlock9_6Mem) cert67xBlock9_7Mem) cert67xBlock9_8Mem) cert67xBlock9_9Mem) cert67xBlock9_10Mem) cert67xBlock9_11Mem) cert67xBlock9_12Mem) cert67xBlock9_13Mem) cert67xBlock9_14Mem)
def cert67xBlock10_0Specs : List PoolSpec := [(3,[]),(5,[]),(2,[]),(6,[]),(4,[]),(0,[(2,0,3)]),(1,[(2,0,3)]),(7,[(2,0,3)]),(0,[(2,0,4)]),(1,[(2,0,4)]),(7,[(2,0,4)]),(0,[(2,1,4)]),(1,[(2,1,4)]),(8,[(2,1,4)])]
def cert67xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert67xW cert67xR cert67xSlices cert67xBlock10_0Specs
def cert67xBlock10_0 : List NodeSpec := [([13,0,1,2,3,4,5,6,7],[0,2,3,4,8,9,10],[0]),([51,0,1,2,3,4,5,6,7],[0,1,2,4,11,12,13],[0]),([48,0,1,2,3,4,5,6,7],[0,2,3,4,5,6,7],[0])]
lemma cert67xBlock10_0Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock10_0Pools cert67xAutos cert67xBucket9 10 cert67xBlock10_0 = true := by decide +kernel
lemma cert67xBlock10_0Mem : ∀ ns ∈ cert67xBlock10_0, Impossible cert67xG 10 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket9Ok cert67xBlock10_0Ok
def cert67xBlock10_1Specs : List PoolSpec := [(3,[]),(5,[]),(2,[]),(10,[]),(6,[]),(11,[]),(4,[]),(4,[(2,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(7,[(2,0,1)]),(4,[(3,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(8,[(3,0,1)]),(0,[(2,1,3)]),(1,[(2,1,3)]),(8,[(2,1,3)])]
def cert67xBlock10_1Pools : BT (Option BoundPool) := buildPoolsBT 5 cert67xW cert67xR cert67xSlices cert67xBlock10_1Specs
def cert67xBlock10_1 : List NodeSpec := [([17,0,1,2,3,4,5,6,7],[0,1,2,6,15,16,17],[0]),([33,0,1,2,3,4,5,6,7],[0,2,4,5,6,7,8,9,10],[0]),([39,0,1,2,3,4,5,6,7],[0,1,2,3,6,11,12,13,14],[0])]
lemma cert67xBlock10_1Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock10_1Pools cert67xAutos cert67xBucket9 10 cert67xBlock10_1 = true := by decide +kernel
lemma cert67xBlock10_1Mem : ∀ ns ∈ cert67xBlock10_1, Impossible cert67xG 10 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket9Ok cert67xBlock10_1Ok
def cert67xBlock10_2Specs : List PoolSpec := [(4,[(0,0,1)]),(3,[]),(0,[]),(5,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(1,[(0,0,1)]),(10,[]),(4,[(1,0,1)]),(11,[]),(9,[(1,0,1)]),(0,[(1,0,1)]),(8,[(1,0,1)]),(7,[(1,0,1)]),(1,[(1,0,1)]),(4,[]),(0,[(1,0,3)]),(9,[(1,0,3)]),(8,[(1,0,3)]),(1,[(1,0,3)]),(7,[(1,0,3)])]
def cert67xBlock10_2Pools : BT (Option BoundPool) := buildPoolsBT 5 cert67xW cert67xR cert67xSlices cert67xBlock10_2Specs
def cert67xBlock10_2 : List NodeSpec := [([8,0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7],[0]),([0,1,11,2,3,4,5,6,7],[1,5,8,9,10,11,12,13,14,15],[0]),([0,1,2,3,45,4,5,6,7],[1,5,8,16,17,18,19,20,21],[0])]
lemma cert67xBlock10_2Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock10_2Pools cert67xAutos cert67xBucket9 10 cert67xBlock10_2 = true := by decide +kernel
lemma cert67xBlock10_2Mem : ∀ ns ∈ cert67xBlock10_2, Impossible cert67xG 10 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket9Ok cert67xBlock10_2Ok
def cert67xBlock10_3Specs : List PoolSpec := [(3,[]),(2,[]),(10,[]),(11,[]),(4,[]),(0,[(1,0,4)]),(1,[(1,0,4)]),(9,[(1,0,4)]),(7,[(1,0,4)]),(8,[(1,0,4)]),(0,[(1,1,3)]),(1,[(1,1,3)]),(9,[(1,1,3)]),(7,[(1,1,3)]),(8,[(1,1,3)]),(0,[(1,1,4)]),(9,[(1,1,4)]),(7,[(1,1,4)]),(1,[(1,1,4)]),(8,[(1,1,4)])]
def cert67xBlock10_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert67xW cert67xR cert67xSlices cert67xBlock10_3Specs
def cert67xBlock10_3 : List NodeSpec := [([0,1,2,3,16,4,5,6,7],[0,1,3,4,10,11,12,13,14],[0]),([0,1,2,3,4,12,5,6,7],[0,1,2,4,5,6,7,8,9],[0]),([0,1,2,3,4,68,5,6,7],[0,1,3,4,15,16,17,18,19],[0])]
lemma cert67xBlock10_3Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock10_3Pools cert67xAutos cert67xBucket9 10 cert67xBlock10_3 = true := by decide +kernel
lemma cert67xBlock10_3Mem : ∀ ns ∈ cert67xBlock10_3, Impossible cert67xG 10 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket9Ok cert67xBlock10_3Ok
def cert67xNodes10 : List NodeSpec := cert67xBlock10_0 ++ cert67xBlock10_1 ++ cert67xBlock10_2 ++ cert67xBlock10_3
def cert67xBucket10 : BT (List (List Nat)) := buildBucketsBT cert67xW cert67xNodes10
lemma cert67xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert67xG 10 xs.toFinset) cert67xBucket10 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert67xBlock10_0Mem cert67xBlock10_1Mem) cert67xBlock10_2Mem) cert67xBlock10_3Mem)
def cert67xBlock11_0Specs : List PoolSpec := [(0,[]),(1,[]),(4,[]),(9,[]),(7,[]),(8,[])]
def cert67xBlock11_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert67xW cert67xR cert67xSlices cert67xBlock11_0Specs
def cert67xBlock11_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4,5],[0])]
lemma cert67xBlock11_0Ok : checkNodesBT cert67xW cert67xG cert67xMask cert67xBlock11_0Pools cert67xAutos cert67xBucket10 11 cert67xBlock11_0 = true := by decide +kernel
lemma cert67xBlock11_0Mem : ∀ ns ∈ cert67xBlock11_0, Impossible cert67xG 11 (nodeValsBT cert67xW ns).toFinset := checkNodesBT_mem (by decide) cert67xPairs cert67xWOk (buildPoolsBT_sound cert67xSlicesOk) cert67xAutosOk cert67xBucket10Ok cert67xBlock11_0Ok
def cert67xNodes11 : List NodeSpec := cert67xBlock11_0
def cert67xBucket11 : BT (List (List Nat)) := buildBucketsBT cert67xW cert67xNodes11
lemma cert67xBucket11Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert67xG 11 xs.toFinset) cert67xBucket11 := buildBucketsBT_of_mem cert67xBlock11_0Mem
lemma cert67xBound : Lower cert67xR cert67xG 12 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,32,96),(VAR 7,2,130)]) (by decide +kernel) cert67xBucket11Ok (by decide +kernel)
namespace Theta144
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 2 && x 3) || (x 3 && x 4) || (x 4 && x 1) || (x 0 && x 5) || (x 5 && x 6) || (x 6 && x 7) || (x 7 && x 1)

def upperCircuit : Circuit := ⟨[⟨.or,[1,2]⟩,⟨.or,[8,5]⟩,⟨.and,[0,9]⟩,⟨.or,[4,7]⟩,⟨.and,[1,11]⟩,⟨.or,[2,4]⟩,⟨.and,[3,13]⟩,⟨.or,[5,7]⟩,⟨.and,[6,15]⟩,⟨.or,[10,12]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩

theorem upperSize : upperCircuit.size = 12 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert0xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    12 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert0xG ≠ 0 := by decide
  have hlt : cert0xG < 2^256 := by decide
  have hbit : cert0xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert0xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert0xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 12 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Theta144
namespace Theta234
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 2) || (x 2 && x 1) || (x 0 && x 3) || (x 3 && x 4) || (x 4 && x 1) || (x 0 && x 5) || (x 5 && x 6) || (x 6 && x 7) || (x 7 && x 1)

def upperCircuit : Circuit := ⟨[⟨.or,[2,3]⟩,⟨.or,[8,5]⟩,⟨.and,[0,9]⟩,⟨.or,[2,4]⟩,⟨.or,[11,7]⟩,⟨.and,[1,12]⟩,⟨.and,[3,4]⟩,⟨.or,[5,7]⟩,⟨.and,[6,15]⟩,⟨.or,[10,13]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩

theorem upperSize : upperCircuit.size = 12 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert67xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    12 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert67xG ≠ 0 := by decide
  have hlt : cert67xG < 2^256 := by decide
  have hbit : cert67xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert67xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert67xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 12 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Theta234
end ShortTheta
