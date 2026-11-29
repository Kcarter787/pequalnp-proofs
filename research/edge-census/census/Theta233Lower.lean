import CycleLeaves
namespace SevenTheta
open CycleLeaves
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def cert2xR : List Nat := varsOf 102
def cert2xG : Nat := 0xffffffffccccccccc0c0c0c0c0c0c0c0ffffffffccccccccc0c0c0c0c0c0c0c0
def cert2xPos : List Nat := [6,6,38,38,66,66,100]
def cert2xNeg : List Nat := [2,4,34,36,2,64,36]
def cert2xMask : Nat := fullMask 7
def cert2xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert2xSteps : List (Nat × Nat × Nat) := []
def cert2xW : BT Decor := buildWiresBT 2 cert2xBase cert2xSteps
def cert2xAutoList : List (List (Nat × Nat)) := [[],[(1,6),(2,5)]]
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
lemma cert2xBound : Lower cert2xR cert2xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert2xBucket3Ok (by decide +kernel)
def cert3xR : List Nat := varsOf 166
def cert3xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cert3xPos : List Nat := [6,6,38,38,132,132,162]
def cert3xNeg : List Nat := [2,4,34,36,4,128,34]
def cert3xMask : Nat := fullMask 7
def cert3xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert3xSteps : List (Nat × Nat × Nat) := []
def cert3xW : BT Decor := buildWiresBT 2 cert3xBase cert3xSteps
def cert3xAutoList : List (List (Nat × Nat)) := [[],[(1,5),(2,7)]]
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
lemma cert3xBound : Lower cert3xR cert3xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,128,160),(VAR 7,4,132)]) (by decide +kernel) cert3xBucket3Ok (by decide +kernel)
def cert4xR : List Nat := varsOf 198
def cert4xG : Nat := 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccc0c0c0c0c0c0c0c0
def cert4xPos : List Nat := [6,6,66,66,194,194,196]
def cert4xNeg : List Nat := [2,4,2,64,130,192,192]
def cert4xMask : Nat := fullMask 7
def cert4xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert4xSteps : List (Nat × Nat × Nat) := []
def cert4xW : BT Decor := buildWiresBT 2 cert4xBase cert4xSteps
def cert4xAutoList : List (List (Nat × Nat)) := [[],[(1,2),(6,7)]]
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
lemma cert4xBound : Lower cert4xR cert4xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert4xBucket3Ok (by decide +kernel)
def cert5xR : List Nat := varsOf 226
def cert5xG : Nat := 0xffffffffccccccccffffffff00000000ffffffffcccccccc0000000000000000
def cert5xPos : List Nat := [66,66,96,96,160,162,162,194]
def cert5xNeg : List Nat := [2,64,32,64,32,34,130,130]
def cert5xMask : Nat := fullMask 8
def cert5xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xe3,0xe1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert5xSteps : List (Nat × Nat × Nat) := []
def cert5xW : BT Decor := buildWiresBT 2 cert5xBase cert5xSteps
def cert5xAutoList : List (List (Nat × Nat)) := [[],[(1,7),(5,6)]]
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
lemma cert5xBound : Lower cert5xR cert5xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,32,160)]) (by decide +kernel) cert5xBucket3Ok (by decide +kernel)
def cert6xR : List Nat := varsOf 228
def cert6xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffffff000000000000000000000000
def cert6xPos : List Nat := [96,96,100,100,132,160,160,196]
def cert6xNeg : List Nat := [32,64,36,68,4,32,128,68]
def cert6xMask : Nat := fullMask 8
def cert6xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c,0x9c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def cert6xSteps : List (Nat × Nat × Nat) := []
def cert6xW : BT Decor := buildWiresBT 2 cert6xBase cert6xSteps
def cert6xAutoList : List (List (Nat × Nat)) := [[],[(2,6),(5,7)]]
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
lemma cert6xBound : Lower cert6xR cert6xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,4,132)]) (by decide +kernel) cert6xBucket3Ok (by decide +kernel)
def cert1xR : List Nat := varsOf 230
def cert1xG : Nat := 0xfffffffffcfcfcfcfffffffff0f0f0f0ffffffffccccccccc0c0c0c0c0c0c0c0
def cert1xPos : List Nat := [6,6,6,38,38,66,66,66,70,96,96,100,100,132,132,160,162,162,194,194,196,196]
def cert1xNeg : List Nat := [2,4,36,34,36,2,64,68,68,32,64,36,68,4,128,32,34,130,130,192,68,192]
def cert1xMask : Nat := fullMask 22
def cert1xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf01ff,0x70029),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30791f,0x103996),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x39e18,0x18a1c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3c1fe0,0x3815c0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fe000,0x2e4000)]
def cert1xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(1,1,2),(1,1,3),(1,1,4),(1,2,3),(1,2,4),(1,3,4)]
def cert1xW : BT Decor := buildWiresBT 4 cert1xBase cert1xSteps
def cert1xAutoList : List (List (Nat × Nat)) := [[],[(2,6),(5,7)],[(1,2),(6,7)],[(1,2),(2,7),(5,6),(6,7)],[(1,5),(2,6),(5,6),(6,7)],[(1,5),(2,7)],[(1,6),(2,6),(5,7),(6,7)],[(1,6),(2,5)],[(1,7),(5,6)],[(1,7),(2,5),(5,7),(6,7)]]
def cert1xAutos : BT (List (Nat × Nat)) := btOfList 4 cert1xAutoList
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
def cert1xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 4 0,4),some (subcubeFast 2 0,4)]
def cert1xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert1xSliceList
lemma cert1xSlice0 : Slice cert1xR cert1xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert1xSlice1 : Slice cert1xR cert1xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert1xSlice2 : Slice cert1xR cert1xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert1xSlice3 : Slice cert1xR cert1xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert5xR) (qGoal := cert5xG) (by decide +kernel) cert5xBound
lemma cert1xSlice4 : Slice cert1xR cert1xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert6xR) (qGoal := cert6xG) (by decide +kernel) cert6xBound
lemma cert1xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert1xR cert1xG p.1 p.2) cert1xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert1xR cert1xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert1xSlice0) (forall_cons (fun _ h => by cases h; exact cert1xSlice1) (forall_cons (fun _ h => by cases h; exact cert1xSlice2) (forall_cons (fun _ h => by cases h; exact cert1xSlice3) (forall_cons (fun _ h => by cases h; exact cert1xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert1xEmpty : BT (List (List Nat)) := BT.empty
lemma cert1xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG (4 - 1) xs.toFinset) cert1xEmpty := trivial
def cert1xBlock4_0Specs : List PoolSpec := []
def cert1xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock4_0Specs
def cert1xBlock4_0 : List NodeSpec := [([7,0,1,2,4],[],[])]
lemma cert1xBlock4_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock4_0Pools cert1xAutos cert1xEmpty 4 cert1xBlock4_0 = true := by decide +kernel
lemma cert1xBlock4_0Mem : ∀ ns ∈ cert1xBlock4_0, Impossible cert1xG 4 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xEmptyOk cert1xBlock4_0Ok
def cert1xNodes4 : List NodeSpec := cert1xBlock4_0
def cert1xBucket4 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes4
lemma cert1xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 4 xs.toFinset) cert1xBucket4 := buildBucketsBT_of_mem cert1xBlock4_0Mem
def cert1xBlock5_0Specs : List PoolSpec := [(1,[])]
def cert1xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock5_0Specs
def cert1xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0])]
lemma cert1xBlock5_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock5_0Pools cert1xAutos cert1xBucket4 5 cert1xBlock5_0 = true := by decide +kernel
lemma cert1xBlock5_0Mem : ∀ ns ∈ cert1xBlock5_0, Impossible cert1xG 5 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket4Ok cert1xBlock5_0Ok
def cert1xNodes5 : List NodeSpec := cert1xBlock5_0
def cert1xBucket5 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes5
lemma cert1xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 5 xs.toFinset) cert1xBucket5 := buildBucketsBT_of_mem cert1xBlock5_0Mem
def cert1xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[])]
def cert1xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert1xW cert1xR cert1xSlices cert1xBlock6_0Specs
def cert1xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0,1,2,3,4,6,7])]
lemma cert1xBlock6_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock6_0Pools cert1xAutos cert1xBucket5 6 cert1xBlock6_0 = true := by decide +kernel
lemma cert1xBlock6_0Mem : ∀ ns ∈ cert1xBlock6_0, Impossible cert1xG 6 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket5Ok cert1xBlock6_0Ok
def cert1xNodes6 : List NodeSpec := cert1xBlock6_0
def cert1xBucket6 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes6
lemma cert1xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 6 xs.toFinset) cert1xBucket6 := buildBucketsBT_of_mem cert1xBlock6_0Mem
lemma cert1xBound : Lower cert1xR cert1xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert1xBucket6Ok (by decide +kernel)
def cert8xR : List Nat := varsOf 120
def cert8xG : Nat := 0xffffffffff00ff00ff000000ff000000ffffffffff00ff00ff000000ff000000
def cert8xPos : List Nat := [24,24,56,56,72,72,112]
def cert8xNeg : List Nat := [8,16,40,48,8,64,48]
def cert8xMask : Nat := fullMask 7
def cert8xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert8xSteps : List (Nat × Nat × Nat) := []
def cert8xW : BT Decor := buildWiresBT 2 cert8xBase cert8xSteps
def cert8xAutoList : List (List (Nat × Nat)) := [[],[(3,6),(4,5)]]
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
lemma cert8xBound : Lower cert8xR cert8xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,8,72)]) (by decide +kernel) cert8xBucket3Ok (by decide +kernel)
def cert9xR : List Nat := varsOf 184
def cert9xG : Nat := 0xffffffffffff0000ffffffffffff0000ff000000ff000000ff000000ff000000
def cert9xPos : List Nat := [24,24,56,56,144,144,168]
def cert9xNeg : List Nat := [8,16,40,48,16,128,40]
def cert9xMask : Nat := fullMask 7
def cert9xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4f,0x45),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert9xSteps : List (Nat × Nat × Nat) := []
def cert9xW : BT Decor := buildWiresBT 2 cert9xBase cert9xSteps
def cert9xAutoList : List (List (Nat × Nat)) := [[],[(3,5),(4,7)]]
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
lemma cert9xBound : Lower cert9xR cert9xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,128,160),(VAR 7,16,144)]) (by decide +kernel) cert9xBucket3Ok (by decide +kernel)
def cert10xR : List Nat := varsOf 216
def cert10xG : Nat := 0xffffff00ffffff00ffff0000ffff0000ff00ff00ff00ff00ff000000ff000000
def cert10xPos : List Nat := [24,24,72,72,200,200,208]
def cert10xNeg : List Nat := [8,16,8,64,136,192,192]
def cert10xMask : Nat := fullMask 7
def cert10xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert10xSteps : List (Nat × Nat × Nat) := []
def cert10xW : BT Decor := buildWiresBT 2 cert10xBase cert10xSteps
def cert10xAutoList : List (List (Nat × Nat)) := [[],[(3,4),(6,7)]]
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
lemma cert10xBound : Lower cert10xR cert10xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert10xBucket3Ok (by decide +kernel)
def cert11xR : List Nat := varsOf 232
def cert11xG : Nat := 0xffffffffff00ff00ffffffff00000000ffffffffff00ff000000000000000000
def cert11xPos : List Nat := [72,72,96,96,160,168,168,200]
def cert11xNeg : List Nat := [8,64,32,64,32,40,136,136]
def cert11xMask : Nat := fullMask 8
def cert11xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xe3,0xe1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert11xSteps : List (Nat × Nat × Nat) := []
def cert11xW : BT Decor := buildWiresBT 2 cert11xBase cert11xSteps
def cert11xAutoList : List (List (Nat × Nat)) := [[],[(3,7),(5,6)]]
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
lemma cert11xBound : Lower cert11xR cert11xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,32,160)]) (by decide +kernel) cert11xBucket3Ok (by decide +kernel)
def cert12xR : List Nat := varsOf 240
def cert12xG : Nat := 0xffffffffffff0000ffffffffffff0000ffffffff000000000000000000000000
def cert12xPos : List Nat := [96,96,112,112,144,160,160,208]
def cert12xNeg : List Nat := [32,64,48,80,16,32,128,80]
def cert12xMask : Nat := fullMask 8
def cert12xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x9c,0x9c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def cert12xSteps : List (Nat × Nat × Nat) := []
def cert12xW : BT Decor := buildWiresBT 2 cert12xBase cert12xSteps
def cert12xAutoList : List (List (Nat × Nat)) := [[],[(4,6),(5,7)]]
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
lemma cert12xBound : Lower cert12xR cert12xG 4 := lower_of_forestBT (essPairs := [(VAR 4,128,144),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,16,144)]) (by decide +kernel) cert12xBucket3Ok (by decide +kernel)
def cert7xR : List Nat := varsOf 248
def cert7xG : Nat := 0xffffffffffffff00ffffffffffff0000ffffffffff00ff00ff000000ff000000
def cert7xPos : List Nat := [24,24,24,56,56,72,72,72,88,96,96,112,112,144,144,160,168,168,200,200,208,208]
def cert7xNeg : List Nat := [8,16,48,40,48,8,64,80,80,32,64,48,80,16,128,32,40,136,136,192,80,192]
def cert7xMask : Nat := fullMask 22
def cert7xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xf01ff,0x70029),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x30791f,0x103996),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x39e18,0x18a1c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3c1fe0,0x3815c0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fe000,0x2e4000)]
def cert7xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(1,1,2),(1,1,3),(1,1,4),(1,2,3),(1,2,4),(1,3,4)]
def cert7xW : BT Decor := buildWiresBT 4 cert7xBase cert7xSteps
def cert7xAutoList : List (List (Nat × Nat)) := [[],[(4,6),(5,7)],[(3,4),(6,7)],[(3,4),(4,7),(5,6),(6,7)],[(3,5),(4,6),(5,6),(6,7)],[(3,5),(4,7)],[(3,6),(4,6),(5,7),(6,7)],[(3,6),(4,5)],[(3,7),(5,6)],[(3,7),(4,5),(5,7),(6,7)]]
def cert7xAutos : BT (List (Nat × Nat)) := btOfList 4 cert7xAutoList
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
def cert7xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4)]
def cert7xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert7xSliceList
lemma cert7xSlice0 : Slice cert7xR cert7xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert7xSlice1 : Slice cert7xR cert7xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert7xSlice2 : Slice cert7xR cert7xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert10xR) (qGoal := cert10xG) (by decide +kernel) cert10xBound
lemma cert7xSlice3 : Slice cert7xR cert7xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert7xSlice4 : Slice cert7xR cert7xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert12xR) (qGoal := cert12xG) (by decide +kernel) cert12xBound
lemma cert7xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert7xR cert7xG p.1 p.2) cert7xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert7xR cert7xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert7xSlice0) (forall_cons (fun _ h => by cases h; exact cert7xSlice1) (forall_cons (fun _ h => by cases h; exact cert7xSlice2) (forall_cons (fun _ h => by cases h; exact cert7xSlice3) (forall_cons (fun _ h => by cases h; exact cert7xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert7xEmpty : BT (List (List Nat)) := BT.empty
lemma cert7xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG (4 - 1) xs.toFinset) cert7xEmpty := trivial
def cert7xBlock4_0Specs : List PoolSpec := []
def cert7xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock4_0Specs
def cert7xBlock4_0 : List NodeSpec := [([7,0,1,2,4],[],[])]
lemma cert7xBlock4_0Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock4_0Pools cert7xAutos cert7xEmpty 4 cert7xBlock4_0 = true := by decide +kernel
lemma cert7xBlock4_0Mem : ∀ ns ∈ cert7xBlock4_0, Impossible cert7xG 4 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xEmptyOk cert7xBlock4_0Ok
def cert7xNodes4 : List NodeSpec := cert7xBlock4_0
def cert7xBucket4 : BT (List (List Nat)) := buildBucketsBT cert7xW cert7xNodes4
lemma cert7xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG 4 xs.toFinset) cert7xBucket4 := buildBucketsBT_of_mem cert7xBlock4_0Mem
def cert7xBlock5_0Specs : List PoolSpec := [(1,[])]
def cert7xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock5_0Specs
def cert7xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0])]
lemma cert7xBlock5_0Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock5_0Pools cert7xAutos cert7xBucket4 5 cert7xBlock5_0 = true := by decide +kernel
lemma cert7xBlock5_0Mem : ∀ ns ∈ cert7xBlock5_0, Impossible cert7xG 5 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xBucket4Ok cert7xBlock5_0Ok
def cert7xNodes5 : List NodeSpec := cert7xBlock5_0
def cert7xBucket5 : BT (List (List Nat)) := buildBucketsBT cert7xW cert7xNodes5
lemma cert7xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG 5 xs.toFinset) cert7xBucket5 := buildBucketsBT_of_mem cert7xBlock5_0Mem
def cert7xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[])]
def cert7xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert7xW cert7xR cert7xSlices cert7xBlock6_0Specs
def cert7xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0,1,2,3,4,6,7])]
lemma cert7xBlock6_0Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock6_0Pools cert7xAutos cert7xBucket5 6 cert7xBlock6_0 = true := by decide +kernel
lemma cert7xBlock6_0Mem : ∀ ns ∈ cert7xBlock6_0, Impossible cert7xG 6 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xBucket5Ok cert7xBlock6_0Ok
def cert7xNodes6 : List NodeSpec := cert7xBlock6_0
def cert7xBucket6 : BT (List (List Nat)) := buildBucketsBT cert7xW cert7xNodes6
lemma cert7xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG 6 xs.toFinset) cert7xBucket6 := buildBucketsBT_of_mem cert7xBlock6_0Mem
lemma cert7xBound : Lower cert7xR cert7xG 7 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert7xBucket6Ok (by decide +kernel)
def cert14xR : List Nat := varsOf 78
def cert14xG : Nat := 0xffccffccffccffccc0c0c0c0c0c0c0c0ffccffccffccffccc0c0c0c0c0c0c0c0
def cert14xPos : List Nat := [6,6,14,14,66,66,76]
def cert14xNeg : List Nat := [2,4,10,12,2,64,12]
def cert14xMask : Nat := fullMask 7
def cert14xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert14xSteps : List (Nat × Nat × Nat) := []
def cert14xW : BT Decor := buildWiresBT 2 cert14xBase cert14xSteps
def cert14xAutoList : List (List (Nat × Nat)) := [[],[(1,6),(2,3)]]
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
lemma cert14xBound : Lower cert14xR cert14xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,64,72),(VAR 6,2,66)]) (by decide +kernel) cert14xBucket3Ok (by decide +kernel)
def cert13xR : List Nat := varsOf 126
def cert13xG : Nat := 0xffffffffffccffccffc0c0c0ffc0c0c0ffffffffffccffccffc0c0c0ffc0c0c0
def cert13xPos : List Nat := [6,6,14,14,22,22,24,24,26,26,28,28,38,38,56,56,66,66,72,72,76,82,96,96,100,100,112,112]
def cert13xNeg : List Nat := [2,4,10,12,18,20,8,16,10,18,12,20,34,36,40,48,2,64,8,64,12,18,32,64,36,68,48,80]
def cert13xMask : Nat := fullMask 28
def cert13xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x23333f,0x211315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3103c3f,0x3102c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1ccfcc,0x14454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc20cff0,0xc208ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xfc0f000,0x540f000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfff0000,0xa8a0000)]
def cert13xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert13xW : BT Decor := buildWiresBT 3 cert13xBase cert13xSteps
def cert13xAutoList : List (List (Nat × Nat)) := [[],[(1,3),(2,4)]]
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
def cert13xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 8 16,4),some (subcubeFast 6 0,4),some (subcubeFast 2 4,4)]
def cert13xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert13xSliceList
lemma cert13xSlice0 : Slice cert13xR cert13xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert13xSlice1 : Slice cert13xR cert13xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert13xSlice2 : Slice cert13xR cert13xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert13xSlice3 : Slice cert13xR cert13xG (subcubeFast 2 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert13xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert13xR cert13xG p.1 p.2) cert13xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert13xR cert13xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert13xSlice0) (forall_cons (fun _ h => by cases h; exact cert13xSlice1) (forall_cons (fun _ h => by cases h; exact cert13xSlice2) (forall_cons (fun _ h => by cases h; exact cert13xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert13xEmpty : BT (List (List Nat)) := BT.empty
lemma cert13xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert13xG (5 - 1) xs.toFinset) cert13xEmpty := trivial
def cert13xBlock5_0Specs : List PoolSpec := []
def cert13xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert13xW cert13xR cert13xSlices cert13xBlock5_0Specs
def cert13xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert13xBlock5_0Ok : checkNodesBT cert13xW cert13xG cert13xMask cert13xBlock5_0Pools cert13xAutos cert13xEmpty 5 cert13xBlock5_0 = true := by decide +kernel
lemma cert13xBlock5_0Mem : ∀ ns ∈ cert13xBlock5_0, Impossible cert13xG 5 (nodeValsBT cert13xW ns).toFinset := checkNodesBT_mem (by decide) cert13xPairs cert13xWOk (buildPoolsBT_sound cert13xSlicesOk) cert13xAutosOk cert13xEmptyOk cert13xBlock5_0Ok
def cert13xNodes5 : List NodeSpec := cert13xBlock5_0
def cert13xBucket5 : BT (List (List Nat)) := buildBucketsBT cert13xW cert13xNodes5
lemma cert13xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert13xG 5 xs.toFinset) cert13xBucket5 := buildBucketsBT_of_mem cert13xBlock5_0Mem
def cert13xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert13xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert13xW cert13xR cert13xSlices cert13xBlock6_0Specs
def cert13xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert13xBlock6_0Ok : checkNodesBT cert13xW cert13xG cert13xMask cert13xBlock6_0Pools cert13xAutos cert13xBucket5 6 cert13xBlock6_0 = true := by decide +kernel
lemma cert13xBlock6_0Mem : ∀ ns ∈ cert13xBlock6_0, Impossible cert13xG 6 (nodeValsBT cert13xW ns).toFinset := checkNodesBT_mem (by decide) cert13xPairs cert13xWOk (buildPoolsBT_sound cert13xSlicesOk) cert13xAutosOk cert13xBucket5Ok cert13xBlock6_0Ok
def cert13xNodes6 : List NodeSpec := cert13xBlock6_0
def cert13xBucket6 : BT (List (List Nat)) := buildBucketsBT cert13xW cert13xNodes6
lemma cert13xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert13xG 6 xs.toFinset) cert13xBucket6 := buildBucketsBT_of_mem cert13xBlock6_0Mem
lemma cert13xBound : Lower cert13xR cert13xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert13xBucket6Ok (by decide +kernel)
def cert16xR : List Nat := varsOf 150
def cert16xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cert16xPos : List Nat := [6,6,22,22,132,132,146]
def cert16xNeg : List Nat := [2,4,18,20,4,128,18]
def cert16xMask : Nat := fullMask 7
def cert16xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert16xSteps : List (Nat × Nat × Nat) := []
def cert16xW : BT Decor := buildWiresBT 2 cert16xBase cert16xSteps
def cert16xAutoList : List (List (Nat × Nat)) := [[],[(1,4),(2,7)]]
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
def cert16xSliceList : List (Option (Nat × Nat)) := []
def cert16xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert16xSliceList
lemma cert16xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert16xR cert16xG p.1 p.2) cert16xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert16xR cert16xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert16xEmpty : BT (List (List Nat)) := BT.empty
lemma cert16xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert16xG (3 - 1) xs.toFinset) cert16xEmpty := trivial
def cert16xBlock3_0Specs : List PoolSpec := []
def cert16xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert16xW cert16xR cert16xSlices cert16xBlock3_0Specs
def cert16xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert16xBlock3_0Ok : checkNodesBT cert16xW cert16xG cert16xMask cert16xBlock3_0Pools cert16xAutos cert16xEmpty 3 cert16xBlock3_0 = true := by decide +kernel
lemma cert16xBlock3_0Mem : ∀ ns ∈ cert16xBlock3_0, Impossible cert16xG 3 (nodeValsBT cert16xW ns).toFinset := checkNodesBT_mem (by decide) cert16xPairs cert16xWOk (buildPoolsBT_sound cert16xSlicesOk) cert16xAutosOk cert16xEmptyOk cert16xBlock3_0Ok
def cert16xNodes3 : List NodeSpec := cert16xBlock3_0
def cert16xBucket3 : BT (List (List Nat)) := buildBucketsBT cert16xW cert16xNodes3
lemma cert16xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert16xG 3 xs.toFinset) cert16xBucket3 := buildBucketsBT_of_mem cert16xBlock3_0Mem
lemma cert16xBound : Lower cert16xR cert16xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,128,144),(VAR 7,4,132)]) (by decide +kernel) cert16xBucket3Ok (by decide +kernel)
def cert15xR : List Nat := varsOf 190
def cert15xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def cert15xPos : List Nat := [6,6,14,14,22,22,24,24,26,26,28,28,38,38,56,56,132,132,140,144,146,160,160,162,162,168,168]
def cert15xNeg : List Nat := [2,4,10,12,18,20,8,16,10,18,12,20,34,36,40,48,4,128,12,128,18,32,128,34,130,40,136]
def cert15xMask : Nat := fullMask 27
def cert15xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x190333f,0x1901315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73c3f,0x52c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x604cfcc,0x604454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x18cff0,0x108ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert15xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert15xW : BT Decor := buildWiresBT 3 cert15xBase cert15xSteps
def cert15xAutoList : List (List (Nat × Nat)) := [[],[(1,3),(2,4)]]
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
def cert15xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 40 0,4),some (subcubeFast 16 8,4),some (subcubeFast 6 0,4),some (subcubeFast 4 2,4)]
def cert15xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert15xSliceList
lemma cert15xSlice0 : Slice cert15xR cert15xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert15xSlice1 : Slice cert15xR cert15xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert15xSlice2 : Slice cert15xR cert15xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert15xSlice3 : Slice cert15xR cert15xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert15xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert15xR cert15xG p.1 p.2) cert15xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert15xR cert15xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert15xSlice0) (forall_cons (fun _ h => by cases h; exact cert15xSlice1) (forall_cons (fun _ h => by cases h; exact cert15xSlice2) (forall_cons (fun _ h => by cases h; exact cert15xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert15xEmpty : BT (List (List Nat)) := BT.empty
lemma cert15xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert15xG (5 - 1) xs.toFinset) cert15xEmpty := trivial
def cert15xBlock5_0Specs : List PoolSpec := []
def cert15xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert15xW cert15xR cert15xSlices cert15xBlock5_0Specs
def cert15xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert15xBlock5_0Ok : checkNodesBT cert15xW cert15xG cert15xMask cert15xBlock5_0Pools cert15xAutos cert15xEmpty 5 cert15xBlock5_0 = true := by decide +kernel
lemma cert15xBlock5_0Mem : ∀ ns ∈ cert15xBlock5_0, Impossible cert15xG 5 (nodeValsBT cert15xW ns).toFinset := checkNodesBT_mem (by decide) cert15xPairs cert15xWOk (buildPoolsBT_sound cert15xSlicesOk) cert15xAutosOk cert15xEmptyOk cert15xBlock5_0Ok
def cert15xNodes5 : List NodeSpec := cert15xBlock5_0
def cert15xBucket5 : BT (List (List Nat)) := buildBucketsBT cert15xW cert15xNodes5
lemma cert15xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert15xG 5 xs.toFinset) cert15xBucket5 := buildBucketsBT_of_mem cert15xBlock5_0Mem
def cert15xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert15xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert15xW cert15xR cert15xSlices cert15xBlock6_0Specs
def cert15xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert15xBlock6_0Ok : checkNodesBT cert15xW cert15xG cert15xMask cert15xBlock6_0Pools cert15xAutos cert15xBucket5 6 cert15xBlock6_0 = true := by decide +kernel
lemma cert15xBlock6_0Mem : ∀ ns ∈ cert15xBlock6_0, Impossible cert15xG 6 (nodeValsBT cert15xW ns).toFinset := checkNodesBT_mem (by decide) cert15xPairs cert15xWOk (buildPoolsBT_sound cert15xSlicesOk) cert15xAutosOk cert15xBucket5Ok cert15xBlock6_0Ok
def cert15xNodes6 : List NodeSpec := cert15xBlock6_0
def cert15xBucket6 : BT (List (List Nat)) := buildBucketsBT cert15xW cert15xNodes6
lemma cert15xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert15xG 6 xs.toFinset) cert15xBucket6 := buildBucketsBT_of_mem cert15xBlock6_0Mem
lemma cert15xBound : Lower cert15xR cert15xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,128,160),(VAR 7,4,132)]) (by decide +kernel) cert15xBucket6Ok (by decide +kernel)
def cert18xR : List Nat := varsOf 90
def cert18xG : Nat := 0xffccffccffccffccff000000ff000000ffccffccffccffccff000000ff000000
def cert18xPos : List Nat := [24,24,26,26,66,72,72,82]
def cert18xNeg : List Nat := [8,16,10,18,2,8,64,18]
def cert18xMask : Nat := fullMask 8
def cert18xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x9c,0x9c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def cert18xSteps : List (Nat × Nat × Nat) := []
def cert18xW : BT Decor := buildWiresBT 2 cert18xBase cert18xSteps
def cert18xAutoList : List (List (Nat × Nat)) := [[],[(1,4),(3,6)]]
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
lemma cert18xBound : Lower cert18xR cert18xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66)]) (by decide +kernel) cert18xBucket3Ok (by decide +kernel)
def cert19xR : List Nat := varsOf 156
def cert19xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0ff000000ff000000ff000000ff000000
def cert19xPos : List Nat := [24,24,28,28,132,140,144,144]
def cert19xNeg : List Nat := [8,16,12,20,4,12,16,128]
def cert19xMask : Nat := fullMask 8
def cert19xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert19xSteps : List (Nat × Nat × Nat) := []
def cert19xW : BT Decor := buildWiresBT 2 cert19xBase cert19xSteps
def cert19xAutoList : List (List (Nat × Nat)) := [[],[(2,3),(4,7)]]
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
def cert19xSliceList : List (Option (Nat × Nat)) := []
def cert19xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert19xSliceList
lemma cert19xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert19xR cert19xG p.1 p.2) cert19xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert19xR cert19xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert19xEmpty : BT (List (List Nat)) := BT.empty
lemma cert19xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert19xG (3 - 1) xs.toFinset) cert19xEmpty := trivial
def cert19xBlock3_0Specs : List PoolSpec := []
def cert19xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert19xW cert19xR cert19xSlices cert19xBlock3_0Specs
def cert19xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert19xBlock3_0Ok : checkNodesBT cert19xW cert19xG cert19xMask cert19xBlock3_0Pools cert19xAutos cert19xEmpty 3 cert19xBlock3_0 = true := by decide +kernel
lemma cert19xBlock3_0Mem : ∀ ns ∈ cert19xBlock3_0, Impossible cert19xG 3 (nodeValsBT cert19xW ns).toFinset := checkNodesBT_mem (by decide) cert19xPairs cert19xWOk (buildPoolsBT_sound cert19xSlicesOk) cert19xAutosOk cert19xEmptyOk cert19xBlock3_0Ok
def cert19xNodes3 : List NodeSpec := cert19xBlock3_0
def cert19xBucket3 : BT (List (List Nat)) := buildBucketsBT cert19xW cert19xNodes3
lemma cert19xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert19xG 3 xs.toFinset) cert19xBucket3 := buildBucketsBT_of_mem cert19xBlock3_0Mem
lemma cert19xBound : Lower cert19xR cert19xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 3,16,24),(VAR 4,8,24),(VAR 7,4,132)]) (by decide +kernel) cert19xBucket3Ok (by decide +kernel)
def cert17xR : List Nat := varsOf 222
def cert17xG : Nat := 0xfffffffcfffffffcfffff0f0fffff0f0ffccffccffccffccffc0c0c0ffc0c0c0
def cert17xPos : List Nat := [6,6,6,6,14,14,22,22,24,24,26,26,28,28,66,66,72,72,76,82,132,132,140,144,146,194,194,196,196,200,208]
def cert17xNeg : List Nat := [2,4,12,20,10,12,18,20,8,16,10,18,12,20,2,64,8,64,12,18,4,128,12,128,18,130,192,68,192,192,192]
def cert17xMask : Nat := fullMask 31
def cert17xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x708ccff,0x3084c51),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x187430ff,0x85430ae),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x20473f30,0x451534),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x41883fc0,0x1082ac8),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e0fc000,0x7c028000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff00000,0x76a00000)]
def cert17xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(1,1,2),(1,1,3),(1,1,4),(1,2,5),(1,3,4),(1,4,5)]
def cert17xW : BT Decor := buildWiresBT 4 cert17xBase cert17xSteps
def cert17xAutoList : List (List (Nat × Nat)) := [[],[(2,6),(3,7)],[(1,2),(3,4),(6,7)],[(1,2),(2,7),(3,6),(4,6),(6,7)],[(1,3),(2,4)],[(1,3),(2,6),(3,7),(4,6)],[(1,4),(2,3),(6,7)],[(1,4),(2,7),(3,6)],[(1,6),(2,6),(3,4),(4,7),(6,7)],[(1,6),(2,3),(4,7)],[(1,7),(4,6)],[(1,7),(2,4),(3,7),(4,6)]]
def cert17xAutos : BT (List (Nat × Nat)) := btOfList 4 cert17xAutoList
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
def cert17xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 144 0,4),some (subcubeFast 132 0,4),some (subcubeFast 72 0,4),some (subcubeFast 66 0,4),some (subcubeFast 24 0,4),some (subcubeFast 6 0,4)]
def cert17xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert17xSliceList
lemma cert17xSlice0 : Slice cert17xR cert17xG (subcubeFast 144 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert17xSlice1 : Slice cert17xR cert17xG (subcubeFast 132 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert17xSlice2 : Slice cert17xR cert17xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert17xSlice3 : Slice cert17xR cert17xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert19xR) (qGoal := cert19xG) (by decide +kernel) cert19xBound
lemma cert17xSlice4 : Slice cert17xR cert17xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert17xSlice5 : Slice cert17xR cert17xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert10xR) (qGoal := cert10xG) (by decide +kernel) cert10xBound
lemma cert17xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert17xR cert17xG p.1 p.2) cert17xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert17xR cert17xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert17xSlice0) (forall_cons (fun _ h => by cases h; exact cert17xSlice1) (forall_cons (fun _ h => by cases h; exact cert17xSlice2) (forall_cons (fun _ h => by cases h; exact cert17xSlice3) (forall_cons (fun _ h => by cases h; exact cert17xSlice4) (forall_cons (fun _ h => by cases h; exact cert17xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert17xEmpty : BT (List (List Nat)) := BT.empty
lemma cert17xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert17xG (5 - 1) xs.toFinset) cert17xEmpty := trivial
def cert17xBlock5_0Specs : List PoolSpec := []
def cert17xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert17xW cert17xR cert17xSlices cert17xBlock5_0Specs
def cert17xBlock5_0 : List NodeSpec := [([7,0,1,2,3,5],[],[])]
lemma cert17xBlock5_0Ok : checkNodesBT cert17xW cert17xG cert17xMask cert17xBlock5_0Pools cert17xAutos cert17xEmpty 5 cert17xBlock5_0 = true := by decide +kernel
lemma cert17xBlock5_0Mem : ∀ ns ∈ cert17xBlock5_0, Impossible cert17xG 5 (nodeValsBT cert17xW ns).toFinset := checkNodesBT_mem (by decide) cert17xPairs cert17xWOk (buildPoolsBT_sound cert17xSlicesOk) cert17xAutosOk cert17xEmptyOk cert17xBlock5_0Ok
def cert17xNodes5 : List NodeSpec := cert17xBlock5_0
def cert17xBucket5 : BT (List (List Nat)) := buildBucketsBT cert17xW cert17xNodes5
lemma cert17xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert17xG 5 xs.toFinset) cert17xBucket5 := buildBucketsBT_of_mem cert17xBlock5_0Mem
def cert17xBlock6_0Specs : List PoolSpec := [(2,[])]
def cert17xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert17xW cert17xR cert17xSlices cert17xBlock6_0Specs
def cert17xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,3,8,4,5],[],[])]
lemma cert17xBlock6_0Ok : checkNodesBT cert17xW cert17xG cert17xMask cert17xBlock6_0Pools cert17xAutos cert17xBucket5 6 cert17xBlock6_0 = true := by decide +kernel
lemma cert17xBlock6_0Mem : ∀ ns ∈ cert17xBlock6_0, Impossible cert17xG 6 (nodeValsBT cert17xW ns).toFinset := checkNodesBT_mem (by decide) cert17xPairs cert17xWOk (buildPoolsBT_sound cert17xSlicesOk) cert17xAutosOk cert17xBucket5Ok cert17xBlock6_0Ok
def cert17xNodes6 : List NodeSpec := cert17xBlock6_0
def cert17xBucket6 : BT (List (List Nat)) := buildBucketsBT cert17xW cert17xNodes6
lemma cert17xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert17xG 6 xs.toFinset) cert17xBucket6 := buildBucketsBT_of_mem cert17xBlock6_0Mem
def cert17xBlock7_0Specs : List PoolSpec := [(2,[]),(0,[]),(5,[]),(1,[]),(3,[]),(4,[])]
def cert17xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert17xW cert17xR cert17xSlices cert17xBlock7_0Specs
def cert17xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0,1,2,3,8,10])]
lemma cert17xBlock7_0Ok : checkNodesBT cert17xW cert17xG cert17xMask cert17xBlock7_0Pools cert17xAutos cert17xBucket6 7 cert17xBlock7_0 = true := by decide +kernel
lemma cert17xBlock7_0Mem : ∀ ns ∈ cert17xBlock7_0, Impossible cert17xG 7 (nodeValsBT cert17xW ns).toFinset := checkNodesBT_mem (by decide) cert17xPairs cert17xWOk (buildPoolsBT_sound cert17xSlicesOk) cert17xAutosOk cert17xBucket6Ok cert17xBlock7_0Ok
def cert17xNodes7 : List NodeSpec := cert17xBlock7_0
def cert17xBucket7 : BT (List (List Nat)) := buildBucketsBT cert17xW cert17xNodes7
lemma cert17xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert17xG 7 xs.toFinset) cert17xBucket7 := buildBucketsBT_of_mem cert17xBlock7_0Mem
lemma cert17xBound : Lower cert17xR cert17xG 8 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert17xBucket7Ok (by decide +kernel)
def cert20xR := varsOf 252
def cert20xG : Nat := 0xfffffffffffffffffffffffffffff0f0fffffffffffffffffff0f0f0fff0f0f0
lemma cert20xBound : Lower cert20xR cert20xG 6 := lift_of (z := 68) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 6,0,64)]) (by decide +kernel) cert9xBound
def cert21xR := varsOf 250
def cert21xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffccffccffccccccffcccccc
lemma cert21xBound : Lower cert21xR cert21xG 6 := lift_of (z := 130) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 7,0,128)]) (by decide +kernel) cert8xBound
def cert22xR := varsOf 246
def cert22xG : Nat := 0xfffffffffffffffffffffffffffff0f0ffffffffffffffffffffc0c0ffffc0c0
lemma cert22xBound : Lower cert22xR cert22xG 6 := lift_of (z := 80) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 6,0,64)]) (by decide +kernel) cert3xBound
def cert23xR := varsOf 238
def cert23xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffccffccffc0ffc0ffc0ffc0
lemma cert23xBound : Lower cert23xR cert23xG 6 := lift_of (z := 136) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 7,0,128)]) (by decide +kernel) cert2xBound
def cert0xR : List Nat := varsOf 254
def cert0xG : Nat := 0xfffffffffffffffcfffffffffffff0f0ffffffffffccffccffc0c0c0ffc0c0c0
def cert0xPos : List Nat := [6,6,6,6,6,6,6,14,14,14,14,22,22,22,22,24,24,24,24,26,26,28,38,38,38,38,38,46,54,56,56,58,58,60,60,66,66,66,66,66,66,66,66,70,70,70,72,72,72,72,72,72,74,76,76,82,82,82,88,96,96,96,96,96,96,98,98,98,100,100,104,112,112,116,116,132,132,132,132,132,132,132,132,134,134,140,140,144,144,144,144,146,146,146,148,152,160,160,160,160,160,160,160,162,162,164,168,168,170,170,178,194,194,194,196,196,196,200,200,200,202,208,208,224,224,224,224]
def cert0xNeg : List Nat := [0,2,4,12,20,36,68,2,10,12,68,2,18,20,84,8,16,40,80,10,18,12,2,4,34,36,68,44,52,40,48,42,50,44,52,0,2,10,18,34,64,130,192,2,4,68,0,8,10,40,64,136,10,12,68,2,18,80,80,32,34,48,64,80,128,2,34,64,36,68,40,48,80,52,84,0,4,12,20,36,68,128,192,4,130,4,12,0,16,18,128,18,50,130,20,136,0,32,34,42,128,130,192,42,130,36,42,136,42,138,50,2,130,192,4,68,192,136,138,192,138,80,192,32,64,128,192]
def cert0xMask : Nat := fullMask 127
def cert0xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x103f1803818000e03903ff99fd87fff,0x141f5ac3a10000611910af181581982),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1c0200407ffe30006038061fe07fff,0xc02004069f630006030061ea0667c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1e03c0080600040047fc007e83f8780,0x1603c8880402040003b8022a82a8308),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x6004000ff80078007800007f03ff800,0x20040005b004780a700004550157010),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78007fff000007fff8000007ffc00000,0x800568e100082d438020087fb020020),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fff8000000007fffffffff800000000,0x569a004000050528c644250004044440),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffffffffffff8000000000000000000,0x65f32970a41600010008060000000000)]
def cert0xSteps : List (Nat × Nat × Nat) := [(1,0,2),(1,0,5),(1,2,5),(1,2,6),(2,7,4),(2,8,6),(1,0,6),(0,7,5),(1,1,14),(0,15,13),(1,5,6),(1,14,3),(1,14,4),(3,5,6),(3,20,7),(3,5,13),(1,7,4),(1,4,5),(3,4,6),(3,25,23),(0,23,5),(2,23,5),(2,23,6),(1,11,5),(2,11,5),(1,11,6),(2,11,6),(3,14,7),(1,14,6),(3,14,6),(1,7,5),(3,4,37),(2,37,6),(1,34,4),(1,34,6),(2,34,6),(1,42,4),(2,5,6),(0,7,6),(3,45,7),(1,7,6),(3,1,47),(3,3,47),(3,4,47),(3,5,47),(3,46,4),(1,46,5),(0,7,24),(3,4,5),(3,55,7),(1,4,6),(0,7,57),(3,25,7),(0,5,6),(2,7,60),(0,7,17),(3,4,17),(1,44,1),(3,44,7),(1,44,3),(1,21,4),(1,0,3),(1,3,5),(2,68,4),(0,68,5),(1,1,71),(0,72,13),(3,20,68),(1,68,4),(2,75,5),(2,75,6),(1,70,5),(2,70,5),(1,70,6),(2,70,6),(3,71,68),(1,68,5),(3,2,83),(3,4,83),(2,83,6),(1,82,4),(1,82,6),(2,82,6),(1,89,4),(0,68,6),(2,68,6),(1,68,6),(0,68,24),(3,55,68),(2,68,60),(0,68,17),(3,44,68),(1,0,4),(3,2,99),(1,3,4),(3,3,99),(1,102,2),(0,99,5),(1,1,104),(0,105,13),(1,2,104),(1,3,104),(3,20,99),(1,100,5),(1,100,6),(0,99,9),(3,2,5),(1,113,4),(3,113,99),(3,3,10),(3,4,10),(0,99,10),(3,2,6),(3,119,99),(3,0,101),(1,3,6),(1,104,6),(3,99,5),(1,99,6),(2,99,6),(1,101,5),(2,101,5),(1,102,5),(1,102,6),(3,2,69),(2,99,5),(0,99,69),(3,3,5),(1,134,4),(3,134,99),(3,4,122),(0,99,122),(3,3,6),(3,139,99),(3,0,24),(3,3,24),(1,25,3),(1,25,5),(1,124,25),(0,99,17),(3,104,6),(1,99,5),(2,148,6),(1,132,6),(2,132,6),(0,99,6),(1,2,152),(3,1,125),(3,5,125),(1,126,5),(1,4,60),(2,99,60),(1,44,4),(3,44,99),(1,20,2),(1,2,4),(3,2,8),(1,163,4),(1,163,6),(3,4,165),(0,8,10),(3,119,8),(3,3,8),(1,169,4),(1,169,6),(0,8,122),(3,139,8),(3,4,8),(1,174,6),(2,174,6),(0,8,57),(3,25,8),(0,8,6),(1,8,6),(3,1,180),(3,4,180),(1,12,4),(3,0,5),(1,184,2),(2,185,4),(2,185,6),(1,184,3),(3,2,188),(2,188,4),(2,188,6),(1,184,4),(1,192,6),(2,192,6),(1,184,6),(0,4,195),(3,184,10),(1,119,184),(1,139,184),(2,199,4),(3,184,57),(1,25,184),(3,1,13),(3,2,13),(3,3,13),(3,4,13),(0,5,13),(1,203,2),(2,208,3),(1,203,3),(1,203,4),(1,203,5),(3,4,212),(3,203,5),(1,214,3),(1,44,203),(1,204,4),(1,204,5),(0,69,13),(1,134,6),(3,134,13),(1,205,4),(1,205,5),(3,4,223),(0,24,13),(3,24,13),(1,55,6),(3,55,13),(1,206,5),(3,0,17),(0,4,17),(3,20,13),(1,22,0),(1,22,4),(3,0,6),(1,235,2),(2,236,4),(2,236,5),(1,235,3),(2,239,4),(2,239,5),(1,235,4),(1,242,5),(2,242,5),(1,235,5),(3,4,245),(1,134,235),(3,235,24),(1,55,235),(3,235,17),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(3,1,5),(1,1,6),(3,1,6),(1,141,6),(1,1,24),(3,0,259),(3,4,259),(3,5,259),(3,1,24),(1,263,6),(1,2,24),(3,2,24),(0,24,6),(2,24,6),(1,20,4),(1,20,24),(3,44,24),(3,267,270),(3,5,270),(3,24,6),(1,274,0),(1,274,2),(1,55,0),(2,277,6),(1,55,1),(3,0,279),(2,279,6),(1,55,2),(1,55,3),(1,25,1),(3,55,17),(3,25,17),(1,0,60),(3,4,287),(1,1,60),(1,2,60),(1,3,60),(3,231,180),(3,63,180),(1,230,4),(1,1,17),(3,1,17),(1,2,17),(3,2,17),(1,3,17),(3,3,17),(1,63,0),(2,301,1),(2,63,0),(1,63,1),(2,63,1),(1,63,2),(2,63,2),(1,63,3),(2,63,3),(1,44,0),(2,310,4),(2,64,4),(3,0,64),(2,64,2),(1,314,3),(2,64,3),(2,64,6),(1,44,2)]
def cert0xW : BT Decor := buildWiresBT 9 cert0xBase cert0xSteps
def cert0xAutoList : List (List (Nat × Nat)) := [[],[(1,2),(3,4),(6,7)],[(1,3),(2,4)],[(1,4),(2,3),(6,7)]]
def cert0xAutos : BT (List (Nat × Nat)) := btOfList 2 cert0xAutoList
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
def cert0xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 24 0,7),some (subcubeFast 6 0,7),some (subcubeFast 128 0,7),some (subcubeFast 64 0,7),some (subcubeFast 32 0,8),some (subcubeFast 0 2,6),some (subcubeFast 0 4,6),some (subcubeFast 0 8,6),some (subcubeFast 0 16,6)]
def cert0xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert0xSliceList
lemma cert0xSlice0 : Slice cert0xR cert0xG (subcubeFast 24 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert1xR) (qGoal := cert1xG) (by decide +kernel) cert1xBound
lemma cert0xSlice1 : Slice cert0xR cert0xG (subcubeFast 6 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert0xSlice2 : Slice cert0xR cert0xG (subcubeFast 128 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert13xR) (qGoal := cert13xG) (by decide +kernel) cert13xBound
lemma cert0xSlice3 : Slice cert0xR cert0xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert0xSlice4 : Slice cert0xR cert0xG (subcubeFast 32 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert0xSlice5 : Slice cert0xR cert0xG (subcubeFast 0 2) 6 := slice_fast_direct (zDead := 0) (qRoots := cert20xR) (qGoal := cert20xG) (by decide +kernel) cert20xBound
lemma cert0xSlice6 : Slice cert0xR cert0xG (subcubeFast 0 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert21xR) (qGoal := cert21xG) (by decide +kernel) cert21xBound
lemma cert0xSlice7 : Slice cert0xR cert0xG (subcubeFast 0 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert22xR) (qGoal := cert22xG) (by decide +kernel) cert22xBound
lemma cert0xSlice8 : Slice cert0xR cert0xG (subcubeFast 0 16) 6 := slice_fast_direct (zDead := 0) (qRoots := cert23xR) (qGoal := cert23xG) (by decide +kernel) cert23xBound
lemma cert0xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert0xR cert0xG p.1 p.2) cert0xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert0xR cert0xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert0xSlice0) (forall_cons (fun _ h => by cases h; exact cert0xSlice1) (forall_cons (fun _ h => by cases h; exact cert0xSlice2) (forall_cons (fun _ h => by cases h; exact cert0xSlice3) (forall_cons (fun _ h => by cases h; exact cert0xSlice4) (forall_cons (fun _ h => by cases h; exact cert0xSlice5) (forall_cons (fun _ h => by cases h; exact cert0xSlice6) (forall_cons (fun _ h => by cases h; exact cert0xSlice7) (forall_cons (fun _ h => by cases h; exact cert0xSlice8) (fun _ h => (List.not_mem_nil h).elim))))))))))
def cert0xEmpty : BT (List (List Nat)) := BT.empty
lemma cert0xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG (5 - 1) xs.toFinset) cert0xEmpty := trivial
def cert0xBlock5_0Specs : List PoolSpec := [(0,[(1,0,4),(0,99,5)])]
def cert0xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock5_0Specs
def cert0xBlock5_0 : List NodeSpec := [([0,1,2,101,69,123],[],[]),([0,1,107,101,69,6],[0],[]),([1,2,3,19,13,17],[],[]),([1,2,18,4,13,17],[],[]),([2,16,3,4,5,6],[],[]),([2,15,3,4,13,17],[],[]),([2,3,4,106,5,6],[],[])]
lemma cert0xBlock5_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock5_0Pools cert0xAutos cert0xEmpty 5 cert0xBlock5_0 = true := by decide +kernel
lemma cert0xBlock5_0Mem : ∀ ns ∈ cert0xBlock5_0, Impossible cert0xG 5 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xEmptyOk cert0xBlock5_0Ok
def cert0xNodes5 : List NodeSpec := cert0xBlock5_0
def cert0xBucket5 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes5
lemma cert0xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 5 xs.toFinset) cert0xBucket5 := buildBucketsBT_of_mem cert0xBlock5_0Mem
def cert0xBlock6_0Specs : List PoolSpec := []
def cert0xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock6_0Specs
def cert0xBlock6_0 : List NodeSpec := [([272,0,1,2,3,4,5],[],[]),([200,0,1,2,3,5,6],[],[]),([55,206,0,1,2,3,17],[],[]),([224,0,1,2,3,5,6],[],[]),([213,203,0,2,3,5,6],[],[]),([25,0,1,2,3,285,17],[],[]),([25,0,1,2,3,146,5],[],[]),([25,0,1,2,3,27,6],[],[]),([25,0,1,2,3,5,123],[],[]),([25,0,1,3,107,5,6],[],[]),([166,0,1,2,3,5,6],[],[]),([145,0,1,2,3,5,6],[],[])]
lemma cert0xBlock6_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock6_0Pools cert0xAutos cert0xBucket5 6 cert0xBlock6_0 = true := by decide +kernel
lemma cert0xBlock6_0Mem : ∀ ns ∈ cert0xBlock6_0, Impossible cert0xG 6 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket5Ok cert0xBlock6_0Ok
def cert0xBlock6_1Specs : List PoolSpec := []
def cert0xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock6_1Specs
def cert0xBlock6_1 : List NodeSpec := [([63,302,0,2,3,5,6],[],[]),([63,203,0,2,3,5,6],[],[]),([63,181,0,2,3,5,6],[],[]),([63,0,1,2,3,285,6],[],[]),([63,0,1,2,3,5,267],[],[]),([63,0,1,2,3,5,6],[],[]),([292,0,1,2,3,5,6],[],[]),([209,203,0,2,4,5,6],[],[]),([116,203,0,2,4,5,6],[],[]),([189,1,3,4,5,6,13],[],[]),([131,203,0,3,4,5,6],[],[]),([203,0,2,66,4,5,6],[],[])]
lemma cert0xBlock6_1Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock6_1Pools cert0xAutos cert0xBucket5 6 cert0xBlock6_1 = true := by decide +kernel
lemma cert0xBlock6_1Mem : ∀ ns ∈ cert0xBlock6_1, Impossible cert0xG 6 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket5Ok cert0xBlock6_1Ok
def cert0xBlock6_2Specs : List PoolSpec := [(0,[(1,0,4),(0,99,5)])]
def cert0xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock6_2Specs
def cert0xBlock6_2 : List NodeSpec := [([203,0,2,215,4,5,6],[],[]),([181,0,2,3,231,5,6],[],[]),([216,0,2,3,4,5,6],[],[]),([0,1,2,3,293,5,6],[],[]),([0,1,2,3,43,5,6],[],[]),([0,1,2,3,90,5,6],[],[]),([0,1,2,3,26,5,6],[],[]),([0,1,2,3,99,24,123],[],[]),([0,1,2,3,67,5,6],[],[]),([0,1,2,3,101,5,123],[],[0]),([0,1,2,104,101,69,6],[0],[0]),([0,1,3,107,101,5,6],[],[0])]
lemma cert0xBlock6_2Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock6_2Pools cert0xAutos cert0xBucket5 6 cert0xBlock6_2 = true := by decide +kernel
lemma cert0xBlock6_2Mem : ∀ ns ∈ cert0xBlock6_2, Impossible cert0xG 6 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket5Ok cert0xBlock6_2Ok
def cert0xBlock6_3Specs : List PoolSpec := [(1,[(0,7,5),(1,14,4)]),(1,[(0,99,5),(1,2,104)])]
def cert0xBlock6_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock6_3Specs
def cert0xBlock6_3 : List NodeSpec := [([0,64,2,315,4,5,6],[],[]),([1,2,14,3,4,13,17],[],[0]),([1,2,21,3,4,5,13],[],[]),([1,2,3,74,4,5,13],[],[]),([1,2,3,4,109,5,13],[],[]),([1,2,3,99,24,13,17],[],[]),([1,2,3,19,5,6,13],[0],[0]),([1,2,68,4,69,13,17],[],[]),([1,2,18,4,5,6,13],[],[0]),([1,2,4,108,5,6,13],[],[]),([1,103,3,4,5,6,13],[],[]),([1,3,4,107,5,6,13],[1],[])]
lemma cert0xBlock6_3Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock6_3Pools cert0xAutos cert0xBucket5 6 cert0xBlock6_3 = true := by decide +kernel
lemma cert0xBlock6_3Mem : ∀ ns ∈ cert0xBlock6_3, Impossible cert0xG 6 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket5Ok cert0xBlock6_3Ok
def cert0xBlock6_4Specs : List PoolSpec := []
def cert0xBlock6_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock6_4Specs
def cert0xBlock6_4 : List NodeSpec := [([2,15,3,4,5,6,13],[],[0]),([2,3,72,4,5,6,13],[],[1]),([2,3,4,105,5,6,13],[],[0])]
lemma cert0xBlock6_4Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock6_4Pools cert0xAutos cert0xBucket5 6 cert0xBlock6_4 = true := by decide +kernel
lemma cert0xBlock6_4Mem : ∀ ns ∈ cert0xBlock6_4, Impossible cert0xG 6 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket5Ok cert0xBlock6_4Ok
def cert0xNodes6 : List NodeSpec := cert0xBlock6_0 ++ cert0xBlock6_1 ++ cert0xBlock6_2 ++ cert0xBlock6_3 ++ cert0xBlock6_4
def cert0xBucket6 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes6
lemma cert0xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 6 xs.toFinset) cert0xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert0xBlock6_0Mem cert0xBlock6_1Mem) cert0xBlock6_2Mem) cert0xBlock6_3Mem) cert0xBlock6_4Mem)
def cert0xBlock7_0Specs : List PoolSpec := [(3,[]),(1,[]),(4,[])]
def cert0xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_0Specs
def cert0xBlock7_0 : List NodeSpec := [([42,0,1,2,3,4,5,6],[2],[0]),([89,0,1,2,3,4,5,6],[2],[0]),([151,0,1,2,3,4,5,6],[1,2],[]),([33,0,1,2,3,4,5,6],[],[0]),([176,0,1,2,3,4,5,6],[],[]),([278,0,1,2,3,4,5,6],[1],[]),([281,0,1,2,3,4,5,6],[0],[]),([187,0,1,2,3,4,5,6],[],[]),([46,0,1,2,3,52,5,6],[],[0]),([46,0,1,2,3,4,5,6],[2],[0]),([46,0,1,2,3,26,5,6],[2],[]),([191,0,1,2,3,4,5,6],[0],[])]
lemma cert0xBlock7_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_0Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_0 = true := by decide +kernel
lemma cert0xBlock7_0Mem : ∀ ns ∈ cert0xBlock7_0, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_0Ok
def cert0xBlock7_1Specs : List PoolSpec := [(5,[]),(1,[]),(0,[(1,0,6),(3,1,13)])]
def cert0xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_1Specs
def cert0xBlock7_1 : List NodeSpec := [([194,0,1,2,3,4,5,6],[],[]),([126,25,0,1,2,3,99,5],[],[]),([126,0,1,2,3,4,5,6],[1],[]),([126,0,1,2,3,101,5,6],[],[]),([29,0,1,2,3,4,5,6],[],[0]),([44,34,0,1,2,3,4,6],[],[]),([44,22,0,1,2,3,4,6],[],[]),([44,263,0,1,2,3,4,6],[],[]),([44,203,0,2,3,4,5,6],[1,2],[0]),([44,0,1,2,3,99,24,6],[],[]),([12,20,0,1,2,3,4,5],[0],[]),([12,0,1,2,3,4,5,6],[],[])]
lemma cert0xBlock7_1Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_1Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_1 = true := by decide +kernel
lemma cert0xBlock7_1Mem : ∀ ns ∈ cert0xBlock7_1, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_1Ok
def cert0xBlock7_2Specs : List PoolSpec := [(4,[]),(0,[])]
def cert0xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock7_2Specs
def cert0xBlock7_2 : List NodeSpec := [([12,0,1,2,3,4,5,17],[1],[]),([12,1,2,7,3,4,5,6],[],[]),([12,1,2,3,4,99,5,6],[0],[]),([39,0,1,2,3,4,5,6],[],[]),([86,0,1,2,3,4,5,6],[],[]),([268,274,0,1,2,3,4,5],[],[0]),([268,20,0,1,2,3,4,5],[],[]),([268,0,1,2,3,4,5,6],[],[]),([268,0,1,2,3,4,5,17],[1],[]),([268,0,1,2,3,4,5,270],[1],[]),([268,0,1,2,3,4,24,17],[],[]),([149,0,1,2,3,4,5,6],[],[])]
lemma cert0xBlock7_2Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_2Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_2 = true := by decide +kernel
lemma cert0xBlock7_2Mem : ∀ ns ∈ cert0xBlock7_2, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_2Ok
def cert0xBlock7_3Specs : List PoolSpec := [(2,[]),(4,[(1,0,2),(2,7,5)])]
def cert0xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock7_3Specs
def cert0xBlock7_3 : List NodeSpec := [([31,0,1,2,3,4,5,6],[],[]),([79,0,1,2,3,4,5,6],[],[]),([226,0,1,2,3,4,5,6],[0],[]),([238,0,1,2,3,4,5,6],[0],[]),([34,0,1,2,3,4,5,6],[],[]),([34,0,1,2,3,4,6,17],[0,1],[]),([61,0,1,2,3,4,5,6],[],[]),([241,0,1,2,3,4,5,6],[],[]),([82,0,1,2,3,4,5,6],[],[]),([96,0,1,2,3,4,5,6],[],[]),([244,0,1,2,3,4,5,6],[],[]),([132,134,0,1,2,3,4,6],[],[])]
lemma cert0xBlock7_3Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_3Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_3 = true := by decide +kernel
lemma cert0xBlock7_3Mem : ∀ ns ∈ cert0xBlock7_3, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_3Ok
def cert0xBlock7_4Specs : List PoolSpec := [(1,[]),(0,[]),(0,[(1,0,4),(2,99,5)])]
def cert0xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_4Specs
def cert0xBlock7_4 : List NodeSpec := [([132,0,1,2,3,4,5,6],[],[]),([132,0,1,2,3,4,69,6],[2],[]),([132,0,1,2,3,4,24,6],[1],[]),([132,0,1,2,3,99,24,6],[],[]),([158,0,1,2,3,4,5,6],[],[]),([262,0,1,2,3,4,24,6],[1],[]),([28,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,4,6],[],[]),([76,0,1,2,3,4,5,6],[],[]),([20,206,0,1,2,3,4,5],[],[]),([20,204,0,1,2,3,4,5],[],[]),([20,203,0,2,3,4,5,13],[0],[])]
lemma cert0xBlock7_4Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_4Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_4 = true := by decide +kernel
lemma cert0xBlock7_4Mem : ∀ ns ∈ cert0xBlock7_4, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_4Ok
def cert0xBlock7_5Specs : List PoolSpec := [(5,[]),(2,[]),(0,[])]
def cert0xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_5Specs
def cert0xBlock7_5 : List NodeSpec := [([20,0,1,2,3,4,5,47],[],[]),([20,0,1,2,3,4,5,125],[],[]),([20,1,2,7,3,4,5,13],[],[0]),([20,1,2,3,68,4,5,13],[],[0]),([20,1,2,3,4,99,5,13],[],[0]),([22,203,0,2,3,4,5,6],[0],[]),([22,0,1,2,3,4,5,6],[1],[]),([22,0,1,2,3,4,6,17],[2],[]),([22,0,1,2,3,4,13,17],[],[]),([22,233,1,2,3,4,5,6],[],[]),([22,1,2,7,3,4,5,6],[],[]),([22,1,2,3,4,99,5,6],[],[])]
lemma cert0xBlock7_5Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_5Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_5 = true := by decide +kernel
lemma cert0xBlock7_5Mem : ∀ ns ∈ cert0xBlock7_5, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_5Ok
def cert0xBlock7_6Specs : List PoolSpec := [(3,[]),(0,[])]
def cert0xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock7_6Specs
def cert0xBlock7_6 : List NodeSpec := [([51,0,1,2,3,4,5,6],[],[]),([273,0,1,2,3,4,24,6],[1],[]),([155,0,1,2,3,4,5,6],[],[]),([124,25,0,1,2,3,5,6],[],[0]),([124,0,1,2,3,101,5,6],[1],[]),([303,63,0,1,2,3,5,6],[],[]),([147,0,1,2,3,4,99,5],[],[]),([311,0,1,2,3,4,5,6],[],[]),([312,0,1,2,3,4,5,6],[0],[]),([312,0,64,2,3,4,5,6],[],[]),([186,0,1,2,3,4,5,6],[],[]),([237,0,1,2,3,4,5,6],[],[])]
lemma cert0xBlock7_6Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_6Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_6 = true := by decide +kernel
lemma cert0xBlock7_6Mem : ∀ ns ∈ cert0xBlock7_6, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_6Ok
def cert0xBlock7_7Specs : List PoolSpec := [(5,[]),(1,[(2,7,4)]),(3,[(3,4,6)]),(4,[(1,5,6)]),(2,[(3,4,5)])]
def cert0xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock7_7Specs
def cert0xBlock7_7 : List NodeSpec := [([11,1,2,3,4,5,8,6],[],[]),([11,1,2,3,4,5,6,13],[1],[]),([190,0,1,2,3,4,5,6],[],[]),([240,0,1,2,3,4,5,6],[],[]),([70,1,2,3,4,5,6,13],[],[]),([55,25,0,1,2,3,17],[2,4],[0,1]),([55,206,0,1,2,3,5,6],[0],[0]),([55,63,0,1,2,3,6,17],[3],[0]),([55,203,0,2,3,4,5,6],[],[]),([55,235,0,1,2,3,4,17],[],[]),([55,0,1,2,3,4,245,6],[],[]),([55,0,1,2,3,4,13,17],[],[0])]
lemma cert0xBlock7_7Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_7Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_7 = true := by decide +kernel
lemma cert0xBlock7_7Mem : ∀ ns ∈ cert0xBlock7_7, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_7Ok
def cert0xBlock7_8Specs : List PoolSpec := [(5,[]),(4,[]),(0,[])]
def cert0xBlock7_8Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_8Specs
def cert0xBlock7_8 : List NodeSpec := [([246,0,1,2,3,4,5,6],[],[]),([288,0,1,2,3,4,5,6],[],[]),([174,25,0,1,2,3,5,6],[0],[]),([174,0,1,2,3,5,24,6],[2],[]),([38,0,1,2,3,4,5,6],[],[]),([85,0,1,2,3,4,5,6],[],[]),([25,100,0,1,2,3,5,6],[],[]),([25,0,277,1,2,3,5,6],[],[]),([25,0,1,2,3,4,5,195],[1],[]),([25,0,1,2,3,104,5,6],[1],[0]),([25,0,1,2,3,99,5,17],[],[0]),([25,0,1,2,3,23,5,6],[],[0])]
lemma cert0xBlock7_8Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_8Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_8 = true := by decide +kernel
lemma cert0xBlock7_8Mem : ∀ ns ∈ cert0xBlock7_8, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_8Ok
def cert0xBlock7_9Specs : List PoolSpec := [(1,[]),(4,[]),(0,[])]
def cert0xBlock7_9Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_9Specs
def cert0xBlock7_9 : List NodeSpec := [([25,1,2,3,99,5,8,6],[1],[]),([145,0,1,2,3,4,5,6],[],[]),([145,0,1,2,3,5,6],[],[]),([145,0,1,2,3,5,6,195],[1],[]),([206,203,0,2,3,4,5,6],[],[]),([206,0,1,2,3,4,5,17],[],[0]),([206,0,1,2,3,5,6,57],[2],[]),([117,0,1,2,3,99,5,6],[0],[]),([50,0,1,2,3,4,5,6],[],[]),([137,0,1,2,3,99,5,6],[0],[]),([63,235,0,1,2,3,5,17],[],[]),([63,230,0,1,2,3,5,6],[],[])]
lemma cert0xBlock7_9Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_9Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_9 = true := by decide +kernel
lemma cert0xBlock7_9Mem : ∀ ns ∈ cert0xBlock7_9, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_9Ok
def cert0xBlock7_10Specs : List PoolSpec := [(1,[]),(4,[]),(0,[]),(1,[(1,5,6),(3,4,17)])]
def cert0xBlock7_10Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_10Specs
def cert0xBlock7_10 : List NodeSpec := [([63,0,301,1,2,3,5,6],[3],[0]),([63,0,1,2,7,3,5,6],[],[]),([63,0,1,2,3,68,5,6],[],[]),([63,0,1,2,3,4,5,6],[],[]),([63,0,1,2,3,99,5,6],[0],[]),([63,0,1,2,3,5,8,6],[],[]),([63,0,1,2,3,5,24,6],[2],[0]),([63,0,1,2,3,5,6],[],[]),([63,0,1,2,3,5,6,227],[],[]),([63,0,1,2,3,5,6,13],[3],[0]),([63,0,1,2,3,5,6,17],[1],[]),([63,0,1,2,3,5,6,180],[3],[0])]
lemma cert0xBlock7_10Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_10Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_10 = true := by decide +kernel
lemma cert0xBlock7_10Mem : ∀ ns ∈ cert0xBlock7_10, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_10Ok
def cert0xBlock7_11Specs : List PoolSpec := [(0,[]),(1,[(1,5,6),(3,4,17)]),(4,[(1,5,6)])]
def cert0xBlock7_11Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_11Specs
def cert0xBlock7_11 : List NodeSpec := [([63,0,1,2,3,5,6,270],[0],[]),([63,0,1,2,3,5,13,17],[1],[]),([63,0,1,2,3,24,6,17],[2],[]),([182,0,1,2,3,4,5,6],[],[]),([182,0,1,2,3,5,6],[],[]),([182,0,1,2,3,5,6,17],[2],[]),([316,0,64,2,3,4,5,6],[],[]),([102,1,2,3,4,5,6,13],[],[0]),([134,203,0,2,3,4,5,6],[],[]),([134,235,0,1,2,3,4,17],[],[]),([134,0,1,2,3,4,245,6],[],[]),([134,0,1,2,3,4,13,17],[],[])]
lemma cert0xBlock7_11Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_11Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_11 = true := by decide +kernel
lemma cert0xBlock7_11Mem : ∀ ns ∈ cert0xBlock7_11, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_11Ok
def cert0xBlock7_12Specs : List PoolSpec := [(1,[(3,2,99)]),(1,[(1,184,3),(3,2,188)]),(0,[(2,5,6),(1,44,1)])]
def cert0xBlock7_12Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_12Specs
def cert0xBlock7_12 : List NodeSpec := [([142,0,1,2,3,99,5,6],[],[]),([205,203,0,2,3,4,5,6],[],[]),([116,184,0,1,2,4,5,6],[],[]),([116,0,1,2,4,99,5,6],[],[]),([116,0,1,2,4,5,8,6],[],[]),([36,0,1,2,7,3,4,5],[],[]),([314,0,64,2,3,4,5,6],[2],[0]),([189,0,1,3,4,5,6],[1],[0]),([100,0,1,2,3,5,24,6],[],[]),([100,1,2,3,4,5,8,6],[],[]),([100,1,2,3,4,5,6,13],[0],[]),([131,0,1,3,4,99,5,6],[],[])]
lemma cert0xBlock7_12Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_12Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_12 = true := by decide +kernel
lemma cert0xBlock7_12Mem : ∀ ns ∈ cert0xBlock7_12, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_12Ok
def cert0xBlock7_13Specs : List PoolSpec := [(1,[]),(0,[(1,0,6),(3,1,13)]),(4,[(1,0,6),(3,1,13)])]
def cert0xBlock7_13Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_13Specs
def cert0xBlock7_13 : List NodeSpec := [([131,0,1,3,4,5,8,6],[],[]),([84,0,1,3,4,5,6],[],[]),([119,0,1,2,3,4,5,195],[],[]),([204,203,0,2,3,4,5,6],[],[]),([204,0,1,2,3,4,5,17],[],[]),([263,0,1,2,3,4,6,17],[],[]),([203,0,214,2,3,4,5,6],[1],[0]),([203,0,2,208,3,4,5,6],[1],[0]),([203,0,2,3,210,4,5,6],[],[]),([203,0,2,3,4,211,5,6],[],[]),([203,0,2,3,4,207,5,6],[0],[]),([203,0,2,3,4,5,212,6],[2],[0])]
lemma cert0xBlock7_13Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_13Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_13 = true := by decide +kernel
lemma cert0xBlock7_13Mem : ∀ ns ∈ cert0xBlock7_13, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_13Ok
def cert0xBlock7_14Specs : List PoolSpec := [(1,[]),(0,[(1,0,6),(3,1,13)]),(4,[(1,0,6),(3,1,13)])]
def cert0xBlock7_14Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_14Specs
def cert0xBlock7_14 : List NodeSpec := [([203,0,2,3,4,5,69,6],[1],[0]),([203,0,2,3,4,5,24,6],[],[]),([203,0,2,3,4,5,6,10],[1],[0]),([203,0,2,3,4,5,6,57],[],[]),([203,0,2,3,4,5,6,17],[2],[0]),([203,0,2,3,4,5,13,17],[0],[]),([48,0,2,3,4,5,6],[],[]),([154,0,2,3,4,5,6],[],[]),([181,0,2,3,4,5,6],[],[]),([181,0,2,3,4,5,6,17],[],[0]),([313,0,64,2,3,4,5,6],[],[]),([280,1,2,3,4,5,6],[],[])]
lemma cert0xBlock7_14Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_14Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_14 = true := by decide +kernel
lemma cert0xBlock7_14Mem : ∀ ns ∈ cert0xBlock7_14, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_14Ok
def cert0xBlock7_15Specs : List PoolSpec := [(4,[]),(1,[(1,3,4)]),(3,[(3,4,6)])]
def cert0xBlock7_15Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_15Specs
def cert0xBlock7_15 : List NodeSpec := [([121,1,2,3,99,101,5,6],[1],[]),([141,1,2,3,99,5,24,6],[],[]),([260,1,2,3,4,5,24,6],[],[]),([235,0,1,2,3,231,5,17],[],[]),([235,0,1,2,3,4,5,227],[],[]),([235,0,1,2,3,4,24,17],[],[]),([230,0,1,2,3,231,5,6],[],[]),([230,1,2,3,4,5,13,17],[],[]),([202,0,1,2,3,4,5,6],[2],[]),([249,0,1,2,3,4,5,6],[],[]),([199,0,1,2,3,4,5,6],[0],[0]),([247,0,1,2,3,4,5,6],[],[])]
lemma cert0xBlock7_15Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_15Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_15 = true := by decide +kernel
lemma cert0xBlock7_15Mem : ∀ ns ∈ cert0xBlock7_15, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_15Ok
def cert0xBlock7_16Specs : List PoolSpec := [(2,[])]
def cert0xBlock7_16Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock7_16Specs
def cert0xBlock7_16 : List NodeSpec := [([198,0,1,2,3,4,5,6],[],[]),([248,0,1,2,3,4,5,6],[],[]),([0,250,1,2,3,4,5,17],[],[]),([0,197,1,2,3,4,5,6],[0],[]),([0,201,1,2,3,4,5,6],[],[]),([0,1,279,2,3,4,6,17],[],[]),([0,1,120,2,3,4,5,6],[],[]),([0,1,115,2,3,4,5,6],[],[]),([0,1,168,2,3,4,5,6],[],[]),([0,1,2,236,3,4,5,17],[],[]),([0,1,2,59,3,4,5,6],[],[0]),([0,1,2,56,3,4,5,6],[],[])]
lemma cert0xBlock7_16Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_16Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_16 = true := by decide +kernel
lemma cert0xBlock7_16Mem : ∀ ns ∈ cert0xBlock7_16, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_16Ok
def cert0xBlock7_17Specs : List PoolSpec := [(3,[]),(1,[]),(2,[]),(4,[]),(0,[])]
def cert0xBlock7_17Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock7_17Specs
def cert0xBlock7_17 : List NodeSpec := [([0,1,2,21,3,4,5,6],[2,3],[0,2]),([0,1,2,54,3,4,5,6],[0],[]),([0,1,2,65,3,4,5,6],[],[]),([0,1,2,58,3,4,5,6],[],[]),([0,1,2,62,3,4,5,6],[0,1,4],[]),([0,1,2,7,3,4,5,35],[],[]),([0,1,2,7,3,26,5,6],[],[]),([0,1,2,7,3,19,5,6],[],[]),([0,1,2,140,3,4,5,6],[1],[]),([0,1,2,136,3,4,5,6],[],[]),([0,1,2,173,3,4,5,6],[],[]),([0,1,2,3,221,4,5,6],[2],[])]
lemma cert0xBlock7_17Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_17Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_17 = true := by decide +kernel
lemma cert0xBlock7_17Mem : ∀ ns ∈ cert0xBlock7_17, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_17Ok
def cert0xBlock7_18Specs : List PoolSpec := [(0,[]),(1,[(1,5,6),(0,4,17)])]
def cert0xBlock7_18Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock7_18Specs
def cert0xBlock7_18 : List NodeSpec := [([0,1,2,3,143,99,5,6],[],[]),([0,1,2,3,95,4,5,6],[],[]),([0,1,2,3,94,4,5,6],[],[]),([0,1,2,3,98,4,5,6],[0],[3]),([0,1,2,3,97,4,5,6],[],[]),([0,1,2,3,178,4,5,6],[],[]),([0,1,2,3,196,5,6,195],[],[0]),([0,1,2,3,231,5,6,17],[],[0]),([0,1,2,3,231,5,6,180],[1],[0]),([0,1,2,3,231,5,13,17],[1],[]),([0,1,2,3,4,26,5,6],[],[]),([0,1,2,3,4,183,5,6],[],[])]
lemma cert0xBlock7_18Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_18Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_18 = true := by decide +kernel
lemma cert0xBlock7_18Mem : ∀ ns ∈ cert0xBlock7_18, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_18Ok
def cert0xBlock7_19Specs : List PoolSpec := [(5,[]),(2,[]),(2,[(1,0,4)])]
def cert0xBlock7_19Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_19Specs
def cert0xBlock7_19 : List NodeSpec := [([0,1,2,3,4,40,5,6],[0],[]),([0,1,2,3,4,87,5,6],[],[]),([0,1,2,3,4,228,5,6],[1],[]),([0,1,2,3,4,285,6,17],[],[0]),([0,1,2,3,4,234,5,6],[],[]),([0,1,2,3,4,170,5,6],[],[]),([0,1,2,3,4,222,5,6],[],[]),([0,1,2,3,4,164,5,6],[],[]),([0,1,2,3,4,217,5,6],[],[]),([0,1,2,3,4,242,5,17],[],[]),([0,1,2,3,4,294,5,6],[],[]),([0,1,2,3,4,109,5,6],[2],[0])]
lemma cert0xBlock7_19Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_19Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_19 = true := by decide +kernel
lemma cert0xBlock7_19Mem : ∀ ns ∈ cert0xBlock7_19, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_19Ok
def cert0xBlock7_20Specs : List PoolSpec := [(3,[]),(1,[]),(2,[]),(4,[]),(7,[]),(0,[])]
def cert0xBlock7_20Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock7_20Specs
def cert0xBlock7_20 : List NodeSpec := [([0,1,2,3,4,112,5,6],[0],[]),([0,1,2,3,4,133,5,6],[0,1],[]),([0,1,2,3,4,160,5,6],[],[]),([0,1,2,3,4,118,5,6],[2],[]),([0,1,2,3,4,138,5,6],[],[]),([0,1,2,3,4,146,5,6],[0,3,4,5],[0]),([0,1,2,3,4,99,5,123],[],[0]),([0,1,2,3,4,207,13,17],[],[]),([0,1,2,3,4,232,5,13],[1],[]),([0,1,2,3,4,5,53,6],[2],[]),([0,1,2,3,4,5,156,6],[1],[]),([0,1,2,3,4,5,30,6],[],[])]
lemma cert0xBlock7_20Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_20Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_20 = true := by decide +kernel
lemma cert0xBlock7_20Mem : ∀ ns ∈ cert0xBlock7_20, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_20Ok
def cert0xBlock7_21Specs : List PoolSpec := [(5,[]),(4,[]),(0,[])]
def cert0xBlock7_21Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_21Specs
def cert0xBlock7_21 : List NodeSpec := [([0,1,2,3,4,5,78,6],[],[]),([0,1,2,3,4,5,229,6],[0],[]),([0,1,2,3,4,5,129,6],[2],[]),([0,1,2,3,4,5,223,6],[1],[0]),([0,1,2,3,4,5,110,6],[],[]),([0,1,2,3,4,5,218,6],[],[]),([0,1,2,3,4,5,167,6],[],[]),([0,1,2,3,4,5,172,6],[],[]),([0,1,2,3,4,5,177,6],[],[]),([0,1,2,3,4,5,219,6],[],[]),([0,1,2,3,4,5,267,270],[],[0]),([0,1,2,3,4,5,225,6],[],[])]
lemma cert0xBlock7_21Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_21Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_21 = true := by decide +kernel
lemma cert0xBlock7_21Mem : ∀ ns ∈ cert0xBlock7_21, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_21Ok
def cert0xBlock7_22Specs : List PoolSpec := [(5,[]),(1,[]),(4,[]),(0,[]),(6,[]),(8,[])]
def cert0xBlock7_22Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock7_22Specs
def cert0xBlock7_22 : List NodeSpec := [([0,1,2,3,4,5,243,6],[],[]),([0,1,2,3,4,5,6,41],[1,3,4,5],[]),([0,1,2,3,4,5,6,88],[1,3,4],[]),([0,1,2,3,4,5,6,150],[1,4],[]),([0,1,2,3,4,5,6,32],[],[]),([0,1,2,3,4,5,6,175],[0],[]),([0,1,2,3,4,5,6,130],[],[]),([0,1,2,3,4,5,6,171],[],[]),([0,1,2,3,4,5,6,111],[3],[]),([0,1,2,3,4,5,6,165],[2],[0]),([0,1,2,3,4,5,6,264],[],[]),([0,1,2,3,4,5,6,258],[1],[0])]
lemma cert0xBlock7_22Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_22Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_22 = true := by decide +kernel
lemma cert0xBlock7_22Mem : ∀ ns ∈ cert0xBlock7_22, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_22Ok
def cert0xBlock7_23Specs : List PoolSpec := [(3,[]),(1,[]),(2,[]),(0,[]),(1,[(3,3,5),(1,134,6)])]
def cert0xBlock7_23Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock7_23Specs
def cert0xBlock7_23 : List NodeSpec := [([0,1,2,3,4,5,6,193],[],[0]),([0,1,2,3,4,5,6,270],[],[0]),([0,1,2,3,4,5,227,13],[1],[]),([0,1,2,3,4,5,220,13],[4],[]),([0,1,2,3,4,5,195,10],[3],[]),([0,1,2,3,4,5,195,57],[0],[]),([0,1,2,3,4,5,13,17],[1],[]),([0,1,2,3,4,5,47,17],[0],[]),([0,1,2,3,4,5,125,17],[0],[]),([0,1,2,3,4,144,24,6],[3],[]),([0,1,2,3,4,245,24,6],[2],[]),([0,1,2,3,4,69,13,17],[],[0])]
lemma cert0xBlock7_23Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_23Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_23 = true := by decide +kernel
lemma cert0xBlock7_23Mem : ∀ ns ∈ cert0xBlock7_23, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_23Ok
def cert0xBlock7_24Specs : List PoolSpec := [(1,[]),(2,[]),(4,[]),(0,[])]
def cert0xBlock7_24Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock7_24Specs
def cert0xBlock7_24 : List NodeSpec := [([0,1,2,3,4,267,24,17],[],[]),([0,1,2,3,4,271,24,6],[],[]),([0,1,2,3,4,24,6,17],[1],[]),([0,1,2,3,4,24,13,17],[],[0]),([0,1,2,3,26,5,6],[],[]),([0,1,2,3,159,99,5,6],[0],[]),([0,1,2,3,269,5,24,6],[3],[]),([0,1,2,3,135,99,5,6],[0],[]),([0,1,2,3,114,99,5,6],[0],[]),([0,1,2,3,104,99,24,6],[],[0]),([0,1,2,3,104,101,5,6],[2,3],[0]),([0,1,2,3,99,5,144,6],[],[])]
lemma cert0xBlock7_24Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_24Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_24 = true := by decide +kernel
lemma cert0xBlock7_24Mem : ∀ ns ∈ cert0xBlock7_24, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_24Ok
def cert0xBlock7_25Specs : List PoolSpec := [(3,[]),(1,[]),(4,[]),(0,[]),(1,[(3,3,99),(1,102,2)]),(1,[(2,5,6),(1,44,3)])]
def cert0xBlock7_25Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock7_25Specs
def cert0xBlock7_25 : List NodeSpec := [([0,1,2,3,99,5,157,6],[1],[]),([0,1,2,3,99,24,6,17],[2],[0]),([0,1,2,3,23,5,24,6],[0],[]),([0,1,2,3,101,5,6,125],[3],[]),([0,1,2,66,4,99,5,6],[],[]),([0,1,2,66,4,5,6,13],[5],[0]),([0,1,2,4,99,108,5,6],[],[]),([0,1,161,3,4,99,5,6],[],[]),([0,1,161,3,4,5,8,6],[],[]),([0,1,103,3,4,99,5,6],[],[]),([0,1,103,3,4,5,6],[4],[0]),([0,1,3,4,99,107,5,6],[],[])]
lemma cert0xBlock7_25Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_25Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_25 = true := by decide +kernel
lemma cert0xBlock7_25Mem : ∀ ns ∈ cert0xBlock7_25, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_25Ok
def cert0xBlock7_26Specs : List PoolSpec := [(1,[]),(2,[]),(1,[(0,7,5)]),(5,[(1,1,14)]),(5,[(1,1,104)]),(1,[(1,184,2)])]
def cert0xBlock7_26Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock7_26Specs
def cert0xBlock7_26 : List NodeSpec := [([0,1,3,4,99,153,5,6],[],[]),([0,64,2,7,3,4,5,6],[],[]),([0,64,2,3,68,4,5,6],[],[]),([0,64,2,3,4,99,5,6],[],[]),([0,64,2,3,4,5,6,13],[0],[]),([0,2,7,15,3,4,5,6],[3],[]),([0,2,3,68,72,4,5,6],[],[]),([0,2,3,4,99,105,5,6],[4],[]),([275,1,2,3,4,5,24,6],[],[]),([233,1,2,3,4,5,24,6],[],[]),([1,2,185,3,4,5,6,13],[5],[]),([1,2,14,3,4,5,6,13],[1,2],[0])]
lemma cert0xBlock7_26Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_26Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_26 = true := by decide +kernel
lemma cert0xBlock7_26Mem : ∀ ns ∈ cert0xBlock7_26, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_26Ok
def cert0xBlock7_27Specs : List PoolSpec := [(3,[]),(1,[]),(2,[]),(4,[]),(0,[]),(1,[(1,3,4)]),(2,[(1,0,4)]),(1,[(1,4,5)]),(1,[(0,99,5)]),(1,[(1,184,4)])]
def cert0xBlock7_27Pools : BT (Option BoundPool) := buildPoolsBT 4 cert0xW cert0xR cert0xSlices cert0xBlock7_27Specs
def cert0xBlock7_27 : List NodeSpec := [([1,2,7,3,4,5,13,17],[],[0]),([1,2,3,188,4,5,6,13],[],[0]),([1,2,3,71,4,5,6,13],[1,2],[0]),([1,2,3,68,4,5,13,17],[],[0]),([1,2,3,4,192,5,6,13],[9],[]),([1,2,3,4,104,5,6,13],[2,8],[0]),([1,2,3,4,99,5,13,17],[],[0]),([1,2,3,99,101,5,8,6],[3],[]),([1,2,3,99,101,5,6,13],[5,6],[]),([1,2,3,99,5,8,24,6],[0],[]),([1,2,3,99,5,24,6,13],[7],[0]),([1,2,68,4,5,69,6,13],[1,4],[0])]
lemma cert0xBlock7_27Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_27Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_27 = true := by decide +kernel
lemma cert0xBlock7_27Mem : ∀ ns ∈ cert0xBlock7_27, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_27Ok
def cert0xBlock7_28Specs : List PoolSpec := [(3,[]),(0,[(1,0,5)]),(2,[]),(0,[(1,0,6)]),(1,[(1,2,6)])]
def cert0xBlock7_28Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock7_28Specs
def cert0xBlock7_28 : List NodeSpec := [([1,7,3,4,5,8,9,6],[0],[]),([1,7,3,4,5,8,6,10],[1],[]),([1,7,3,4,5,6,13,10],[2,3,4],[])]
lemma cert0xBlock7_28Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock7_28Pools cert0xAutos cert0xBucket6 7 cert0xBlock7_28 = true := by decide +kernel
lemma cert0xBlock7_28Mem : ∀ ns ∈ cert0xBlock7_28, Impossible cert0xG 7 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket6Ok cert0xBlock7_28Ok
def cert0xNodes7 : List NodeSpec := cert0xBlock7_0 ++ cert0xBlock7_1 ++ cert0xBlock7_2 ++ cert0xBlock7_3 ++ cert0xBlock7_4 ++ cert0xBlock7_5 ++ cert0xBlock7_6 ++ cert0xBlock7_7 ++ cert0xBlock7_8 ++ cert0xBlock7_9 ++ cert0xBlock7_10 ++ cert0xBlock7_11 ++ cert0xBlock7_12 ++ cert0xBlock7_13 ++ cert0xBlock7_14 ++ cert0xBlock7_15 ++ cert0xBlock7_16 ++ cert0xBlock7_17 ++ cert0xBlock7_18 ++ cert0xBlock7_19 ++ cert0xBlock7_20 ++ cert0xBlock7_21 ++ cert0xBlock7_22 ++ cert0xBlock7_23 ++ cert0xBlock7_24 ++ cert0xBlock7_25 ++ cert0xBlock7_26 ++ cert0xBlock7_27 ++ cert0xBlock7_28
def cert0xBucket7 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes7
lemma cert0xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 7 xs.toFinset) cert0xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert0xBlock7_0Mem cert0xBlock7_1Mem) cert0xBlock7_2Mem) cert0xBlock7_3Mem) cert0xBlock7_4Mem) cert0xBlock7_5Mem) cert0xBlock7_6Mem) cert0xBlock7_7Mem) cert0xBlock7_8Mem) cert0xBlock7_9Mem) cert0xBlock7_10Mem) cert0xBlock7_11Mem) cert0xBlock7_12Mem) cert0xBlock7_13Mem) cert0xBlock7_14Mem) cert0xBlock7_15Mem) cert0xBlock7_16Mem) cert0xBlock7_17Mem) cert0xBlock7_18Mem) cert0xBlock7_19Mem) cert0xBlock7_20Mem) cert0xBlock7_21Mem) cert0xBlock7_22Mem) cert0xBlock7_23Mem) cert0xBlock7_24Mem) cert0xBlock7_25Mem) cert0xBlock7_26Mem) cert0xBlock7_27Mem) cert0xBlock7_28Mem)
def cert0xBlock8_0Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(0,[(1,0,6)]),(4,[]),(4,[(1,0,2)]),(7,[]),(0,[]),(8,[]),(1,[(2,7,6)]),(0,[(2,7,6)]),(2,[(1,0,4)]),(0,[(1,0,4)]),(1,[(2,99,6)]),(4,[(2,99,6)]),(3,[(2,8,6)]),(1,[(2,8,6)]),(1,[(2,5,6)]),(4,[(2,5,6)]),(4,[(2,24,6)])]
def cert0xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_0Specs
def cert0xBlock8_0 : List NodeSpec := [([46,0,1,2,7,3,4,5,6],[1,3,6,7,10],[0]),([46,0,1,2,3,4,5,6],[0,1,5,10,11],[0]),([126,0,1,2,3,4,99,5,6],[1,2,12],[0]),([126,0,1,2,3,4,5,6],[0,1,7,8,9,12,14,15],[0]),([44,0,1,2,7,3,4,5,6],[0,1,2,7,8],[0,2]),([44,0,1,2,3,68,4,5,6],[0,2,8,9],[0,3]),([44,0,1,2,3,4,99,5,6],[0,1,2,5,13],[0]),([44,0,1,2,3,4,5,6,13],[0,1,4,18],[0]),([44,0,1,2,3,4,24,6],[0,3,19],[0,1,2,3]),([12,0,1,2,3,4,5,8,6],[1,3,16],[]),([12,0,1,2,3,4,5,6],[1,5,7,8,9,16,17],[0]),([268,0,1,2,3,4,5,24,6],[3,20],[0])]
lemma cert0xBlock8_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_0Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_0 = true := by decide +kernel
lemma cert0xBlock8_0Mem : ∀ ns ∈ cert0xBlock8_0, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_0Ok
def cert0xBlock8_1Specs : List PoolSpec := [(3,[]),(0,[(1,0,5)]),(5,[]),(1,[]),(2,[]),(4,[]),(7,[]),(0,[]),(1,[(2,7,5)]),(6,[]),(8,[]),(4,[(1,0,2),(2,7,5)]),(0,[(2,7,5)]),(0,[(2,68,5)]),(1,[(2,68,5)]),(2,[(1,0,4)]),(1,[(1,4,5)]),(0,[(1,0,4)]),(0,[(1,0,4),(2,99,5)]),(1,[(2,99,5)]),(4,[(2,99,5)]),(1,[(3,5,6)]),(4,[(3,5,6)]),(0,[(1,4,5)]),(4,[(2,24,6)]),(3,[(3,24,6)])]
def cert0xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_1Specs
def cert0xBlock8_1 : List NodeSpec := [([268,0,1,2,3,4,5,6],[2,3,4,6,7,9,10,24],[0]),([274,0,1,2,3,4,5,24,6],[4,16,23,25],[0,2]),([34,0,1,2,7,3,4,5,6],[0,2,6,8],[]),([34,0,1,2,3,4,5,6],[2,4,8,11,12],[0]),([82,0,1,2,3,68,4,5,6],[0,7,10],[]),([82,0,1,2,3,4,5,6],[2,4,5,13,14],[0]),([132,0,1,2,3,4,99,5,6],[0,2,19],[0]),([132,0,1,2,3,4,5,6],[2,4,6,10,18,19,20],[0]),([20,0,1,2,7,3,4,5,6],[2,3,4,6,7],[0,2]),([20,0,1,2,3,4,99,5,6],[2,3,15,17],[0]),([20,0,1,2,3,4,5,8,6],[1,2,4,21],[0]),([20,0,1,2,3,4,5,24,6],[4,16,22,23],[0,2])]
lemma cert0xBlock8_1Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_1Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_1 = true := by decide +kernel
lemma cert0xBlock8_1Mem : ∀ ns ∈ cert0xBlock8_1, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_1Ok
def cert0xBlock8_2Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(1,[(2,7,4)]),(4,[]),(7,[]),(0,[(2,7,4)]),(0,[]),(8,[]),(0,[(2,68,4)]),(1,[(2,68,4)]),(1,[(3,5,6)]),(3,[(1,0,6)]),(3,[(3,4,6)]),(1,[(3,4,5)]),(1,[(3,5,13)]),(2,[(3,4,5)])]
def cert0xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_2Specs
def cert0xBlock8_2 : List NodeSpec := [([20,0,1,2,3,4,5,13],[3,12,13],[0]),([22,0,1,2,3,4,5,6],[1,3,5,6,8,9,13,16],[0]),([22,0,1,2,3,4,5,6,13],[0,1,16],[0]),([11,0,1,2,7,3,4,5,6],[1,5],[]),([11,0,1,2,3,4,5,6],[0,1,3,4,7],[0,2]),([70,0,1,2,3,68,4,5,6],[1,5],[]),([70,0,1,2,3,4,5,6],[0,1,3,10,11],[0,3]),([55,25,0,1,2,3,5,6],[14,17],[0,1,2,3]),([55,235,0,1,2,3,4,5,6],[0,3],[0]),([55,0,1,2,7,3,4,5,6],[0,1,2,6,8],[0]),([55,0,1,2,3,68,4,5,6],[0,8,9],[0]),([55,0,1,2,3,4,5,6,13],[1,3,5,13,15],[0])]
lemma cert0xBlock8_2Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_2Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_2 = true := by decide +kernel
lemma cert0xBlock8_2Mem : ∀ ns ∈ cert0xBlock8_2, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_2Ok
def cert0xBlock8_3Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(4,[]),(7,[]),(0,[]),(6,[]),(8,[]),(4,[(1,0,5)]),(2,[(1,0,4)]),(4,[(1,0,6)]),(1,[(3,4,6)]),(1,[(3,4,8)]),(3,[(3,4,6)]),(1,[(3,4,13)]),(1,[(1,5,6),(3,4,17)]),(4,[(1,5,6)]),(2,[(3,4,5)]),(2,[(3,4,17)]),(3,[(3,4,17)]),(0,[(1,5,6),(3,4,17)])]
def cert0xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_3Specs
def cert0xBlock8_3 : List NodeSpec := [([55,0,1,2,3,4,6,17],[0,17,18],[0,1,2,3]),([174,0,1,2,3,4,5,8,6],[1,9],[]),([174,0,1,2,3,4,5,6],[1,3,5,6,8,9,13],[0,3]),([25,184,0,1,2,3,4,5,6],[1,2,3,14],[0]),([25,0,1,2,7,3,4,5,6],[1,2,3,4,5,6],[0]),([25,0,1,2,3,4,5,8,6],[1,3,4],[0]),([25,0,1,2,3,99,5,6],[4,10,12],[0]),([206,0,1,2,3,4,5,6],[0,1,5,6,8,11,15],[0,2]),([206,0,1,2,3,4,5,6,13],[1,11,15],[0]),([63,0,1,2,3,4,5,6],[1,5,7,8,16,17,19,20,21],[0,1,2,3]),([63,0,1,2,3,4,5,6,17],[0,3,17],[0,1]),([63,0,1,2,3,5,6],[16,19,20,21],[0,1,2,3])]
lemma cert0xBlock8_3Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_3Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_3 = true := by decide +kernel
lemma cert0xBlock8_3Mem : ∀ ns ∈ cert0xBlock8_3, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_3Ok
def cert0xBlock8_4Specs : List PoolSpec := [(3,[]),(0,[(1,0,5)]),(5,[]),(1,[]),(2,[]),(0,[(1,0,6)]),(4,[]),(0,[]),(8,[]),(2,[(1,0,4)]),(0,[(1,0,4)]),(1,[(3,3,99)]),(1,[(3,3,8)]),(3,[(1,0,6)]),(1,[(3,3,5)]),(1,[(3,3,13)]),(1,[(1,5,6),(3,4,17)]),(4,[(1,5,6)]),(2,[(3,4,17)]),(3,[(3,4,17)]),(0,[(1,5,6),(3,4,17)])]
def cert0xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_4Specs
def cert0xBlock8_4 : List NodeSpec := [([63,0,1,2,3,5,6,17],[16,17,18,19,20],[0,1,2,3]),([102,0,1,2,3,4,99,5,6],[2,3,10],[0,3]),([102,0,1,2,3,4,5,6],[0,4,8,10,11],[0]),([134,235,0,1,2,3,4,5,6],[0,4],[0,3]),([134,0,1,2,3,4,99,5,6],[0,2,3,6],[0]),([134,0,1,2,3,4,5,6,13],[2,4,13,14],[0]),([169,0,1,2,3,4,5,8,6],[2,7],[]),([169,0,1,2,3,4,5,6],[1,4,6,8,12],[0]),([139,184,0,1,2,3,4,5,6],[2,3,7,8],[0]),([139,0,1,2,3,4,99,5,6],[2,3,9],[0]),([139,0,1,2,3,4,5,8,6],[2,4],[0]),([205,0,1,2,3,4,5,6],[0,5,6,8,15],[0])]
lemma cert0xBlock8_4Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_4Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_4 = true := by decide +kernel
lemma cert0xBlock8_4Mem : ∀ ns ∈ cert0xBlock8_4, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_4Ok
def cert0xBlock8_5Specs : List PoolSpec := [(3,[]),(0,[(1,0,5)]),(5,[]),(1,[]),(2,[]),(0,[(1,0,6)]),(4,[]),(7,[]),(0,[]),(6,[]),(1,[(3,2,99)]),(1,[(1,4,5)]),(0,[(1,0,4)]),(4,[(3,2,99)]),(1,[(3,2,8)]),(1,[(3,2,13)]),(1,[(3,3,13)]),(3,[(3,1,24)])]
def cert0xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_5Specs
def cert0xBlock8_5 : List NodeSpec := [([205,0,1,2,3,4,5,6,13],[2,5,16],[0]),([100,0,1,2,3,4,99,5,6],[2,8],[]),([100,0,1,2,3,4,5,6],[0,4,7,10,12,13],[0]),([113,0,1,2,3,4,99,5,6],[0,2,3,6],[0]),([163,0,1,2,3,4,5,8,6],[1,2],[]),([163,0,1,2,3,4,5,6],[1,4,6,7,14],[0]),([119,184,0,1,2,3,4,5,6],[2,3,4],[0]),([119,0,1,2,3,4,99,5,6],[2,3,4],[0]),([119,0,1,2,3,4,5,8,6],[2,4],[0]),([204,0,1,2,3,4,5,6],[0,5,6,7,15],[0]),([204,0,1,2,3,4,5,6,13],[2,5,15],[0]),([263,0,1,2,3,4,5,24,6],[9,11,17],[])]
lemma cert0xBlock8_5Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_5Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_5 = true := by decide +kernel
lemma cert0xBlock8_5Mem : ∀ ns ∈ cert0xBlock8_5, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_5Ok
def cert0xBlock8_6Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(4,[]),(7,[]),(0,[]),(6,[]),(8,[]),(1,[(1,4,5)]),(1,[(1,5,6)]),(0,[(3,0,5)]),(3,[(1,0,6)]),(3,[(1,2,6)]),(0,[(1,0,6),(3,1,13)]),(4,[(1,0,6),(3,1,13)]),(2,[(3,1,13)]),(3,[(3,1,24)]),(4,[(3,1,24)])]
def cert0xBlock8_6Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_6Specs
def cert0xBlock8_6 : List NodeSpec := [([263,0,1,2,3,4,5,6],[3,5,6,7,8,9,17,18],[0,2]),([203,0,2,3,4,5,6],[2,7,14,15,16],[0,2,3]),([203,0,2,3,4,5,6,13],[1,2,14,15],[0]),([184,0,1,2,3,4,5,6,10],[3,5,11,13],[0]),([184,0,1,2,3,4,5,6,57],[0,3],[0]),([184,1,2,3,4,5,6,13],[1,2,3,12],[0]),([141,0,1,2,3,4,5,24,6],[0,1,9],[0]),([141,0,1,2,3,4,5,6],[1,3,5,6,8,9],[0]),([235,0,1,2,3,4,5,24,6],[0,3],[0]),([235,0,1,2,3,4,5,17],[0,3,10],[0,3]),([230,0,1,2,3,4,5,6],[1,4,5,6,8,10],[0]),([230,0,1,2,3,4,5,6,17],[0,1,10],[0])]
lemma cert0xBlock8_6Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_6Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_6 = true := by decide +kernel
lemma cert0xBlock8_6Mem : ∀ ns ∈ cert0xBlock8_6, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_6Ok
def cert0xBlock8_7Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(4,[]),(4,[(1,0,2)]),(7,[]),(0,[]),(6,[]),(8,[]),(1,[(1,184,2)]),(0,[(3,0,5)]),(1,[(3,4,5)]),(1,[(2,5,6)]),(0,[(3,0,6)]),(1,[(1,235,2)]),(4,[(1,55,0)])]
def cert0xBlock8_7Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_7Specs
def cert0xBlock8_7 : List NodeSpec := [([0,310,1,2,3,4,5,6],[0,1,4,6,7,9,13],[0]),([0,277,1,2,3,4,5,6],[0,1,3,6,7,9,12,16],[0,3]),([0,1,64,2,3,4,5,6],[4,6,7,8,9,13],[0]),([0,1,279,2,3,4,5,6],[0,3,6,7,8,9,12],[0]),([0,1,2,185,3,4,5,6],[0,3,4,6,10,11],[0]),([0,1,2,236,3,4,5,6],[0,3,4,6,14,15],[0]),([0,1,2,14,7,3,4,5,6],[1,2,5,6,7],[0,2]),([0,1,2,45,7,3,4,5,6],[1,2,6,7],[0]),([0,1,2,7,3,4,60,5,6],[1,2,3,6,7],[0]),([0,1,2,7,3,4,5,24,6],[1,4],[0]),([0,1,2,7,3,4,5,6,57],[1],[0]),([0,1,2,7,3,4,5,6,17],[0,1,2,3,5,6,7],[0,2])]
lemma cert0xBlock8_7Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_7Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_7 = true := by decide +kernel
lemma cert0xBlock8_7Mem : ∀ ns ∈ cert0xBlock8_7, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_7Ok
def cert0xBlock8_8Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(4,[]),(7,[]),(0,[]),(6,[]),(8,[]),(4,[(1,0,3)]),(2,[(1,0,4)]),(0,[(1,0,4)]),(0,[(3,0,5)]),(1,[(1,184,3)]),(1,[(1,184,4)]),(4,[(3,0,5)]),(1,[(1,5,6),(0,4,17)]),(0,[(3,0,6)]),(1,[(1,235,3)]),(1,[(1,235,4)]),(4,[(3,0,6)]),(4,[(1,5,6)]),(4,[(2,5,6)]),(2,[(0,4,17)]),(3,[(0,4,17)]),(0,[(1,5,6),(0,4,17)])]
def cert0xBlock8_8Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_8Specs
def cert0xBlock8_8 : List NodeSpec := [([0,1,2,3,188,4,5,6],[3,4,8,12,13],[0]),([0,1,2,3,239,4,5,6],[0,3,4,8,17,18],[0]),([0,1,2,3,71,68,4,5,6],[2,6,8],[0]),([0,1,2,3,68,4,60,5,6],[1,2,3,6,8],[0]),([0,1,2,3,68,4,5,24,6],[1],[0]),([0,1,2,3,68,4,5,6,17],[1,9],[0,3]),([0,1,2,3,231,5,6,17],[16,21,23,24,25],[0,1,2,3]),([0,1,2,3,4,159,5,6],[0,1,2,5,6,7,8,22],[0,1,2]),([0,1,2,3,4,192,5,6],[0,3,5,6,8,14,15],[0,2]),([0,1,2,3,4,242,5,6],[0,3,5,6,8,19,20],[0,3]),([0,1,2,3,4,104,99,5,6],[1,2,4,11],[0]),([0,1,2,3,4,152,99,5,6],[1,2,10,11],[0])]
lemma cert0xBlock8_8Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_8Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_8 = true := by decide +kernel
lemma cert0xBlock8_8Mem : ∀ ns ∈ cert0xBlock8_8, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_8Ok
def cert0xBlock8_9Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(4,[]),(0,[(1,7,4)]),(1,[(1,7,4)]),(4,[(1,0,2)]),(7,[]),(0,[]),(8,[]),(0,[(1,68,4)]),(1,[(1,68,4)]),(4,[(1,0,3)]),(0,[(1,0,4)]),(1,[(0,5,13)]),(1,[(1,235,5)]),(0,[(3,0,6),(1,235,5)]),(1,[(0,5,6)])]
def cert0xBlock8_9Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_9Specs
def cert0xBlock8_9 : List NodeSpec := [([0,1,2,3,4,99,60,5,6],[1,2,3,4],[0]),([0,1,2,3,4,99,5,9,6],[1,8,9],[0]),([0,1,2,3,4,99,5,69,6],[0,1,4,10,14],[0,3]),([0,1,2,3,4,99,5,6,10],[1,4,8,14],[0]),([0,1,2,3,4,99,5,6,122],[1,4,10],[0,3]),([0,1,2,3,4,99,5,6,17],[1,2,3,4],[0]),([0,1,2,3,4,23,5,6],[0,1,3,5,6,7,8],[0]),([0,1,2,3,4,75,5,6],[0,1,3,10,11,12,13],[0,3]),([0,1,2,3,4,207,5,6,13],[1,3,15],[0]),([0,1,2,3,4,5,245,6],[3,4,8,10,16,17],[0,3]),([0,1,2,3,4,5,179,8,6],[1],[0]),([0,1,2,3,4,5,287,6],[0,1,4,8,9,10,18],[0])]
lemma cert0xBlock8_9Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_9Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_9 = true := by decide +kernel
lemma cert0xBlock8_9Mem : ∀ ns ∈ cert0xBlock8_9, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_9Ok
def cert0xBlock8_10Specs : List PoolSpec := [(3,[]),(0,[(1,0,5)]),(5,[]),(1,[]),(2,[]),(0,[(1,0,6)]),(4,[]),(7,[]),(0,[]),(0,[(1,7,5)]),(1,[(1,7,5)]),(6,[]),(8,[]),(0,[(1,68,5)]),(1,[(1,68,5)]),(4,[(1,0,5)]),(1,[(1,4,5)]),(1,[(1,5,6)]),(1,[(1,3,5)]),(3,[(0,24,6)]),(4,[(0,5,6)])]
def cert0xBlock8_10Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_10Specs
def cert0xBlock8_10 : List NodeSpec := [([0,1,2,3,4,5,8,9,6],[1,2,3,7],[0]),([0,1,2,3,4,5,8,69,6],[1,2,3,12],[0]),([0,1,2,3,4,5,8,24,6],[2,6,16],[0]),([0,1,2,3,4,5,8,6,10],[1,2,7],[0]),([0,1,2,3,4,5,8,6,122],[2,12],[0]),([0,1,2,3,4,5,8,6,57],[2],[0]),([0,1,2,3,4,5,8,6,17],[2,4,15,17],[0]),([0,1,2,3,4,5,37,6],[2,4,6,9,10],[0]),([0,1,2,3,4,5,69,6,13],[2,5,12,18],[0,3]),([0,1,2,3,4,5,83,6],[2,4,6,13,14],[0]),([0,1,2,3,4,5,267,24,6],[0,4,6,19],[0]),([0,1,2,3,4,5,157,6],[0,2,3,4,7,8,11,12,20],[0,1,2,3])]
lemma cert0xBlock8_10Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_10Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_10 = true := by decide +kernel
lemma cert0xBlock8_10Mem : ∀ ns ∈ cert0xBlock8_10, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_10Ok
def cert0xBlock8_11Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(0,[(1,0,6)]),(1,[(1,2,6)]),(4,[]),(7,[]),(0,[]),(6,[]),(8,[]),(0,[(1,7,6)]),(1,[(1,7,6)]),(1,[(1,4,5)]),(4,[(1,0,6)]),(1,[(1,99,5)]),(4,[(1,99,5)]),(1,[(1,5,6)]),(1,[(1,184,6)]),(1,[(1,4,6)]),(3,[(1,1,24)]),(4,[(1,5,6)]),(4,[(1,55,6)]),(2,[(3,4,5)])]
def cert0xBlock8_11Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_11Specs
def cert0xBlock8_11 : List NodeSpec := [([0,1,2,3,4,5,24,148,6],[1,13],[0]),([0,1,2,3,4,5,24,259,6],[9,13,20],[0,1]),([0,1,2,3,4,5,24,6,13],[1,13],[0]),([0,1,2,3,4,5,24,6,17],[0,3,21],[0]),([0,1,2,3,4,5,24,6,270],[3],[0]),([0,1,2,3,4,5,148,6],[1,3,7,8,10,15,16],[0]),([0,1,2,3,4,5,6,227],[0,1,2,7,8,9,10,22,23],[0,1,2,3]),([0,1,2,3,4,5,6,195],[0,6,7,8,10,18],[0]),([0,1,2,3,4,5,6,13,10],[1,4,5,7],[0,2]),([0,1,2,3,4,5,6,13,57],[1,6,19],[0]),([0,1,2,3,4,5,6,13,17],[0,1,3,14,17],[0]),([0,1,2,3,4,5,6,47],[0,1,6,11,12],[0,2])]
lemma cert0xBlock8_11Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_11Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_11 = true := by decide +kernel
lemma cert0xBlock8_11Mem : ∀ ns ∈ cert0xBlock8_11, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_11Ok
def cert0xBlock8_12Specs : List PoolSpec := [(3,[]),(0,[(1,0,5)]),(5,[]),(1,[]),(2,[]),(4,[]),(7,[]),(0,[]),(6,[]),(8,[]),(1,[(1,3,4)]),(2,[(1,0,4)]),(1,[(1,4,5)]),(0,[(1,0,4)]),(1,[(1,99,6)]),(4,[(1,99,6)]),(1,[(1,5,6)]),(1,[(1,8,6)]),(3,[(1,0,6)]),(1,[(2,5,6)]),(4,[(1,5,6)]),(4,[(1,24,6)]),(0,[(2,5,6),(1,44,1)]),(4,[(2,5,6),(1,44,1)]),(2,[(1,44,1)])]
def cert0xBlock8_12Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock8_12Specs
def cert0xBlock8_12 : List NodeSpec := [([0,1,2,3,4,5,6,125],[0,2,6,7,9,11,14,15],[0]),([0,1,2,3,4,5,6,17],[0,2,3,4,5,6,7,8,9],[0,1,2,3]),([0,1,2,3,4,5,6,17,180],[2,16,20],[0]),([0,1,2,3,4,5,6,17,270],[20],[0,1]),([0,1,2,3,4,5,6,180],[2,5,6,7,9,17],[0]),([0,1,2,3,4,5,6,270],[2,3,6,7,8,9,21],[0,1]),([0,1,2,3,4,5,13,17],[4,16,18],[0]),([0,1,2,3,4,24,6,17],[0,4,20],[0,1,2,3]),([0,1,2,3,99,101,5,6],[5,10,11,13],[0,3]),([0,1,2,3,99,5,24,6],[0,5,11,12],[0,3]),([0,64,2,3,4,5,6],[0,8,19,22,23,24],[0,1,2,3]),([1,2,7,3,4,5,8,6],[0,1,2,3],[0])]
lemma cert0xBlock8_12Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_12Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_12 = true := by decide +kernel
lemma cert0xBlock8_12Mem : ∀ ns ∈ cert0xBlock8_12, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_12Ok
def cert0xBlock8_13Specs : List PoolSpec := [(3,[]),(5,[]),(1,[]),(2,[]),(0,[(1,0,6)]),(4,[(1,0,5)]),(2,[(1,0,4)]),(4,[(1,0,6)])]
def cert0xBlock8_13Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock8_13Specs
def cert0xBlock8_13 : List NodeSpec := [([1,2,7,3,4,5,6,13],[1,2,3,4],[0,2]),([1,2,3,68,4,5,6,13],[1,2,3,4],[0]),([1,2,3,4,99,5,8,6],[0,1,2,5],[0]),([1,2,3,4,99,5,6,13],[1,2,6,7],[0])]
lemma cert0xBlock8_13Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock8_13Pools cert0xAutos cert0xBucket7 8 cert0xBlock8_13 = true := by decide +kernel
lemma cert0xBlock8_13Mem : ∀ ns ∈ cert0xBlock8_13, Impossible cert0xG 8 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket7Ok cert0xBlock8_13Ok
def cert0xNodes8 : List NodeSpec := cert0xBlock8_0 ++ cert0xBlock8_1 ++ cert0xBlock8_2 ++ cert0xBlock8_3 ++ cert0xBlock8_4 ++ cert0xBlock8_5 ++ cert0xBlock8_6 ++ cert0xBlock8_7 ++ cert0xBlock8_8 ++ cert0xBlock8_9 ++ cert0xBlock8_10 ++ cert0xBlock8_11 ++ cert0xBlock8_12 ++ cert0xBlock8_13
def cert0xBucket8 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes8
lemma cert0xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 8 xs.toFinset) cert0xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert0xBlock8_0Mem cert0xBlock8_1Mem) cert0xBlock8_2Mem) cert0xBlock8_3Mem) cert0xBlock8_4Mem) cert0xBlock8_5Mem) cert0xBlock8_6Mem) cert0xBlock8_7Mem) cert0xBlock8_8Mem) cert0xBlock8_9Mem) cert0xBlock8_10Mem) cert0xBlock8_11Mem) cert0xBlock8_12Mem) cert0xBlock8_13Mem)
def cert0xBlock9_0Specs : List PoolSpec := [(3,[]),(0,[(1,0,5)]),(5,[]),(1,[]),(2,[]),(0,[(1,0,6)]),(4,[]),(4,[(1,0,2)]),(0,[]),(4,[(1,0,3)]),(4,[(1,0,5)]),(1,[(1,4,5)]),(4,[(1,0,6)]),(0,[(1,0,4)]),(1,[(1,5,6)]),(0,[(3,0,5)]),(4,[(3,0,5)]),(1,[(3,4,5)]),(1,[(2,5,6)]),(0,[(3,0,6)]),(4,[(3,0,6)]),(4,[(1,5,6)]),(0,[(1,4,5)]),(4,[(2,5,6)]),(0,[(3,4,5)]),(1,[(0,5,6)]),(4,[(0,5,6)]),(0,[(0,5,6)]),(0,[(1,5,6)]),(0,[(2,5,6)])]
def cert0xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 5 cert0xW cert0xR cert0xSlices cert0xBlock9_0Specs
def cert0xBlock9_0 : List NodeSpec := [([44,0,1,2,3,4,5,6],[0,3,4,8,18,23,29],[0,1,2,3]),([55,0,1,2,3,4,5,6],[0,4,6,17,24],[0,1,2,3]),([184,0,1,2,3,4,5,6],[0,3,4,15,16],[0,2,3]),([235,0,1,2,3,4,5,6],[0,3,4,19,20],[0,2,3]),([0,1,2,7,3,4,5,6],[0,2,3,4,7,8],[0,2]),([0,1,2,3,68,4,5,6],[0,2,3,4,8,9],[0,3]),([0,1,2,3,4,99,5,6],[0,2,3,4,6,13],[0]),([0,1,2,3,4,60,5,6],[0,4,25,26,27],[0,1,2,3]),([0,1,2,3,4,5,8,6],[0,1,2,3,4,10],[0,2,3]),([0,1,2,3,4,5,24,6],[0,4,6,11,22],[0,1,2,3]),([0,1,2,3,4,5,6,13],[0,2,3,4,5,12],[0,2,3]),([0,1,2,3,4,5,6,17],[0,4,6,14,21,28],[0,1,2,3])]
lemma cert0xBlock9_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock9_0Pools cert0xAutos cert0xBucket8 9 cert0xBlock9_0 = true := by decide +kernel
lemma cert0xBlock9_0Mem : ∀ ns ∈ cert0xBlock9_0, Impossible cert0xG 9 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket8Ok cert0xBlock9_0Ok
def cert0xNodes9 : List NodeSpec := cert0xBlock9_0
def cert0xBucket9 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes9
lemma cert0xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 9 xs.toFinset) cert0xBucket9 := buildBucketsBT_of_mem cert0xBlock9_0Mem
def cert0xBlock10_0Specs : List PoolSpec := [(1,[]),(4,[]),(0,[])]
def cert0xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert0xW cert0xR cert0xSlices cert0xBlock10_0Specs
def cert0xBlock10_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2],[0,1,2,3])]
lemma cert0xBlock10_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock10_0Pools cert0xAutos cert0xBucket9 10 cert0xBlock10_0 = true := by decide +kernel
lemma cert0xBlock10_0Mem : ∀ ns ∈ cert0xBlock10_0, Impossible cert0xG 10 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket9Ok cert0xBlock10_0Ok
def cert0xNodes10 : List NodeSpec := cert0xBlock10_0
def cert0xBucket10 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes10
lemma cert0xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 10 xs.toFinset) cert0xBucket10 := buildBucketsBT_of_mem cert0xBlock10_0Mem
lemma cert0xBound : Lower cert0xR cert0xG 11 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert0xBucket10Ok (by decide +kernel)
end SevenTheta
