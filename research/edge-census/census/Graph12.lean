import Graph11
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert85xR : List Nat := varsOf 120
def cert85xG : Nat := 0xffffffffff00ff00ff000000ff000000ffffffffff00ff00ff000000ff000000
def cert85xPos : List Nat := [24,24,56,56,72,72,112]
def cert85xNeg : List Nat := [8,16,40,48,8,64,48]
def cert85xMask : Nat := fullMask 7
def cert85xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert85xSteps : List (Nat × Nat × Nat) := []
def cert85xW : BT Decor := buildWiresBT 2 cert85xBase cert85xSteps
def cert85xAutoList : List (List (Nat × Nat)) := [[]]
def cert85xAutos : BT (List (Nat × Nat)) := btOfList 1 cert85xAutoList
lemma cert85xPairs : goodPairs cert85xG cert85xPos cert85xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert85xBaseOk : ∀ x ∈ cert85xBase, faithful cert85xPos cert85xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert85xWOk : btAll (fun x => faithful cert85xPos cert85xNeg x ∧ x.1 < 2^256) cert85xW := buildWiresBT_faithful cert85xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert85xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert85xG = cert85xG) cert85xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert85xSliceList : List (Option (Nat × Nat)) := []
def cert85xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert85xSliceList
lemma cert85xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert85xR cert85xG p.1 p.2) cert85xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert85xR cert85xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert85xEmpty : BT (List (List Nat)) := BT.empty
lemma cert85xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert85xG (3 - 1) xs.toFinset) cert85xEmpty := trivial
def cert85xBlock3_0Specs : List PoolSpec := []
def cert85xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert85xW cert85xR cert85xSlices cert85xBlock3_0Specs
def cert85xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert85xBlock3_0Ok : checkNodesBT cert85xW cert85xG cert85xMask cert85xBlock3_0Pools cert85xAutos cert85xEmpty 3 cert85xBlock3_0 = true := by decide +kernel
lemma cert85xBlock3_0Mem : ∀ ns ∈ cert85xBlock3_0, Impossible cert85xG 3 (nodeValsBT cert85xW ns).toFinset := checkNodesBT_mem (by decide) cert85xPairs cert85xWOk (buildPoolsBT_sound cert85xSlicesOk) cert85xAutosOk cert85xEmptyOk cert85xBlock3_0Ok
def cert85xNodes3 : List NodeSpec := cert85xBlock3_0
def cert85xBucket3 : BT (List (List Nat)) := buildBucketsBT cert85xW cert85xNodes3
lemma cert85xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert85xG 3 xs.toFinset) cert85xBucket3 := buildBucketsBT_of_mem cert85xBlock3_0Mem
lemma cert85xBound : Lower cert85xR cert85xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,8,72)]) (by decide +kernel) cert85xBucket3Ok (by decide +kernel)
def cert84xR := varsOf 124
def cert84xG : Nat := 0xfffffffffff0fff0fff0f0f0fff0f0f0fffffffffff0fff0fff0f0f0fff0f0f0
lemma cert84xBound : Lower cert84xR cert84xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert85xBound
def cert86xR := varsOf 121
def cert86xG : Nat := 0xffffffffffaaffaaffaaaaaaffaaaaaaffffffffffaaffaaffaaaaaaffaaaaaa
lemma cert86xBound : Lower cert86xR cert86xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert85xBound
def cert88xR : List Nat := varsOf 149
def cert88xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def cert88xPos : List Nat := [5,5,21,21,132,132,145]
def cert88xNeg : List Nat := [1,4,17,20,4,128,17]
def cert88xMask : Nat := fullMask 7
def cert88xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert88xSteps : List (Nat × Nat × Nat) := []
def cert88xW : BT Decor := buildWiresBT 2 cert88xBase cert88xSteps
def cert88xAutoList : List (List (Nat × Nat)) := [[]]
def cert88xAutos : BT (List (Nat × Nat)) := btOfList 1 cert88xAutoList
lemma cert88xPairs : goodPairs cert88xG cert88xPos cert88xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert88xBaseOk : ∀ x ∈ cert88xBase, faithful cert88xPos cert88xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert88xWOk : btAll (fun x => faithful cert88xPos cert88xNeg x ∧ x.1 < 2^256) cert88xW := buildWiresBT_faithful cert88xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert88xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert88xG = cert88xG) cert88xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert88xSliceList : List (Option (Nat × Nat)) := []
def cert88xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert88xSliceList
lemma cert88xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert88xR cert88xG p.1 p.2) cert88xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert88xR cert88xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert88xEmpty : BT (List (List Nat)) := BT.empty
lemma cert88xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert88xG (3 - 1) xs.toFinset) cert88xEmpty := trivial
def cert88xBlock3_0Specs : List PoolSpec := []
def cert88xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert88xW cert88xR cert88xSlices cert88xBlock3_0Specs
def cert88xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert88xBlock3_0Ok : checkNodesBT cert88xW cert88xG cert88xMask cert88xBlock3_0Pools cert88xAutos cert88xEmpty 3 cert88xBlock3_0 = true := by decide +kernel
lemma cert88xBlock3_0Mem : ∀ ns ∈ cert88xBlock3_0, Impossible cert88xG 3 (nodeValsBT cert88xW ns).toFinset := checkNodesBT_mem (by decide) cert88xPairs cert88xWOk (buildPoolsBT_sound cert88xSlicesOk) cert88xAutosOk cert88xEmptyOk cert88xBlock3_0Ok
def cert88xNodes3 : List NodeSpec := cert88xBlock3_0
def cert88xBucket3 : BT (List (List Nat)) := buildBucketsBT cert88xW cert88xNodes3
lemma cert88xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert88xG 3 xs.toFinset) cert88xBucket3 := buildBucketsBT_of_mem cert88xBlock3_0Mem
lemma cert88xBound : Lower cert88xR cert88xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,128,144),(VAR 7,4,132)]) (by decide +kernel) cert88xBucket3Ok (by decide +kernel)
def cert87xR := varsOf 157
def cert87xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
lemma cert87xBound : Lower cert87xR cert87xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,16,24)]) (by decide +kernel) cert88xBound
def cert89xR := varsOf 181
def cert89xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
lemma cert89xBound : Lower cert89xR cert89xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,128,160)]) (by decide +kernel) cert88xBound
def cert90xR := varsOf 181
def cert90xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0ffffa0a0ffffa0a0ffffa0a0ffffa0a0
lemma cert90xBound : Lower cert90xR cert90xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert65xBound
def cert91xR := varsOf 157
def cert91xG : Nat := 0xfffffff0fffffff0fffffff0fffffff0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
lemma cert91xBound : Lower cert91xR cert91xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert88xBound
def cert92xR := varsOf 229
def cert92xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffffffa0a0a0a0a0a0a0a0a0a0a0a0
lemma cert92xBound : Lower cert92xR cert92xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,32,96)]) (by decide +kernel) cert65xBound
def cert93xR := varsOf 181
def cert93xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0ffffffffa0a0a0a0ffffffffa0a0a0a0
lemma cert93xBound : Lower cert93xR cert93xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert88xBound
def cert95xR : List Nat := varsOf 184
def cert95xG : Nat := 0xffffffffffff0000ffffffffffff0000ff000000ff000000ff000000ff000000
def cert95xPos : List Nat := [24,24,56,56,144,144,168]
def cert95xNeg : List Nat := [8,16,40,48,16,128,40]
def cert95xMask : Nat := fullMask 7
def cert95xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4f,0x45),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert95xSteps : List (Nat × Nat × Nat) := []
def cert95xW : BT Decor := buildWiresBT 2 cert95xBase cert95xSteps
def cert95xAutoList : List (List (Nat × Nat)) := [[]]
def cert95xAutos : BT (List (Nat × Nat)) := btOfList 1 cert95xAutoList
lemma cert95xPairs : goodPairs cert95xG cert95xPos cert95xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert95xBaseOk : ∀ x ∈ cert95xBase, faithful cert95xPos cert95xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert95xWOk : btAll (fun x => faithful cert95xPos cert95xNeg x ∧ x.1 < 2^256) cert95xW := buildWiresBT_faithful cert95xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert95xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert95xG = cert95xG) cert95xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert95xSliceList : List (Option (Nat × Nat)) := []
def cert95xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert95xSliceList
lemma cert95xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert95xR cert95xG p.1 p.2) cert95xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert95xR cert95xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert95xEmpty : BT (List (List Nat)) := BT.empty
lemma cert95xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert95xG (3 - 1) xs.toFinset) cert95xEmpty := trivial
def cert95xBlock3_0Specs : List PoolSpec := []
def cert95xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert95xW cert95xR cert95xSlices cert95xBlock3_0Specs
def cert95xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert95xBlock3_0Ok : checkNodesBT cert95xW cert95xG cert95xMask cert95xBlock3_0Pools cert95xAutos cert95xEmpty 3 cert95xBlock3_0 = true := by decide +kernel
lemma cert95xBlock3_0Mem : ∀ ns ∈ cert95xBlock3_0, Impossible cert95xG 3 (nodeValsBT cert95xW ns).toFinset := checkNodesBT_mem (by decide) cert95xPairs cert95xWOk (buildPoolsBT_sound cert95xSlicesOk) cert95xAutosOk cert95xEmptyOk cert95xBlock3_0Ok
def cert95xNodes3 : List NodeSpec := cert95xBlock3_0
def cert95xBucket3 : BT (List (List Nat)) := buildBucketsBT cert95xW cert95xNodes3
lemma cert95xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert95xG 3 xs.toFinset) cert95xBucket3 := buildBucketsBT_of_mem cert95xBlock3_0Mem
lemma cert95xBound : Lower cert95xR cert95xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,128,160),(VAR 7,16,144)]) (by decide +kernel) cert95xBucket3Ok (by decide +kernel)
def cert96xR : List Nat := varsOf 216
def cert96xG : Nat := 0xffffff00ffffff00ffff0000ffff0000ff00ff00ff00ff00ff000000ff000000
def cert96xPos : List Nat := [24,24,72,72,200,200,208]
def cert96xNeg : List Nat := [8,16,8,64,136,192,192]
def cert96xMask : Nat := fullMask 7
def cert96xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert96xSteps : List (Nat × Nat × Nat) := []
def cert96xW : BT Decor := buildWiresBT 2 cert96xBase cert96xSteps
def cert96xAutoList : List (List (Nat × Nat)) := [[]]
def cert96xAutos : BT (List (Nat × Nat)) := btOfList 1 cert96xAutoList
lemma cert96xPairs : goodPairs cert96xG cert96xPos cert96xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert96xBaseOk : ∀ x ∈ cert96xBase, faithful cert96xPos cert96xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert96xWOk : btAll (fun x => faithful cert96xPos cert96xNeg x ∧ x.1 < 2^256) cert96xW := buildWiresBT_faithful cert96xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert96xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert96xG = cert96xG) cert96xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert96xSliceList : List (Option (Nat × Nat)) := []
def cert96xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert96xSliceList
lemma cert96xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert96xR cert96xG p.1 p.2) cert96xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert96xR cert96xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert96xEmpty : BT (List (List Nat)) := BT.empty
lemma cert96xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert96xG (3 - 1) xs.toFinset) cert96xEmpty := trivial
def cert96xBlock3_0Specs : List PoolSpec := []
def cert96xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert96xW cert96xR cert96xSlices cert96xBlock3_0Specs
def cert96xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert96xBlock3_0Ok : checkNodesBT cert96xW cert96xG cert96xMask cert96xBlock3_0Pools cert96xAutos cert96xEmpty 3 cert96xBlock3_0 = true := by decide +kernel
lemma cert96xBlock3_0Mem : ∀ ns ∈ cert96xBlock3_0, Impossible cert96xG 3 (nodeValsBT cert96xW ns).toFinset := checkNodesBT_mem (by decide) cert96xPairs cert96xWOk (buildPoolsBT_sound cert96xSlicesOk) cert96xAutosOk cert96xEmptyOk cert96xBlock3_0Ok
def cert96xNodes3 : List NodeSpec := cert96xBlock3_0
def cert96xBucket3 : BT (List (List Nat)) := buildBucketsBT cert96xW cert96xNodes3
lemma cert96xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert96xG 3 xs.toFinset) cert96xBucket3 := buildBucketsBT_of_mem cert96xBlock3_0Mem
lemma cert96xBound : Lower cert96xR cert96xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert96xBucket3Ok (by decide +kernel)
def cert97xR : List Nat := varsOf 232
def cert97xG : Nat := 0xffffffffff00ff00ffffffff00000000ffffffffff00ff000000000000000000
def cert97xPos : List Nat := [72,72,96,96,160,168,168,200]
def cert97xNeg : List Nat := [8,64,32,64,32,40,136,136]
def cert97xMask : Nat := fullMask 8
def cert97xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xe3,0xe1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert97xSteps : List (Nat × Nat × Nat) := []
def cert97xW : BT Decor := buildWiresBT 2 cert97xBase cert97xSteps
def cert97xAutoList : List (List (Nat × Nat)) := [[]]
def cert97xAutos : BT (List (Nat × Nat)) := btOfList 1 cert97xAutoList
lemma cert97xPairs : goodPairs cert97xG cert97xPos cert97xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert97xBaseOk : ∀ x ∈ cert97xBase, faithful cert97xPos cert97xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert97xWOk : btAll (fun x => faithful cert97xPos cert97xNeg x ∧ x.1 < 2^256) cert97xW := buildWiresBT_faithful cert97xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert97xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert97xG = cert97xG) cert97xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert97xSliceList : List (Option (Nat × Nat)) := []
def cert97xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert97xSliceList
lemma cert97xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert97xR cert97xG p.1 p.2) cert97xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert97xR cert97xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert97xEmpty : BT (List (List Nat)) := BT.empty
lemma cert97xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert97xG (3 - 1) xs.toFinset) cert97xEmpty := trivial
def cert97xBlock3_0Specs : List PoolSpec := []
def cert97xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert97xW cert97xR cert97xSlices cert97xBlock3_0Specs
def cert97xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert97xBlock3_0Ok : checkNodesBT cert97xW cert97xG cert97xMask cert97xBlock3_0Pools cert97xAutos cert97xEmpty 3 cert97xBlock3_0 = true := by decide +kernel
lemma cert97xBlock3_0Mem : ∀ ns ∈ cert97xBlock3_0, Impossible cert97xG 3 (nodeValsBT cert97xW ns).toFinset := checkNodesBT_mem (by decide) cert97xPairs cert97xWOk (buildPoolsBT_sound cert97xSlicesOk) cert97xAutosOk cert97xEmptyOk cert97xBlock3_0Ok
def cert97xNodes3 : List NodeSpec := cert97xBlock3_0
def cert97xBucket3 : BT (List (List Nat)) := buildBucketsBT cert97xW cert97xNodes3
lemma cert97xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert97xG 3 xs.toFinset) cert97xBucket3 := buildBucketsBT_of_mem cert97xBlock3_0Mem
lemma cert97xBound : Lower cert97xR cert97xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,32,160)]) (by decide +kernel) cert97xBucket3Ok (by decide +kernel)
def cert98xR : List Nat := varsOf 240
def cert98xG : Nat := 0xffffffffffff0000ffffffffffff0000ffffffff000000000000000000000000
def cert98xPos : List Nat := [96,96,112,112,144,160,160,208]
def cert98xNeg : List Nat := [32,64,48,80,16,32,128,80]
def cert98xMask : Nat := fullMask 8
def cert98xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x9c,0x9c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def cert98xSteps : List (Nat × Nat × Nat) := []
def cert98xW : BT Decor := buildWiresBT 2 cert98xBase cert98xSteps
def cert98xAutoList : List (List (Nat × Nat)) := [[]]
def cert98xAutos : BT (List (Nat × Nat)) := btOfList 1 cert98xAutoList
lemma cert98xPairs : goodPairs cert98xG cert98xPos cert98xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert98xBaseOk : ∀ x ∈ cert98xBase, faithful cert98xPos cert98xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert98xWOk : btAll (fun x => faithful cert98xPos cert98xNeg x ∧ x.1 < 2^256) cert98xW := buildWiresBT_faithful cert98xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert98xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert98xG = cert98xG) cert98xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert98xSliceList : List (Option (Nat × Nat)) := []
def cert98xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert98xSliceList
lemma cert98xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert98xR cert98xG p.1 p.2) cert98xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert98xR cert98xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert98xEmpty : BT (List (List Nat)) := BT.empty
lemma cert98xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert98xG (3 - 1) xs.toFinset) cert98xEmpty := trivial
def cert98xBlock3_0Specs : List PoolSpec := []
def cert98xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert98xW cert98xR cert98xSlices cert98xBlock3_0Specs
def cert98xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert98xBlock3_0Ok : checkNodesBT cert98xW cert98xG cert98xMask cert98xBlock3_0Pools cert98xAutos cert98xEmpty 3 cert98xBlock3_0 = true := by decide +kernel
lemma cert98xBlock3_0Mem : ∀ ns ∈ cert98xBlock3_0, Impossible cert98xG 3 (nodeValsBT cert98xW ns).toFinset := checkNodesBT_mem (by decide) cert98xPairs cert98xWOk (buildPoolsBT_sound cert98xSlicesOk) cert98xAutosOk cert98xEmptyOk cert98xBlock3_0Ok
def cert98xNodes3 : List NodeSpec := cert98xBlock3_0
def cert98xBucket3 : BT (List (List Nat)) := buildBucketsBT cert98xW cert98xNodes3
lemma cert98xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert98xG 3 xs.toFinset) cert98xBucket3 := buildBucketsBT_of_mem cert98xBlock3_0Mem
lemma cert98xBound : Lower cert98xR cert98xG 4 := lower_of_forestBT (essPairs := [(VAR 4,128,144),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,16,144)]) (by decide +kernel) cert98xBucket3Ok (by decide +kernel)
def cert94xR : List Nat := varsOf 248
def cert94xG : Nat := 0xffffffffffffff00ffffffffffff0000ffffffffff00ff00ff000000ff000000
def cert94xPos : List Nat := [24,24,24,24,24,24,56,56,72,72,72,72,72,88,96,96,96,112,112,144,144,144,160,160,160,168,168,200,200,208,208]
def cert94xNeg : List Nat := [8,16,40,48,80,136,40,48,8,40,64,80,136,80,32,48,64,48,80,16,48,128,32,40,128,40,136,136,192,80,192]
def cert94xMask : Nat := fullMask 31
def cert94xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1e003fff,0xe801365),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x603e20ff,0x201ea89a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c7c0c0,0x2d2c2cc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7807ff00,0x70052c10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff80000,0x5d201020)]
def cert94xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(3,1,9),(1,1,2),(2,11,4),(1,1,3),(3,0,13),(1,1,4),(1,2,3),(1,2,4),(1,3,4),(3,2,18)]
def cert94xW : BT Decor := buildWiresBT 5 cert94xBase cert94xSteps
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
def cert94xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4)]
def cert94xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert94xSliceList
lemma cert94xSlice0 : Slice cert94xR cert94xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert85xR) (qGoal := cert85xG) (by decide +kernel) cert85xBound
lemma cert94xSlice1 : Slice cert94xR cert94xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert95xR) (qGoal := cert95xG) (by decide +kernel) cert95xBound
lemma cert94xSlice2 : Slice cert94xR cert94xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert96xR) (qGoal := cert96xG) (by decide +kernel) cert96xBound
lemma cert94xSlice3 : Slice cert94xR cert94xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert97xR) (qGoal := cert97xG) (by decide +kernel) cert97xBound
lemma cert94xSlice4 : Slice cert94xR cert94xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert98xR) (qGoal := cert98xG) (by decide +kernel) cert98xBound
lemma cert94xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert94xR cert94xG p.1 p.2) cert94xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert94xR cert94xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert94xSlice0) (forall_cons (fun _ h => by cases h; exact cert94xSlice1) (forall_cons (fun _ h => by cases h; exact cert94xSlice2) (forall_cons (fun _ h => by cases h; exact cert94xSlice3) (forall_cons (fun _ h => by cases h; exact cert94xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert94xEmpty : BT (List (List Nat)) := BT.empty
lemma cert94xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG (4 - 1) xs.toFinset) cert94xEmpty := trivial
def cert94xBlock4_0Specs : List PoolSpec := []
def cert94xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock4_0Specs
def cert94xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([7,0,1,2,4],[],[]),([19,0,1,3,4],[],[])]
lemma cert94xBlock4_0Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock4_0Pools cert94xAutos cert94xEmpty 4 cert94xBlock4_0 = true := by decide +kernel
lemma cert94xBlock4_0Mem : ∀ ns ∈ cert94xBlock4_0, Impossible cert94xG 4 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xEmptyOk cert94xBlock4_0Ok
def cert94xBlock4_1Specs : List PoolSpec := []
def cert94xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock4_1Specs
def cert94xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([14,1,2,3,4],[],[])]
lemma cert94xBlock4_1Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock4_1Pools cert94xAutos cert94xEmpty 4 cert94xBlock4_1 = true := by decide +kernel
lemma cert94xBlock4_1Mem : ∀ ns ∈ cert94xBlock4_1, Impossible cert94xG 4 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xEmptyOk cert94xBlock4_1Ok
def cert94xNodes4 : List NodeSpec := cert94xBlock4_0 ++ cert94xBlock4_1
def cert94xBucket4 : BT (List (List Nat)) := buildBucketsBT cert94xW cert94xNodes4
lemma cert94xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG 4 xs.toFinset) cert94xBucket4 := buildBucketsBT_of_mem (forall_append cert94xBlock4_0Mem cert94xBlock4_1Mem)
def cert94xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert94xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock5_0Specs
def cert94xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0]),([0,1,2,11,3,4],[1],[0])]
lemma cert94xBlock5_0Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock5_0Pools cert94xAutos cert94xBucket4 5 cert94xBlock5_0 = true := by decide +kernel
lemma cert94xBlock5_0Mem : ∀ ns ∈ cert94xBlock5_0, Impossible cert94xG 5 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket4Ok cert94xBlock5_0Ok
def cert94xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert94xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock5_1Specs
def cert94xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[0],[0]),([0,1,2,3,16,4],[],[])]
lemma cert94xBlock5_1Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock5_1Pools cert94xAutos cert94xBucket4 5 cert94xBlock5_1 = true := by decide +kernel
lemma cert94xBlock5_1Mem : ∀ ns ∈ cert94xBlock5_1, Impossible cert94xG 5 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket4Ok cert94xBlock5_1Ok
def cert94xBlock5_2Specs : List PoolSpec := [(3,[])]
def cert94xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock5_2Specs
def cert94xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert94xBlock5_2Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock5_2Pools cert94xAutos cert94xBucket4 5 cert94xBlock5_2 = true := by decide +kernel
lemma cert94xBlock5_2Mem : ∀ ns ∈ cert94xBlock5_2, Impossible cert94xG 5 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket4Ok cert94xBlock5_2Ok
def cert94xBlock5_3Specs : List PoolSpec := [(2,[])]
def cert94xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert94xW cert94xR cert94xSlices cert94xBlock5_3Specs
def cert94xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert94xBlock5_3Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock5_3Pools cert94xAutos cert94xBucket4 5 cert94xBlock5_3 = true := by decide +kernel
lemma cert94xBlock5_3Mem : ∀ ns ∈ cert94xBlock5_3, Impossible cert94xG 5 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket4Ok cert94xBlock5_3Ok
def cert94xNodes5 : List NodeSpec := cert94xBlock5_0 ++ cert94xBlock5_1 ++ cert94xBlock5_2 ++ cert94xBlock5_3
def cert94xBucket5 : BT (List (List Nat)) := buildBucketsBT cert94xW cert94xNodes5
lemma cert94xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG 5 xs.toFinset) cert94xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert94xBlock5_0Mem cert94xBlock5_1Mem) cert94xBlock5_2Mem) cert94xBlock5_3Mem)
def cert94xBlock6_0Specs : List PoolSpec := [(1,[]),(3,[]),(0,[]),(4,[]),(2,[])]
def cert94xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert94xW cert94xR cert94xSlices cert94xBlock6_0Specs
def cert94xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert94xBlock6_0Ok : checkNodesBT cert94xW cert94xG cert94xMask cert94xBlock6_0Pools cert94xAutos cert94xBucket5 6 cert94xBlock6_0 = true := by decide +kernel
lemma cert94xBlock6_0Mem : ∀ ns ∈ cert94xBlock6_0, Impossible cert94xG 6 (nodeValsBT cert94xW ns).toFinset := checkNodesBT_mem (by decide) cert94xPairs cert94xWOk (buildPoolsBT_sound cert94xSlicesOk) cert94xAutosOk cert94xBucket5Ok cert94xBlock6_0Ok
def cert94xNodes6 : List NodeSpec := cert94xBlock6_0
def cert94xBucket6 : BT (List (List Nat)) := buildBucketsBT cert94xW cert94xNodes6
lemma cert94xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert94xG 6 xs.toFinset) cert94xBucket6 := buildBucketsBT_of_mem cert94xBlock6_0Mem
lemma cert94xBound : Lower cert94xR cert94xG 7 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert94xBucket6Ok (by decide +kernel)
def cert99xR : List Nat := varsOf 189
def cert99xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
def cert99xPos : List Nat := [5,5,13,13,21,21,24,24,25,25,28,28,37,37,56,56,132,132,140,144,145,160,160,161,161,168,168]
def cert99xNeg : List Nat := [1,4,9,12,17,20,8,16,9,17,12,20,33,36,40,48,4,128,12,128,17,32,128,33,129,40,136]
def cert99xMask : Nat := fullMask 27
def cert99xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x190333f,0x1901315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73c3f,0x52c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x604cfcc,0x604454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x18cff0,0x108ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert99xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert99xW : BT Decor := buildWiresBT 3 cert99xBase cert99xSteps
def cert99xAutoList : List (List (Nat × Nat)) := [[]]
def cert99xAutos : BT (List (Nat × Nat)) := btOfList 1 cert99xAutoList
lemma cert99xPairs : goodPairs cert99xG cert99xPos cert99xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert99xBaseOk : ∀ x ∈ cert99xBase, faithful cert99xPos cert99xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert99xWOk : btAll (fun x => faithful cert99xPos cert99xNeg x ∧ x.1 < 2^256) cert99xW := buildWiresBT_faithful cert99xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert99xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert99xG = cert99xG) cert99xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert99xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 40 0,4),some (subcubeFast 16 8,4),some (subcubeFast 5 0,4),some (subcubeFast 4 1,4)]
def cert99xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert99xSliceList
lemma cert99xSlice0 : Slice cert99xR cert99xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert88xR) (qGoal := cert88xG) (by decide +kernel) cert88xBound
lemma cert99xSlice1 : Slice cert99xR cert99xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert99xSlice2 : Slice cert99xR cert99xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert95xR) (qGoal := cert95xG) (by decide +kernel) cert95xBound
lemma cert99xSlice3 : Slice cert99xR cert99xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert95xR) (qGoal := cert95xG) (by decide +kernel) cert95xBound
lemma cert99xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert99xR cert99xG p.1 p.2) cert99xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert99xR cert99xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert99xSlice0) (forall_cons (fun _ h => by cases h; exact cert99xSlice1) (forall_cons (fun _ h => by cases h; exact cert99xSlice2) (forall_cons (fun _ h => by cases h; exact cert99xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert99xEmpty : BT (List (List Nat)) := BT.empty
lemma cert99xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert99xG (5 - 1) xs.toFinset) cert99xEmpty := trivial
def cert99xBlock5_0Specs : List PoolSpec := []
def cert99xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert99xW cert99xR cert99xSlices cert99xBlock5_0Specs
def cert99xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert99xBlock5_0Ok : checkNodesBT cert99xW cert99xG cert99xMask cert99xBlock5_0Pools cert99xAutos cert99xEmpty 5 cert99xBlock5_0 = true := by decide +kernel
lemma cert99xBlock5_0Mem : ∀ ns ∈ cert99xBlock5_0, Impossible cert99xG 5 (nodeValsBT cert99xW ns).toFinset := checkNodesBT_mem (by decide) cert99xPairs cert99xWOk (buildPoolsBT_sound cert99xSlicesOk) cert99xAutosOk cert99xEmptyOk cert99xBlock5_0Ok
def cert99xNodes5 : List NodeSpec := cert99xBlock5_0
def cert99xBucket5 : BT (List (List Nat)) := buildBucketsBT cert99xW cert99xNodes5
lemma cert99xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert99xG 5 xs.toFinset) cert99xBucket5 := buildBucketsBT_of_mem cert99xBlock5_0Mem
def cert99xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert99xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert99xW cert99xR cert99xSlices cert99xBlock6_0Specs
def cert99xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert99xBlock6_0Ok : checkNodesBT cert99xW cert99xG cert99xMask cert99xBlock6_0Pools cert99xAutos cert99xBucket5 6 cert99xBlock6_0 = true := by decide +kernel
lemma cert99xBlock6_0Mem : ∀ ns ∈ cert99xBlock6_0, Impossible cert99xG 6 (nodeValsBT cert99xW ns).toFinset := checkNodesBT_mem (by decide) cert99xPairs cert99xWOk (buildPoolsBT_sound cert99xSlicesOk) cert99xAutosOk cert99xBucket5Ok cert99xBlock6_0Ok
def cert99xNodes6 : List NodeSpec := cert99xBlock6_0
def cert99xBucket6 : BT (List (List Nat)) := buildBucketsBT cert99xW cert99xNodes6
lemma cert99xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert99xG 6 xs.toFinset) cert99xBucket6 := buildBucketsBT_of_mem cert99xBlock6_0Mem
lemma cert99xBound : Lower cert99xR cert99xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,128,160),(VAR 7,4,132)]) (by decide +kernel) cert99xBucket6Ok (by decide +kernel)
def cert101xR : List Nat := varsOf 156
def cert101xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0ff000000ff000000ff000000ff000000
def cert101xPos : List Nat := [24,24,28,28,132,140,144,144]
def cert101xNeg : List Nat := [8,16,12,20,4,12,16,128]
def cert101xMask : Nat := fullMask 8
def cert101xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert101xSteps : List (Nat × Nat × Nat) := []
def cert101xW : BT Decor := buildWiresBT 2 cert101xBase cert101xSteps
def cert101xAutoList : List (List (Nat × Nat)) := [[]]
def cert101xAutos : BT (List (Nat × Nat)) := btOfList 1 cert101xAutoList
lemma cert101xPairs : goodPairs cert101xG cert101xPos cert101xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert101xBaseOk : ∀ x ∈ cert101xBase, faithful cert101xPos cert101xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert101xWOk : btAll (fun x => faithful cert101xPos cert101xNeg x ∧ x.1 < 2^256) cert101xW := buildWiresBT_faithful cert101xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert101xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert101xG = cert101xG) cert101xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert101xSliceList : List (Option (Nat × Nat)) := []
def cert101xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert101xSliceList
lemma cert101xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert101xR cert101xG p.1 p.2) cert101xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert101xR cert101xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert101xEmpty : BT (List (List Nat)) := BT.empty
lemma cert101xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert101xG (3 - 1) xs.toFinset) cert101xEmpty := trivial
def cert101xBlock3_0Specs : List PoolSpec := []
def cert101xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert101xW cert101xR cert101xSlices cert101xBlock3_0Specs
def cert101xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert101xBlock3_0Ok : checkNodesBT cert101xW cert101xG cert101xMask cert101xBlock3_0Pools cert101xAutos cert101xEmpty 3 cert101xBlock3_0 = true := by decide +kernel
lemma cert101xBlock3_0Mem : ∀ ns ∈ cert101xBlock3_0, Impossible cert101xG 3 (nodeValsBT cert101xW ns).toFinset := checkNodesBT_mem (by decide) cert101xPairs cert101xWOk (buildPoolsBT_sound cert101xSlicesOk) cert101xAutosOk cert101xEmptyOk cert101xBlock3_0Ok
def cert101xNodes3 : List NodeSpec := cert101xBlock3_0
def cert101xBucket3 : BT (List (List Nat)) := buildBucketsBT cert101xW cert101xNodes3
lemma cert101xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert101xG 3 xs.toFinset) cert101xBucket3 := buildBucketsBT_of_mem cert101xBlock3_0Mem
lemma cert101xBound : Lower cert101xR cert101xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 3,16,24),(VAR 4,8,24),(VAR 7,4,132)]) (by decide +kernel) cert101xBucket3Ok (by decide +kernel)
def cert100xR : List Nat := varsOf 221
def cert100xG : Nat := 0xfffffff0fffffff0fffff0f0fffff0f0ffa0ffa0ffa0ffa0ffa0a0a0ffa0a0a0
def cert100xPos : List Nat := [5,5,13,13,21,21,24,24,25,25,28,28,69,69,72,72,73,76,132,132,140,144,145,196,200,200,208]
def cert100xNeg : List Nat := [1,4,9,12,17,20,8,16,9,17,12,20,65,68,8,64,9,12,4,128,12,128,17,68,136,192,192]
def cert100xMask : Nat := fullMask 27
def cert100xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x41333f,0x411315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9e3c3f,0x962c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x313cfcc,0x113454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4600ff0,0x400ab0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x783f000,0x680b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x7280000)]
def cert100xSteps : List (Nat × Nat × Nat) := []
def cert100xW : BT Decor := buildWiresBT 3 cert100xBase cert100xSteps
def cert100xAutoList : List (List (Nat × Nat)) := [[]]
def cert100xAutos : BT (List (Nat × Nat)) := btOfList 1 cert100xAutoList
lemma cert100xPairs : goodPairs cert100xG cert100xPos cert100xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert100xBaseOk : ∀ x ∈ cert100xBase, faithful cert100xPos cert100xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert100xWOk : btAll (fun x => faithful cert100xPos cert100xNeg x ∧ x.1 < 2^256) cert100xW := buildWiresBT_faithful cert100xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert100xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert100xG = cert100xG) cert100xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert100xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 65 0,4),some (subcubeFast 8 64,4),some (subcubeFast 4 1,4)]
def cert100xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert100xSliceList
lemma cert100xSlice0 : Slice cert100xR cert100xG (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert101xR) (qGoal := cert101xG) (by decide +kernel) cert101xBound
lemma cert100xSlice1 : Slice cert100xR cert100xG (subcubeFast 8 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert88xR) (qGoal := cert88xG) (by decide +kernel) cert88xBound
lemma cert100xSlice2 : Slice cert100xR cert100xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert96xR) (qGoal := cert96xG) (by decide +kernel) cert96xBound
lemma cert100xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert100xR cert100xG p.1 p.2) cert100xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert100xR cert100xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert100xSlice0) (forall_cons (fun _ h => by cases h; exact cert100xSlice1) (forall_cons (fun _ h => by cases h; exact cert100xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert100xEmpty : BT (List (List Nat)) := BT.empty
lemma cert100xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert100xG (6 - 1) xs.toFinset) cert100xEmpty := trivial
def cert100xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert100xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert100xW cert100xR cert100xSlices cert100xBlock6_0Specs
def cert100xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert100xBlock6_0Ok : checkNodesBT cert100xW cert100xG cert100xMask cert100xBlock6_0Pools cert100xAutos cert100xEmpty 6 cert100xBlock6_0 = true := by decide +kernel
lemma cert100xBlock6_0Mem : ∀ ns ∈ cert100xBlock6_0, Impossible cert100xG 6 (nodeValsBT cert100xW ns).toFinset := checkNodesBT_mem (by decide) cert100xPairs cert100xWOk (buildPoolsBT_sound cert100xSlicesOk) cert100xAutosOk cert100xEmptyOk cert100xBlock6_0Ok
def cert100xNodes6 : List NodeSpec := cert100xBlock6_0
def cert100xBucket6 : BT (List (List Nat)) := buildBucketsBT cert100xW cert100xNodes6
lemma cert100xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert100xG 6 xs.toFinset) cert100xBucket6 := buildBucketsBT_of_mem cert100xBlock6_0Mem
lemma cert100xBound : Lower cert100xR cert100xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,8,72),(VAR 7,4,132)]) (by decide +kernel) cert100xBucket6Ok (by decide +kernel)
def cert103xR : List Nat := varsOf 228
def cert103xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffffff000000000000000000000000
def cert103xPos : List Nat := [96,96,100,100,132,160,160,196]
def cert103xNeg : List Nat := [32,64,36,68,4,32,128,68]
def cert103xMask : Nat := fullMask 8
def cert103xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c,0x9c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def cert103xSteps : List (Nat × Nat × Nat) := []
def cert103xW : BT Decor := buildWiresBT 2 cert103xBase cert103xSteps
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
def cert103xSliceList : List (Option (Nat × Nat)) := []
def cert103xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert103xSliceList
lemma cert103xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert103xR cert103xG p.1 p.2) cert103xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert103xR cert103xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert103xEmpty : BT (List (List Nat)) := BT.empty
lemma cert103xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert103xG (3 - 1) xs.toFinset) cert103xEmpty := trivial
def cert103xBlock3_0Specs : List PoolSpec := []
def cert103xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert103xW cert103xR cert103xSlices cert103xBlock3_0Specs
def cert103xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert103xBlock3_0Ok : checkNodesBT cert103xW cert103xG cert103xMask cert103xBlock3_0Pools cert103xAutos cert103xEmpty 3 cert103xBlock3_0 = true := by decide +kernel
lemma cert103xBlock3_0Mem : ∀ ns ∈ cert103xBlock3_0, Impossible cert103xG 3 (nodeValsBT cert103xW ns).toFinset := checkNodesBT_mem (by decide) cert103xPairs cert103xWOk (buildPoolsBT_sound cert103xSlicesOk) cert103xAutosOk cert103xEmptyOk cert103xBlock3_0Ok
def cert103xNodes3 : List NodeSpec := cert103xBlock3_0
def cert103xBucket3 : BT (List (List Nat)) := buildBucketsBT cert103xW cert103xNodes3
lemma cert103xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert103xG 3 xs.toFinset) cert103xBucket3 := buildBucketsBT_of_mem cert103xBlock3_0Mem
lemma cert103xBound : Lower cert103xR cert103xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,4,132)]) (by decide +kernel) cert103xBucket3Ok (by decide +kernel)
def cert102xR : List Nat := varsOf 237
def cert102xG : Nat := 0xfffffffffff0fff0fffffffff0f0f0f0ffffffffffa0ffa0a0a0a0a0a0a0a0a0
def cert102xPos : List Nat := [5,5,13,13,37,37,69,69,72,72,73,73,76,76,96,96,97,100,132,132,140,161,168,196,200,200]
def cert102xNeg : List Nat := [1,4,9,12,33,36,65,68,8,64,9,65,12,68,32,64,65,68,4,128,12,33,136,68,136,192]
def cert102xMask : Nat := fullMask 26
def cert102xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x210cff,0x210c55),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9e30ff,0x9630aa),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3503f0c,0x150150c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x63c030,0x204030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x383ffc0,0x283aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x3480000)]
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
def cert102xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 8,4),some (subcubeFast 9 0,4),some (subcubeFast 4 1,4)]
def cert102xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert102xSliceList
lemma cert102xSlice0 : Slice cert102xR cert102xG (subcubeFast 64 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert102xSlice1 : Slice cert102xR cert102xG (subcubeFast 9 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert103xR) (qGoal := cert103xG) (by decide +kernel) cert103xBound
lemma cert102xSlice2 : Slice cert102xR cert102xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert97xR) (qGoal := cert97xG) (by decide +kernel) cert97xBound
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
lemma cert102xBound : Lower cert102xR cert102xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,64,72),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,4,132)]) (by decide +kernel) cert102xBucket6Ok (by decide +kernel)
def cert104xR : List Nat := varsOf 245
def cert104xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0ffffffffa0a0a0a0a0a0a0a0a0a0a0a0
def cert104xPos : List Nat := [5,5,21,21,37,37,69,69,96,96,97,97,100,100,112,112,132,132,144,144,145,145,160,160,208,208]
def cert104xNeg : List Nat := [1,4,17,20,33,36,65,68,32,64,33,65,36,68,48,80,4,128,16,128,17,129,32,128,80,192]
def cert104xMask : Nat := fullMask 26
def cert104xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x300cff,0x300c55),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x330ff,0x130aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x33cc00c,0x114c00c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xc0ff30,0x405530),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x300ffc0,0x300aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert104xSteps : List (Nat × Nat × Nat) := [(3,2,5)]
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
def cert104xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 96 0,4),some (subcubeFast 80 0,4),some (subcubeFast 32 64,4),some (subcubeFast 5 0,4),some (subcubeFast 4 1,4)]
def cert104xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert104xSliceList
lemma cert104xSlice0 : Slice cert104xR cert104xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert88xR) (qGoal := cert88xG) (by decide +kernel) cert88xBound
lemma cert104xSlice1 : Slice cert104xR cert104xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert104xSlice2 : Slice cert104xR cert104xG (subcubeFast 32 64) 4 := slice_fast_direct (zDead := 0) (qRoots := cert88xR) (qGoal := cert88xG) (by decide +kernel) cert88xBound
lemma cert104xSlice3 : Slice cert104xR cert104xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert98xR) (qGoal := cert98xG) (by decide +kernel) cert98xBound
lemma cert104xSlice4 : Slice cert104xR cert104xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert98xR) (qGoal := cert98xG) (by decide +kernel) cert98xBound
lemma cert104xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert104xR cert104xG p.1 p.2) cert104xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert104xR cert104xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert104xSlice0) (forall_cons (fun _ h => by cases h; exact cert104xSlice1) (forall_cons (fun _ h => by cases h; exact cert104xSlice2) (forall_cons (fun _ h => by cases h; exact cert104xSlice3) (forall_cons (fun _ h => by cases h; exact cert104xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert104xEmpty : BT (List (List Nat)) := BT.empty
lemma cert104xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert104xG (5 - 1) xs.toFinset) cert104xEmpty := trivial
def cert104xBlock5_0Specs : List PoolSpec := []
def cert104xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert104xW cert104xR cert104xSlices cert104xBlock5_0Specs
def cert104xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert104xBlock5_0Ok : checkNodesBT cert104xW cert104xG cert104xMask cert104xBlock5_0Pools cert104xAutos cert104xEmpty 5 cert104xBlock5_0 = true := by decide +kernel
lemma cert104xBlock5_0Mem : ∀ ns ∈ cert104xBlock5_0, Impossible cert104xG 5 (nodeValsBT cert104xW ns).toFinset := checkNodesBT_mem (by decide) cert104xPairs cert104xWOk (buildPoolsBT_sound cert104xSlicesOk) cert104xAutosOk cert104xEmptyOk cert104xBlock5_0Ok
def cert104xNodes5 : List NodeSpec := cert104xBlock5_0
def cert104xBucket5 : BT (List (List Nat)) := buildBucketsBT cert104xW cert104xNodes5
lemma cert104xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert104xG 5 xs.toFinset) cert104xBucket5 := buildBucketsBT_of_mem cert104xBlock5_0Mem
def cert104xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert104xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert104xW cert104xR cert104xSlices cert104xBlock6_0Specs
def cert104xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert104xBlock6_0Ok : checkNodesBT cert104xW cert104xG cert104xMask cert104xBlock6_0Pools cert104xAutos cert104xBucket5 6 cert104xBlock6_0 = true := by decide +kernel
lemma cert104xBlock6_0Mem : ∀ ns ∈ cert104xBlock6_0, Impossible cert104xG 6 (nodeValsBT cert104xW ns).toFinset := checkNodesBT_mem (by decide) cert104xPairs cert104xWOk (buildPoolsBT_sound cert104xSlicesOk) cert104xAutosOk cert104xBucket5Ok cert104xBlock6_0Ok
def cert104xNodes6 : List NodeSpec := cert104xBlock6_0
def cert104xBucket6 : BT (List (List Nat)) := buildBucketsBT cert104xW cert104xNodes6
lemma cert104xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert104xG 6 xs.toFinset) cert104xBucket6 := buildBucketsBT_of_mem cert104xBlock6_0Mem
lemma cert104xBound : Lower cert104xR cert104xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,128,144),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,4,132)]) (by decide +kernel) cert104xBucket6Ok (by decide +kernel)
def cert83xR : List Nat := varsOf 253
def cert83xG : Nat := 0xfffffffffffffff0fffffffffffff0f0ffffffffffa0ffa0ffa0a0a0ffa0a0a0
def cert83xPos : List Nat := [5,5,13,13,21,21,24,24,24,24,24,25,25,28,28,37,37,56,56,57,57,60,60,69,69,72,72,72,72,73,73,76,76,88,96,96,96,97,100,104,112,112,113,113,116,116,132,132,132,132,132,132,140,140,144,144,144,145,148,152,160,160,160,160,164,168,169,169,176,196,196,200,200,201,201,208,208,209,209,224]
def cert83xNeg : List Nat := [1,4,9,12,17,20,8,16,40,48,80,9,17,12,20,33,36,40,48,41,49,44,52,65,68,8,40,64,80,9,65,12,68,80,32,48,64,65,68,40,48,80,49,81,52,84,4,12,20,36,68,128,4,12,0,128,192,17,20,136,0,32,128,136,36,136,41,137,48,4,68,136,192,137,193,80,192,81,193,192]
def cert83xMask : Nat := fullMask 80
def cert83xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x660c02000c206199983f,0x660c02000c2060989815),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x61043ff04181e1e03f,0x610437f0418161602a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x78e08300083fe7e7fcc,0x28e88208080a62a294c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x78100fc03f02007e7ff0,0x281006013f0a105456b0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x801ff0003ffc007f8000,0x152002158c047f8300),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffe000003fffff800000,0xfd4001042a7359800400),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffc00000000000,0xd78ac988000000000000)]
def cert83xSteps : List (Nat × Nat × Nat) := [(1,2,3),(1,2,4),(3,4,6),(0,8,5),(2,8,5),(2,8,6),(1,2,5),(1,2,6),(3,3,14),(3,4,14),(3,2,6),(1,17,4),(1,17,5),(1,3,4),(1,3,6),(1,4,6),(1,20,6),(2,20,6),(1,3,5),(3,2,25),(3,3,6),(0,2,25),(2,25,6),(3,4,21),(1,27,4),(1,4,5),(3,3,22),(1,9,3),(1,5,6),(3,3,35),(3,4,35),(3,5,6),(1,38,2),(1,38,3)]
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
def cert83xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 1,5),some (subcubeFast 128 4,5),some (subcubeFast 96 0,5),some (subcubeFast 72 0,5),some (subcubeFast 64 8,5),some (subcubeFast 32 64,5),some (subcubeFast 24 0,5),some (subcubeFast 16 8,5),some (subcubeFast 8 64,5),some (subcubeFast 5 0,7),some (subcubeFast 4 1,7),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7)]
def cert83xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert83xSliceList
lemma cert83xSlice0 : Slice cert83xR cert83xG (subcubeFast 128 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert84xR) (qGoal := cert84xG) (by decide +kernel) cert84xBound
lemma cert83xSlice1 : Slice cert83xR cert83xG (subcubeFast 128 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert86xR) (qGoal := cert86xG) (by decide +kernel) cert86xBound
lemma cert83xSlice2 : Slice cert83xR cert83xG (subcubeFast 96 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert87xR) (qGoal := cert87xG) (by decide +kernel) cert87xBound
lemma cert83xSlice3 : Slice cert83xR cert83xG (subcubeFast 72 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert89xR) (qGoal := cert89xG) (by decide +kernel) cert89xBound
lemma cert83xSlice4 : Slice cert83xR cert83xG (subcubeFast 64 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert90xR) (qGoal := cert90xG) (by decide +kernel) cert90xBound
lemma cert83xSlice5 : Slice cert83xR cert83xG (subcubeFast 32 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert91xR) (qGoal := cert91xG) (by decide +kernel) cert91xBound
lemma cert83xSlice6 : Slice cert83xR cert83xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert92xR) (qGoal := cert92xG) (by decide +kernel) cert92xBound
lemma cert83xSlice7 : Slice cert83xR cert83xG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert72xR) (qGoal := cert72xG) (by decide +kernel) cert72xBound
lemma cert83xSlice8 : Slice cert83xR cert83xG (subcubeFast 8 64) 5 := slice_fast_direct (zDead := 0) (qRoots := cert93xR) (qGoal := cert93xG) (by decide +kernel) cert93xBound
lemma cert83xSlice9 : Slice cert83xR cert83xG (subcubeFast 5 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert94xR) (qGoal := cert94xG) (by decide +kernel) cert94xBound
lemma cert83xSlice10 : Slice cert83xR cert83xG (subcubeFast 4 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert94xR) (qGoal := cert94xG) (by decide +kernel) cert94xBound
lemma cert83xSlice11 : Slice cert83xR cert83xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert99xR) (qGoal := cert99xG) (by decide +kernel) cert99xBound
lemma cert83xSlice12 : Slice cert83xR cert83xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert100xR) (qGoal := cert100xG) (by decide +kernel) cert100xBound
lemma cert83xSlice13 : Slice cert83xR cert83xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert102xR) (qGoal := cert102xG) (by decide +kernel) cert102xBound
lemma cert83xSlice14 : Slice cert83xR cert83xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert104xR) (qGoal := cert104xG) (by decide +kernel) cert104xBound
lemma cert83xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert83xR cert83xG p.1 p.2) cert83xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert83xR cert83xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert83xSlice0) (forall_cons (fun _ h => by cases h; exact cert83xSlice1) (forall_cons (fun _ h => by cases h; exact cert83xSlice2) (forall_cons (fun _ h => by cases h; exact cert83xSlice3) (forall_cons (fun _ h => by cases h; exact cert83xSlice4) (forall_cons (fun _ h => by cases h; exact cert83xSlice5) (forall_cons (fun _ h => by cases h; exact cert83xSlice6) (forall_cons (fun _ h => by cases h; exact cert83xSlice7) (forall_cons (fun _ h => by cases h; exact cert83xSlice8) (forall_cons (fun _ h => by cases h; exact cert83xSlice9) (forall_cons (fun _ h => by cases h; exact cert83xSlice10) (forall_cons (fun _ h => by cases h; exact cert83xSlice11) (forall_cons (fun _ h => by cases h; exact cert83xSlice12) (forall_cons (fun _ h => by cases h; exact cert83xSlice13) (forall_cons (fun _ h => by cases h; exact cert83xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert83xEmpty : BT (List (List Nat)) := BT.empty
lemma cert83xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG (6 - 1) xs.toFinset) cert83xEmpty := trivial
def cert83xBlock6_0Specs : List PoolSpec := []
def cert83xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock6_0Specs
def cert83xBlock6_0 : List NodeSpec := [([9,0,1,2,3,10,6],[],[]),([27,0,1,28,4,5,6],[],[])]
lemma cert83xBlock6_0Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock6_0Pools cert83xAutos cert83xEmpty 6 cert83xBlock6_0 = true := by decide +kernel
lemma cert83xBlock6_0Mem : ∀ ns ∈ cert83xBlock6_0, Impossible cert83xG 6 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xEmptyOk cert83xBlock6_0Ok
def cert83xNodes6 : List NodeSpec := cert83xBlock6_0
def cert83xBucket6 : BT (List (List Nat)) := buildBucketsBT cert83xW cert83xNodes6
lemma cert83xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG 6 xs.toFinset) cert83xBucket6 := buildBucketsBT_of_mem cert83xBlock6_0Mem
def cert83xBlock7_0Specs : List PoolSpec := [(6,[]),(3,[]),(10,[(1,3,4),(2,20,6)])]
def cert83xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert83xW cert83xR cert83xSlices cert83xBlock7_0Specs
def cert83xBlock7_0 : List NodeSpec := [([12,0,1,2,3,4,5,6],[0],[]),([24,0,1,2,3,4,5,6],[2],[]),([29,0,1,2,3,4,5,6],[1],[])]
lemma cert83xBlock7_0Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_0Pools cert83xAutos cert83xBucket6 7 cert83xBlock7_0 = true := by decide +kernel
lemma cert83xBlock7_0Mem : ∀ ns ∈ cert83xBlock7_0, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket6Ok cert83xBlock7_0Ok
def cert83xBlock7_1Specs : List PoolSpec := [(6,[]),(9,[(1,2,4),(2,8,5)]),(10,[(1,2,4),(2,8,5)])]
def cert83xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert83xW cert83xR cert83xSlices cert83xBlock7_1Specs
def cert83xBlock7_1 : List NodeSpec := [([11,0,1,2,3,4,6],[1,2],[]),([9,0,1,2,3,8,5,6],[0],[0]),([16,0,1,2,3,4,5,6],[],[])]
lemma cert83xBlock7_1Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_1Pools cert83xAutos cert83xBucket6 7 cert83xBlock7_1 = true := by decide +kernel
lemma cert83xBlock7_1Mem : ∀ ns ∈ cert83xBlock7_1, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket6Ok cert83xBlock7_1Ok
def cert83xBlock7_2Specs : List PoolSpec := [(3,[]),(9,[(1,5,6),(3,4,35)]),(10,[(1,5,6),(3,4,35)])]
def cert83xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert83xW cert83xR cert83xSlices cert83xBlock7_2Specs
def cert83xBlock7_2 : List NodeSpec := [([30,0,1,2,3,4,5,6],[],[]),([37,0,1,2,3,5,6],[1,2],[]),([27,0,1,2,4,5,25,6],[0],[0])]
lemma cert83xBlock7_2Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_2Pools cert83xAutos cert83xBucket6 7 cert83xBlock7_2 = true := by decide +kernel
lemma cert83xBlock7_2Mem : ∀ ns ∈ cert83xBlock7_2, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket6Ok cert83xBlock7_2Ok
def cert83xBlock7_3Specs : List PoolSpec := [(9,[(1,2,6),(3,3,14)]),(10,[(1,2,6),(3,3,14)])]
def cert83xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_3Specs
def cert83xBlock7_3 : List NodeSpec := [([15,0,1,2,4,5,6],[0,1],[]),([33,0,1,2,3,4,5,6],[],[]),([36,0,1,2,3,4,5,6],[],[])]
lemma cert83xBlock7_3Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_3Pools cert83xAutos cert83xBucket6 7 cert83xBlock7_3 = true := by decide +kernel
lemma cert83xBlock7_3Mem : ∀ ns ∈ cert83xBlock7_3, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket6Ok cert83xBlock7_3Ok
def cert83xBlock7_4Specs : List PoolSpec := [(9,[(1,3,5),(3,2,25)]),(10,[(1,3,5),(3,2,25)])]
def cert83xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_4Specs
def cert83xBlock7_4 : List NodeSpec := [([26,0,1,3,4,5,6],[0,1],[]),([0,1,2,3,40,4,5,6],[],[]),([0,1,2,3,34,4,5,6],[],[])]
lemma cert83xBlock7_4Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_4Pools cert83xAutos cert83xBucket6 7 cert83xBlock7_4 = true := by decide +kernel
lemma cert83xBlock7_4Mem : ∀ ns ∈ cert83xBlock7_4, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket6Ok cert83xBlock7_4Ok
def cert83xBlock7_5Specs : List PoolSpec := []
def cert83xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_5Specs
def cert83xBlock7_5 : List NodeSpec := [([0,1,2,3,4,31,5,6],[],[]),([0,1,2,3,4,18,5,6],[],[]),([0,1,2,3,4,5,6,23],[],[])]
lemma cert83xBlock7_5Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_5Pools cert83xAutos cert83xBucket6 7 cert83xBlock7_5 = true := by decide +kernel
lemma cert83xBlock7_5Mem : ∀ ns ∈ cert83xBlock7_5, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket6Ok cert83xBlock7_5Ok
def cert83xBlock7_6Specs : List PoolSpec := [(0,[]),(1,[])]
def cert83xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_6Specs
def cert83xBlock7_6 : List NodeSpec := [([0,1,2,3,4,19,6],[1],[]),([0,1,2,3,20,5,6,22],[0],[]),([0,1,2,4,20,5,6,21],[0],[])]
lemma cert83xBlock7_6Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_6Pools cert83xAutos cert83xBucket6 7 cert83xBlock7_6 = true := by decide +kernel
lemma cert83xBlock7_6Mem : ∀ ns ∈ cert83xBlock7_6, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket6Ok cert83xBlock7_6Ok
def cert83xBlock7_7Specs : List PoolSpec := [(1,[])]
def cert83xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert83xW cert83xR cert83xSlices cert83xBlock7_7Specs
def cert83xBlock7_7 : List NodeSpec := [([0,1,39,3,4,5,6],[0],[])]
lemma cert83xBlock7_7Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock7_7Pools cert83xAutos cert83xBucket6 7 cert83xBlock7_7 = true := by decide +kernel
lemma cert83xBlock7_7Mem : ∀ ns ∈ cert83xBlock7_7, Impossible cert83xG 7 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket6Ok cert83xBlock7_7Ok
def cert83xNodes7 : List NodeSpec := cert83xBlock7_0 ++ cert83xBlock7_1 ++ cert83xBlock7_2 ++ cert83xBlock7_3 ++ cert83xBlock7_4 ++ cert83xBlock7_5 ++ cert83xBlock7_6 ++ cert83xBlock7_7
def cert83xBucket7 : BT (List (List Nat)) := buildBucketsBT cert83xW cert83xNodes7
lemma cert83xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG 7 xs.toFinset) cert83xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert83xBlock7_0Mem cert83xBlock7_1Mem) cert83xBlock7_2Mem) cert83xBlock7_3Mem) cert83xBlock7_4Mem) cert83xBlock7_5Mem) cert83xBlock7_6Mem) cert83xBlock7_7Mem)
def cert83xBlock8_0Specs : List PoolSpec := [(6,[]),(7,[]),(12,[]),(14,[]),(3,[]),(13,[]),(1,[]),(10,[]),(5,[]),(8,[]),(9,[(3,3,6)]),(14,[(3,3,6)]),(9,[(3,4,6)]),(11,[(3,4,6)]),(9,[(3,5,6)])]
def cert83xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert83xW cert83xR cert83xSlices cert83xBlock8_0Specs
def cert83xBlock8_0 : List NodeSpec := [([38,0,1,2,3,4,5,6],[0,3,6,7,8,9,14],[0]),([9,0,1,2,3,4,5,6],[1,2,4,6,7,8,12,13],[0]),([27,0,1,2,3,4,5,6],[1,4,5,6,7,8,10,11],[0])]
lemma cert83xBlock8_0Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_0Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_0 = true := by decide +kernel
lemma cert83xBlock8_0Mem : ∀ ns ∈ cert83xBlock8_0, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_0Ok
def cert83xBlock8_1Specs : List PoolSpec := [(4,[]),(6,[]),(9,[(1,2,3)]),(10,[(1,2,3)]),(9,[(1,2,4)]),(7,[]),(12,[]),(0,[]),(11,[]),(14,[]),(10,[(1,2,4)]),(1,[]),(9,[(3,2,6)]),(10,[])]
def cert83xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert83xW cert83xR cert83xSlices cert83xBlock8_1Specs
def cert83xBlock8_1 : List NodeSpec := [([17,0,1,2,3,4,5,6],[0,5,6,8,11,12,13],[0]),([0,1,2,3,7,4,5,6],[0,1,2,3],[]),([0,1,2,3,4,8,5,6],[0,4,5,6,7,8,9,10],[0])]
lemma cert83xBlock8_1Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_1Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_1 = true := by decide +kernel
lemma cert83xBlock8_1Mem : ∀ ns ∈ cert83xBlock8_1, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_1Ok
def cert83xBlock8_2Specs : List PoolSpec := [(7,[]),(12,[]),(0,[]),(11,[]),(14,[]),(3,[]),(9,[(1,2,5)]),(10,[(1,2,5)]),(13,[]),(9,[(1,3,4)]),(5,[]),(10,[(1,3,4)]),(11,[(1,3,4)]),(14,[(1,3,4)]),(9,[(1,3,5)]),(8,[]),(10,[(1,3,5)])]
def cert83xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 5 cert83xW cert83xR cert83xSlices cert83xBlock8_2Specs
def cert83xBlock8_2 : List NodeSpec := [([0,1,2,3,4,20,5,6],[0,1,2,5,8,9,10,11,12,13],[0]),([0,1,2,3,4,5,13,6],[0,5,6,7],[]),([0,1,2,3,4,5,25,6],[2,3,4,8,10,14,15,16],[0])]
lemma cert83xBlock8_2Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_2Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_2 = true := by decide +kernel
lemma cert83xBlock8_2Mem : ∀ ns ∈ cert83xBlock8_2, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_2Ok
def cert83xBlock8_3Specs : List PoolSpec := [(4,[]),(7,[]),(12,[]),(0,[]),(14,[]),(3,[]),(9,[(1,2,6)]),(13,[]),(10,[(1,2,6)]),(5,[]),(8,[]),(9,[(1,3,6)]),(10,[(1,3,6)]),(2,[]),(9,[(1,4,5)]),(10,[(1,4,5)])]
def cert83xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert83xW cert83xR cert83xSlices cert83xBlock8_3Specs
def cert83xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,32,6],[10,13,14,15],[]),([0,1,2,3,4,5,6,14],[0,1,2,4,6,7,8],[0]),([0,1,2,3,4,5,6,21],[1,3,5,7,9,11,12],[0])]
lemma cert83xBlock8_3Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_3Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_3 = true := by decide +kernel
lemma cert83xBlock8_3Mem : ∀ ns ∈ cert83xBlock8_3, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_3Ok
def cert83xBlock8_4Specs : List PoolSpec := [(6,[]),(7,[]),(12,[]),(0,[]),(11,[]),(3,[]),(5,[]),(8,[]),(9,[(1,4,6)]),(10,[(1,4,6)]),(9,[(1,5,6)]),(10,[(1,5,6)])]
def cert83xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert83xW cert83xR cert83xSlices cert83xBlock8_4Specs
def cert83xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,22],[1,2,3,5,6,8,9],[0]),([0,1,2,3,4,5,6,35],[0,2,4,6,7,10,11],[0])]
lemma cert83xBlock8_4Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock8_4Pools cert83xAutos cert83xBucket7 8 cert83xBlock8_4 = true := by decide +kernel
lemma cert83xBlock8_4Mem : ∀ ns ∈ cert83xBlock8_4, Impossible cert83xG 8 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket7Ok cert83xBlock8_4Ok
def cert83xNodes8 : List NodeSpec := cert83xBlock8_0 ++ cert83xBlock8_1 ++ cert83xBlock8_2 ++ cert83xBlock8_3 ++ cert83xBlock8_4
def cert83xBucket8 : BT (List (List Nat)) := buildBucketsBT cert83xW cert83xNodes8
lemma cert83xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG 8 xs.toFinset) cert83xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert83xBlock8_0Mem cert83xBlock8_1Mem) cert83xBlock8_2Mem) cert83xBlock8_3Mem) cert83xBlock8_4Mem)
def cert83xBlock9_0Specs : List PoolSpec := [(12,[]),(11,[]),(14,[]),(13,[]),(10,[]),(9,[])]
def cert83xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert83xW cert83xR cert83xSlices cert83xBlock9_0Specs
def cert83xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert83xBlock9_0Ok : checkNodesBT cert83xW cert83xG cert83xMask cert83xBlock9_0Pools cert83xAutos cert83xBucket8 9 cert83xBlock9_0 = true := by decide +kernel
lemma cert83xBlock9_0Mem : ∀ ns ∈ cert83xBlock9_0, Impossible cert83xG 9 (nodeValsBT cert83xW ns).toFinset := checkNodesBT_mem (by decide) cert83xPairs cert83xWOk (buildPoolsBT_sound cert83xSlicesOk) cert83xAutosOk cert83xBucket8Ok cert83xBlock9_0Ok
def cert83xNodes9 : List NodeSpec := cert83xBlock9_0
def cert83xBucket9 : BT (List (List Nat)) := buildBucketsBT cert83xW cert83xNodes9
lemma cert83xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert83xG 9 xs.toFinset) cert83xBucket9 := buildBucketsBT_of_mem cert83xBlock9_0Mem
lemma cert83xBound : Lower cert83xR cert83xG 10 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,4,132)]) (by decide +kernel) cert83xBucket9Ok (by decide +kernel)
def cert82xR := varsOf 255
def cert82xG : Nat := 0xfffffffffffffffcfffffffffffff0f0ffffffffffecffecffa0a0a0ffa0a0a0
lemma cert82xBound : Lower cert82xR cert82xG 11 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,64,66)]) (by decide +kernel) cert83xBound
namespace Graph12
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 2) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 6) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,7]⟩,⟨.and,[2,8]⟩,⟨.or,[1,3]⟩,⟨.and,[6,10]⟩,⟨.or,[3,7]⟩,⟨.and,[4,12]⟩,⟨.or,[6,7]⟩,⟨.and,[5,14]⟩,⟨.or,[9,11]⟩,⟨.or,[16,13]⟩,⟨.or,[17,15]⟩],18⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert82xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert82xG ≠ 0 := by decide
  have hlt : cert82xG < 2^256 := by decide
  have hbit : cert82xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert82xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert82xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph12
end Frontier
