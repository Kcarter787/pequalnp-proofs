import Graph10
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert62xR : List Nat := varsOf 120
def cert62xG : Nat := 0xffffff00ffff0000ff00ff00ff000000ffffff00ffff0000ff00ff00ff000000
def cert62xPos : List Nat := [24,24,40,40,104,104,112]
def cert62xNeg : List Nat := [8,16,8,32,72,96,96]
def cert62xMask : Nat := fullMask 7
def cert62xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x68),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert62xSteps : List (Nat × Nat × Nat) := []
def cert62xW : BT Decor := buildWiresBT 2 cert62xBase cert62xSteps
def cert62xAutoList : List (List (Nat × Nat)) := [[]]
def cert62xAutos : BT (List (Nat × Nat)) := btOfList 1 cert62xAutoList
lemma cert62xPairs : goodPairs cert62xG cert62xPos cert62xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert62xBaseOk : ∀ x ∈ cert62xBase, faithful cert62xPos cert62xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert62xWOk : btAll (fun x => faithful cert62xPos cert62xNeg x ∧ x.1 < 2^256) cert62xW := buildWiresBT_faithful cert62xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert62xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert62xG = cert62xG) cert62xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert62xSliceList : List (Option (Nat × Nat)) := []
def cert62xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert62xSliceList
lemma cert62xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert62xR cert62xG p.1 p.2) cert62xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert62xR cert62xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert62xEmpty : BT (List (List Nat)) := BT.empty
lemma cert62xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert62xG (3 - 1) xs.toFinset) cert62xEmpty := trivial
def cert62xBlock3_0Specs : List PoolSpec := []
def cert62xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert62xW cert62xR cert62xSlices cert62xBlock3_0Specs
def cert62xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert62xBlock3_0Ok : checkNodesBT cert62xW cert62xG cert62xMask cert62xBlock3_0Pools cert62xAutos cert62xEmpty 3 cert62xBlock3_0 = true := by decide +kernel
lemma cert62xBlock3_0Mem : ∀ ns ∈ cert62xBlock3_0, Impossible cert62xG 3 (nodeValsBT cert62xW ns).toFinset := checkNodesBT_mem (by decide) cert62xPairs cert62xWOk (buildPoolsBT_sound cert62xSlicesOk) cert62xAutosOk cert62xEmptyOk cert62xBlock3_0Ok
def cert62xNodes3 : List NodeSpec := cert62xBlock3_0
def cert62xBucket3 : BT (List (List Nat)) := buildBucketsBT cert62xW cert62xNodes3
lemma cert62xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert62xG 3 xs.toFinset) cert62xBucket3 := buildBucketsBT_of_mem cert62xBlock3_0Mem
lemma cert62xBound : Lower cert62xR cert62xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 6,16,80)]) (by decide +kernel) cert62xBucket3Ok (by decide +kernel)
def cert61xR := varsOf 124
def cert61xG : Nat := 0xfffffff0fffff0f0fff0fff0fff0f0f0fffffff0fffff0f0fff0fff0fff0f0f0
lemma cert61xBound : Lower cert61xR cert61xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert62xBound
def cert63xR := varsOf 121
def cert63xG : Nat := 0xffffffaaffffaaaaffaaffaaffaaaaaaffffffaaffffaaaaffaaffaaffaaaaaa
lemma cert63xBound : Lower cert63xR cert63xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert62xBound
def cert65xR : List Nat := varsOf 165
def cert65xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def cert65xPos : List Nat := [5,5,37,37,132,132,161]
def cert65xNeg : List Nat := [1,4,33,36,4,128,33]
def cert65xMask : Nat := fullMask 7
def cert65xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert65xSteps : List (Nat × Nat × Nat) := []
def cert65xW : BT Decor := buildWiresBT 2 cert65xBase cert65xSteps
def cert65xAutoList : List (List (Nat × Nat)) := [[]]
def cert65xAutos : BT (List (Nat × Nat)) := btOfList 1 cert65xAutoList
lemma cert65xPairs : goodPairs cert65xG cert65xPos cert65xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert65xBaseOk : ∀ x ∈ cert65xBase, faithful cert65xPos cert65xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert65xWOk : btAll (fun x => faithful cert65xPos cert65xNeg x ∧ x.1 < 2^256) cert65xW := buildWiresBT_faithful cert65xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert65xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert65xG = cert65xG) cert65xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert65xSliceList : List (Option (Nat × Nat)) := []
def cert65xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert65xSliceList
lemma cert65xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert65xR cert65xG p.1 p.2) cert65xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert65xR cert65xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert65xEmpty : BT (List (List Nat)) := BT.empty
lemma cert65xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert65xG (3 - 1) xs.toFinset) cert65xEmpty := trivial
def cert65xBlock3_0Specs : List PoolSpec := []
def cert65xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert65xW cert65xR cert65xSlices cert65xBlock3_0Specs
def cert65xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert65xBlock3_0Ok : checkNodesBT cert65xW cert65xG cert65xMask cert65xBlock3_0Pools cert65xAutos cert65xEmpty 3 cert65xBlock3_0 = true := by decide +kernel
lemma cert65xBlock3_0Mem : ∀ ns ∈ cert65xBlock3_0, Impossible cert65xG 3 (nodeValsBT cert65xW ns).toFinset := checkNodesBT_mem (by decide) cert65xPairs cert65xWOk (buildPoolsBT_sound cert65xSlicesOk) cert65xAutosOk cert65xEmptyOk cert65xBlock3_0Ok
def cert65xNodes3 : List NodeSpec := cert65xBlock3_0
def cert65xBucket3 : BT (List (List Nat)) := buildBucketsBT cert65xW cert65xNodes3
lemma cert65xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert65xG 3 xs.toFinset) cert65xBucket3 := buildBucketsBT_of_mem cert65xBlock3_0Mem
lemma cert65xBound : Lower cert65xR cert65xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 5,128,160),(VAR 7,4,132)]) (by decide +kernel) cert65xBucket3Ok (by decide +kernel)
def cert64xR := varsOf 173
def cert64xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0
lemma cert64xBound : Lower cert64xR cert64xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,32,40)]) (by decide +kernel) cert65xBound
def cert66xR := varsOf 173
def cert66xG : Nat := 0xfffffffffff0fff0fffffffffff0fff0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
lemma cert66xBound : Lower cert66xR cert66xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert65xBound
def cert68xR : List Nat := varsOf 197
def cert68xG : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def cert68xPos : List Nat := [5,5,69,69,132,132,193]
def cert68xNeg : List Nat := [1,4,65,68,4,128,65]
def cert68xMask : Nat := fullMask 7
def cert68xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert68xSteps : List (Nat × Nat × Nat) := []
def cert68xW : BT Decor := buildWiresBT 2 cert68xBase cert68xSteps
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
def cert68xSliceList : List (Option (Nat × Nat)) := []
def cert68xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert68xSliceList
lemma cert68xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert68xR cert68xG p.1 p.2) cert68xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert68xR cert68xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert68xEmpty : BT (List (List Nat)) := BT.empty
lemma cert68xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert68xG (3 - 1) xs.toFinset) cert68xEmpty := trivial
def cert68xBlock3_0Specs : List PoolSpec := []
def cert68xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert68xW cert68xR cert68xSlices cert68xBlock3_0Specs
def cert68xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert68xBlock3_0Ok : checkNodesBT cert68xW cert68xG cert68xMask cert68xBlock3_0Pools cert68xAutos cert68xEmpty 3 cert68xBlock3_0 = true := by decide +kernel
lemma cert68xBlock3_0Mem : ∀ ns ∈ cert68xBlock3_0, Impossible cert68xG 3 (nodeValsBT cert68xW ns).toFinset := checkNodesBT_mem (by decide) cert68xPairs cert68xWOk (buildPoolsBT_sound cert68xSlicesOk) cert68xAutosOk cert68xEmptyOk cert68xBlock3_0Ok
def cert68xNodes3 : List NodeSpec := cert68xBlock3_0
def cert68xBucket3 : BT (List (List Nat)) := buildBucketsBT cert68xW cert68xNodes3
lemma cert68xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert68xG 3 xs.toFinset) cert68xBucket3 := buildBucketsBT_of_mem cert68xBlock3_0Mem
lemma cert68xBound : Lower cert68xR cert68xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 6,128,192),(VAR 7,4,132)]) (by decide +kernel) cert68xBucket3Ok (by decide +kernel)
def cert67xR := varsOf 213
def cert67xG : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0
lemma cert67xBound : Lower cert67xR cert67xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,64,80)]) (by decide +kernel) cert68xBound
def cert69xR := varsOf 213
def cert69xG : Nat := 0xfffffffffffffffffffff0f0fffff0f0ffffa0a0ffffa0a0ffffa0a0ffffa0a0
lemma cert69xBound : Lower cert69xR cert69xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert68xBound
def cert70xR := varsOf 229
def cert70xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
lemma cert70xBound : Lower cert70xR cert70xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,128,192)]) (by decide +kernel) cert65xBound
def cert71xR := varsOf 229
def cert71xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffffffa0a0a0a0ffffffffa0a0a0a0
lemma cert71xBound : Lower cert71xR cert71xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert68xBound
def cert72xR := varsOf 229
def cert72xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffa0a0a0a0a0a0a0a0
lemma cert72xBound : Lower cert72xR cert72xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert65xBound
def cert74xR : List Nat := varsOf 184
def cert74xG : Nat := 0xffffffffff000000ffffffffff000000ff00ff00ff000000ff00ff00ff000000
def cert74xPos : List Nat := [24,24,40,40,152,152,176]
def cert74xNeg : List Nat := [8,16,8,32,136,144,144]
def cert74xMask : Nat := fullMask 7
def cert74xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert74xSteps : List (Nat × Nat × Nat) := []
def cert74xW : BT Decor := buildWiresBT 2 cert74xBase cert74xSteps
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
def cert74xSliceList : List (Option (Nat × Nat)) := []
def cert74xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert74xSliceList
lemma cert74xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert74xR cert74xG p.1 p.2) cert74xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert74xR cert74xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert74xEmpty : BT (List (List Nat)) := BT.empty
lemma cert74xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert74xG (3 - 1) xs.toFinset) cert74xEmpty := trivial
def cert74xBlock3_0Specs : List PoolSpec := []
def cert74xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert74xW cert74xR cert74xSlices cert74xBlock3_0Specs
def cert74xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert74xBlock3_0Ok : checkNodesBT cert74xW cert74xG cert74xMask cert74xBlock3_0Pools cert74xAutos cert74xEmpty 3 cert74xBlock3_0 = true := by decide +kernel
lemma cert74xBlock3_0Mem : ∀ ns ∈ cert74xBlock3_0, Impossible cert74xG 3 (nodeValsBT cert74xW ns).toFinset := checkNodesBT_mem (by decide) cert74xPairs cert74xWOk (buildPoolsBT_sound cert74xSlicesOk) cert74xAutosOk cert74xEmptyOk cert74xBlock3_0Ok
def cert74xNodes3 : List NodeSpec := cert74xBlock3_0
def cert74xBucket3 : BT (List (List Nat)) := buildBucketsBT cert74xW cert74xNodes3
lemma cert74xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert74xG 3 xs.toFinset) cert74xBucket3 := buildBucketsBT_of_mem cert74xBlock3_0Mem
lemma cert74xBound : Lower cert74xR cert74xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 7,32,160)]) (by decide +kernel) cert74xBucket3Ok (by decide +kernel)
def cert75xR : List Nat := varsOf 216
def cert75xG : Nat := 0xffffffffffffffffff000000ff000000ffff0000ffff0000ff000000ff000000
def cert75xPos : List Nat := [24,24,80,80,152,152,200]
def cert75xNeg : List Nat := [8,16,16,64,136,144,136]
def cert75xMask : Nat := fullMask 7
def cert75xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73,0x51),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x26),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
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
lemma cert75xBound : Lower cert75xR cert75xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 6,16,80),(VAR 7,64,192)]) (by decide +kernel) cert75xBucket3Ok (by decide +kernel)
def cert73xR : List Nat := varsOf 248
def cert73xG : Nat := 0xffffffffffffffffffffffffff000000ffffff00ffff0000ff00ff00ff000000
def cert73xPos : List Nat := [24,24,24,24,24,24,40,40,40,40,40,40,56,80,80,80,80,104,104,112,112,152,152,160,160,176,176,192,192,200,200]
def cert73xNeg : List Nat := [8,16,48,72,136,144,8,32,48,72,96,136,48,16,64,96,144,72,96,48,96,136,144,32,128,48,144,64,128,72,136]
def cert73xMask : Nat := fullMask 31
def cert73xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x60661fff,0x60220a59),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x679f03f,0x6493126),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x79e1fc0,0x29c9584),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x781fe000,0x2816c608),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe00000,0x55610830)]
def cert73xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,1,7),(1,0,4),(3,2,9),(1,1,2),(3,0,11),(1,1,3),(1,1,4),(3,3,14),(1,2,3),(2,16,4),(1,2,4),(1,3,4)]
def cert73xW : BT Decor := buildWiresBT 5 cert73xBase cert73xSteps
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
def cert73xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4)]
def cert73xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert73xSliceList
lemma cert73xSlice0 : Slice cert73xR cert73xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert62xR) (qGoal := cert62xG) (by decide +kernel) cert62xBound
lemma cert73xSlice1 : Slice cert73xR cert73xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert74xR) (qGoal := cert74xG) (by decide +kernel) cert74xBound
lemma cert73xSlice2 : Slice cert73xR cert73xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert75xR) (qGoal := cert75xG) (by decide +kernel) cert75xBound
lemma cert73xSlice3 : Slice cert73xR cert73xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert73xSlice4 : Slice cert73xR cert73xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert73xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert73xR cert73xG p.1 p.2) cert73xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert73xR cert73xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert73xSlice0) (forall_cons (fun _ h => by cases h; exact cert73xSlice1) (forall_cons (fun _ h => by cases h; exact cert73xSlice2) (forall_cons (fun _ h => by cases h; exact cert73xSlice3) (forall_cons (fun _ h => by cases h; exact cert73xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert73xEmpty : BT (List (List Nat)) := BT.empty
lemma cert73xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert73xG (4 - 1) xs.toFinset) cert73xEmpty := trivial
def cert73xBlock4_0Specs : List PoolSpec := []
def cert73xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert73xW cert73xR cert73xSlices cert73xBlock4_0Specs
def cert73xBlock4_0 : List NodeSpec := [([17,0,1,2,3],[],[]),([15,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert73xBlock4_0Ok : checkNodesBT cert73xW cert73xG cert73xMask cert73xBlock4_0Pools cert73xAutos cert73xEmpty 4 cert73xBlock4_0 = true := by decide +kernel
lemma cert73xBlock4_0Mem : ∀ ns ∈ cert73xBlock4_0, Impossible cert73xG 4 (nodeValsBT cert73xW ns).toFinset := checkNodesBT_mem (by decide) cert73xPairs cert73xWOk (buildPoolsBT_sound cert73xSlicesOk) cert73xAutosOk cert73xEmptyOk cert73xBlock4_0Ok
def cert73xBlock4_1Specs : List PoolSpec := []
def cert73xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert73xW cert73xR cert73xSlices cert73xBlock4_1Specs
def cert73xBlock4_1 : List NodeSpec := [([8,0,2,3,4],[],[]),([12,1,2,3,4],[],[])]
lemma cert73xBlock4_1Ok : checkNodesBT cert73xW cert73xG cert73xMask cert73xBlock4_1Pools cert73xAutos cert73xEmpty 4 cert73xBlock4_1 = true := by decide +kernel
lemma cert73xBlock4_1Mem : ∀ ns ∈ cert73xBlock4_1, Impossible cert73xG 4 (nodeValsBT cert73xW ns).toFinset := checkNodesBT_mem (by decide) cert73xPairs cert73xWOk (buildPoolsBT_sound cert73xSlicesOk) cert73xAutosOk cert73xEmptyOk cert73xBlock4_1Ok
def cert73xNodes4 : List NodeSpec := cert73xBlock4_0 ++ cert73xBlock4_1
def cert73xBucket4 : BT (List (List Nat)) := buildBucketsBT cert73xW cert73xNodes4
lemma cert73xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert73xG 4 xs.toFinset) cert73xBucket4 := buildBucketsBT_of_mem (forall_append cert73xBlock4_0Mem cert73xBlock4_1Mem)
def cert73xBlock5_0Specs : List PoolSpec := [(4,[])]
def cert73xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert73xW cert73xR cert73xSlices cert73xBlock5_0Specs
def cert73xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[],[]),([0,1,2,11,3,4],[0],[0])]
lemma cert73xBlock5_0Ok : checkNodesBT cert73xW cert73xG cert73xMask cert73xBlock5_0Pools cert73xAutos cert73xBucket4 5 cert73xBlock5_0 = true := by decide +kernel
lemma cert73xBlock5_0Mem : ∀ ns ∈ cert73xBlock5_0, Impossible cert73xG 5 (nodeValsBT cert73xW ns).toFinset := checkNodesBT_mem (by decide) cert73xPairs cert73xWOk (buildPoolsBT_sound cert73xSlicesOk) cert73xAutosOk cert73xBucket4Ok cert73xBlock5_0Ok
def cert73xBlock5_1Specs : List PoolSpec := [(3,[]),(0,[])]
def cert73xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert73xW cert73xR cert73xSlices cert73xBlock5_1Specs
def cert73xBlock5_1 : List NodeSpec := [([0,1,2,3,7,4],[0],[0]),([0,1,2,3,13,4],[],[]),([0,1,2,3,16,4],[1],[0])]
lemma cert73xBlock5_1Ok : checkNodesBT cert73xW cert73xG cert73xMask cert73xBlock5_1Pools cert73xAutos cert73xBucket4 5 cert73xBlock5_1 = true := by decide +kernel
lemma cert73xBlock5_1Mem : ∀ ns ∈ cert73xBlock5_1, Impossible cert73xG 5 (nodeValsBT cert73xW ns).toFinset := checkNodesBT_mem (by decide) cert73xPairs cert73xWOk (buildPoolsBT_sound cert73xSlicesOk) cert73xAutosOk cert73xBucket4Ok cert73xBlock5_1Ok
def cert73xBlock5_2Specs : List PoolSpec := [(2,[]),(1,[])]
def cert73xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert73xW cert73xR cert73xSlices cert73xBlock5_2Specs
def cert73xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[1],[0]),([0,1,2,3,4,18],[],[])]
lemma cert73xBlock5_2Ok : checkNodesBT cert73xW cert73xG cert73xMask cert73xBlock5_2Pools cert73xAutos cert73xBucket4 5 cert73xBlock5_2 = true := by decide +kernel
lemma cert73xBlock5_2Mem : ∀ ns ∈ cert73xBlock5_2, Impossible cert73xG 5 (nodeValsBT cert73xW ns).toFinset := checkNodesBT_mem (by decide) cert73xPairs cert73xWOk (buildPoolsBT_sound cert73xSlicesOk) cert73xAutosOk cert73xBucket4Ok cert73xBlock5_2Ok
def cert73xBlock5_3Specs : List PoolSpec := []
def cert73xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert73xW cert73xR cert73xSlices cert73xBlock5_3Specs
def cert73xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert73xBlock5_3Ok : checkNodesBT cert73xW cert73xG cert73xMask cert73xBlock5_3Pools cert73xAutos cert73xBucket4 5 cert73xBlock5_3 = true := by decide +kernel
lemma cert73xBlock5_3Mem : ∀ ns ∈ cert73xBlock5_3, Impossible cert73xG 5 (nodeValsBT cert73xW ns).toFinset := checkNodesBT_mem (by decide) cert73xPairs cert73xWOk (buildPoolsBT_sound cert73xSlicesOk) cert73xAutosOk cert73xBucket4Ok cert73xBlock5_3Ok
def cert73xNodes5 : List NodeSpec := cert73xBlock5_0 ++ cert73xBlock5_1 ++ cert73xBlock5_2 ++ cert73xBlock5_3
def cert73xBucket5 : BT (List (List Nat)) := buildBucketsBT cert73xW cert73xNodes5
lemma cert73xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert73xG 5 xs.toFinset) cert73xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert73xBlock5_0Mem cert73xBlock5_1Mem) cert73xBlock5_2Mem) cert73xBlock5_3Mem)
def cert73xBlock6_0Specs : List PoolSpec := [(3,[]),(2,[]),(4,[]),(1,[]),(0,[])]
def cert73xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert73xW cert73xR cert73xSlices cert73xBlock6_0Specs
def cert73xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert73xBlock6_0Ok : checkNodesBT cert73xW cert73xG cert73xMask cert73xBlock6_0Pools cert73xAutos cert73xBucket5 6 cert73xBlock6_0 = true := by decide +kernel
lemma cert73xBlock6_0Mem : ∀ ns ∈ cert73xBlock6_0, Impossible cert73xG 6 (nodeValsBT cert73xW ns).toFinset := checkNodesBT_mem (by decide) cert73xPairs cert73xWOk (buildPoolsBT_sound cert73xSlicesOk) cert73xAutosOk cert73xBucket5Ok cert73xBlock6_0Ok
def cert73xNodes6 : List NodeSpec := cert73xBlock6_0
def cert73xBucket6 : BT (List (List Nat)) := buildBucketsBT cert73xW cert73xNodes6
lemma cert73xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert73xG 6 xs.toFinset) cert73xBucket6 := buildBucketsBT_of_mem cert73xBlock6_0Mem
lemma cert73xBound : Lower cert73xR cert73xG 7 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) cert73xBucket6Ok (by decide +kernel)
def cert77xR : List Nat := varsOf 172
def cert77xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0ff00ff0000000000ff00ff0000000000
def cert77xPos : List Nat := [40,40,44,44,132,140,160,160]
def cert77xNeg : List Nat := [8,32,12,36,4,12,32,128]
def cert77xMask : Nat := fullMask 8
def cert77xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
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
lemma cert77xBound : Lower cert77xR cert77xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 3,32,40),(VAR 5,8,40),(VAR 7,4,132)]) (by decide +kernel) cert77xBucket3Ok (by decide +kernel)
def cert76xR : List Nat := varsOf 189
def cert76xG : Nat := 0xfffffffffff0f0f0fffffffffff0f0f0ffa0ffa0ffa0a0a0ffa0ffa0ffa0a0a0
def cert76xPos : List Nat := [5,5,13,13,21,21,24,24,25,25,28,28,37,37,40,40,41,44,132,132,140,148,152,152,160,161,176]
def cert76xNeg : List Nat := [1,4,9,12,17,20,8,16,9,17,12,20,33,36,8,32,9,12,4,128,12,20,136,144,128,33,144]
def cert76xMask : Nat := fullMask 27
def cert76xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x201333f,0x2011315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3e3c3f,0x362c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xd3cfcc,0x53454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4e00ff0,0x4a00ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x703f000,0x200b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x5c80000)]
def cert76xSteps : List (Nat × Nat × Nat) := []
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
def cert76xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 17 0,4),some (subcubeFast 8 16,4),some (subcubeFast 4 1,4)]
def cert76xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert76xSliceList
lemma cert76xSlice0 : Slice cert76xR cert76xG (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert77xR) (qGoal := cert77xG) (by decide +kernel) cert77xBound
lemma cert76xSlice1 : Slice cert76xR cert76xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert76xSlice2 : Slice cert76xR cert76xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert74xR) (qGoal := cert74xG) (by decide +kernel) cert74xBound
lemma cert76xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert76xR cert76xG p.1 p.2) cert76xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert76xR cert76xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert76xSlice0) (forall_cons (fun _ h => by cases h; exact cert76xSlice1) (forall_cons (fun _ h => by cases h; exact cert76xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert76xEmpty : BT (List (List Nat)) := BT.empty
lemma cert76xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert76xG (6 - 1) xs.toFinset) cert76xEmpty := trivial
def cert76xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert76xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert76xW cert76xR cert76xSlices cert76xBlock6_0Specs
def cert76xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert76xBlock6_0Ok : checkNodesBT cert76xW cert76xG cert76xMask cert76xBlock6_0Pools cert76xAutos cert76xEmpty 6 cert76xBlock6_0 = true := by decide +kernel
lemma cert76xBlock6_0Mem : ∀ ns ∈ cert76xBlock6_0, Impossible cert76xG 6 (nodeValsBT cert76xW ns).toFinset := checkNodesBT_mem (by decide) cert76xPairs cert76xWOk (buildPoolsBT_sound cert76xSlicesOk) cert76xAutosOk cert76xEmptyOk cert76xBlock6_0Ok
def cert76xNodes6 : List NodeSpec := cert76xBlock6_0
def cert76xBucket6 : BT (List (List Nat)) := buildBucketsBT cert76xW cert76xNodes6
lemma cert76xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert76xG 6 xs.toFinset) cert76xBucket6 := buildBucketsBT_of_mem cert76xBlock6_0Mem
lemma cert76xBound : Lower cert76xR cert76xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 7,4,132)]) (by decide +kernel) cert76xBucket6Ok (by decide +kernel)
def cert79xR : List Nat := varsOf 212
def cert79xG : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff00000000000000000000
def cert79xPos : List Nat := [80,80,84,84,132,148,192,192]
def cert79xNeg : List Nat := [16,64,20,68,4,20,64,128]
def cert79xMask : Nat := fullMask 8
def cert79xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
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
lemma cert79xBound : Lower cert79xR cert79xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 4,64,80),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert79xBucket3Ok (by decide +kernel)
def cert78xR : List Nat := varsOf 221
def cert78xG : Nat := 0xfffffffffffffffffff0f0f0fff0f0f0ffffa0a0ffffa0a0ffa0a0a0ffa0a0a0
def cert78xPos : List Nat := [5,5,13,13,21,21,24,24,25,25,28,28,69,69,80,80,81,84,132,132,140,148,152,152,193,200]
def cert78xNeg : List Nat := [1,4,9,12,17,20,8,16,9,17,12,20,65,68,16,64,17,20,4,128,12,20,136,144,65,136]
def cert78xMask : Nat := fullMask 26
def cert78xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x101333f,0x1011315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3e3c3f,0x362c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2d00fcc,0x250054c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xe3cff0,0xa34ab0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x303f000,0x100b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x2c80000)]
def cert78xSteps : List (Nat × Nat × Nat) := []
def cert78xW : BT Decor := buildWiresBT 3 cert78xBase cert78xSteps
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
def cert78xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 8,4),some (subcubeFast 9 0,4),some (subcubeFast 4 1,4)]
def cert78xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert78xSliceList
lemma cert78xSlice0 : Slice cert78xR cert78xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert78xSlice1 : Slice cert78xR cert78xG (subcubeFast 9 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert79xR) (qGoal := cert79xG) (by decide +kernel) cert79xBound
lemma cert78xSlice2 : Slice cert78xR cert78xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert75xR) (qGoal := cert75xG) (by decide +kernel) cert75xBound
lemma cert78xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert78xR cert78xG p.1 p.2) cert78xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert78xR cert78xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert78xSlice0) (forall_cons (fun _ h => by cases h; exact cert78xSlice1) (forall_cons (fun _ h => by cases h; exact cert78xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert78xEmpty : BT (List (List Nat)) := BT.empty
lemma cert78xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert78xG (6 - 1) xs.toFinset) cert78xEmpty := trivial
def cert78xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert78xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert78xW cert78xR cert78xSlices cert78xBlock6_0Specs
def cert78xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert78xBlock6_0Ok : checkNodesBT cert78xW cert78xG cert78xMask cert78xBlock6_0Pools cert78xAutos cert78xEmpty 6 cert78xBlock6_0 = true := by decide +kernel
lemma cert78xBlock6_0Mem : ∀ ns ∈ cert78xBlock6_0, Impossible cert78xG 6 (nodeValsBT cert78xW ns).toFinset := checkNodesBT_mem (by decide) cert78xPairs cert78xWOk (buildPoolsBT_sound cert78xSlicesOk) cert78xAutosOk cert78xEmptyOk cert78xBlock6_0Ok
def cert78xNodes6 : List NodeSpec := cert78xBlock6_0
def cert78xBucket6 : BT (List (List Nat)) := buildBucketsBT cert78xW cert78xNodes6
lemma cert78xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert78xG 6 xs.toFinset) cert78xBucket6 := buildBucketsBT_of_mem cert78xBlock6_0Mem
lemma cert78xBound : Lower cert78xR cert78xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert78xBucket6Ok (by decide +kernel)
def cert80xR : List Nat := varsOf 237
def cert80xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0
def cert80xPos : List Nat := [5,5,13,13,37,37,40,40,41,41,44,44,69,69,104,104,132,132,140,160,161,192,192,193,193,200,200]
def cert80xNeg : List Nat := [1,4,9,12,33,36,8,32,9,33,12,36,65,68,72,96,4,128,12,128,33,64,128,65,129,72,136]
def cert80xMask : Nat := fullMask 27
def cert80xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x190333f,0x1901315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73c3f,0x52c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x604cfcc,0x604454c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x18cff0,0x108ab0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert80xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert80xW : BT Decor := buildWiresBT 3 cert80xBase cert80xSteps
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
def cert80xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 72 0,4),some (subcubeFast 32 8,4),some (subcubeFast 5 0,4),some (subcubeFast 4 1,4)]
def cert80xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert80xSliceList
lemma cert80xSlice0 : Slice cert80xR cert80xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert80xSlice1 : Slice cert80xR cert80xG (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert80xSlice2 : Slice cert80xR cert80xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert80xSlice3 : Slice cert80xR cert80xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert80xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert80xR cert80xG p.1 p.2) cert80xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert80xR cert80xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert80xSlice0) (forall_cons (fun _ h => by cases h; exact cert80xSlice1) (forall_cons (fun _ h => by cases h; exact cert80xSlice2) (forall_cons (fun _ h => by cases h; exact cert80xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert80xEmpty : BT (List (List Nat)) := BT.empty
lemma cert80xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert80xG (5 - 1) xs.toFinset) cert80xEmpty := trivial
def cert80xBlock5_0Specs : List PoolSpec := []
def cert80xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert80xW cert80xR cert80xSlices cert80xBlock5_0Specs
def cert80xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert80xBlock5_0Ok : checkNodesBT cert80xW cert80xG cert80xMask cert80xBlock5_0Pools cert80xAutos cert80xEmpty 5 cert80xBlock5_0 = true := by decide +kernel
lemma cert80xBlock5_0Mem : ∀ ns ∈ cert80xBlock5_0, Impossible cert80xG 5 (nodeValsBT cert80xW ns).toFinset := checkNodesBT_mem (by decide) cert80xPairs cert80xWOk (buildPoolsBT_sound cert80xSlicesOk) cert80xAutosOk cert80xEmptyOk cert80xBlock5_0Ok
def cert80xNodes5 : List NodeSpec := cert80xBlock5_0
def cert80xBucket5 : BT (List (List Nat)) := buildBucketsBT cert80xW cert80xNodes5
lemma cert80xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert80xG 5 xs.toFinset) cert80xBucket5 := buildBucketsBT_of_mem cert80xBlock5_0Mem
def cert80xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert80xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert80xW cert80xR cert80xSlices cert80xBlock6_0Specs
def cert80xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert80xBlock6_0Ok : checkNodesBT cert80xW cert80xG cert80xMask cert80xBlock6_0Pools cert80xAutos cert80xBucket5 6 cert80xBlock6_0 = true := by decide +kernel
lemma cert80xBlock6_0Mem : ∀ ns ∈ cert80xBlock6_0, Impossible cert80xG 6 (nodeValsBT cert80xW ns).toFinset := checkNodesBT_mem (by decide) cert80xPairs cert80xWOk (buildPoolsBT_sound cert80xSlicesOk) cert80xAutosOk cert80xBucket5Ok cert80xBlock6_0Ok
def cert80xNodes6 : List NodeSpec := cert80xBlock6_0
def cert80xBucket6 : BT (List (List Nat)) := buildBucketsBT cert80xW cert80xNodes6
lemma cert80xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert80xG 6 xs.toFinset) cert80xBucket6 := buildBucketsBT_of_mem cert80xBlock6_0Mem
lemma cert80xBound : Lower cert80xR cert80xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,32,40),(VAR 5,8,40),(VAR 6,128,192),(VAR 7,4,132)]) (by decide +kernel) cert80xBucket6Ok (by decide +kernel)
def cert81xR : List Nat := varsOf 245
def cert81xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0
def cert81xPos : List Nat := [5,5,21,21,37,37,69,69,80,80,81,81,84,84,112,112,132,132,148,160,160,161,161,176,176,192,192]
def cert81xNeg : List Nat := [1,4,17,20,33,36,65,68,16,64,17,65,20,68,48,96,4,128,20,32,128,33,129,48,144,64,128]
def cert81xMask : Nat := fullMask 27
def cert81xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x600cff,0x600c55),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x730ff,0x530aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x184ff0c,0x184550c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1f8c030,0xa8c030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x600ffc0,0x200aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x5520000)]
def cert81xSteps : List (Nat × Nat × Nat) := [(3,3,5)]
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
def cert81xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 80 0,4),some (subcubeFast 64 16,4),some (subcubeFast 48 0,4),some (subcubeFast 5 0,4),some (subcubeFast 4 1,4)]
def cert81xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert81xSliceList
lemma cert81xSlice0 : Slice cert81xR cert81xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert81xSlice1 : Slice cert81xR cert81xG (subcubeFast 64 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert65xR) (qGoal := cert65xG) (by decide +kernel) cert65xBound
lemma cert81xSlice2 : Slice cert81xR cert81xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert68xR) (qGoal := cert68xG) (by decide +kernel) cert68xBound
lemma cert81xSlice3 : Slice cert81xR cert81xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert81xSlice4 : Slice cert81xR cert81xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert81xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert81xR cert81xG p.1 p.2) cert81xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert81xR cert81xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert81xSlice0) (forall_cons (fun _ h => by cases h; exact cert81xSlice1) (forall_cons (fun _ h => by cases h; exact cert81xSlice2) (forall_cons (fun _ h => by cases h; exact cert81xSlice3) (forall_cons (fun _ h => by cases h; exact cert81xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert81xEmpty : BT (List (List Nat)) := BT.empty
lemma cert81xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert81xG (5 - 1) xs.toFinset) cert81xEmpty := trivial
def cert81xBlock5_0Specs : List PoolSpec := []
def cert81xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert81xW cert81xR cert81xSlices cert81xBlock5_0Specs
def cert81xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert81xBlock5_0Ok : checkNodesBT cert81xW cert81xG cert81xMask cert81xBlock5_0Pools cert81xAutos cert81xEmpty 5 cert81xBlock5_0 = true := by decide +kernel
lemma cert81xBlock5_0Mem : ∀ ns ∈ cert81xBlock5_0, Impossible cert81xG 5 (nodeValsBT cert81xW ns).toFinset := checkNodesBT_mem (by decide) cert81xPairs cert81xWOk (buildPoolsBT_sound cert81xSlicesOk) cert81xAutosOk cert81xEmptyOk cert81xBlock5_0Ok
def cert81xNodes5 : List NodeSpec := cert81xBlock5_0
def cert81xBucket5 : BT (List (List Nat)) := buildBucketsBT cert81xW cert81xNodes5
lemma cert81xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert81xG 5 xs.toFinset) cert81xBucket5 := buildBucketsBT_of_mem cert81xBlock5_0Mem
def cert81xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert81xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert81xW cert81xR cert81xSlices cert81xBlock6_0Specs
def cert81xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert81xBlock6_0Ok : checkNodesBT cert81xW cert81xG cert81xMask cert81xBlock6_0Pools cert81xAutos cert81xBucket5 6 cert81xBlock6_0 = true := by decide +kernel
lemma cert81xBlock6_0Mem : ∀ ns ∈ cert81xBlock6_0, Impossible cert81xG 6 (nodeValsBT cert81xW ns).toFinset := checkNodesBT_mem (by decide) cert81xPairs cert81xWOk (buildPoolsBT_sound cert81xSlicesOk) cert81xAutosOk cert81xBucket5Ok cert81xBlock6_0Ok
def cert81xNodes6 : List NodeSpec := cert81xBlock6_0
def cert81xBucket6 : BT (List (List Nat)) := buildBucketsBT cert81xW cert81xNodes6
lemma cert81xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert81xG 6 xs.toFinset) cert81xBucket6 := buildBucketsBT_of_mem cert81xBlock6_0Mem
lemma cert81xBound : Lower cert81xR cert81xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,64,80),(VAR 5,128,160),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert81xBucket6Ok (by decide +kernel)
def cert60xR : List Nat := varsOf 253
def cert60xG : Nat := 0xfffffffffffffffffffffffffff0f0f0ffffffa0ffffa0a0ffa0ffa0ffa0a0a0
def cert60xPos : List Nat := [5,5,13,13,21,21,24,24,24,24,25,25,28,28,37,37,40,40,40,40,40,41,41,44,44,56,69,69,80,80,80,81,84,88,104,104,105,105,108,108,112,112,113,113,116,116,132,132,132,132,132,132,140,140,148,148,152,152,153,153,160,160,160,161,164,168,176,176,177,177,192,192,192,192,196,200,201,201,208,224]
def cert60xNeg : List Nat := [1,4,9,12,17,20,8,16,48,72,9,17,12,20,33,36,8,32,48,72,96,9,33,12,36,48,65,68,16,64,96,17,20,72,72,96,73,97,76,100,48,96,49,97,52,100,4,12,20,36,68,128,4,12,4,20,136,144,137,145,0,128,144,33,36,136,48,144,49,145,0,64,128,136,68,136,73,137,144,96]
def cert60xMask : Nat := fullMask 80
def cert60xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x30308c000c308c60cc3f,0x30308c000c3084604c15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x40100fff0c10d80f03f,0x40100f7f0c10980b02a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x38020f3000fe03ff3fcc,0x3a020520805600a9164c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x403c0fc03f03f2003ff0,0x403c4a811501920429b0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x803ff0003ffc03ffc000,0x801580023fa84356c100),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffc000003ffffc000000,0x948000042afe6c180200),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffc00000000000,0x6b2a6f08000000000000)]
def cert60xSteps : List (Nat × Nat × Nat) := [(1,2,3),(1,2,4),(1,2,5),(3,3,9),(3,5,6),(0,3,9),(2,9,6),(1,2,6),(3,4,14),(3,5,14),(3,2,6),(1,17,3),(1,17,5),(1,3,4),(3,2,20),(3,4,6),(0,2,20),(2,20,6),(1,3,5),(1,3,6),(3,4,26),(3,5,26),(3,3,6),(1,29,2),(1,29,4),(1,4,5),(1,4,6),(1,5,6),(1,32,6),(2,32,6),(3,5,33),(1,22,5),(3,4,34),(1,11,4)]
def cert60xW : BT Decor := buildWiresBT 6 cert60xBase cert60xSteps
def cert60xAutoList : List (List (Nat × Nat)) := [[]]
def cert60xAutos : BT (List (Nat × Nat)) := btOfList 1 cert60xAutoList
lemma cert60xPairs : goodPairs cert60xG cert60xPos cert60xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert60xBaseOk : ∀ x ∈ cert60xBase, faithful cert60xPos cert60xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert60xWOk : btAll (fun x => faithful cert60xPos cert60xNeg x ∧ x.1 < 2^256) cert60xW := buildWiresBT_faithful cert60xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert60xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert60xG = cert60xG) cert60xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert60xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 1,5),some (subcubeFast 128 4,5),some (subcubeFast 80 0,5),some (subcubeFast 64 16,5),some (subcubeFast 40 0,5),some (subcubeFast 32 8,5),some (subcubeFast 24 0,5),some (subcubeFast 16 8,5),some (subcubeFast 8 16,5),some (subcubeFast 5 0,7),some (subcubeFast 4 1,7),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7)]
def cert60xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert60xSliceList
lemma cert60xSlice0 : Slice cert60xR cert60xG (subcubeFast 128 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert61xR) (qGoal := cert61xG) (by decide +kernel) cert61xBound
lemma cert60xSlice1 : Slice cert60xR cert60xG (subcubeFast 128 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert63xR) (qGoal := cert63xG) (by decide +kernel) cert63xBound
lemma cert60xSlice2 : Slice cert60xR cert60xG (subcubeFast 80 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert64xR) (qGoal := cert64xG) (by decide +kernel) cert64xBound
lemma cert60xSlice3 : Slice cert60xR cert60xG (subcubeFast 64 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert66xR) (qGoal := cert66xG) (by decide +kernel) cert66xBound
lemma cert60xSlice4 : Slice cert60xR cert60xG (subcubeFast 40 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert67xR) (qGoal := cert67xG) (by decide +kernel) cert67xBound
lemma cert60xSlice5 : Slice cert60xR cert60xG (subcubeFast 32 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert69xR) (qGoal := cert69xG) (by decide +kernel) cert69xBound
lemma cert60xSlice6 : Slice cert60xR cert60xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert70xR) (qGoal := cert70xG) (by decide +kernel) cert70xBound
lemma cert60xSlice7 : Slice cert60xR cert60xG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert71xR) (qGoal := cert71xG) (by decide +kernel) cert71xBound
lemma cert60xSlice8 : Slice cert60xR cert60xG (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert72xR) (qGoal := cert72xG) (by decide +kernel) cert72xBound
lemma cert60xSlice9 : Slice cert60xR cert60xG (subcubeFast 5 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert73xR) (qGoal := cert73xG) (by decide +kernel) cert73xBound
lemma cert60xSlice10 : Slice cert60xR cert60xG (subcubeFast 4 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert73xR) (qGoal := cert73xG) (by decide +kernel) cert73xBound
lemma cert60xSlice11 : Slice cert60xR cert60xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert76xR) (qGoal := cert76xG) (by decide +kernel) cert76xBound
lemma cert60xSlice12 : Slice cert60xR cert60xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert78xR) (qGoal := cert78xG) (by decide +kernel) cert78xBound
lemma cert60xSlice13 : Slice cert60xR cert60xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert80xR) (qGoal := cert80xG) (by decide +kernel) cert80xBound
lemma cert60xSlice14 : Slice cert60xR cert60xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert81xR) (qGoal := cert81xG) (by decide +kernel) cert81xBound
lemma cert60xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert60xR cert60xG p.1 p.2) cert60xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert60xR cert60xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert60xSlice0) (forall_cons (fun _ h => by cases h; exact cert60xSlice1) (forall_cons (fun _ h => by cases h; exact cert60xSlice2) (forall_cons (fun _ h => by cases h; exact cert60xSlice3) (forall_cons (fun _ h => by cases h; exact cert60xSlice4) (forall_cons (fun _ h => by cases h; exact cert60xSlice5) (forall_cons (fun _ h => by cases h; exact cert60xSlice6) (forall_cons (fun _ h => by cases h; exact cert60xSlice7) (forall_cons (fun _ h => by cases h; exact cert60xSlice8) (forall_cons (fun _ h => by cases h; exact cert60xSlice9) (forall_cons (fun _ h => by cases h; exact cert60xSlice10) (forall_cons (fun _ h => by cases h; exact cert60xSlice11) (forall_cons (fun _ h => by cases h; exact cert60xSlice12) (forall_cons (fun _ h => by cases h; exact cert60xSlice13) (forall_cons (fun _ h => by cases h; exact cert60xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert60xEmpty : BT (List (List Nat)) := BT.empty
lemma cert60xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert60xG (6 - 1) xs.toFinset) cert60xEmpty := trivial
def cert60xBlock6_0Specs : List PoolSpec := []
def cert60xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert60xW cert60xR cert60xSlices cert60xBlock6_0Specs
def cert60xBlock6_0 : List NodeSpec := [([11,0,1,2,12,4,6],[],[]),([22,0,1,23,3,5,6],[],[])]
lemma cert60xBlock6_0Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock6_0Pools cert60xAutos cert60xEmpty 6 cert60xBlock6_0 = true := by decide +kernel
lemma cert60xBlock6_0Mem : ∀ ns ∈ cert60xBlock6_0, Impossible cert60xG 6 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xEmptyOk cert60xBlock6_0Ok
def cert60xNodes6 : List NodeSpec := cert60xBlock6_0
def cert60xBucket6 : BT (List (List Nat)) := buildBucketsBT cert60xW cert60xNodes6
lemma cert60xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert60xG 6 xs.toFinset) cert60xBucket6 := buildBucketsBT_of_mem cert60xBlock6_0Mem
def cert60xBlock7_0Specs : List PoolSpec := [(6,[]),(4,[]),(10,[(1,4,5),(2,32,6)])]
def cert60xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert60xW cert60xR cert60xSlices cert60xBlock7_0Specs
def cert60xBlock7_0 : List NodeSpec := [([24,0,1,2,3,4,5,6],[0],[]),([13,0,1,2,3,4,5,6],[1],[]),([36,0,1,2,3,4,5,6],[2],[])]
lemma cert60xBlock7_0Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock7_0Pools cert60xAutos cert60xBucket6 7 cert60xBlock7_0 = true := by decide +kernel
lemma cert60xBlock7_0Mem : ∀ ns ∈ cert60xBlock7_0, Impossible cert60xG 7 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket6Ok cert60xBlock7_0Ok
def cert60xBlock7_1Specs : List PoolSpec := [(4,[]),(9,[(1,3,6),(3,5,26)]),(10,[(1,3,6),(3,5,26)])]
def cert60xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert60xW cert60xR cert60xSlices cert60xBlock7_1Specs
def cert60xBlock7_1 : List NodeSpec := [([11,0,1,2,3,4,9,6],[0],[0]),([16,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,4,6],[1,2],[])]
lemma cert60xBlock7_1Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock7_1Pools cert60xAutos cert60xBucket6 7 cert60xBlock7_1 = true := by decide +kernel
lemma cert60xBlock7_1Mem : ∀ ns ∈ cert60xBlock7_1, Impossible cert60xG 7 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket6Ok cert60xBlock7_1Ok
def cert60xBlock7_2Specs : List PoolSpec := [(6,[]),(9,[(1,2,6),(3,4,14)]),(10,[(1,2,6),(3,4,14)])]
def cert60xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert60xW cert60xR cert60xSlices cert60xBlock7_2Specs
def cert60xBlock7_2 : List NodeSpec := [([37,0,1,2,3,4,5,6],[],[]),([22,0,1,2,3,20,5,6],[0],[0]),([15,0,1,2,3,5,6],[1,2],[])]
lemma cert60xBlock7_2Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock7_2Pools cert60xAutos cert60xBucket6 7 cert60xBlock7_2 = true := by decide +kernel
lemma cert60xBlock7_2Mem : ∀ ns ∈ cert60xBlock7_2, Impossible cert60xG 7 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket6Ok cert60xBlock7_2Ok
def cert60xBlock7_3Specs : List PoolSpec := [(9,[(1,2,5),(3,3,9)]),(10,[(1,2,5),(3,3,9)])]
def cert60xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert60xW cert60xR cert60xSlices cert60xBlock7_3Specs
def cert60xBlock7_3 : List NodeSpec := [([27,0,1,2,3,4,5,6],[],[]),([39,0,1,2,3,4,5,6],[],[]),([10,0,1,2,4,5,6],[0,1],[])]
lemma cert60xBlock7_3Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock7_3Pools cert60xAutos cert60xBucket6 7 cert60xBlock7_3 = true := by decide +kernel
lemma cert60xBlock7_3Mem : ∀ ns ∈ cert60xBlock7_3, Impossible cert60xG 7 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket6Ok cert60xBlock7_3Ok
def cert60xBlock7_4Specs : List PoolSpec := [(9,[(1,3,4),(3,2,20)]),(10,[(1,3,4),(3,2,20)])]
def cert60xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert60xW cert60xR cert60xSlices cert60xBlock7_4Specs
def cert60xBlock7_4 : List NodeSpec := [([21,0,1,3,4,5,6],[0,1],[]),([0,1,2,3,4,40,5,6],[],[]),([0,1,2,3,4,31,5,6],[],[])]
lemma cert60xBlock7_4Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock7_4Pools cert60xAutos cert60xBucket6 7 cert60xBlock7_4 = true := by decide +kernel
lemma cert60xBlock7_4Mem : ∀ ns ∈ cert60xBlock7_4, Impossible cert60xG 7 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket6Ok cert60xBlock7_4Ok
def cert60xBlock7_5Specs : List PoolSpec := []
def cert60xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert60xW cert60xR cert60xSlices cert60xBlock7_5Specs
def cert60xBlock7_5 : List NodeSpec := [([0,1,2,3,4,5,38,6],[],[]),([0,1,2,3,4,5,19,6],[],[]),([0,1,2,3,4,5,6,35],[],[])]
lemma cert60xBlock7_5Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock7_5Pools cert60xAutos cert60xBucket6 7 cert60xBlock7_5 = true := by decide +kernel
lemma cert60xBlock7_5Mem : ∀ ns ∈ cert60xBlock7_5, Impossible cert60xG 7 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket6Ok cert60xBlock7_5Ok
def cert60xBlock7_6Specs : List PoolSpec := [(0,[]),(1,[])]
def cert60xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert60xW cert60xR cert60xSlices cert60xBlock7_6Specs
def cert60xBlock7_6 : List NodeSpec := [([0,1,2,3,4,32,6,34],[0],[]),([0,1,2,3,5,32,6,33],[0],[]),([0,1,2,18,4,5,6],[1],[])]
lemma cert60xBlock7_6Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock7_6Pools cert60xAutos cert60xBucket6 7 cert60xBlock7_6 = true := by decide +kernel
lemma cert60xBlock7_6Mem : ∀ ns ∈ cert60xBlock7_6, Impossible cert60xG 7 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket6Ok cert60xBlock7_6Ok
def cert60xBlock7_7Specs : List PoolSpec := [(1,[])]
def cert60xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert60xW cert60xR cert60xSlices cert60xBlock7_7Specs
def cert60xBlock7_7 : List NodeSpec := [([0,1,30,3,4,5,6],[0],[])]
lemma cert60xBlock7_7Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock7_7Pools cert60xAutos cert60xBucket6 7 cert60xBlock7_7 = true := by decide +kernel
lemma cert60xBlock7_7Mem : ∀ ns ∈ cert60xBlock7_7, Impossible cert60xG 7 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket6Ok cert60xBlock7_7Ok
def cert60xNodes7 : List NodeSpec := cert60xBlock7_0 ++ cert60xBlock7_1 ++ cert60xBlock7_2 ++ cert60xBlock7_3 ++ cert60xBlock7_4 ++ cert60xBlock7_5 ++ cert60xBlock7_6 ++ cert60xBlock7_7
def cert60xBucket7 : BT (List (List Nat)) := buildBucketsBT cert60xW cert60xNodes7
lemma cert60xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert60xG 7 xs.toFinset) cert60xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert60xBlock7_0Mem cert60xBlock7_1Mem) cert60xBlock7_2Mem) cert60xBlock7_3Mem) cert60xBlock7_4Mem) cert60xBlock7_5Mem) cert60xBlock7_6Mem) cert60xBlock7_7Mem)
def cert60xBlock8_0Specs : List PoolSpec := [(3,[]),(7,[]),(4,[]),(5,[]),(11,[]),(14,[]),(12,[]),(1,[]),(10,[]),(8,[]),(2,[]),(9,[(3,3,6)]),(9,[(3,4,6)]),(14,[(3,4,6)]),(9,[(3,5,6)]),(13,[(3,5,6)])]
def cert60xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert60xW cert60xR cert60xSlices cert60xBlock8_0Specs
def cert60xBlock8_0 : List NodeSpec := [([11,0,1,2,3,4,5,6],[0,1,2,4,7,8,14,15],[0]),([22,0,1,2,3,4,5,6],[3,6,7,8,9,10,12,13],[0]),([29,0,1,2,3,4,5,6],[0,2,5,7,8,9,11],[0])]
lemma cert60xBlock8_0Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock8_0Pools cert60xAutos cert60xBucket7 8 cert60xBlock8_0 = true := by decide +kernel
lemma cert60xBlock8_0Mem : ∀ ns ∈ cert60xBlock8_0, Impossible cert60xG 8 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket7Ok cert60xBlock8_0Ok
def cert60xBlock8_1Specs : List PoolSpec := [(3,[]),(6,[]),(9,[(1,2,3)]),(10,[(1,2,3)]),(7,[]),(4,[]),(9,[(1,2,4)]),(10,[(1,2,4)]),(5,[]),(13,[]),(1,[]),(9,[(3,2,6)]),(10,[])]
def cert60xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert60xW cert60xR cert60xSlices cert60xBlock8_1Specs
def cert60xBlock8_1 : List NodeSpec := [([17,0,1,2,3,4,5,6],[0,4,8,9,10,11,12],[0]),([0,1,2,3,7,4,5,6],[0,1,2,3],[]),([0,1,2,3,4,8,5,6],[4,5,6,7],[])]
lemma cert60xBlock8_1Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock8_1Pools cert60xAutos cert60xBucket7 8 cert60xBlock8_1 = true := by decide +kernel
lemma cert60xBlock8_1Mem : ∀ ns ∈ cert60xBlock8_1, Impossible cert60xG 8 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket7Ok cert60xBlock8_1Ok
def cert60xBlock8_2Specs : List PoolSpec := [(3,[]),(7,[]),(9,[(1,2,5)]),(5,[]),(11,[]),(0,[]),(13,[]),(14,[]),(10,[(1,2,5)]),(12,[]),(9,[(1,3,4)]),(8,[]),(10,[(1,3,4)]),(2,[]),(9,[(1,3,5)]),(10,[(1,3,5)])]
def cert60xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert60xW cert60xR cert60xSlices cert60xBlock8_2Specs
def cert60xBlock8_2 : List NodeSpec := [([0,1,2,3,4,20,5,6],[0,5,6,7,9,10,11,12],[0]),([0,1,2,3,4,5,9,6],[1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,5,25,6],[11,13,14,15],[])]
lemma cert60xBlock8_2Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock8_2Pools cert60xAutos cert60xBucket7 8 cert60xBlock8_2 = true := by decide +kernel
lemma cert60xBlock8_2Mem : ∀ ns ∈ cert60xBlock8_2, Impossible cert60xG 8 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket7Ok cert60xBlock8_2Ok
def cert60xBlock8_3Specs : List PoolSpec := [(3,[]),(6,[]),(7,[]),(4,[]),(5,[]),(11,[]),(0,[]),(13,[]),(14,[]),(9,[(1,2,6)]),(12,[]),(10,[(1,2,6)]),(8,[]),(9,[(1,3,6)]),(10,[(1,3,6)]),(9,[(1,4,5)]),(10,[(1,4,5)]),(13,[(1,4,5)]),(14,[(1,4,5)])]
def cert60xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert60xW cert60xR cert60xSlices cert60xBlock8_3Specs
def cert60xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,32,6],[0,1,4,5,6,10,15,16,17,18],[0]),([0,1,2,3,4,5,6,14],[0,2,4,8,9,10,11],[0]),([0,1,2,3,4,5,6,26],[0,3,5,7,12,13,14],[0])]
lemma cert60xBlock8_3Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock8_3Pools cert60xAutos cert60xBucket7 8 cert60xBlock8_3 = true := by decide +kernel
lemma cert60xBlock8_3Mem : ∀ ns ∈ cert60xBlock8_3, Impossible cert60xG 8 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket7Ok cert60xBlock8_3Ok
def cert60xBlock8_4Specs : List PoolSpec := [(3,[]),(7,[]),(4,[]),(5,[]),(11,[]),(0,[]),(12,[]),(8,[]),(2,[]),(9,[(1,4,6)]),(10,[(1,4,6)]),(9,[(1,5,6)]),(10,[(1,5,6)])]
def cert60xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert60xW cert60xR cert60xSlices cert60xBlock8_4Specs
def cert60xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,33],[3,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,34],[0,1,2,4,5,11,12],[0])]
lemma cert60xBlock8_4Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock8_4Pools cert60xAutos cert60xBucket7 8 cert60xBlock8_4 = true := by decide +kernel
lemma cert60xBlock8_4Mem : ∀ ns ∈ cert60xBlock8_4, Impossible cert60xG 8 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket7Ok cert60xBlock8_4Ok
def cert60xNodes8 : List NodeSpec := cert60xBlock8_0 ++ cert60xBlock8_1 ++ cert60xBlock8_2 ++ cert60xBlock8_3 ++ cert60xBlock8_4
def cert60xBucket8 : BT (List (List Nat)) := buildBucketsBT cert60xW cert60xNodes8
lemma cert60xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert60xG 8 xs.toFinset) cert60xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert60xBlock8_0Mem cert60xBlock8_1Mem) cert60xBlock8_2Mem) cert60xBlock8_3Mem) cert60xBlock8_4Mem)
def cert60xBlock9_0Specs : List PoolSpec := [(11,[]),(13,[]),(14,[]),(12,[]),(10,[]),(9,[])]
def cert60xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert60xW cert60xR cert60xSlices cert60xBlock9_0Specs
def cert60xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert60xBlock9_0Ok : checkNodesBT cert60xW cert60xG cert60xMask cert60xBlock9_0Pools cert60xAutos cert60xBucket8 9 cert60xBlock9_0 = true := by decide +kernel
lemma cert60xBlock9_0Mem : ∀ ns ∈ cert60xBlock9_0, Impossible cert60xG 9 (nodeValsBT cert60xW ns).toFinset := checkNodesBT_mem (by decide) cert60xPairs cert60xWOk (buildPoolsBT_sound cert60xSlicesOk) cert60xAutosOk cert60xBucket8Ok cert60xBlock9_0Ok
def cert60xNodes9 : List NodeSpec := cert60xBlock9_0
def cert60xBucket9 : BT (List (List Nat)) := buildBucketsBT cert60xW cert60xNodes9
lemma cert60xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert60xG 9 xs.toFinset) cert60xBucket9 := buildBucketsBT_of_mem cert60xBlock9_0Mem
lemma cert60xBound : Lower cert60xR cert60xG 10 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert60xBucket9Ok (by decide +kernel)
def cert59xR := varsOf 255
def cert59xG : Nat := 0xfffffffffffffffffffffffffff0f0f0ffffffecffffececffa0ffa0ffa0a0a0
lemma cert59xBound : Lower cert59xR cert59xG 11 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,64,66)]) (by decide +kernel) cert60xBound
namespace Graph11
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 2) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,7]⟩,⟨.and,[2,8]⟩,⟨.or,[1,4]⟩,⟨.or,[10,7]⟩,⟨.and,[6,11]⟩,⟨.or,[4,5]⟩,⟨.and,[3,13]⟩,⟨.and,[5,7]⟩,⟨.or,[9,12]⟩,⟨.or,[16,14]⟩,⟨.or,[17,15]⟩],18⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert59xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert59xG ≠ 0 := by decide
  have hlt : cert59xG < 2^256 := by decide
  have hbit : cert59xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert59xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert59xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph11
end Frontier
