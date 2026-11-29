import Graph9
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert27xR : List Nat := varsOf 60
def cert27xG : Nat := 0xfff0ff00f0f0f000fff0ff00f0f0f000fff0ff00f0f0f000fff0ff00f0f0f000
def cert27xPos : List Nat := [12,12,20,20,52,52,56]
def cert27xNeg : List Nat := [4,8,4,16,36,48,48]
def cert27xMask : Nat := fullMask 7
def cert27xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x43,0x2),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7c,0x68),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x70,0x70)]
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
lemma cert27xBound : Lower cert27xR cert27xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40)]) (by decide +kernel) cert27xBucket3Ok (by decide +kernel)
def cert26xR := varsOf 63
def cert26xG : Nat := 0xfff8ff88f8f8f888fff8ff88f8f8f888fff8ff88f8f8f888fff8ff88f8f8f888
lemma cert26xBound : Lower cert26xR cert26xG 6 := lift_of (z := 3) (o := 0) (essPairs := [(VAR 0,2,3),(VAR 1,1,3)]) (by decide +kernel) cert27xBound
def cert29xR : List Nat := varsOf 92
def cert29xG : Nat := 0xfffff000fffff000f0f0f000f0f0f000fffff000fffff000f0f0f000f0f0f000
def cert29xPos : List Nat := [12,12,20,20,76,76,88]
def cert29xNeg : List Nat := [4,8,4,16,68,72,72]
def cert29xMask : Nat := fullMask 7
def cert29xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73,0x62),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x8),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert29xSteps : List (Nat × Nat × Nat) := []
def cert29xW : BT Decor := buildWiresBT 2 cert29xBase cert29xSteps
def cert29xAutoList : List (List (Nat × Nat)) := [[]]
def cert29xAutos : BT (List (Nat × Nat)) := btOfList 1 cert29xAutoList
lemma cert29xPairs : goodPairs cert29xG cert29xPos cert29xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert29xBaseOk : ∀ x ∈ cert29xBase, faithful cert29xPos cert29xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert29xWOk : btAll (fun x => faithful cert29xPos cert29xNeg x ∧ x.1 < 2^256) cert29xW := buildWiresBT_faithful cert29xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert29xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert29xG = cert29xG) cert29xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert29xSliceList : List (Option (Nat × Nat)) := []
def cert29xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert29xSliceList
lemma cert29xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert29xR cert29xG p.1 p.2) cert29xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert29xR cert29xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert29xEmpty : BT (List (List Nat)) := BT.empty
lemma cert29xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert29xG (3 - 1) xs.toFinset) cert29xEmpty := trivial
def cert29xBlock3_0Specs : List PoolSpec := []
def cert29xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert29xW cert29xR cert29xSlices cert29xBlock3_0Specs
def cert29xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert29xBlock3_0Ok : checkNodesBT cert29xW cert29xG cert29xMask cert29xBlock3_0Pools cert29xAutos cert29xEmpty 3 cert29xBlock3_0 = true := by decide +kernel
lemma cert29xBlock3_0Mem : ∀ ns ∈ cert29xBlock3_0, Impossible cert29xG 3 (nodeValsBT cert29xW ns).toFinset := checkNodesBT_mem (by decide) cert29xPairs cert29xWOk (buildPoolsBT_sound cert29xSlicesOk) cert29xAutosOk cert29xEmptyOk cert29xBlock3_0Ok
def cert29xNodes3 : List NodeSpec := cert29xBlock3_0
def cert29xBucket3 : BT (List (List Nat)) := buildBucketsBT cert29xW cert29xNodes3
lemma cert29xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert29xG 3 xs.toFinset) cert29xBucket3 := buildBucketsBT_of_mem cert29xBlock3_0Mem
lemma cert29xBound : Lower cert29xR cert29xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 6,16,80)]) (by decide +kernel) cert29xBucket3Ok (by decide +kernel)
def cert28xR := varsOf 95
def cert28xG : Nat := 0xfffff888fffff888f8f8f888f8f8f888fffff888fffff888f8f8f888f8f8f888
lemma cert28xBound : Lower cert28xR cert28xG 6 := lift_of (z := 3) (o := 0) (essPairs := [(VAR 0,2,3),(VAR 1,1,3)]) (by decide +kernel) cert29xBound
def cert30xR := varsOf 125
def cert30xG : Nat := 0xffffffaafffffaaafffaffaafafafaaaffffffaafffffaaafffaffaafafafaaa
lemma cert30xBound : Lower cert30xR cert30xG 6 := lift_of (z := 65) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 6,16,80)]) (by decide +kernel) cert27xBound
def cert32xR : List Nat := varsOf 163
def cert32xG : Nat := 0xffffffffccccccccffffffffcccccccc88888888888888888888888888888888
def cert32xPos : List Nat := [3,3,35,35,130,130,161]
def cert32xNeg : List Nat := [1,2,33,34,2,128,33]
def cert32xMask : Nat := fullMask 7
def cert32xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert32xSteps : List (Nat × Nat × Nat) := []
def cert32xW : BT Decor := buildWiresBT 2 cert32xBase cert32xSteps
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
def cert32xSliceList : List (Option (Nat × Nat)) := []
def cert32xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert32xSliceList
lemma cert32xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert32xR cert32xG p.1 p.2) cert32xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert32xR cert32xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert32xEmpty : BT (List (List Nat)) := BT.empty
lemma cert32xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG (3 - 1) xs.toFinset) cert32xEmpty := trivial
def cert32xBlock3_0Specs : List PoolSpec := []
def cert32xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert32xW cert32xR cert32xSlices cert32xBlock3_0Specs
def cert32xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert32xBlock3_0Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock3_0Pools cert32xAutos cert32xEmpty 3 cert32xBlock3_0 = true := by decide +kernel
lemma cert32xBlock3_0Mem : ∀ ns ∈ cert32xBlock3_0, Impossible cert32xG 3 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xEmptyOk cert32xBlock3_0Ok
def cert32xNodes3 : List NodeSpec := cert32xBlock3_0
def cert32xBucket3 : BT (List (List Nat)) := buildBucketsBT cert32xW cert32xNodes3
lemma cert32xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG 3 xs.toFinset) cert32xBucket3 := buildBucketsBT_of_mem cert32xBlock3_0Mem
lemma cert32xBound : Lower cert32xR cert32xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,128,160),(VAR 7,2,130)]) (by decide +kernel) cert32xBucket3Ok (by decide +kernel)
def cert33xR : List Nat := varsOf 170
def cert33xG : Nat := 0xffffffffccccccccffffffffccccccccff00ff0000000000ff00ff0000000000
def cert33xPos : List Nat := [40,40,42,42,130,138,160,160]
def cert33xNeg : List Nat := [8,32,10,34,2,10,32,128]
def cert33xMask : Nat := fullMask 8
def cert33xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert33xSteps : List (Nat × Nat × Nat) := []
def cert33xW : BT Decor := buildWiresBT 2 cert33xBase cert33xSteps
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
def cert33xSliceList : List (Option (Nat × Nat)) := []
def cert33xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert33xSliceList
lemma cert33xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert33xR cert33xG p.1 p.2) cert33xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert33xR cert33xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert33xEmpty : BT (List (List Nat)) := BT.empty
lemma cert33xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert33xG (3 - 1) xs.toFinset) cert33xEmpty := trivial
def cert33xBlock3_0Specs : List PoolSpec := []
def cert33xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert33xW cert33xR cert33xSlices cert33xBlock3_0Specs
def cert33xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert33xBlock3_0Ok : checkNodesBT cert33xW cert33xG cert33xMask cert33xBlock3_0Pools cert33xAutos cert33xEmpty 3 cert33xBlock3_0 = true := by decide +kernel
lemma cert33xBlock3_0Mem : ∀ ns ∈ cert33xBlock3_0, Impossible cert33xG 3 (nodeValsBT cert33xW ns).toFinset := checkNodesBT_mem (by decide) cert33xPairs cert33xWOk (buildPoolsBT_sound cert33xSlicesOk) cert33xAutosOk cert33xEmptyOk cert33xBlock3_0Ok
def cert33xNodes3 : List NodeSpec := cert33xBlock3_0
def cert33xBucket3 : BT (List (List Nat)) := buildBucketsBT cert33xW cert33xNodes3
lemma cert33xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert33xG 3 xs.toFinset) cert33xBucket3 := buildBucketsBT_of_mem cert33xBlock3_0Mem
lemma cert33xBound : Lower cert33xR cert33xG 4 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 3,32,40),(VAR 5,8,40),(VAR 7,2,130)]) (by decide +kernel) cert33xBucket3Ok (by decide +kernel)
def cert34xR : List Nat := varsOf 172
def cert34xG : Nat := 0xfffffffff000f000fffffffff000f000ff00ff00f000f000ff00ff00f000f000
def cert34xPos : List Nat := [12,12,40,40,140,140,164]
def cert34xNeg : List Nat := [4,8,8,32,132,136,132]
def cert34xMask : Nat := fullMask 7
def cert34xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73,0x51),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x26),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert34xSteps : List (Nat × Nat × Nat) := []
def cert34xW : BT Decor := buildWiresBT 2 cert34xBase cert34xSteps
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
def cert34xSliceList : List (Option (Nat × Nat)) := []
def cert34xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert34xSliceList
lemma cert34xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert34xR cert34xG p.1 p.2) cert34xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert34xR cert34xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert34xEmpty : BT (List (List Nat)) := BT.empty
lemma cert34xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert34xG (3 - 1) xs.toFinset) cert34xEmpty := trivial
def cert34xBlock3_0Specs : List PoolSpec := []
def cert34xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert34xW cert34xR cert34xSlices cert34xBlock3_0Specs
def cert34xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert34xBlock3_0Ok : checkNodesBT cert34xW cert34xG cert34xMask cert34xBlock3_0Pools cert34xAutos cert34xEmpty 3 cert34xBlock3_0 = true := by decide +kernel
lemma cert34xBlock3_0Mem : ∀ ns ∈ cert34xBlock3_0, Impossible cert34xG 3 (nodeValsBT cert34xW ns).toFinset := checkNodesBT_mem (by decide) cert34xPairs cert34xWOk (buildPoolsBT_sound cert34xSlicesOk) cert34xAutosOk cert34xEmptyOk cert34xBlock3_0Ok
def cert34xNodes3 : List NodeSpec := cert34xBlock3_0
def cert34xBucket3 : BT (List (List Nat)) := buildBucketsBT cert34xW cert34xNodes3
lemma cert34xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert34xG 3 xs.toFinset) cert34xBucket3 := buildBucketsBT_of_mem cert34xBlock3_0Mem
lemma cert34xBound : Lower cert34xR cert34xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,8,40),(VAR 7,32,160)]) (by decide +kernel) cert34xBucket3Ok (by decide +kernel)
def cert31xR : List Nat := varsOf 175
def cert31xG : Nat := 0xfffffffffcccfcccfffffffffcccfcccff88ff88f888f888ff88ff88f888f888
def cert31xPos : List Nat := [3,3,7,7,11,11,12,12,13,13,14,14,35,35,40,40,41,42,130,130,134,138,140,140,161,164]
def cert31xNeg : List Nat := [1,2,5,6,9,10,4,8,5,9,6,10,33,34,8,32,9,10,2,128,6,10,132,136,33,132]
def cert31xMask : Nat := fullMask 26
def cert31xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x101333f,0x1011315),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3e3c3f,0x362c2a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2d00fcc,0x250054c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xe3cff0,0xa34ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x303f000,0x100b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x2c80000)]
def cert31xSteps : List (Nat × Nat × Nat) := []
def cert31xW : BT Decor := buildWiresBT 3 cert31xBase cert31xSteps
def cert31xAutoList : List (List (Nat × Nat)) := [[]]
def cert31xAutos : BT (List (Nat × Nat)) := btOfList 1 cert31xAutoList
lemma cert31xPairs : goodPairs cert31xG cert31xPos cert31xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert31xBaseOk : ∀ x ∈ cert31xBase, faithful cert31xPos cert31xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert31xWOk : btAll (fun x => faithful cert31xPos cert31xNeg x ∧ x.1 < 2^256) cert31xW := buildWiresBT_faithful cert31xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert31xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert31xG = cert31xG) cert31xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert31xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 8 4,4),some (subcubeFast 5 0,4),some (subcubeFast 2 1,4)]
def cert31xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert31xSliceList
lemma cert31xSlice0 : Slice cert31xR cert31xG (subcubeFast 8 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert31xSlice1 : Slice cert31xR cert31xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert31xSlice2 : Slice cert31xR cert31xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert31xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert31xR cert31xG p.1 p.2) cert31xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert31xR cert31xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert31xSlice0) (forall_cons (fun _ h => by cases h; exact cert31xSlice1) (forall_cons (fun _ h => by cases h; exact cert31xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert31xEmpty : BT (List (List Nat)) := BT.empty
lemma cert31xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert31xG (6 - 1) xs.toFinset) cert31xEmpty := trivial
def cert31xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert31xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert31xW cert31xR cert31xSlices cert31xBlock6_0Specs
def cert31xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert31xBlock6_0Ok : checkNodesBT cert31xW cert31xG cert31xMask cert31xBlock6_0Pools cert31xAutos cert31xEmpty 6 cert31xBlock6_0 = true := by decide +kernel
lemma cert31xBlock6_0Mem : ∀ ns ∈ cert31xBlock6_0, Impossible cert31xG 6 (nodeValsBT cert31xW ns).toFinset := checkNodesBT_mem (by decide) cert31xPairs cert31xWOk (buildPoolsBT_sound cert31xSlicesOk) cert31xAutosOk cert31xEmptyOk cert31xBlock6_0Ok
def cert31xNodes6 : List NodeSpec := cert31xBlock6_0
def cert31xBucket6 : BT (List (List Nat)) := buildBucketsBT cert31xW cert31xNodes6
lemma cert31xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert31xG 6 xs.toFinset) cert31xBucket6 := buildBucketsBT_of_mem cert31xBlock6_0Mem
lemma cert31xBound : Lower cert31xR cert31xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,8,12),(VAR 3,4,12),(VAR 5,8,40),(VAR 7,2,130)]) (by decide +kernel) cert31xBucket6Ok (by decide +kernel)
def cert35xR := varsOf 183
def cert35xG : Nat := 0xfffffffffcfcccccfffffffffcfcccccf8f88888f8f88888f8f88888f8f88888
lemma cert35xBound : Lower cert35xR cert35xG 6 := lift_of (z := 20) (o := 0) (essPairs := [(VAR 2,16,20),(VAR 4,4,20)]) (by decide +kernel) cert32xBound
def cert36xR : List Nat := varsOf 190
def cert36xG : Nat := 0xfffffffffcfcfcccfffffffffcfcfcccfff0ff00f0f0f000fff0ff00f0f0f000
def cert36xPos : List Nat := [12,12,14,14,20,20,22,40,40,42,52,52,56,56,130,130,134,134,138,138,140,140,146,146,148,160,164]
def cert36xNeg : List Nat := [4,8,6,10,4,16,6,8,32,10,36,48,24,48,2,128,6,132,10,136,132,136,18,144,132,32,132]
def cert36xMask : Nat := fullMask 27
def cert36xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xcfc24c,0x45424c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x5330c7f,0x5130455),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c338f,0x2c128a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1c03c70,0xc03820),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6003f80,0x2002d00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x5ba8000)]
def cert36xSteps : List (Nat × Nat × Nat) := []
def cert36xW : BT Decor := buildWiresBT 3 cert36xBase cert36xSteps
def cert36xAutoList : List (List (Nat × Nat)) := [[]]
def cert36xAutos : BT (List (Nat × Nat)) := btOfList 1 cert36xAutoList
lemma cert36xPairs : goodPairs cert36xG cert36xPos cert36xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert36xBaseOk : ∀ x ∈ cert36xBase, faithful cert36xPos cert36xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert36xWOk : btAll (fun x => faithful cert36xPos cert36xNeg x ∧ x.1 < 2^256) cert36xW := buildWiresBT_faithful cert36xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert36xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert36xG = cert36xG) cert36xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert36xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,4),some (subcubeFast 18 0,4),some (subcubeFast 4 16,4)]
def cert36xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert36xSliceList
lemma cert36xSlice0 : Slice cert36xR cert36xG (subcubeFast 128 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert27xR) (qGoal := cert27xG) (by decide +kernel) cert27xBound
lemma cert36xSlice1 : Slice cert36xR cert36xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert36xSlice2 : Slice cert36xR cert36xG (subcubeFast 4 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert36xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert36xR cert36xG p.1 p.2) cert36xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert36xR cert36xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert36xSlice0) (forall_cons (fun _ h => by cases h; exact cert36xSlice1) (forall_cons (fun _ h => by cases h; exact cert36xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert36xEmpty : BT (List (List Nat)) := BT.empty
lemma cert36xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert36xG (6 - 1) xs.toFinset) cert36xEmpty := trivial
def cert36xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert36xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert36xW cert36xR cert36xSlices cert36xBlock6_0Specs
def cert36xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert36xBlock6_0Ok : checkNodesBT cert36xW cert36xG cert36xMask cert36xBlock6_0Pools cert36xAutos cert36xEmpty 6 cert36xBlock6_0 = true := by decide +kernel
lemma cert36xBlock6_0Mem : ∀ ns ∈ cert36xBlock6_0, Impossible cert36xG 6 (nodeValsBT cert36xW ns).toFinset := checkNodesBT_mem (by decide) cert36xPairs cert36xWOk (buildPoolsBT_sound cert36xSlicesOk) cert36xAutosOk cert36xEmptyOk cert36xBlock6_0Ok
def cert36xNodes6 : List NodeSpec := cert36xBlock6_0
def cert36xBucket6 : BT (List (List Nat)) := buildBucketsBT cert36xW cert36xNodes6
lemma cert36xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert36xG 6 xs.toFinset) cert36xBucket6 := buildBucketsBT_of_mem cert36xBlock6_0Mem
lemma cert36xBound : Lower cert36xR cert36xG 7 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40),(VAR 7,2,130)]) (by decide +kernel) cert36xBucket6Ok (by decide +kernel)
def cert37xR := varsOf 187
def cert37xG : Nat := 0xffffffffffffffccffffffffffffffccffffff88ffffff88ffffff88ffffff88
lemma cert37xBound : Lower cert37xR cert37xG 6 := lift_of (z := 24) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 4,0,16)]) (by decide +kernel) cert32xBound
def cert38xR := varsOf 175
def cert38xG : Nat := 0xfffffffffcfcfcfcfffffffffcfcfcfcfff8fff8f8f8f8f8fff8fff8f8f8f8f8
lemma cert38xBound : Lower cert38xR cert38xG 6 := lift_of (z := 12) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 3,32,40)]) (by decide +kernel) cert32xBound
def cert40xR : List Nat := varsOf 195
def cert40xG : Nat := 0xffffffffffffffffcccccccccccccccc88888888888888888888888888888888
def cert40xPos : List Nat := [3,3,67,67,130,130,193]
def cert40xNeg : List Nat := [1,2,65,66,2,128,65]
def cert40xMask : Nat := fullMask 7
def cert40xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert40xSteps : List (Nat × Nat × Nat) := []
def cert40xW : BT Decor := buildWiresBT 2 cert40xBase cert40xSteps
def cert40xAutoList : List (List (Nat × Nat)) := [[]]
def cert40xAutos : BT (List (Nat × Nat)) := btOfList 1 cert40xAutoList
lemma cert40xPairs : goodPairs cert40xG cert40xPos cert40xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert40xBaseOk : ∀ x ∈ cert40xBase, faithful cert40xPos cert40xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert40xWOk : btAll (fun x => faithful cert40xPos cert40xNeg x ∧ x.1 < 2^256) cert40xW := buildWiresBT_faithful cert40xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert40xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert40xG = cert40xG) cert40xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert40xSliceList : List (Option (Nat × Nat)) := []
def cert40xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert40xSliceList
lemma cert40xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert40xR cert40xG p.1 p.2) cert40xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert40xR cert40xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert40xEmpty : BT (List (List Nat)) := BT.empty
lemma cert40xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert40xG (3 - 1) xs.toFinset) cert40xEmpty := trivial
def cert40xBlock3_0Specs : List PoolSpec := []
def cert40xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert40xW cert40xR cert40xSlices cert40xBlock3_0Specs
def cert40xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert40xBlock3_0Ok : checkNodesBT cert40xW cert40xG cert40xMask cert40xBlock3_0Pools cert40xAutos cert40xEmpty 3 cert40xBlock3_0 = true := by decide +kernel
lemma cert40xBlock3_0Mem : ∀ ns ∈ cert40xBlock3_0, Impossible cert40xG 3 (nodeValsBT cert40xW ns).toFinset := checkNodesBT_mem (by decide) cert40xPairs cert40xWOk (buildPoolsBT_sound cert40xSlicesOk) cert40xAutosOk cert40xEmptyOk cert40xBlock3_0Ok
def cert40xNodes3 : List NodeSpec := cert40xBlock3_0
def cert40xBucket3 : BT (List (List Nat)) := buildBucketsBT cert40xW cert40xNodes3
lemma cert40xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert40xG 3 xs.toFinset) cert40xBucket3 := buildBucketsBT_of_mem cert40xBlock3_0Mem
lemma cert40xBound : Lower cert40xR cert40xG 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert40xBucket3Ok (by decide +kernel)
def cert39xR := varsOf 207
def cert39xG : Nat := 0xfffffffffffffffffcccfcccfcccfcccf888f888f888f888f888f888f888f888
lemma cert39xBound : Lower cert39xR cert39xG 6 := lift_of (z := 12) (o := 0) (essPairs := [(VAR 2,8,12),(VAR 3,4,12)]) (by decide +kernel) cert40xBound
def cert42xR : List Nat := varsOf 210
def cert42xG : Nat := 0xffffffffffffffffccccccccccccccccffff0000ffff00000000000000000000
def cert42xPos : List Nat := [80,80,82,82,130,146,192,192]
def cert42xNeg : List Nat := [16,64,18,66,2,18,64,128]
def cert42xMask : Nat := fullMask 8
def cert42xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert42xSteps : List (Nat × Nat × Nat) := []
def cert42xW : BT Decor := buildWiresBT 2 cert42xBase cert42xSteps
def cert42xAutoList : List (List (Nat × Nat)) := [[]]
def cert42xAutos : BT (List (Nat × Nat)) := btOfList 1 cert42xAutoList
lemma cert42xPairs : goodPairs cert42xG cert42xPos cert42xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert42xBaseOk : ∀ x ∈ cert42xBase, faithful cert42xPos cert42xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert42xWOk : btAll (fun x => faithful cert42xPos cert42xNeg x ∧ x.1 < 2^256) cert42xW := buildWiresBT_faithful cert42xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert42xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert42xG = cert42xG) cert42xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert42xSliceList : List (Option (Nat × Nat)) := []
def cert42xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert42xSliceList
lemma cert42xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert42xR cert42xG p.1 p.2) cert42xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert42xR cert42xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert42xEmpty : BT (List (List Nat)) := BT.empty
lemma cert42xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert42xG (3 - 1) xs.toFinset) cert42xEmpty := trivial
def cert42xBlock3_0Specs : List PoolSpec := []
def cert42xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert42xW cert42xR cert42xSlices cert42xBlock3_0Specs
def cert42xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert42xBlock3_0Ok : checkNodesBT cert42xW cert42xG cert42xMask cert42xBlock3_0Pools cert42xAutos cert42xEmpty 3 cert42xBlock3_0 = true := by decide +kernel
lemma cert42xBlock3_0Mem : ∀ ns ∈ cert42xBlock3_0, Impossible cert42xG 3 (nodeValsBT cert42xW ns).toFinset := checkNodesBT_mem (by decide) cert42xPairs cert42xWOk (buildPoolsBT_sound cert42xSlicesOk) cert42xAutosOk cert42xEmptyOk cert42xBlock3_0Ok
def cert42xNodes3 : List NodeSpec := cert42xBlock3_0
def cert42xBucket3 : BT (List (List Nat)) := buildBucketsBT cert42xW cert42xNodes3
lemma cert42xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert42xG 3 xs.toFinset) cert42xBucket3 := buildBucketsBT_of_mem cert42xBlock3_0Mem
lemma cert42xBound : Lower cert42xR cert42xG 4 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 4,64,80),(VAR 6,16,80),(VAR 7,2,130)]) (by decide +kernel) cert42xBucket3Ok (by decide +kernel)
def cert43xR : List Nat := varsOf 212
def cert43xG : Nat := 0xfffffffffffffffff0f00000f0f00000ffff0000ffff0000f0f00000f0f00000
def cert43xPos : List Nat := [20,20,80,80,148,148,196]
def cert43xNeg : List Nat := [4,16,16,64,132,144,132]
def cert43xMask : Nat := fullMask 7
def cert43xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73,0x51),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x26),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert43xSteps : List (Nat × Nat × Nat) := []
def cert43xW : BT Decor := buildWiresBT 2 cert43xBase cert43xSteps
def cert43xAutoList : List (List (Nat × Nat)) := [[]]
def cert43xAutos : BT (List (Nat × Nat)) := btOfList 1 cert43xAutoList
lemma cert43xPairs : goodPairs cert43xG cert43xPos cert43xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert43xBaseOk : ∀ x ∈ cert43xBase, faithful cert43xPos cert43xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert43xWOk : btAll (fun x => faithful cert43xPos cert43xNeg x ∧ x.1 < 2^256) cert43xW := buildWiresBT_faithful cert43xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert43xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert43xG = cert43xG) cert43xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert43xSliceList : List (Option (Nat × Nat)) := []
def cert43xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert43xSliceList
lemma cert43xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert43xR cert43xG p.1 p.2) cert43xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert43xR cert43xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert43xEmpty : BT (List (List Nat)) := BT.empty
lemma cert43xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert43xG (3 - 1) xs.toFinset) cert43xEmpty := trivial
def cert43xBlock3_0Specs : List PoolSpec := []
def cert43xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert43xW cert43xR cert43xSlices cert43xBlock3_0Specs
def cert43xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert43xBlock3_0Ok : checkNodesBT cert43xW cert43xG cert43xMask cert43xBlock3_0Pools cert43xAutos cert43xEmpty 3 cert43xBlock3_0 = true := by decide +kernel
lemma cert43xBlock3_0Mem : ∀ ns ∈ cert43xBlock3_0, Impossible cert43xG 3 (nodeValsBT cert43xW ns).toFinset := checkNodesBT_mem (by decide) cert43xPairs cert43xWOk (buildPoolsBT_sound cert43xSlicesOk) cert43xAutosOk cert43xEmptyOk cert43xBlock3_0Ok
def cert43xNodes3 : List NodeSpec := cert43xBlock3_0
def cert43xBucket3 : BT (List (List Nat)) := buildBucketsBT cert43xW cert43xNodes3
lemma cert43xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert43xG 3 xs.toFinset) cert43xBucket3 := buildBucketsBT_of_mem cert43xBlock3_0Mem
lemma cert43xBound : Lower cert43xR cert43xG 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 6,16,80),(VAR 7,64,192)]) (by decide +kernel) cert43xBucket3Ok (by decide +kernel)
def cert41xR : List Nat := varsOf 215
def cert41xG : Nat := 0xfffffffffffffffffcfcccccfcfcccccffff8888ffff8888f8f88888f8f88888
def cert41xPos : List Nat := [3,3,7,7,19,19,20,20,21,21,22,22,67,67,80,80,81,82,130,130,134,146,148,148,193,196]
def cert41xNeg : List Nat := [1,2,5,6,17,18,4,16,5,17,6,18,65,66,16,64,17,18,2,128,6,18,132,144,65,132]
def cert41xMask : Nat := fullMask 26
def cert41xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x101333f,0x1011315),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3e3c3f,0x362c2a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2d00fcc,0x250054c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xe3cff0,0xa34ab0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x303f000,0x100b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x2c80000)]
def cert41xSteps : List (Nat × Nat × Nat) := []
def cert41xW : BT Decor := buildWiresBT 3 cert41xBase cert41xSteps
def cert41xAutoList : List (List (Nat × Nat)) := [[]]
def cert41xAutos : BT (List (Nat × Nat)) := btOfList 1 cert41xAutoList
lemma cert41xPairs : goodPairs cert41xG cert41xPos cert41xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert41xBaseOk : ∀ x ∈ cert41xBase, faithful cert41xPos cert41xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert41xWOk : btAll (fun x => faithful cert41xPos cert41xNeg x ∧ x.1 < 2^256) cert41xW := buildWiresBT_faithful cert41xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert41xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert41xG = cert41xG) cert41xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert41xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 4,4),some (subcubeFast 5 0,4),some (subcubeFast 2 1,4)]
def cert41xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert41xSliceList
lemma cert41xSlice0 : Slice cert41xR cert41xG (subcubeFast 16 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert40xR) (qGoal := cert40xG) (by decide +kernel) cert40xBound
lemma cert41xSlice1 : Slice cert41xR cert41xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert41xSlice2 : Slice cert41xR cert41xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert43xR) (qGoal := cert43xG) (by decide +kernel) cert43xBound
lemma cert41xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert41xR cert41xG p.1 p.2) cert41xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert41xR cert41xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert41xSlice0) (forall_cons (fun _ h => by cases h; exact cert41xSlice1) (forall_cons (fun _ h => by cases h; exact cert41xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert41xEmpty : BT (List (List Nat)) := BT.empty
lemma cert41xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert41xG (6 - 1) xs.toFinset) cert41xEmpty := trivial
def cert41xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert41xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert41xW cert41xR cert41xSlices cert41xBlock6_0Specs
def cert41xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert41xBlock6_0Ok : checkNodesBT cert41xW cert41xG cert41xMask cert41xBlock6_0Pools cert41xAutos cert41xEmpty 6 cert41xBlock6_0 = true := by decide +kernel
lemma cert41xBlock6_0Mem : ∀ ns ∈ cert41xBlock6_0, Impossible cert41xG 6 (nodeValsBT cert41xW ns).toFinset := checkNodesBT_mem (by decide) cert41xPairs cert41xWOk (buildPoolsBT_sound cert41xSlicesOk) cert41xAutosOk cert41xEmptyOk cert41xBlock6_0Ok
def cert41xNodes6 : List NodeSpec := cert41xBlock6_0
def cert41xBucket6 : BT (List (List Nat)) := buildBucketsBT cert41xW cert41xNodes6
lemma cert41xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert41xG 6 xs.toFinset) cert41xBucket6 := buildBucketsBT_of_mem cert41xBlock6_0Mem
lemma cert41xBound : Lower cert41xR cert41xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,16,20),(VAR 4,4,20),(VAR 6,16,80),(VAR 7,2,130)]) (by decide +kernel) cert41xBucket6Ok (by decide +kernel)
def cert44xR : List Nat := varsOf 222
def cert44xG : Nat := 0xfffffffffffffffffcfcfcccfcfcfcccfffff000fffff000f0f0f000f0f0f000
def cert44xPos : List Nat := [12,12,14,14,20,20,22,76,76,80,80,82,88,88,130,130,134,134,138,138,140,140,146,146,148,192,196]
def cert44xNeg : List Nat := [4,8,6,10,4,16,6,68,72,16,64,18,24,72,2,128,6,132,10,136,132,136,18,144,132,64,132]
def cert44xMask : Nat := fullMask 27
def cert44xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xcfc84c,0x45484c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x53301ff,0x51300d5),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c318f,0x2c310a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1c03e70,0xc01a20),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x6003f80,0x2002580),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffc000,0x5ba8000)]
def cert44xSteps : List (Nat × Nat × Nat) := []
def cert44xW : BT Decor := buildWiresBT 3 cert44xBase cert44xSteps
def cert44xAutoList : List (List (Nat × Nat)) := [[]]
def cert44xAutos : BT (List (Nat × Nat)) := btOfList 1 cert44xAutoList
lemma cert44xPairs : goodPairs cert44xG cert44xPos cert44xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert44xBaseOk : ∀ x ∈ cert44xBase, faithful cert44xPos cert44xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert44xWOk : btAll (fun x => faithful cert44xPos cert44xNeg x ∧ x.1 < 2^256) cert44xW := buildWiresBT_faithful cert44xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert44xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert44xG = cert44xG) cert44xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert44xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,4),some (subcubeFast 10 0,4),some (subcubeFast 4 8,4)]
def cert44xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert44xSliceList
lemma cert44xSlice0 : Slice cert44xR cert44xG (subcubeFast 128 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert29xR) (qGoal := cert29xG) (by decide +kernel) cert29xBound
lemma cert44xSlice1 : Slice cert44xR cert44xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert43xR) (qGoal := cert43xG) (by decide +kernel) cert43xBound
lemma cert44xSlice2 : Slice cert44xR cert44xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert44xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert44xR cert44xG p.1 p.2) cert44xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert44xR cert44xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert44xSlice0) (forall_cons (fun _ h => by cases h; exact cert44xSlice1) (forall_cons (fun _ h => by cases h; exact cert44xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert44xEmpty : BT (List (List Nat)) := BT.empty
lemma cert44xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert44xG (6 - 1) xs.toFinset) cert44xEmpty := trivial
def cert44xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert44xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert44xW cert44xR cert44xSlices cert44xBlock6_0Specs
def cert44xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert44xBlock6_0Ok : checkNodesBT cert44xW cert44xG cert44xMask cert44xBlock6_0Pools cert44xAutos cert44xEmpty 6 cert44xBlock6_0 = true := by decide +kernel
lemma cert44xBlock6_0Mem : ∀ ns ∈ cert44xBlock6_0, Impossible cert44xG 6 (nodeValsBT cert44xW ns).toFinset := checkNodesBT_mem (by decide) cert44xPairs cert44xWOk (buildPoolsBT_sound cert44xSlicesOk) cert44xAutosOk cert44xEmptyOk cert44xBlock6_0Ok
def cert44xNodes6 : List NodeSpec := cert44xBlock6_0
def cert44xBucket6 : BT (List (List Nat)) := buildBucketsBT cert44xW cert44xNodes6
lemma cert44xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert44xG 6 xs.toFinset) cert44xBucket6 := buildBucketsBT_of_mem cert44xBlock6_0Mem
lemma cert44xBound : Lower cert44xR cert44xG 7 := lower_of_forestBT (essPairs := [(VAR 1,128,130),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 6,16,80),(VAR 7,2,130)]) (by decide +kernel) cert44xBucket6Ok (by decide +kernel)
def cert45xR := varsOf 219
def cert45xG : Nat := 0xffffffffffffffffffffffccffffffccffffff88ffffff88ffffff88ffffff88
lemma cert45xBound : Lower cert45xR cert45xG 6 := lift_of (z := 24) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 4,0,16)]) (by decide +kernel) cert40xBound
def cert46xR := varsOf 215
def cert46xG : Nat := 0xfffffffffffffffffcfcfcfcfcfcfcfcfffff8f8fffff8f8f8f8f8f8f8f8f8f8
lemma cert46xBound : Lower cert46xR cert46xG 6 := lift_of (z := 20) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 4,64,80)]) (by decide +kernel) cert40xBound
def cert48xR : List Nat := varsOf 232
def cert48xG : Nat := 0xffffffffffffffffffffffff00000000ff00ff0000000000ff00ff0000000000
def cert48xPos : List Nat := [40,40,104,104,160,160,200]
def cert48xNeg : List Nat := [8,32,72,96,32,128,72]
def cert48xMask : Nat := fullMask 7
def cert48xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4f,0x45),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert48xSteps : List (Nat × Nat × Nat) := []
def cert48xW : BT Decor := buildWiresBT 2 cert48xBase cert48xSteps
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
def cert48xSliceList : List (Option (Nat × Nat)) := []
def cert48xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert48xSliceList
lemma cert48xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert48xR cert48xG p.1 p.2) cert48xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert48xR cert48xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert48xEmpty : BT (List (List Nat)) := BT.empty
lemma cert48xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG (3 - 1) xs.toFinset) cert48xEmpty := trivial
def cert48xBlock3_0Specs : List PoolSpec := []
def cert48xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert48xW cert48xR cert48xSlices cert48xBlock3_0Specs
def cert48xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert48xBlock3_0Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock3_0Pools cert48xAutos cert48xEmpty 3 cert48xBlock3_0 = true := by decide +kernel
lemma cert48xBlock3_0Mem : ∀ ns ∈ cert48xBlock3_0, Impossible cert48xG 3 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xEmptyOk cert48xBlock3_0Ok
def cert48xNodes3 : List NodeSpec := cert48xBlock3_0
def cert48xBucket3 : BT (List (List Nat)) := buildBucketsBT cert48xW cert48xNodes3
lemma cert48xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG 3 xs.toFinset) cert48xBucket3 := buildBucketsBT_of_mem cert48xBlock3_0Mem
lemma cert48xBound : Lower cert48xR cert48xG 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 5,8,40),(VAR 6,128,192),(VAR 7,32,160)]) (by decide +kernel) cert48xBucket3Ok (by decide +kernel)
def cert47xR : List Nat := varsOf 235
def cert47xG : Nat := 0xffffffffffffffffffffffffccccccccff88ff8888888888ff88ff8888888888
def cert47xPos : List Nat := [3,3,11,11,35,35,40,40,41,41,42,42,67,67,104,104,130,130,138,160,161,192,192,193,193,200,200]
def cert47xNeg : List Nat := [1,2,9,10,33,34,8,32,9,33,10,34,65,66,72,96,2,128,10,128,33,64,128,65,129,72,136]
def cert47xMask : Nat := fullMask 27
def cert47xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x190333f,0x1901315),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x73c3f,0x52c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x604cfcc,0x604454c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x18cff0,0x108ab0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert47xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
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
def cert47xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 72 0,4),some (subcubeFast 32 8,4),some (subcubeFast 3 0,4),some (subcubeFast 2 1,4)]
def cert47xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert47xSliceList
lemma cert47xSlice0 : Slice cert47xR cert47xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert47xSlice1 : Slice cert47xR cert47xG (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert40xR) (qGoal := cert40xG) (by decide +kernel) cert40xBound
lemma cert47xSlice2 : Slice cert47xR cert47xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert47xSlice3 : Slice cert47xR cert47xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert47xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert47xR cert47xG p.1 p.2) cert47xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert47xR cert47xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert47xSlice0) (forall_cons (fun _ h => by cases h; exact cert47xSlice1) (forall_cons (fun _ h => by cases h; exact cert47xSlice2) (forall_cons (fun _ h => by cases h; exact cert47xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert47xEmpty : BT (List (List Nat)) := BT.empty
lemma cert47xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert47xG (5 - 1) xs.toFinset) cert47xEmpty := trivial
def cert47xBlock5_0Specs : List PoolSpec := []
def cert47xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert47xW cert47xR cert47xSlices cert47xBlock5_0Specs
def cert47xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert47xBlock5_0Ok : checkNodesBT cert47xW cert47xG cert47xMask cert47xBlock5_0Pools cert47xAutos cert47xEmpty 5 cert47xBlock5_0 = true := by decide +kernel
lemma cert47xBlock5_0Mem : ∀ ns ∈ cert47xBlock5_0, Impossible cert47xG 5 (nodeValsBT cert47xW ns).toFinset := checkNodesBT_mem (by decide) cert47xPairs cert47xWOk (buildPoolsBT_sound cert47xSlicesOk) cert47xAutosOk cert47xEmptyOk cert47xBlock5_0Ok
def cert47xNodes5 : List NodeSpec := cert47xBlock5_0
def cert47xBucket5 : BT (List (List Nat)) := buildBucketsBT cert47xW cert47xNodes5
lemma cert47xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert47xG 5 xs.toFinset) cert47xBucket5 := buildBucketsBT_of_mem cert47xBlock5_0Mem
def cert47xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert47xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert47xW cert47xR cert47xSlices cert47xBlock6_0Specs
def cert47xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert47xBlock6_0Ok : checkNodesBT cert47xW cert47xG cert47xMask cert47xBlock6_0Pools cert47xAutos cert47xBucket5 6 cert47xBlock6_0 = true := by decide +kernel
lemma cert47xBlock6_0Mem : ∀ ns ∈ cert47xBlock6_0, Impossible cert47xG 6 (nodeValsBT cert47xW ns).toFinset := checkNodesBT_mem (by decide) cert47xPairs cert47xWOk (buildPoolsBT_sound cert47xSlicesOk) cert47xAutosOk cert47xBucket5Ok cert47xBlock6_0Ok
def cert47xNodes6 : List NodeSpec := cert47xBlock6_0
def cert47xBucket6 : BT (List (List Nat)) := buildBucketsBT cert47xW cert47xNodes6
lemma cert47xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert47xG 6 xs.toFinset) cert47xBucket6 := buildBucketsBT_of_mem cert47xBlock6_0Mem
lemma cert47xBound : Lower cert47xR cert47xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,32,40),(VAR 5,8,40),(VAR 6,128,192),(VAR 7,2,130)]) (by decide +kernel) cert47xBucket6Ok (by decide +kernel)
def cert49xR := varsOf 235
def cert49xG : Nat := 0xffffffffffffffffffffffffffccffccff88ff88ff88ff88ff88ff88ff88ff88
lemma cert49xBound : Lower cert49xR cert49xG 6 := lift_of (z := 72) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 6,128,192)]) (by decide +kernel) cert32xBound
def cert50xR := varsOf 231
def cert50xG : Nat := 0xfffffffffffffffffffffffffcfcfcfcfffffffff8f8f8f8fffffffff8f8f8f8
lemma cert50xBound : Lower cert50xR cert50xG 6 := lift_of (z := 36) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 5,0,32)]) (by decide +kernel) cert40xBound
def cert52xR : List Nat := varsOf 240
def cert52xG : Nat := 0xffffffffffffffffffffffff00000000ffff0000ffff00000000000000000000
def cert52xPos : List Nat := [80,80,112,112,160,176,192,192]
def cert52xNeg : List Nat := [16,64,48,96,32,48,64,128]
def cert52xMask : Nat := fullMask 8
def cert52xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert52xSteps : List (Nat × Nat × Nat) := []
def cert52xW : BT Decor := buildWiresBT 2 cert52xBase cert52xSteps
def cert52xAutoList : List (List (Nat × Nat)) := [[]]
def cert52xAutos : BT (List (Nat × Nat)) := btOfList 1 cert52xAutoList
lemma cert52xPairs : goodPairs cert52xG cert52xPos cert52xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert52xBaseOk : ∀ x ∈ cert52xBase, faithful cert52xPos cert52xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert52xWOk : btAll (fun x => faithful cert52xPos cert52xNeg x ∧ x.1 < 2^256) cert52xW := buildWiresBT_faithful cert52xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert52xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert52xG = cert52xG) cert52xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert52xSliceList : List (Option (Nat × Nat)) := []
def cert52xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert52xSliceList
lemma cert52xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert52xR cert52xG p.1 p.2) cert52xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert52xR cert52xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert52xEmpty : BT (List (List Nat)) := BT.empty
lemma cert52xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert52xG (3 - 1) xs.toFinset) cert52xEmpty := trivial
def cert52xBlock3_0Specs : List PoolSpec := []
def cert52xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert52xW cert52xR cert52xSlices cert52xBlock3_0Specs
def cert52xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert52xBlock3_0Ok : checkNodesBT cert52xW cert52xG cert52xMask cert52xBlock3_0Pools cert52xAutos cert52xEmpty 3 cert52xBlock3_0 = true := by decide +kernel
lemma cert52xBlock3_0Mem : ∀ ns ∈ cert52xBlock3_0, Impossible cert52xG 3 (nodeValsBT cert52xW ns).toFinset := checkNodesBT_mem (by decide) cert52xPairs cert52xWOk (buildPoolsBT_sound cert52xSlicesOk) cert52xAutosOk cert52xEmptyOk cert52xBlock3_0Ok
def cert52xNodes3 : List NodeSpec := cert52xBlock3_0
def cert52xBucket3 : BT (List (List Nat)) := buildBucketsBT cert52xW cert52xNodes3
lemma cert52xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert52xG 3 xs.toFinset) cert52xBucket3 := buildBucketsBT_of_mem cert52xBlock3_0Mem
lemma cert52xBound : Lower cert52xR cert52xG 4 := lower_of_forestBT (essPairs := [(VAR 4,64,80),(VAR 5,128,160),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) cert52xBucket3Ok (by decide +kernel)
def cert51xR : List Nat := varsOf 243
def cert51xG : Nat := 0xffffffffffffffffffffffffccccccccffff8888ffff88888888888888888888
def cert51xPos : List Nat := [3,3,19,19,35,35,67,67,80,80,81,81,82,82,112,112,130,130,146,160,160,161,161,176,176,192,192]
def cert51xNeg : List Nat := [1,2,17,18,33,34,65,66,16,64,17,65,18,66,48,96,2,128,18,32,128,33,129,48,144,64,128]
def cert51xMask : Nat := fullMask 27
def cert51xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x600cff,0x600c55),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x730ff,0x530aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x184ff0c,0x184550c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1f8c030,0xa8c030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x600ffc0,0x200aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x5520000)]
def cert51xSteps : List (Nat × Nat × Nat) := [(3,3,5)]
def cert51xW : BT Decor := buildWiresBT 3 cert51xBase cert51xSteps
def cert51xAutoList : List (List (Nat × Nat)) := [[]]
def cert51xAutos : BT (List (Nat × Nat)) := btOfList 1 cert51xAutoList
lemma cert51xPairs : goodPairs cert51xG cert51xPos cert51xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert51xBaseOk : ∀ x ∈ cert51xBase, faithful cert51xPos cert51xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert51xWOk : btAll (fun x => faithful cert51xPos cert51xNeg x ∧ x.1 < 2^256) cert51xW := buildWiresBT_faithful cert51xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert51xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert51xG = cert51xG) cert51xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert51xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 80 0,4),some (subcubeFast 64 16,4),some (subcubeFast 48 0,4),some (subcubeFast 3 0,4),some (subcubeFast 2 1,4)]
def cert51xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert51xSliceList
lemma cert51xSlice0 : Slice cert51xR cert51xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert51xSlice1 : Slice cert51xR cert51xG (subcubeFast 64 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert32xR) (qGoal := cert32xG) (by decide +kernel) cert32xBound
lemma cert51xSlice2 : Slice cert51xR cert51xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert40xR) (qGoal := cert40xG) (by decide +kernel) cert40xBound
lemma cert51xSlice3 : Slice cert51xR cert51xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert51xSlice4 : Slice cert51xR cert51xG (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert51xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert51xR cert51xG p.1 p.2) cert51xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert51xR cert51xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert51xSlice0) (forall_cons (fun _ h => by cases h; exact cert51xSlice1) (forall_cons (fun _ h => by cases h; exact cert51xSlice2) (forall_cons (fun _ h => by cases h; exact cert51xSlice3) (forall_cons (fun _ h => by cases h; exact cert51xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert51xEmpty : BT (List (List Nat)) := BT.empty
lemma cert51xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert51xG (5 - 1) xs.toFinset) cert51xEmpty := trivial
def cert51xBlock5_0Specs : List PoolSpec := []
def cert51xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert51xW cert51xR cert51xSlices cert51xBlock5_0Specs
def cert51xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert51xBlock5_0Ok : checkNodesBT cert51xW cert51xG cert51xMask cert51xBlock5_0Pools cert51xAutos cert51xEmpty 5 cert51xBlock5_0 = true := by decide +kernel
lemma cert51xBlock5_0Mem : ∀ ns ∈ cert51xBlock5_0, Impossible cert51xG 5 (nodeValsBT cert51xW ns).toFinset := checkNodesBT_mem (by decide) cert51xPairs cert51xWOk (buildPoolsBT_sound cert51xSlicesOk) cert51xAutosOk cert51xEmptyOk cert51xBlock5_0Ok
def cert51xNodes5 : List NodeSpec := cert51xBlock5_0
def cert51xBucket5 : BT (List (List Nat)) := buildBucketsBT cert51xW cert51xNodes5
lemma cert51xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert51xG 5 xs.toFinset) cert51xBucket5 := buildBucketsBT_of_mem cert51xBlock5_0Mem
def cert51xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert51xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert51xW cert51xR cert51xSlices cert51xBlock6_0Specs
def cert51xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert51xBlock6_0Ok : checkNodesBT cert51xW cert51xG cert51xMask cert51xBlock6_0Pools cert51xAutos cert51xBucket5 6 cert51xBlock6_0 = true := by decide +kernel
lemma cert51xBlock6_0Mem : ∀ ns ∈ cert51xBlock6_0, Impossible cert51xG 6 (nodeValsBT cert51xW ns).toFinset := checkNodesBT_mem (by decide) cert51xPairs cert51xWOk (buildPoolsBT_sound cert51xSlicesOk) cert51xAutosOk cert51xBucket5Ok cert51xBlock6_0Ok
def cert51xNodes6 : List NodeSpec := cert51xBlock6_0
def cert51xBucket6 : BT (List (List Nat)) := buildBucketsBT cert51xW cert51xNodes6
lemma cert51xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert51xG 6 xs.toFinset) cert51xBucket6 := buildBucketsBT_of_mem cert51xBlock6_0Mem
lemma cert51xBound : Lower cert51xR cert51xG 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,64,80),(VAR 5,128,160),(VAR 6,16,80),(VAR 7,2,130)]) (by decide +kernel) cert51xBucket6Ok (by decide +kernel)
def cert53xR := varsOf 231
def cert53xG : Nat := 0xfffffffffffffffffffffffffcfcfcfcfffffffffffffffff8f8f8f8f8f8f8f8
lemma cert53xBound : Lower cert53xR cert53xG 6 := lift_of (z := 68) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 6,0,64)]) (by decide +kernel) cert32xBound
def cert54xR := varsOf 243
def cert54xG : Nat := 0xffffffffffffffffffffffffccccccccffffffffffff8888ffffffff88888888
lemma cert54xBound : Lower cert54xR cert54xG 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,64,80),(VAR 5,0,32)]) (by decide +kernel) cert40xBound
def cert55xR := varsOf 235
def cert55xG : Nat := 0xffffffffffffffffffffffffccccccccffffffffffffffffff88ff8888888888
lemma cert55xBound : Lower cert55xR cert55xG 6 := lift_of (z := 72) (o := 0) (essPairs := [(VAR 3,32,40),(VAR 6,0,64)]) (by decide +kernel) cert32xBound
def cert56xR : List Nat := varsOf 252
def cert56xG : Nat := 0xfffffffffffffffffffffffff0f0f000ffffff00fffff000fff0ff00f0f0f000
def cert56xPos : List Nat := [12,12,12,12,12,12,20,20,20,20,20,40,40,40,52,52,56,56,76,76,80,80,88,88,104,112,140,140,148,160,164,164,176,192,196,200]
def cert56xNeg : List Nat := [4,8,68,72,132,136,4,16,36,48,132,32,48,72,36,48,24,48,68,72,16,64,24,72,72,48,132,136,132,32,36,132,48,64,132,72]
def cert56xMask : Nat := fullMask 36
def cert56xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4dc0cc7ff,0x4d4044555),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x80dcf383f,0x809c9202a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x112f3c7c0,0x102539280),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1e303f800,0x16202db00),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xe03fc0000,0xa01ac200c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffc000000,0x49c000430)]
def cert56xSteps : List (Nat × Nat × Nat) := [(1,0,3),(3,1,6),(1,0,4),(3,2,8),(1,0,5),(1,1,2),(3,0,11),(1,1,4),(1,1,5),(3,3,14),(1,2,3),(1,2,5),(3,4,17),(1,3,4),(2,19,5)]
def cert56xW : BT Decor := buildWiresBT 5 cert56xBase cert56xSteps
def cert56xAutoList : List (List (Nat × Nat)) := [[]]
def cert56xAutos : BT (List (Nat × Nat)) := btOfList 1 cert56xAutoList
lemma cert56xPairs : goodPairs cert56xG cert56xPos cert56xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert56xBaseOk : ∀ x ∈ cert56xBase, faithful cert56xPos cert56xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert56xWOk : btAll (fun x => faithful cert56xPos cert56xNeg x ∧ x.1 < 2^256) cert56xW := buildWiresBT_faithful cert56xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert56xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert56xG = cert56xG) cert56xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert56xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,4),some (subcubeFast 160 0,4),some (subcubeFast 80 0,4),some (subcubeFast 40 0,4),some (subcubeFast 20 0,4),some (subcubeFast 12 0,4)]
def cert56xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert56xSliceList
lemma cert56xSlice0 : Slice cert56xR cert56xG (subcubeFast 192 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert27xR) (qGoal := cert27xG) (by decide +kernel) cert27xBound
lemma cert56xSlice1 : Slice cert56xR cert56xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert29xR) (qGoal := cert29xG) (by decide +kernel) cert29xBound
lemma cert56xSlice2 : Slice cert56xR cert56xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert56xSlice3 : Slice cert56xR cert56xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert43xR) (qGoal := cert43xG) (by decide +kernel) cert43xBound
lemma cert56xSlice4 : Slice cert56xR cert56xG (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert48xR) (qGoal := cert48xG) (by decide +kernel) cert48xBound
lemma cert56xSlice5 : Slice cert56xR cert56xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert56xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert56xR cert56xG p.1 p.2) cert56xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert56xR cert56xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert56xSlice0) (forall_cons (fun _ h => by cases h; exact cert56xSlice1) (forall_cons (fun _ h => by cases h; exact cert56xSlice2) (forall_cons (fun _ h => by cases h; exact cert56xSlice3) (forall_cons (fun _ h => by cases h; exact cert56xSlice4) (forall_cons (fun _ h => by cases h; exact cert56xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert56xEmpty : BT (List (List Nat)) := BT.empty
lemma cert56xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert56xG (5 - 1) xs.toFinset) cert56xEmpty := trivial
def cert56xBlock5_0Specs : List PoolSpec := []
def cert56xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert56xW cert56xR cert56xSlices cert56xBlock5_0Specs
def cert56xBlock5_0 : List NodeSpec := [([20,0,1,2,3,4],[],[]),([18,0,1,2,3,5],[],[]),([15,0,1,2,4,5],[],[])]
lemma cert56xBlock5_0Ok : checkNodesBT cert56xW cert56xG cert56xMask cert56xBlock5_0Pools cert56xAutos cert56xEmpty 5 cert56xBlock5_0 = true := by decide +kernel
lemma cert56xBlock5_0Mem : ∀ ns ∈ cert56xBlock5_0, Impossible cert56xG 5 (nodeValsBT cert56xW ns).toFinset := checkNodesBT_mem (by decide) cert56xPairs cert56xWOk (buildPoolsBT_sound cert56xSlicesOk) cert56xAutosOk cert56xEmptyOk cert56xBlock5_0Ok
def cert56xBlock5_1Specs : List PoolSpec := []
def cert56xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert56xW cert56xR cert56xSlices cert56xBlock5_1Specs
def cert56xBlock5_1 : List NodeSpec := [([9,0,1,3,4,5],[],[]),([7,0,2,3,4,5],[],[]),([12,1,2,3,4,5],[],[])]
lemma cert56xBlock5_1Ok : checkNodesBT cert56xW cert56xG cert56xMask cert56xBlock5_1Pools cert56xAutos cert56xEmpty 5 cert56xBlock5_1 = true := by decide +kernel
lemma cert56xBlock5_1Mem : ∀ ns ∈ cert56xBlock5_1, Impossible cert56xG 5 (nodeValsBT cert56xW ns).toFinset := checkNodesBT_mem (by decide) cert56xPairs cert56xWOk (buildPoolsBT_sound cert56xSlicesOk) cert56xAutosOk cert56xEmptyOk cert56xBlock5_1Ok
def cert56xNodes5 : List NodeSpec := cert56xBlock5_0 ++ cert56xBlock5_1
def cert56xBucket5 : BT (List (List Nat)) := buildBucketsBT cert56xW cert56xNodes5
lemma cert56xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert56xG 5 xs.toFinset) cert56xBucket5 := buildBucketsBT_of_mem (forall_append cert56xBlock5_0Mem cert56xBlock5_1Mem)
def cert56xBlock6_0Specs : List PoolSpec := [(3,[]),(4,[])]
def cert56xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert56xW cert56xR cert56xSlices cert56xBlock6_0Specs
def cert56xBlock6_0 : List NodeSpec := [([0,1,2,11,3,4,5],[1],[0]),([0,1,2,3,6,4,5],[0],[0]),([0,1,2,3,16,4,5],[],[])]
lemma cert56xBlock6_0Ok : checkNodesBT cert56xW cert56xG cert56xMask cert56xBlock6_0Pools cert56xAutos cert56xBucket5 6 cert56xBlock6_0 = true := by decide +kernel
lemma cert56xBlock6_0Mem : ∀ ns ∈ cert56xBlock6_0, Impossible cert56xG 6 (nodeValsBT cert56xW ns).toFinset := checkNodesBT_mem (by decide) cert56xPairs cert56xWOk (buildPoolsBT_sound cert56xSlicesOk) cert56xAutosOk cert56xBucket5Ok cert56xBlock6_0Ok
def cert56xBlock6_1Specs : List PoolSpec := [(2,[]),(0,[])]
def cert56xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert56xW cert56xR cert56xSlices cert56xBlock6_1Specs
def cert56xBlock6_1 : List NodeSpec := [([0,1,2,3,4,8,5],[0],[0]),([0,1,2,3,4,13,5],[],[]),([0,1,2,3,4,19,5],[1],[0])]
lemma cert56xBlock6_1Ok : checkNodesBT cert56xW cert56xG cert56xMask cert56xBlock6_1Pools cert56xAutos cert56xBucket5 6 cert56xBlock6_1 = true := by decide +kernel
lemma cert56xBlock6_1Mem : ∀ ns ∈ cert56xBlock6_1, Impossible cert56xG 6 (nodeValsBT cert56xW ns).toFinset := checkNodesBT_mem (by decide) cert56xPairs cert56xWOk (buildPoolsBT_sound cert56xSlicesOk) cert56xAutosOk cert56xBucket5Ok cert56xBlock6_1Ok
def cert56xBlock6_2Specs : List PoolSpec := [(3,[]),(2,[])]
def cert56xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert56xW cert56xR cert56xSlices cert56xBlock6_2Specs
def cert56xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,10],[],[]),([0,1,2,3,4,5,14],[0],[0]),([0,1,2,3,4,5,17],[1],[0])]
lemma cert56xBlock6_2Ok : checkNodesBT cert56xW cert56xG cert56xMask cert56xBlock6_2Pools cert56xAutos cert56xBucket5 6 cert56xBlock6_2 = true := by decide +kernel
lemma cert56xBlock6_2Mem : ∀ ns ∈ cert56xBlock6_2, Impossible cert56xG 6 (nodeValsBT cert56xW ns).toFinset := checkNodesBT_mem (by decide) cert56xPairs cert56xWOk (buildPoolsBT_sound cert56xSlicesOk) cert56xAutosOk cert56xBucket5Ok cert56xBlock6_2Ok
def cert56xNodes6 : List NodeSpec := cert56xBlock6_0 ++ cert56xBlock6_1 ++ cert56xBlock6_2
def cert56xBucket6 : BT (List (List Nat)) := buildBucketsBT cert56xW cert56xNodes6
lemma cert56xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert56xG 6 xs.toFinset) cert56xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert56xBlock6_0Mem cert56xBlock6_1Mem) cert56xBlock6_2Mem)
def cert56xBlock7_0Specs : List PoolSpec := [(3,[]),(2,[]),(4,[]),(0,[]),(1,[]),(5,[])]
def cert56xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert56xW cert56xR cert56xSlices cert56xBlock7_0Specs
def cert56xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert56xBlock7_0Ok : checkNodesBT cert56xW cert56xG cert56xMask cert56xBlock7_0Pools cert56xAutos cert56xBucket6 7 cert56xBlock7_0 = true := by decide +kernel
lemma cert56xBlock7_0Mem : ∀ ns ∈ cert56xBlock7_0, Impossible cert56xG 7 (nodeValsBT cert56xW ns).toFinset := checkNodesBT_mem (by decide) cert56xPairs cert56xWOk (buildPoolsBT_sound cert56xSlicesOk) cert56xAutosOk cert56xBucket6Ok cert56xBlock7_0Ok
def cert56xNodes7 : List NodeSpec := cert56xBlock7_0
def cert56xBucket7 : BT (List (List Nat)) := buildBucketsBT cert56xW cert56xNodes7
lemma cert56xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert56xG 7 xs.toFinset) cert56xBucket7 := buildBucketsBT_of_mem cert56xBlock7_0Mem
lemma cert56xBound : Lower cert56xR cert56xG 8 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) cert56xBucket7Ok (by decide +kernel)
def cert57xR := varsOf 246
def cert57xG : Nat := 0xfffffffffffffffffffffffffcfcfcfcfffffffffffff0f0fffffffff0f0f0f0
lemma cert57xBound : Lower cert57xR cert57xG 6 := lift_of (z := 36) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 5,0,32)]) (by decide +kernel) cert42xBound
def cert58xR := varsOf 238
def cert58xG : Nat := 0xfffffffffffffffffffffffffcfcfcfcfffffffffffffffffff0fff0f0f0f0f0
lemma cert58xBound : Lower cert58xR cert58xG 6 := lift_of (z := 68) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 6,0,64)]) (by decide +kernel) cert33xBound
def cert25xR : List Nat := varsOf 255
def cert25xG : Nat := 0xfffffffffffffffffffffffffcfcfcccffffff88fffff888fff8ff88f8f8f888
def cert25xPos : List Nat := [3,3,7,7,11,11,12,12,12,12,13,13,14,14,19,19,20,20,20,20,21,22,35,35,40,40,40,40,41,42,52,52,53,53,54,54,56,56,57,57,58,58,67,67,76,76,77,77,78,78,80,80,81,82,88,88,89,89,90,90,104,104,105,106,112,112,113,114,130,130,130,130,130,130,130,134,134,138,138,140,140,141,141,146,146,148,148,149,154,160,160,160,161,162,164,164,165,165,168,176,177,192,192,192,192,193,194,196,196,197,200,201,208,224]
def cert25xNeg : List Nat := [1,2,5,6,9,10,4,8,68,72,5,9,6,10,17,18,4,16,36,48,5,6,33,34,8,32,48,72,9,10,36,48,37,49,38,50,24,48,25,49,26,50,65,66,68,72,69,73,70,74,16,64,17,18,24,72,25,73,26,74,72,96,73,74,48,96,49,50,2,6,10,18,34,66,128,2,6,2,10,132,136,133,137,2,18,132,144,133,26,0,128,132,33,34,36,132,37,133,136,144,49,0,64,128,132,65,66,68,132,133,136,73,144,96]
def cert25xMask : Nat := fullMask 114
def cert25xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xa213108600044310ccc310d0cc3f,0xa213108600044310c4c310504c15),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x40021187ff88c230f0c20e0f03f,0x40021187bf88c230b0c20a0b02a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3803c0e798000003f00fc03f3fcc,0x3903c8a29020000150054035154c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc0040107e000ffc3f3f03f003ff0,0xc00401054040dfc2a15039002ab0),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1001801f8000f0ffc03ffc03fc000,0x100180150008d057403fa840ac000),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x2001ffe00000ff00003ffffc00000,0x200117000010f200002afc6cc0000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ffe00000000ffffffc0000000000,0x28e4000000202fa8bfc0008000300),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fffffffffff00000000000000000,0x1718e8ce784000000000000000000)]
def cert25xSteps : List (Nat × Nat × Nat) := [(1,2,5),(3,3,8),(3,5,7),(2,8,7),(1,2,6),(3,4,12),(3,6,7),(2,12,7),(1,2,7),(3,2,7),(1,17,3),(1,17,4),(1,3,4),(3,2,20),(2,20,7),(1,3,6),(1,3,7),(3,5,24),(3,6,24),(3,3,7),(1,4,5),(1,4,7),(3,5,29),(3,6,29),(3,4,7),(1,5,6),(1,5,7),(1,6,7),(1,33,7),(2,33,7)]
def cert25xW : BT Decor := buildWiresBT 6 cert25xBase cert25xSteps
def cert25xAutoList : List (List (Nat × Nat)) := [[]]
def cert25xAutos : BT (List (Nat × Nat)) := btOfList 1 cert25xAutoList
lemma cert25xPairs : goodPairs cert25xG cert25xPos cert25xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert25xBaseOk : ∀ x ∈ cert25xBase, faithful cert25xPos cert25xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert25xWOk : btAll (fun x => faithful cert25xPos cert25xNeg x ∧ x.1 < 2^256) cert25xW := buildWiresBT_faithful cert25xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert25xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert25xG = cert25xG) cert25xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert25xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,6),some (subcubeFast 160 0,6),some (subcubeFast 128 2,6),some (subcubeFast 80 0,7),some (subcubeFast 72 0,6),some (subcubeFast 65 0,7),some (subcubeFast 64 4,6),some (subcubeFast 64 16,6),some (subcubeFast 48 0,6),some (subcubeFast 40 0,7),some (subcubeFast 33 0,7),some (subcubeFast 32 4,6),some (subcubeFast 32 8,6),some (subcubeFast 20 0,7),some (subcubeFast 16 4,6),some (subcubeFast 16 8,6),some (subcubeFast 12 0,7),some (subcubeFast 8 16,6),some (subcubeFast 4 8,6),some (subcubeFast 4 16,6),some (subcubeFast 3 0,8),some (subcubeFast 2 1,8),some (subcubeFast 1 8,6),some (subcubeFast 1 16,6)]
def cert25xSlices : BT (Option (Nat × Nat)) := btOfList 5 cert25xSliceList
lemma cert25xSlice0 : Slice cert25xR cert25xG (subcubeFast 192 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert26xR) (qGoal := cert26xG) (by decide +kernel) cert26xBound
lemma cert25xSlice1 : Slice cert25xR cert25xG (subcubeFast 160 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert28xR) (qGoal := cert28xG) (by decide +kernel) cert28xBound
lemma cert25xSlice2 : Slice cert25xR cert25xG (subcubeFast 128 2) 6 := slice_fast_direct (zDead := 0) (qRoots := cert30xR) (qGoal := cert30xG) (by decide +kernel) cert30xBound
lemma cert25xSlice3 : Slice cert25xR cert25xG (subcubeFast 80 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert31xR) (qGoal := cert31xG) (by decide +kernel) cert31xBound
lemma cert25xSlice4 : Slice cert25xR cert25xG (subcubeFast 72 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert35xR) (qGoal := cert35xG) (by decide +kernel) cert35xBound
lemma cert25xSlice5 : Slice cert25xR cert25xG (subcubeFast 65 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert36xR) (qGoal := cert36xG) (by decide +kernel) cert36xBound
lemma cert25xSlice6 : Slice cert25xR cert25xG (subcubeFast 64 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert37xR) (qGoal := cert37xG) (by decide +kernel) cert37xBound
lemma cert25xSlice7 : Slice cert25xR cert25xG (subcubeFast 64 16) 6 := slice_fast_direct (zDead := 0) (qRoots := cert38xR) (qGoal := cert38xG) (by decide +kernel) cert38xBound
lemma cert25xSlice8 : Slice cert25xR cert25xG (subcubeFast 48 0) 6 := slice_fast_direct (zDead := 0) (qRoots := cert39xR) (qGoal := cert39xG) (by decide +kernel) cert39xBound
lemma cert25xSlice9 : Slice cert25xR cert25xG (subcubeFast 40 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert41xR) (qGoal := cert41xG) (by decide +kernel) cert41xBound
lemma cert25xSlice10 : Slice cert25xR cert25xG (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert44xR) (qGoal := cert44xG) (by decide +kernel) cert44xBound
lemma cert25xSlice11 : Slice cert25xR cert25xG (subcubeFast 32 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert45xR) (qGoal := cert45xG) (by decide +kernel) cert45xBound
lemma cert25xSlice12 : Slice cert25xR cert25xG (subcubeFast 32 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert46xR) (qGoal := cert46xG) (by decide +kernel) cert46xBound
lemma cert25xSlice13 : Slice cert25xR cert25xG (subcubeFast 20 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert47xR) (qGoal := cert47xG) (by decide +kernel) cert47xBound
lemma cert25xSlice14 : Slice cert25xR cert25xG (subcubeFast 16 4) 6 := slice_fast_direct (zDead := 0) (qRoots := cert49xR) (qGoal := cert49xG) (by decide +kernel) cert49xBound
lemma cert25xSlice15 : Slice cert25xR cert25xG (subcubeFast 16 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert50xR) (qGoal := cert50xG) (by decide +kernel) cert50xBound
lemma cert25xSlice16 : Slice cert25xR cert25xG (subcubeFast 12 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert51xR) (qGoal := cert51xG) (by decide +kernel) cert51xBound
lemma cert25xSlice17 : Slice cert25xR cert25xG (subcubeFast 8 16) 6 := slice_fast_direct (zDead := 0) (qRoots := cert53xR) (qGoal := cert53xG) (by decide +kernel) cert53xBound
lemma cert25xSlice18 : Slice cert25xR cert25xG (subcubeFast 4 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert54xR) (qGoal := cert54xG) (by decide +kernel) cert54xBound
lemma cert25xSlice19 : Slice cert25xR cert25xG (subcubeFast 4 16) 6 := slice_fast_direct (zDead := 0) (qRoots := cert55xR) (qGoal := cert55xG) (by decide +kernel) cert55xBound
lemma cert25xSlice20 : Slice cert25xR cert25xG (subcubeFast 3 0) 8 := slice_fast_direct (zDead := 0) (qRoots := cert56xR) (qGoal := cert56xG) (by decide +kernel) cert56xBound
lemma cert25xSlice21 : Slice cert25xR cert25xG (subcubeFast 2 1) 8 := slice_fast_direct (zDead := 0) (qRoots := cert56xR) (qGoal := cert56xG) (by decide +kernel) cert56xBound
lemma cert25xSlice22 : Slice cert25xR cert25xG (subcubeFast 1 8) 6 := slice_fast_direct (zDead := 0) (qRoots := cert57xR) (qGoal := cert57xG) (by decide +kernel) cert57xBound
lemma cert25xSlice23 : Slice cert25xR cert25xG (subcubeFast 1 16) 6 := slice_fast_direct (zDead := 0) (qRoots := cert58xR) (qGoal := cert58xG) (by decide +kernel) cert58xBound
lemma cert25xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert25xR cert25xG p.1 p.2) cert25xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert25xR cert25xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert25xSlice0) (forall_cons (fun _ h => by cases h; exact cert25xSlice1) (forall_cons (fun _ h => by cases h; exact cert25xSlice2) (forall_cons (fun _ h => by cases h; exact cert25xSlice3) (forall_cons (fun _ h => by cases h; exact cert25xSlice4) (forall_cons (fun _ h => by cases h; exact cert25xSlice5) (forall_cons (fun _ h => by cases h; exact cert25xSlice6) (forall_cons (fun _ h => by cases h; exact cert25xSlice7) (forall_cons (fun _ h => by cases h; exact cert25xSlice8) (forall_cons (fun _ h => by cases h; exact cert25xSlice9) (forall_cons (fun _ h => by cases h; exact cert25xSlice10) (forall_cons (fun _ h => by cases h; exact cert25xSlice11) (forall_cons (fun _ h => by cases h; exact cert25xSlice12) (forall_cons (fun _ h => by cases h; exact cert25xSlice13) (forall_cons (fun _ h => by cases h; exact cert25xSlice14) (forall_cons (fun _ h => by cases h; exact cert25xSlice15) (forall_cons (fun _ h => by cases h; exact cert25xSlice16) (forall_cons (fun _ h => by cases h; exact cert25xSlice17) (forall_cons (fun _ h => by cases h; exact cert25xSlice18) (forall_cons (fun _ h => by cases h; exact cert25xSlice19) (forall_cons (fun _ h => by cases h; exact cert25xSlice20) (forall_cons (fun _ h => by cases h; exact cert25xSlice21) (forall_cons (fun _ h => by cases h; exact cert25xSlice22) (forall_cons (fun _ h => by cases h; exact cert25xSlice23) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))
def cert25xEmpty : BT (List (List Nat)) := BT.empty
lemma cert25xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert25xG (8 - 1) xs.toFinset) cert25xEmpty := trivial
def cert25xBlock8_0Specs : List PoolSpec := [(13,[])]
def cert25xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert25xW cert25xR cert25xSlices cert25xBlock8_0Specs
def cert25xBlock8_0 : List NodeSpec := [([22,0,1,2,3,4,5,6,7],[],[]),([11,0,1,2,3,4,5,6,7],[0],[]),([15,0,1,2,3,4,5,6,7],[0],[])]
lemma cert25xBlock8_0Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock8_0Pools cert25xAutos cert25xEmpty 8 cert25xBlock8_0 = true := by decide +kernel
lemma cert25xBlock8_0Mem : ∀ ns ∈ cert25xBlock8_0, Impossible cert25xG 8 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xEmptyOk cert25xBlock8_0Ok
def cert25xBlock8_1Specs : List PoolSpec := [(13,[(3,6,7)]),(21,[(1,5,6),(2,33,7)])]
def cert25xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert25xW cert25xR cert25xSlices cert25xBlock8_1Specs
def cert25xBlock8_1 : List NodeSpec := [([37,0,1,2,3,4,5,6,7],[1],[]),([14,0,1,2,3,4,5,12,7],[0],[]),([26,0,1,2,3,4,5,6,7],[],[])]
lemma cert25xBlock8_1Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock8_1Pools cert25xAutos cert25xEmpty 8 cert25xBlock8_1 = true := by decide +kernel
lemma cert25xBlock8_1Mem : ∀ ns ∈ cert25xBlock8_1, Impossible cert25xG 8 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xEmptyOk cert25xBlock8_1Ok
def cert25xBlock8_2Specs : List PoolSpec := [(16,[(3,5,7)]),(20,[(1,3,7),(3,5,24)]),(21,[(1,3,7),(3,5,24)]),(20,[(1,4,7),(3,6,29)]),(21,[(1,4,7),(3,6,29)])]
def cert25xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 3 cert25xW cert25xR cert25xSlices cert25xBlock8_2Specs
def cert25xBlock8_2 : List NodeSpec := [([31,0,1,2,3,4,5,7],[3,4],[]),([10,0,1,2,3,4,8,6,7],[0],[]),([25,0,1,2,3,4,6,7],[1,2],[])]
lemma cert25xBlock8_2Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock8_2Pools cert25xAutos cert25xEmpty 8 cert25xBlock8_2 = true := by decide +kernel
lemma cert25xBlock8_2Mem : ∀ ns ∈ cert25xBlock8_2, Impossible cert25xG 8 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xEmptyOk cert25xBlock8_2Ok
def cert25xBlock8_3Specs : List PoolSpec := [(20,[(1,2,5),(3,3,8)]),(21,[(1,2,5),(3,3,8)]),(20,[(1,2,6),(3,4,12)]),(21,[(1,2,6),(3,4,12)])]
def cert25xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 2 cert25xW cert25xR cert25xSlices cert25xBlock8_3Specs
def cert25xBlock8_3 : List NodeSpec := [([30,0,1,2,3,4,5,6,7],[],[]),([13,0,1,2,3,5,6,7],[2,3],[]),([9,0,1,2,4,5,6,7],[0,1],[])]
lemma cert25xBlock8_3Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock8_3Pools cert25xAutos cert25xEmpty 8 cert25xBlock8_3 = true := by decide +kernel
lemma cert25xBlock8_3Mem : ∀ ns ∈ cert25xBlock8_3, Impossible cert25xG 8 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xEmptyOk cert25xBlock8_3Ok
def cert25xBlock8_4Specs : List PoolSpec := [(0,[]),(20,[(1,3,4),(3,2,20)]),(21,[(1,3,4),(3,2,20)])]
def cert25xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 2 cert25xW cert25xR cert25xSlices cert25xBlock8_4Specs
def cert25xBlock8_4 : List NodeSpec := [([21,0,1,3,4,5,6,7],[1,2],[]),([0,1,2,3,4,5,6,7,36],[],[]),([0,1,2,3,4,5,33,7,35],[0],[])]
lemma cert25xBlock8_4Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock8_4Pools cert25xAutos cert25xEmpty 8 cert25xBlock8_4 = true := by decide +kernel
lemma cert25xBlock8_4Mem : ∀ ns ∈ cert25xBlock8_4, Impossible cert25xG 8 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xEmptyOk cert25xBlock8_4Ok
def cert25xBlock8_5Specs : List PoolSpec := [(0,[]),(2,[])]
def cert25xBlock8_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert25xW cert25xR cert25xSlices cert25xBlock8_5Specs
def cert25xBlock8_5 : List NodeSpec := [([0,1,2,3,4,6,33,7,34],[0],[]),([0,1,2,3,19,5,6,7],[1],[]),([0,1,2,18,4,5,6,7],[1],[])]
lemma cert25xBlock8_5Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock8_5Pools cert25xAutos cert25xEmpty 8 cert25xBlock8_5 = true := by decide +kernel
lemma cert25xBlock8_5Mem : ∀ ns ∈ cert25xBlock8_5, Impossible cert25xG 8 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xEmptyOk cert25xBlock8_5Ok
def cert25xNodes8 : List NodeSpec := cert25xBlock8_0 ++ cert25xBlock8_1 ++ cert25xBlock8_2 ++ cert25xBlock8_3 ++ cert25xBlock8_4 ++ cert25xBlock8_5
def cert25xBucket8 : BT (List (List Nat)) := buildBucketsBT cert25xW cert25xNodes8
lemma cert25xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert25xG 8 xs.toFinset) cert25xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append cert25xBlock8_0Mem cert25xBlock8_1Mem) cert25xBlock8_2Mem) cert25xBlock8_3Mem) cert25xBlock8_4Mem) cert25xBlock8_5Mem)
def cert25xBlock9_0Specs : List PoolSpec := [(13,[]),(16,[]),(6,[]),(0,[]),(2,[]),(21,[]),(9,[]),(3,[]),(12,[]),(7,[]),(10,[]),(17,[]),(1,[]),(20,[(3,5,7)]),(20,[(3,6,7)])]
def cert25xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert25xW cert25xR cert25xSlices cert25xBlock9_0Specs
def cert25xBlock9_0 : List NodeSpec := [([14,0,1,2,3,4,5,6,7],[1,2,3,5,7,8,12,14],[0]),([10,0,1,2,3,4,5,6,7],[0,2,3,5,6,9,12,13],[0]),([32,0,1,2,3,4,5,6,7],[0,4,5,7,10,11,12],[])]
lemma cert25xBlock9_0Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock9_0Pools cert25xAutos cert25xBucket8 9 cert25xBlock9_0 = true := by decide +kernel
lemma cert25xBlock9_0Mem : ∀ ns ∈ cert25xBlock9_0, Impossible cert25xG 9 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xBucket8Ok cert25xBlock9_0Ok
def cert25xBlock9_1Specs : List PoolSpec := [(13,[]),(11,[]),(16,[]),(0,[]),(2,[]),(5,[]),(21,[]),(15,[]),(23,[]),(21,[(1,3,4)]),(9,[]),(3,[])]
def cert25xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert25xW cert25xR cert25xSlices cert25xBlock9_1Specs
def cert25xBlock9_1 : List NodeSpec := [([27,0,1,2,3,4,5,6,7],[2,3,4,5,6,7,10],[]),([17,0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0]),([0,1,2,3,4,20,5,6,7],[2,3,7,8,9,10,11],[0])]
lemma cert25xBlock9_1Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock9_1Pools cert25xAutos cert25xBucket8 9 cert25xBlock9_1 = true := by decide +kernel
lemma cert25xBlock9_1Mem : ∀ ns ∈ cert25xBlock9_1, Impossible cert25xG 9 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xBucket8Ok cert25xBlock9_1Ok
def cert25xBlock9_2Specs : List PoolSpec := [(13,[]),(11,[]),(16,[]),(20,[(1,2,5)]),(6,[]),(0,[]),(21,[(1,2,5)]),(20,[(1,2,6)]),(21,[(1,2,6)]),(23,[]),(3,[]),(8,[]),(21,[(1,4,5)])]
def cert25xBlock9_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert25xW cert25xR cert25xSlices cert25xBlock9_2Specs
def cert25xBlock9_2 : List NodeSpec := [([0,1,2,3,4,5,8,6,7],[0,1,2,3,4,5,6],[0]),([0,1,2,3,4,5,28,6,7],[0,9,10,11,12],[]),([0,1,2,3,4,5,6,12,7],[0,1,2,4,5,7,8],[0])]
lemma cert25xBlock9_2Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock9_2Pools cert25xAutos cert25xBucket8 9 cert25xBlock9_2 = true := by decide +kernel
lemma cert25xBlock9_2Mem : ∀ ns ∈ cert25xBlock9_2, Impossible cert25xG 9 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xBucket8Ok cert25xBlock9_2Ok
def cert25xBlock9_3Specs : List PoolSpec := [(13,[]),(11,[]),(16,[]),(6,[]),(0,[]),(14,[]),(20,[(1,2,7)]),(21,[(1,2,7)]),(9,[]),(3,[]),(4,[]),(22,[]),(21,[(1,3,6)]),(20,[(1,5,6)]),(21,[(1,5,6)])]
def cert25xBlock9_3Pools : BT (Option BoundPool) := buildPoolsBT 4 cert25xW cert25xR cert25xSlices cert25xBlock9_3Specs
def cert25xBlock9_3 : List NodeSpec := [([0,1,2,3,4,5,6,23,7],[2,8,10,11,12],[]),([0,1,2,3,4,5,6,33,7],[0,1,3,4,8,9,13,14],[0]),([0,1,2,3,4,5,6,7,16],[1,2,3,5,6,7],[])]
lemma cert25xBlock9_3Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock9_3Pools cert25xAutos cert25xBucket8 9 cert25xBlock9_3 = true := by decide +kernel
lemma cert25xBlock9_3Mem : ∀ ns ∈ cert25xBlock9_3, Impossible cert25xG 9 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xBucket8Ok cert25xBlock9_3Ok
def cert25xBlock9_4Specs : List PoolSpec := [(13,[]),(16,[]),(6,[]),(15,[]),(9,[]),(3,[]),(12,[]),(20,[(1,3,7)]),(21,[(1,3,7)]),(7,[]),(20,[(1,4,7)]),(21,[(1,4,7)]),(1,[]),(20,[(1,5,7)]),(19,[])]
def cert25xBlock9_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert25xW cert25xR cert25xSlices cert25xBlock9_4Specs
def cert25xBlock9_4 : List NodeSpec := [([0,1,2,3,4,5,6,7,24],[1,3,4,5,6,7,8],[0]),([0,1,2,3,4,5,6,7,29],[0,4,5,6,9,10,11],[0]),([0,1,2,3,4,5,6,7,34],[2,4,5,12,13,14],[0])]
lemma cert25xBlock9_4Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock9_4Pools cert25xAutos cert25xBucket8 9 cert25xBlock9_4 = true := by decide +kernel
lemma cert25xBlock9_4Mem : ∀ ns ∈ cert25xBlock9_4, Impossible cert25xG 9 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xBucket8Ok cert25xBlock9_4Ok
def cert25xBlock9_5Specs : List PoolSpec := [(6,[]),(0,[]),(9,[]),(3,[]),(20,[(1,6,7)]),(18,[])]
def cert25xBlock9_5Pools : BT (Option BoundPool) := buildPoolsBT 3 cert25xW cert25xR cert25xSlices cert25xBlock9_5Specs
def cert25xBlock9_5 : List NodeSpec := [([0,1,2,3,4,5,6,7,35],[0,1,2,3,4,5],[0])]
lemma cert25xBlock9_5Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock9_5Pools cert25xAutos cert25xBucket8 9 cert25xBlock9_5 = true := by decide +kernel
lemma cert25xBlock9_5Mem : ∀ ns ∈ cert25xBlock9_5, Impossible cert25xG 9 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xBucket8Ok cert25xBlock9_5Ok
def cert25xNodes9 : List NodeSpec := cert25xBlock9_0 ++ cert25xBlock9_1 ++ cert25xBlock9_2 ++ cert25xBlock9_3 ++ cert25xBlock9_4 ++ cert25xBlock9_5
def cert25xBucket9 : BT (List (List Nat)) := buildBucketsBT cert25xW cert25xNodes9
lemma cert25xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert25xG 9 xs.toFinset) cert25xBucket9 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append cert25xBlock9_0Mem cert25xBlock9_1Mem) cert25xBlock9_2Mem) cert25xBlock9_3Mem) cert25xBlock9_4Mem) cert25xBlock9_5Mem)
def cert25xBlock10_0Specs : List PoolSpec := [(13,[]),(16,[]),(21,[]),(9,[]),(3,[]),(20,[])]
def cert25xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert25xW cert25xR cert25xSlices cert25xBlock10_0Specs
def cert25xBlock10_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4,5],[0])]
lemma cert25xBlock10_0Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock10_0Pools cert25xAutos cert25xBucket9 10 cert25xBlock10_0 = true := by decide +kernel
lemma cert25xBlock10_0Mem : ∀ ns ∈ cert25xBlock10_0, Impossible cert25xG 10 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xBucket9Ok cert25xBlock10_0Ok
def cert25xNodes10 : List NodeSpec := cert25xBlock10_0
def cert25xBucket10 : BT (List (List Nat)) := buildBucketsBT cert25xW cert25xNodes10
lemma cert25xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert25xG 10 xs.toFinset) cert25xBucket10 := buildBucketsBT_of_mem cert25xBlock10_0Mem
lemma cert25xBound : Lower cert25xR cert25xG 11 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40),(VAR 6,16,80),(VAR 7,2,130)]) (by decide +kernel) cert25xBucket10Ok (by decide +kernel)
namespace Graph10
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 1) || (x 1 && x 7) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,7]⟩,⟨.and,[1,8]⟩,⟨.or,[3,4]⟩,⟨.and,[2,10]⟩,⟨.or,[3,7]⟩,⟨.and,[5,12]⟩,⟨.or,[4,7]⟩,⟨.and,[6,14]⟩,⟨.or,[9,11]⟩,⟨.or,[16,13]⟩,⟨.or,[17,15]⟩],18⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert25xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert25xG ≠ 0 := by decide
  have hlt : cert25xG < 2^256 := by decide
  have hbit : cert25xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert25xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert25xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph10
end Frontier
