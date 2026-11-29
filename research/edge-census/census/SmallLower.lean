import Theta233Lower
import Padding
namespace FrontierSmall
open CycleLeaves Frontier PEqualNP.CircuitLowerBounds
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert1xR : List Nat := varsOf 120
def cert1xG : Nat := 0xffffff00ffff0000ff00ff00ff000000ffffff00ffff0000ff00ff00ff000000
def cert1xPos : List Nat := [24,24,40,40,104,104,112]
def cert1xNeg : List Nat := [8,16,8,32,72,96,96]
def cert1xMask : Nat := fullMask 7
def cert1xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x68),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert1xSteps : List (Nat × Nat × Nat) := []
def cert1xW : BT Decor := buildWiresBT 2 cert1xBase cert1xSteps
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
def cert1xSliceList : List (Option (Nat × Nat)) := []
def cert1xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert1xSliceList
lemma cert1xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert1xR cert1xG p.1 p.2) cert1xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert1xR cert1xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert1xEmpty : BT (List (List Nat)) := BT.empty
lemma cert1xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG (3 - 1) xs.toFinset) cert1xEmpty := trivial
def cert1xBlock3_0Specs : List PoolSpec := []
def cert1xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock3_0Specs
def cert1xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert1xBlock3_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock3_0Pools cert1xAutos cert1xEmpty 3 cert1xBlock3_0 = true := by decide +kernel
lemma cert1xBlock3_0Mem : ∀ ns ∈ cert1xBlock3_0, Impossible cert1xG 3 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xEmptyOk cert1xBlock3_0Ok
def cert1xNodes3 : List NodeSpec := cert1xBlock3_0
def cert1xBucket3 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes3
lemma cert1xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 3 xs.toFinset) cert1xBucket3 := buildBucketsBT_of_mem cert1xBlock3_0Mem
lemma cert1xBound : Lower cert1xR cert1xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 6,16,80)]) (by decide +kernel) cert1xBucket3Ok (by decide +kernel)
def cert2xR : List Nat := varsOf 184
def cert2xG : Nat := 0xffffffffff000000ffffffffff000000ff00ff00ff000000ff00ff00ff000000
def cert2xPos : List Nat := [24,24,40,40,152,152,176]
def cert2xNeg : List Nat := [8,16,8,32,136,144,144]
def cert2xMask : Nat := fullMask 7
def cert2xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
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
lemma cert2xBound : Lower cert2xR cert2xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 7,32,160)]) (by decide +kernel) cert2xBucket3Ok (by decide +kernel)
def cert3xR : List Nat := varsOf 216
def cert3xG : Nat := 0xffffffffffffffffff000000ff000000ffff0000ffff0000ff000000ff000000
def cert3xPos : List Nat := [24,24,80,80,152,152,200]
def cert3xNeg : List Nat := [8,16,16,64,136,144,136]
def cert3xMask : Nat := fullMask 7
def cert3xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73,0x51),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x26),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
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
lemma cert3xBound : Lower cert3xR cert3xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 6,16,80),(VAR 7,64,192)]) (by decide +kernel) cert3xBucket3Ok (by decide +kernel)
def cert4xR : List Nat := varsOf 232
def cert4xG : Nat := 0xffffffffffffffffffffffff00000000ff00ff0000000000ff00ff0000000000
def cert4xPos : List Nat := [40,40,104,104,160,160,200]
def cert4xNeg : List Nat := [8,32,72,96,32,128,72]
def cert4xMask : Nat := fullMask 7
def cert4xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4f,0x45),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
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
lemma cert4xBound : Lower cert4xR cert4xG 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 5,8,40),(VAR 6,128,192),(VAR 7,32,160)]) (by decide +kernel) cert4xBucket3Ok (by decide +kernel)
def cert5xR : List Nat := varsOf 240
def cert5xG : Nat := 0xffffffffffffffffffffffff00000000ffff0000ffff00000000000000000000
def cert5xPos : List Nat := [80,80,112,112,160,176,192,192]
def cert5xNeg : List Nat := [16,64,48,96,32,48,64,128]
def cert5xMask : Nat := fullMask 8
def cert5xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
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
lemma cert5xBound : Lower cert5xR cert5xG 4 := lower_of_forestBT (essPairs := [(VAR 4,64,80),(VAR 5,128,160),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) cert5xBucket3Ok (by decide +kernel)
def cert0xR : List Nat := varsOf 248
def cert0xG : Nat := 0xffffffffffffffffffffffffff000000ffffff00ffff0000ff00ff00ff000000
def cert0xPos : List Nat := [24,24,24,24,24,24,40,40,40,40,40,40,56,80,80,80,80,104,104,112,112,152,152,160,160,176,176,192,192,200,200]
def cert0xNeg : List Nat := [8,16,48,72,136,144,8,32,48,72,96,136,48,16,64,96,144,72,96,48,96,136,144,32,128,48,144,64,128,72,136]
def cert0xMask : Nat := fullMask 31
def cert0xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x60661fff,0x60220a59),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x679f03f,0x6493126),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x79e1fc0,0x29c9584),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x781fe000,0x2816c608),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe00000,0x55610830)]
def cert0xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,1,7),(1,0,4),(3,2,9),(1,1,2),(3,0,11),(1,1,3),(1,1,4),(3,3,14),(1,2,3),(2,16,4),(1,2,4),(1,3,4)]
def cert0xW : BT Decor := buildWiresBT 5 cert0xBase cert0xSteps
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
def cert0xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4)]
def cert0xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert0xSliceList
lemma cert0xSlice0 : Slice cert0xR cert0xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert1xR) (qGoal := cert1xG) (by decide +kernel) cert1xBound
lemma cert0xSlice1 : Slice cert0xR cert0xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert0xSlice2 : Slice cert0xR cert0xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert0xSlice3 : Slice cert0xR cert0xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert0xSlice4 : Slice cert0xR cert0xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert5xR) (qGoal := cert5xG) (by decide +kernel) cert5xBound
lemma cert0xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert0xR cert0xG p.1 p.2) cert0xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert0xR cert0xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert0xSlice0) (forall_cons (fun _ h => by cases h; exact cert0xSlice1) (forall_cons (fun _ h => by cases h; exact cert0xSlice2) (forall_cons (fun _ h => by cases h; exact cert0xSlice3) (forall_cons (fun _ h => by cases h; exact cert0xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert0xEmpty : BT (List (List Nat)) := BT.empty
lemma cert0xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG (4 - 1) xs.toFinset) cert0xEmpty := trivial
def cert0xBlock4_0Specs : List PoolSpec := []
def cert0xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock4_0Specs
def cert0xBlock4_0 : List NodeSpec := [([17,0,1,2,3],[],[]),([15,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert0xBlock4_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock4_0Pools cert0xAutos cert0xEmpty 4 cert0xBlock4_0 = true := by decide +kernel
lemma cert0xBlock4_0Mem : ∀ ns ∈ cert0xBlock4_0, Impossible cert0xG 4 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xEmptyOk cert0xBlock4_0Ok
def cert0xBlock4_1Specs : List PoolSpec := []
def cert0xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock4_1Specs
def cert0xBlock4_1 : List NodeSpec := [([8,0,2,3,4],[],[]),([12,1,2,3,4],[],[])]
lemma cert0xBlock4_1Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock4_1Pools cert0xAutos cert0xEmpty 4 cert0xBlock4_1 = true := by decide +kernel
lemma cert0xBlock4_1Mem : ∀ ns ∈ cert0xBlock4_1, Impossible cert0xG 4 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xEmptyOk cert0xBlock4_1Ok
def cert0xNodes4 : List NodeSpec := cert0xBlock4_0 ++ cert0xBlock4_1
def cert0xBucket4 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes4
lemma cert0xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 4 xs.toFinset) cert0xBucket4 := buildBucketsBT_of_mem (forall_append cert0xBlock4_0Mem cert0xBlock4_1Mem)
def cert0xBlock5_0Specs : List PoolSpec := [(4,[])]
def cert0xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock5_0Specs
def cert0xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[],[]),([0,1,2,11,3,4],[0],[0])]
lemma cert0xBlock5_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock5_0Pools cert0xAutos cert0xBucket4 5 cert0xBlock5_0 = true := by decide +kernel
lemma cert0xBlock5_0Mem : ∀ ns ∈ cert0xBlock5_0, Impossible cert0xG 5 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket4Ok cert0xBlock5_0Ok
def cert0xBlock5_1Specs : List PoolSpec := [(3,[]),(0,[])]
def cert0xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock5_1Specs
def cert0xBlock5_1 : List NodeSpec := [([0,1,2,3,7,4],[0],[0]),([0,1,2,3,13,4],[],[]),([0,1,2,3,16,4],[1],[0])]
lemma cert0xBlock5_1Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock5_1Pools cert0xAutos cert0xBucket4 5 cert0xBlock5_1 = true := by decide +kernel
lemma cert0xBlock5_1Mem : ∀ ns ∈ cert0xBlock5_1, Impossible cert0xG 5 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket4Ok cert0xBlock5_1Ok
def cert0xBlock5_2Specs : List PoolSpec := [(2,[]),(1,[])]
def cert0xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock5_2Specs
def cert0xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[1],[0]),([0,1,2,3,4,18],[],[])]
lemma cert0xBlock5_2Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock5_2Pools cert0xAutos cert0xBucket4 5 cert0xBlock5_2 = true := by decide +kernel
lemma cert0xBlock5_2Mem : ∀ ns ∈ cert0xBlock5_2, Impossible cert0xG 5 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket4Ok cert0xBlock5_2Ok
def cert0xBlock5_3Specs : List PoolSpec := []
def cert0xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert0xW cert0xR cert0xSlices cert0xBlock5_3Specs
def cert0xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert0xBlock5_3Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock5_3Pools cert0xAutos cert0xBucket4 5 cert0xBlock5_3 = true := by decide +kernel
lemma cert0xBlock5_3Mem : ∀ ns ∈ cert0xBlock5_3, Impossible cert0xG 5 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket4Ok cert0xBlock5_3Ok
def cert0xNodes5 : List NodeSpec := cert0xBlock5_0 ++ cert0xBlock5_1 ++ cert0xBlock5_2 ++ cert0xBlock5_3
def cert0xBucket5 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes5
lemma cert0xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 5 xs.toFinset) cert0xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert0xBlock5_0Mem cert0xBlock5_1Mem) cert0xBlock5_2Mem) cert0xBlock5_3Mem)
def cert0xBlock6_0Specs : List PoolSpec := [(3,[]),(2,[]),(4,[]),(1,[]),(0,[])]
def cert0xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert0xW cert0xR cert0xSlices cert0xBlock6_0Specs
def cert0xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert0xBlock6_0Ok : checkNodesBT cert0xW cert0xG cert0xMask cert0xBlock6_0Pools cert0xAutos cert0xBucket5 6 cert0xBlock6_0 = true := by decide +kernel
lemma cert0xBlock6_0Mem : ∀ ns ∈ cert0xBlock6_0, Impossible cert0xG 6 (nodeValsBT cert0xW ns).toFinset := checkNodesBT_mem (by decide) cert0xPairs cert0xWOk (buildPoolsBT_sound cert0xSlicesOk) cert0xAutosOk cert0xBucket5Ok cert0xBlock6_0Ok
def cert0xNodes6 : List NodeSpec := cert0xBlock6_0
def cert0xBucket6 : BT (List (List Nat)) := buildBucketsBT cert0xW cert0xNodes6
lemma cert0xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert0xG 6 xs.toFinset) cert0xBucket6 := buildBucketsBT_of_mem cert0xBlock6_0Mem
lemma cert0xBound : Lower cert0xR cert0xG 7 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) cert0xBucket6Ok (by decide +kernel)
def cert7xR : List Nat := varsOf 60
def cert7xG : Nat := 0xfff0ff00f0f0f000fff0ff00f0f0f000fff0ff00f0f0f000fff0ff00f0f0f000
def cert7xPos : List Nat := [12,12,20,20,52,52,56]
def cert7xNeg : List Nat := [4,8,4,16,36,48,48]
def cert7xMask : Nat := fullMask 7
def cert7xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x43,0x2),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7c,0x68),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x70,0x70)]
def cert7xSteps : List (Nat × Nat × Nat) := []
def cert7xW : BT Decor := buildWiresBT 2 cert7xBase cert7xSteps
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
def cert7xSliceList : List (Option (Nat × Nat)) := []
def cert7xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert7xSliceList
lemma cert7xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert7xR cert7xG p.1 p.2) cert7xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert7xR cert7xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert7xEmpty : BT (List (List Nat)) := BT.empty
lemma cert7xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG (3 - 1) xs.toFinset) cert7xEmpty := trivial
def cert7xBlock3_0Specs : List PoolSpec := []
def cert7xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert7xW cert7xR cert7xSlices cert7xBlock3_0Specs
def cert7xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert7xBlock3_0Ok : checkNodesBT cert7xW cert7xG cert7xMask cert7xBlock3_0Pools cert7xAutos cert7xEmpty 3 cert7xBlock3_0 = true := by decide +kernel
lemma cert7xBlock3_0Mem : ∀ ns ∈ cert7xBlock3_0, Impossible cert7xG 3 (nodeValsBT cert7xW ns).toFinset := checkNodesBT_mem (by decide) cert7xPairs cert7xWOk (buildPoolsBT_sound cert7xSlicesOk) cert7xAutosOk cert7xEmptyOk cert7xBlock3_0Ok
def cert7xNodes3 : List NodeSpec := cert7xBlock3_0
def cert7xBucket3 : BT (List (List Nat)) := buildBucketsBT cert7xW cert7xNodes3
lemma cert7xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert7xG 3 xs.toFinset) cert7xBucket3 := buildBucketsBT_of_mem cert7xBlock3_0Mem
lemma cert7xBound : Lower cert7xR cert7xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40)]) (by decide +kernel) cert7xBucket3Ok (by decide +kernel)
def cert8xR : List Nat := varsOf 92
def cert8xG : Nat := 0xfffff000fffff000f0f0f000f0f0f000fffff000fffff000f0f0f000f0f0f000
def cert8xPos : List Nat := [12,12,20,20,76,76,88]
def cert8xNeg : List Nat := [4,8,4,16,68,72,72]
def cert8xMask : Nat := fullMask 7
def cert8xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73,0x62),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x8),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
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
lemma cert8xBound : Lower cert8xR cert8xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 6,16,80)]) (by decide +kernel) cert8xBucket3Ok (by decide +kernel)
def cert9xR : List Nat := varsOf 172
def cert9xG : Nat := 0xfffffffff000f000fffffffff000f000ff00ff00f000f000ff00ff00f000f000
def cert9xPos : List Nat := [12,12,40,40,140,140,164]
def cert9xNeg : List Nat := [4,8,8,32,132,136,132]
def cert9xMask : Nat := fullMask 7
def cert9xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73,0x51),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x26),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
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
lemma cert9xBound : Lower cert9xR cert9xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,8,40),(VAR 7,32,160)]) (by decide +kernel) cert9xBucket3Ok (by decide +kernel)
def cert10xR : List Nat := varsOf 212
def cert10xG : Nat := 0xfffffffffffffffff0f00000f0f00000ffff0000ffff0000f0f00000f0f00000
def cert10xPos : List Nat := [20,20,80,80,148,148,196]
def cert10xNeg : List Nat := [4,16,16,64,132,144,132]
def cert10xMask : Nat := fullMask 7
def cert10xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73,0x51),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x26),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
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
lemma cert10xBound : Lower cert10xR cert10xG 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 6,16,80),(VAR 7,64,192)]) (by decide +kernel) cert10xBucket3Ok (by decide +kernel)
def cert6xR : List Nat := varsOf 252
def cert6xG : Nat := 0xfffffffffffffffffffffffff0f0f000ffffff00fffff000fff0ff00f0f0f000
def cert6xPos : List Nat := [12,12,12,12,12,12,20,20,20,20,20,40,40,40,52,52,56,56,76,76,80,80,88,88,104,112,140,140,148,160,164,164,176,192,196,200]
def cert6xNeg : List Nat := [4,8,68,72,132,136,4,16,36,48,132,32,48,72,36,48,24,48,68,72,16,64,24,72,72,48,132,136,132,32,36,132,48,64,132,72]
def cert6xMask : Nat := fullMask 36
def cert6xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4dc0cc7ff,0x4d4044555),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x80dcf383f,0x809c9202a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x112f3c7c0,0x102539280),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1e303f800,0x16202db00),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xe03fc0000,0xa01ac200c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffc000000,0x49c000430)]
def cert6xSteps : List (Nat × Nat × Nat) := [(1,0,3),(3,1,6),(1,0,4),(3,2,8),(1,0,5),(1,1,2),(3,0,11),(1,1,4),(1,1,5),(3,3,14),(1,2,3),(1,2,5),(3,4,17),(1,3,4),(2,19,5)]
def cert6xW : BT Decor := buildWiresBT 5 cert6xBase cert6xSteps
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
def cert6xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 192 0,4),some (subcubeFast 160 0,4),some (subcubeFast 80 0,4),some (subcubeFast 40 0,4),some (subcubeFast 20 0,4),some (subcubeFast 12 0,4)]
def cert6xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert6xSliceList
lemma cert6xSlice0 : Slice cert6xR cert6xG (subcubeFast 192 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert6xSlice1 : Slice cert6xR cert6xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert6xSlice2 : Slice cert6xR cert6xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert6xSlice3 : Slice cert6xR cert6xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert10xR) (qGoal := cert10xG) (by decide +kernel) cert10xBound
lemma cert6xSlice4 : Slice cert6xR cert6xG (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert6xSlice5 : Slice cert6xR cert6xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert5xR) (qGoal := cert5xG) (by decide +kernel) cert5xBound
lemma cert6xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert6xR cert6xG p.1 p.2) cert6xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert6xR cert6xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert6xSlice0) (forall_cons (fun _ h => by cases h; exact cert6xSlice1) (forall_cons (fun _ h => by cases h; exact cert6xSlice2) (forall_cons (fun _ h => by cases h; exact cert6xSlice3) (forall_cons (fun _ h => by cases h; exact cert6xSlice4) (forall_cons (fun _ h => by cases h; exact cert6xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert6xEmpty : BT (List (List Nat)) := BT.empty
lemma cert6xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert6xG (5 - 1) xs.toFinset) cert6xEmpty := trivial
def cert6xBlock5_0Specs : List PoolSpec := []
def cert6xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert6xW cert6xR cert6xSlices cert6xBlock5_0Specs
def cert6xBlock5_0 : List NodeSpec := [([20,0,1,2,3,4],[],[]),([18,0,1,2,3,5],[],[]),([15,0,1,2,4,5],[],[])]
lemma cert6xBlock5_0Ok : checkNodesBT cert6xW cert6xG cert6xMask cert6xBlock5_0Pools cert6xAutos cert6xEmpty 5 cert6xBlock5_0 = true := by decide +kernel
lemma cert6xBlock5_0Mem : ∀ ns ∈ cert6xBlock5_0, Impossible cert6xG 5 (nodeValsBT cert6xW ns).toFinset := checkNodesBT_mem (by decide) cert6xPairs cert6xWOk (buildPoolsBT_sound cert6xSlicesOk) cert6xAutosOk cert6xEmptyOk cert6xBlock5_0Ok
def cert6xBlock5_1Specs : List PoolSpec := []
def cert6xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert6xW cert6xR cert6xSlices cert6xBlock5_1Specs
def cert6xBlock5_1 : List NodeSpec := [([9,0,1,3,4,5],[],[]),([7,0,2,3,4,5],[],[]),([12,1,2,3,4,5],[],[])]
lemma cert6xBlock5_1Ok : checkNodesBT cert6xW cert6xG cert6xMask cert6xBlock5_1Pools cert6xAutos cert6xEmpty 5 cert6xBlock5_1 = true := by decide +kernel
lemma cert6xBlock5_1Mem : ∀ ns ∈ cert6xBlock5_1, Impossible cert6xG 5 (nodeValsBT cert6xW ns).toFinset := checkNodesBT_mem (by decide) cert6xPairs cert6xWOk (buildPoolsBT_sound cert6xSlicesOk) cert6xAutosOk cert6xEmptyOk cert6xBlock5_1Ok
def cert6xNodes5 : List NodeSpec := cert6xBlock5_0 ++ cert6xBlock5_1
def cert6xBucket5 : BT (List (List Nat)) := buildBucketsBT cert6xW cert6xNodes5
lemma cert6xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert6xG 5 xs.toFinset) cert6xBucket5 := buildBucketsBT_of_mem (forall_append cert6xBlock5_0Mem cert6xBlock5_1Mem)
def cert6xBlock6_0Specs : List PoolSpec := [(3,[]),(4,[])]
def cert6xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert6xW cert6xR cert6xSlices cert6xBlock6_0Specs
def cert6xBlock6_0 : List NodeSpec := [([0,1,2,11,3,4,5],[1],[0]),([0,1,2,3,6,4,5],[0],[0]),([0,1,2,3,16,4,5],[],[])]
lemma cert6xBlock6_0Ok : checkNodesBT cert6xW cert6xG cert6xMask cert6xBlock6_0Pools cert6xAutos cert6xBucket5 6 cert6xBlock6_0 = true := by decide +kernel
lemma cert6xBlock6_0Mem : ∀ ns ∈ cert6xBlock6_0, Impossible cert6xG 6 (nodeValsBT cert6xW ns).toFinset := checkNodesBT_mem (by decide) cert6xPairs cert6xWOk (buildPoolsBT_sound cert6xSlicesOk) cert6xAutosOk cert6xBucket5Ok cert6xBlock6_0Ok
def cert6xBlock6_1Specs : List PoolSpec := [(2,[]),(0,[])]
def cert6xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert6xW cert6xR cert6xSlices cert6xBlock6_1Specs
def cert6xBlock6_1 : List NodeSpec := [([0,1,2,3,4,8,5],[0],[0]),([0,1,2,3,4,13,5],[],[]),([0,1,2,3,4,19,5],[1],[0])]
lemma cert6xBlock6_1Ok : checkNodesBT cert6xW cert6xG cert6xMask cert6xBlock6_1Pools cert6xAutos cert6xBucket5 6 cert6xBlock6_1 = true := by decide +kernel
lemma cert6xBlock6_1Mem : ∀ ns ∈ cert6xBlock6_1, Impossible cert6xG 6 (nodeValsBT cert6xW ns).toFinset := checkNodesBT_mem (by decide) cert6xPairs cert6xWOk (buildPoolsBT_sound cert6xSlicesOk) cert6xAutosOk cert6xBucket5Ok cert6xBlock6_1Ok
def cert6xBlock6_2Specs : List PoolSpec := [(3,[]),(2,[])]
def cert6xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert6xW cert6xR cert6xSlices cert6xBlock6_2Specs
def cert6xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,10],[],[]),([0,1,2,3,4,5,14],[0],[0]),([0,1,2,3,4,5,17],[1],[0])]
lemma cert6xBlock6_2Ok : checkNodesBT cert6xW cert6xG cert6xMask cert6xBlock6_2Pools cert6xAutos cert6xBucket5 6 cert6xBlock6_2 = true := by decide +kernel
lemma cert6xBlock6_2Mem : ∀ ns ∈ cert6xBlock6_2, Impossible cert6xG 6 (nodeValsBT cert6xW ns).toFinset := checkNodesBT_mem (by decide) cert6xPairs cert6xWOk (buildPoolsBT_sound cert6xSlicesOk) cert6xAutosOk cert6xBucket5Ok cert6xBlock6_2Ok
def cert6xNodes6 : List NodeSpec := cert6xBlock6_0 ++ cert6xBlock6_1 ++ cert6xBlock6_2
def cert6xBucket6 : BT (List (List Nat)) := buildBucketsBT cert6xW cert6xNodes6
lemma cert6xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert6xG 6 xs.toFinset) cert6xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert6xBlock6_0Mem cert6xBlock6_1Mem) cert6xBlock6_2Mem)
def cert6xBlock7_0Specs : List PoolSpec := [(3,[]),(2,[]),(4,[]),(0,[]),(1,[]),(5,[])]
def cert6xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert6xW cert6xR cert6xSlices cert6xBlock7_0Specs
def cert6xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert6xBlock7_0Ok : checkNodesBT cert6xW cert6xG cert6xMask cert6xBlock7_0Pools cert6xAutos cert6xBucket6 7 cert6xBlock7_0 = true := by decide +kernel
lemma cert6xBlock7_0Mem : ∀ ns ∈ cert6xBlock7_0, Impossible cert6xG 7 (nodeValsBT cert6xW ns).toFinset := checkNodesBT_mem (by decide) cert6xPairs cert6xWOk (buildPoolsBT_sound cert6xSlicesOk) cert6xAutosOk cert6xBucket6Ok cert6xBlock7_0Ok
def cert6xNodes7 : List NodeSpec := cert6xBlock7_0
def cert6xBucket7 : BT (List (List Nat)) := buildBucketsBT cert6xW cert6xNodes7
lemma cert6xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert6xG 7 xs.toFinset) cert6xBucket7 := buildBucketsBT_of_mem cert6xBlock7_0Mem
lemma cert6xBound : Lower cert6xR cert6xG 8 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,8,40),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) cert6xBucket7Ok (by decide +kernel)
def cert11xR := varsOf 252
def cert11xG : Nat := 0xfffffffffffffffffffffffffff0f0f0ffffff00ffff0000ff00ff00ff000000
lemma cert11xBound : Lower cert11xR cert11xG 8 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,128,132)]) (by decide +kernel) cert0xBound
def cert13xR := varsOf 124
def cert13xG : Nat := 0xfffffff0fffff0f0fff0fff0fff0f0f0fffffff0fffff0f0fff0fff0fff0f0f0
lemma cert13xBound : Lower cert13xR cert13xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert1xBound
def cert14xR := varsOf 122
def cert14xG : Nat := 0xffffffccffffccccffccffccffccccccffffffccffffccccffccffccffcccccc
lemma cert14xBound : Lower cert14xR cert14xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert1xBound
def cert16xR : List Nat := varsOf 166
def cert16xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cert16xPos : List Nat := [6,6,38,38,132,132,162]
def cert16xNeg : List Nat := [2,4,34,36,4,128,34]
def cert16xMask : Nat := fullMask 7
def cert16xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert16xSteps : List (Nat × Nat × Nat) := []
def cert16xW : BT Decor := buildWiresBT 2 cert16xBase cert16xSteps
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
lemma cert16xBound : Lower cert16xR cert16xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,128,160),(VAR 7,4,132)]) (by decide +kernel) cert16xBucket3Ok (by decide +kernel)
def cert15xR := varsOf 174
def cert15xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0
lemma cert15xBound : Lower cert15xR cert15xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,32,40)]) (by decide +kernel) cert16xBound
def cert17xR := varsOf 174
def cert17xG : Nat := 0xfffffffffff0fff0fffffffffff0fff0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
lemma cert17xBound : Lower cert17xR cert17xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert16xBound
def cert19xR : List Nat := varsOf 198
def cert19xG : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cert19xPos : List Nat := [6,6,70,70,132,132,194]
def cert19xNeg : List Nat := [2,4,66,68,4,128,66]
def cert19xMask : Nat := fullMask 7
def cert19xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert19xSteps : List (Nat × Nat × Nat) := []
def cert19xW : BT Decor := buildWiresBT 2 cert19xBase cert19xSteps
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
lemma cert19xBound : Lower cert19xR cert19xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 6,128,192),(VAR 7,4,132)]) (by decide +kernel) cert19xBucket3Ok (by decide +kernel)
def cert18xR := varsOf 214
def cert18xG : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0
lemma cert18xBound : Lower cert18xR cert18xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,64,80)]) (by decide +kernel) cert19xBound
def cert20xR := varsOf 214
def cert20xG : Nat := 0xfffffffffffffffffffff0f0fffff0f0ffffc0c0ffffc0c0ffffc0c0ffffc0c0
lemma cert20xBound : Lower cert20xR cert20xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert19xBound
def cert21xR := varsOf 230
def cert21xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
lemma cert21xBound : Lower cert21xR cert21xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,128,192)]) (by decide +kernel) cert16xBound
def cert22xR := varsOf 230
def cert22xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffffffc0c0c0c0ffffffffc0c0c0c0
lemma cert22xBound : Lower cert22xR cert22xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert19xBound
def cert23xR := varsOf 230
def cert23xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffc0c0c0c0c0c0c0c0
lemma cert23xBound : Lower cert23xR cert23xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert16xBound
def cert25xR : List Nat := varsOf 172
def cert25xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0ff00ff0000000000ff00ff0000000000
def cert25xPos : List Nat := [40,40,44,44,132,140,160,160]
def cert25xNeg : List Nat := [8,32,12,36,4,12,32,128]
def cert25xMask : Nat := fullMask 8
def cert25xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert25xSteps : List (Nat × Nat × Nat) := []
def cert25xW : BT Decor := buildWiresBT 2 cert25xBase cert25xSteps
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
def cert25xSliceList : List (Option (Nat × Nat)) := []
def cert25xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert25xSliceList
lemma cert25xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert25xR cert25xG p.1 p.2) cert25xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert25xR cert25xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert25xEmpty : BT (List (List Nat)) := BT.empty
lemma cert25xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert25xG (3 - 1) xs.toFinset) cert25xEmpty := trivial
def cert25xBlock3_0Specs : List PoolSpec := []
def cert25xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert25xW cert25xR cert25xSlices cert25xBlock3_0Specs
def cert25xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert25xBlock3_0Ok : checkNodesBT cert25xW cert25xG cert25xMask cert25xBlock3_0Pools cert25xAutos cert25xEmpty 3 cert25xBlock3_0 = true := by decide +kernel
lemma cert25xBlock3_0Mem : ∀ ns ∈ cert25xBlock3_0, Impossible cert25xG 3 (nodeValsBT cert25xW ns).toFinset := checkNodesBT_mem (by decide) cert25xPairs cert25xWOk (buildPoolsBT_sound cert25xSlicesOk) cert25xAutosOk cert25xEmptyOk cert25xBlock3_0Ok
def cert25xNodes3 : List NodeSpec := cert25xBlock3_0
def cert25xBucket3 : BT (List (List Nat)) := buildBucketsBT cert25xW cert25xNodes3
lemma cert25xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert25xG 3 xs.toFinset) cert25xBucket3 := buildBucketsBT_of_mem cert25xBlock3_0Mem
lemma cert25xBound : Lower cert25xR cert25xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 3,32,40),(VAR 5,8,40),(VAR 7,4,132)]) (by decide +kernel) cert25xBucket3Ok (by decide +kernel)
def cert24xR : List Nat := varsOf 190
def cert24xG : Nat := 0xfffffffffff0f0f0fffffffffff0f0f0ffc0ffc0ffc0c0c0ffc0ffc0ffc0c0c0
def cert24xPos : List Nat := [6,6,14,14,22,22,24,24,26,26,28,28,38,38,40,40,42,44,132,132,140,148,152,152,160,162,176]
def cert24xNeg : List Nat := [2,4,10,12,18,20,8,16,10,18,12,20,34,36,8,32,10,12,4,128,12,20,136,144,128,34,144]
def cert24xMask : Nat := fullMask 27
def cert24xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x201333f,0x2011315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3e3c3f,0x362c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xd3cfcc,0x53454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4e00ff0,0x4a00ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x703f000,0x200b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x5c80000)]
def cert24xSteps : List (Nat × Nat × Nat) := []
def cert24xW : BT Decor := buildWiresBT 3 cert24xBase cert24xSteps
def cert24xAutoList : List (List (Nat × Nat)) := [[]]
def cert24xAutos : BT (List (Nat × Nat)) := btOfList 1 cert24xAutoList
lemma cert24xPairs : goodPairs cert24xG cert24xPos cert24xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert24xBaseOk : ∀ x ∈ cert24xBase, faithful cert24xPos cert24xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert24xWOk : btAll (fun x => faithful cert24xPos cert24xNeg x ∧ x.1 < 2^256) cert24xW := buildWiresBT_faithful cert24xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert24xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert24xG = cert24xG) cert24xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert24xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 18 0,4),some (subcubeFast 8 16,4),some (subcubeFast 4 2,4)]
def cert24xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert24xSliceList
lemma cert24xSlice0 : Slice cert24xR cert24xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert25xR) (qGoal := cert25xG) (by decide +kernel) cert25xBound
lemma cert24xSlice1 : Slice cert24xR cert24xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert24xSlice2 : Slice cert24xR cert24xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert24xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert24xR cert24xG p.1 p.2) cert24xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert24xR cert24xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert24xSlice0) (forall_cons (fun _ h => by cases h; exact cert24xSlice1) (forall_cons (fun _ h => by cases h; exact cert24xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert24xEmpty : BT (List (List Nat)) := BT.empty
lemma cert24xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert24xG (6 - 1) xs.toFinset) cert24xEmpty := trivial
def cert24xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert24xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert24xW cert24xR cert24xSlices cert24xBlock6_0Specs
def cert24xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert24xBlock6_0Ok : checkNodesBT cert24xW cert24xG cert24xMask cert24xBlock6_0Pools cert24xAutos cert24xEmpty 6 cert24xBlock6_0 = true := by decide +kernel
lemma cert24xBlock6_0Mem : ∀ ns ∈ cert24xBlock6_0, Impossible cert24xG 6 (nodeValsBT cert24xW ns).toFinset := checkNodesBT_mem (by decide) cert24xPairs cert24xWOk (buildPoolsBT_sound cert24xSlicesOk) cert24xAutosOk cert24xEmptyOk cert24xBlock6_0Ok
def cert24xNodes6 : List NodeSpec := cert24xBlock6_0
def cert24xBucket6 : BT (List (List Nat)) := buildBucketsBT cert24xW cert24xNodes6
lemma cert24xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert24xG 6 xs.toFinset) cert24xBucket6 := buildBucketsBT_of_mem cert24xBlock6_0Mem
lemma cert24xBound : Lower cert24xR cert24xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 7,4,132)]) (by decide +kernel) cert24xBucket6Ok (by decide +kernel)
def cert27xR : List Nat := varsOf 212
def cert27xG : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff00000000000000000000
def cert27xPos : List Nat := [80,80,84,84,132,148,192,192]
def cert27xNeg : List Nat := [16,64,20,68,4,20,64,128]
def cert27xMask : Nat := fullMask 8
def cert27xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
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
lemma cert27xBound : Lower cert27xR cert27xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 4,64,80),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert27xBucket3Ok (by decide +kernel)
def cert26xR : List Nat := varsOf 222
def cert26xG : Nat := 0xfffffffffffffffffff0f0f0fff0f0f0ffffc0c0ffffc0c0ffc0c0c0ffc0c0c0
def cert26xPos : List Nat := [6,6,14,14,22,22,24,24,26,26,28,28,70,70,80,80,82,84,132,132,140,148,152,152,194,200]
def cert26xNeg : List Nat := [2,4,10,12,18,20,8,16,10,18,12,20,66,68,16,64,18,20,4,128,12,20,136,144,66,136]
def cert26xMask : Nat := fullMask 26
def cert26xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x101333f,0x1011315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3e3c3f,0x362c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2d00fcc,0x250054c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xe3cff0,0xa34ab0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x303f000,0x100b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x2c80000)]
def cert26xSteps : List (Nat × Nat × Nat) := []
def cert26xW : BT Decor := buildWiresBT 3 cert26xBase cert26xSteps
def cert26xAutoList : List (List (Nat × Nat)) := [[]]
def cert26xAutos : BT (List (Nat × Nat)) := btOfList 1 cert26xAutoList
lemma cert26xPairs : goodPairs cert26xG cert26xPos cert26xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert26xBaseOk : ∀ x ∈ cert26xBase, faithful cert26xPos cert26xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert26xWOk : btAll (fun x => faithful cert26xPos cert26xNeg x ∧ x.1 < 2^256) cert26xW := buildWiresBT_faithful cert26xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert26xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert26xG = cert26xG) cert26xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert26xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 8,4),some (subcubeFast 10 0,4),some (subcubeFast 4 2,4)]
def cert26xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert26xSliceList
lemma cert26xSlice0 : Slice cert26xR cert26xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert19xR) (qGoal := cert19xG) (by decide +kernel) cert19xBound
lemma cert26xSlice1 : Slice cert26xR cert26xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert27xR) (qGoal := cert27xG) (by decide +kernel) cert27xBound
lemma cert26xSlice2 : Slice cert26xR cert26xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert26xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert26xR cert26xG p.1 p.2) cert26xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert26xR cert26xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert26xSlice0) (forall_cons (fun _ h => by cases h; exact cert26xSlice1) (forall_cons (fun _ h => by cases h; exact cert26xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert26xEmpty : BT (List (List Nat)) := BT.empty
lemma cert26xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert26xG (6 - 1) xs.toFinset) cert26xEmpty := trivial
def cert26xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert26xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert26xW cert26xR cert26xSlices cert26xBlock6_0Specs
def cert26xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert26xBlock6_0Ok : checkNodesBT cert26xW cert26xG cert26xMask cert26xBlock6_0Pools cert26xAutos cert26xEmpty 6 cert26xBlock6_0 = true := by decide +kernel
lemma cert26xBlock6_0Mem : ∀ ns ∈ cert26xBlock6_0, Impossible cert26xG 6 (nodeValsBT cert26xW ns).toFinset := checkNodesBT_mem (by decide) cert26xPairs cert26xWOk (buildPoolsBT_sound cert26xSlicesOk) cert26xAutosOk cert26xEmptyOk cert26xBlock6_0Ok
def cert26xNodes6 : List NodeSpec := cert26xBlock6_0
def cert26xBucket6 : BT (List (List Nat)) := buildBucketsBT cert26xW cert26xNodes6
lemma cert26xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert26xG 6 xs.toFinset) cert26xBucket6 := buildBucketsBT_of_mem cert26xBlock6_0Mem
lemma cert26xBound : Lower cert26xR cert26xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert26xBucket6Ok (by decide +kernel)
def cert28xR : List Nat := varsOf 238
def cert28xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0
def cert28xPos : List Nat := [6,6,14,14,38,38,40,40,42,42,44,44,70,70,104,104,132,132,140,160,162,192,192,194,194,200,200]
def cert28xNeg : List Nat := [2,4,10,12,34,36,8,32,10,34,12,36,66,68,72,96,4,128,12,128,34,64,128,66,130,72,136]
def cert28xMask : Nat := fullMask 27
def cert28xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x190333f,0x1901315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73c3f,0x52c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x604cfcc,0x604454c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x18cff0,0x108ab0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert28xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert28xW : BT Decor := buildWiresBT 3 cert28xBase cert28xSteps
def cert28xAutoList : List (List (Nat × Nat)) := [[]]
def cert28xAutos : BT (List (Nat × Nat)) := btOfList 1 cert28xAutoList
lemma cert28xPairs : goodPairs cert28xG cert28xPos cert28xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert28xBaseOk : ∀ x ∈ cert28xBase, faithful cert28xPos cert28xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert28xWOk : btAll (fun x => faithful cert28xPos cert28xNeg x ∧ x.1 < 2^256) cert28xW := buildWiresBT_faithful cert28xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert28xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert28xG = cert28xG) cert28xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert28xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 72 0,4),some (subcubeFast 32 8,4),some (subcubeFast 6 0,4),some (subcubeFast 4 2,4)]
def cert28xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert28xSliceList
lemma cert28xSlice0 : Slice cert28xR cert28xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert28xSlice1 : Slice cert28xR cert28xG (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert19xR) (qGoal := cert19xG) (by decide +kernel) cert19xBound
lemma cert28xSlice2 : Slice cert28xR cert28xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert28xSlice3 : Slice cert28xR cert28xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert28xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert28xR cert28xG p.1 p.2) cert28xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert28xR cert28xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert28xSlice0) (forall_cons (fun _ h => by cases h; exact cert28xSlice1) (forall_cons (fun _ h => by cases h; exact cert28xSlice2) (forall_cons (fun _ h => by cases h; exact cert28xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert28xEmpty : BT (List (List Nat)) := BT.empty
lemma cert28xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert28xG (5 - 1) xs.toFinset) cert28xEmpty := trivial
def cert28xBlock5_0Specs : List PoolSpec := []
def cert28xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert28xW cert28xR cert28xSlices cert28xBlock5_0Specs
def cert28xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert28xBlock5_0Ok : checkNodesBT cert28xW cert28xG cert28xMask cert28xBlock5_0Pools cert28xAutos cert28xEmpty 5 cert28xBlock5_0 = true := by decide +kernel
lemma cert28xBlock5_0Mem : ∀ ns ∈ cert28xBlock5_0, Impossible cert28xG 5 (nodeValsBT cert28xW ns).toFinset := checkNodesBT_mem (by decide) cert28xPairs cert28xWOk (buildPoolsBT_sound cert28xSlicesOk) cert28xAutosOk cert28xEmptyOk cert28xBlock5_0Ok
def cert28xNodes5 : List NodeSpec := cert28xBlock5_0
def cert28xBucket5 : BT (List (List Nat)) := buildBucketsBT cert28xW cert28xNodes5
lemma cert28xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert28xG 5 xs.toFinset) cert28xBucket5 := buildBucketsBT_of_mem cert28xBlock5_0Mem
def cert28xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert28xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert28xW cert28xR cert28xSlices cert28xBlock6_0Specs
def cert28xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert28xBlock6_0Ok : checkNodesBT cert28xW cert28xG cert28xMask cert28xBlock6_0Pools cert28xAutos cert28xBucket5 6 cert28xBlock6_0 = true := by decide +kernel
lemma cert28xBlock6_0Mem : ∀ ns ∈ cert28xBlock6_0, Impossible cert28xG 6 (nodeValsBT cert28xW ns).toFinset := checkNodesBT_mem (by decide) cert28xPairs cert28xWOk (buildPoolsBT_sound cert28xSlicesOk) cert28xAutosOk cert28xBucket5Ok cert28xBlock6_0Ok
def cert28xNodes6 : List NodeSpec := cert28xBlock6_0
def cert28xBucket6 : BT (List (List Nat)) := buildBucketsBT cert28xW cert28xNodes6
lemma cert28xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert28xG 6 xs.toFinset) cert28xBucket6 := buildBucketsBT_of_mem cert28xBlock6_0Mem
lemma cert28xBound : Lower cert28xR cert28xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,32,40),(VAR 5,8,40),(VAR 6,128,192),(VAR 7,4,132)]) (by decide +kernel) cert28xBucket6Ok (by decide +kernel)
def cert29xR : List Nat := varsOf 246
def cert29xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0
def cert29xPos : List Nat := [6,6,22,22,38,38,70,70,80,80,82,82,84,84,112,112,132,132,148,160,160,162,162,176,176,192,192]
def cert29xNeg : List Nat := [2,4,18,20,34,36,66,68,16,64,18,66,20,68,48,96,4,128,20,32,128,34,130,48,144,64,128]
def cert29xMask : Nat := fullMask 27
def cert29xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x600cff,0x600c55),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x730ff,0x530aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x184ff0c,0x184550c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1f8c030,0xa8c030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x600ffc0,0x200aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x5520000)]
def cert29xSteps : List (Nat × Nat × Nat) := [(3,3,5)]
def cert29xW : BT Decor := buildWiresBT 3 cert29xBase cert29xSteps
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
def cert29xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 80 0,4),some (subcubeFast 64 16,4),some (subcubeFast 48 0,4),some (subcubeFast 6 0,4),some (subcubeFast 4 2,4)]
def cert29xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert29xSliceList
lemma cert29xSlice0 : Slice cert29xR cert29xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert29xSlice1 : Slice cert29xR cert29xG (subcubeFast 64 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert29xSlice2 : Slice cert29xR cert29xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert19xR) (qGoal := cert19xG) (by decide +kernel) cert19xBound
lemma cert29xSlice3 : Slice cert29xR cert29xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert5xR) (qGoal := cert5xG) (by decide +kernel) cert5xBound
lemma cert29xSlice4 : Slice cert29xR cert29xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert5xR) (qGoal := cert5xG) (by decide +kernel) cert5xBound
lemma cert29xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert29xR cert29xG p.1 p.2) cert29xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert29xR cert29xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert29xSlice0) (forall_cons (fun _ h => by cases h; exact cert29xSlice1) (forall_cons (fun _ h => by cases h; exact cert29xSlice2) (forall_cons (fun _ h => by cases h; exact cert29xSlice3) (forall_cons (fun _ h => by cases h; exact cert29xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert29xEmpty : BT (List (List Nat)) := BT.empty
lemma cert29xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert29xG (5 - 1) xs.toFinset) cert29xEmpty := trivial
def cert29xBlock5_0Specs : List PoolSpec := []
def cert29xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert29xW cert29xR cert29xSlices cert29xBlock5_0Specs
def cert29xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert29xBlock5_0Ok : checkNodesBT cert29xW cert29xG cert29xMask cert29xBlock5_0Pools cert29xAutos cert29xEmpty 5 cert29xBlock5_0 = true := by decide +kernel
lemma cert29xBlock5_0Mem : ∀ ns ∈ cert29xBlock5_0, Impossible cert29xG 5 (nodeValsBT cert29xW ns).toFinset := checkNodesBT_mem (by decide) cert29xPairs cert29xWOk (buildPoolsBT_sound cert29xSlicesOk) cert29xAutosOk cert29xEmptyOk cert29xBlock5_0Ok
def cert29xNodes5 : List NodeSpec := cert29xBlock5_0
def cert29xBucket5 : BT (List (List Nat)) := buildBucketsBT cert29xW cert29xNodes5
lemma cert29xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert29xG 5 xs.toFinset) cert29xBucket5 := buildBucketsBT_of_mem cert29xBlock5_0Mem
def cert29xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert29xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert29xW cert29xR cert29xSlices cert29xBlock6_0Specs
def cert29xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert29xBlock6_0Ok : checkNodesBT cert29xW cert29xG cert29xMask cert29xBlock6_0Pools cert29xAutos cert29xBucket5 6 cert29xBlock6_0 = true := by decide +kernel
lemma cert29xBlock6_0Mem : ∀ ns ∈ cert29xBlock6_0, Impossible cert29xG 6 (nodeValsBT cert29xW ns).toFinset := checkNodesBT_mem (by decide) cert29xPairs cert29xWOk (buildPoolsBT_sound cert29xSlicesOk) cert29xAutosOk cert29xBucket5Ok cert29xBlock6_0Ok
def cert29xNodes6 : List NodeSpec := cert29xBlock6_0
def cert29xBucket6 : BT (List (List Nat)) := buildBucketsBT cert29xW cert29xNodes6
lemma cert29xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert29xG 6 xs.toFinset) cert29xBucket6 := buildBucketsBT_of_mem cert29xBlock6_0Mem
lemma cert29xBound : Lower cert29xR cert29xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,64,80),(VAR 5,128,160),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert29xBucket6Ok (by decide +kernel)
def cert12xR : List Nat := varsOf 254
def cert12xG : Nat := 0xfffffffffffffffffffffffffff0f0f0ffffffc0ffffc0c0ffc0ffc0ffc0c0c0
def cert12xPos : List Nat := [6,6,14,14,22,22,24,24,24,24,26,26,28,28,38,38,40,40,40,40,40,42,42,44,44,56,70,70,80,80,80,82,84,88,104,104,106,106,108,108,112,112,114,114,116,116,132,132,132,132,132,132,140,140,148,148,152,152,154,154,160,160,160,162,164,168,176,176,178,178,192,192,192,192,196,200,202,202,208,224]
def cert12xNeg : List Nat := [2,4,10,12,18,20,8,16,48,72,10,18,12,20,34,36,8,32,48,72,96,10,34,12,36,48,66,68,16,64,96,18,20,72,72,96,74,98,76,100,48,96,50,98,52,100,4,12,20,36,68,128,4,12,4,20,136,144,138,146,0,128,144,34,36,136,48,144,50,146,0,64,128,136,68,136,74,138,144,96]
def cert12xMask : Nat := fullMask 80
def cert12xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x30308c000c308c60cc3f,0x30308c000c3084604c15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x40100fff0c10d80f03f,0x40100f7f0c10980b02a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x38020f3000fe03ff3fcc,0x3a020520805600a9164c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x403c0fc03f03f2003ff0,0x403c4a811501920429b0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x803ff0003ffc03ffc000,0x801580023fa84356c100),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffc000003ffffc000000,0x948000042afe6c180200),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffc00000000000,0x6b2a6f08000000000000)]
def cert12xSteps : List (Nat × Nat × Nat) := [(1,2,3),(1,2,4),(1,2,5),(3,3,9),(3,5,6),(0,3,9),(2,9,6),(1,2,6),(3,4,14),(3,5,14),(3,2,6),(1,17,3),(1,17,5),(1,3,4),(3,2,20),(3,4,6),(0,2,20),(2,20,6),(1,3,5),(1,3,6),(3,4,26),(3,5,26),(3,3,6),(1,29,2),(1,29,4),(1,4,5),(1,4,6),(1,5,6),(1,32,6),(2,32,6),(3,5,33),(1,22,5),(3,4,34),(1,11,4)]
def cert12xW : BT Decor := buildWiresBT 6 cert12xBase cert12xSteps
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
def cert12xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,5),some (subcubeFast 128 4,5),some (subcubeFast 80 0,5),some (subcubeFast 64 16,5),some (subcubeFast 40 0,5),some (subcubeFast 32 8,5),some (subcubeFast 24 0,5),some (subcubeFast 16 8,5),some (subcubeFast 8 16,5),some (subcubeFast 6 0,7),some (subcubeFast 4 2,7),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7)]
def cert12xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert12xSliceList
lemma cert12xSlice0 : Slice cert12xR cert12xG (subcubeFast 128 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert13xR) (qGoal := cert13xG) (by decide +kernel) cert13xBound
lemma cert12xSlice1 : Slice cert12xR cert12xG (subcubeFast 128 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert12xSlice2 : Slice cert12xR cert12xG (subcubeFast 80 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert12xSlice3 : Slice cert12xR cert12xG (subcubeFast 64 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert12xSlice4 : Slice cert12xR cert12xG (subcubeFast 40 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert12xSlice5 : Slice cert12xR cert12xG (subcubeFast 32 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert20xR) (qGoal := cert20xG) (by decide +kernel) cert20xBound
lemma cert12xSlice6 : Slice cert12xR cert12xG (subcubeFast 24 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert21xR) (qGoal := cert21xG) (by decide +kernel) cert21xBound
lemma cert12xSlice7 : Slice cert12xR cert12xG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert22xR) (qGoal := cert22xG) (by decide +kernel) cert22xBound
lemma cert12xSlice8 : Slice cert12xR cert12xG (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert23xR) (qGoal := cert23xG) (by decide +kernel) cert23xBound
lemma cert12xSlice9 : Slice cert12xR cert12xG (subcubeFast 6 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert0xR) (qGoal := cert0xG) (by decide +kernel) cert0xBound
lemma cert12xSlice10 : Slice cert12xR cert12xG (subcubeFast 4 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert0xR) (qGoal := cert0xG) (by decide +kernel) cert0xBound
lemma cert12xSlice11 : Slice cert12xR cert12xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert24xR) (qGoal := cert24xG) (by decide +kernel) cert24xBound
lemma cert12xSlice12 : Slice cert12xR cert12xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert26xR) (qGoal := cert26xG) (by decide +kernel) cert26xBound
lemma cert12xSlice13 : Slice cert12xR cert12xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert28xR) (qGoal := cert28xG) (by decide +kernel) cert28xBound
lemma cert12xSlice14 : Slice cert12xR cert12xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert29xR) (qGoal := cert29xG) (by decide +kernel) cert29xBound
lemma cert12xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert12xR cert12xG p.1 p.2) cert12xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert12xR cert12xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert12xSlice0) (forall_cons (fun _ h => by cases h; exact cert12xSlice1) (forall_cons (fun _ h => by cases h; exact cert12xSlice2) (forall_cons (fun _ h => by cases h; exact cert12xSlice3) (forall_cons (fun _ h => by cases h; exact cert12xSlice4) (forall_cons (fun _ h => by cases h; exact cert12xSlice5) (forall_cons (fun _ h => by cases h; exact cert12xSlice6) (forall_cons (fun _ h => by cases h; exact cert12xSlice7) (forall_cons (fun _ h => by cases h; exact cert12xSlice8) (forall_cons (fun _ h => by cases h; exact cert12xSlice9) (forall_cons (fun _ h => by cases h; exact cert12xSlice10) (forall_cons (fun _ h => by cases h; exact cert12xSlice11) (forall_cons (fun _ h => by cases h; exact cert12xSlice12) (forall_cons (fun _ h => by cases h; exact cert12xSlice13) (forall_cons (fun _ h => by cases h; exact cert12xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert12xEmpty : BT (List (List Nat)) := BT.empty
lemma cert12xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert12xG (6 - 1) xs.toFinset) cert12xEmpty := trivial
def cert12xBlock6_0Specs : List PoolSpec := []
def cert12xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert12xW cert12xR cert12xSlices cert12xBlock6_0Specs
def cert12xBlock6_0 : List NodeSpec := [([11,0,1,2,12,4,6],[],[]),([22,0,1,23,3,5,6],[],[])]
lemma cert12xBlock6_0Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock6_0Pools cert12xAutos cert12xEmpty 6 cert12xBlock6_0 = true := by decide +kernel
lemma cert12xBlock6_0Mem : ∀ ns ∈ cert12xBlock6_0, Impossible cert12xG 6 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xEmptyOk cert12xBlock6_0Ok
def cert12xNodes6 : List NodeSpec := cert12xBlock6_0
def cert12xBucket6 : BT (List (List Nat)) := buildBucketsBT cert12xW cert12xNodes6
lemma cert12xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert12xG 6 xs.toFinset) cert12xBucket6 := buildBucketsBT_of_mem cert12xBlock6_0Mem
def cert12xBlock7_0Specs : List PoolSpec := [(6,[]),(4,[]),(10,[(1,4,5),(2,32,6)])]
def cert12xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert12xW cert12xR cert12xSlices cert12xBlock7_0Specs
def cert12xBlock7_0 : List NodeSpec := [([24,0,1,2,3,4,5,6],[0],[]),([13,0,1,2,3,4,5,6],[1],[]),([36,0,1,2,3,4,5,6],[2],[])]
lemma cert12xBlock7_0Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock7_0Pools cert12xAutos cert12xBucket6 7 cert12xBlock7_0 = true := by decide +kernel
lemma cert12xBlock7_0Mem : ∀ ns ∈ cert12xBlock7_0, Impossible cert12xG 7 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket6Ok cert12xBlock7_0Ok
def cert12xBlock7_1Specs : List PoolSpec := [(4,[]),(9,[(1,3,6),(3,5,26)]),(10,[(1,3,6),(3,5,26)])]
def cert12xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert12xW cert12xR cert12xSlices cert12xBlock7_1Specs
def cert12xBlock7_1 : List NodeSpec := [([11,0,1,2,3,4,9,6],[0],[0]),([16,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,4,6],[1,2],[])]
lemma cert12xBlock7_1Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock7_1Pools cert12xAutos cert12xBucket6 7 cert12xBlock7_1 = true := by decide +kernel
lemma cert12xBlock7_1Mem : ∀ ns ∈ cert12xBlock7_1, Impossible cert12xG 7 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket6Ok cert12xBlock7_1Ok
def cert12xBlock7_2Specs : List PoolSpec := [(6,[]),(9,[(1,2,6),(3,4,14)]),(10,[(1,2,6),(3,4,14)])]
def cert12xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert12xW cert12xR cert12xSlices cert12xBlock7_2Specs
def cert12xBlock7_2 : List NodeSpec := [([37,0,1,2,3,4,5,6],[],[]),([22,0,1,2,3,20,5,6],[0],[0]),([15,0,1,2,3,5,6],[1,2],[])]
lemma cert12xBlock7_2Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock7_2Pools cert12xAutos cert12xBucket6 7 cert12xBlock7_2 = true := by decide +kernel
lemma cert12xBlock7_2Mem : ∀ ns ∈ cert12xBlock7_2, Impossible cert12xG 7 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket6Ok cert12xBlock7_2Ok
def cert12xBlock7_3Specs : List PoolSpec := [(9,[(1,2,5),(3,3,9)]),(10,[(1,2,5),(3,3,9)])]
def cert12xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert12xW cert12xR cert12xSlices cert12xBlock7_3Specs
def cert12xBlock7_3 : List NodeSpec := [([27,0,1,2,3,4,5,6],[],[]),([39,0,1,2,3,4,5,6],[],[]),([10,0,1,2,4,5,6],[0,1],[])]
lemma cert12xBlock7_3Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock7_3Pools cert12xAutos cert12xBucket6 7 cert12xBlock7_3 = true := by decide +kernel
lemma cert12xBlock7_3Mem : ∀ ns ∈ cert12xBlock7_3, Impossible cert12xG 7 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket6Ok cert12xBlock7_3Ok
def cert12xBlock7_4Specs : List PoolSpec := [(9,[(1,3,4),(3,2,20)]),(10,[(1,3,4),(3,2,20)])]
def cert12xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert12xW cert12xR cert12xSlices cert12xBlock7_4Specs
def cert12xBlock7_4 : List NodeSpec := [([21,0,1,3,4,5,6],[0,1],[]),([0,1,2,3,4,40,5,6],[],[]),([0,1,2,3,4,31,5,6],[],[])]
lemma cert12xBlock7_4Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock7_4Pools cert12xAutos cert12xBucket6 7 cert12xBlock7_4 = true := by decide +kernel
lemma cert12xBlock7_4Mem : ∀ ns ∈ cert12xBlock7_4, Impossible cert12xG 7 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket6Ok cert12xBlock7_4Ok
def cert12xBlock7_5Specs : List PoolSpec := []
def cert12xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert12xW cert12xR cert12xSlices cert12xBlock7_5Specs
def cert12xBlock7_5 : List NodeSpec := [([0,1,2,3,4,5,38,6],[],[]),([0,1,2,3,4,5,19,6],[],[]),([0,1,2,3,4,5,6,35],[],[])]
lemma cert12xBlock7_5Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock7_5Pools cert12xAutos cert12xBucket6 7 cert12xBlock7_5 = true := by decide +kernel
lemma cert12xBlock7_5Mem : ∀ ns ∈ cert12xBlock7_5, Impossible cert12xG 7 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket6Ok cert12xBlock7_5Ok
def cert12xBlock7_6Specs : List PoolSpec := [(0,[]),(1,[])]
def cert12xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert12xW cert12xR cert12xSlices cert12xBlock7_6Specs
def cert12xBlock7_6 : List NodeSpec := [([0,1,2,3,4,32,6,34],[0],[]),([0,1,2,3,5,32,6,33],[0],[]),([0,1,2,18,4,5,6],[1],[])]
lemma cert12xBlock7_6Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock7_6Pools cert12xAutos cert12xBucket6 7 cert12xBlock7_6 = true := by decide +kernel
lemma cert12xBlock7_6Mem : ∀ ns ∈ cert12xBlock7_6, Impossible cert12xG 7 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket6Ok cert12xBlock7_6Ok
def cert12xBlock7_7Specs : List PoolSpec := [(1,[])]
def cert12xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert12xW cert12xR cert12xSlices cert12xBlock7_7Specs
def cert12xBlock7_7 : List NodeSpec := [([0,1,30,3,4,5,6],[0],[])]
lemma cert12xBlock7_7Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock7_7Pools cert12xAutos cert12xBucket6 7 cert12xBlock7_7 = true := by decide +kernel
lemma cert12xBlock7_7Mem : ∀ ns ∈ cert12xBlock7_7, Impossible cert12xG 7 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket6Ok cert12xBlock7_7Ok
def cert12xNodes7 : List NodeSpec := cert12xBlock7_0 ++ cert12xBlock7_1 ++ cert12xBlock7_2 ++ cert12xBlock7_3 ++ cert12xBlock7_4 ++ cert12xBlock7_5 ++ cert12xBlock7_6 ++ cert12xBlock7_7
def cert12xBucket7 : BT (List (List Nat)) := buildBucketsBT cert12xW cert12xNodes7
lemma cert12xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert12xG 7 xs.toFinset) cert12xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert12xBlock7_0Mem cert12xBlock7_1Mem) cert12xBlock7_2Mem) cert12xBlock7_3Mem) cert12xBlock7_4Mem) cert12xBlock7_5Mem) cert12xBlock7_6Mem) cert12xBlock7_7Mem)
def cert12xBlock8_0Specs : List PoolSpec := [(3,[]),(7,[]),(4,[]),(5,[]),(11,[]),(14,[]),(12,[]),(1,[]),(10,[]),(8,[]),(2,[]),(9,[(3,3,6)]),(9,[(3,4,6)]),(14,[(3,4,6)]),(9,[(3,5,6)]),(13,[(3,5,6)])]
def cert12xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert12xW cert12xR cert12xSlices cert12xBlock8_0Specs
def cert12xBlock8_0 : List NodeSpec := [([11,0,1,2,3,4,5,6],[0,1,2,4,7,8,14,15],[0]),([22,0,1,2,3,4,5,6],[3,6,7,8,9,10,12,13],[0]),([29,0,1,2,3,4,5,6],[0,2,5,7,8,9,11],[0])]
lemma cert12xBlock8_0Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock8_0Pools cert12xAutos cert12xBucket7 8 cert12xBlock8_0 = true := by decide +kernel
lemma cert12xBlock8_0Mem : ∀ ns ∈ cert12xBlock8_0, Impossible cert12xG 8 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket7Ok cert12xBlock8_0Ok
def cert12xBlock8_1Specs : List PoolSpec := [(3,[]),(6,[]),(9,[(1,2,3)]),(10,[(1,2,3)]),(7,[]),(4,[]),(9,[(1,2,4)]),(10,[(1,2,4)]),(5,[]),(13,[]),(1,[]),(9,[(3,2,6)]),(10,[])]
def cert12xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert12xW cert12xR cert12xSlices cert12xBlock8_1Specs
def cert12xBlock8_1 : List NodeSpec := [([17,0,1,2,3,4,5,6],[0,4,8,9,10,11,12],[0]),([0,1,2,3,7,4,5,6],[0,1,2,3],[]),([0,1,2,3,4,8,5,6],[4,5,6,7],[])]
lemma cert12xBlock8_1Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock8_1Pools cert12xAutos cert12xBucket7 8 cert12xBlock8_1 = true := by decide +kernel
lemma cert12xBlock8_1Mem : ∀ ns ∈ cert12xBlock8_1, Impossible cert12xG 8 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket7Ok cert12xBlock8_1Ok
def cert12xBlock8_2Specs : List PoolSpec := [(3,[]),(7,[]),(9,[(1,2,5)]),(5,[]),(11,[]),(0,[]),(13,[]),(14,[]),(10,[(1,2,5)]),(12,[]),(9,[(1,3,4)]),(8,[]),(10,[(1,3,4)]),(2,[]),(9,[(1,3,5)]),(10,[(1,3,5)])]
def cert12xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert12xW cert12xR cert12xSlices cert12xBlock8_2Specs
def cert12xBlock8_2 : List NodeSpec := [([0,1,2,3,4,20,5,6],[0,5,6,7,9,10,11,12],[0]),([0,1,2,3,4,5,9,6],[1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,5,25,6],[11,13,14,15],[])]
lemma cert12xBlock8_2Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock8_2Pools cert12xAutos cert12xBucket7 8 cert12xBlock8_2 = true := by decide +kernel
lemma cert12xBlock8_2Mem : ∀ ns ∈ cert12xBlock8_2, Impossible cert12xG 8 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket7Ok cert12xBlock8_2Ok
def cert12xBlock8_3Specs : List PoolSpec := [(3,[]),(6,[]),(7,[]),(4,[]),(5,[]),(11,[]),(0,[]),(13,[]),(14,[]),(9,[(1,2,6)]),(12,[]),(10,[(1,2,6)]),(8,[]),(9,[(1,3,6)]),(10,[(1,3,6)]),(9,[(1,4,5)]),(10,[(1,4,5)]),(13,[(1,4,5)]),(14,[(1,4,5)])]
def cert12xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert12xW cert12xR cert12xSlices cert12xBlock8_3Specs
def cert12xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,32,6],[0,1,4,5,6,10,15,16,17,18],[0]),([0,1,2,3,4,5,6,14],[0,2,4,8,9,10,11],[0]),([0,1,2,3,4,5,6,26],[0,3,5,7,12,13,14],[0])]
lemma cert12xBlock8_3Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock8_3Pools cert12xAutos cert12xBucket7 8 cert12xBlock8_3 = true := by decide +kernel
lemma cert12xBlock8_3Mem : ∀ ns ∈ cert12xBlock8_3, Impossible cert12xG 8 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket7Ok cert12xBlock8_3Ok
def cert12xBlock8_4Specs : List PoolSpec := [(3,[]),(7,[]),(4,[]),(5,[]),(11,[]),(0,[]),(12,[]),(8,[]),(2,[]),(9,[(1,4,6)]),(10,[(1,4,6)]),(9,[(1,5,6)]),(10,[(1,5,6)])]
def cert12xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert12xW cert12xR cert12xSlices cert12xBlock8_4Specs
def cert12xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,33],[3,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,34],[0,1,2,4,5,11,12],[0])]
lemma cert12xBlock8_4Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock8_4Pools cert12xAutos cert12xBucket7 8 cert12xBlock8_4 = true := by decide +kernel
lemma cert12xBlock8_4Mem : ∀ ns ∈ cert12xBlock8_4, Impossible cert12xG 8 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket7Ok cert12xBlock8_4Ok
def cert12xNodes8 : List NodeSpec := cert12xBlock8_0 ++ cert12xBlock8_1 ++ cert12xBlock8_2 ++ cert12xBlock8_3 ++ cert12xBlock8_4
def cert12xBucket8 : BT (List (List Nat)) := buildBucketsBT cert12xW cert12xNodes8
lemma cert12xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert12xG 8 xs.toFinset) cert12xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert12xBlock8_0Mem cert12xBlock8_1Mem) cert12xBlock8_2Mem) cert12xBlock8_3Mem) cert12xBlock8_4Mem)
def cert12xBlock9_0Specs : List PoolSpec := [(11,[]),(13,[]),(14,[]),(12,[]),(10,[]),(9,[])]
def cert12xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert12xW cert12xR cert12xSlices cert12xBlock9_0Specs
def cert12xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert12xBlock9_0Ok : checkNodesBT cert12xW cert12xG cert12xMask cert12xBlock9_0Pools cert12xAutos cert12xBucket8 9 cert12xBlock9_0 = true := by decide +kernel
lemma cert12xBlock9_0Mem : ∀ ns ∈ cert12xBlock9_0, Impossible cert12xG 9 (nodeValsBT cert12xW ns).toFinset := checkNodesBT_mem (by decide) cert12xPairs cert12xWOk (buildPoolsBT_sound cert12xSlicesOk) cert12xAutosOk cert12xBucket8Ok cert12xBlock9_0Ok
def cert12xNodes9 : List NodeSpec := cert12xBlock9_0
def cert12xBucket9 : BT (List (List Nat)) := buildBucketsBT cert12xW cert12xNodes9
lemma cert12xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert12xG 9 xs.toFinset) cert12xBucket9 := buildBucketsBT_of_mem cert12xBlock9_0Mem
lemma cert12xBound : Lower cert12xR cert12xG 10 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40),(VAR 6,16,80),(VAR 7,4,132)]) (by decide +kernel) cert12xBucket9Ok (by decide +kernel)
def cert30xR := varsOf 254
def cert30xG : Nat := 0xfffffffffffffffffffffffffff0f0f0ffffffccffffccccff00ff00ff000000
lemma cert30xBound : Lower cert30xR cert30xG 9 := lift_of (z := 6) (o := 0) (essPairs := [(VAR 1,64,66),(VAR 2,128,132)]) (by decide +kernel) cert0xBound
def cert33xR : List Nat := varsOf 120
def cert33xG : Nat := 0xffffffffff00ff00ff000000ff000000ffffffffff00ff00ff000000ff000000
def cert33xPos : List Nat := [24,24,56,56,72,72,112]
def cert33xNeg : List Nat := [8,16,40,48,8,64,48]
def cert33xMask : Nat := fullMask 7
def cert33xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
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
lemma cert33xBound : Lower cert33xR cert33xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,8,72)]) (by decide +kernel) cert33xBucket3Ok (by decide +kernel)
def cert34xR : List Nat := varsOf 184
def cert34xG : Nat := 0xffffffffffff0000ffffffffffff0000ff000000ff000000ff000000ff000000
def cert34xPos : List Nat := [24,24,56,56,144,144,168]
def cert34xNeg : List Nat := [8,16,40,48,16,128,40]
def cert34xMask : Nat := fullMask 7
def cert34xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4f,0x45),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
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
lemma cert34xBound : Lower cert34xR cert34xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,128,160),(VAR 7,16,144)]) (by decide +kernel) cert34xBucket3Ok (by decide +kernel)
def cert35xR : List Nat := varsOf 216
def cert35xG : Nat := 0xffffff00ffffff00ffff0000ffff0000ff00ff00ff00ff00ff000000ff000000
def cert35xPos : List Nat := [24,24,72,72,200,200,208]
def cert35xNeg : List Nat := [8,16,8,64,136,192,192]
def cert35xMask : Nat := fullMask 7
def cert35xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert35xSteps : List (Nat × Nat × Nat) := []
def cert35xW : BT Decor := buildWiresBT 2 cert35xBase cert35xSteps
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
def cert35xSliceList : List (Option (Nat × Nat)) := []
def cert35xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert35xSliceList
lemma cert35xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert35xR cert35xG p.1 p.2) cert35xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert35xR cert35xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert35xEmpty : BT (List (List Nat)) := BT.empty
lemma cert35xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert35xG (3 - 1) xs.toFinset) cert35xEmpty := trivial
def cert35xBlock3_0Specs : List PoolSpec := []
def cert35xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert35xW cert35xR cert35xSlices cert35xBlock3_0Specs
def cert35xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert35xBlock3_0Ok : checkNodesBT cert35xW cert35xG cert35xMask cert35xBlock3_0Pools cert35xAutos cert35xEmpty 3 cert35xBlock3_0 = true := by decide +kernel
lemma cert35xBlock3_0Mem : ∀ ns ∈ cert35xBlock3_0, Impossible cert35xG 3 (nodeValsBT cert35xW ns).toFinset := checkNodesBT_mem (by decide) cert35xPairs cert35xWOk (buildPoolsBT_sound cert35xSlicesOk) cert35xAutosOk cert35xEmptyOk cert35xBlock3_0Ok
def cert35xNodes3 : List NodeSpec := cert35xBlock3_0
def cert35xBucket3 : BT (List (List Nat)) := buildBucketsBT cert35xW cert35xNodes3
lemma cert35xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert35xG 3 xs.toFinset) cert35xBucket3 := buildBucketsBT_of_mem cert35xBlock3_0Mem
lemma cert35xBound : Lower cert35xR cert35xG 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert35xBucket3Ok (by decide +kernel)
def cert36xR : List Nat := varsOf 232
def cert36xG : Nat := 0xffffffffff00ff00ffffffff00000000ffffffffff00ff000000000000000000
def cert36xPos : List Nat := [72,72,96,96,160,168,168,200]
def cert36xNeg : List Nat := [8,64,32,64,32,40,136,136]
def cert36xMask : Nat := fullMask 8
def cert36xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xe3,0xe1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert36xSteps : List (Nat × Nat × Nat) := []
def cert36xW : BT Decor := buildWiresBT 2 cert36xBase cert36xSteps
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
def cert36xSliceList : List (Option (Nat × Nat)) := []
def cert36xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert36xSliceList
lemma cert36xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert36xR cert36xG p.1 p.2) cert36xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert36xR cert36xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert36xEmpty : BT (List (List Nat)) := BT.empty
lemma cert36xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert36xG (3 - 1) xs.toFinset) cert36xEmpty := trivial
def cert36xBlock3_0Specs : List PoolSpec := []
def cert36xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert36xW cert36xR cert36xSlices cert36xBlock3_0Specs
def cert36xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert36xBlock3_0Ok : checkNodesBT cert36xW cert36xG cert36xMask cert36xBlock3_0Pools cert36xAutos cert36xEmpty 3 cert36xBlock3_0 = true := by decide +kernel
lemma cert36xBlock3_0Mem : ∀ ns ∈ cert36xBlock3_0, Impossible cert36xG 3 (nodeValsBT cert36xW ns).toFinset := checkNodesBT_mem (by decide) cert36xPairs cert36xWOk (buildPoolsBT_sound cert36xSlicesOk) cert36xAutosOk cert36xEmptyOk cert36xBlock3_0Ok
def cert36xNodes3 : List NodeSpec := cert36xBlock3_0
def cert36xBucket3 : BT (List (List Nat)) := buildBucketsBT cert36xW cert36xNodes3
lemma cert36xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert36xG 3 xs.toFinset) cert36xBucket3 := buildBucketsBT_of_mem cert36xBlock3_0Mem
lemma cert36xBound : Lower cert36xR cert36xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,32,160)]) (by decide +kernel) cert36xBucket3Ok (by decide +kernel)
def cert37xR : List Nat := varsOf 240
def cert37xG : Nat := 0xffffffffffff0000ffffffffffff0000ffffffff000000000000000000000000
def cert37xPos : List Nat := [96,96,112,112,144,160,160,208]
def cert37xNeg : List Nat := [32,64,48,80,16,32,128,80]
def cert37xMask : Nat := fullMask 8
def cert37xBase : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x9c,0x9c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def cert37xSteps : List (Nat × Nat × Nat) := []
def cert37xW : BT Decor := buildWiresBT 2 cert37xBase cert37xSteps
def cert37xAutoList : List (List (Nat × Nat)) := [[]]
def cert37xAutos : BT (List (Nat × Nat)) := btOfList 1 cert37xAutoList
lemma cert37xPairs : goodPairs cert37xG cert37xPos cert37xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert37xBaseOk : ∀ x ∈ cert37xBase, faithful cert37xPos cert37xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert37xWOk : btAll (fun x => faithful cert37xPos cert37xNeg x ∧ x.1 < 2^256) cert37xW := buildWiresBT_faithful cert37xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert37xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert37xG = cert37xG) cert37xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert37xSliceList : List (Option (Nat × Nat)) := []
def cert37xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert37xSliceList
lemma cert37xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert37xR cert37xG p.1 p.2) cert37xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert37xR cert37xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert37xEmpty : BT (List (List Nat)) := BT.empty
lemma cert37xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert37xG (3 - 1) xs.toFinset) cert37xEmpty := trivial
def cert37xBlock3_0Specs : List PoolSpec := []
def cert37xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert37xW cert37xR cert37xSlices cert37xBlock3_0Specs
def cert37xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert37xBlock3_0Ok : checkNodesBT cert37xW cert37xG cert37xMask cert37xBlock3_0Pools cert37xAutos cert37xEmpty 3 cert37xBlock3_0 = true := by decide +kernel
lemma cert37xBlock3_0Mem : ∀ ns ∈ cert37xBlock3_0, Impossible cert37xG 3 (nodeValsBT cert37xW ns).toFinset := checkNodesBT_mem (by decide) cert37xPairs cert37xWOk (buildPoolsBT_sound cert37xSlicesOk) cert37xAutosOk cert37xEmptyOk cert37xBlock3_0Ok
def cert37xNodes3 : List NodeSpec := cert37xBlock3_0
def cert37xBucket3 : BT (List (List Nat)) := buildBucketsBT cert37xW cert37xNodes3
lemma cert37xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert37xG 3 xs.toFinset) cert37xBucket3 := buildBucketsBT_of_mem cert37xBlock3_0Mem
lemma cert37xBound : Lower cert37xR cert37xG 4 := lower_of_forestBT (essPairs := [(VAR 4,128,144),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,16,144)]) (by decide +kernel) cert37xBucket3Ok (by decide +kernel)
def cert32xR : List Nat := varsOf 248
def cert32xG : Nat := 0xffffffffffffff00ffffffffffff0000ffffffffff00ff00ff000000ff000000
def cert32xPos : List Nat := [24,24,24,24,24,24,56,56,72,72,72,72,72,88,96,96,96,112,112,144,144,144,160,160,160,168,168,200,200,208,208]
def cert32xNeg : List Nat := [8,16,40,48,80,136,40,48,8,40,64,80,136,80,32,48,64,48,80,16,48,128,32,40,128,40,136,136,192,80,192]
def cert32xMask : Nat := fullMask 31
def cert32xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1e003fff,0xe801365),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x603e20ff,0x201ea89a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c7c0c0,0x2d2c2cc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7807ff00,0x70052c10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff80000,0x5d201020)]
def cert32xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(3,1,9),(1,1,2),(2,11,4),(1,1,3),(3,0,13),(1,1,4),(1,2,3),(1,2,4),(1,3,4),(3,2,18)]
def cert32xW : BT Decor := buildWiresBT 5 cert32xBase cert32xSteps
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
def cert32xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4)]
def cert32xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert32xSliceList
lemma cert32xSlice0 : Slice cert32xR cert32xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert32xSlice1 : Slice cert32xR cert32xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert32xSlice2 : Slice cert32xR cert32xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert35xR) (qGoal := cert35xG) (by decide +kernel) cert35xBound
lemma cert32xSlice3 : Slice cert32xR cert32xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert36xR) (qGoal := cert36xG) (by decide +kernel) cert36xBound
lemma cert32xSlice4 : Slice cert32xR cert32xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert37xR) (qGoal := cert37xG) (by decide +kernel) cert37xBound
lemma cert32xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert32xR cert32xG p.1 p.2) cert32xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert32xR cert32xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert32xSlice0) (forall_cons (fun _ h => by cases h; exact cert32xSlice1) (forall_cons (fun _ h => by cases h; exact cert32xSlice2) (forall_cons (fun _ h => by cases h; exact cert32xSlice3) (forall_cons (fun _ h => by cases h; exact cert32xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert32xEmpty : BT (List (List Nat)) := BT.empty
lemma cert32xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG (4 - 1) xs.toFinset) cert32xEmpty := trivial
def cert32xBlock4_0Specs : List PoolSpec := []
def cert32xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert32xW cert32xR cert32xSlices cert32xBlock4_0Specs
def cert32xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([7,0,1,2,4],[],[]),([19,0,1,3,4],[],[])]
lemma cert32xBlock4_0Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock4_0Pools cert32xAutos cert32xEmpty 4 cert32xBlock4_0 = true := by decide +kernel
lemma cert32xBlock4_0Mem : ∀ ns ∈ cert32xBlock4_0, Impossible cert32xG 4 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xEmptyOk cert32xBlock4_0Ok
def cert32xBlock4_1Specs : List PoolSpec := []
def cert32xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert32xW cert32xR cert32xSlices cert32xBlock4_1Specs
def cert32xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([14,1,2,3,4],[],[])]
lemma cert32xBlock4_1Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock4_1Pools cert32xAutos cert32xEmpty 4 cert32xBlock4_1 = true := by decide +kernel
lemma cert32xBlock4_1Mem : ∀ ns ∈ cert32xBlock4_1, Impossible cert32xG 4 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xEmptyOk cert32xBlock4_1Ok
def cert32xNodes4 : List NodeSpec := cert32xBlock4_0 ++ cert32xBlock4_1
def cert32xBucket4 : BT (List (List Nat)) := buildBucketsBT cert32xW cert32xNodes4
lemma cert32xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG 4 xs.toFinset) cert32xBucket4 := buildBucketsBT_of_mem (forall_append cert32xBlock4_0Mem cert32xBlock4_1Mem)
def cert32xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert32xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert32xW cert32xR cert32xSlices cert32xBlock5_0Specs
def cert32xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0]),([0,1,2,11,3,4],[1],[0])]
lemma cert32xBlock5_0Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock5_0Pools cert32xAutos cert32xBucket4 5 cert32xBlock5_0 = true := by decide +kernel
lemma cert32xBlock5_0Mem : ∀ ns ∈ cert32xBlock5_0, Impossible cert32xG 5 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xBucket4Ok cert32xBlock5_0Ok
def cert32xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert32xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert32xW cert32xR cert32xSlices cert32xBlock5_1Specs
def cert32xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[0],[0]),([0,1,2,3,16,4],[],[])]
lemma cert32xBlock5_1Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock5_1Pools cert32xAutos cert32xBucket4 5 cert32xBlock5_1 = true := by decide +kernel
lemma cert32xBlock5_1Mem : ∀ ns ∈ cert32xBlock5_1, Impossible cert32xG 5 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xBucket4Ok cert32xBlock5_1Ok
def cert32xBlock5_2Specs : List PoolSpec := [(3,[])]
def cert32xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert32xW cert32xR cert32xSlices cert32xBlock5_2Specs
def cert32xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert32xBlock5_2Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock5_2Pools cert32xAutos cert32xBucket4 5 cert32xBlock5_2 = true := by decide +kernel
lemma cert32xBlock5_2Mem : ∀ ns ∈ cert32xBlock5_2, Impossible cert32xG 5 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xBucket4Ok cert32xBlock5_2Ok
def cert32xBlock5_3Specs : List PoolSpec := [(2,[])]
def cert32xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert32xW cert32xR cert32xSlices cert32xBlock5_3Specs
def cert32xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert32xBlock5_3Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock5_3Pools cert32xAutos cert32xBucket4 5 cert32xBlock5_3 = true := by decide +kernel
lemma cert32xBlock5_3Mem : ∀ ns ∈ cert32xBlock5_3, Impossible cert32xG 5 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xBucket4Ok cert32xBlock5_3Ok
def cert32xNodes5 : List NodeSpec := cert32xBlock5_0 ++ cert32xBlock5_1 ++ cert32xBlock5_2 ++ cert32xBlock5_3
def cert32xBucket5 : BT (List (List Nat)) := buildBucketsBT cert32xW cert32xNodes5
lemma cert32xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG 5 xs.toFinset) cert32xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert32xBlock5_0Mem cert32xBlock5_1Mem) cert32xBlock5_2Mem) cert32xBlock5_3Mem)
def cert32xBlock6_0Specs : List PoolSpec := [(1,[]),(3,[]),(0,[]),(4,[]),(2,[])]
def cert32xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert32xW cert32xR cert32xSlices cert32xBlock6_0Specs
def cert32xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert32xBlock6_0Ok : checkNodesBT cert32xW cert32xG cert32xMask cert32xBlock6_0Pools cert32xAutos cert32xBucket5 6 cert32xBlock6_0 = true := by decide +kernel
lemma cert32xBlock6_0Mem : ∀ ns ∈ cert32xBlock6_0, Impossible cert32xG 6 (nodeValsBT cert32xW ns).toFinset := checkNodesBT_mem (by decide) cert32xPairs cert32xWOk (buildPoolsBT_sound cert32xSlicesOk) cert32xAutosOk cert32xBucket5Ok cert32xBlock6_0Ok
def cert32xNodes6 : List NodeSpec := cert32xBlock6_0
def cert32xBucket6 : BT (List (List Nat)) := buildBucketsBT cert32xW cert32xNodes6
lemma cert32xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert32xG 6 xs.toFinset) cert32xBucket6 := buildBucketsBT_of_mem cert32xBlock6_0Mem
lemma cert32xBound : Lower cert32xR cert32xG 7 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert32xBucket6Ok (by decide +kernel)
def cert31xR := varsOf 254
def cert31xG : Nat := 0xfffffffffffffffcfffffffffffff0f0ffffffffffccffccff000000ff000000
lemma cert31xBound : Lower cert31xR cert31xG 9 := lift_of (z := 6) (o := 0) (essPairs := [(VAR 1,64,66),(VAR 2,128,132)]) (by decide +kernel) cert32xBound
def cert40xR : List Nat := varsOf 102
def cert40xG : Nat := 0xffffffffccccccccc0c0c0c0c0c0c0c0ffffffffccccccccc0c0c0c0c0c0c0c0
def cert40xPos : List Nat := [6,6,38,38,66,66,100]
def cert40xNeg : List Nat := [2,4,34,36,2,64,36]
def cert40xMask : Nat := fullMask 7
def cert40xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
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
lemma cert40xBound : Lower cert40xR cert40xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert40xBucket3Ok (by decide +kernel)
def cert41xR : List Nat := varsOf 198
def cert41xG : Nat := 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccc0c0c0c0c0c0c0c0
def cert41xPos : List Nat := [6,6,66,66,194,194,196]
def cert41xNeg : List Nat := [2,4,2,64,130,192,192]
def cert41xMask : Nat := fullMask 7
def cert41xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert41xSteps : List (Nat × Nat × Nat) := []
def cert41xW : BT Decor := buildWiresBT 2 cert41xBase cert41xSteps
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
def cert41xSliceList : List (Option (Nat × Nat)) := []
def cert41xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert41xSliceList
lemma cert41xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert41xR cert41xG p.1 p.2) cert41xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert41xR cert41xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert41xEmpty : BT (List (List Nat)) := BT.empty
lemma cert41xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert41xG (3 - 1) xs.toFinset) cert41xEmpty := trivial
def cert41xBlock3_0Specs : List PoolSpec := []
def cert41xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert41xW cert41xR cert41xSlices cert41xBlock3_0Specs
def cert41xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert41xBlock3_0Ok : checkNodesBT cert41xW cert41xG cert41xMask cert41xBlock3_0Pools cert41xAutos cert41xEmpty 3 cert41xBlock3_0 = true := by decide +kernel
lemma cert41xBlock3_0Mem : ∀ ns ∈ cert41xBlock3_0, Impossible cert41xG 3 (nodeValsBT cert41xW ns).toFinset := checkNodesBT_mem (by decide) cert41xPairs cert41xWOk (buildPoolsBT_sound cert41xSlicesOk) cert41xAutosOk cert41xEmptyOk cert41xBlock3_0Ok
def cert41xNodes3 : List NodeSpec := cert41xBlock3_0
def cert41xBucket3 : BT (List (List Nat)) := buildBucketsBT cert41xW cert41xNodes3
lemma cert41xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert41xG 3 xs.toFinset) cert41xBucket3 := buildBucketsBT_of_mem cert41xBlock3_0Mem
lemma cert41xBound : Lower cert41xR cert41xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert41xBucket3Ok (by decide +kernel)
def cert42xR : List Nat := varsOf 226
def cert42xG : Nat := 0xffffffffccccccccffffffff00000000ffffffffcccccccc0000000000000000
def cert42xPos : List Nat := [66,66,96,96,160,162,162,194]
def cert42xNeg : List Nat := [2,64,32,64,32,34,130,130]
def cert42xMask : Nat := fullMask 8
def cert42xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xe3,0xe1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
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
lemma cert42xBound : Lower cert42xR cert42xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,32,160)]) (by decide +kernel) cert42xBucket3Ok (by decide +kernel)
def cert43xR : List Nat := varsOf 228
def cert43xG : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffffff000000000000000000000000
def cert43xPos : List Nat := [96,96,100,100,132,160,160,196]
def cert43xNeg : List Nat := [32,64,36,68,4,32,128,68]
def cert43xMask : Nat := fullMask 8
def cert43xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c,0x9c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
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
lemma cert43xBound : Lower cert43xR cert43xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 5,64,96),(VAR 6,32,96),(VAR 7,4,132)]) (by decide +kernel) cert43xBucket3Ok (by decide +kernel)
def cert39xR : List Nat := varsOf 230
def cert39xG : Nat := 0xfffffffffcfcfcfcfffffffff0f0f0f0ffffffffccccccccc0c0c0c0c0c0c0c0
def cert39xPos : List Nat := [6,6,6,6,6,6,38,38,66,66,66,66,66,70,96,96,96,100,100,132,132,132,160,160,160,162,162,194,194,196,196]
def cert39xNeg : List Nat := [2,4,34,36,68,130,34,36,2,34,64,68,130,68,32,36,64,36,68,4,36,128,32,34,128,34,130,130,192,68,192]
def cert39xMask : Nat := fullMask 31
def cert39xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1e003fff,0xe801365),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x603e20ff,0x201ea89a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c7c0c0,0x2d2c2cc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7807ff00,0x70052c10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff80000,0x5d201020)]
def cert39xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(2,6,3),(1,0,3),(1,0,4),(3,1,9),(1,1,2),(2,11,4),(1,1,3),(3,0,13),(1,1,4),(1,2,3),(1,2,4),(1,3,4),(3,2,18)]
def cert39xW : BT Decor := buildWiresBT 5 cert39xBase cert39xSteps
def cert39xAutoList : List (List (Nat × Nat)) := [[]]
def cert39xAutos : BT (List (Nat × Nat)) := btOfList 1 cert39xAutoList
lemma cert39xPairs : goodPairs cert39xG cert39xPos cert39xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert39xBaseOk : ∀ x ∈ cert39xBase, faithful cert39xPos cert39xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert39xWOk : btAll (fun x => faithful cert39xPos cert39xNeg x ∧ x.1 < 2^256) cert39xW := buildWiresBT_faithful cert39xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert39xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert39xG = cert39xG) cert39xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert39xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 4 0,4),some (subcubeFast 2 0,4)]
def cert39xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert39xSliceList
lemma cert39xSlice0 : Slice cert39xR cert39xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert40xR) (qGoal := cert40xG) (by decide +kernel) cert40xBound
lemma cert39xSlice1 : Slice cert39xR cert39xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert39xSlice2 : Slice cert39xR cert39xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert41xR) (qGoal := cert41xG) (by decide +kernel) cert41xBound
lemma cert39xSlice3 : Slice cert39xR cert39xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert42xR) (qGoal := cert42xG) (by decide +kernel) cert42xBound
lemma cert39xSlice4 : Slice cert39xR cert39xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert43xR) (qGoal := cert43xG) (by decide +kernel) cert43xBound
lemma cert39xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert39xR cert39xG p.1 p.2) cert39xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert39xR cert39xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert39xSlice0) (forall_cons (fun _ h => by cases h; exact cert39xSlice1) (forall_cons (fun _ h => by cases h; exact cert39xSlice2) (forall_cons (fun _ h => by cases h; exact cert39xSlice3) (forall_cons (fun _ h => by cases h; exact cert39xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert39xEmpty : BT (List (List Nat)) := BT.empty
lemma cert39xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert39xG (4 - 1) xs.toFinset) cert39xEmpty := trivial
def cert39xBlock4_0Specs : List PoolSpec := []
def cert39xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert39xW cert39xR cert39xSlices cert39xBlock4_0Specs
def cert39xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([7,0,1,2,4],[],[]),([19,0,1,3,4],[],[])]
lemma cert39xBlock4_0Ok : checkNodesBT cert39xW cert39xG cert39xMask cert39xBlock4_0Pools cert39xAutos cert39xEmpty 4 cert39xBlock4_0 = true := by decide +kernel
lemma cert39xBlock4_0Mem : ∀ ns ∈ cert39xBlock4_0, Impossible cert39xG 4 (nodeValsBT cert39xW ns).toFinset := checkNodesBT_mem (by decide) cert39xPairs cert39xWOk (buildPoolsBT_sound cert39xSlicesOk) cert39xAutosOk cert39xEmptyOk cert39xBlock4_0Ok
def cert39xBlock4_1Specs : List PoolSpec := []
def cert39xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert39xW cert39xR cert39xSlices cert39xBlock4_1Specs
def cert39xBlock4_1 : List NodeSpec := [([10,0,2,3,4],[],[]),([14,1,2,3,4],[],[])]
lemma cert39xBlock4_1Ok : checkNodesBT cert39xW cert39xG cert39xMask cert39xBlock4_1Pools cert39xAutos cert39xEmpty 4 cert39xBlock4_1 = true := by decide +kernel
lemma cert39xBlock4_1Mem : ∀ ns ∈ cert39xBlock4_1, Impossible cert39xG 4 (nodeValsBT cert39xW ns).toFinset := checkNodesBT_mem (by decide) cert39xPairs cert39xWOk (buildPoolsBT_sound cert39xSlicesOk) cert39xAutosOk cert39xEmptyOk cert39xBlock4_1Ok
def cert39xNodes4 : List NodeSpec := cert39xBlock4_0 ++ cert39xBlock4_1
def cert39xBucket4 : BT (List (List Nat)) := buildBucketsBT cert39xW cert39xNodes4
lemma cert39xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert39xG 4 xs.toFinset) cert39xBucket4 := buildBucketsBT_of_mem (forall_append cert39xBlock4_0Mem cert39xBlock4_1Mem)
def cert39xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert39xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert39xW cert39xR cert39xSlices cert39xBlock5_0Specs
def cert39xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[0],[0]),([0,1,2,11,3,4],[1],[0])]
lemma cert39xBlock5_0Ok : checkNodesBT cert39xW cert39xG cert39xMask cert39xBlock5_0Pools cert39xAutos cert39xBucket4 5 cert39xBlock5_0 = true := by decide +kernel
lemma cert39xBlock5_0Mem : ∀ ns ∈ cert39xBlock5_0, Impossible cert39xG 5 (nodeValsBT cert39xW ns).toFinset := checkNodesBT_mem (by decide) cert39xPairs cert39xWOk (buildPoolsBT_sound cert39xSlicesOk) cert39xAutosOk cert39xBucket4Ok cert39xBlock5_0Ok
def cert39xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert39xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert39xW cert39xR cert39xSlices cert39xBlock5_1Specs
def cert39xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[0],[0]),([0,1,2,3,16,4],[],[])]
lemma cert39xBlock5_1Ok : checkNodesBT cert39xW cert39xG cert39xMask cert39xBlock5_1Pools cert39xAutos cert39xBucket4 5 cert39xBlock5_1 = true := by decide +kernel
lemma cert39xBlock5_1Mem : ∀ ns ∈ cert39xBlock5_1, Impossible cert39xG 5 (nodeValsBT cert39xW ns).toFinset := checkNodesBT_mem (by decide) cert39xPairs cert39xWOk (buildPoolsBT_sound cert39xSlicesOk) cert39xAutosOk cert39xBucket4Ok cert39xBlock5_1Ok
def cert39xBlock5_2Specs : List PoolSpec := [(3,[])]
def cert39xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert39xW cert39xR cert39xSlices cert39xBlock5_2Specs
def cert39xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,15],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert39xBlock5_2Ok : checkNodesBT cert39xW cert39xG cert39xMask cert39xBlock5_2Pools cert39xAutos cert39xBucket4 5 cert39xBlock5_2 = true := by decide +kernel
lemma cert39xBlock5_2Mem : ∀ ns ∈ cert39xBlock5_2, Impossible cert39xG 5 (nodeValsBT cert39xW ns).toFinset := checkNodesBT_mem (by decide) cert39xPairs cert39xWOk (buildPoolsBT_sound cert39xSlicesOk) cert39xAutosOk cert39xBucket4Ok cert39xBlock5_2Ok
def cert39xBlock5_3Specs : List PoolSpec := [(2,[])]
def cert39xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert39xW cert39xR cert39xSlices cert39xBlock5_3Specs
def cert39xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert39xBlock5_3Ok : checkNodesBT cert39xW cert39xG cert39xMask cert39xBlock5_3Pools cert39xAutos cert39xBucket4 5 cert39xBlock5_3 = true := by decide +kernel
lemma cert39xBlock5_3Mem : ∀ ns ∈ cert39xBlock5_3, Impossible cert39xG 5 (nodeValsBT cert39xW ns).toFinset := checkNodesBT_mem (by decide) cert39xPairs cert39xWOk (buildPoolsBT_sound cert39xSlicesOk) cert39xAutosOk cert39xBucket4Ok cert39xBlock5_3Ok
def cert39xNodes5 : List NodeSpec := cert39xBlock5_0 ++ cert39xBlock5_1 ++ cert39xBlock5_2 ++ cert39xBlock5_3
def cert39xBucket5 : BT (List (List Nat)) := buildBucketsBT cert39xW cert39xNodes5
lemma cert39xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert39xG 5 xs.toFinset) cert39xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert39xBlock5_0Mem cert39xBlock5_1Mem) cert39xBlock5_2Mem) cert39xBlock5_3Mem)
def cert39xBlock6_0Specs : List PoolSpec := [(1,[]),(3,[]),(0,[]),(4,[]),(2,[])]
def cert39xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert39xW cert39xR cert39xSlices cert39xBlock6_0Specs
def cert39xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert39xBlock6_0Ok : checkNodesBT cert39xW cert39xG cert39xMask cert39xBlock6_0Pools cert39xAutos cert39xBucket5 6 cert39xBlock6_0 = true := by decide +kernel
lemma cert39xBlock6_0Mem : ∀ ns ∈ cert39xBlock6_0, Impossible cert39xG 6 (nodeValsBT cert39xW ns).toFinset := checkNodesBT_mem (by decide) cert39xPairs cert39xWOk (buildPoolsBT_sound cert39xSlicesOk) cert39xAutosOk cert39xBucket5Ok cert39xBlock6_0Ok
def cert39xNodes6 : List NodeSpec := cert39xBlock6_0
def cert39xBucket6 : BT (List (List Nat)) := buildBucketsBT cert39xW cert39xNodes6
lemma cert39xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert39xG 6 xs.toFinset) cert39xBucket6 := buildBucketsBT_of_mem cert39xBlock6_0Mem
lemma cert39xBound : Lower cert39xR cert39xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,64,96),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert39xBucket6Ok (by decide +kernel)
def cert45xR : List Nat := varsOf 78
def cert45xG : Nat := 0xffccffccffccffccc0c0c0c0c0c0c0c0ffccffccffccffccc0c0c0c0c0c0c0c0
def cert45xPos : List Nat := [6,6,14,14,66,66,76]
def cert45xNeg : List Nat := [2,4,10,12,2,64,12]
def cert45xMask : Nat := fullMask 7
def cert45xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x4a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert45xSteps : List (Nat × Nat × Nat) := []
def cert45xW : BT Decor := buildWiresBT 2 cert45xBase cert45xSteps
def cert45xAutoList : List (List (Nat × Nat)) := [[]]
def cert45xAutos : BT (List (Nat × Nat)) := btOfList 1 cert45xAutoList
lemma cert45xPairs : goodPairs cert45xG cert45xPos cert45xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert45xBaseOk : ∀ x ∈ cert45xBase, faithful cert45xPos cert45xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert45xWOk : btAll (fun x => faithful cert45xPos cert45xNeg x ∧ x.1 < 2^256) cert45xW := buildWiresBT_faithful cert45xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert45xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert45xG = cert45xG) cert45xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert45xSliceList : List (Option (Nat × Nat)) := []
def cert45xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert45xSliceList
lemma cert45xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert45xR cert45xG p.1 p.2) cert45xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert45xR cert45xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert45xEmpty : BT (List (List Nat)) := BT.empty
lemma cert45xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert45xG (3 - 1) xs.toFinset) cert45xEmpty := trivial
def cert45xBlock3_0Specs : List PoolSpec := []
def cert45xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert45xW cert45xR cert45xSlices cert45xBlock3_0Specs
def cert45xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert45xBlock3_0Ok : checkNodesBT cert45xW cert45xG cert45xMask cert45xBlock3_0Pools cert45xAutos cert45xEmpty 3 cert45xBlock3_0 = true := by decide +kernel
lemma cert45xBlock3_0Mem : ∀ ns ∈ cert45xBlock3_0, Impossible cert45xG 3 (nodeValsBT cert45xW ns).toFinset := checkNodesBT_mem (by decide) cert45xPairs cert45xWOk (buildPoolsBT_sound cert45xSlicesOk) cert45xAutosOk cert45xEmptyOk cert45xBlock3_0Ok
def cert45xNodes3 : List NodeSpec := cert45xBlock3_0
def cert45xBucket3 : BT (List (List Nat)) := buildBucketsBT cert45xW cert45xNodes3
lemma cert45xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert45xG 3 xs.toFinset) cert45xBucket3 := buildBucketsBT_of_mem cert45xBlock3_0Mem
lemma cert45xBound : Lower cert45xR cert45xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,64,72),(VAR 6,2,66)]) (by decide +kernel) cert45xBucket3Ok (by decide +kernel)
def cert44xR : List Nat := varsOf 126
def cert44xG : Nat := 0xffffffffffccffccffc0c0c0ffc0c0c0ffffffffffccffccffc0c0c0ffc0c0c0
def cert44xPos : List Nat := [6,6,14,14,22,22,24,24,26,26,28,28,38,38,56,56,66,66,72,72,76,82,96,96,100,100,112,112]
def cert44xNeg : List Nat := [2,4,10,12,18,20,8,16,10,18,12,20,34,36,40,48,2,64,8,64,12,18,32,64,36,68,48,80]
def cert44xMask : Nat := fullMask 28
def cert44xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x23333f,0x211315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3103c3f,0x3102c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1ccfcc,0x14454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc20cff0,0xc208ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xfc0f000,0x540f000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xfff0000,0xa8a0000)]
def cert44xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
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
def cert44xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 48 0,4),some (subcubeFast 8 16,4),some (subcubeFast 6 0,4),some (subcubeFast 2 4,4)]
def cert44xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert44xSliceList
lemma cert44xSlice0 : Slice cert44xR cert44xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert45xR) (qGoal := cert45xG) (by decide +kernel) cert45xBound
lemma cert44xSlice1 : Slice cert44xR cert44xG (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert40xR) (qGoal := cert40xG) (by decide +kernel) cert40xBound
lemma cert44xSlice2 : Slice cert44xR cert44xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert44xSlice3 : Slice cert44xR cert44xG (subcubeFast 2 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert33xR) (qGoal := cert33xG) (by decide +kernel) cert33xBound
lemma cert44xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert44xR cert44xG p.1 p.2) cert44xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert44xR cert44xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert44xSlice0) (forall_cons (fun _ h => by cases h; exact cert44xSlice1) (forall_cons (fun _ h => by cases h; exact cert44xSlice2) (forall_cons (fun _ h => by cases h; exact cert44xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert44xEmpty : BT (List (List Nat)) := BT.empty
lemma cert44xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert44xG (5 - 1) xs.toFinset) cert44xEmpty := trivial
def cert44xBlock5_0Specs : List PoolSpec := []
def cert44xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert44xW cert44xR cert44xSlices cert44xBlock5_0Specs
def cert44xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert44xBlock5_0Ok : checkNodesBT cert44xW cert44xG cert44xMask cert44xBlock5_0Pools cert44xAutos cert44xEmpty 5 cert44xBlock5_0 = true := by decide +kernel
lemma cert44xBlock5_0Mem : ∀ ns ∈ cert44xBlock5_0, Impossible cert44xG 5 (nodeValsBT cert44xW ns).toFinset := checkNodesBT_mem (by decide) cert44xPairs cert44xWOk (buildPoolsBT_sound cert44xSlicesOk) cert44xAutosOk cert44xEmptyOk cert44xBlock5_0Ok
def cert44xNodes5 : List NodeSpec := cert44xBlock5_0
def cert44xBucket5 : BT (List (List Nat)) := buildBucketsBT cert44xW cert44xNodes5
lemma cert44xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert44xG 5 xs.toFinset) cert44xBucket5 := buildBucketsBT_of_mem cert44xBlock5_0Mem
def cert44xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert44xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert44xW cert44xR cert44xSlices cert44xBlock6_0Specs
def cert44xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert44xBlock6_0Ok : checkNodesBT cert44xW cert44xG cert44xMask cert44xBlock6_0Pools cert44xAutos cert44xBucket5 6 cert44xBlock6_0 = true := by decide +kernel
lemma cert44xBlock6_0Mem : ∀ ns ∈ cert44xBlock6_0, Impossible cert44xG 6 (nodeValsBT cert44xW ns).toFinset := checkNodesBT_mem (by decide) cert44xPairs cert44xWOk (buildPoolsBT_sound cert44xSlicesOk) cert44xAutosOk cert44xBucket5Ok cert44xBlock6_0Ok
def cert44xNodes6 : List NodeSpec := cert44xBlock6_0
def cert44xBucket6 : BT (List (List Nat)) := buildBucketsBT cert44xW cert44xNodes6
lemma cert44xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert44xG 6 xs.toFinset) cert44xBucket6 := buildBucketsBT_of_mem cert44xBlock6_0Mem
lemma cert44xBound : Lower cert44xR cert44xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert44xBucket6Ok (by decide +kernel)
def cert47xR : List Nat := varsOf 150
def cert47xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cert47xPos : List Nat := [6,6,22,22,132,132,146]
def cert47xNeg : List Nat := [2,4,18,20,4,128,18]
def cert47xMask : Nat := fullMask 7
def cert47xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert47xSteps : List (Nat × Nat × Nat) := []
def cert47xW : BT Decor := buildWiresBT 2 cert47xBase cert47xSteps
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
def cert47xSliceList : List (Option (Nat × Nat)) := []
def cert47xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert47xSliceList
lemma cert47xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert47xR cert47xG p.1 p.2) cert47xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert47xR cert47xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert47xEmpty : BT (List (List Nat)) := BT.empty
lemma cert47xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert47xG (3 - 1) xs.toFinset) cert47xEmpty := trivial
def cert47xBlock3_0Specs : List PoolSpec := []
def cert47xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert47xW cert47xR cert47xSlices cert47xBlock3_0Specs
def cert47xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert47xBlock3_0Ok : checkNodesBT cert47xW cert47xG cert47xMask cert47xBlock3_0Pools cert47xAutos cert47xEmpty 3 cert47xBlock3_0 = true := by decide +kernel
lemma cert47xBlock3_0Mem : ∀ ns ∈ cert47xBlock3_0, Impossible cert47xG 3 (nodeValsBT cert47xW ns).toFinset := checkNodesBT_mem (by decide) cert47xPairs cert47xWOk (buildPoolsBT_sound cert47xSlicesOk) cert47xAutosOk cert47xEmptyOk cert47xBlock3_0Ok
def cert47xNodes3 : List NodeSpec := cert47xBlock3_0
def cert47xBucket3 : BT (List (List Nat)) := buildBucketsBT cert47xW cert47xNodes3
lemma cert47xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert47xG 3 xs.toFinset) cert47xBucket3 := buildBucketsBT_of_mem cert47xBlock3_0Mem
lemma cert47xBound : Lower cert47xR cert47xG 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,128,144),(VAR 7,4,132)]) (by decide +kernel) cert47xBucket3Ok (by decide +kernel)
def cert46xR : List Nat := varsOf 190
def cert46xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def cert46xPos : List Nat := [6,6,14,14,22,22,24,24,26,26,28,28,38,38,56,56,132,132,140,144,146,160,160,162,162,168,168]
def cert46xNeg : List Nat := [2,4,10,12,18,20,8,16,10,18,12,20,34,36,40,48,4,128,12,128,18,32,128,34,130,40,136]
def cert46xMask : Nat := fullMask 27
def cert46xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x190333f,0x1901315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73c3f,0x52c2a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x604cfcc,0x604454c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x18cff0,0x108ab0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert46xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert46xW : BT Decor := buildWiresBT 3 cert46xBase cert46xSteps
def cert46xAutoList : List (List (Nat × Nat)) := [[]]
def cert46xAutos : BT (List (Nat × Nat)) := btOfList 1 cert46xAutoList
lemma cert46xPairs : goodPairs cert46xG cert46xPos cert46xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert46xBaseOk : ∀ x ∈ cert46xBase, faithful cert46xPos cert46xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert46xWOk : btAll (fun x => faithful cert46xPos cert46xNeg x ∧ x.1 < 2^256) cert46xW := buildWiresBT_faithful cert46xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert46xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert46xG = cert46xG) cert46xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert46xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 40 0,4),some (subcubeFast 16 8,4),some (subcubeFast 6 0,4),some (subcubeFast 4 2,4)]
def cert46xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert46xSliceList
lemma cert46xSlice0 : Slice cert46xR cert46xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert47xR) (qGoal := cert47xG) (by decide +kernel) cert47xBound
lemma cert46xSlice1 : Slice cert46xR cert46xG (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert46xSlice2 : Slice cert46xR cert46xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert46xSlice3 : Slice cert46xR cert46xG (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert34xR) (qGoal := cert34xG) (by decide +kernel) cert34xBound
lemma cert46xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert46xR cert46xG p.1 p.2) cert46xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert46xR cert46xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert46xSlice0) (forall_cons (fun _ h => by cases h; exact cert46xSlice1) (forall_cons (fun _ h => by cases h; exact cert46xSlice2) (forall_cons (fun _ h => by cases h; exact cert46xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert46xEmpty : BT (List (List Nat)) := BT.empty
lemma cert46xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert46xG (5 - 1) xs.toFinset) cert46xEmpty := trivial
def cert46xBlock5_0Specs : List PoolSpec := []
def cert46xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert46xW cert46xR cert46xSlices cert46xBlock5_0Specs
def cert46xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert46xBlock5_0Ok : checkNodesBT cert46xW cert46xG cert46xMask cert46xBlock5_0Pools cert46xAutos cert46xEmpty 5 cert46xBlock5_0 = true := by decide +kernel
lemma cert46xBlock5_0Mem : ∀ ns ∈ cert46xBlock5_0, Impossible cert46xG 5 (nodeValsBT cert46xW ns).toFinset := checkNodesBT_mem (by decide) cert46xPairs cert46xWOk (buildPoolsBT_sound cert46xSlicesOk) cert46xAutosOk cert46xEmptyOk cert46xBlock5_0Ok
def cert46xNodes5 : List NodeSpec := cert46xBlock5_0
def cert46xBucket5 : BT (List (List Nat)) := buildBucketsBT cert46xW cert46xNodes5
lemma cert46xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert46xG 5 xs.toFinset) cert46xBucket5 := buildBucketsBT_of_mem cert46xBlock5_0Mem
def cert46xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert46xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert46xW cert46xR cert46xSlices cert46xBlock6_0Specs
def cert46xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert46xBlock6_0Ok : checkNodesBT cert46xW cert46xG cert46xMask cert46xBlock6_0Pools cert46xAutos cert46xBucket5 6 cert46xBlock6_0 = true := by decide +kernel
lemma cert46xBlock6_0Mem : ∀ ns ∈ cert46xBlock6_0, Impossible cert46xG 6 (nodeValsBT cert46xW ns).toFinset := checkNodesBT_mem (by decide) cert46xPairs cert46xWOk (buildPoolsBT_sound cert46xSlicesOk) cert46xAutosOk cert46xBucket5Ok cert46xBlock6_0Ok
def cert46xNodes6 : List NodeSpec := cert46xBlock6_0
def cert46xBucket6 : BT (List (List Nat)) := buildBucketsBT cert46xW cert46xNodes6
lemma cert46xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert46xG 6 xs.toFinset) cert46xBucket6 := buildBucketsBT_of_mem cert46xBlock6_0Mem
lemma cert46xBound : Lower cert46xR cert46xG 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 5,128,160),(VAR 7,4,132)]) (by decide +kernel) cert46xBucket6Ok (by decide +kernel)
def cert49xR : List Nat := varsOf 90
def cert49xG : Nat := 0xffccffccffccffccff000000ff000000ffccffccffccffccff000000ff000000
def cert49xPos : List Nat := [24,24,26,26,66,72,72,82]
def cert49xNeg : List Nat := [8,16,10,18,2,8,64,18]
def cert49xMask : Nat := fullMask 8
def cert49xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x9c,0x9c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x40)]
def cert49xSteps : List (Nat × Nat × Nat) := []
def cert49xW : BT Decor := buildWiresBT 2 cert49xBase cert49xSteps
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
def cert49xSliceList : List (Option (Nat × Nat)) := []
def cert49xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert49xSliceList
lemma cert49xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert49xR cert49xG p.1 p.2) cert49xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert49xR cert49xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert49xEmpty : BT (List (List Nat)) := BT.empty
lemma cert49xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert49xG (3 - 1) xs.toFinset) cert49xEmpty := trivial
def cert49xBlock3_0Specs : List PoolSpec := []
def cert49xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert49xW cert49xR cert49xSlices cert49xBlock3_0Specs
def cert49xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert49xBlock3_0Ok : checkNodesBT cert49xW cert49xG cert49xMask cert49xBlock3_0Pools cert49xAutos cert49xEmpty 3 cert49xBlock3_0 = true := by decide +kernel
lemma cert49xBlock3_0Mem : ∀ ns ∈ cert49xBlock3_0, Impossible cert49xG 3 (nodeValsBT cert49xW ns).toFinset := checkNodesBT_mem (by decide) cert49xPairs cert49xWOk (buildPoolsBT_sound cert49xSlicesOk) cert49xAutosOk cert49xEmptyOk cert49xBlock3_0Ok
def cert49xNodes3 : List NodeSpec := cert49xBlock3_0
def cert49xBucket3 : BT (List (List Nat)) := buildBucketsBT cert49xW cert49xNodes3
lemma cert49xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert49xG 3 xs.toFinset) cert49xBucket3 := buildBucketsBT_of_mem cert49xBlock3_0Mem
lemma cert49xBound : Lower cert49xR cert49xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66)]) (by decide +kernel) cert49xBucket3Ok (by decide +kernel)
def cert50xR : List Nat := varsOf 156
def cert50xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0ff000000ff000000ff000000ff000000
def cert50xPos : List Nat := [24,24,28,28,132,140,144,144]
def cert50xNeg : List Nat := [8,16,12,20,4,12,16,128]
def cert50xMask : Nat := fullMask 8
def cert50xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert50xSteps : List (Nat × Nat × Nat) := []
def cert50xW : BT Decor := buildWiresBT 2 cert50xBase cert50xSteps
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
def cert50xSliceList : List (Option (Nat × Nat)) := []
def cert50xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert50xSliceList
lemma cert50xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert50xR cert50xG p.1 p.2) cert50xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert50xR cert50xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert50xEmpty : BT (List (List Nat)) := BT.empty
lemma cert50xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert50xG (3 - 1) xs.toFinset) cert50xEmpty := trivial
def cert50xBlock3_0Specs : List PoolSpec := []
def cert50xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert50xW cert50xR cert50xSlices cert50xBlock3_0Specs
def cert50xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert50xBlock3_0Ok : checkNodesBT cert50xW cert50xG cert50xMask cert50xBlock3_0Pools cert50xAutos cert50xEmpty 3 cert50xBlock3_0 = true := by decide +kernel
lemma cert50xBlock3_0Mem : ∀ ns ∈ cert50xBlock3_0, Impossible cert50xG 3 (nodeValsBT cert50xW ns).toFinset := checkNodesBT_mem (by decide) cert50xPairs cert50xWOk (buildPoolsBT_sound cert50xSlicesOk) cert50xAutosOk cert50xEmptyOk cert50xBlock3_0Ok
def cert50xNodes3 : List NodeSpec := cert50xBlock3_0
def cert50xBucket3 : BT (List (List Nat)) := buildBucketsBT cert50xW cert50xNodes3
lemma cert50xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert50xG 3 xs.toFinset) cert50xBucket3 := buildBucketsBT_of_mem cert50xBlock3_0Mem
lemma cert50xBound : Lower cert50xR cert50xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 3,16,24),(VAR 4,8,24),(VAR 7,4,132)]) (by decide +kernel) cert50xBucket3Ok (by decide +kernel)
def cert48xR : List Nat := varsOf 222
def cert48xG : Nat := 0xfffffffcfffffffcfffff0f0fffff0f0ffccffccffccffccffc0c0c0ffc0c0c0
def cert48xPos : List Nat := [6,6,6,6,6,6,14,14,22,22,24,24,26,26,28,28,66,66,66,66,72,72,72,76,82,132,132,132,140,144,144,146,194,194,196,196,200,208]
def cert48xNeg : List Nat := [2,4,10,12,18,20,10,12,18,20,8,16,10,18,12,20,2,18,64,130,8,12,64,12,18,4,12,128,12,18,128,18,130,192,68,192,192,192]
def cert48xMask : Nat := fullMask 38
def cert48xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3810f33ff,0x1a10b3155),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc1e80c3ff,0x416a0c2aa),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1010f0fcc0,0x14b054cc),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x20e100ff00,0xa102ab30),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3f01ff0000,0x3e00440000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffe000000,0x3b48080000)]
def cert48xSteps : List (Nat × Nat × Nat) := [(1,0,2),(2,6,4),(1,0,3),(1,0,5),(3,1,9),(1,1,2),(1,1,3),(2,12,5),(1,1,4),(3,0,14),(1,2,5),(3,3,16),(1,3,4),(3,2,18),(1,4,5)]
def cert48xW : BT Decor := buildWiresBT 5 cert48xBase cert48xSteps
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
def cert48xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 144 0,4),some (subcubeFast 132 0,4),some (subcubeFast 72 0,4),some (subcubeFast 66 0,4),some (subcubeFast 24 0,4),some (subcubeFast 6 0,4)]
def cert48xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert48xSliceList
lemma cert48xSlice0 : Slice cert48xR cert48xG (subcubeFast 144 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert45xR) (qGoal := cert45xG) (by decide +kernel) cert45xBound
lemma cert48xSlice1 : Slice cert48xR cert48xG (subcubeFast 132 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert49xR) (qGoal := cert49xG) (by decide +kernel) cert49xBound
lemma cert48xSlice2 : Slice cert48xR cert48xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert47xR) (qGoal := cert47xG) (by decide +kernel) cert47xBound
lemma cert48xSlice3 : Slice cert48xR cert48xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert50xR) (qGoal := cert50xG) (by decide +kernel) cert50xBound
lemma cert48xSlice4 : Slice cert48xR cert48xG (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert41xR) (qGoal := cert41xG) (by decide +kernel) cert41xBound
lemma cert48xSlice5 : Slice cert48xR cert48xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert35xR) (qGoal := cert35xG) (by decide +kernel) cert35xBound
lemma cert48xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert48xR cert48xG p.1 p.2) cert48xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert48xR cert48xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert48xSlice0) (forall_cons (fun _ h => by cases h; exact cert48xSlice1) (forall_cons (fun _ h => by cases h; exact cert48xSlice2) (forall_cons (fun _ h => by cases h; exact cert48xSlice3) (forall_cons (fun _ h => by cases h; exact cert48xSlice4) (forall_cons (fun _ h => by cases h; exact cert48xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert48xEmpty : BT (List (List Nat)) := BT.empty
lemma cert48xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG (5 - 1) xs.toFinset) cert48xEmpty := trivial
def cert48xBlock5_0Specs : List PoolSpec := []
def cert48xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert48xW cert48xR cert48xSlices cert48xBlock5_0Specs
def cert48xBlock5_0 : List NodeSpec := [([13,0,1,2,3,4],[],[]),([7,0,1,2,3,5],[],[]),([17,0,1,2,4,5],[],[])]
lemma cert48xBlock5_0Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock5_0Pools cert48xAutos cert48xEmpty 5 cert48xBlock5_0 = true := by decide +kernel
lemma cert48xBlock5_0Mem : ∀ ns ∈ cert48xBlock5_0, Impossible cert48xG 5 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xEmptyOk cert48xBlock5_0Ok
def cert48xBlock5_1Specs : List PoolSpec := []
def cert48xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert48xW cert48xR cert48xSlices cert48xBlock5_1Specs
def cert48xBlock5_1 : List NodeSpec := [([19,0,1,3,4,5],[],[]),([10,0,2,3,4,5],[],[]),([15,1,2,3,4,5],[],[])]
lemma cert48xBlock5_1Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock5_1Pools cert48xAutos cert48xEmpty 5 cert48xBlock5_1 = true := by decide +kernel
lemma cert48xBlock5_1Mem : ∀ ns ∈ cert48xBlock5_1, Impossible cert48xG 5 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xEmptyOk cert48xBlock5_1Ok
def cert48xNodes5 : List NodeSpec := cert48xBlock5_0 ++ cert48xBlock5_1
def cert48xBucket5 : BT (List (List Nat)) := buildBucketsBT cert48xW cert48xNodes5
lemma cert48xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG 5 xs.toFinset) cert48xBucket5 := buildBucketsBT_of_mem (forall_append cert48xBlock5_0Mem cert48xBlock5_1Mem)
def cert48xBlock6_0Specs : List PoolSpec := [(2,[])]
def cert48xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert48xW cert48xR cert48xSlices cert48xBlock6_0Specs
def cert48xBlock6_0 : List NodeSpec := [([0,1,2,6,3,4,5],[0],[0]),([0,1,2,11,3,4,5],[],[]),([0,1,2,3,8,4,5],[],[])]
lemma cert48xBlock6_0Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock6_0Pools cert48xAutos cert48xBucket5 6 cert48xBlock6_0 = true := by decide +kernel
lemma cert48xBlock6_0Mem : ∀ ns ∈ cert48xBlock6_0, Impossible cert48xG 6 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xBucket5Ok cert48xBlock6_0Ok
def cert48xBlock6_1Specs : List PoolSpec := [(2,[]),(1,[]),(3,[])]
def cert48xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert48xW cert48xR cert48xSlices cert48xBlock6_1Specs
def cert48xBlock6_1 : List NodeSpec := [([0,1,2,3,12,4,5],[1],[0]),([0,1,2,3,4,14,5],[2],[0]),([0,1,2,3,4,18,5],[0],[0])]
lemma cert48xBlock6_1Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock6_1Pools cert48xAutos cert48xBucket5 6 cert48xBlock6_1 = true := by decide +kernel
lemma cert48xBlock6_1Mem : ∀ ns ∈ cert48xBlock6_1, Impossible cert48xG 6 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xBucket5Ok cert48xBlock6_1Ok
def cert48xBlock6_2Specs : List PoolSpec := [(1,[]),(0,[])]
def cert48xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert48xW cert48xR cert48xSlices cert48xBlock6_2Specs
def cert48xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,16],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma cert48xBlock6_2Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock6_2Pools cert48xAutos cert48xBucket5 6 cert48xBlock6_2 = true := by decide +kernel
lemma cert48xBlock6_2Mem : ∀ ns ∈ cert48xBlock6_2, Impossible cert48xG 6 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xBucket5Ok cert48xBlock6_2Ok
def cert48xNodes6 : List NodeSpec := cert48xBlock6_0 ++ cert48xBlock6_1 ++ cert48xBlock6_2
def cert48xBucket6 : BT (List (List Nat)) := buildBucketsBT cert48xW cert48xNodes6
lemma cert48xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG 6 xs.toFinset) cert48xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert48xBlock6_0Mem cert48xBlock6_1Mem) cert48xBlock6_2Mem)
def cert48xBlock7_0Specs : List PoolSpec := [(2,[]),(1,[]),(3,[]),(0,[]),(5,[]),(4,[])]
def cert48xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert48xW cert48xR cert48xSlices cert48xBlock7_0Specs
def cert48xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert48xBlock7_0Ok : checkNodesBT cert48xW cert48xG cert48xMask cert48xBlock7_0Pools cert48xAutos cert48xBucket6 7 cert48xBlock7_0 = true := by decide +kernel
lemma cert48xBlock7_0Mem : ∀ ns ∈ cert48xBlock7_0, Impossible cert48xG 7 (nodeValsBT cert48xW ns).toFinset := checkNodesBT_mem (by decide) cert48xPairs cert48xWOk (buildPoolsBT_sound cert48xSlicesOk) cert48xAutosOk cert48xBucket6Ok cert48xBlock7_0Ok
def cert48xNodes7 : List NodeSpec := cert48xBlock7_0
def cert48xBucket7 : BT (List (List Nat)) := buildBucketsBT cert48xW cert48xNodes7
lemma cert48xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert48xG 7 xs.toFinset) cert48xBucket7 := buildBucketsBT_of_mem cert48xBlock7_0Mem
lemma cert48xBound : Lower cert48xR cert48xG 8 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,16,24),(VAR 4,8,24),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert48xBucket7Ok (by decide +kernel)
def cert51xR := varsOf 252
def cert51xG : Nat := 0xfffffffffffffffffffffffffffff0f0fffffffffffffffffff0f0f0fff0f0f0
lemma cert51xBound : Lower cert51xR cert51xG 6 := lift_of (z := 68) (o := 0) (essPairs := [(VAR 2,0,4),(VAR 6,0,64)]) (by decide +kernel) cert34xBound
def cert52xR := varsOf 250
def cert52xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffccffccffccccccffcccccc
lemma cert52xBound : Lower cert52xR cert52xG 6 := lift_of (z := 130) (o := 0) (essPairs := [(VAR 1,0,2),(VAR 7,0,128)]) (by decide +kernel) cert33xBound
def cert53xR := varsOf 246
def cert53xG : Nat := 0xfffffffffffffffffffffffffffff0f0ffffffffffffffffffffc0c0ffffc0c0
lemma cert53xBound : Lower cert53xR cert53xG 6 := lift_of (z := 80) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 6,0,64)]) (by decide +kernel) cert16xBound
def cert54xR := varsOf 238
def cert54xG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffccffccffc0ffc0ffc0ffc0
lemma cert54xBound : Lower cert54xR cert54xG 6 := lift_of (z := 136) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 7,0,128)]) (by decide +kernel) cert40xBound
def cert38xR : List Nat := varsOf 254
def cert38xG : Nat := 0xfffffffffffffffcfffffffffffff0f0ffffffffffccffccffc0c0c0ffc0c0c0
lemma cert38xBound : Lower cert38xR cert38xG 11 := carry_of (swaps := []) (roots2 := SevenTheta.cert0xR) (T2 := SevenTheta.cert0xG) (by decide +kernel) SevenTheta.cert0xBound
def cert55xR := varsOf 254
def cert55xG : Nat := 0xfffffffffffffffffffffffffcfcfcccffffff00fffff000fff0ff00f0f0f000
lemma cert55xBound : Lower cert55xR cert55xG 9 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,128,130)]) (by decide +kernel) cert6xBound
def cert56xR := varsOf 254
def cert56xG : Nat := 0xfffffffffffffffffffffffffffcfcfcffffff00ffff0000ff00ff00ff000000
lemma cert56xBound : Lower cert56xR cert56xG 9 := lift_of (z := 6) (o := 0) (essPairs := [(VAR 1,128,130),(VAR 2,128,132)]) (by decide +kernel) cert0xBound
end FrontierSmall
