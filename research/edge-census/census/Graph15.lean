import Graph14
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert159xR : List Nat := varsOf 77
def cert159xG : Nat := 0xfaf0faf0faf0faf0aaa0aaa0aaa0aaa0faf0faf0faf0faf0aaa0aaa0aaa0aaa0
def cert159xPos : List Nat := [5,5,9,9,73,73,76]
def cert159xNeg : List Nat := [1,4,1,8,65,72,72]
def cert159xMask : Nat := fullMask 7
def cert159xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x43,0x2),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7c,0x68),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert159xSteps : List (Nat × Nat × Nat) := []
def cert159xW : BT Decor := buildWiresBT 2 cert159xBase cert159xSteps
def cert159xAutoList : List (List (Nat × Nat)) := [[]]
def cert159xAutos : BT (List (Nat × Nat)) := btOfList 1 cert159xAutoList
lemma cert159xPairs : goodPairs cert159xG cert159xPos cert159xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert159xBaseOk : ∀ x ∈ cert159xBase, faithful cert159xPos cert159xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert159xWOk : btAll (fun x => faithful cert159xPos cert159xNeg x ∧ x.1 < 2^256) cert159xW := buildWiresBT_faithful cert159xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert159xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert159xG = cert159xG) cert159xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert159xSliceList : List (Option (Nat × Nat)) := []
def cert159xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert159xSliceList
lemma cert159xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert159xR cert159xG p.1 p.2) cert159xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert159xR cert159xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert159xEmpty : BT (List (List Nat)) := BT.empty
lemma cert159xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert159xG (3 - 1) xs.toFinset) cert159xEmpty := trivial
def cert159xBlock3_0Specs : List PoolSpec := []
def cert159xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert159xW cert159xR cert159xSlices cert159xBlock3_0Specs
def cert159xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert159xBlock3_0Ok : checkNodesBT cert159xW cert159xG cert159xMask cert159xBlock3_0Pools cert159xAutos cert159xEmpty 3 cert159xBlock3_0 = true := by decide +kernel
lemma cert159xBlock3_0Mem : ∀ ns ∈ cert159xBlock3_0, Impossible cert159xG 3 (nodeValsBT cert159xW ns).toFinset := checkNodesBT_mem (by decide) cert159xPairs cert159xWOk (buildPoolsBT_sound cert159xSlicesOk) cert159xAutosOk cert159xEmptyOk cert159xBlock3_0Ok
def cert159xNodes3 : List NodeSpec := cert159xBlock3_0
def cert159xBucket3 : BT (List (List Nat)) := buildBucketsBT cert159xW cert159xNodes3
lemma cert159xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert159xG 3 xs.toFinset) cert159xBucket3 := buildBucketsBT_of_mem cert159xBlock3_0Mem
lemma cert159xBound : Lower cert159xR cert159xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 6,4,68)]) (by decide +kernel) cert159xBucket3Ok (by decide +kernel)
def cert160xR : List Nat := varsOf 141
def cert160xG : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def cert160xPos : List Nat := [5,5,9,9,133,133,140]
def cert160xNeg : List Nat := [1,4,1,8,129,132,132]
def cert160xMask : Nat := fullMask 7
def cert160xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73,0x62),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert160xSteps : List (Nat × Nat × Nat) := []
def cert160xW : BT Decor := buildWiresBT 2 cert160xBase cert160xSteps
def cert160xAutoList : List (List (Nat × Nat)) := [[]]
def cert160xAutos : BT (List (Nat × Nat)) := btOfList 1 cert160xAutoList
lemma cert160xPairs : goodPairs cert160xG cert160xPos cert160xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert160xBaseOk : ∀ x ∈ cert160xBase, faithful cert160xPos cert160xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert160xWOk : btAll (fun x => faithful cert160xPos cert160xNeg x ∧ x.1 < 2^256) cert160xW := buildWiresBT_faithful cert160xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert160xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert160xG = cert160xG) cert160xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert160xSliceList : List (Option (Nat × Nat)) := []
def cert160xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert160xSliceList
lemma cert160xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert160xR cert160xG p.1 p.2) cert160xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert160xR cert160xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert160xEmpty : BT (List (List Nat)) := BT.empty
lemma cert160xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert160xG (3 - 1) xs.toFinset) cert160xEmpty := trivial
def cert160xBlock3_0Specs : List PoolSpec := []
def cert160xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert160xW cert160xR cert160xSlices cert160xBlock3_0Specs
def cert160xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert160xBlock3_0Ok : checkNodesBT cert160xW cert160xG cert160xMask cert160xBlock3_0Pools cert160xAutos cert160xEmpty 3 cert160xBlock3_0 = true := by decide +kernel
lemma cert160xBlock3_0Mem : ∀ ns ∈ cert160xBlock3_0, Impossible cert160xG 3 (nodeValsBT cert160xW ns).toFinset := checkNodesBT_mem (by decide) cert160xPairs cert160xWOk (buildPoolsBT_sound cert160xSlicesOk) cert160xAutosOk cert160xEmptyOk cert160xBlock3_0Ok
def cert160xNodes3 : List NodeSpec := cert160xBlock3_0
def cert160xBucket3 : BT (List (List Nat)) := buildBucketsBT cert160xW cert160xNodes3
lemma cert160xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert160xG 3 xs.toFinset) cert160xBucket3 := buildBucketsBT_of_mem cert160xBlock3_0Mem
lemma cert160xBound : Lower cert160xR cert160xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 7,8,136)]) (by decide +kernel) cert160xBucket3Ok (by decide +kernel)
def cert161xR : List Nat := varsOf 197
def cert161xG : Nat := 0xffffffffffffffffa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
def cert161xPos : List Nat := [5,5,68,68,133,133,193]
def cert161xNeg : List Nat := [1,4,4,64,129,132,129]
def cert161xMask : Nat := fullMask 7
def cert161xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x73,0x51),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x26),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert161xSteps : List (Nat × Nat × Nat) := []
def cert161xW : BT Decor := buildWiresBT 2 cert161xBase cert161xSteps
def cert161xAutoList : List (List (Nat × Nat)) := [[]]
def cert161xAutos : BT (List (Nat × Nat)) := btOfList 1 cert161xAutoList
lemma cert161xPairs : goodPairs cert161xG cert161xPos cert161xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert161xBaseOk : ∀ x ∈ cert161xBase, faithful cert161xPos cert161xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert161xWOk : btAll (fun x => faithful cert161xPos cert161xNeg x ∧ x.1 < 2^256) cert161xW := buildWiresBT_faithful cert161xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert161xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert161xG = cert161xG) cert161xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert161xSliceList : List (Option (Nat × Nat)) := []
def cert161xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert161xSliceList
lemma cert161xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert161xR cert161xG p.1 p.2) cert161xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert161xR cert161xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert161xEmpty : BT (List (List Nat)) := BT.empty
lemma cert161xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert161xG (3 - 1) xs.toFinset) cert161xEmpty := trivial
def cert161xBlock3_0Specs : List PoolSpec := []
def cert161xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert161xW cert161xR cert161xSlices cert161xBlock3_0Specs
def cert161xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert161xBlock3_0Ok : checkNodesBT cert161xW cert161xG cert161xMask cert161xBlock3_0Pools cert161xAutos cert161xEmpty 3 cert161xBlock3_0 = true := by decide +kernel
lemma cert161xBlock3_0Mem : ∀ ns ∈ cert161xBlock3_0, Impossible cert161xG 3 (nodeValsBT cert161xW ns).toFinset := checkNodesBT_mem (by decide) cert161xPairs cert161xWOk (buildPoolsBT_sound cert161xSlicesOk) cert161xAutosOk cert161xEmptyOk cert161xBlock3_0Ok
def cert161xNodes3 : List NodeSpec := cert161xBlock3_0
def cert161xBucket3 : BT (List (List Nat)) := buildBucketsBT cert161xW cert161xNodes3
lemma cert161xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert161xG 3 xs.toFinset) cert161xBucket3 := buildBucketsBT_of_mem cert161xBlock3_0Mem
lemma cert161xBound : Lower cert161xR cert161xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 6,4,68),(VAR 7,64,192)]) (by decide +kernel) cert161xBucket3Ok (by decide +kernel)
def cert162xR : List Nat := varsOf 201
def cert162xG : Nat := 0xffffffffffffffffff00ff00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa00
def cert162xPos : List Nat := [9,9,73,73,136,136,193]
def cert162xNeg : List Nat := [1,8,65,72,8,128,65]
def cert162xMask : Nat := fullMask 7
def cert162xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert162xSteps : List (Nat × Nat × Nat) := []
def cert162xW : BT Decor := buildWiresBT 2 cert162xBase cert162xSteps
def cert162xAutoList : List (List (Nat × Nat)) := [[]]
def cert162xAutos : BT (List (Nat × Nat)) := btOfList 1 cert162xAutoList
lemma cert162xPairs : goodPairs cert162xG cert162xPos cert162xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert162xBaseOk : ∀ x ∈ cert162xBase, faithful cert162xPos cert162xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert162xWOk : btAll (fun x => faithful cert162xPos cert162xNeg x ∧ x.1 < 2^256) cert162xW := buildWiresBT_faithful cert162xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert162xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert162xG = cert162xG) cert162xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert162xSliceList : List (Option (Nat × Nat)) := []
def cert162xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert162xSliceList
lemma cert162xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert162xR cert162xG p.1 p.2) cert162xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert162xR cert162xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert162xEmpty : BT (List (List Nat)) := BT.empty
lemma cert162xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert162xG (3 - 1) xs.toFinset) cert162xEmpty := trivial
def cert162xBlock3_0Specs : List PoolSpec := []
def cert162xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert162xW cert162xR cert162xSlices cert162xBlock3_0Specs
def cert162xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert162xBlock3_0Ok : checkNodesBT cert162xW cert162xG cert162xMask cert162xBlock3_0Pools cert162xAutos cert162xEmpty 3 cert162xBlock3_0 = true := by decide +kernel
lemma cert162xBlock3_0Mem : ∀ ns ∈ cert162xBlock3_0, Impossible cert162xG 3 (nodeValsBT cert162xW ns).toFinset := checkNodesBT_mem (by decide) cert162xPairs cert162xWOk (buildPoolsBT_sound cert162xSlicesOk) cert162xAutosOk cert162xEmptyOk cert162xBlock3_0Ok
def cert162xNodes3 : List NodeSpec := cert162xBlock3_0
def cert162xBucket3 : BT (List (List Nat)) := buildBucketsBT cert162xW cert162xNodes3
lemma cert162xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert162xG 3 xs.toFinset) cert162xBucket3 := buildBucketsBT_of_mem cert162xBlock3_0Mem
lemma cert162xBound : Lower cert162xR cert162xG 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 6,128,192),(VAR 7,8,136)]) (by decide +kernel) cert162xBucket3Ok (by decide +kernel)
def cert163xR : List Nat := varsOf 204
def cert163xG : Nat := 0xffffffffffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f00000000000000000
def cert163xPos : List Nat := [68,68,76,76,136,140,192,192]
def cert163xNeg : List Nat := [4,64,12,72,8,12,64,128]
def cert163xMask : Nat := fullMask 8
def cert163xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert163xSteps : List (Nat × Nat × Nat) := []
def cert163xW : BT Decor := buildWiresBT 2 cert163xBase cert163xSteps
def cert163xAutoList : List (List (Nat × Nat)) := [[]]
def cert163xAutos : BT (List (Nat × Nat)) := btOfList 1 cert163xAutoList
lemma cert163xPairs : goodPairs cert163xG cert163xPos cert163xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert163xBaseOk : ∀ x ∈ cert163xBase, faithful cert163xPos cert163xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert163xWOk : btAll (fun x => faithful cert163xPos cert163xNeg x ∧ x.1 < 2^256) cert163xW := buildWiresBT_faithful cert163xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert163xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert163xG = cert163xG) cert163xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert163xSliceList : List (Option (Nat × Nat)) := []
def cert163xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert163xSliceList
lemma cert163xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert163xR cert163xG p.1 p.2) cert163xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert163xR cert163xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert163xEmpty : BT (List (List Nat)) := BT.empty
lemma cert163xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert163xG (3 - 1) xs.toFinset) cert163xEmpty := trivial
def cert163xBlock3_0Specs : List PoolSpec := []
def cert163xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert163xW cert163xR cert163xSlices cert163xBlock3_0Specs
def cert163xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert163xBlock3_0Ok : checkNodesBT cert163xW cert163xG cert163xMask cert163xBlock3_0Pools cert163xAutos cert163xEmpty 3 cert163xBlock3_0 = true := by decide +kernel
lemma cert163xBlock3_0Mem : ∀ ns ∈ cert163xBlock3_0, Impossible cert163xG 3 (nodeValsBT cert163xW ns).toFinset := checkNodesBT_mem (by decide) cert163xPairs cert163xWOk (buildPoolsBT_sound cert163xSlicesOk) cert163xAutosOk cert163xEmptyOk cert163xBlock3_0Ok
def cert163xNodes3 : List NodeSpec := cert163xBlock3_0
def cert163xBucket3 : BT (List (List Nat)) := buildBucketsBT cert163xW cert163xNodes3
lemma cert163xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert163xG 3 xs.toFinset) cert163xBucket3 := buildBucketsBT_of_mem cert163xBlock3_0Mem
lemma cert163xBound : Lower cert163xR cert163xG 4 := lower_of_forestBT (essPairs := [(VAR 2,64,68),(VAR 3,128,136),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert163xBucket3Ok (by decide +kernel)
def cert158xR : List Nat := varsOf 205
def cert158xG : Nat := 0xffffffffffffffffffa0ffa0ffa0ffa0faf0faf0faf0faf0aaa0aaa0aaa0aaa0
def cert158xPos : List Nat := [5,5,5,5,5,5,9,9,9,9,9,9,13,68,68,68,68,73,73,76,76,133,133,136,136,140,140,192,192,193,193]
def cert158xNeg : List Nat := [1,4,12,65,129,132,1,8,12,65,72,129,12,4,64,72,132,65,72,12,72,129,132,8,128,12,132,64,128,65,129]
def cert158xMask : Nat := fullMask 31
def cert158xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x60661fff,0x60220a59),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x679f03f,0x6493126),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x79e1fc0,0x29c9584),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x781fe000,0x2816c608),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe00000,0x55610830)]
def cert158xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,1,7),(1,0,4),(3,2,9),(1,1,2),(3,0,11),(1,1,3),(1,1,4),(3,3,14),(1,2,3),(2,16,4),(1,2,4),(1,3,4)]
def cert158xW : BT Decor := buildWiresBT 5 cert158xBase cert158xSteps
def cert158xAutoList : List (List (Nat × Nat)) := [[]]
def cert158xAutos : BT (List (Nat × Nat)) := btOfList 1 cert158xAutoList
lemma cert158xPairs : goodPairs cert158xG cert158xPos cert158xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert158xBaseOk : ∀ x ∈ cert158xBase, faithful cert158xPos cert158xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert158xWOk : btAll (fun x => faithful cert158xPos cert158xNeg x ∧ x.1 < 2^256) cert158xW := buildWiresBT_faithful cert158xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert158xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert158xG = cert158xG) cert158xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert158xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 8 0,4),some (subcubeFast 4 0,4),some (subcubeFast 1 0,4)]
def cert158xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert158xSliceList
lemma cert158xSlice0 : Slice cert158xR cert158xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert159xR) (qGoal := cert159xG) (by decide +kernel) cert159xBound
lemma cert158xSlice1 : Slice cert158xR cert158xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert160xR) (qGoal := cert160xG) (by decide +kernel) cert160xBound
lemma cert158xSlice2 : Slice cert158xR cert158xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert161xR) (qGoal := cert161xG) (by decide +kernel) cert161xBound
lemma cert158xSlice3 : Slice cert158xR cert158xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert162xR) (qGoal := cert162xG) (by decide +kernel) cert162xBound
lemma cert158xSlice4 : Slice cert158xR cert158xG (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert163xR) (qGoal := cert163xG) (by decide +kernel) cert163xBound
lemma cert158xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert158xR cert158xG p.1 p.2) cert158xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert158xR cert158xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert158xSlice0) (forall_cons (fun _ h => by cases h; exact cert158xSlice1) (forall_cons (fun _ h => by cases h; exact cert158xSlice2) (forall_cons (fun _ h => by cases h; exact cert158xSlice3) (forall_cons (fun _ h => by cases h; exact cert158xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert158xEmpty : BT (List (List Nat)) := BT.empty
lemma cert158xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert158xG (4 - 1) xs.toFinset) cert158xEmpty := trivial
def cert158xBlock4_0Specs : List PoolSpec := []
def cert158xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert158xW cert158xR cert158xSlices cert158xBlock4_0Specs
def cert158xBlock4_0 : List NodeSpec := [([17,0,1,2,3],[],[]),([15,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert158xBlock4_0Ok : checkNodesBT cert158xW cert158xG cert158xMask cert158xBlock4_0Pools cert158xAutos cert158xEmpty 4 cert158xBlock4_0 = true := by decide +kernel
lemma cert158xBlock4_0Mem : ∀ ns ∈ cert158xBlock4_0, Impossible cert158xG 4 (nodeValsBT cert158xW ns).toFinset := checkNodesBT_mem (by decide) cert158xPairs cert158xWOk (buildPoolsBT_sound cert158xSlicesOk) cert158xAutosOk cert158xEmptyOk cert158xBlock4_0Ok
def cert158xBlock4_1Specs : List PoolSpec := []
def cert158xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert158xW cert158xR cert158xSlices cert158xBlock4_1Specs
def cert158xBlock4_1 : List NodeSpec := [([8,0,2,3,4],[],[]),([12,1,2,3,4],[],[])]
lemma cert158xBlock4_1Ok : checkNodesBT cert158xW cert158xG cert158xMask cert158xBlock4_1Pools cert158xAutos cert158xEmpty 4 cert158xBlock4_1 = true := by decide +kernel
lemma cert158xBlock4_1Mem : ∀ ns ∈ cert158xBlock4_1, Impossible cert158xG 4 (nodeValsBT cert158xW ns).toFinset := checkNodesBT_mem (by decide) cert158xPairs cert158xWOk (buildPoolsBT_sound cert158xSlicesOk) cert158xAutosOk cert158xEmptyOk cert158xBlock4_1Ok
def cert158xNodes4 : List NodeSpec := cert158xBlock4_0 ++ cert158xBlock4_1
def cert158xBucket4 : BT (List (List Nat)) := buildBucketsBT cert158xW cert158xNodes4
lemma cert158xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert158xG 4 xs.toFinset) cert158xBucket4 := buildBucketsBT_of_mem (forall_append cert158xBlock4_0Mem cert158xBlock4_1Mem)
def cert158xBlock5_0Specs : List PoolSpec := [(4,[])]
def cert158xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert158xW cert158xR cert158xSlices cert158xBlock5_0Specs
def cert158xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[],[]),([0,1,2,11,3,4],[0],[0])]
lemma cert158xBlock5_0Ok : checkNodesBT cert158xW cert158xG cert158xMask cert158xBlock5_0Pools cert158xAutos cert158xBucket4 5 cert158xBlock5_0 = true := by decide +kernel
lemma cert158xBlock5_0Mem : ∀ ns ∈ cert158xBlock5_0, Impossible cert158xG 5 (nodeValsBT cert158xW ns).toFinset := checkNodesBT_mem (by decide) cert158xPairs cert158xWOk (buildPoolsBT_sound cert158xSlicesOk) cert158xAutosOk cert158xBucket4Ok cert158xBlock5_0Ok
def cert158xBlock5_1Specs : List PoolSpec := [(3,[]),(0,[])]
def cert158xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert158xW cert158xR cert158xSlices cert158xBlock5_1Specs
def cert158xBlock5_1 : List NodeSpec := [([0,1,2,3,7,4],[0],[0]),([0,1,2,3,13,4],[],[]),([0,1,2,3,16,4],[1],[0])]
lemma cert158xBlock5_1Ok : checkNodesBT cert158xW cert158xG cert158xMask cert158xBlock5_1Pools cert158xAutos cert158xBucket4 5 cert158xBlock5_1 = true := by decide +kernel
lemma cert158xBlock5_1Mem : ∀ ns ∈ cert158xBlock5_1, Impossible cert158xG 5 (nodeValsBT cert158xW ns).toFinset := checkNodesBT_mem (by decide) cert158xPairs cert158xWOk (buildPoolsBT_sound cert158xSlicesOk) cert158xAutosOk cert158xBucket4Ok cert158xBlock5_1Ok
def cert158xBlock5_2Specs : List PoolSpec := [(2,[]),(1,[])]
def cert158xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert158xW cert158xR cert158xSlices cert158xBlock5_2Specs
def cert158xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[1],[0]),([0,1,2,3,4,18],[],[])]
lemma cert158xBlock5_2Ok : checkNodesBT cert158xW cert158xG cert158xMask cert158xBlock5_2Pools cert158xAutos cert158xBucket4 5 cert158xBlock5_2 = true := by decide +kernel
lemma cert158xBlock5_2Mem : ∀ ns ∈ cert158xBlock5_2, Impossible cert158xG 5 (nodeValsBT cert158xW ns).toFinset := checkNodesBT_mem (by decide) cert158xPairs cert158xWOk (buildPoolsBT_sound cert158xSlicesOk) cert158xAutosOk cert158xBucket4Ok cert158xBlock5_2Ok
def cert158xBlock5_3Specs : List PoolSpec := []
def cert158xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert158xW cert158xR cert158xSlices cert158xBlock5_3Specs
def cert158xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert158xBlock5_3Ok : checkNodesBT cert158xW cert158xG cert158xMask cert158xBlock5_3Pools cert158xAutos cert158xBucket4 5 cert158xBlock5_3 = true := by decide +kernel
lemma cert158xBlock5_3Mem : ∀ ns ∈ cert158xBlock5_3, Impossible cert158xG 5 (nodeValsBT cert158xW ns).toFinset := checkNodesBT_mem (by decide) cert158xPairs cert158xWOk (buildPoolsBT_sound cert158xSlicesOk) cert158xAutosOk cert158xBucket4Ok cert158xBlock5_3Ok
def cert158xNodes5 : List NodeSpec := cert158xBlock5_0 ++ cert158xBlock5_1 ++ cert158xBlock5_2 ++ cert158xBlock5_3
def cert158xBucket5 : BT (List (List Nat)) := buildBucketsBT cert158xW cert158xNodes5
lemma cert158xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert158xG 5 xs.toFinset) cert158xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert158xBlock5_0Mem cert158xBlock5_1Mem) cert158xBlock5_2Mem) cert158xBlock5_3Mem)
def cert158xBlock6_0Specs : List PoolSpec := [(3,[]),(2,[]),(4,[]),(1,[]),(0,[])]
def cert158xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert158xW cert158xR cert158xSlices cert158xBlock6_0Specs
def cert158xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert158xBlock6_0Ok : checkNodesBT cert158xW cert158xG cert158xMask cert158xBlock6_0Pools cert158xAutos cert158xBucket5 6 cert158xBlock6_0 = true := by decide +kernel
lemma cert158xBlock6_0Mem : ∀ ns ∈ cert158xBlock6_0, Impossible cert158xG 6 (nodeValsBT cert158xW ns).toFinset := checkNodesBT_mem (by decide) cert158xPairs cert158xWOk (buildPoolsBT_sound cert158xSlicesOk) cert158xAutosOk cert158xBucket5Ok cert158xBlock6_0Ok
def cert158xNodes6 : List NodeSpec := cert158xBlock6_0
def cert158xBucket6 : BT (List (List Nat)) := buildBucketsBT cert158xW cert158xNodes6
lemma cert158xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert158xG 6 xs.toFinset) cert158xBucket6 := buildBucketsBT_of_mem cert158xBlock6_0Mem
lemma cert158xBound : Lower cert158xR cert158xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert158xBucket6Ok (by decide +kernel)
def cert165xR : List Nat := varsOf 114
def cert165xG : Nat := 0xffffccccffff0000cccccccccccc0000ffffccccffff0000cccccccccccc0000
def cert165xPos : List Nat := [18,18,34,34,98,98,112]
def cert165xNeg : List Nat := [2,16,2,32,66,96,96]
def cert165xMask : Nat := fullMask 7
def cert165xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x68),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert165xSteps : List (Nat × Nat × Nat) := []
def cert165xW : BT Decor := buildWiresBT 2 cert165xBase cert165xSteps
def cert165xAutoList : List (List (Nat × Nat)) := [[]]
def cert165xAutos : BT (List (Nat × Nat)) := btOfList 1 cert165xAutoList
lemma cert165xPairs : goodPairs cert165xG cert165xPos cert165xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert165xBaseOk : ∀ x ∈ cert165xBase, faithful cert165xPos cert165xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert165xWOk : btAll (fun x => faithful cert165xPos cert165xNeg x ∧ x.1 < 2^256) cert165xW := buildWiresBT_faithful cert165xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert165xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert165xG = cert165xG) cert165xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert165xSliceList : List (Option (Nat × Nat)) := []
def cert165xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert165xSliceList
lemma cert165xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert165xR cert165xG p.1 p.2) cert165xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert165xR cert165xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert165xEmpty : BT (List (List Nat)) := BT.empty
lemma cert165xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert165xG (3 - 1) xs.toFinset) cert165xEmpty := trivial
def cert165xBlock3_0Specs : List PoolSpec := []
def cert165xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert165xW cert165xR cert165xSlices cert165xBlock3_0Specs
def cert165xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert165xBlock3_0Ok : checkNodesBT cert165xW cert165xG cert165xMask cert165xBlock3_0Pools cert165xAutos cert165xEmpty 3 cert165xBlock3_0 = true := by decide +kernel
lemma cert165xBlock3_0Mem : ∀ ns ∈ cert165xBlock3_0, Impossible cert165xG 3 (nodeValsBT cert165xW ns).toFinset := checkNodesBT_mem (by decide) cert165xPairs cert165xWOk (buildPoolsBT_sound cert165xSlicesOk) cert165xAutosOk cert165xEmptyOk cert165xBlock3_0Ok
def cert165xNodes3 : List NodeSpec := cert165xBlock3_0
def cert165xBucket3 : BT (List (List Nat)) := buildBucketsBT cert165xW cert165xNodes3
lemma cert165xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert165xG 3 xs.toFinset) cert165xBucket3 := buildBucketsBT_of_mem cert165xBlock3_0Mem
lemma cert165xBound : Lower cert165xR cert165xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 5,2,34),(VAR 6,16,80)]) (by decide +kernel) cert165xBucket3Ok (by decide +kernel)
def cert166xR : List Nat := varsOf 178
def cert166xG : Nat := 0xffffffffcccc0000ffffffffcccc0000cccccccccccc0000cccccccccccc0000
def cert166xPos : List Nat := [18,18,34,34,146,146,176]
def cert166xNeg : List Nat := [2,16,2,32,130,144,144]
def cert166xMask : Nat := fullMask 7
def cert166xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert166xSteps : List (Nat × Nat × Nat) := []
def cert166xW : BT Decor := buildWiresBT 2 cert166xBase cert166xSteps
def cert166xAutoList : List (List (Nat × Nat)) := [[]]
def cert166xAutos : BT (List (Nat × Nat)) := btOfList 1 cert166xAutoList
lemma cert166xPairs : goodPairs cert166xG cert166xPos cert166xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert166xBaseOk : ∀ x ∈ cert166xBase, faithful cert166xPos cert166xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert166xWOk : btAll (fun x => faithful cert166xPos cert166xNeg x ∧ x.1 < 2^256) cert166xW := buildWiresBT_faithful cert166xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert166xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert166xG = cert166xG) cert166xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert166xSliceList : List (Option (Nat × Nat)) := []
def cert166xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert166xSliceList
lemma cert166xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert166xR cert166xG p.1 p.2) cert166xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert166xR cert166xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert166xEmpty : BT (List (List Nat)) := BT.empty
lemma cert166xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert166xG (3 - 1) xs.toFinset) cert166xEmpty := trivial
def cert166xBlock3_0Specs : List PoolSpec := []
def cert166xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert166xW cert166xR cert166xSlices cert166xBlock3_0Specs
def cert166xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert166xBlock3_0Ok : checkNodesBT cert166xW cert166xG cert166xMask cert166xBlock3_0Pools cert166xAutos cert166xEmpty 3 cert166xBlock3_0 = true := by decide +kernel
lemma cert166xBlock3_0Mem : ∀ ns ∈ cert166xBlock3_0, Impossible cert166xG 3 (nodeValsBT cert166xW ns).toFinset := checkNodesBT_mem (by decide) cert166xPairs cert166xWOk (buildPoolsBT_sound cert166xSlicesOk) cert166xAutosOk cert166xEmptyOk cert166xBlock3_0Ok
def cert166xNodes3 : List NodeSpec := cert166xBlock3_0
def cert166xBucket3 : BT (List (List Nat)) := buildBucketsBT cert166xW cert166xNodes3
lemma cert166xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert166xG 3 xs.toFinset) cert166xBucket3 := buildBucketsBT_of_mem cert166xBlock3_0Mem
lemma cert166xBound : Lower cert166xR cert166xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 5,2,34),(VAR 7,32,160)]) (by decide +kernel) cert166xBucket3Ok (by decide +kernel)
def cert167xR : List Nat := varsOf 210
def cert167xG : Nat := 0xffffffffffffffffcccc0000cccc0000ffff0000ffff0000cccc0000cccc0000
def cert167xPos : List Nat := [18,18,80,80,146,146,194]
def cert167xNeg : List Nat := [2,16,16,64,130,144,130]
def cert167xMask : Nat := fullMask 7
def cert167xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x73,0x51),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x26),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert167xSteps : List (Nat × Nat × Nat) := []
def cert167xW : BT Decor := buildWiresBT 2 cert167xBase cert167xSteps
def cert167xAutoList : List (List (Nat × Nat)) := [[]]
def cert167xAutos : BT (List (Nat × Nat)) := btOfList 1 cert167xAutoList
lemma cert167xPairs : goodPairs cert167xG cert167xPos cert167xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert167xBaseOk : ∀ x ∈ cert167xBase, faithful cert167xPos cert167xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert167xWOk : btAll (fun x => faithful cert167xPos cert167xNeg x ∧ x.1 < 2^256) cert167xW := buildWiresBT_faithful cert167xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert167xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert167xG = cert167xG) cert167xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert167xSliceList : List (Option (Nat × Nat)) := []
def cert167xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert167xSliceList
lemma cert167xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert167xR cert167xG p.1 p.2) cert167xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert167xR cert167xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert167xEmpty : BT (List (List Nat)) := BT.empty
lemma cert167xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert167xG (3 - 1) xs.toFinset) cert167xEmpty := trivial
def cert167xBlock3_0Specs : List PoolSpec := []
def cert167xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert167xW cert167xR cert167xSlices cert167xBlock3_0Specs
def cert167xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert167xBlock3_0Ok : checkNodesBT cert167xW cert167xG cert167xMask cert167xBlock3_0Pools cert167xAutos cert167xEmpty 3 cert167xBlock3_0 = true := by decide +kernel
lemma cert167xBlock3_0Mem : ∀ ns ∈ cert167xBlock3_0, Impossible cert167xG 3 (nodeValsBT cert167xW ns).toFinset := checkNodesBT_mem (by decide) cert167xPairs cert167xWOk (buildPoolsBT_sound cert167xSlicesOk) cert167xAutosOk cert167xEmptyOk cert167xBlock3_0Ok
def cert167xNodes3 : List NodeSpec := cert167xBlock3_0
def cert167xBucket3 : BT (List (List Nat)) := buildBucketsBT cert167xW cert167xNodes3
lemma cert167xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert167xG 3 xs.toFinset) cert167xBucket3 := buildBucketsBT_of_mem cert167xBlock3_0Mem
lemma cert167xBound : Lower cert167xR cert167xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 6,16,80),(VAR 7,64,192)]) (by decide +kernel) cert167xBucket3Ok (by decide +kernel)
def cert168xR : List Nat := varsOf 226
def cert168xG : Nat := 0xffffffffffffffffffffffff00000000cccccccc00000000cccccccc00000000
def cert168xPos : List Nat := [34,34,98,98,160,160,194]
def cert168xNeg : List Nat := [2,32,66,96,32,128,66]
def cert168xMask : Nat := fullMask 7
def cert168xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert168xSteps : List (Nat × Nat × Nat) := []
def cert168xW : BT Decor := buildWiresBT 2 cert168xBase cert168xSteps
def cert168xAutoList : List (List (Nat × Nat)) := [[]]
def cert168xAutos : BT (List (Nat × Nat)) := btOfList 1 cert168xAutoList
lemma cert168xPairs : goodPairs cert168xG cert168xPos cert168xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert168xBaseOk : ∀ x ∈ cert168xBase, faithful cert168xPos cert168xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert168xWOk : btAll (fun x => faithful cert168xPos cert168xNeg x ∧ x.1 < 2^256) cert168xW := buildWiresBT_faithful cert168xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert168xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert168xG = cert168xG) cert168xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert168xSliceList : List (Option (Nat × Nat)) := []
def cert168xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert168xSliceList
lemma cert168xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert168xR cert168xG p.1 p.2) cert168xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert168xR cert168xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert168xEmpty : BT (List (List Nat)) := BT.empty
lemma cert168xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert168xG (3 - 1) xs.toFinset) cert168xEmpty := trivial
def cert168xBlock3_0Specs : List PoolSpec := []
def cert168xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert168xW cert168xR cert168xSlices cert168xBlock3_0Specs
def cert168xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert168xBlock3_0Ok : checkNodesBT cert168xW cert168xG cert168xMask cert168xBlock3_0Pools cert168xAutos cert168xEmpty 3 cert168xBlock3_0 = true := by decide +kernel
lemma cert168xBlock3_0Mem : ∀ ns ∈ cert168xBlock3_0, Impossible cert168xG 3 (nodeValsBT cert168xW ns).toFinset := checkNodesBT_mem (by decide) cert168xPairs cert168xWOk (buildPoolsBT_sound cert168xSlicesOk) cert168xAutosOk cert168xEmptyOk cert168xBlock3_0Ok
def cert168xNodes3 : List NodeSpec := cert168xBlock3_0
def cert168xBucket3 : BT (List (List Nat)) := buildBucketsBT cert168xW cert168xNodes3
lemma cert168xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert168xG 3 xs.toFinset) cert168xBucket3 := buildBucketsBT_of_mem cert168xBlock3_0Mem
lemma cert168xBound : Lower cert168xR cert168xG 4 := lower_of_forestBT (essPairs := [(VAR 1,32,34),(VAR 5,2,34),(VAR 6,128,192),(VAR 7,32,160)]) (by decide +kernel) cert168xBucket3Ok (by decide +kernel)
def cert164xR : List Nat := varsOf 242
def cert164xG : Nat := 0xffffffffffffffffffffffffcccc0000ffffccccffff0000cccccccccccc0000
def cert164xPos : List Nat := [18,18,18,18,18,18,34,34,34,34,34,34,50,80,80,80,80,98,98,112,112,146,146,160,160,176,176,192,192,194,194]
def cert164xNeg : List Nat := [2,16,48,66,130,144,2,32,48,66,96,130,48,16,64,96,144,66,96,48,96,130,144,32,128,48,144,64,128,66,130]
def cert164xMask : Nat := fullMask 31
def cert164xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x60661fff,0x60220a59),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x679f03f,0x6493126),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x79e1fc0,0x29c9584),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x781fe000,0x2816c608),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe00000,0x55610830)]
def cert164xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,1,7),(1,0,4),(3,2,9),(1,1,2),(3,0,11),(1,1,3),(1,1,4),(3,3,14),(1,2,3),(2,16,4),(1,2,4),(1,3,4)]
def cert164xW : BT Decor := buildWiresBT 5 cert164xBase cert164xSteps
def cert164xAutoList : List (List (Nat × Nat)) := [[]]
def cert164xAutos : BT (List (Nat × Nat)) := btOfList 1 cert164xAutoList
lemma cert164xPairs : goodPairs cert164xG cert164xPos cert164xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert164xBaseOk : ∀ x ∈ cert164xBase, faithful cert164xPos cert164xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert164xWOk : btAll (fun x => faithful cert164xPos cert164xNeg x ∧ x.1 < 2^256) cert164xW := buildWiresBT_faithful cert164xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert164xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert164xG = cert164xG) cert164xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert164xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 2 0,4)]
def cert164xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert164xSliceList
lemma cert164xSlice0 : Slice cert164xR cert164xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert165xR) (qGoal := cert165xG) (by decide +kernel) cert165xBound
lemma cert164xSlice1 : Slice cert164xR cert164xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert166xR) (qGoal := cert166xG) (by decide +kernel) cert166xBound
lemma cert164xSlice2 : Slice cert164xR cert164xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert167xR) (qGoal := cert167xG) (by decide +kernel) cert167xBound
lemma cert164xSlice3 : Slice cert164xR cert164xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert168xR) (qGoal := cert168xG) (by decide +kernel) cert168xBound
lemma cert164xSlice4 : Slice cert164xR cert164xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert164xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert164xR cert164xG p.1 p.2) cert164xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert164xR cert164xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert164xSlice0) (forall_cons (fun _ h => by cases h; exact cert164xSlice1) (forall_cons (fun _ h => by cases h; exact cert164xSlice2) (forall_cons (fun _ h => by cases h; exact cert164xSlice3) (forall_cons (fun _ h => by cases h; exact cert164xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert164xEmpty : BT (List (List Nat)) := BT.empty
lemma cert164xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert164xG (4 - 1) xs.toFinset) cert164xEmpty := trivial
def cert164xBlock4_0Specs : List PoolSpec := []
def cert164xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert164xW cert164xR cert164xSlices cert164xBlock4_0Specs
def cert164xBlock4_0 : List NodeSpec := [([17,0,1,2,3],[],[]),([15,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert164xBlock4_0Ok : checkNodesBT cert164xW cert164xG cert164xMask cert164xBlock4_0Pools cert164xAutos cert164xEmpty 4 cert164xBlock4_0 = true := by decide +kernel
lemma cert164xBlock4_0Mem : ∀ ns ∈ cert164xBlock4_0, Impossible cert164xG 4 (nodeValsBT cert164xW ns).toFinset := checkNodesBT_mem (by decide) cert164xPairs cert164xWOk (buildPoolsBT_sound cert164xSlicesOk) cert164xAutosOk cert164xEmptyOk cert164xBlock4_0Ok
def cert164xBlock4_1Specs : List PoolSpec := []
def cert164xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert164xW cert164xR cert164xSlices cert164xBlock4_1Specs
def cert164xBlock4_1 : List NodeSpec := [([8,0,2,3,4],[],[]),([12,1,2,3,4],[],[])]
lemma cert164xBlock4_1Ok : checkNodesBT cert164xW cert164xG cert164xMask cert164xBlock4_1Pools cert164xAutos cert164xEmpty 4 cert164xBlock4_1 = true := by decide +kernel
lemma cert164xBlock4_1Mem : ∀ ns ∈ cert164xBlock4_1, Impossible cert164xG 4 (nodeValsBT cert164xW ns).toFinset := checkNodesBT_mem (by decide) cert164xPairs cert164xWOk (buildPoolsBT_sound cert164xSlicesOk) cert164xAutosOk cert164xEmptyOk cert164xBlock4_1Ok
def cert164xNodes4 : List NodeSpec := cert164xBlock4_0 ++ cert164xBlock4_1
def cert164xBucket4 : BT (List (List Nat)) := buildBucketsBT cert164xW cert164xNodes4
lemma cert164xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert164xG 4 xs.toFinset) cert164xBucket4 := buildBucketsBT_of_mem (forall_append cert164xBlock4_0Mem cert164xBlock4_1Mem)
def cert164xBlock5_0Specs : List PoolSpec := [(4,[])]
def cert164xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert164xW cert164xR cert164xSlices cert164xBlock5_0Specs
def cert164xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[],[]),([0,1,2,11,3,4],[0],[0])]
lemma cert164xBlock5_0Ok : checkNodesBT cert164xW cert164xG cert164xMask cert164xBlock5_0Pools cert164xAutos cert164xBucket4 5 cert164xBlock5_0 = true := by decide +kernel
lemma cert164xBlock5_0Mem : ∀ ns ∈ cert164xBlock5_0, Impossible cert164xG 5 (nodeValsBT cert164xW ns).toFinset := checkNodesBT_mem (by decide) cert164xPairs cert164xWOk (buildPoolsBT_sound cert164xSlicesOk) cert164xAutosOk cert164xBucket4Ok cert164xBlock5_0Ok
def cert164xBlock5_1Specs : List PoolSpec := [(3,[]),(0,[])]
def cert164xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert164xW cert164xR cert164xSlices cert164xBlock5_1Specs
def cert164xBlock5_1 : List NodeSpec := [([0,1,2,3,7,4],[0],[0]),([0,1,2,3,13,4],[],[]),([0,1,2,3,16,4],[1],[0])]
lemma cert164xBlock5_1Ok : checkNodesBT cert164xW cert164xG cert164xMask cert164xBlock5_1Pools cert164xAutos cert164xBucket4 5 cert164xBlock5_1 = true := by decide +kernel
lemma cert164xBlock5_1Mem : ∀ ns ∈ cert164xBlock5_1, Impossible cert164xG 5 (nodeValsBT cert164xW ns).toFinset := checkNodesBT_mem (by decide) cert164xPairs cert164xWOk (buildPoolsBT_sound cert164xSlicesOk) cert164xAutosOk cert164xBucket4Ok cert164xBlock5_1Ok
def cert164xBlock5_2Specs : List PoolSpec := [(2,[]),(1,[])]
def cert164xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert164xW cert164xR cert164xSlices cert164xBlock5_2Specs
def cert164xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[1],[0]),([0,1,2,3,4,18],[],[])]
lemma cert164xBlock5_2Ok : checkNodesBT cert164xW cert164xG cert164xMask cert164xBlock5_2Pools cert164xAutos cert164xBucket4 5 cert164xBlock5_2 = true := by decide +kernel
lemma cert164xBlock5_2Mem : ∀ ns ∈ cert164xBlock5_2, Impossible cert164xG 5 (nodeValsBT cert164xW ns).toFinset := checkNodesBT_mem (by decide) cert164xPairs cert164xWOk (buildPoolsBT_sound cert164xSlicesOk) cert164xAutosOk cert164xBucket4Ok cert164xBlock5_2Ok
def cert164xBlock5_3Specs : List PoolSpec := []
def cert164xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert164xW cert164xR cert164xSlices cert164xBlock5_3Specs
def cert164xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert164xBlock5_3Ok : checkNodesBT cert164xW cert164xG cert164xMask cert164xBlock5_3Pools cert164xAutos cert164xBucket4 5 cert164xBlock5_3 = true := by decide +kernel
lemma cert164xBlock5_3Mem : ∀ ns ∈ cert164xBlock5_3, Impossible cert164xG 5 (nodeValsBT cert164xW ns).toFinset := checkNodesBT_mem (by decide) cert164xPairs cert164xWOk (buildPoolsBT_sound cert164xSlicesOk) cert164xAutosOk cert164xBucket4Ok cert164xBlock5_3Ok
def cert164xNodes5 : List NodeSpec := cert164xBlock5_0 ++ cert164xBlock5_1 ++ cert164xBlock5_2 ++ cert164xBlock5_3
def cert164xBucket5 : BT (List (List Nat)) := buildBucketsBT cert164xW cert164xNodes5
lemma cert164xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert164xG 5 xs.toFinset) cert164xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert164xBlock5_0Mem cert164xBlock5_1Mem) cert164xBlock5_2Mem) cert164xBlock5_3Mem)
def cert164xBlock6_0Specs : List PoolSpec := [(3,[]),(2,[]),(4,[]),(1,[]),(0,[])]
def cert164xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert164xW cert164xR cert164xSlices cert164xBlock6_0Specs
def cert164xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert164xBlock6_0Ok : checkNodesBT cert164xW cert164xG cert164xMask cert164xBlock6_0Pools cert164xAutos cert164xBucket5 6 cert164xBlock6_0 = true := by decide +kernel
lemma cert164xBlock6_0Mem : ∀ ns ∈ cert164xBlock6_0, Impossible cert164xG 6 (nodeValsBT cert164xW ns).toFinset := checkNodesBT_mem (by decide) cert164xPairs cert164xWOk (buildPoolsBT_sound cert164xSlicesOk) cert164xAutosOk cert164xBucket5Ok cert164xBlock6_0Ok
def cert164xNodes6 : List NodeSpec := cert164xBlock6_0
def cert164xBucket6 : BT (List (List Nat)) := buildBucketsBT cert164xW cert164xNodes6
lemma cert164xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert164xG 6 xs.toFinset) cert164xBucket6 := buildBucketsBT_of_mem cert164xBlock6_0Mem
lemma cert164xBound : Lower cert164xR cert164xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 5,2,34),(VAR 6,16,80),(VAR 7,32,160)]) (by decide +kernel) cert164xBucket6Ok (by decide +kernel)
def cert170xR : List Nat := varsOf 85
def cert170xG : Nat := 0xfffff0f0fffff0f0a0a0a0a0a0a0a0a0fffff0f0fffff0f0a0a0a0a0a0a0a0a0
def cert170xPos : List Nat := [5,5,21,21,68,68,81]
def cert170xNeg : List Nat := [1,4,17,20,4,64,17]
def cert170xMask : Nat := fullMask 7
def cert170xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x1a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert170xSteps : List (Nat × Nat × Nat) := []
def cert170xW : BT Decor := buildWiresBT 2 cert170xBase cert170xSteps
def cert170xAutoList : List (List (Nat × Nat)) := [[]]
def cert170xAutos : BT (List (Nat × Nat)) := btOfList 1 cert170xAutoList
lemma cert170xPairs : goodPairs cert170xG cert170xPos cert170xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert170xBaseOk : ∀ x ∈ cert170xBase, faithful cert170xPos cert170xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert170xWOk : btAll (fun x => faithful cert170xPos cert170xNeg x ∧ x.1 < 2^256) cert170xW := buildWiresBT_faithful cert170xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert170xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert170xG = cert170xG) cert170xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert170xSliceList : List (Option (Nat × Nat)) := []
def cert170xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert170xSliceList
lemma cert170xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert170xR cert170xG p.1 p.2) cert170xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert170xR cert170xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert170xEmpty : BT (List (List Nat)) := BT.empty
lemma cert170xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert170xG (3 - 1) xs.toFinset) cert170xEmpty := trivial
def cert170xBlock3_0Specs : List PoolSpec := []
def cert170xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert170xW cert170xR cert170xSlices cert170xBlock3_0Specs
def cert170xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert170xBlock3_0Ok : checkNodesBT cert170xW cert170xG cert170xMask cert170xBlock3_0Pools cert170xAutos cert170xEmpty 3 cert170xBlock3_0 = true := by decide +kernel
lemma cert170xBlock3_0Mem : ∀ ns ∈ cert170xBlock3_0, Impossible cert170xG 3 (nodeValsBT cert170xW ns).toFinset := checkNodesBT_mem (by decide) cert170xPairs cert170xWOk (buildPoolsBT_sound cert170xSlicesOk) cert170xAutosOk cert170xEmptyOk cert170xBlock3_0Ok
def cert170xNodes3 : List NodeSpec := cert170xBlock3_0
def cert170xBucket3 : BT (List (List Nat)) := buildBucketsBT cert170xW cert170xNodes3
lemma cert170xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert170xG 3 xs.toFinset) cert170xBucket3 := buildBucketsBT_of_mem cert170xBlock3_0Mem
lemma cert170xBound : Lower cert170xR cert170xG 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,64,80),(VAR 6,4,68)]) (by decide +kernel) cert170xBucket3Ok (by decide +kernel)
def cert171xR : List Nat := varsOf 86
def cert171xG : Nat := 0xfffff0f0fffff0f0cccc0000cccc0000fffff0f0fffff0f0cccc0000cccc0000
def cert171xPos : List Nat := [18,18,22,22,68,70,80,80]
def cert171xNeg : List Nat := [2,16,6,20,4,6,16,64]
def cert171xMask : Nat := fullMask 8
def cert171xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2f,0x25),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def cert171xSteps : List (Nat × Nat × Nat) := []
def cert171xW : BT Decor := buildWiresBT 2 cert171xBase cert171xSteps
def cert171xAutoList : List (List (Nat × Nat)) := [[]]
def cert171xAutos : BT (List (Nat × Nat)) := btOfList 1 cert171xAutoList
lemma cert171xPairs : goodPairs cert171xG cert171xPos cert171xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert171xBaseOk : ∀ x ∈ cert171xBase, faithful cert171xPos cert171xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert171xWOk : btAll (fun x => faithful cert171xPos cert171xNeg x ∧ x.1 < 2^256) cert171xW := buildWiresBT_faithful cert171xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert171xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert171xG = cert171xG) cert171xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert171xSliceList : List (Option (Nat × Nat)) := []
def cert171xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert171xSliceList
lemma cert171xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert171xR cert171xG p.1 p.2) cert171xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert171xR cert171xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert171xEmpty : BT (List (List Nat)) := BT.empty
lemma cert171xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert171xG (3 - 1) xs.toFinset) cert171xEmpty := trivial
def cert171xBlock3_0Specs : List PoolSpec := []
def cert171xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert171xW cert171xR cert171xSlices cert171xBlock3_0Specs
def cert171xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert171xBlock3_0Ok : checkNodesBT cert171xW cert171xG cert171xMask cert171xBlock3_0Pools cert171xAutos cert171xEmpty 3 cert171xBlock3_0 = true := by decide +kernel
lemma cert171xBlock3_0Mem : ∀ ns ∈ cert171xBlock3_0, Impossible cert171xG 3 (nodeValsBT cert171xW ns).toFinset := checkNodesBT_mem (by decide) cert171xPairs cert171xWOk (buildPoolsBT_sound cert171xSlicesOk) cert171xAutosOk cert171xEmptyOk cert171xBlock3_0Ok
def cert171xNodes3 : List NodeSpec := cert171xBlock3_0
def cert171xBucket3 : BT (List (List Nat)) := buildBucketsBT cert171xW cert171xNodes3
lemma cert171xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert171xG 3 xs.toFinset) cert171xBucket3 := buildBucketsBT_of_mem cert171xBlock3_0Mem
lemma cert171xBound : Lower cert171xR cert171xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,64,68),(VAR 4,2,18),(VAR 6,4,68)]) (by decide +kernel) cert171xBucket3Ok (by decide +kernel)
def cert169xR : List Nat := varsOf 95
def cert169xG : Nat := 0xfffffaf0fffffaf0eeecaaa0eeecaaa0fffffaf0fffffaf0eeecaaa0eeecaaa0
def cert169xPos : List Nat := [5,5,7,7,9,9,11,18,18,19,19,21,21,22,22,25,26,26,68,68,70,73,73,76,76,80,81]
def cert169xNeg : List Nat := [1,4,3,6,1,8,3,2,16,3,17,17,20,6,20,17,10,24,4,64,6,65,72,12,72,64,17]
def cert169xMask : Nat := fullMask 27
def cert169xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4609e7f,0x4208e55),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1367cc,0x1122cc),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x19c780f,0x94700a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1e38070,0x1c30020),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x603ff80,0x402dd00),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fc0000,0x3680000)]
def cert169xSteps : List (Nat × Nat × Nat) := []
def cert169xW : BT Decor := buildWiresBT 3 cert169xBase cert169xSteps
def cert169xAutoList : List (List (Nat × Nat)) := [[]]
def cert169xAutos : BT (List (Nat × Nat)) := btOfList 1 cert169xAutoList
lemma cert169xPairs : goodPairs cert169xG cert169xPos cert169xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert169xBaseOk : ∀ x ∈ cert169xBase, faithful cert169xPos cert169xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert169xWOk : btAll (fun x => faithful cert169xPos cert169xNeg x ∧ x.1 < 2^256) cert169xW := buildWiresBT_faithful cert169xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert169xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert169xG = cert169xG) cert169xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert169xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 2,4),some (subcubeFast 10 0,4),some (subcubeFast 1 8,4)]
def cert169xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert169xSliceList
lemma cert169xSlice0 : Slice cert169xR cert169xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert159xR) (qGoal := cert159xG) (by decide +kernel) cert159xBound
lemma cert169xSlice1 : Slice cert169xR cert169xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert170xR) (qGoal := cert170xG) (by decide +kernel) cert170xBound
lemma cert169xSlice2 : Slice cert169xR cert169xG (subcubeFast 1 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert171xR) (qGoal := cert171xG) (by decide +kernel) cert171xBound
lemma cert169xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert169xR cert169xG p.1 p.2) cert169xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert169xR cert169xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert169xSlice0) (forall_cons (fun _ h => by cases h; exact cert169xSlice1) (forall_cons (fun _ h => by cases h; exact cert169xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert169xEmpty : BT (List (List Nat)) := BT.empty
lemma cert169xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert169xG (6 - 1) xs.toFinset) cert169xEmpty := trivial
def cert169xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert169xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert169xW cert169xR cert169xSlices cert169xBlock6_0Specs
def cert169xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert169xBlock6_0Ok : checkNodesBT cert169xW cert169xG cert169xMask cert169xBlock6_0Pools cert169xAutos cert169xEmpty 6 cert169xBlock6_0 = true := by decide +kernel
lemma cert169xBlock6_0Mem : ∀ ns ∈ cert169xBlock6_0, Impossible cert169xG 6 (nodeValsBT cert169xW ns).toFinset := checkNodesBT_mem (by decide) cert169xPairs cert169xWOk (buildPoolsBT_sound cert169xSlicesOk) cert169xAutosOk cert169xEmptyOk cert169xBlock6_0Ok
def cert169xNodes6 : List NodeSpec := cert169xBlock6_0
def cert169xBucket6 : BT (List (List Nat)) := buildBucketsBT cert169xW cert169xNodes6
lemma cert169xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert169xG 6 xs.toFinset) cert169xBucket6 := buildBucketsBT_of_mem cert169xBlock6_0Mem
lemma cert169xBound : Lower cert169xR cert169xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,16,18),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,2,18),(VAR 6,4,68)]) (by decide +kernel) cert169xBucket6Ok (by decide +kernel)
def cert172xR : List Nat := varsOf 119
def cert172xG : Nat := 0xfffffcfcfffff0f0ececececececa0a0fffffcfcfffff0f0ececececececa0a0
def cert172xPos : List Nat := [5,5,7,7,18,18,19,19,21,21,22,22,34,34,35,37,37,38,68,68,70,80,81,98,98,100,112]
def cert172xNeg : List Nat := [1,4,3,6,2,16,3,17,17,20,6,20,2,32,3,33,36,6,4,64,6,64,17,66,96,36,96]
def cert172xMask : Nat := fullMask 27
def cert172xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x41c3cf,0x40c1c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1927cfc,0x92545c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x21f8f0f,0x2170e0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4600ff0,0x400ba0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x783f000,0x701a000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fc0000,0x5a80000)]
def cert172xSteps : List (Nat × Nat × Nat) := []
def cert172xW : BT Decor := buildWiresBT 3 cert172xBase cert172xSteps
def cert172xAutoList : List (List (Nat × Nat)) := [[]]
def cert172xAutos : BT (List (Nat × Nat)) := btOfList 1 cert172xAutoList
lemma cert172xPairs : goodPairs cert172xG cert172xPos cert172xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert172xBaseOk : ∀ x ∈ cert172xBase, faithful cert172xPos cert172xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert172xWOk : btAll (fun x => faithful cert172xPos cert172xNeg x ∧ x.1 < 2^256) cert172xW := buildWiresBT_faithful cert172xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert172xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert172xG = cert172xG) cert172xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert172xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 33 0,4),some (subcubeFast 4 1,4),some (subcubeFast 2 32,4)]
def cert172xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert172xSliceList
lemma cert172xSlice0 : Slice cert172xR cert172xG (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert171xR) (qGoal := cert171xG) (by decide +kernel) cert171xBound
lemma cert172xSlice1 : Slice cert172xR cert172xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert165xR) (qGoal := cert165xG) (by decide +kernel) cert165xBound
lemma cert172xSlice2 : Slice cert172xR cert172xG (subcubeFast 2 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert170xR) (qGoal := cert170xG) (by decide +kernel) cert170xBound
lemma cert172xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert172xR cert172xG p.1 p.2) cert172xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert172xR cert172xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert172xSlice0) (forall_cons (fun _ h => by cases h; exact cert172xSlice1) (forall_cons (fun _ h => by cases h; exact cert172xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert172xEmpty : BT (List (List Nat)) := BT.empty
lemma cert172xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert172xG (6 - 1) xs.toFinset) cert172xEmpty := trivial
def cert172xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert172xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert172xW cert172xR cert172xSlices cert172xBlock6_0Specs
def cert172xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert172xBlock6_0Ok : checkNodesBT cert172xW cert172xG cert172xMask cert172xBlock6_0Pools cert172xAutos cert172xEmpty 6 cert172xBlock6_0 = true := by decide +kernel
lemma cert172xBlock6_0Mem : ∀ ns ∈ cert172xBlock6_0, Impossible cert172xG 6 (nodeValsBT cert172xW ns).toFinset := checkNodesBT_mem (by decide) cert172xPairs cert172xWOk (buildPoolsBT_sound cert172xSlicesOk) cert172xAutosOk cert172xEmptyOk cert172xBlock6_0Ok
def cert172xNodes6 : List NodeSpec := cert172xBlock6_0
def cert172xBucket6 : BT (List (List Nat)) := buildBucketsBT cert172xW cert172xNodes6
lemma cert172xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert172xG 6 xs.toFinset) cert172xBucket6 := buildBucketsBT_of_mem cert172xBlock6_0Mem
lemma cert172xBound : Lower cert172xR cert172xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,16,18),(VAR 2,1,5),(VAR 4,2,18),(VAR 5,2,34),(VAR 6,4,68)]) (by decide +kernel) cert172xBucket6Ok (by decide +kernel)
def cert174xR : List Nat := varsOf 169
def cert174xG : Nat := 0xffffffffff00ff00ffffffffff00ff00aa00aa00aa00aa00aa00aa00aa00aa00
def cert174xPos : List Nat := [9,9,41,41,136,136,161]
def cert174xNeg : List Nat := [1,8,33,40,8,128,33]
def cert174xMask : Nat := fullMask 7
def cert174xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4f,0x45),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
def cert174xSteps : List (Nat × Nat × Nat) := []
def cert174xW : BT Decor := buildWiresBT 2 cert174xBase cert174xSteps
def cert174xAutoList : List (List (Nat × Nat)) := [[]]
def cert174xAutos : BT (List (Nat × Nat)) := btOfList 1 cert174xAutoList
lemma cert174xPairs : goodPairs cert174xG cert174xPos cert174xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert174xBaseOk : ∀ x ∈ cert174xBase, faithful cert174xPos cert174xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert174xWOk : btAll (fun x => faithful cert174xPos cert174xNeg x ∧ x.1 < 2^256) cert174xW := buildWiresBT_faithful cert174xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert174xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert174xG = cert174xG) cert174xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert174xSliceList : List (Option (Nat × Nat)) := []
def cert174xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert174xSliceList
lemma cert174xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert174xR cert174xG p.1 p.2) cert174xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert174xR cert174xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert174xEmpty : BT (List (List Nat)) := BT.empty
lemma cert174xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert174xG (3 - 1) xs.toFinset) cert174xEmpty := trivial
def cert174xBlock3_0Specs : List PoolSpec := []
def cert174xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert174xW cert174xR cert174xSlices cert174xBlock3_0Specs
def cert174xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert174xBlock3_0Ok : checkNodesBT cert174xW cert174xG cert174xMask cert174xBlock3_0Pools cert174xAutos cert174xEmpty 3 cert174xBlock3_0 = true := by decide +kernel
lemma cert174xBlock3_0Mem : ∀ ns ∈ cert174xBlock3_0, Impossible cert174xG 3 (nodeValsBT cert174xW ns).toFinset := checkNodesBT_mem (by decide) cert174xPairs cert174xWOk (buildPoolsBT_sound cert174xSlicesOk) cert174xAutosOk cert174xEmptyOk cert174xBlock3_0Ok
def cert174xNodes3 : List NodeSpec := cert174xBlock3_0
def cert174xBucket3 : BT (List (List Nat)) := buildBucketsBT cert174xW cert174xNodes3
lemma cert174xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert174xG 3 xs.toFinset) cert174xBucket3 := buildBucketsBT_of_mem cert174xBlock3_0Mem
lemma cert174xBound : Lower cert174xR cert174xG 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 5,128,160),(VAR 7,8,136)]) (by decide +kernel) cert174xBucket3Ok (by decide +kernel)
def cert175xR : List Nat := varsOf 170
def cert175xG : Nat := 0xffffffffff00ff00ffffffffff00ff00cccccccc00000000cccccccc00000000
def cert175xPos : List Nat := [34,34,42,42,136,138,160,160]
def cert175xNeg : List Nat := [2,32,10,40,8,10,32,128]
def cert175xMask : Nat := fullMask 8
def cert175xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert175xSteps : List (Nat × Nat × Nat) := []
def cert175xW : BT Decor := buildWiresBT 2 cert175xBase cert175xSteps
def cert175xAutoList : List (List (Nat × Nat)) := [[]]
def cert175xAutos : BT (List (Nat × Nat)) := btOfList 1 cert175xAutoList
lemma cert175xPairs : goodPairs cert175xG cert175xPos cert175xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert175xBaseOk : ∀ x ∈ cert175xBase, faithful cert175xPos cert175xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert175xWOk : btAll (fun x => faithful cert175xPos cert175xNeg x ∧ x.1 < 2^256) cert175xW := buildWiresBT_faithful cert175xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert175xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert175xG = cert175xG) cert175xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert175xSliceList : List (Option (Nat × Nat)) := []
def cert175xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert175xSliceList
lemma cert175xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert175xR cert175xG p.1 p.2) cert175xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert175xR cert175xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert175xEmpty : BT (List (List Nat)) := BT.empty
lemma cert175xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert175xG (3 - 1) xs.toFinset) cert175xEmpty := trivial
def cert175xBlock3_0Specs : List PoolSpec := []
def cert175xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert175xW cert175xR cert175xSlices cert175xBlock3_0Specs
def cert175xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert175xBlock3_0Ok : checkNodesBT cert175xW cert175xG cert175xMask cert175xBlock3_0Pools cert175xAutos cert175xEmpty 3 cert175xBlock3_0 = true := by decide +kernel
lemma cert175xBlock3_0Mem : ∀ ns ∈ cert175xBlock3_0, Impossible cert175xG 3 (nodeValsBT cert175xW ns).toFinset := checkNodesBT_mem (by decide) cert175xPairs cert175xWOk (buildPoolsBT_sound cert175xSlicesOk) cert175xAutosOk cert175xEmptyOk cert175xBlock3_0Ok
def cert175xNodes3 : List NodeSpec := cert175xBlock3_0
def cert175xBucket3 : BT (List (List Nat)) := buildBucketsBT cert175xW cert175xNodes3
lemma cert175xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert175xG 3 xs.toFinset) cert175xBucket3 := buildBucketsBT_of_mem cert175xBlock3_0Mem
lemma cert175xBound : Lower cert175xR cert175xG 4 := lower_of_forestBT (essPairs := [(VAR 1,32,34),(VAR 3,128,136),(VAR 5,2,34),(VAR 7,8,136)]) (by decide +kernel) cert175xBucket3Ok (by decide +kernel)
def cert173xR : List Nat := varsOf 175
def cert173xG : Nat := 0xffffffffffa0ffa0ffffffffffa0ffa0eeeceeecaaa0aaa0eeeceeecaaa0aaa0
def cert173xPos : List Nat := [5,5,7,7,9,9,11,34,34,35,35,37,37,38,38,41,42,42,133,133,136,136,138,140,140,160,161]
def cert173xNeg : List Nat := [1,4,3,6,1,8,3,2,32,3,33,33,36,6,36,33,10,40,129,132,8,128,10,12,132,128,33]
def cert173xMask : Nat := fullMask 27
def cert173xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x40c9e7f,0x4048e55),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4367cc,0x4122cc),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x18c780f,0x188700a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1f38070,0xd30020),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x603ff80,0x402dd00),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x32c0000)]
def cert173xSteps : List (Nat × Nat × Nat) := []
def cert173xW : BT Decor := buildWiresBT 3 cert173xBase cert173xSteps
def cert173xAutoList : List (List (Nat × Nat)) := [[]]
def cert173xAutos : BT (List (Nat × Nat)) := btOfList 1 cert173xAutoList
lemma cert173xPairs : goodPairs cert173xG cert173xPos cert173xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert173xBaseOk : ∀ x ∈ cert173xBase, faithful cert173xPos cert173xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert173xWOk : btAll (fun x => faithful cert173xPos cert173xNeg x ∧ x.1 < 2^256) cert173xW := buildWiresBT_faithful cert173xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert173xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert173xG = cert173xG) cert173xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert173xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 2,4),some (subcubeFast 6 0,4),some (subcubeFast 1 4,4)]
def cert173xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert173xSliceList
lemma cert173xSlice0 : Slice cert173xR cert173xG (subcubeFast 32 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert160xR) (qGoal := cert160xG) (by decide +kernel) cert160xBound
lemma cert173xSlice1 : Slice cert173xR cert173xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert174xR) (qGoal := cert174xG) (by decide +kernel) cert174xBound
lemma cert173xSlice2 : Slice cert173xR cert173xG (subcubeFast 1 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert175xR) (qGoal := cert175xG) (by decide +kernel) cert175xBound
lemma cert173xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert173xR cert173xG p.1 p.2) cert173xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert173xR cert173xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert173xSlice0) (forall_cons (fun _ h => by cases h; exact cert173xSlice1) (forall_cons (fun _ h => by cases h; exact cert173xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert173xEmpty : BT (List (List Nat)) := BT.empty
lemma cert173xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert173xG (6 - 1) xs.toFinset) cert173xEmpty := trivial
def cert173xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert173xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert173xW cert173xR cert173xSlices cert173xBlock6_0Specs
def cert173xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert173xBlock6_0Ok : checkNodesBT cert173xW cert173xG cert173xMask cert173xBlock6_0Pools cert173xAutos cert173xEmpty 6 cert173xBlock6_0 = true := by decide +kernel
lemma cert173xBlock6_0Mem : ∀ ns ∈ cert173xBlock6_0, Impossible cert173xG 6 (nodeValsBT cert173xW ns).toFinset := checkNodesBT_mem (by decide) cert173xPairs cert173xWOk (buildPoolsBT_sound cert173xSlicesOk) cert173xAutosOk cert173xEmptyOk cert173xBlock6_0Ok
def cert173xNodes6 : List NodeSpec := cert173xBlock6_0
def cert173xBucket6 : BT (List (List Nat)) := buildBucketsBT cert173xW cert173xNodes6
lemma cert173xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert173xG 6 xs.toFinset) cert173xBucket6 := buildBucketsBT_of_mem cert173xBlock6_0Mem
lemma cert173xBound : Lower cert173xR cert173xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,32,34),(VAR 2,1,5),(VAR 3,1,9),(VAR 5,2,34),(VAR 7,8,136)]) (by decide +kernel) cert173xBucket6Ok (by decide +kernel)
def cert176xR : List Nat := varsOf 187
def cert176xG : Nat := 0xffffffffffccff00ffffffffffccff00eecceecceeccaa00eecceecceeccaa00
def cert176xPos : List Nat := [9,9,11,11,18,18,19,19,25,25,26,26,34,34,35,41,41,42,136,136,138,146,146,152,160,161,176]
def cert176xNeg : List Nat := [1,8,3,10,2,16,3,17,17,24,10,24,2,32,3,33,40,10,8,128,10,130,144,24,128,33,144]
def cert176xMask : Nat := fullMask 27
def cert176xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x201c3cf,0x200c1c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x727cfc,0x32545c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x9f8f0f,0x970e0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4e00ff0,0x4c00ba0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x703f000,0x201a000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x5680000)]
def cert176xSteps : List (Nat × Nat × Nat) := []
def cert176xW : BT Decor := buildWiresBT 3 cert176xBase cert176xSteps
def cert176xAutoList : List (List (Nat × Nat)) := [[]]
def cert176xAutos : BT (List (Nat × Nat)) := btOfList 1 cert176xAutoList
lemma cert176xPairs : goodPairs cert176xG cert176xPos cert176xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert176xBaseOk : ∀ x ∈ cert176xBase, faithful cert176xPos cert176xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert176xWOk : btAll (fun x => faithful cert176xPos cert176xNeg x ∧ x.1 < 2^256) cert176xW := buildWiresBT_faithful cert176xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert176xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert176xG = cert176xG) cert176xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert176xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 17 0,4),some (subcubeFast 8 1,4),some (subcubeFast 2 16,4)]
def cert176xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert176xSliceList
lemma cert176xSlice0 : Slice cert176xR cert176xG (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert175xR) (qGoal := cert175xG) (by decide +kernel) cert175xBound
lemma cert176xSlice1 : Slice cert176xR cert176xG (subcubeFast 8 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert166xR) (qGoal := cert166xG) (by decide +kernel) cert166xBound
lemma cert176xSlice2 : Slice cert176xR cert176xG (subcubeFast 2 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert174xR) (qGoal := cert174xG) (by decide +kernel) cert174xBound
lemma cert176xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert176xR cert176xG p.1 p.2) cert176xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert176xR cert176xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert176xSlice0) (forall_cons (fun _ h => by cases h; exact cert176xSlice1) (forall_cons (fun _ h => by cases h; exact cert176xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert176xEmpty : BT (List (List Nat)) := BT.empty
lemma cert176xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert176xG (6 - 1) xs.toFinset) cert176xEmpty := trivial
def cert176xBlock6_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def cert176xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert176xW cert176xR cert176xSlices cert176xBlock6_0Specs
def cert176xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert176xBlock6_0Ok : checkNodesBT cert176xW cert176xG cert176xMask cert176xBlock6_0Pools cert176xAutos cert176xEmpty 6 cert176xBlock6_0 = true := by decide +kernel
lemma cert176xBlock6_0Mem : ∀ ns ∈ cert176xBlock6_0, Impossible cert176xG 6 (nodeValsBT cert176xW ns).toFinset := checkNodesBT_mem (by decide) cert176xPairs cert176xWOk (buildPoolsBT_sound cert176xSlicesOk) cert176xAutosOk cert176xEmptyOk cert176xBlock6_0Ok
def cert176xNodes6 : List NodeSpec := cert176xBlock6_0
def cert176xBucket6 : BT (List (List Nat)) := buildBucketsBT cert176xW cert176xNodes6
lemma cert176xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert176xG 6 xs.toFinset) cert176xBucket6 := buildBucketsBT_of_mem cert176xBlock6_0Mem
lemma cert176xBound : Lower cert176xR cert176xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,2,34),(VAR 7,8,136)]) (by decide +kernel) cert176xBucket6Ok (by decide +kernel)
def cert178xR := varsOf 87
def cert178xG : Nat := 0xfffff0f0fffff0f0ececa0a0ececa0a0fffff0f0fffff0f0ececa0a0ececa0a0
lemma cert178xBound : Lower cert178xR cert178xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,16,18)]) (by decide +kernel) cert170xBound
def cert179xR := varsOf 87
def cert179xG : Nat := 0xfffffafafffffafaeeeeaaaaeeeeaaaafffffafafffffafaeeeeaaaaeeeeaaaa
lemma cert179xBound : Lower cert179xR cert179xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert171xBound
def cert180xR := varsOf 143
def cert180xG : Nat := 0xffecffecffecffecffecffecffecffeceeeceeeceeeceeeceeeceeeceeeceeec
lemma cert180xBound : Lower cert180xR cert180xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert160xBound
def cert181xR := varsOf 214
def cert181xG : Nat := 0xffffffffffffffffcccc0000cccc0000fffff0f0fffff0f0cccc0000cccc0000
lemma cert181xBound : Lower cert181xR cert181xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,64,192)]) (by decide +kernel) cert171xBound
def cert182xR := varsOf 214
def cert182xG : Nat := 0xfffffffffffffffffcfcf0f0fcfcf0f0fffff0f0fffff0f0fcfcf0f0fcfcf0f0
lemma cert182xBound : Lower cert182xR cert182xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert167xBound
def cert183xR := varsOf 218
def cert183xG : Nat := 0xffffffffffffffffffccff00ffccff00ffff0000ffff0000cccc0000cccc0000
lemma cert183xBound : Lower cert183xR cert183xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,128,136)]) (by decide +kernel) cert167xBound
def cert184xR := varsOf 218
def cert184xG : Nat := 0xffffffffffffffffffccff00ffccff00ffffff00ffffff00ffccff00ffccff00
lemma cert184xBound : Lower cert184xR cert184xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert167xBound
def cert185xR := varsOf 214
def cert185xG : Nat := 0xfffffffffffffffffffffffffffffffffffff0f0fffff0f0cccc0000cccc0000
lemma cert185xBound : Lower cert185xR cert185xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert171xBound
def cert186xR : List Nat := varsOf 215
def cert186xG : Nat := 0xffffffffffffffffececa0a0ececa0a0fffff0f0fffff0f0ececa0a0ececa0a0
def cert186xPos : List Nat := [5,5,7,7,18,18,19,19,21,21,22,22,68,68,70,80,81,133,133,146,146,192,192,193,193,194,194]
def cert186xNeg : List Nat := [1,4,3,6,2,16,3,17,17,20,6,20,4,64,6,64,17,129,132,130,144,64,128,65,129,66,130]
def cert186xMask : Nat := fullMask 27
def cert186xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x18703cf,0x18301c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x6184cfc,0x608445c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x67f0f,0x45e0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x198ff0,0x110ba0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e1f000,0x2a0a000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe0000,0x55e0000)]
def cert186xSteps : List (Nat × Nat × Nat) := [(2,4,5)]
def cert186xW : BT Decor := buildWiresBT 3 cert186xBase cert186xSteps
def cert186xAutoList : List (List (Nat × Nat)) := [[]]
def cert186xAutos : BT (List (Nat × Nat)) := btOfList 1 cert186xAutoList
lemma cert186xPairs : goodPairs cert186xG cert186xPos cert186xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert186xBaseOk : ∀ x ∈ cert186xBase, faithful cert186xPos cert186xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert186xWOk : btAll (fun x => faithful cert186xPos cert186xNeg x ∧ x.1 < 2^256) cert186xW := buildWiresBT_faithful cert186xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert186xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert186xG = cert186xG) cert186xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert186xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 130 0,4),some (subcubeFast 16 2,4),some (subcubeFast 5 0,4),some (subcubeFast 4 1,4)]
def cert186xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert186xSliceList
lemma cert186xSlice0 : Slice cert186xR cert186xG (subcubeFast 130 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert170xR) (qGoal := cert170xG) (by decide +kernel) cert170xBound
lemma cert186xSlice1 : Slice cert186xR cert186xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert161xR) (qGoal := cert161xG) (by decide +kernel) cert161xBound
lemma cert186xSlice2 : Slice cert186xR cert186xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert167xR) (qGoal := cert167xG) (by decide +kernel) cert167xBound
lemma cert186xSlice3 : Slice cert186xR cert186xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert167xR) (qGoal := cert167xG) (by decide +kernel) cert167xBound
lemma cert186xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert186xR cert186xG p.1 p.2) cert186xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert186xR cert186xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert186xSlice0) (forall_cons (fun _ h => by cases h; exact cert186xSlice1) (forall_cons (fun _ h => by cases h; exact cert186xSlice2) (forall_cons (fun _ h => by cases h; exact cert186xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert186xEmpty : BT (List (List Nat)) := BT.empty
lemma cert186xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert186xG (5 - 1) xs.toFinset) cert186xEmpty := trivial
def cert186xBlock5_0Specs : List PoolSpec := []
def cert186xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert186xW cert186xR cert186xSlices cert186xBlock5_0Specs
def cert186xBlock5_0 : List NodeSpec := [([6,0,1,2,3,4],[],[])]
lemma cert186xBlock5_0Ok : checkNodesBT cert186xW cert186xG cert186xMask cert186xBlock5_0Pools cert186xAutos cert186xEmpty 5 cert186xBlock5_0 = true := by decide +kernel
lemma cert186xBlock5_0Mem : ∀ ns ∈ cert186xBlock5_0, Impossible cert186xG 5 (nodeValsBT cert186xW ns).toFinset := checkNodesBT_mem (by decide) cert186xPairs cert186xWOk (buildPoolsBT_sound cert186xSlicesOk) cert186xAutosOk cert186xEmptyOk cert186xBlock5_0Ok
def cert186xNodes5 : List NodeSpec := cert186xBlock5_0
def cert186xBucket5 : BT (List (List Nat)) := buildBucketsBT cert186xW cert186xNodes5
lemma cert186xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert186xG 5 xs.toFinset) cert186xBucket5 := buildBucketsBT_of_mem cert186xBlock5_0Mem
def cert186xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert186xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert186xW cert186xR cert186xSlices cert186xBlock6_0Specs
def cert186xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert186xBlock6_0Ok : checkNodesBT cert186xW cert186xG cert186xMask cert186xBlock6_0Pools cert186xAutos cert186xBucket5 6 cert186xBlock6_0 = true := by decide +kernel
lemma cert186xBlock6_0Mem : ∀ ns ∈ cert186xBlock6_0, Impossible cert186xG 6 (nodeValsBT cert186xW ns).toFinset := checkNodesBT_mem (by decide) cert186xPairs cert186xWOk (buildPoolsBT_sound cert186xSlicesOk) cert186xAutosOk cert186xBucket5Ok cert186xBlock6_0Ok
def cert186xNodes6 : List NodeSpec := cert186xBlock6_0
def cert186xBucket6 : BT (List (List Nat)) := buildBucketsBT cert186xW cert186xNodes6
lemma cert186xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert186xG 6 xs.toFinset) cert186xBucket6 := buildBucketsBT_of_mem cert186xBlock6_0Mem
lemma cert186xBound : Lower cert186xR cert186xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,16,18),(VAR 2,1,5),(VAR 4,2,18),(VAR 6,4,68),(VAR 7,64,192)]) (by decide +kernel) cert186xBucket6Ok (by decide +kernel)
def cert188xR : List Nat := varsOf 216
def cert188xG : Nat := 0xffffffffffffffffff00ff00ff00ff00ffff0000ffff00000000000000000000
def cert188xPos : List Nat := [80,80,88,88,136,152,192,192]
def cert188xNeg : List Nat := [16,64,24,72,8,24,64,128]
def cert188xMask : Nat := fullMask 8
def cert188xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert188xSteps : List (Nat × Nat × Nat) := []
def cert188xW : BT Decor := buildWiresBT 2 cert188xBase cert188xSteps
def cert188xAutoList : List (List (Nat × Nat)) := [[]]
def cert188xAutos : BT (List (Nat × Nat)) := btOfList 1 cert188xAutoList
lemma cert188xPairs : goodPairs cert188xG cert188xPos cert188xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert188xBaseOk : ∀ x ∈ cert188xBase, faithful cert188xPos cert188xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert188xWOk : btAll (fun x => faithful cert188xPos cert188xNeg x ∧ x.1 < 2^256) cert188xW := buildWiresBT_faithful cert188xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert188xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert188xG = cert188xG) cert188xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert188xSliceList : List (Option (Nat × Nat)) := []
def cert188xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert188xSliceList
lemma cert188xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert188xR cert188xG p.1 p.2) cert188xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert188xR cert188xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert188xEmpty : BT (List (List Nat)) := BT.empty
lemma cert188xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert188xG (3 - 1) xs.toFinset) cert188xEmpty := trivial
def cert188xBlock3_0Specs : List PoolSpec := []
def cert188xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert188xW cert188xR cert188xSlices cert188xBlock3_0Specs
def cert188xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert188xBlock3_0Ok : checkNodesBT cert188xW cert188xG cert188xMask cert188xBlock3_0Pools cert188xAutos cert188xEmpty 3 cert188xBlock3_0 = true := by decide +kernel
lemma cert188xBlock3_0Mem : ∀ ns ∈ cert188xBlock3_0, Impossible cert188xG 3 (nodeValsBT cert188xW ns).toFinset := checkNodesBT_mem (by decide) cert188xPairs cert188xWOk (buildPoolsBT_sound cert188xSlicesOk) cert188xAutosOk cert188xEmptyOk cert188xBlock3_0Ok
def cert188xNodes3 : List NodeSpec := cert188xBlock3_0
def cert188xBucket3 : BT (List (List Nat)) := buildBucketsBT cert188xW cert188xNodes3
lemma cert188xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert188xG 3 xs.toFinset) cert188xBucket3 := buildBucketsBT_of_mem cert188xBlock3_0Mem
lemma cert188xBound : Lower cert188xR cert188xG 4 := lower_of_forestBT (essPairs := [(VAR 3,128,136),(VAR 4,64,80),(VAR 6,16,80),(VAR 7,8,136)]) (by decide +kernel) cert188xBucket3Ok (by decide +kernel)
def cert187xR : List Nat := varsOf 219
def cert187xG : Nat := 0xffffffffffffffffffccff00ffccff00ffffaa00ffffaa00eeccaa00eeccaa00
def cert187xPos : List Nat := [9,9,11,11,18,18,19,19,25,25,26,26,73,73,80,80,81,88,136,136,138,146,146,152,193,194]
def cert187xNeg : List Nat := [1,8,3,10,2,16,3,17,17,24,10,24,65,72,16,64,17,24,8,128,10,130,144,24,65,130]
def cert187xMask : Nat := fullMask 26
def cert187xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x10133cf,0x10111c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2700cfc,0x230045c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x9e3f0f,0x962e0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xe3cff0,0xc34ba0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x303f000,0x100b000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x2680000)]
def cert187xSteps : List (Nat × Nat × Nat) := []
def cert187xW : BT Decor := buildWiresBT 3 cert187xBase cert187xSteps
def cert187xAutoList : List (List (Nat × Nat)) := [[]]
def cert187xAutos : BT (List (Nat × Nat)) := btOfList 1 cert187xAutoList
lemma cert187xPairs : goodPairs cert187xG cert187xPos cert187xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert187xBaseOk : ∀ x ∈ cert187xBase, faithful cert187xPos cert187xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert187xWOk : btAll (fun x => faithful cert187xPos cert187xNeg x ∧ x.1 < 2^256) cert187xW := buildWiresBT_faithful cert187xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert187xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert187xG = cert187xG) cert187xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert187xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 2,4),some (subcubeFast 8 1,4),some (subcubeFast 3 0,4)]
def cert187xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert187xSliceList
lemma cert187xSlice0 : Slice cert187xR cert187xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert162xR) (qGoal := cert162xG) (by decide +kernel) cert162xBound
lemma cert187xSlice1 : Slice cert187xR cert187xG (subcubeFast 8 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert167xR) (qGoal := cert167xG) (by decide +kernel) cert167xBound
lemma cert187xSlice2 : Slice cert187xR cert187xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert188xR) (qGoal := cert188xG) (by decide +kernel) cert188xBound
lemma cert187xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert187xR cert187xG p.1 p.2) cert187xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert187xR cert187xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert187xSlice0) (forall_cons (fun _ h => by cases h; exact cert187xSlice1) (forall_cons (fun _ h => by cases h; exact cert187xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert187xEmpty : BT (List (List Nat)) := BT.empty
lemma cert187xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert187xG (6 - 1) xs.toFinset) cert187xEmpty := trivial
def cert187xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert187xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert187xW cert187xR cert187xSlices cert187xBlock6_0Specs
def cert187xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert187xBlock6_0Ok : checkNodesBT cert187xW cert187xG cert187xMask cert187xBlock6_0Pools cert187xAutos cert187xEmpty 6 cert187xBlock6_0 = true := by decide +kernel
lemma cert187xBlock6_0Mem : ∀ ns ∈ cert187xBlock6_0, Impossible cert187xG 6 (nodeValsBT cert187xW ns).toFinset := checkNodesBT_mem (by decide) cert187xPairs cert187xWOk (buildPoolsBT_sound cert187xSlicesOk) cert187xAutosOk cert187xEmptyOk cert187xBlock6_0Ok
def cert187xNodes6 : List NodeSpec := cert187xBlock6_0
def cert187xBucket6 : BT (List (List Nat)) := buildBucketsBT cert187xW cert187xNodes6
lemma cert187xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert187xG 6 xs.toFinset) cert187xBucket6 := buildBucketsBT_of_mem cert187xBlock6_0Mem
lemma cert187xBound : Lower cert187xR cert187xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18),(VAR 6,16,80),(VAR 7,8,136)]) (by decide +kernel) cert187xBucket6Ok (by decide +kernel)
def cert189xR : List Nat := varsOf 222
def cert189xG : Nat := 0xffffffffffffffffffccff00ffccff00fffff0f0fffff0f0cccc0000cccc0000
def cert189xPos : List Nat := [18,18,22,22,26,26,68,68,70,70,76,76,80,80,136,136,138,138,140,140,146,146,152,152,192,192]
def cert189xNeg : List Nat := [2,16,6,20,10,24,4,64,6,66,12,72,16,64,8,128,10,130,12,132,130,144,24,144,64,128]
def cert189xMask : Nat := fullMask 26
def cert189xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x33033f,0x130315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc0fcc,0xc054c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcfcc30,0x454c30),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf0303f,0xe0102a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3003fc0,0x1002a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2ba8000)]
def cert189xSteps : List (Nat × Nat × Nat) := [(3,1,4)]
def cert189xW : BT Decor := buildWiresBT 3 cert189xBase cert189xSteps
def cert189xAutoList : List (List (Nat × Nat)) := [[]]
def cert189xAutos : BT (List (Nat × Nat)) := btOfList 1 cert189xAutoList
lemma cert189xPairs : goodPairs cert189xG cert189xPos cert189xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert189xBaseOk : ∀ x ∈ cert189xBase, faithful cert189xPos cert189xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert189xWOk : btAll (fun x => faithful cert189xPos cert189xNeg x ∧ x.1 < 2^256) cert189xW := buildWiresBT_faithful cert189xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert189xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert189xG = cert189xG) cert189xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert189xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 136 0,4),some (subcubeFast 128 8,4),some (subcubeFast 18 0,4),some (subcubeFast 16 2,4),some (subcubeFast 12 0,4)]
def cert189xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert189xSliceList
lemma cert189xSlice0 : Slice cert189xR cert189xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert171xR) (qGoal := cert171xG) (by decide +kernel) cert171xBound
lemma cert189xSlice1 : Slice cert189xR cert189xG (subcubeFast 128 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert171xR) (qGoal := cert171xG) (by decide +kernel) cert171xBound
lemma cert189xSlice2 : Slice cert189xR cert189xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert163xR) (qGoal := cert163xG) (by decide +kernel) cert163xBound
lemma cert189xSlice3 : Slice cert189xR cert189xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert163xR) (qGoal := cert163xG) (by decide +kernel) cert163xBound
lemma cert189xSlice4 : Slice cert189xR cert189xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert167xR) (qGoal := cert167xG) (by decide +kernel) cert167xBound
lemma cert189xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert189xR cert189xG p.1 p.2) cert189xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert189xR cert189xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert189xSlice0) (forall_cons (fun _ h => by cases h; exact cert189xSlice1) (forall_cons (fun _ h => by cases h; exact cert189xSlice2) (forall_cons (fun _ h => by cases h; exact cert189xSlice3) (forall_cons (fun _ h => by cases h; exact cert189xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert189xEmpty : BT (List (List Nat)) := BT.empty
lemma cert189xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert189xG (5 - 1) xs.toFinset) cert189xEmpty := trivial
def cert189xBlock5_0Specs : List PoolSpec := []
def cert189xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert189xW cert189xR cert189xSlices cert189xBlock5_0Specs
def cert189xBlock5_0 : List NodeSpec := [([6,0,2,3,4,5],[],[])]
lemma cert189xBlock5_0Ok : checkNodesBT cert189xW cert189xG cert189xMask cert189xBlock5_0Pools cert189xAutos cert189xEmpty 5 cert189xBlock5_0 = true := by decide +kernel
lemma cert189xBlock5_0Mem : ∀ ns ∈ cert189xBlock5_0, Impossible cert189xG 5 (nodeValsBT cert189xW ns).toFinset := checkNodesBT_mem (by decide) cert189xPairs cert189xWOk (buildPoolsBT_sound cert189xSlicesOk) cert189xAutosOk cert189xEmptyOk cert189xBlock5_0Ok
def cert189xNodes5 : List NodeSpec := cert189xBlock5_0
def cert189xBucket5 : BT (List (List Nat)) := buildBucketsBT cert189xW cert189xNodes5
lemma cert189xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert189xG 5 xs.toFinset) cert189xBucket5 := buildBucketsBT_of_mem cert189xBlock5_0Mem
def cert189xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert189xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert189xW cert189xR cert189xSlices cert189xBlock6_0Specs
def cert189xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert189xBlock6_0Ok : checkNodesBT cert189xW cert189xG cert189xMask cert189xBlock6_0Pools cert189xAutos cert189xBucket5 6 cert189xBlock6_0 = true := by decide +kernel
lemma cert189xBlock6_0Mem : ∀ ns ∈ cert189xBlock6_0, Impossible cert189xG 6 (nodeValsBT cert189xW ns).toFinset := checkNodesBT_mem (by decide) cert189xPairs cert189xWOk (buildPoolsBT_sound cert189xSlicesOk) cert189xAutosOk cert189xBucket5Ok cert189xBlock6_0Ok
def cert189xNodes6 : List NodeSpec := cert189xBlock6_0
def cert189xBucket6 : BT (List (List Nat)) := buildBucketsBT cert189xW cert189xNodes6
lemma cert189xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert189xG 6 xs.toFinset) cert189xBucket6 := buildBucketsBT_of_mem cert189xBlock6_0Mem
lemma cert189xBound : Lower cert189xR cert189xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,64,68),(VAR 3,128,136),(VAR 4,2,18),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert189xBucket6Ok (by decide +kernel)
def cert177xR : List Nat := varsOf 223
def cert177xG : Nat := 0xffffffffffffffffffecffa0ffecffa0fffffaf0fffffaf0eeecaaa0eeecaaa0
def cert177xPos : List Nat := [5,5,5,5,5,5,7,7,9,9,9,9,9,9,11,11,13,18,18,19,19,21,21,22,22,25,25,26,26,68,68,68,68,69,69,70,73,73,73,75,75,76,76,78,78,80,80,81,84,88,133,133,135,135,136,136,136,137,138,140,140,142,142,146,146,149,149,152,156,156,192,192,192,192,193,195,195,196,200,208]
def cert177xNeg : List Nat := [1,4,12,65,129,132,3,6,1,8,12,65,72,129,3,10,12,2,16,3,17,17,20,6,20,17,24,10,24,0,4,64,72,4,65,6,1,65,72,67,74,12,72,14,74,16,64,17,20,24,129,132,131,134,8,72,128,129,10,12,132,14,134,130,144,145,148,24,28,148,0,64,65,128,65,67,131,132,72,144]
def cert177xMask : Nat := fullMask 80
def cert177xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1c06023c81f60679ffff,0x1d02021480b402386959),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1801e4301988199ec0c0,0x1800e4301988088ac0c0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2036783d1e0fe1e100ff,0x203478290a0a41c104a6),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x40387fc21ff01e01ff00,0x40182cc21f411c019604),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x803f8003e0001ffe0000,0x803f0003a00017740000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffc00003ffffe0000000,0x4d80008055e580001808),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffffffc000000000000,0xb227d33c000000002030)]
def cert177xSteps : List (Nat × Nat × Nat) := [(1,0,2),(1,0,3),(1,0,5),(3,2,9),(2,9,6),(3,0,5),(1,12,3),(1,12,6),(1,0,6),(3,3,15),(2,5,6),(0,3,15),(3,5,15),(1,2,3),(3,0,20),(3,2,5),(0,0,20),(2,20,5),(1,2,5),(1,2,6),(1,25,6),(2,25,6),(1,22,6),(1,5,6),(3,5,26),(1,3,5),(3,2,32),(2,32,6),(3,3,5),(1,35,0),(1,35,2),(1,3,6),(3,2,30),(1,17,2)]
def cert177xW : BT Decor := buildWiresBT 6 cert177xBase cert177xSteps
def cert177xAutoList : List (List (Nat × Nat)) := [[]]
def cert177xAutos : BT (List (Nat × Nat)) := btOfList 1 cert177xAutoList
lemma cert177xPairs : goodPairs cert177xG cert177xPos cert177xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert177xBaseOk : ∀ x ∈ cert177xBase, faithful cert177xPos cert177xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert177xWOk : btAll (fun x => faithful cert177xPos cert177xNeg x ∧ x.1 < 2^256) cert177xW := buildWiresBT_faithful cert177xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert177xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert177xG = cert177xG) cert177xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert177xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 136 0,5),some (subcubeFast 128 8,5),some (subcubeFast 64 16,5),some (subcubeFast 18 0,7),some (subcubeFast 16 2,7),some (subcubeFast 9 0,5),some (subcubeFast 8 1,5),some (subcubeFast 5 0,5),some (subcubeFast 4 1,5),some (subcubeFast 1 8,5),some (subcubeFast 128 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7),some (subcubeFast 1 0,7)]
def cert177xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert177xSliceList
lemma cert177xSlice0 : Slice cert177xR cert177xG (subcubeFast 136 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert178xR) (qGoal := cert178xG) (by decide +kernel) cert178xBound
lemma cert177xSlice1 : Slice cert177xR cert177xG (subcubeFast 128 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert179xR) (qGoal := cert179xG) (by decide +kernel) cert179xBound
lemma cert177xSlice2 : Slice cert177xR cert177xG (subcubeFast 64 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert180xR) (qGoal := cert180xG) (by decide +kernel) cert180xBound
lemma cert177xSlice3 : Slice cert177xR cert177xG (subcubeFast 18 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert158xR) (qGoal := cert158xG) (by decide +kernel) cert158xBound
lemma cert177xSlice4 : Slice cert177xR cert177xG (subcubeFast 16 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert158xR) (qGoal := cert158xG) (by decide +kernel) cert158xBound
lemma cert177xSlice5 : Slice cert177xR cert177xG (subcubeFast 9 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert181xR) (qGoal := cert181xG) (by decide +kernel) cert181xBound
lemma cert177xSlice6 : Slice cert177xR cert177xG (subcubeFast 8 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert182xR) (qGoal := cert182xG) (by decide +kernel) cert182xBound
lemma cert177xSlice7 : Slice cert177xR cert177xG (subcubeFast 5 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert183xR) (qGoal := cert183xG) (by decide +kernel) cert183xBound
lemma cert177xSlice8 : Slice cert177xR cert177xG (subcubeFast 4 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert184xR) (qGoal := cert184xG) (by decide +kernel) cert184xBound
lemma cert177xSlice9 : Slice cert177xR cert177xG (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert185xR) (qGoal := cert185xG) (by decide +kernel) cert185xBound
lemma cert177xSlice10 : Slice cert177xR cert177xG (subcubeFast 128 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert169xR) (qGoal := cert169xG) (by decide +kernel) cert169xBound
lemma cert177xSlice11 : Slice cert177xR cert177xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert186xR) (qGoal := cert186xG) (by decide +kernel) cert186xBound
lemma cert177xSlice12 : Slice cert177xR cert177xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert187xR) (qGoal := cert187xG) (by decide +kernel) cert187xBound
lemma cert177xSlice13 : Slice cert177xR cert177xG (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert189xR) (qGoal := cert189xG) (by decide +kernel) cert189xBound
lemma cert177xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert177xR cert177xG p.1 p.2) cert177xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert177xR cert177xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert177xSlice0) (forall_cons (fun _ h => by cases h; exact cert177xSlice1) (forall_cons (fun _ h => by cases h; exact cert177xSlice2) (forall_cons (fun _ h => by cases h; exact cert177xSlice3) (forall_cons (fun _ h => by cases h; exact cert177xSlice4) (forall_cons (fun _ h => by cases h; exact cert177xSlice5) (forall_cons (fun _ h => by cases h; exact cert177xSlice6) (forall_cons (fun _ h => by cases h; exact cert177xSlice7) (forall_cons (fun _ h => by cases h; exact cert177xSlice8) (forall_cons (fun _ h => by cases h; exact cert177xSlice9) (forall_cons (fun _ h => by cases h; exact cert177xSlice10) (forall_cons (fun _ h => by cases h; exact cert177xSlice11) (forall_cons (fun _ h => by cases h; exact cert177xSlice12) (forall_cons (fun _ h => by cases h; exact cert177xSlice13) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))
def cert177xEmpty : BT (List (List Nat)) := BT.empty
lemma cert177xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert177xG (6 - 1) xs.toFinset) cert177xEmpty := trivial
def cert177xBlock6_0Specs : List PoolSpec := []
def cert177xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert177xW cert177xR cert177xSlices cert177xBlock6_0Specs
def cert177xBlock6_0 : List NodeSpec := [([17,0,1,2,18,4,5],[],[]),([22,23,1,3,4,5,6],[],[])]
lemma cert177xBlock6_0Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock6_0Pools cert177xAutos cert177xEmpty 6 cert177xBlock6_0 = true := by decide +kernel
lemma cert177xBlock6_0Mem : ∀ ns ∈ cert177xBlock6_0, Impossible cert177xG 6 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xEmptyOk cert177xBlock6_0Ok
def cert177xNodes6 : List NodeSpec := cert177xBlock6_0
def cert177xBucket6 : BT (List (List Nat)) := buildBucketsBT cert177xW cert177xNodes6
lemma cert177xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert177xG 6 xs.toFinset) cert177xBucket6 := buildBucketsBT_of_mem cert177xBlock6_0Mem
def cert177xBlock7_0Specs : List PoolSpec := [(5,[])]
def cert177xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert177xW cert177xR cert177xSlices cert177xBlock7_0Specs
def cert177xBlock7_0 : List NodeSpec := [([17,0,1,2,3,4,5,15],[0],[0]),([11,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,4,5,6],[],[])]
lemma cert177xBlock7_0Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock7_0Pools cert177xAutos cert177xBucket6 7 cert177xBlock7_0 = true := by decide +kernel
lemma cert177xBlock7_0Mem : ∀ ns ∈ cert177xBlock7_0, Impossible cert177xG 7 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket6Ok cert177xBlock7_0Ok
def cert177xBlock7_1Specs : List PoolSpec := [(5,[]),(3,[(1,3,5),(2,32,6)]),(4,[(1,3,5),(2,32,6)])]
def cert177xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert177xW cert177xR cert177xSlices cert177xBlock7_1Specs
def cert177xBlock7_1 : List NodeSpec := [([34,0,1,2,3,4,5],[1,2],[]),([24,0,1,2,3,4,5,6],[0],[]),([19,0,1,2,3,4,5,6],[0],[])]
lemma cert177xBlock7_1Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock7_1Pools cert177xAutos cert177xBucket6 7 cert177xBlock7_1 = true := by decide +kernel
lemma cert177xBlock7_1Mem : ∀ ns ∈ cert177xBlock7_1, Impossible cert177xG 7 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket6Ok cert177xBlock7_1Ok
def cert177xBlock7_2Specs : List PoolSpec := [(5,[]),(3,[(1,0,6),(3,3,15)]),(4,[(1,0,6),(3,3,15)]),(4,[(1,2,6),(3,5,26)])]
def cert177xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert177xW cert177xR cert177xSlices cert177xBlock7_2Specs
def cert177xBlock7_2 : List NodeSpec := [([31,0,1,2,3,4,5,6],[3],[]),([16,0,1,2,4,5,6],[1,2],[]),([22,0,1,3,20,4,5,6],[0],[0])]
lemma cert177xBlock7_2Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock7_2Pools cert177xAutos cert177xBucket6 7 cert177xBlock7_2 = true := by decide +kernel
lemma cert177xBlock7_2Mem : ∀ ns ∈ cert177xBlock7_2, Impossible cert177xG 7 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket6Ok cert177xBlock7_2Ok
def cert177xBlock7_3Specs : List PoolSpec := [(3,[(1,0,5),(3,2,9)]),(4,[(1,0,5),(3,2,9)])]
def cert177xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert177xW cert177xR cert177xSlices cert177xBlock7_3Specs
def cert177xBlock7_3 : List NodeSpec := [([10,0,1,3,4,5,6],[0,1],[]),([33,0,1,2,3,4,5,6],[],[]),([39,0,1,2,3,4,5,6],[],[])]
lemma cert177xBlock7_3Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock7_3Pools cert177xAutos cert177xBucket6 7 cert177xBlock7_3 = true := by decide +kernel
lemma cert177xBlock7_3Mem : ∀ ns ∈ cert177xBlock7_3, Impossible cert177xG 7 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket6Ok cert177xBlock7_3Ok
def cert177xBlock7_4Specs : List PoolSpec := [(3,[(1,2,3),(3,0,20)]),(4,[(1,2,3),(3,0,20)])]
def cert177xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert177xW cert177xR cert177xSlices cert177xBlock7_4Specs
def cert177xBlock7_4 : List NodeSpec := [([21,1,2,3,4,5,6],[0,1],[]),([0,1,2,40,3,4,5,6],[],[]),([0,1,2,37,3,4,5,6],[],[])]
lemma cert177xBlock7_4Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock7_4Pools cert177xAutos cert177xBucket6 7 cert177xBlock7_4 = true := by decide +kernel
lemma cert177xBlock7_4Mem : ∀ ns ∈ cert177xBlock7_4, Impossible cert177xG 7 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket6Ok cert177xBlock7_4Ok
def cert177xBlock7_5Specs : List PoolSpec := []
def cert177xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert177xW cert177xR cert177xSlices cert177xBlock7_5Specs
def cert177xBlock7_5 : List NodeSpec := [([0,1,2,3,4,5,6,29],[],[]),([0,1,2,3,4,5,6,14],[],[]),([0,1,2,3,4,5,6,27],[],[])]
lemma cert177xBlock7_5Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock7_5Pools cert177xAutos cert177xBucket6 7 cert177xBlock7_5 = true := by decide +kernel
lemma cert177xBlock7_5Mem : ∀ ns ∈ cert177xBlock7_5, Impossible cert177xG 7 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket6Ok cert177xBlock7_5Ok
def cert177xBlock7_6Specs : List PoolSpec := [(1,[]),(2,[])]
def cert177xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert177xW cert177xR cert177xSlices cert177xBlock7_6Specs
def cert177xBlock7_6 : List NodeSpec := [([0,1,2,3,4,5,26,30],[1],[]),([0,1,2,13,4,5,6],[1],[]),([0,1,3,4,5,25,6,26],[0],[])]
lemma cert177xBlock7_6Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock7_6Pools cert177xAutos cert177xBucket6 7 cert177xBlock7_6 = true := by decide +kernel
lemma cert177xBlock7_6Mem : ∀ ns ∈ cert177xBlock7_6, Impossible cert177xG 7 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket6Ok cert177xBlock7_6Ok
def cert177xBlock7_7Specs : List PoolSpec := [(2,[])]
def cert177xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert177xW cert177xR cert177xSlices cert177xBlock7_7Specs
def cert177xBlock7_7 : List NodeSpec := [([36,1,2,3,4,5,6],[0],[])]
lemma cert177xBlock7_7Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock7_7Pools cert177xAutos cert177xBucket6 7 cert177xBlock7_7 = true := by decide +kernel
lemma cert177xBlock7_7Mem : ∀ ns ∈ cert177xBlock7_7, Impossible cert177xG 7 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket6Ok cert177xBlock7_7Ok
def cert177xNodes7 : List NodeSpec := cert177xBlock7_0 ++ cert177xBlock7_1 ++ cert177xBlock7_2 ++ cert177xBlock7_3 ++ cert177xBlock7_4 ++ cert177xBlock7_5 ++ cert177xBlock7_6 ++ cert177xBlock7_7
def cert177xBucket7 : BT (List (List Nat)) := buildBucketsBT cert177xW cert177xNodes7
lemma cert177xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert177xG 7 xs.toFinset) cert177xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert177xBlock7_0Mem cert177xBlock7_1Mem) cert177xBlock7_2Mem) cert177xBlock7_3Mem) cert177xBlock7_4Mem) cert177xBlock7_5Mem) cert177xBlock7_6Mem) cert177xBlock7_7Mem)
def cert177xBlock8_0Specs : List PoolSpec := [(7,[]),(1,[]),(5,[]),(8,[]),(13,[]),(12,[]),(2,[]),(4,[]),(10,[]),(9,[]),(3,[(3,2,5)]),(13,[(3,2,5)]),(3,[(3,3,5)]),(3,[(2,5,6)]),(11,[(2,5,6)])]
def cert177xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert177xW cert177xR cert177xSlices cert177xBlock8_0Specs
def cert177xBlock8_0 : List NodeSpec := [([17,0,1,2,3,4,5,6],[1,2,3,6,7,8,13,14],[0]),([35,0,1,2,3,4,5,6],[0,1,4,6,7,9,12],[0]),([22,0,1,2,3,4,5,6],[1,2,3,5,6,7,10,11],[0])]
lemma cert177xBlock8_0Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock8_0Pools cert177xAutos cert177xBucket7 8 cert177xBlock8_0 = true := by decide +kernel
lemma cert177xBlock8_0Mem : ∀ ns ∈ cert177xBlock8_0, Impossible cert177xG 8 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket7Ok cert177xBlock8_0Ok
def cert177xBlock8_1Specs : List PoolSpec := [(6,[]),(7,[]),(3,[(1,0,2)]),(4,[(1,0,2)]),(1,[]),(5,[]),(3,[(1,0,3)]),(4,[(1,0,3)]),(8,[]),(2,[]),(3,[(3,0,5)]),(4,[]),(11,[])]
def cert177xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert177xW cert177xR cert177xSlices cert177xBlock8_1Specs
def cert177xBlock8_1 : List NodeSpec := [([12,0,1,2,3,4,5,6],[0,4,8,9,10,11,12],[0]),([0,1,2,7,3,4,5,6],[0,1,2,3],[]),([0,1,2,3,8,4,5,6],[4,5,6,7],[])]
lemma cert177xBlock8_1Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock8_1Pools cert177xAutos cert177xBucket7 8 cert177xBlock8_1 = true := by decide +kernel
lemma cert177xBlock8_1Mem : ∀ ns ∈ cert177xBlock8_1, Impossible cert177xG 8 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket7Ok cert177xBlock8_1Ok
def cert177xBlock8_2Specs : List PoolSpec := [(6,[]),(1,[]),(5,[]),(3,[(1,0,5)]),(8,[]),(13,[]),(12,[]),(4,[(1,0,5)]),(2,[]),(11,[]),(3,[(1,2,3)]),(9,[]),(4,[(1,2,3)]),(3,[(1,2,5)]),(4,[(1,2,5)])]
def cert177xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert177xW cert177xR cert177xSlices cert177xBlock8_2Specs
def cert177xBlock8_2 : List NodeSpec := [([0,1,2,3,20,4,5,6],[1,5,6,8,9,10,11,12],[0]),([0,1,2,3,4,5,9,6],[0,1,3,4,5,6,7],[0]),([0,1,2,3,4,5,25,6],[1,2,4,6,8,13,14],[0])]
lemma cert177xBlock8_2Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock8_2Pools cert177xAutos cert177xBucket7 8 cert177xBlock8_2 = true := by decide +kernel
lemma cert177xBlock8_2Mem : ∀ ns ∈ cert177xBlock8_2, Impossible cert177xG 8 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket7Ok cert177xBlock8_2Ok
def cert177xBlock8_3Specs : List PoolSpec := [(6,[]),(7,[]),(1,[]),(5,[]),(8,[]),(13,[]),(12,[]),(2,[]),(11,[]),(3,[(1,0,6)]),(10,[]),(4,[(1,0,6)]),(9,[]),(3,[(1,2,6)]),(4,[(1,2,6)]),(11,[(1,2,6)]),(13,[(1,2,6)]),(3,[(1,3,5)]),(4,[(1,3,5)])]
def cert177xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert177xW cert177xR cert177xSlices cert177xBlock8_3Specs
def cert177xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,32,6],[1,2,8,10,12,17,18],[0]),([0,1,2,3,4,5,6,15],[0,4,5,7,8,9,10,11],[0]),([0,1,2,3,4,5,6,26],[2,3,4,6,7,10,13,14,15,16],[0])]
lemma cert177xBlock8_3Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock8_3Pools cert177xAutos cert177xBucket7 8 cert177xBlock8_3 = true := by decide +kernel
lemma cert177xBlock8_3Mem : ∀ ns ∈ cert177xBlock8_3, Impossible cert177xG 8 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket7Ok cert177xBlock8_3Ok
def cert177xBlock8_4Specs : List PoolSpec := [(1,[]),(5,[]),(8,[]),(2,[]),(10,[]),(9,[]),(0,[]),(3,[(1,3,6)]),(4,[(1,3,6)]),(3,[(1,5,6)]),(4,[(1,5,6)])]
def cert177xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert177xW cert177xR cert177xSlices cert177xBlock8_4Specs
def cert177xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,38],[5,6,7,8],[]),([0,1,2,3,4,5,6,30],[0,1,2,3,4,9,10],[0])]
lemma cert177xBlock8_4Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock8_4Pools cert177xAutos cert177xBucket7 8 cert177xBlock8_4 = true := by decide +kernel
lemma cert177xBlock8_4Mem : ∀ ns ∈ cert177xBlock8_4, Impossible cert177xG 8 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket7Ok cert177xBlock8_4Ok
def cert177xNodes8 : List NodeSpec := cert177xBlock8_0 ++ cert177xBlock8_1 ++ cert177xBlock8_2 ++ cert177xBlock8_3 ++ cert177xBlock8_4
def cert177xBucket8 : BT (List (List Nat)) := buildBucketsBT cert177xW cert177xNodes8
lemma cert177xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert177xG 8 xs.toFinset) cert177xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert177xBlock8_0Mem cert177xBlock8_1Mem) cert177xBlock8_2Mem) cert177xBlock8_3Mem) cert177xBlock8_4Mem)
def cert177xBlock9_0Specs : List PoolSpec := [(13,[]),(12,[]),(4,[]),(11,[]),(10,[]),(3,[])]
def cert177xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert177xW cert177xR cert177xSlices cert177xBlock9_0Specs
def cert177xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert177xBlock9_0Ok : checkNodesBT cert177xW cert177xG cert177xMask cert177xBlock9_0Pools cert177xAutos cert177xBucket8 9 cert177xBlock9_0 = true := by decide +kernel
lemma cert177xBlock9_0Mem : ∀ ns ∈ cert177xBlock9_0, Impossible cert177xG 9 (nodeValsBT cert177xW ns).toFinset := checkNodesBT_mem (by decide) cert177xPairs cert177xWOk (buildPoolsBT_sound cert177xSlicesOk) cert177xAutosOk cert177xBucket8Ok cert177xBlock9_0Ok
def cert177xNodes9 : List NodeSpec := cert177xBlock9_0
def cert177xBucket9 : BT (List (List Nat)) := buildBucketsBT cert177xW cert177xNodes9
lemma cert177xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert177xG 9 xs.toFinset) cert177xBucket9 := buildBucketsBT_of_mem cert177xBlock9_0Mem
lemma cert177xBound : Lower cert177xR cert177xG 10 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,16,18),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,2,18),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert177xBucket9Ok (by decide +kernel)
def cert191xR := varsOf 109
def cert191xG : Nat := 0xfffffffffaf0faf0ffffffffaaa0aaa0fffffffffaf0faf0ffffffffaaa0aaa0
lemma cert191xBound : Lower cert191xR cert191xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert159xBound
def cert192xR := varsOf 79
def cert192xG : Nat := 0xfefcfefcfefcfefceeeceeeceeeceeecfefcfefcfefcfefceeeceeeceeeceeec
lemma cert192xBound : Lower cert192xR cert192xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert159xBound
def cert193xR := varsOf 171
def cert193xG : Nat := 0xffffffffff00ff00ffffffffff00ff00eecceeccaa00aa00eecceeccaa00aa00
lemma cert193xBound : Lower cert193xR cert193xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,32,34)]) (by decide +kernel) cert174xBound
def cert194xR := varsOf 171
def cert194xG : Nat := 0xffffffffffaaffaaffffffffffaaffaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
lemma cert194xBound : Lower cert194xR cert194xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert175xBound
def cert195xR := varsOf 230
def cert195xG : Nat := 0xffffffffffffffffffffffff00000000fcfcfcfcf0f0f0f0cccccccc00000000
lemma cert195xBound : Lower cert195xR cert195xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,64,68)]) (by decide +kernel) cert168xBound
def cert196xR := varsOf 230
def cert196xG : Nat := 0xfffffffffffffffffffffffff0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
lemma cert196xBound : Lower cert196xR cert196xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert168xBound
def cert197xR := varsOf 234
def cert197xG : Nat := 0xffffffffffffffffffffffffff00ff00cccccccc00000000cccccccc00000000
lemma cert197xBound : Lower cert197xR cert197xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,128,192)]) (by decide +kernel) cert175xBound
def cert198xR := varsOf 234
def cert198xG : Nat := 0xffffffffffffffffffffffffff00ff00ffccffccff00ff00ffccffccff00ff00
lemma cert198xBound : Lower cert198xR cert198xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert168xBound
def cert199xR := varsOf 234
def cert199xG : Nat := 0xffffffffffffffffffffffffff00ff00ffffffffffffffffcccccccc00000000
lemma cert199xBound : Lower cert199xR cert199xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert175xBound
def cert201xR : List Nat := varsOf 228
def cert201xG : Nat := 0xffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f00000000000000000
def cert201xPos : List Nat := [68,68,100,100,160,164,192,192]
def cert201xNeg : List Nat := [4,64,36,96,32,36,64,128]
def cert201xMask : Nat := fullMask 8
def cert201xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert201xSteps : List (Nat × Nat × Nat) := []
def cert201xW : BT Decor := buildWiresBT 2 cert201xBase cert201xSteps
def cert201xAutoList : List (List (Nat × Nat)) := [[]]
def cert201xAutos : BT (List (Nat × Nat)) := btOfList 1 cert201xAutoList
lemma cert201xPairs : goodPairs cert201xG cert201xPos cert201xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert201xBaseOk : ∀ x ∈ cert201xBase, faithful cert201xPos cert201xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert201xWOk : btAll (fun x => faithful cert201xPos cert201xNeg x ∧ x.1 < 2^256) cert201xW := buildWiresBT_faithful cert201xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert201xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert201xG = cert201xG) cert201xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert201xSliceList : List (Option (Nat × Nat)) := []
def cert201xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert201xSliceList
lemma cert201xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert201xR cert201xG p.1 p.2) cert201xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert201xR cert201xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert201xEmpty : BT (List (List Nat)) := BT.empty
lemma cert201xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert201xG (3 - 1) xs.toFinset) cert201xEmpty := trivial
def cert201xBlock3_0Specs : List PoolSpec := []
def cert201xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert201xW cert201xR cert201xSlices cert201xBlock3_0Specs
def cert201xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert201xBlock3_0Ok : checkNodesBT cert201xW cert201xG cert201xMask cert201xBlock3_0Pools cert201xAutos cert201xEmpty 3 cert201xBlock3_0 = true := by decide +kernel
lemma cert201xBlock3_0Mem : ∀ ns ∈ cert201xBlock3_0, Impossible cert201xG 3 (nodeValsBT cert201xW ns).toFinset := checkNodesBT_mem (by decide) cert201xPairs cert201xWOk (buildPoolsBT_sound cert201xSlicesOk) cert201xAutosOk cert201xEmptyOk cert201xBlock3_0Ok
def cert201xNodes3 : List NodeSpec := cert201xBlock3_0
def cert201xBucket3 : BT (List (List Nat)) := buildBucketsBT cert201xW cert201xNodes3
lemma cert201xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert201xG 3 xs.toFinset) cert201xBucket3 := buildBucketsBT_of_mem cert201xBlock3_0Mem
lemma cert201xBound : Lower cert201xR cert201xG 4 := lower_of_forestBT (essPairs := [(VAR 2,64,68),(VAR 5,128,160),(VAR 6,4,68),(VAR 7,32,160)]) (by decide +kernel) cert201xBucket3Ok (by decide +kernel)
def cert200xR : List Nat := varsOf 231
def cert200xG : Nat := 0xffffffffffffffffffffffffa0a0a0a0fcfcfcfcf0f0f0f0ececececa0a0a0a0
def cert200xPos : List Nat := [5,5,7,7,34,34,35,35,37,37,38,38,68,68,70,98,98,100,133,133,160,160,161,164,193,194]
def cert200xNeg : List Nat := [1,4,3,6,2,32,3,33,33,36,6,36,4,64,6,66,96,36,129,132,32,128,33,36,129,66]
def cert200xMask : Nat := fullMask 26
def cert200xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x14c03cf,0x14401c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x201ccfc,0x200c45c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x8e7f0f,0x8a5e0a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf38ff0,0xd30ba0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x303f000,0x201a000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x12c0000)]
def cert200xSteps : List (Nat × Nat × Nat) := []
def cert200xW : BT Decor := buildWiresBT 3 cert200xBase cert200xSteps
def cert200xAutoList : List (List (Nat × Nat)) := [[]]
def cert200xAutos : BT (List (Nat × Nat)) := btOfList 1 cert200xAutoList
lemma cert200xPairs : goodPairs cert200xG cert200xPos cert200xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert200xBaseOk : ∀ x ∈ cert200xBase, faithful cert200xPos cert200xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert200xWOk : btAll (fun x => faithful cert200xPos cert200xNeg x ∧ x.1 < 2^256) cert200xW := buildWiresBT_faithful cert200xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert200xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert200xG = cert200xG) cert200xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert200xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 2,4),some (subcubeFast 4 1,4),some (subcubeFast 3 0,4)]
def cert200xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert200xSliceList
lemma cert200xSlice0 : Slice cert200xR cert200xG (subcubeFast 32 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert161xR) (qGoal := cert161xG) (by decide +kernel) cert161xBound
lemma cert200xSlice1 : Slice cert200xR cert200xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert168xR) (qGoal := cert168xG) (by decide +kernel) cert168xBound
lemma cert200xSlice2 : Slice cert200xR cert200xG (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert201xR) (qGoal := cert201xG) (by decide +kernel) cert201xBound
lemma cert200xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert200xR cert200xG p.1 p.2) cert200xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert200xR cert200xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert200xSlice0) (forall_cons (fun _ h => by cases h; exact cert200xSlice1) (forall_cons (fun _ h => by cases h; exact cert200xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert200xEmpty : BT (List (List Nat)) := BT.empty
lemma cert200xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert200xG (6 - 1) xs.toFinset) cert200xEmpty := trivial
def cert200xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert200xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert200xW cert200xR cert200xSlices cert200xBlock6_0Specs
def cert200xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert200xBlock6_0Ok : checkNodesBT cert200xW cert200xG cert200xMask cert200xBlock6_0Pools cert200xAutos cert200xEmpty 6 cert200xBlock6_0 = true := by decide +kernel
lemma cert200xBlock6_0Mem : ∀ ns ∈ cert200xBlock6_0, Impossible cert200xG 6 (nodeValsBT cert200xW ns).toFinset := checkNodesBT_mem (by decide) cert200xPairs cert200xWOk (buildPoolsBT_sound cert200xSlicesOk) cert200xAutosOk cert200xEmptyOk cert200xBlock6_0Ok
def cert200xNodes6 : List NodeSpec := cert200xBlock6_0
def cert200xBucket6 : BT (List (List Nat)) := buildBucketsBT cert200xW cert200xNodes6
lemma cert200xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert200xG 6 xs.toFinset) cert200xBucket6 := buildBucketsBT_of_mem cert200xBlock6_0Mem
lemma cert200xBound : Lower cert200xR cert200xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,32,34),(VAR 2,1,5),(VAR 5,2,34),(VAR 6,4,68),(VAR 7,32,160)]) (by decide +kernel) cert200xBucket6Ok (by decide +kernel)
def cert202xR : List Nat := varsOf 235
def cert202xG : Nat := 0xffffffffffffffffffffffffff00ff00eecceeccaa00aa00eecceeccaa00aa00
def cert202xPos : List Nat := [9,9,11,11,34,34,35,35,41,41,42,42,73,73,98,98,136,136,138,160,161,192,192,193,193,194,194]
def cert202xNeg : List Nat := [1,8,3,10,2,32,3,33,33,40,10,40,65,72,66,96,8,128,10,128,33,64,128,65,129,66,130]
def cert202xMask : Nat := fullMask 27
def cert202xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x19033cf,0x19011c5),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x604ccfc,0x604445c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73f0f,0x52e0a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x18cff0,0x108ba0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert202xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert202xW : BT Decor := buildWiresBT 3 cert202xBase cert202xSteps
def cert202xAutoList : List (List (Nat × Nat)) := [[]]
def cert202xAutos : BT (List (Nat × Nat)) := btOfList 1 cert202xAutoList
lemma cert202xPairs : goodPairs cert202xG cert202xPos cert202xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert202xBaseOk : ∀ x ∈ cert202xBase, faithful cert202xPos cert202xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert202xWOk : btAll (fun x => faithful cert202xPos cert202xNeg x ∧ x.1 < 2^256) cert202xW := buildWiresBT_faithful cert202xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert202xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert202xG = cert202xG) cert202xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert202xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 66 0,4),some (subcubeFast 32 2,4),some (subcubeFast 9 0,4),some (subcubeFast 8 1,4)]
def cert202xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert202xSliceList
lemma cert202xSlice0 : Slice cert202xR cert202xG (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert174xR) (qGoal := cert174xG) (by decide +kernel) cert174xBound
lemma cert202xSlice1 : Slice cert202xR cert202xG (subcubeFast 32 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert162xR) (qGoal := cert162xG) (by decide +kernel) cert162xBound
lemma cert202xSlice2 : Slice cert202xR cert202xG (subcubeFast 9 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert168xR) (qGoal := cert168xG) (by decide +kernel) cert168xBound
lemma cert202xSlice3 : Slice cert202xR cert202xG (subcubeFast 8 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert168xR) (qGoal := cert168xG) (by decide +kernel) cert168xBound
lemma cert202xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert202xR cert202xG p.1 p.2) cert202xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert202xR cert202xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert202xSlice0) (forall_cons (fun _ h => by cases h; exact cert202xSlice1) (forall_cons (fun _ h => by cases h; exact cert202xSlice2) (forall_cons (fun _ h => by cases h; exact cert202xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert202xEmpty : BT (List (List Nat)) := BT.empty
lemma cert202xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert202xG (5 - 1) xs.toFinset) cert202xEmpty := trivial
def cert202xBlock5_0Specs : List PoolSpec := []
def cert202xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert202xW cert202xR cert202xSlices cert202xBlock5_0Specs
def cert202xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert202xBlock5_0Ok : checkNodesBT cert202xW cert202xG cert202xMask cert202xBlock5_0Pools cert202xAutos cert202xEmpty 5 cert202xBlock5_0 = true := by decide +kernel
lemma cert202xBlock5_0Mem : ∀ ns ∈ cert202xBlock5_0, Impossible cert202xG 5 (nodeValsBT cert202xW ns).toFinset := checkNodesBT_mem (by decide) cert202xPairs cert202xWOk (buildPoolsBT_sound cert202xSlicesOk) cert202xAutosOk cert202xEmptyOk cert202xBlock5_0Ok
def cert202xNodes5 : List NodeSpec := cert202xBlock5_0
def cert202xBucket5 : BT (List (List Nat)) := buildBucketsBT cert202xW cert202xNodes5
lemma cert202xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert202xG 5 xs.toFinset) cert202xBucket5 := buildBucketsBT_of_mem cert202xBlock5_0Mem
def cert202xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert202xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert202xW cert202xR cert202xSlices cert202xBlock6_0Specs
def cert202xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert202xBlock6_0Ok : checkNodesBT cert202xW cert202xG cert202xMask cert202xBlock6_0Pools cert202xAutos cert202xBucket5 6 cert202xBlock6_0 = true := by decide +kernel
lemma cert202xBlock6_0Mem : ∀ ns ∈ cert202xBlock6_0, Impossible cert202xG 6 (nodeValsBT cert202xW ns).toFinset := checkNodesBT_mem (by decide) cert202xPairs cert202xWOk (buildPoolsBT_sound cert202xSlicesOk) cert202xAutosOk cert202xBucket5Ok cert202xBlock6_0Ok
def cert202xNodes6 : List NodeSpec := cert202xBlock6_0
def cert202xBucket6 : BT (List (List Nat)) := buildBucketsBT cert202xW cert202xNodes6
lemma cert202xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert202xG 6 xs.toFinset) cert202xBucket6 := buildBucketsBT_of_mem cert202xBlock6_0Mem
lemma cert202xBound : Lower cert202xR cert202xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,32,34),(VAR 3,1,9),(VAR 5,2,34),(VAR 6,128,192),(VAR 7,8,136)]) (by decide +kernel) cert202xBucket6Ok (by decide +kernel)
def cert203xR : List Nat := varsOf 238
def cert203xG : Nat := 0xffffffffffffffffffffffffff00ff00fcfcfcfcf0f0f0f0cccccccc00000000
def cert203xPos : List Nat := [34,34,38,38,42,42,68,68,70,70,76,76,98,98,100,100,136,136,138,138,140,140,160,160,192,192]
def cert203xNeg : List Nat := [2,32,6,36,10,40,4,64,6,66,12,72,66,96,36,96,8,128,10,130,12,132,32,128,64,128]
def cert203xMask : Nat := fullMask 26
def cert203xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc333f,0xc1315),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30cfcc,0x30454c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f0c30,0x150c30),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xc0f03f,0x40e02a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x300ffc0,0x100ba80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ff0000,0x2aa0000)]
def cert203xSteps : List (Nat × Nat × Nat) := [(3,2,5)]
def cert203xW : BT Decor := buildWiresBT 3 cert203xBase cert203xSteps
def cert203xAutoList : List (List (Nat × Nat)) := [[]]
def cert203xAutos : BT (List (Nat × Nat)) := btOfList 1 cert203xAutoList
lemma cert203xPairs : goodPairs cert203xG cert203xPos cert203xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert203xBaseOk : ∀ x ∈ cert203xBase, faithful cert203xPos cert203xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert203xWOk : btAll (fun x => faithful cert203xPos cert203xNeg x ∧ x.1 < 2^256) cert203xW := buildWiresBT_faithful cert203xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert203xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert203xG = cert203xG) cert203xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert203xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 68 0,4),some (subcubeFast 64 4,4),some (subcubeFast 34 0,4),some (subcubeFast 32 2,4),some (subcubeFast 12 0,4)]
def cert203xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert203xSliceList
lemma cert203xSlice0 : Slice cert203xR cert203xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert175xR) (qGoal := cert175xG) (by decide +kernel) cert175xBound
lemma cert203xSlice1 : Slice cert203xR cert203xG (subcubeFast 64 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert175xR) (qGoal := cert175xG) (by decide +kernel) cert175xBound
lemma cert203xSlice2 : Slice cert203xR cert203xG (subcubeFast 34 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert163xR) (qGoal := cert163xG) (by decide +kernel) cert163xBound
lemma cert203xSlice3 : Slice cert203xR cert203xG (subcubeFast 32 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert163xR) (qGoal := cert163xG) (by decide +kernel) cert163xBound
lemma cert203xSlice4 : Slice cert203xR cert203xG (subcubeFast 12 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert168xR) (qGoal := cert168xG) (by decide +kernel) cert168xBound
lemma cert203xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert203xR cert203xG p.1 p.2) cert203xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert203xR cert203xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert203xSlice0) (forall_cons (fun _ h => by cases h; exact cert203xSlice1) (forall_cons (fun _ h => by cases h; exact cert203xSlice2) (forall_cons (fun _ h => by cases h; exact cert203xSlice3) (forall_cons (fun _ h => by cases h; exact cert203xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert203xEmpty : BT (List (List Nat)) := BT.empty
lemma cert203xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert203xG (5 - 1) xs.toFinset) cert203xEmpty := trivial
def cert203xBlock5_0Specs : List PoolSpec := []
def cert203xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert203xW cert203xR cert203xSlices cert203xBlock5_0Specs
def cert203xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert203xBlock5_0Ok : checkNodesBT cert203xW cert203xG cert203xMask cert203xBlock5_0Pools cert203xAutos cert203xEmpty 5 cert203xBlock5_0 = true := by decide +kernel
lemma cert203xBlock5_0Mem : ∀ ns ∈ cert203xBlock5_0, Impossible cert203xG 5 (nodeValsBT cert203xW ns).toFinset := checkNodesBT_mem (by decide) cert203xPairs cert203xWOk (buildPoolsBT_sound cert203xSlicesOk) cert203xAutosOk cert203xEmptyOk cert203xBlock5_0Ok
def cert203xNodes5 : List NodeSpec := cert203xBlock5_0
def cert203xBucket5 : BT (List (List Nat)) := buildBucketsBT cert203xW cert203xNodes5
lemma cert203xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert203xG 5 xs.toFinset) cert203xBucket5 := buildBucketsBT_of_mem cert203xBlock5_0Mem
def cert203xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
def cert203xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert203xW cert203xR cert203xSlices cert203xBlock6_0Specs
def cert203xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert203xBlock6_0Ok : checkNodesBT cert203xW cert203xG cert203xMask cert203xBlock6_0Pools cert203xAutos cert203xBucket5 6 cert203xBlock6_0 = true := by decide +kernel
lemma cert203xBlock6_0Mem : ∀ ns ∈ cert203xBlock6_0, Impossible cert203xG 6 (nodeValsBT cert203xW ns).toFinset := checkNodesBT_mem (by decide) cert203xPairs cert203xWOk (buildPoolsBT_sound cert203xSlicesOk) cert203xAutosOk cert203xBucket5Ok cert203xBlock6_0Ok
def cert203xNodes6 : List NodeSpec := cert203xBlock6_0
def cert203xBucket6 : BT (List (List Nat)) := buildBucketsBT cert203xW cert203xNodes6
lemma cert203xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert203xG 6 xs.toFinset) cert203xBucket6 := buildBucketsBT_of_mem cert203xBlock6_0Mem
lemma cert203xBound : Lower cert203xR cert203xG 7 := lower_of_forestBT (essPairs := [(VAR 1,32,34),(VAR 2,64,68),(VAR 3,128,136),(VAR 5,2,34),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert203xBucket6Ok (by decide +kernel)
def cert190xR : List Nat := varsOf 239
def cert190xG : Nat := 0xffffffffffffffffffffffffffa0ffa0fefcfefcfaf0faf0eeeceeecaaa0aaa0
def cert190xPos : List Nat := [5,5,5,5,5,5,7,7,9,9,9,9,9,9,11,11,13,34,34,35,35,37,37,38,38,41,41,42,42,68,68,68,68,69,70,73,73,75,75,76,76,78,78,98,98,100,105,105,108,108,133,133,133,133,135,135,136,136,136,136,137,138,140,140,142,142,160,161,164,168,192,192,192,192,193,193,195,195,196,200,224]
def cert190xNeg : List Nat := [1,4,12,65,129,132,3,6,1,8,12,65,72,129,3,10,12,2,32,3,33,33,36,6,36,33,40,10,40,4,64,72,132,65,6,65,72,67,74,12,72,14,74,66,96,36,97,104,44,104,1,4,129,132,131,134,0,8,128,132,129,10,12,132,14,134,128,33,36,40,0,64,128,129,65,129,67,131,132,72,96]
def cert190xMask : Nat := fullMask 81
def cert190xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3c0810fcc07a0679ffff,0x3e081054402a02386959),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x300320c01e64199ec0c0,0x300320c00e64088ac0c0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4013c0ff2787e1e100ff,0x4013c8a9228521c104a6),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8023ff03c7f81e01ff00,0x8021620387d09c019604),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1003c0003f8001ffe0000,0x100380003f00017740000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1ffc00003ffffe0000000,0x194800002dd7ac0001808),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x1fffffffc000000000000,0x6b069cf0000100002030)]
def cert190xSteps : List (Nat × Nat × Nat) := [(1,0,2),(1,0,3),(1,0,5),(3,2,9),(3,5,6),(0,2,9),(2,9,6),(1,0,6),(3,3,14),(3,5,14),(3,0,6),(1,17,2),(1,17,5),(1,2,3),(3,0,20),(3,3,6),(0,0,20),(2,20,6),(1,2,5),(1,2,6),(3,3,26),(3,5,26),(3,2,6),(1,29,0),(1,29,3),(1,3,5),(1,3,6),(1,5,6),(1,32,6),(2,32,6),(3,5,33),(1,22,5),(3,3,34),(1,11,3)]
def cert190xW : BT Decor := buildWiresBT 6 cert190xBase cert190xSteps
def cert190xAutoList : List (List (Nat × Nat)) := [[]]
def cert190xAutos : BT (List (Nat × Nat)) := btOfList 1 cert190xAutoList
lemma cert190xPairs : goodPairs cert190xG cert190xPos cert190xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert190xBaseOk : ∀ x ∈ cert190xBase, faithful cert190xPos cert190xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert190xWOk : btAll (fun x => faithful cert190xPos cert190xNeg x ∧ x.1 < 2^256) cert190xW := buildWiresBT_faithful cert190xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert190xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert190xG = cert190xG) cert190xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert190xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,5),some (subcubeFast 128 32,5),some (subcubeFast 68 0,5),some (subcubeFast 64 4,5),some (subcubeFast 34 0,7),some (subcubeFast 32 2,7),some (subcubeFast 9 0,5),some (subcubeFast 8 1,5),some (subcubeFast 5 0,5),some (subcubeFast 4 1,5),some (subcubeFast 1 4,5),some (subcubeFast 64 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7),some (subcubeFast 1 0,7)]
def cert190xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert190xSliceList
lemma cert190xSlice0 : Slice cert190xR cert190xG (subcubeFast 128 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert191xR) (qGoal := cert191xG) (by decide +kernel) cert191xBound
lemma cert190xSlice1 : Slice cert190xR cert190xG (subcubeFast 128 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert192xR) (qGoal := cert192xG) (by decide +kernel) cert192xBound
lemma cert190xSlice2 : Slice cert190xR cert190xG (subcubeFast 68 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert193xR) (qGoal := cert193xG) (by decide +kernel) cert193xBound
lemma cert190xSlice3 : Slice cert190xR cert190xG (subcubeFast 64 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert194xR) (qGoal := cert194xG) (by decide +kernel) cert194xBound
lemma cert190xSlice4 : Slice cert190xR cert190xG (subcubeFast 34 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert158xR) (qGoal := cert158xG) (by decide +kernel) cert158xBound
lemma cert190xSlice5 : Slice cert190xR cert190xG (subcubeFast 32 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert158xR) (qGoal := cert158xG) (by decide +kernel) cert158xBound
lemma cert190xSlice6 : Slice cert190xR cert190xG (subcubeFast 9 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert195xR) (qGoal := cert195xG) (by decide +kernel) cert195xBound
lemma cert190xSlice7 : Slice cert190xR cert190xG (subcubeFast 8 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert196xR) (qGoal := cert196xG) (by decide +kernel) cert196xBound
lemma cert190xSlice8 : Slice cert190xR cert190xG (subcubeFast 5 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert197xR) (qGoal := cert197xG) (by decide +kernel) cert197xBound
lemma cert190xSlice9 : Slice cert190xR cert190xG (subcubeFast 4 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert198xR) (qGoal := cert198xG) (by decide +kernel) cert198xBound
lemma cert190xSlice10 : Slice cert190xR cert190xG (subcubeFast 1 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert199xR) (qGoal := cert199xG) (by decide +kernel) cert199xBound
lemma cert190xSlice11 : Slice cert190xR cert190xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert173xR) (qGoal := cert173xG) (by decide +kernel) cert173xBound
lemma cert190xSlice12 : Slice cert190xR cert190xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert200xR) (qGoal := cert200xG) (by decide +kernel) cert200xBound
lemma cert190xSlice13 : Slice cert190xR cert190xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert202xR) (qGoal := cert202xG) (by decide +kernel) cert202xBound
lemma cert190xSlice14 : Slice cert190xR cert190xG (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert203xR) (qGoal := cert203xG) (by decide +kernel) cert203xBound
lemma cert190xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert190xR cert190xG p.1 p.2) cert190xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert190xR cert190xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert190xSlice0) (forall_cons (fun _ h => by cases h; exact cert190xSlice1) (forall_cons (fun _ h => by cases h; exact cert190xSlice2) (forall_cons (fun _ h => by cases h; exact cert190xSlice3) (forall_cons (fun _ h => by cases h; exact cert190xSlice4) (forall_cons (fun _ h => by cases h; exact cert190xSlice5) (forall_cons (fun _ h => by cases h; exact cert190xSlice6) (forall_cons (fun _ h => by cases h; exact cert190xSlice7) (forall_cons (fun _ h => by cases h; exact cert190xSlice8) (forall_cons (fun _ h => by cases h; exact cert190xSlice9) (forall_cons (fun _ h => by cases h; exact cert190xSlice10) (forall_cons (fun _ h => by cases h; exact cert190xSlice11) (forall_cons (fun _ h => by cases h; exact cert190xSlice12) (forall_cons (fun _ h => by cases h; exact cert190xSlice13) (forall_cons (fun _ h => by cases h; exact cert190xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert190xEmpty : BT (List (List Nat)) := BT.empty
lemma cert190xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert190xG (6 - 1) xs.toFinset) cert190xEmpty := trivial
def cert190xBlock6_0Specs : List PoolSpec := []
def cert190xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert190xW cert190xR cert190xSlices cert190xBlock6_0Specs
def cert190xBlock6_0 : List NodeSpec := [([11,0,1,12,3,4,6],[],[]),([22,23,1,2,4,5,6],[],[])]
lemma cert190xBlock6_0Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock6_0Pools cert190xAutos cert190xEmpty 6 cert190xBlock6_0 = true := by decide +kernel
lemma cert190xBlock6_0Mem : ∀ ns ∈ cert190xBlock6_0, Impossible cert190xG 6 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xEmptyOk cert190xBlock6_0Ok
def cert190xNodes6 : List NodeSpec := cert190xBlock6_0
def cert190xBucket6 : BT (List (List Nat)) := buildBucketsBT cert190xW cert190xNodes6
lemma cert190xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert190xG 6 xs.toFinset) cert190xBucket6 := buildBucketsBT_of_mem cert190xBlock6_0Mem
def cert190xBlock7_0Specs : List PoolSpec := [(8,[]),(6,[]),(5,[(1,3,5),(2,32,6)])]
def cert190xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert190xW cert190xR cert190xSlices cert190xBlock7_0Specs
def cert190xBlock7_0 : List NodeSpec := [([24,0,1,2,3,4,5,6],[0],[]),([13,0,1,2,3,4,5,6],[1],[]),([36,0,1,2,3,4,5,6],[2],[])]
lemma cert190xBlock7_0Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock7_0Pools cert190xAutos cert190xBucket6 7 cert190xBlock7_0 = true := by decide +kernel
lemma cert190xBlock7_0Mem : ∀ ns ∈ cert190xBlock7_0, Impossible cert190xG 7 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket6Ok cert190xBlock7_0Ok
def cert190xBlock7_1Specs : List PoolSpec := [(6,[]),(4,[(1,2,6),(3,5,26)]),(5,[(1,2,6),(3,5,26)])]
def cert190xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert190xW cert190xR cert190xSlices cert190xBlock7_1Specs
def cert190xBlock7_1 : List NodeSpec := [([11,0,1,2,3,4,9,6],[0],[0]),([16,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,4,6],[1,2],[])]
lemma cert190xBlock7_1Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock7_1Pools cert190xAutos cert190xBucket6 7 cert190xBlock7_1 = true := by decide +kernel
lemma cert190xBlock7_1Mem : ∀ ns ∈ cert190xBlock7_1, Impossible cert190xG 7 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket6Ok cert190xBlock7_1Ok
def cert190xBlock7_2Specs : List PoolSpec := [(8,[]),(4,[(1,0,6),(3,3,14)]),(5,[(1,0,6),(3,3,14)])]
def cert190xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert190xW cert190xR cert190xSlices cert190xBlock7_2Specs
def cert190xBlock7_2 : List NodeSpec := [([37,0,1,2,3,4,5,6],[],[]),([22,0,1,2,20,4,5,6],[0],[0]),([15,0,1,2,4,5,6],[1,2],[])]
lemma cert190xBlock7_2Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock7_2Pools cert190xAutos cert190xBucket6 7 cert190xBlock7_2 = true := by decide +kernel
lemma cert190xBlock7_2Mem : ∀ ns ∈ cert190xBlock7_2, Impossible cert190xG 7 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket6Ok cert190xBlock7_2Ok
def cert190xBlock7_3Specs : List PoolSpec := [(4,[(1,0,5),(3,2,9)]),(5,[(1,0,5),(3,2,9)])]
def cert190xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert190xW cert190xR cert190xSlices cert190xBlock7_3Specs
def cert190xBlock7_3 : List NodeSpec := [([27,0,1,2,3,4,5,6],[],[]),([39,0,1,2,3,4,5,6],[],[]),([10,0,1,3,4,5,6],[0,1],[])]
lemma cert190xBlock7_3Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock7_3Pools cert190xAutos cert190xBucket6 7 cert190xBlock7_3 = true := by decide +kernel
lemma cert190xBlock7_3Mem : ∀ ns ∈ cert190xBlock7_3, Impossible cert190xG 7 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket6Ok cert190xBlock7_3Ok
def cert190xBlock7_4Specs : List PoolSpec := [(4,[(1,2,3),(3,0,20)]),(5,[(1,2,3),(3,0,20)])]
def cert190xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert190xW cert190xR cert190xSlices cert190xBlock7_4Specs
def cert190xBlock7_4 : List NodeSpec := [([21,1,2,3,4,5,6],[0,1],[]),([0,1,2,3,40,4,5,6],[],[]),([0,1,2,3,31,4,5,6],[],[])]
lemma cert190xBlock7_4Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock7_4Pools cert190xAutos cert190xBucket6 7 cert190xBlock7_4 = true := by decide +kernel
lemma cert190xBlock7_4Mem : ∀ ns ∈ cert190xBlock7_4, Impossible cert190xG 7 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket6Ok cert190xBlock7_4Ok
def cert190xBlock7_5Specs : List PoolSpec := []
def cert190xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert190xW cert190xR cert190xSlices cert190xBlock7_5Specs
def cert190xBlock7_5 : List NodeSpec := [([0,1,2,3,4,5,38,6],[],[]),([0,1,2,3,4,5,19,6],[],[]),([0,1,2,3,4,5,6,35],[],[])]
lemma cert190xBlock7_5Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock7_5Pools cert190xAutos cert190xBucket6 7 cert190xBlock7_5 = true := by decide +kernel
lemma cert190xBlock7_5Mem : ∀ ns ∈ cert190xBlock7_5, Impossible cert190xG 7 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket6Ok cert190xBlock7_5Ok
def cert190xBlock7_6Specs : List PoolSpec := [(0,[]),(1,[])]
def cert190xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert190xW cert190xR cert190xSlices cert190xBlock7_6Specs
def cert190xBlock7_6 : List NodeSpec := [([0,1,2,3,4,32,6,34],[0],[]),([0,1,2,4,5,32,6,33],[0],[]),([0,1,18,3,4,5,6],[1],[])]
lemma cert190xBlock7_6Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock7_6Pools cert190xAutos cert190xBucket6 7 cert190xBlock7_6 = true := by decide +kernel
lemma cert190xBlock7_6Mem : ∀ ns ∈ cert190xBlock7_6, Impossible cert190xG 7 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket6Ok cert190xBlock7_6Ok
def cert190xBlock7_7Specs : List PoolSpec := [(1,[])]
def cert190xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert190xW cert190xR cert190xSlices cert190xBlock7_7Specs
def cert190xBlock7_7 : List NodeSpec := [([30,1,2,3,4,5,6],[0],[])]
lemma cert190xBlock7_7Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock7_7Pools cert190xAutos cert190xBucket6 7 cert190xBlock7_7 = true := by decide +kernel
lemma cert190xBlock7_7Mem : ∀ ns ∈ cert190xBlock7_7, Impossible cert190xG 7 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket6Ok cert190xBlock7_7Ok
def cert190xNodes7 : List NodeSpec := cert190xBlock7_0 ++ cert190xBlock7_1 ++ cert190xBlock7_2 ++ cert190xBlock7_3 ++ cert190xBlock7_4 ++ cert190xBlock7_5 ++ cert190xBlock7_6 ++ cert190xBlock7_7
def cert190xBucket7 : BT (List (List Nat)) := buildBucketsBT cert190xW cert190xNodes7
lemma cert190xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert190xG 7 xs.toFinset) cert190xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert190xBlock7_0Mem cert190xBlock7_1Mem) cert190xBlock7_2Mem) cert190xBlock7_3Mem) cert190xBlock7_4Mem) cert190xBlock7_5Mem) cert190xBlock7_6Mem) cert190xBlock7_7Mem)
def cert190xBlock8_0Specs : List PoolSpec := [(3,[]),(9,[]),(6,[]),(7,[]),(11,[]),(14,[]),(12,[]),(1,[]),(5,[]),(10,[]),(2,[]),(4,[(3,2,6)]),(4,[(3,3,6)]),(14,[(3,3,6)]),(4,[(3,5,6)]),(13,[(3,5,6)])]
def cert190xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert190xW cert190xR cert190xSlices cert190xBlock8_0Specs
def cert190xBlock8_0 : List NodeSpec := [([11,0,1,2,3,4,5,6],[0,1,2,4,7,8,14,15],[0]),([22,0,1,2,3,4,5,6],[3,6,7,8,9,10,12,13],[0]),([29,0,1,2,3,4,5,6],[0,2,5,7,8,9,11],[0])]
lemma cert190xBlock8_0Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock8_0Pools cert190xAutos cert190xBucket7 8 cert190xBlock8_0 = true := by decide +kernel
lemma cert190xBlock8_0Mem : ∀ ns ∈ cert190xBlock8_0, Impossible cert190xG 8 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket7Ok cert190xBlock8_0Ok
def cert190xBlock8_1Specs : List PoolSpec := [(3,[]),(8,[]),(4,[(1,0,2)]),(5,[(1,0,2)]),(9,[]),(6,[]),(4,[(1,0,3)]),(5,[(1,0,3)]),(7,[]),(13,[]),(1,[]),(4,[(3,0,6)]),(5,[])]
def cert190xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert190xW cert190xR cert190xSlices cert190xBlock8_1Specs
def cert190xBlock8_1 : List NodeSpec := [([17,0,1,2,3,4,5,6],[0,4,8,9,10,11,12],[0]),([0,1,2,7,3,4,5,6],[0,1,2,3],[]),([0,1,2,3,8,4,5,6],[4,5,6,7],[])]
lemma cert190xBlock8_1Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock8_1Pools cert190xAutos cert190xBucket7 8 cert190xBlock8_1 = true := by decide +kernel
lemma cert190xBlock8_1Mem : ∀ ns ∈ cert190xBlock8_1, Impossible cert190xG 8 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket7Ok cert190xBlock8_1Ok
def cert190xBlock8_2Specs : List PoolSpec := [(3,[]),(9,[]),(4,[(1,0,5)]),(7,[]),(11,[]),(0,[]),(13,[]),(14,[]),(5,[(1,0,5)]),(12,[]),(4,[(1,2,3)]),(10,[]),(5,[(1,2,3)]),(2,[]),(4,[(1,2,5)]),(5,[(1,2,5)])]
def cert190xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert190xW cert190xR cert190xSlices cert190xBlock8_2Specs
def cert190xBlock8_2 : List NodeSpec := [([0,1,2,3,20,4,5,6],[0,5,6,7,9,10,11,12],[0]),([0,1,2,3,4,5,9,6],[1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,5,25,6],[11,13,14,15],[])]
lemma cert190xBlock8_2Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock8_2Pools cert190xAutos cert190xBucket7 8 cert190xBlock8_2 = true := by decide +kernel
lemma cert190xBlock8_2Mem : ∀ ns ∈ cert190xBlock8_2, Impossible cert190xG 8 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket7Ok cert190xBlock8_2Ok
def cert190xBlock8_3Specs : List PoolSpec := [(3,[]),(8,[]),(9,[]),(6,[]),(7,[]),(11,[]),(0,[]),(13,[]),(14,[]),(4,[(1,0,6)]),(12,[]),(5,[(1,0,6)]),(10,[]),(4,[(1,2,6)]),(5,[(1,2,6)]),(4,[(1,3,5)]),(5,[(1,3,5)]),(13,[(1,3,5)]),(14,[(1,3,5)])]
def cert190xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert190xW cert190xR cert190xSlices cert190xBlock8_3Specs
def cert190xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,32,6],[0,1,4,5,6,10,15,16,17,18],[0]),([0,1,2,3,4,5,6,14],[0,2,4,8,9,10,11],[0]),([0,1,2,3,4,5,6,26],[0,3,5,7,12,13,14],[0])]
lemma cert190xBlock8_3Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock8_3Pools cert190xAutos cert190xBucket7 8 cert190xBlock8_3 = true := by decide +kernel
lemma cert190xBlock8_3Mem : ∀ ns ∈ cert190xBlock8_3, Impossible cert190xG 8 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket7Ok cert190xBlock8_3Ok
def cert190xBlock8_4Specs : List PoolSpec := [(3,[]),(9,[]),(6,[]),(7,[]),(11,[]),(0,[]),(12,[]),(10,[]),(2,[]),(4,[(1,3,6)]),(5,[(1,3,6)]),(4,[(1,5,6)]),(5,[(1,5,6)])]
def cert190xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert190xW cert190xR cert190xSlices cert190xBlock8_4Specs
def cert190xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,33],[3,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,34],[0,1,2,4,5,11,12],[0])]
lemma cert190xBlock8_4Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock8_4Pools cert190xAutos cert190xBucket7 8 cert190xBlock8_4 = true := by decide +kernel
lemma cert190xBlock8_4Mem : ∀ ns ∈ cert190xBlock8_4, Impossible cert190xG 8 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket7Ok cert190xBlock8_4Ok
def cert190xNodes8 : List NodeSpec := cert190xBlock8_0 ++ cert190xBlock8_1 ++ cert190xBlock8_2 ++ cert190xBlock8_3 ++ cert190xBlock8_4
def cert190xBucket8 : BT (List (List Nat)) := buildBucketsBT cert190xW cert190xNodes8
lemma cert190xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert190xG 8 xs.toFinset) cert190xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert190xBlock8_0Mem cert190xBlock8_1Mem) cert190xBlock8_2Mem) cert190xBlock8_3Mem) cert190xBlock8_4Mem)
def cert190xBlock9_0Specs : List PoolSpec := [(11,[]),(13,[]),(14,[]),(12,[]),(5,[]),(4,[])]
def cert190xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert190xW cert190xR cert190xSlices cert190xBlock9_0Specs
def cert190xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert190xBlock9_0Ok : checkNodesBT cert190xW cert190xG cert190xMask cert190xBlock9_0Pools cert190xAutos cert190xBucket8 9 cert190xBlock9_0 = true := by decide +kernel
lemma cert190xBlock9_0Mem : ∀ ns ∈ cert190xBlock9_0, Impossible cert190xG 9 (nodeValsBT cert190xW ns).toFinset := checkNodesBT_mem (by decide) cert190xPairs cert190xWOk (buildPoolsBT_sound cert190xSlicesOk) cert190xAutosOk cert190xBucket8Ok cert190xBlock9_0Ok
def cert190xNodes9 : List NodeSpec := cert190xBlock9_0
def cert190xBucket9 : BT (List (List Nat)) := buildBucketsBT cert190xW cert190xNodes9
lemma cert190xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert190xG 9 xs.toFinset) cert190xBucket9 := buildBucketsBT_of_mem cert190xBlock9_0Mem
lemma cert190xBound : Lower cert190xR cert190xG 10 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,32,34),(VAR 2,1,5),(VAR 3,1,9),(VAR 5,2,34),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert190xBucket9Ok (by decide +kernel)
def cert205xR := varsOf 87
def cert205xG : Nat := 0xfffffcfcfffffcfcececececececececfffffcfcfffffcfcecececececececec
lemma cert205xBound : Lower cert205xR cert205xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert170xBound
def cert206xR := varsOf 179
def cert206xG : Nat := 0xffffffffeeeeaaaaffffffffeeeeaaaaeeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaa
lemma cert206xBound : Lower cert206xR cert206xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert166xBound
def cert207xR := varsOf 213
def cert207xG : Nat := 0xffffffffffffffffa0a0a0a0a0a0a0a0fffff0f0fffff0f0a0a0a0a0a0a0a0a0
lemma cert207xBound : Lower cert207xR cert207xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,64,192)]) (by decide +kernel) cert170xBound
def cert208xR := varsOf 213
def cert208xG : Nat := 0xffffffffffffffffffffa0a0ffffa0a0fffff0f0fffff0f0ffffa0a0ffffa0a0
lemma cert208xBound : Lower cert208xR cert208xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert161xBound
def cert209xR := varsOf 229
def cert209xG : Nat := 0xffffffffffffffffffffffffa0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
lemma cert209xBound : Lower cert209xR cert209xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,128,160)]) (by decide +kernel) cert161xBound
def cert210xR := varsOf 229
def cert210xG : Nat := 0xffffffffffffffffffffffffa0a0a0a0fffffffff0f0f0f0ffffffffa0a0a0a0
lemma cert210xBound : Lower cert210xR cert210xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert161xBound
def cert211xR := varsOf 213
def cert211xG : Nat := 0xfffffffffffffffffffffffffffffffffffff0f0fffff0f0a0a0a0a0a0a0a0a0
lemma cert211xBound : Lower cert211xR cert211xG 5 := lift_of (z := 128) (o := 0) (essPairs := [(VAR 7,0,128)]) (by decide +kernel) cert170xBound
def cert212xR : List Nat := varsOf 245
def cert212xG : Nat := 0xffffffffffffffffffffffffa0a0a0a0fffff0f0fffff0f0a0a0a0a0a0a0a0a0
def cert212xPos : List Nat := [5,5,21,21,37,37,68,68,80,80,81,81,112,112,133,133,160,160,161,161,164,164,176,176,192,192]
def cert212xNeg : List Nat := [1,4,17,20,33,36,4,64,16,64,17,65,48,96,129,132,32,128,33,129,36,132,48,144,64,128]
def cert212xMask : Nat := fullMask 26
def cert212xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xccc3f,0xc4c15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30c0ff,0x30806a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc03f0c,0xc0150c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xff3030,0x553030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3003fc0,0x1002a80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc000,0x2aac000)]
def cert212xSteps : List (Nat × Nat × Nat) := [(3,2,4)]
def cert212xW : BT Decor := buildWiresBT 3 cert212xBase cert212xSteps
def cert212xAutoList : List (List (Nat × Nat)) := [[]]
def cert212xAutos : BT (List (Nat × Nat)) := btOfList 1 cert212xAutoList
lemma cert212xPairs : goodPairs cert212xG cert212xPos cert212xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert212xBaseOk : ∀ x ∈ cert212xBase, faithful cert212xPos cert212xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert212xWOk : btAll (fun x => faithful cert212xPos cert212xNeg x ∧ x.1 < 2^256) cert212xW := buildWiresBT_faithful cert212xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert212xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert212xG = cert212xG) cert212xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert212xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,4),some (subcubeFast 128 32,4),some (subcubeFast 48 0,4),some (subcubeFast 5 0,4),some (subcubeFast 4 1,4)]
def cert212xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert212xSliceList
lemma cert212xSlice0 : Slice cert212xR cert212xG (subcubeFast 160 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert170xR) (qGoal := cert170xG) (by decide +kernel) cert170xBound
lemma cert212xSlice1 : Slice cert212xR cert212xG (subcubeFast 128 32) 4 := slice_fast_direct (zDead := 0) (qRoots := cert170xR) (qGoal := cert170xG) (by decide +kernel) cert170xBound
lemma cert212xSlice2 : Slice cert212xR cert212xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert161xR) (qGoal := cert161xG) (by decide +kernel) cert161xBound
lemma cert212xSlice3 : Slice cert212xR cert212xG (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert212xSlice4 : Slice cert212xR cert212xG (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert212xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert212xR cert212xG p.1 p.2) cert212xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert212xR cert212xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert212xSlice0) (forall_cons (fun _ h => by cases h; exact cert212xSlice1) (forall_cons (fun _ h => by cases h; exact cert212xSlice2) (forall_cons (fun _ h => by cases h; exact cert212xSlice3) (forall_cons (fun _ h => by cases h; exact cert212xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert212xEmpty : BT (List (List Nat)) := BT.empty
lemma cert212xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert212xG (5 - 1) xs.toFinset) cert212xEmpty := trivial
def cert212xBlock5_0Specs : List PoolSpec := []
def cert212xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert212xW cert212xR cert212xSlices cert212xBlock5_0Specs
def cert212xBlock5_0 : List NodeSpec := [([6,0,1,3,4,5],[],[])]
lemma cert212xBlock5_0Ok : checkNodesBT cert212xW cert212xG cert212xMask cert212xBlock5_0Pools cert212xAutos cert212xEmpty 5 cert212xBlock5_0 = true := by decide +kernel
lemma cert212xBlock5_0Mem : ∀ ns ∈ cert212xBlock5_0, Impossible cert212xG 5 (nodeValsBT cert212xW ns).toFinset := checkNodesBT_mem (by decide) cert212xPairs cert212xWOk (buildPoolsBT_sound cert212xSlicesOk) cert212xAutosOk cert212xEmptyOk cert212xBlock5_0Ok
def cert212xNodes5 : List NodeSpec := cert212xBlock5_0
def cert212xBucket5 : BT (List (List Nat)) := buildBucketsBT cert212xW cert212xNodes5
lemma cert212xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert212xG 5 xs.toFinset) cert212xBucket5 := buildBucketsBT_of_mem cert212xBlock5_0Mem
def cert212xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert212xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert212xW cert212xR cert212xSlices cert212xBlock6_0Specs
def cert212xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert212xBlock6_0Ok : checkNodesBT cert212xW cert212xG cert212xMask cert212xBlock6_0Pools cert212xAutos cert212xBucket5 6 cert212xBlock6_0 = true := by decide +kernel
lemma cert212xBlock6_0Mem : ∀ ns ∈ cert212xBlock6_0, Impossible cert212xG 6 (nodeValsBT cert212xW ns).toFinset := checkNodesBT_mem (by decide) cert212xPairs cert212xWOk (buildPoolsBT_sound cert212xSlicesOk) cert212xAutosOk cert212xBucket5Ok cert212xBlock6_0Ok
def cert212xNodes6 : List NodeSpec := cert212xBlock6_0
def cert212xBucket6 : BT (List (List Nat)) := buildBucketsBT cert212xW cert212xNodes6
lemma cert212xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert212xG 6 xs.toFinset) cert212xBucket6 := buildBucketsBT_of_mem cert212xBlock6_0Mem
lemma cert212xBound : Lower cert212xR cert212xG 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,64,80),(VAR 5,128,160),(VAR 6,4,68),(VAR 7,32,160)]) (by decide +kernel) cert212xBucket6Ok (by decide +kernel)
def cert204xR : List Nat := varsOf 247
def cert204xG : Nat := 0xffffffffffffffffffffffffececa0a0fffffcfcfffff0f0ececececececa0a0
def cert204xPos : List Nat := [5,5,7,7,18,18,18,18,18,18,19,19,21,21,22,22,34,34,34,34,34,35,35,37,37,38,38,50,68,68,68,68,70,70,80,80,80,81,82,84,98,98,98,99,99,100,112,112,113,113,133,133,146,146,147,147,150,150,160,160,161,162,164,176,176,177,177,180,180,192,192,192,192,194,195,195,196,208,224]
def cert204xNeg : List Nat := [1,4,3,6,2,16,48,66,130,144,3,17,17,20,6,20,2,32,48,66,130,3,33,33,36,6,36,48,4,6,64,132,4,6,0,64,96,17,66,20,2,66,96,67,97,36,48,96,49,97,129,132,130,144,131,145,134,148,32,128,33,130,36,48,144,49,145,52,148,0,64,66,128,66,67,131,132,144,96]
def cert204xMask : Nat := fullMask 79
def cert204xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc0610cf182001e03c0f,0xc0610c7182000e01c05),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xe0023f01f430e7fcffc,0xe8021500b422239459c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1018430c2083f780f00f,0x101843082083b700e00a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x201f83f3c0fc0800fff0,0x201f82a140a00804ba60),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x401ffc03ff000fff0000,0x400ad403f4100dc60040),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7fe00003fffff0000000,0x46c000029e5840080080),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ffffffc000000000000,0x39152bfc000080100300)]
def cert204xSteps : List (Nat × Nat × Nat) := [(1,1,3),(1,1,4),(1,1,5),(3,3,9),(2,9,6),(3,1,5),(1,12,4),(1,12,6),(1,1,6),(3,4,15),(2,5,6),(0,4,15),(3,5,15),(1,3,4),(3,1,20),(3,3,5),(0,1,20),(2,20,5),(1,3,5),(1,3,6),(1,25,6),(2,25,6),(1,22,6),(1,5,6),(3,5,26),(1,4,5),(3,3,32),(2,32,6),(3,4,5),(1,35,1),(1,35,3),(1,4,6),(3,3,30),(1,17,3)]
def cert204xW : BT Decor := buildWiresBT 6 cert204xBase cert204xSteps
def cert204xAutoList : List (List (Nat × Nat)) := [[]]
def cert204xAutos : BT (List (Nat × Nat)) := btOfList 1 cert204xAutoList
lemma cert204xPairs : goodPairs cert204xG cert204xPos cert204xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert204xBaseOk : ∀ x ∈ cert204xBase, faithful cert204xPos cert204xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert204xWOk : btAll (fun x => faithful cert204xPos cert204xNeg x ∧ x.1 < 2^256) cert204xW := buildWiresBT_faithful cert204xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert204xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert204xG = cert204xG) cert204xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert204xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 160 0,5),some (subcubeFast 128 32,5),some (subcubeFast 64 4,5),some (subcubeFast 34 0,5),some (subcubeFast 32 2,5),some (subcubeFast 18 0,5),some (subcubeFast 16 2,5),some (subcubeFast 5 0,7),some (subcubeFast 4 1,7),some (subcubeFast 2 32,5),some (subcubeFast 128 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 2 0,7)]
def cert204xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert204xSliceList
lemma cert204xSlice0 : Slice cert204xR cert204xG (subcubeFast 160 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert178xR) (qGoal := cert178xG) (by decide +kernel) cert178xBound
lemma cert204xSlice1 : Slice cert204xR cert204xG (subcubeFast 128 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert205xR) (qGoal := cert205xG) (by decide +kernel) cert205xBound
lemma cert204xSlice2 : Slice cert204xR cert204xG (subcubeFast 64 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert206xR) (qGoal := cert206xG) (by decide +kernel) cert206xBound
lemma cert204xSlice3 : Slice cert204xR cert204xG (subcubeFast 34 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert207xR) (qGoal := cert207xG) (by decide +kernel) cert207xBound
lemma cert204xSlice4 : Slice cert204xR cert204xG (subcubeFast 32 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert208xR) (qGoal := cert208xG) (by decide +kernel) cert208xBound
lemma cert204xSlice5 : Slice cert204xR cert204xG (subcubeFast 18 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert209xR) (qGoal := cert209xG) (by decide +kernel) cert209xBound
lemma cert204xSlice6 : Slice cert204xR cert204xG (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert210xR) (qGoal := cert210xG) (by decide +kernel) cert210xBound
lemma cert204xSlice7 : Slice cert204xR cert204xG (subcubeFast 5 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert164xR) (qGoal := cert164xG) (by decide +kernel) cert164xBound
lemma cert204xSlice8 : Slice cert204xR cert204xG (subcubeFast 4 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert164xR) (qGoal := cert164xG) (by decide +kernel) cert164xBound
lemma cert204xSlice9 : Slice cert204xR cert204xG (subcubeFast 2 32) 5 := slice_fast_direct (zDead := 0) (qRoots := cert211xR) (qGoal := cert211xG) (by decide +kernel) cert211xBound
lemma cert204xSlice10 : Slice cert204xR cert204xG (subcubeFast 128 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert172xR) (qGoal := cert172xG) (by decide +kernel) cert172xBound
lemma cert204xSlice11 : Slice cert204xR cert204xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert186xR) (qGoal := cert186xG) (by decide +kernel) cert186xBound
lemma cert204xSlice12 : Slice cert204xR cert204xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert200xR) (qGoal := cert200xG) (by decide +kernel) cert200xBound
lemma cert204xSlice13 : Slice cert204xR cert204xG (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert212xR) (qGoal := cert212xG) (by decide +kernel) cert212xBound
lemma cert204xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert204xR cert204xG p.1 p.2) cert204xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert204xR cert204xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert204xSlice0) (forall_cons (fun _ h => by cases h; exact cert204xSlice1) (forall_cons (fun _ h => by cases h; exact cert204xSlice2) (forall_cons (fun _ h => by cases h; exact cert204xSlice3) (forall_cons (fun _ h => by cases h; exact cert204xSlice4) (forall_cons (fun _ h => by cases h; exact cert204xSlice5) (forall_cons (fun _ h => by cases h; exact cert204xSlice6) (forall_cons (fun _ h => by cases h; exact cert204xSlice7) (forall_cons (fun _ h => by cases h; exact cert204xSlice8) (forall_cons (fun _ h => by cases h; exact cert204xSlice9) (forall_cons (fun _ h => by cases h; exact cert204xSlice10) (forall_cons (fun _ h => by cases h; exact cert204xSlice11) (forall_cons (fun _ h => by cases h; exact cert204xSlice12) (forall_cons (fun _ h => by cases h; exact cert204xSlice13) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))
def cert204xEmpty : BT (List (List Nat)) := BT.empty
lemma cert204xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert204xG (6 - 1) xs.toFinset) cert204xEmpty := trivial
def cert204xBlock6_0Specs : List PoolSpec := []
def cert204xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert204xW cert204xR cert204xSlices cert204xBlock6_0Specs
def cert204xBlock6_0 : List NodeSpec := [([17,0,1,2,3,18,5],[],[]),([22,0,23,2,4,5,6],[],[])]
lemma cert204xBlock6_0Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock6_0Pools cert204xAutos cert204xEmpty 6 cert204xBlock6_0 = true := by decide +kernel
lemma cert204xBlock6_0Mem : ∀ ns ∈ cert204xBlock6_0, Impossible cert204xG 6 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xEmptyOk cert204xBlock6_0Ok
def cert204xNodes6 : List NodeSpec := cert204xBlock6_0
def cert204xBucket6 : BT (List (List Nat)) := buildBucketsBT cert204xW cert204xNodes6
lemma cert204xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert204xG 6 xs.toFinset) cert204xBucket6 := buildBucketsBT_of_mem cert204xBlock6_0Mem
def cert204xBlock7_0Specs : List PoolSpec := [(3,[])]
def cert204xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert204xW cert204xR cert204xSlices cert204xBlock7_0Specs
def cert204xBlock7_0 : List NodeSpec := [([17,0,1,2,3,4,5,15],[0],[0]),([11,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,4,5,6],[],[])]
lemma cert204xBlock7_0Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock7_0Pools cert204xAutos cert204xBucket6 7 cert204xBlock7_0 = true := by decide +kernel
lemma cert204xBlock7_0Mem : ∀ ns ∈ cert204xBlock7_0, Impossible cert204xG 7 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket6Ok cert204xBlock7_0Ok
def cert204xBlock7_1Specs : List PoolSpec := [(3,[]),(7,[(1,4,5),(2,32,6)]),(8,[(1,4,5),(2,32,6)])]
def cert204xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert204xW cert204xR cert204xSlices cert204xBlock7_1Specs
def cert204xBlock7_1 : List NodeSpec := [([34,0,1,2,3,4,5],[1,2],[]),([24,0,1,2,3,4,5,6],[0],[]),([19,0,1,2,3,4,5,6],[0],[])]
lemma cert204xBlock7_1Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock7_1Pools cert204xAutos cert204xBucket6 7 cert204xBlock7_1 = true := by decide +kernel
lemma cert204xBlock7_1Mem : ∀ ns ∈ cert204xBlock7_1, Impossible cert204xG 7 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket6Ok cert204xBlock7_1Ok
def cert204xBlock7_2Specs : List PoolSpec := [(3,[]),(7,[(1,1,6),(3,4,15)]),(8,[(1,1,6),(3,4,15)]),(8,[(1,3,6),(3,5,26)])]
def cert204xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert204xW cert204xR cert204xSlices cert204xBlock7_2Specs
def cert204xBlock7_2 : List NodeSpec := [([31,0,1,2,3,4,5,6],[3],[]),([16,0,1,2,3,5,6],[1,2],[]),([22,0,1,2,4,20,5,6],[0],[0])]
lemma cert204xBlock7_2Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock7_2Pools cert204xAutos cert204xBucket6 7 cert204xBlock7_2 = true := by decide +kernel
lemma cert204xBlock7_2Mem : ∀ ns ∈ cert204xBlock7_2, Impossible cert204xG 7 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket6Ok cert204xBlock7_2Ok
def cert204xBlock7_3Specs : List PoolSpec := [(7,[(1,1,5),(3,3,9)]),(8,[(1,1,5),(3,3,9)])]
def cert204xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert204xW cert204xR cert204xSlices cert204xBlock7_3Specs
def cert204xBlock7_3 : List NodeSpec := [([10,0,1,2,4,5,6],[0,1],[]),([33,0,1,2,3,4,5,6],[],[]),([39,0,1,2,3,4,5,6],[],[])]
lemma cert204xBlock7_3Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock7_3Pools cert204xAutos cert204xBucket6 7 cert204xBlock7_3 = true := by decide +kernel
lemma cert204xBlock7_3Mem : ∀ ns ∈ cert204xBlock7_3, Impossible cert204xG 7 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket6Ok cert204xBlock7_3Ok
def cert204xBlock7_4Specs : List PoolSpec := [(7,[(1,3,4),(3,1,20)]),(8,[(1,3,4),(3,1,20)])]
def cert204xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert204xW cert204xR cert204xSlices cert204xBlock7_4Specs
def cert204xBlock7_4 : List NodeSpec := [([21,0,2,3,4,5,6],[0,1],[]),([0,1,2,3,40,4,5,6],[],[]),([0,1,2,3,37,4,5,6],[],[])]
lemma cert204xBlock7_4Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock7_4Pools cert204xAutos cert204xBucket6 7 cert204xBlock7_4 = true := by decide +kernel
lemma cert204xBlock7_4Mem : ∀ ns ∈ cert204xBlock7_4, Impossible cert204xG 7 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket6Ok cert204xBlock7_4Ok
def cert204xBlock7_5Specs : List PoolSpec := []
def cert204xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert204xW cert204xR cert204xSlices cert204xBlock7_5Specs
def cert204xBlock7_5 : List NodeSpec := [([0,1,2,3,4,5,6,29],[],[]),([0,1,2,3,4,5,6,14],[],[]),([0,1,2,3,4,5,6,27],[],[])]
lemma cert204xBlock7_5Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock7_5Pools cert204xAutos cert204xBucket6 7 cert204xBlock7_5 = true := by decide +kernel
lemma cert204xBlock7_5Mem : ∀ ns ∈ cert204xBlock7_5, Impossible cert204xG 7 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket6Ok cert204xBlock7_5Ok
def cert204xBlock7_6Specs : List PoolSpec := [(1,[]),(2,[])]
def cert204xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert204xW cert204xR cert204xSlices cert204xBlock7_6Specs
def cert204xBlock7_6 : List NodeSpec := [([0,1,2,3,4,5,26,30],[1],[]),([0,1,2,3,13,5,6],[1],[]),([0,1,2,4,5,25,6,26],[0],[])]
lemma cert204xBlock7_6Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock7_6Pools cert204xAutos cert204xBucket6 7 cert204xBlock7_6 = true := by decide +kernel
lemma cert204xBlock7_6Mem : ∀ ns ∈ cert204xBlock7_6, Impossible cert204xG 7 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket6Ok cert204xBlock7_6Ok
def cert204xBlock7_7Specs : List PoolSpec := [(2,[])]
def cert204xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert204xW cert204xR cert204xSlices cert204xBlock7_7Specs
def cert204xBlock7_7 : List NodeSpec := [([0,36,2,3,4,5,6],[0],[])]
lemma cert204xBlock7_7Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock7_7Pools cert204xAutos cert204xBucket6 7 cert204xBlock7_7 = true := by decide +kernel
lemma cert204xBlock7_7Mem : ∀ ns ∈ cert204xBlock7_7, Impossible cert204xG 7 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket6Ok cert204xBlock7_7Ok
def cert204xNodes7 : List NodeSpec := cert204xBlock7_0 ++ cert204xBlock7_1 ++ cert204xBlock7_2 ++ cert204xBlock7_3 ++ cert204xBlock7_4 ++ cert204xBlock7_5 ++ cert204xBlock7_6 ++ cert204xBlock7_7
def cert204xBucket7 : BT (List (List Nat)) := buildBucketsBT cert204xW cert204xNodes7
lemma cert204xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert204xG 7 xs.toFinset) cert204xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert204xBlock7_0Mem cert204xBlock7_1Mem) cert204xBlock7_2Mem) cert204xBlock7_3Mem) cert204xBlock7_4Mem) cert204xBlock7_5Mem) cert204xBlock7_6Mem) cert204xBlock7_7Mem)
def cert204xBlock8_0Specs : List PoolSpec := [(5,[]),(1,[]),(3,[]),(6,[]),(13,[]),(12,[]),(2,[]),(8,[]),(10,[]),(9,[]),(7,[(3,3,5)]),(13,[(3,3,5)]),(7,[(3,4,5)]),(7,[(2,5,6)]),(11,[(2,5,6)])]
def cert204xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert204xW cert204xR cert204xSlices cert204xBlock8_0Specs
def cert204xBlock8_0 : List NodeSpec := [([17,0,1,2,3,4,5,6],[1,2,3,6,7,8,13,14],[0]),([35,0,1,2,3,4,5,6],[0,1,4,6,7,9,12],[0]),([22,0,1,2,3,4,5,6],[1,2,3,5,6,7,10,11],[0])]
lemma cert204xBlock8_0Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock8_0Pools cert204xAutos cert204xBucket7 8 cert204xBlock8_0 = true := by decide +kernel
lemma cert204xBlock8_0Mem : ∀ ns ∈ cert204xBlock8_0, Impossible cert204xG 8 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket7Ok cert204xBlock8_0Ok
def cert204xBlock8_1Specs : List PoolSpec := [(4,[]),(5,[]),(7,[(1,1,3)]),(8,[(1,1,3)]),(1,[]),(3,[]),(7,[(1,1,4)]),(8,[(1,1,4)]),(6,[]),(2,[]),(7,[(3,1,5)]),(8,[]),(11,[])]
def cert204xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert204xW cert204xR cert204xSlices cert204xBlock8_1Specs
def cert204xBlock8_1 : List NodeSpec := [([12,0,1,2,3,4,5,6],[0,4,8,9,10,11,12],[0]),([0,1,2,3,7,4,5,6],[0,1,2,3],[]),([0,1,2,3,4,8,5,6],[4,5,6,7],[])]
lemma cert204xBlock8_1Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock8_1Pools cert204xAutos cert204xBucket7 8 cert204xBlock8_1 = true := by decide +kernel
lemma cert204xBlock8_1Mem : ∀ ns ∈ cert204xBlock8_1, Impossible cert204xG 8 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket7Ok cert204xBlock8_1Ok
def cert204xBlock8_2Specs : List PoolSpec := [(4,[]),(1,[]),(3,[]),(7,[(1,1,5)]),(6,[]),(13,[]),(12,[]),(8,[(1,1,5)]),(2,[]),(11,[]),(7,[(1,3,4)]),(9,[]),(8,[(1,3,4)]),(7,[(1,3,5)]),(8,[(1,3,5)])]
def cert204xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert204xW cert204xR cert204xSlices cert204xBlock8_2Specs
def cert204xBlock8_2 : List NodeSpec := [([0,1,2,3,4,20,5,6],[1,5,6,8,9,10,11,12],[0]),([0,1,2,3,4,5,9,6],[0,1,3,4,5,6,7],[0]),([0,1,2,3,4,5,25,6],[1,2,4,6,8,13,14],[0])]
lemma cert204xBlock8_2Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock8_2Pools cert204xAutos cert204xBucket7 8 cert204xBlock8_2 = true := by decide +kernel
lemma cert204xBlock8_2Mem : ∀ ns ∈ cert204xBlock8_2, Impossible cert204xG 8 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket7Ok cert204xBlock8_2Ok
def cert204xBlock8_3Specs : List PoolSpec := [(4,[]),(5,[]),(1,[]),(3,[]),(6,[]),(13,[]),(12,[]),(2,[]),(11,[]),(7,[(1,1,6)]),(10,[]),(8,[(1,1,6)]),(9,[]),(7,[(1,3,6)]),(8,[(1,3,6)]),(11,[(1,3,6)]),(13,[(1,3,6)]),(7,[(1,4,5)]),(8,[(1,4,5)])]
def cert204xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert204xW cert204xR cert204xSlices cert204xBlock8_3Specs
def cert204xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,32,6],[1,2,8,10,12,17,18],[0]),([0,1,2,3,4,5,6,15],[0,4,5,7,8,9,10,11],[0]),([0,1,2,3,4,5,6,26],[2,3,4,6,7,10,13,14,15,16],[0])]
lemma cert204xBlock8_3Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock8_3Pools cert204xAutos cert204xBucket7 8 cert204xBlock8_3 = true := by decide +kernel
lemma cert204xBlock8_3Mem : ∀ ns ∈ cert204xBlock8_3, Impossible cert204xG 8 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket7Ok cert204xBlock8_3Ok
def cert204xBlock8_4Specs : List PoolSpec := [(1,[]),(3,[]),(6,[]),(2,[]),(10,[]),(9,[]),(0,[]),(7,[(1,4,6)]),(8,[(1,4,6)]),(7,[(1,5,6)]),(8,[(1,5,6)])]
def cert204xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert204xW cert204xR cert204xSlices cert204xBlock8_4Specs
def cert204xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,38],[5,6,7,8],[]),([0,1,2,3,4,5,6,30],[0,1,2,3,4,9,10],[0])]
lemma cert204xBlock8_4Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock8_4Pools cert204xAutos cert204xBucket7 8 cert204xBlock8_4 = true := by decide +kernel
lemma cert204xBlock8_4Mem : ∀ ns ∈ cert204xBlock8_4, Impossible cert204xG 8 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket7Ok cert204xBlock8_4Ok
def cert204xNodes8 : List NodeSpec := cert204xBlock8_0 ++ cert204xBlock8_1 ++ cert204xBlock8_2 ++ cert204xBlock8_3 ++ cert204xBlock8_4
def cert204xBucket8 : BT (List (List Nat)) := buildBucketsBT cert204xW cert204xNodes8
lemma cert204xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert204xG 8 xs.toFinset) cert204xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert204xBlock8_0Mem cert204xBlock8_1Mem) cert204xBlock8_2Mem) cert204xBlock8_3Mem) cert204xBlock8_4Mem)
def cert204xBlock9_0Specs : List PoolSpec := [(13,[]),(12,[]),(8,[]),(11,[]),(10,[]),(7,[])]
def cert204xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert204xW cert204xR cert204xSlices cert204xBlock9_0Specs
def cert204xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert204xBlock9_0Ok : checkNodesBT cert204xW cert204xG cert204xMask cert204xBlock9_0Pools cert204xAutos cert204xBucket8 9 cert204xBlock9_0 = true := by decide +kernel
lemma cert204xBlock9_0Mem : ∀ ns ∈ cert204xBlock9_0, Impossible cert204xG 9 (nodeValsBT cert204xW ns).toFinset := checkNodesBT_mem (by decide) cert204xPairs cert204xWOk (buildPoolsBT_sound cert204xSlicesOk) cert204xAutosOk cert204xBucket8Ok cert204xBlock9_0Ok
def cert204xNodes9 : List NodeSpec := cert204xBlock9_0
def cert204xBucket9 : BT (List (List Nat)) := buildBucketsBT cert204xW cert204xNodes9
lemma cert204xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert204xG 9 xs.toFinset) cert204xBucket9 := buildBucketsBT_of_mem cert204xBlock9_0Mem
lemma cert204xBound : Lower cert204xR cert204xG 10 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,16,18),(VAR 2,1,5),(VAR 4,2,18),(VAR 5,2,34),(VAR 6,4,68),(VAR 7,32,160)]) (by decide +kernel) cert204xBucket9Ok (by decide +kernel)
def cert214xR := varsOf 122
def cert214xG : Nat := 0xffffffccffffff00ffccffccffccff00ffffffccffffff00ffccffccffccff00
lemma cert214xBound : Lower cert214xR cert214xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert165xBound
def cert215xR := varsOf 115
def cert215xG : Nat := 0xffffeeeeffffaaaaeeeeeeeeeeeeaaaaffffeeeeffffaaaaeeeeeeeeeeeeaaaa
lemma cert215xBound : Lower cert215xR cert215xG 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) cert165xBound
def cert216xR := varsOf 171
def cert216xG : Nat := 0xffffffffffccffccffffffffffccffcceecceecceecceecceecceecceecceecc
lemma cert216xBound : Lower cert216xR cert216xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert174xBound
def cert217xR := varsOf 217
def cert217xG : Nat := 0xffffffffffffffffff00ff00ff00ff00ffffaa00ffffaa00aa00aa00aa00aa00
lemma cert217xBound : Lower cert217xR cert217xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,64,80)]) (by decide +kernel) cert162xBound
def cert218xR := varsOf 217
def cert218xG : Nat := 0xffffffffffffffffffffff00ffffff00ffffaa00ffffaa00ffffaa00ffffaa00
lemma cert218xBound : Lower cert218xR cert218xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert162xBound
def cert219xR := varsOf 233
def cert219xG : Nat := 0xffffffffffffffffffffffffff00ff00aa00aa00aa00aa00aa00aa00aa00aa00
lemma cert219xBound : Lower cert219xR cert219xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,128,192)]) (by decide +kernel) cert174xBound
def cert220xR := varsOf 233
def cert220xG : Nat := 0xffffffffffffffffffffffffff00ff00ffffffffaa00aa00ffffffffaa00aa00
lemma cert220xBound : Lower cert220xR cert220xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert162xBound
def cert221xR := varsOf 233
def cert221xG : Nat := 0xffffffffffffffffffffffffff00ff00ffffffffffffffffaa00aa00aa00aa00
lemma cert221xBound : Lower cert221xR cert221xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert174xBound
def cert222xR : List Nat := varsOf 249
def cert222xG : Nat := 0xffffffffffffffffffffffffff00ff00ffffaa00ffffaa00aa00aa00aa00aa00
def cert222xPos : List Nat := [9,9,25,25,41,41,73,73,80,80,81,81,88,88,112,112,136,136,152,160,160,161,161,176,176,192,192]
def cert222xNeg : List Nat := [1,8,17,24,33,40,65,72,16,64,17,65,24,72,48,96,8,128,24,32,128,33,129,48,144,64,128]
def cert222xMask : Nat := fullMask 27
def cert222xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x600cff,0x600c55),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x730ff,0x530aa),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x184ff0c,0x184550c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1f8c030,0xa8c030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x600ffc0,0x200aac0),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x5520000)]
def cert222xSteps : List (Nat × Nat × Nat) := [(3,3,5)]
def cert222xW : BT Decor := buildWiresBT 3 cert222xBase cert222xSteps
def cert222xAutoList : List (List (Nat × Nat)) := [[]]
def cert222xAutos : BT (List (Nat × Nat)) := btOfList 1 cert222xAutoList
lemma cert222xPairs : goodPairs cert222xG cert222xPos cert222xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert222xBaseOk : ∀ x ∈ cert222xBase, faithful cert222xPos cert222xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert222xWOk : btAll (fun x => faithful cert222xPos cert222xNeg x ∧ x.1 < 2^256) cert222xW := buildWiresBT_faithful cert222xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert222xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert222xG = cert222xG) cert222xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert222xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 80 0,4),some (subcubeFast 64 16,4),some (subcubeFast 48 0,4),some (subcubeFast 9 0,4),some (subcubeFast 8 1,4)]
def cert222xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert222xSliceList
lemma cert222xSlice0 : Slice cert222xR cert222xG (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert174xR) (qGoal := cert174xG) (by decide +kernel) cert174xBound
lemma cert222xSlice1 : Slice cert222xR cert222xG (subcubeFast 64 16) 4 := slice_fast_direct (zDead := 0) (qRoots := cert174xR) (qGoal := cert174xG) (by decide +kernel) cert174xBound
lemma cert222xSlice2 : Slice cert222xR cert222xG (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert162xR) (qGoal := cert162xG) (by decide +kernel) cert162xBound
lemma cert222xSlice3 : Slice cert222xR cert222xG (subcubeFast 9 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert222xSlice4 : Slice cert222xR cert222xG (subcubeFast 8 1) 4 := slice_fast_direct (zDead := 0) (qRoots := cert52xR) (qGoal := cert52xG) (by decide +kernel) cert52xBound
lemma cert222xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert222xR cert222xG p.1 p.2) cert222xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert222xR cert222xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert222xSlice0) (forall_cons (fun _ h => by cases h; exact cert222xSlice1) (forall_cons (fun _ h => by cases h; exact cert222xSlice2) (forall_cons (fun _ h => by cases h; exact cert222xSlice3) (forall_cons (fun _ h => by cases h; exact cert222xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert222xEmpty : BT (List (List Nat)) := BT.empty
lemma cert222xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert222xG (5 - 1) xs.toFinset) cert222xEmpty := trivial
def cert222xBlock5_0Specs : List PoolSpec := []
def cert222xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert222xW cert222xR cert222xSlices cert222xBlock5_0Specs
def cert222xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert222xBlock5_0Ok : checkNodesBT cert222xW cert222xG cert222xMask cert222xBlock5_0Pools cert222xAutos cert222xEmpty 5 cert222xBlock5_0 = true := by decide +kernel
lemma cert222xBlock5_0Mem : ∀ ns ∈ cert222xBlock5_0, Impossible cert222xG 5 (nodeValsBT cert222xW ns).toFinset := checkNodesBT_mem (by decide) cert222xPairs cert222xWOk (buildPoolsBT_sound cert222xSlicesOk) cert222xAutosOk cert222xEmptyOk cert222xBlock5_0Ok
def cert222xNodes5 : List NodeSpec := cert222xBlock5_0
def cert222xBucket5 : BT (List (List Nat)) := buildBucketsBT cert222xW cert222xNodes5
lemma cert222xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert222xG 5 xs.toFinset) cert222xBucket5 := buildBucketsBT_of_mem cert222xBlock5_0Mem
def cert222xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert222xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert222xW cert222xR cert222xSlices cert222xBlock6_0Specs
def cert222xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert222xBlock6_0Ok : checkNodesBT cert222xW cert222xG cert222xMask cert222xBlock6_0Pools cert222xAutos cert222xBucket5 6 cert222xBlock6_0 = true := by decide +kernel
lemma cert222xBlock6_0Mem : ∀ ns ∈ cert222xBlock6_0, Impossible cert222xG 6 (nodeValsBT cert222xW ns).toFinset := checkNodesBT_mem (by decide) cert222xPairs cert222xWOk (buildPoolsBT_sound cert222xSlicesOk) cert222xAutosOk cert222xBucket5Ok cert222xBlock6_0Ok
def cert222xNodes6 : List NodeSpec := cert222xBlock6_0
def cert222xBucket6 : BT (List (List Nat)) := buildBucketsBT cert222xW cert222xNodes6
lemma cert222xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert222xG 6 xs.toFinset) cert222xBucket6 := buildBucketsBT_of_mem cert222xBlock6_0Mem
lemma cert222xBound : Lower cert222xR cert222xG 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 4,64,80),(VAR 5,128,160),(VAR 6,16,80),(VAR 7,8,136)]) (by decide +kernel) cert222xBucket6Ok (by decide +kernel)
def cert213xR : List Nat := varsOf 251
def cert213xG : Nat := 0xffffffffffffffffffffffffffccff00ffffeeccffffaa00eecceecceeccaa00
def cert213xPos : List Nat := [9,9,11,11,18,18,18,18,18,19,19,25,25,26,26,34,34,34,34,34,34,35,35,41,41,42,42,50,73,73,80,80,80,81,82,88,98,98,99,99,106,106,112,112,113,113,120,120,136,136,136,136,138,138,146,146,146,147,147,152,160,160,160,161,162,168,176,176,177,177,192,192,192,192,194,195,195,200,208,224]
def cert213xNeg : List Nat := [1,8,3,10,2,16,48,66,130,3,17,17,24,10,24,2,32,48,66,96,130,3,33,33,40,10,40,48,65,72,16,64,96,17,66,24,66,96,67,97,74,104,48,96,49,97,56,104,8,10,72,128,8,10,2,130,144,131,145,24,0,128,144,33,130,40,48,144,49,145,0,64,128,130,130,67,131,72,144,96]
def cert213xMask : Nat := fullMask 80
def cert213xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1830860030c231e01e0f,0x1830860030c210e00e05),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1c0107f003f40e7fe7fc,0x1e0102e201540234a39c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2002083fc3083780780f,0x20020837c3082700700a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x403c0fc0fc0fc8007ff0,0x403c4d00540a48025c60),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x803ff000fff00fff8000,0x80168000fea10dcb0040),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffc00000fffff0000000,0xa8800004abf5b00c0080),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffff000000000000,0x57296788000000100100)]
def cert213xSteps : List (Nat × Nat × Nat) := [(1,1,3),(1,1,4),(1,1,5),(3,3,9),(3,5,6),(0,3,9),(2,9,6),(1,1,6),(3,4,14),(3,5,14),(3,1,6),(1,17,3),(1,17,5),(1,3,4),(3,1,20),(3,4,6),(0,1,20),(2,20,6),(1,3,5),(1,3,6),(3,4,26),(3,5,26),(3,3,6),(1,29,1),(1,29,4),(1,4,5),(1,4,6),(1,5,6),(1,32,6),(2,32,6),(3,5,33),(1,22,5),(3,4,34),(1,11,4)]
def cert213xW : BT Decor := buildWiresBT 6 cert213xBase cert213xSteps
def cert213xAutoList : List (List (Nat × Nat)) := [[]]
def cert213xAutos : BT (List (Nat × Nat)) := btOfList 1 cert213xAutoList
lemma cert213xPairs : goodPairs cert213xG cert213xPos cert213xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert213xBaseOk : ∀ x ∈ cert213xBase, faithful cert213xPos cert213xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert213xWOk : btAll (fun x => faithful cert213xPos cert213xNeg x ∧ x.1 < 2^256) cert213xW := buildWiresBT_faithful cert213xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert213xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert213xG = cert213xG) cert213xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert213xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 1,5),some (subcubeFast 128 8,5),some (subcubeFast 80 0,5),some (subcubeFast 64 16,5),some (subcubeFast 34 0,5),some (subcubeFast 32 2,5),some (subcubeFast 18 0,5),some (subcubeFast 16 2,5),some (subcubeFast 9 0,7),some (subcubeFast 8 1,7),some (subcubeFast 2 16,5),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 2 0,7)]
def cert213xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert213xSliceList
lemma cert213xSlice0 : Slice cert213xR cert213xG (subcubeFast 128 1) 5 := slice_fast_direct (zDead := 0) (qRoots := cert214xR) (qGoal := cert214xG) (by decide +kernel) cert214xBound
lemma cert213xSlice1 : Slice cert213xR cert213xG (subcubeFast 128 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert215xR) (qGoal := cert215xG) (by decide +kernel) cert215xBound
lemma cert213xSlice2 : Slice cert213xR cert213xG (subcubeFast 80 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert193xR) (qGoal := cert193xG) (by decide +kernel) cert193xBound
lemma cert213xSlice3 : Slice cert213xR cert213xG (subcubeFast 64 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert216xR) (qGoal := cert216xG) (by decide +kernel) cert216xBound
lemma cert213xSlice4 : Slice cert213xR cert213xG (subcubeFast 34 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert217xR) (qGoal := cert217xG) (by decide +kernel) cert217xBound
lemma cert213xSlice5 : Slice cert213xR cert213xG (subcubeFast 32 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert218xR) (qGoal := cert218xG) (by decide +kernel) cert218xBound
lemma cert213xSlice6 : Slice cert213xR cert213xG (subcubeFast 18 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert219xR) (qGoal := cert219xG) (by decide +kernel) cert219xBound
lemma cert213xSlice7 : Slice cert213xR cert213xG (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert220xR) (qGoal := cert220xG) (by decide +kernel) cert220xBound
lemma cert213xSlice8 : Slice cert213xR cert213xG (subcubeFast 9 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert164xR) (qGoal := cert164xG) (by decide +kernel) cert164xBound
lemma cert213xSlice9 : Slice cert213xR cert213xG (subcubeFast 8 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert164xR) (qGoal := cert164xG) (by decide +kernel) cert164xBound
lemma cert213xSlice10 : Slice cert213xR cert213xG (subcubeFast 2 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert221xR) (qGoal := cert221xG) (by decide +kernel) cert221xBound
lemma cert213xSlice11 : Slice cert213xR cert213xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert176xR) (qGoal := cert176xG) (by decide +kernel) cert176xBound
lemma cert213xSlice12 : Slice cert213xR cert213xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert187xR) (qGoal := cert187xG) (by decide +kernel) cert187xBound
lemma cert213xSlice13 : Slice cert213xR cert213xG (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert202xR) (qGoal := cert202xG) (by decide +kernel) cert202xBound
lemma cert213xSlice14 : Slice cert213xR cert213xG (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert222xR) (qGoal := cert222xG) (by decide +kernel) cert222xBound
lemma cert213xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert213xR cert213xG p.1 p.2) cert213xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert213xR cert213xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert213xSlice0) (forall_cons (fun _ h => by cases h; exact cert213xSlice1) (forall_cons (fun _ h => by cases h; exact cert213xSlice2) (forall_cons (fun _ h => by cases h; exact cert213xSlice3) (forall_cons (fun _ h => by cases h; exact cert213xSlice4) (forall_cons (fun _ h => by cases h; exact cert213xSlice5) (forall_cons (fun _ h => by cases h; exact cert213xSlice6) (forall_cons (fun _ h => by cases h; exact cert213xSlice7) (forall_cons (fun _ h => by cases h; exact cert213xSlice8) (forall_cons (fun _ h => by cases h; exact cert213xSlice9) (forall_cons (fun _ h => by cases h; exact cert213xSlice10) (forall_cons (fun _ h => by cases h; exact cert213xSlice11) (forall_cons (fun _ h => by cases h; exact cert213xSlice12) (forall_cons (fun _ h => by cases h; exact cert213xSlice13) (forall_cons (fun _ h => by cases h; exact cert213xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert213xEmpty : BT (List (List Nat)) := BT.empty
lemma cert213xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert213xG (6 - 1) xs.toFinset) cert213xEmpty := trivial
def cert213xBlock6_0Specs : List PoolSpec := []
def cert213xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert213xW cert213xR cert213xSlices cert213xBlock6_0Specs
def cert213xBlock6_0 : List NodeSpec := [([11,0,1,2,12,4,6],[],[]),([22,0,23,2,3,5,6],[],[])]
lemma cert213xBlock6_0Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock6_0Pools cert213xAutos cert213xEmpty 6 cert213xBlock6_0 = true := by decide +kernel
lemma cert213xBlock6_0Mem : ∀ ns ∈ cert213xBlock6_0, Impossible cert213xG 6 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xEmptyOk cert213xBlock6_0Ok
def cert213xNodes6 : List NodeSpec := cert213xBlock6_0
def cert213xBucket6 : BT (List (List Nat)) := buildBucketsBT cert213xW cert213xNodes6
lemma cert213xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert213xG 6 xs.toFinset) cert213xBucket6 := buildBucketsBT_of_mem cert213xBlock6_0Mem
def cert213xBlock7_0Specs : List PoolSpec := [(6,[]),(4,[]),(9,[(1,4,5),(2,32,6)])]
def cert213xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert213xW cert213xR cert213xSlices cert213xBlock7_0Specs
def cert213xBlock7_0 : List NodeSpec := [([24,0,1,2,3,4,5,6],[0],[]),([13,0,1,2,3,4,5,6],[1],[]),([36,0,1,2,3,4,5,6],[2],[])]
lemma cert213xBlock7_0Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock7_0Pools cert213xAutos cert213xBucket6 7 cert213xBlock7_0 = true := by decide +kernel
lemma cert213xBlock7_0Mem : ∀ ns ∈ cert213xBlock7_0, Impossible cert213xG 7 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket6Ok cert213xBlock7_0Ok
def cert213xBlock7_1Specs : List PoolSpec := [(4,[]),(8,[(1,3,6),(3,5,26)]),(9,[(1,3,6),(3,5,26)])]
def cert213xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert213xW cert213xR cert213xSlices cert213xBlock7_1Specs
def cert213xBlock7_1 : List NodeSpec := [([11,0,1,2,3,4,9,6],[0],[0]),([16,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,4,6],[1,2],[])]
lemma cert213xBlock7_1Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock7_1Pools cert213xAutos cert213xBucket6 7 cert213xBlock7_1 = true := by decide +kernel
lemma cert213xBlock7_1Mem : ∀ ns ∈ cert213xBlock7_1, Impossible cert213xG 7 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket6Ok cert213xBlock7_1Ok
def cert213xBlock7_2Specs : List PoolSpec := [(6,[]),(8,[(1,1,6),(3,4,14)]),(9,[(1,1,6),(3,4,14)])]
def cert213xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert213xW cert213xR cert213xSlices cert213xBlock7_2Specs
def cert213xBlock7_2 : List NodeSpec := [([37,0,1,2,3,4,5,6],[],[]),([22,0,1,2,3,20,5,6],[0],[0]),([15,0,1,2,3,5,6],[1,2],[])]
lemma cert213xBlock7_2Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock7_2Pools cert213xAutos cert213xBucket6 7 cert213xBlock7_2 = true := by decide +kernel
lemma cert213xBlock7_2Mem : ∀ ns ∈ cert213xBlock7_2, Impossible cert213xG 7 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket6Ok cert213xBlock7_2Ok
def cert213xBlock7_3Specs : List PoolSpec := [(8,[(1,1,5),(3,3,9)]),(9,[(1,1,5),(3,3,9)])]
def cert213xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert213xW cert213xR cert213xSlices cert213xBlock7_3Specs
def cert213xBlock7_3 : List NodeSpec := [([27,0,1,2,3,4,5,6],[],[]),([39,0,1,2,3,4,5,6],[],[]),([10,0,1,2,4,5,6],[0,1],[])]
lemma cert213xBlock7_3Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock7_3Pools cert213xAutos cert213xBucket6 7 cert213xBlock7_3 = true := by decide +kernel
lemma cert213xBlock7_3Mem : ∀ ns ∈ cert213xBlock7_3, Impossible cert213xG 7 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket6Ok cert213xBlock7_3Ok
def cert213xBlock7_4Specs : List PoolSpec := [(8,[(1,3,4),(3,1,20)]),(9,[(1,3,4),(3,1,20)])]
def cert213xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert213xW cert213xR cert213xSlices cert213xBlock7_4Specs
def cert213xBlock7_4 : List NodeSpec := [([21,0,2,3,4,5,6],[0,1],[]),([0,1,2,3,4,40,5,6],[],[]),([0,1,2,3,4,31,5,6],[],[])]
lemma cert213xBlock7_4Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock7_4Pools cert213xAutos cert213xBucket6 7 cert213xBlock7_4 = true := by decide +kernel
lemma cert213xBlock7_4Mem : ∀ ns ∈ cert213xBlock7_4, Impossible cert213xG 7 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket6Ok cert213xBlock7_4Ok
def cert213xBlock7_5Specs : List PoolSpec := []
def cert213xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert213xW cert213xR cert213xSlices cert213xBlock7_5Specs
def cert213xBlock7_5 : List NodeSpec := [([0,1,2,3,4,5,38,6],[],[]),([0,1,2,3,4,5,19,6],[],[]),([0,1,2,3,4,5,6,35],[],[])]
lemma cert213xBlock7_5Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock7_5Pools cert213xAutos cert213xBucket6 7 cert213xBlock7_5 = true := by decide +kernel
lemma cert213xBlock7_5Mem : ∀ ns ∈ cert213xBlock7_5, Impossible cert213xG 7 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket6Ok cert213xBlock7_5Ok
def cert213xBlock7_6Specs : List PoolSpec := [(0,[]),(1,[])]
def cert213xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert213xW cert213xR cert213xSlices cert213xBlock7_6Specs
def cert213xBlock7_6 : List NodeSpec := [([0,1,2,3,4,32,6,34],[0],[]),([0,1,2,3,5,32,6,33],[0],[]),([0,1,2,18,4,5,6],[1],[])]
lemma cert213xBlock7_6Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock7_6Pools cert213xAutos cert213xBucket6 7 cert213xBlock7_6 = true := by decide +kernel
lemma cert213xBlock7_6Mem : ∀ ns ∈ cert213xBlock7_6, Impossible cert213xG 7 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket6Ok cert213xBlock7_6Ok
def cert213xBlock7_7Specs : List PoolSpec := [(1,[])]
def cert213xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert213xW cert213xR cert213xSlices cert213xBlock7_7Specs
def cert213xBlock7_7 : List NodeSpec := [([0,30,2,3,4,5,6],[0],[])]
lemma cert213xBlock7_7Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock7_7Pools cert213xAutos cert213xBucket6 7 cert213xBlock7_7 = true := by decide +kernel
lemma cert213xBlock7_7Mem : ∀ ns ∈ cert213xBlock7_7, Impossible cert213xG 7 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket6Ok cert213xBlock7_7Ok
def cert213xNodes7 : List NodeSpec := cert213xBlock7_0 ++ cert213xBlock7_1 ++ cert213xBlock7_2 ++ cert213xBlock7_3 ++ cert213xBlock7_4 ++ cert213xBlock7_5 ++ cert213xBlock7_6 ++ cert213xBlock7_7
def cert213xBucket7 : BT (List (List Nat)) := buildBucketsBT cert213xW cert213xNodes7
lemma cert213xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert213xG 7 xs.toFinset) cert213xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert213xBlock7_0Mem cert213xBlock7_1Mem) cert213xBlock7_2Mem) cert213xBlock7_3Mem) cert213xBlock7_4Mem) cert213xBlock7_5Mem) cert213xBlock7_6Mem) cert213xBlock7_7Mem)
def cert213xBlock8_0Specs : List PoolSpec := [(3,[]),(7,[]),(4,[]),(5,[]),(11,[]),(14,[]),(12,[]),(1,[]),(9,[]),(10,[]),(2,[]),(8,[(3,3,6)]),(8,[(3,4,6)]),(14,[(3,4,6)]),(8,[(3,5,6)]),(13,[(3,5,6)])]
def cert213xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert213xW cert213xR cert213xSlices cert213xBlock8_0Specs
def cert213xBlock8_0 : List NodeSpec := [([11,0,1,2,3,4,5,6],[0,1,2,4,7,8,14,15],[0]),([22,0,1,2,3,4,5,6],[3,6,7,8,9,10,12,13],[0]),([29,0,1,2,3,4,5,6],[0,2,5,7,8,9,11],[0])]
lemma cert213xBlock8_0Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock8_0Pools cert213xAutos cert213xBucket7 8 cert213xBlock8_0 = true := by decide +kernel
lemma cert213xBlock8_0Mem : ∀ ns ∈ cert213xBlock8_0, Impossible cert213xG 8 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket7Ok cert213xBlock8_0Ok
def cert213xBlock8_1Specs : List PoolSpec := [(3,[]),(6,[]),(8,[(1,1,3)]),(9,[(1,1,3)]),(7,[]),(4,[]),(8,[(1,1,4)]),(9,[(1,1,4)]),(5,[]),(13,[]),(1,[]),(8,[(3,1,6)]),(9,[])]
def cert213xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert213xW cert213xR cert213xSlices cert213xBlock8_1Specs
def cert213xBlock8_1 : List NodeSpec := [([17,0,1,2,3,4,5,6],[0,4,8,9,10,11,12],[0]),([0,1,2,3,7,4,5,6],[0,1,2,3],[]),([0,1,2,3,4,8,5,6],[4,5,6,7],[])]
lemma cert213xBlock8_1Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock8_1Pools cert213xAutos cert213xBucket7 8 cert213xBlock8_1 = true := by decide +kernel
lemma cert213xBlock8_1Mem : ∀ ns ∈ cert213xBlock8_1, Impossible cert213xG 8 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket7Ok cert213xBlock8_1Ok
def cert213xBlock8_2Specs : List PoolSpec := [(3,[]),(7,[]),(8,[(1,1,5)]),(5,[]),(11,[]),(0,[]),(13,[]),(14,[]),(9,[(1,1,5)]),(12,[]),(8,[(1,3,4)]),(10,[]),(9,[(1,3,4)]),(2,[]),(8,[(1,3,5)]),(9,[(1,3,5)])]
def cert213xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert213xW cert213xR cert213xSlices cert213xBlock8_2Specs
def cert213xBlock8_2 : List NodeSpec := [([0,1,2,3,4,20,5,6],[0,5,6,7,9,10,11,12],[0]),([0,1,2,3,4,5,9,6],[1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,5,25,6],[11,13,14,15],[])]
lemma cert213xBlock8_2Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock8_2Pools cert213xAutos cert213xBucket7 8 cert213xBlock8_2 = true := by decide +kernel
lemma cert213xBlock8_2Mem : ∀ ns ∈ cert213xBlock8_2, Impossible cert213xG 8 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket7Ok cert213xBlock8_2Ok
def cert213xBlock8_3Specs : List PoolSpec := [(3,[]),(6,[]),(7,[]),(4,[]),(5,[]),(11,[]),(0,[]),(13,[]),(14,[]),(8,[(1,1,6)]),(12,[]),(9,[(1,1,6)]),(10,[]),(8,[(1,3,6)]),(9,[(1,3,6)]),(8,[(1,4,5)]),(9,[(1,4,5)]),(13,[(1,4,5)]),(14,[(1,4,5)])]
def cert213xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert213xW cert213xR cert213xSlices cert213xBlock8_3Specs
def cert213xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,32,6],[0,1,4,5,6,10,15,16,17,18],[0]),([0,1,2,3,4,5,6,14],[0,2,4,8,9,10,11],[0]),([0,1,2,3,4,5,6,26],[0,3,5,7,12,13,14],[0])]
lemma cert213xBlock8_3Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock8_3Pools cert213xAutos cert213xBucket7 8 cert213xBlock8_3 = true := by decide +kernel
lemma cert213xBlock8_3Mem : ∀ ns ∈ cert213xBlock8_3, Impossible cert213xG 8 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket7Ok cert213xBlock8_3Ok
def cert213xBlock8_4Specs : List PoolSpec := [(3,[]),(7,[]),(4,[]),(5,[]),(11,[]),(0,[]),(12,[]),(10,[]),(2,[]),(8,[(1,4,6)]),(9,[(1,4,6)]),(8,[(1,5,6)]),(9,[(1,5,6)])]
def cert213xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert213xW cert213xR cert213xSlices cert213xBlock8_4Specs
def cert213xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,33],[3,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,34],[0,1,2,4,5,11,12],[0])]
lemma cert213xBlock8_4Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock8_4Pools cert213xAutos cert213xBucket7 8 cert213xBlock8_4 = true := by decide +kernel
lemma cert213xBlock8_4Mem : ∀ ns ∈ cert213xBlock8_4, Impossible cert213xG 8 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket7Ok cert213xBlock8_4Ok
def cert213xNodes8 : List NodeSpec := cert213xBlock8_0 ++ cert213xBlock8_1 ++ cert213xBlock8_2 ++ cert213xBlock8_3 ++ cert213xBlock8_4
def cert213xBucket8 : BT (List (List Nat)) := buildBucketsBT cert213xW cert213xNodes8
lemma cert213xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert213xG 8 xs.toFinset) cert213xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert213xBlock8_0Mem cert213xBlock8_1Mem) cert213xBlock8_2Mem) cert213xBlock8_3Mem) cert213xBlock8_4Mem)
def cert213xBlock9_0Specs : List PoolSpec := [(11,[]),(13,[]),(14,[]),(12,[]),(9,[]),(8,[])]
def cert213xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert213xW cert213xR cert213xSlices cert213xBlock9_0Specs
def cert213xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert213xBlock9_0Ok : checkNodesBT cert213xW cert213xG cert213xMask cert213xBlock9_0Pools cert213xAutos cert213xBucket8 9 cert213xBlock9_0 = true := by decide +kernel
lemma cert213xBlock9_0Mem : ∀ ns ∈ cert213xBlock9_0, Impossible cert213xG 9 (nodeValsBT cert213xW ns).toFinset := checkNodesBT_mem (by decide) cert213xPairs cert213xWOk (buildPoolsBT_sound cert213xSlicesOk) cert213xAutosOk cert213xBucket8Ok cert213xBlock9_0Ok
def cert213xNodes9 : List NodeSpec := cert213xBlock9_0
def cert213xBucket9 : BT (List (List Nat)) := buildBucketsBT cert213xW cert213xNodes9
lemma cert213xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert213xG 9 xs.toFinset) cert213xBucket9 := buildBucketsBT_of_mem cert213xBlock9_0Mem
lemma cert213xBound : Lower cert213xR cert213xG 10 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,2,34),(VAR 6,16,80),(VAR 7,8,136)]) (by decide +kernel) cert213xBucket9Ok (by decide +kernel)
def cert157xR : List Nat := varsOf 255
def cert157xG : Nat := 0xffffffffffffffffffffffffffecffa0fffffefcfffffaf0eeeceeeceeecaaa0
def cert157xPos : List Nat := [5,5,7,7,9,9,11,18,18,19,19,21,21,22,22,25,26,26,34,34,35,37,37,38,41,42,68,68,68,70,73,73,76,76,80,81,98,98,100,112,133,133,136,136,138,140,140,146,146,152,160,161,176,192,193,193,194,194,196,200,208,224]
def cert157xNeg : List Nat := [1,4,3,6,1,8,3,2,16,3,17,17,20,6,20,17,10,24,2,32,3,33,36,6,33,10,4,64,132,6,65,72,12,72,64,17,66,96,36,96,129,132,8,128,10,12,132,130,144,24,128,33,144,0,65,129,66,130,132,72,144,96]
def cert157xMask : Nat := fullMask 62
def cert157xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc80308c1709e7f,0xc8010841308e55),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3019030229f67cc,0x3009010229522cc),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x40063433ce0780f,0x400624134c0700a),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8027c03c3038070,0x802340382030020),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1013808c0003ff80,0x101300080002dd00),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x201c00f003fc0000,0x200800e001680000),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3fe000fffc000000,0x294000b6c8000000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fffff0000000000,0x1695cb0010000000)]
def cert157xSteps : List (Nat × Nat × Nat) := [(0,6,7),(1,2,8),(1,3,8),(1,4,8),(1,5,8),(1,6,7),(2,6,7),(3,6,7)]
def cert157xW : BT Decor := buildWiresBT 4 cert157xBase cert157xSteps
def cert157xAutoList : List (List (Nat × Nat)) := [[]]
def cert157xAutos : BT (List (Nat × Nat)) := btOfList 1 cert157xAutoList
lemma cert157xPairs : goodPairs cert157xG cert157xPos cert157xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert157xBaseOk : ∀ x ∈ cert157xBase, faithful cert157xPos cert157xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert157xWOk : btAll (fun x => faithful cert157xPos cert157xNeg x ∧ x.1 < 2^256) cert157xW := buildWiresBT_faithful cert157xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert157xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert157xG = cert157xG) cert157xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert157xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 50 0,7),some (subcubeFast 48 2,7),some (subcubeFast 13 0,7),some (subcubeFast 12 1,7),some (subcubeFast 160 0,7),some (subcubeFast 136 0,7),some (subcubeFast 80 0,7),some (subcubeFast 68 0,7),some (subcubeFast 32 0,10),some (subcubeFast 16 0,10),some (subcubeFast 8 0,10),some (subcubeFast 4 0,10)]
def cert157xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert157xSliceList
lemma cert157xSlice0 : Slice cert157xR cert157xG (subcubeFast 50 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert158xR) (qGoal := cert158xG) (by decide +kernel) cert158xBound
lemma cert157xSlice1 : Slice cert157xR cert157xG (subcubeFast 48 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert158xR) (qGoal := cert158xG) (by decide +kernel) cert158xBound
lemma cert157xSlice2 : Slice cert157xR cert157xG (subcubeFast 13 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert164xR) (qGoal := cert164xG) (by decide +kernel) cert164xBound
lemma cert157xSlice3 : Slice cert157xR cert157xG (subcubeFast 12 1) 7 := slice_fast_direct (zDead := 0) (qRoots := cert164xR) (qGoal := cert164xG) (by decide +kernel) cert164xBound
lemma cert157xSlice4 : Slice cert157xR cert157xG (subcubeFast 160 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert169xR) (qGoal := cert169xG) (by decide +kernel) cert169xBound
lemma cert157xSlice5 : Slice cert157xR cert157xG (subcubeFast 136 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert172xR) (qGoal := cert172xG) (by decide +kernel) cert172xBound
lemma cert157xSlice6 : Slice cert157xR cert157xG (subcubeFast 80 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert173xR) (qGoal := cert173xG) (by decide +kernel) cert173xBound
lemma cert157xSlice7 : Slice cert157xR cert157xG (subcubeFast 68 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert176xR) (qGoal := cert176xG) (by decide +kernel) cert176xBound
lemma cert157xSlice8 : Slice cert157xR cert157xG (subcubeFast 32 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert177xR) (qGoal := cert177xG) (by decide +kernel) cert177xBound
lemma cert157xSlice9 : Slice cert157xR cert157xG (subcubeFast 16 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert190xR) (qGoal := cert190xG) (by decide +kernel) cert190xBound
lemma cert157xSlice10 : Slice cert157xR cert157xG (subcubeFast 8 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert204xR) (qGoal := cert204xG) (by decide +kernel) cert204xBound
lemma cert157xSlice11 : Slice cert157xR cert157xG (subcubeFast 4 0) 10 := slice_fast_direct (zDead := 0) (qRoots := cert213xR) (qGoal := cert213xG) (by decide +kernel) cert213xBound
lemma cert157xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert157xR cert157xG p.1 p.2) cert157xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert157xR cert157xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert157xSlice0) (forall_cons (fun _ h => by cases h; exact cert157xSlice1) (forall_cons (fun _ h => by cases h; exact cert157xSlice2) (forall_cons (fun _ h => by cases h; exact cert157xSlice3) (forall_cons (fun _ h => by cases h; exact cert157xSlice4) (forall_cons (fun _ h => by cases h; exact cert157xSlice5) (forall_cons (fun _ h => by cases h; exact cert157xSlice6) (forall_cons (fun _ h => by cases h; exact cert157xSlice7) (forall_cons (fun _ h => by cases h; exact cert157xSlice8) (forall_cons (fun _ h => by cases h; exact cert157xSlice9) (forall_cons (fun _ h => by cases h; exact cert157xSlice10) (forall_cons (fun _ h => by cases h; exact cert157xSlice11) (fun _ h => (List.not_mem_nil h).elim)))))))))))))
def cert157xEmpty : BT (List (List Nat)) := BT.empty
lemma cert157xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert157xG (9 - 1) xs.toFinset) cert157xEmpty := trivial
def cert157xBlock9_0Specs : List PoolSpec := [(6,[]),(4,[]),(5,[]),(7,[]),(2,[(0,6,7),(1,4,8)]),(0,[(0,6,7)]),(1,[(0,6,7)]),(2,[(0,6,7),(1,5,8)]),(3,[]),(0,[]),(1,[]),(2,[])]
def cert157xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert157xW cert157xR cert157xSlices cert157xBlock9_0Specs
def cert157xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6,7,13],[0,1,2,3,8,9,10,11],[]),([0,1,2,3,4,6,12,7],[0,1,5,6,7],[]),([0,1,2,3,5,6,11,7],[0,1,4,5,6],[])]
lemma cert157xBlock9_0Ok : checkNodesBT cert157xW cert157xG cert157xMask cert157xBlock9_0Pools cert157xAutos cert157xEmpty 9 cert157xBlock9_0 = true := by decide +kernel
lemma cert157xBlock9_0Mem : ∀ ns ∈ cert157xBlock9_0, Impossible cert157xG 9 (nodeValsBT cert157xW ns).toFinset := checkNodesBT_mem (by decide) cert157xPairs cert157xWOk (buildPoolsBT_sound cert157xSlicesOk) cert157xAutosOk cert157xEmptyOk cert157xBlock9_0Ok
def cert157xBlock9_1Specs : List PoolSpec := [(6,[]),(4,[]),(5,[]),(7,[]),(2,[(0,6,7)]),(3,[(0,6,7)])]
def cert157xBlock9_1Pools : BT (Option BoundPool) := buildPoolsBT 3 cert157xW cert157xR cert157xSlices cert157xBlock9_1Specs
def cert157xBlock9_1 : List NodeSpec := [([0,1,2,4,5,6,10,7],[0,1,2,3,4,5],[]),([0,1,3,4,5,6,9,7],[0,1,2,3,4,5],[])]
lemma cert157xBlock9_1Ok : checkNodesBT cert157xW cert157xG cert157xMask cert157xBlock9_1Pools cert157xAutos cert157xEmpty 9 cert157xBlock9_1 = true := by decide +kernel
lemma cert157xBlock9_1Mem : ∀ ns ∈ cert157xBlock9_1, Impossible cert157xG 9 (nodeValsBT cert157xW ns).toFinset := checkNodesBT_mem (by decide) cert157xPairs cert157xWOk (buildPoolsBT_sound cert157xSlicesOk) cert157xAutosOk cert157xEmptyOk cert157xBlock9_1Ok
def cert157xNodes9 : List NodeSpec := cert157xBlock9_0 ++ cert157xBlock9_1
def cert157xBucket9 : BT (List (List Nat)) := buildBucketsBT cert157xW cert157xNodes9
lemma cert157xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert157xG 9 xs.toFinset) cert157xBucket9 := buildBucketsBT_of_mem (forall_append cert157xBlock9_0Mem cert157xBlock9_1Mem)
def cert157xBlock10_0Specs : List PoolSpec := [(6,[]),(4,[]),(5,[]),(7,[]),(2,[(0,6,7)]),(0,[(0,6,7)]),(1,[(0,6,7)]),(3,[]),(0,[]),(1,[]),(2,[]),(2,[(2,6,7)]),(8,[(2,6,7)]),(0,[(2,6,7)]),(1,[(2,6,7)]),(3,[(2,6,7)]),(10,[(2,6,7)]),(2,[(3,6,7)]),(9,[(3,6,7)]),(0,[(3,6,7)]),(1,[(3,6,7)]),(3,[(3,6,7)]),(11,[(3,6,7)])]
def cert157xBlock10_0Pools : BT (Option BoundPool) := buildPoolsBT 5 cert157xW cert157xR cert157xSlices cert157xBlock10_0Specs
def cert157xBlock10_0 : List NodeSpec := [([14,0,1,2,3,4,5,6,7],[0,2,3,11,12,13,14,15,16],[0]),([15,0,1,2,3,4,5,6,7],[1,2,3,17,18,19,20,21,22],[0]),([0,1,2,3,4,5,8,6,7],[0,1,2,3,4,5,6,7,8,9,10],[0])]
lemma cert157xBlock10_0Ok : checkNodesBT cert157xW cert157xG cert157xMask cert157xBlock10_0Pools cert157xAutos cert157xBucket9 10 cert157xBlock10_0 = true := by decide +kernel
lemma cert157xBlock10_0Mem : ∀ ns ∈ cert157xBlock10_0, Impossible cert157xG 10 (nodeValsBT cert157xW ns).toFinset := checkNodesBT_mem (by decide) cert157xPairs cert157xWOk (buildPoolsBT_sound cert157xSlicesOk) cert157xAutosOk cert157xBucket9Ok cert157xBlock10_0Ok
def cert157xBlock10_1Specs : List PoolSpec := [(6,[]),(4,[]),(0,[(1,6,7)]),(2,[(1,6,7)]),(10,[(1,6,7)]),(11,[(1,6,7)]),(3,[(1,6,7)]),(8,[(1,6,7)]),(9,[(1,6,7)]),(1,[(1,6,7)])]
def cert157xBlock10_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert157xW cert157xR cert157xSlices cert157xBlock10_1Specs
def cert157xBlock10_1 : List NodeSpec := [([0,1,2,3,4,5,6,7,13],[0,1,2,3,4,5,6,7,8,9],[])]
lemma cert157xBlock10_1Ok : checkNodesBT cert157xW cert157xG cert157xMask cert157xBlock10_1Pools cert157xAutos cert157xBucket9 10 cert157xBlock10_1 = true := by decide +kernel
lemma cert157xBlock10_1Mem : ∀ ns ∈ cert157xBlock10_1, Impossible cert157xG 10 (nodeValsBT cert157xW ns).toFinset := checkNodesBT_mem (by decide) cert157xPairs cert157xWOk (buildPoolsBT_sound cert157xSlicesOk) cert157xAutosOk cert157xBucket9Ok cert157xBlock10_1Ok
def cert157xNodes10 : List NodeSpec := cert157xBlock10_0 ++ cert157xBlock10_1
def cert157xBucket10 : BT (List (List Nat)) := buildBucketsBT cert157xW cert157xNodes10
lemma cert157xBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert157xG 10 xs.toFinset) cert157xBucket10 := buildBucketsBT_of_mem (forall_append cert157xBlock10_0Mem cert157xBlock10_1Mem)
def cert157xBlock11_0Specs : List PoolSpec := [(3,[]),(0,[]),(1,[]),(2,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def cert157xBlock11_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert157xW cert157xR cert157xSlices cert157xBlock11_0Specs
def cert157xBlock11_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7],[0])]
lemma cert157xBlock11_0Ok : checkNodesBT cert157xW cert157xG cert157xMask cert157xBlock11_0Pools cert157xAutos cert157xBucket10 11 cert157xBlock11_0 = true := by decide +kernel
lemma cert157xBlock11_0Mem : ∀ ns ∈ cert157xBlock11_0, Impossible cert157xG 11 (nodeValsBT cert157xW ns).toFinset := checkNodesBT_mem (by decide) cert157xPairs cert157xWOk (buildPoolsBT_sound cert157xSlicesOk) cert157xAutosOk cert157xBucket10Ok cert157xBlock11_0Ok
def cert157xNodes11 : List NodeSpec := cert157xBlock11_0
def cert157xBucket11 : BT (List (List Nat)) := buildBucketsBT cert157xW cert157xNodes11
lemma cert157xBucket11Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert157xG 11 xs.toFinset) cert157xBucket11 := buildBucketsBT_of_mem cert157xBlock11_0Mem
lemma cert157xBound : Lower cert157xR cert157xG 12 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,16,18),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,2,34),(VAR 6,4,68),(VAR 7,8,136)]) (by decide +kernel) cert157xBucket11Ok (by decide +kernel)
namespace Graph15
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 1 && x 5) || (x 2 && x 6) || (x 3 && x 7) || (x 4 && x 6) || (x 5 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[2,3]⟩,⟨.and,[0,8]⟩,⟨.or,[4,5]⟩,⟨.and,[1,10]⟩,⟨.or,[2,4]⟩,⟨.or,[12,7]⟩,⟨.and,[6,13]⟩,⟨.or,[3,5]⟩,⟨.and,[7,15]⟩,⟨.or,[9,11]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩

theorem upperSize : upperCircuit.size = 12 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert157xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    12 ≤ C.gates.countP isBin := by
  have legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g h => hg g h
  have hzero : cert157xG ≠ 0 := by decide
  have hlt : cert157xG < 2^256 := by decide
  have hbit : cert157xG.testBit 0 = false := by decide
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full cert157xG hzero hlt hbit C.gates C.output legal
    (fun r => (hc (evalInput r)).trans (tableCorrect r))
  have hrun := live_to_run hlive S.toList S.nodup_toList (by simp)
  have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ := contraction (obs_not_const hzero hlt hbit) hrun ((varsOf 255).map obs)
    (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
  have hlo := cert157xBound q next hq hav
  omega

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 12 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph15
end Frontier
