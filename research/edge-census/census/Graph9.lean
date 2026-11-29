import CycleLeaves
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert3xR : List Nat := varsOf 108
def cert3xG : Nat := 0xfff0fff0ff00ff00f0f0f0f0f000f000fff0fff0ff00ff00f0f0f0f0f000f000
def cert3xPos : List Nat := [12,12,36,36,100,100,104]
def cert3xNeg : List Nat := [4,8,4,32,68,96,96]
def cert3xMask : Nat := fullMask 7
def cert3xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x43,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x68),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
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
lemma cert3xBound : Lower cert3xR cert3xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,4,36),(VAR 6,8,72)]) (by decide +kernel) cert3xBucket3Ok (by decide +kernel)
def cert2xR := varsOf 124
def cert2xG : Nat := 0xfffffff0ffffff00fffff0f0fffff000fffffff0ffffff00fffff0f0fffff000
lemma cert2xBound : Lower cert2xR cert2xG 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) cert3xBound
def cert4xR := varsOf 110
def cert4xG : Nat := 0xfffcfffcffccffccfcfcfcfcfcccfcccfffcfffcffccffccfcfcfcfcfcccfccc
lemma cert4xBound : Lower cert4xR cert4xG 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) cert3xBound
def cert6xR : List Nat := varsOf 178
def cert6xG : Nat := 0xffffffffffff0000ffffffffffff0000cccc0000cccc0000cccc0000cccc0000
def cert6xPos : List Nat := [18,18,50,50,144,144,162]
def cert6xNeg : List Nat := [2,16,34,48,16,128,34]
def cert6xMask : Nat := fullMask 7
def cert6xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x1a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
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
lemma cert6xBound : Lower cert6xR cert6xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 5,128,160),(VAR 7,16,144)]) (by decide +kernel) cert6xBucket3Ok (by decide +kernel)
def cert5xR := varsOf 182
def cert5xG : Nat := 0xffffffffffff0000ffffffffffff0000fcfcf0f0cccc0000fcfcf0f0cccc0000
lemma cert5xBound : Lower cert5xR cert5xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,32,36)]) (by decide +kernel) cert6xBound
def cert7xR := varsOf 182
def cert7xG : Nat := 0xfffffffffffff0f0fffffffffffff0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
lemma cert7xBound : Lower cert7xR cert7xG 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) cert6xBound
def cert9xR : List Nat := varsOf 210
def cert9xG : Nat := 0xffffffffffffffffffff0000ffff0000cccc0000cccc0000cccc0000cccc0000
def cert9xPos : List Nat := [18,18,82,82,144,144,194]
def cert9xNeg : List Nat := [2,16,66,80,16,128,66]
def cert9xMask : Nat := fullMask 7
def cert9xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4f,0x45),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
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
lemma cert9xBound : Lower cert9xR cert9xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 6,128,192),(VAR 7,16,144)]) (by decide +kernel) cert9xBucket3Ok (by decide +kernel)
def cert8xR := varsOf 218
def cert8xG : Nat := 0xffffffffffffffffffff0000ffff0000ffccff00ffccff00cccc0000cccc0000
lemma cert8xBound : Lower cert8xR cert8xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,64,72)]) (by decide +kernel) cert9xBound
def cert10xR := varsOf 218
def cert10xG : Nat := 0xffffffffffffffffffffff00ffffff00ffccff00ffccff00ffccff00ffccff00
lemma cert10xBound : Lower cert10xR cert10xG 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) cert9xBound
def cert12xR : List Nat := varsOf 172
def cert12xG : Nat := 0xfffffffff000f000fffffffff000f000f0f0f0f0f000f000f0f0f0f0f000f000
def cert12xPos : List Nat := [12,12,36,36,140,140,168]
def cert12xNeg : List Nat := [4,8,4,32,132,136,136]
def cert12xMask : Nat := fullMask 7
def cert12xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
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
lemma cert12xBound : Lower cert12xR cert12xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,4,36),(VAR 7,32,160)]) (by decide +kernel) cert12xBucket3Ok (by decide +kernel)
def cert13xR : List Nat := varsOf 204
def cert13xG : Nat := 0xfffffffffffffffff000f000f000f000ff00ff00ff00ff00f000f000f000f000
def cert13xPos : List Nat := [12,12,72,72,140,140,196]
def cert13xNeg : List Nat := [4,8,8,64,132,136,132]
def cert13xMask : Nat := fullMask 7
def cert13xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x73,0x51),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x26),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x8),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert13xSteps : List (Nat × Nat × Nat) := []
def cert13xW : BT Decor := buildWiresBT 2 cert13xBase cert13xSteps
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
def cert13xSliceList : List (Option (Nat × Nat)) := []
def cert13xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert13xSliceList
lemma cert13xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert13xR cert13xG p.1 p.2) cert13xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert13xR cert13xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert13xEmpty : BT (List (List Nat)) := BT.empty
lemma cert13xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert13xG (3 - 1) xs.toFinset) cert13xEmpty := trivial
def cert13xBlock3_0Specs : List PoolSpec := []
def cert13xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert13xW cert13xR cert13xSlices cert13xBlock3_0Specs
def cert13xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert13xBlock3_0Ok : checkNodesBT cert13xW cert13xG cert13xMask cert13xBlock3_0Pools cert13xAutos cert13xEmpty 3 cert13xBlock3_0 = true := by decide +kernel
lemma cert13xBlock3_0Mem : ∀ ns ∈ cert13xBlock3_0, Impossible cert13xG 3 (nodeValsBT cert13xW ns).toFinset := checkNodesBT_mem (by decide) cert13xPairs cert13xWOk (buildPoolsBT_sound cert13xSlicesOk) cert13xAutosOk cert13xEmptyOk cert13xBlock3_0Ok
def cert13xNodes3 : List NodeSpec := cert13xBlock3_0
def cert13xBucket3 : BT (List (List Nat)) := buildBucketsBT cert13xW cert13xNodes3
lemma cert13xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert13xG 3 xs.toFinset) cert13xBucket3 := buildBucketsBT_of_mem cert13xBlock3_0Mem
lemma cert13xBound : Lower cert13xR cert13xG 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 6,8,72),(VAR 7,64,192)]) (by decide +kernel) cert13xBucket3Ok (by decide +kernel)
def cert14xR : List Nat := varsOf 228
def cert14xG : Nat := 0xffffffffffffffffffffffff00000000f0f0f0f000000000f0f0f0f000000000
def cert14xPos : List Nat := [36,36,100,100,160,160,196]
def cert14xNeg : List Nat := [4,32,68,96,32,128,68]
def cert14xMask : Nat := fullMask 7
def cert14xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4f,0x45),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3f,0x1a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x4c,0x4c),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x20)]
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
lemma cert14xBound : Lower cert14xR cert14xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 5,4,36),(VAR 6,128,192),(VAR 7,32,160)]) (by decide +kernel) cert14xBucket3Ok (by decide +kernel)
def cert15xR : List Nat := varsOf 232
def cert15xG : Nat := 0xffffffffffffffffffffffff00000000ff00ff00ff00ff000000000000000000
def cert15xPos : List Nat := [72,72,104,104,160,168,192,192]
def cert15xNeg : List Nat := [8,64,40,96,32,40,64,128]
def cert15xMask : Nat := fullMask 8
def cert15xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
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
lemma cert15xBound : Lower cert15xR cert15xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 5,128,160),(VAR 6,8,72),(VAR 7,32,160)]) (by decide +kernel) cert15xBucket3Ok (by decide +kernel)
def cert11xR : List Nat := varsOf 236
def cert11xG : Nat := 0xfffffffffffffffffffffffff000f000fff0fff0ff00ff00f0f0f0f0f000f000
def cert11xPos : List Nat := [12,12,12,12,12,12,36,36,36,36,36,36,44,72,72,72,72,100,100,104,104,140,140,160,160,168,168,192,192,196,196]
def cert11xNeg : List Nat := [4,8,40,68,132,136,4,32,40,68,96,132,40,8,64,96,136,68,96,40,96,132,136,32,128,40,136,64,128,68,132]
def cert11xMask : Nat := fullMask 31
def cert11xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x60661fff,0x60220a59),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x679f03f,0x6493126),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x79e1fc0,0x29c9584),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x781fe000,0x2816c608),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fe00000,0x55610830)]
def cert11xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,0,3),(3,1,7),(1,0,4),(3,2,9),(1,1,2),(3,0,11),(1,1,3),(1,1,4),(3,3,14),(1,2,3),(2,16,4),(1,2,4),(1,3,4)]
def cert11xW : BT Decor := buildWiresBT 5 cert11xBase cert11xSteps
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
def cert11xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 8 0,4),some (subcubeFast 4 0,4)]
def cert11xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert11xSliceList
lemma cert11xSlice0 : Slice cert11xR cert11xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert3xR) (qGoal := cert3xG) (by decide +kernel) cert3xBound
lemma cert11xSlice1 : Slice cert11xR cert11xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert12xR) (qGoal := cert12xG) (by decide +kernel) cert12xBound
lemma cert11xSlice2 : Slice cert11xR cert11xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert13xR) (qGoal := cert13xG) (by decide +kernel) cert13xBound
lemma cert11xSlice3 : Slice cert11xR cert11xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert11xSlice4 : Slice cert11xR cert11xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert11xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert11xR cert11xG p.1 p.2) cert11xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert11xR cert11xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert11xSlice0) (forall_cons (fun _ h => by cases h; exact cert11xSlice1) (forall_cons (fun _ h => by cases h; exact cert11xSlice2) (forall_cons (fun _ h => by cases h; exact cert11xSlice3) (forall_cons (fun _ h => by cases h; exact cert11xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert11xEmpty : BT (List (List Nat)) := BT.empty
lemma cert11xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert11xG (4 - 1) xs.toFinset) cert11xEmpty := trivial
def cert11xBlock4_0Specs : List PoolSpec := []
def cert11xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert11xW cert11xR cert11xSlices cert11xBlock4_0Specs
def cert11xBlock4_0 : List NodeSpec := [([17,0,1,2,3],[],[]),([15,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert11xBlock4_0Ok : checkNodesBT cert11xW cert11xG cert11xMask cert11xBlock4_0Pools cert11xAutos cert11xEmpty 4 cert11xBlock4_0 = true := by decide +kernel
lemma cert11xBlock4_0Mem : ∀ ns ∈ cert11xBlock4_0, Impossible cert11xG 4 (nodeValsBT cert11xW ns).toFinset := checkNodesBT_mem (by decide) cert11xPairs cert11xWOk (buildPoolsBT_sound cert11xSlicesOk) cert11xAutosOk cert11xEmptyOk cert11xBlock4_0Ok
def cert11xBlock4_1Specs : List PoolSpec := []
def cert11xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert11xW cert11xR cert11xSlices cert11xBlock4_1Specs
def cert11xBlock4_1 : List NodeSpec := [([8,0,2,3,4],[],[]),([12,1,2,3,4],[],[])]
lemma cert11xBlock4_1Ok : checkNodesBT cert11xW cert11xG cert11xMask cert11xBlock4_1Pools cert11xAutos cert11xEmpty 4 cert11xBlock4_1 = true := by decide +kernel
lemma cert11xBlock4_1Mem : ∀ ns ∈ cert11xBlock4_1, Impossible cert11xG 4 (nodeValsBT cert11xW ns).toFinset := checkNodesBT_mem (by decide) cert11xPairs cert11xWOk (buildPoolsBT_sound cert11xSlicesOk) cert11xAutosOk cert11xEmptyOk cert11xBlock4_1Ok
def cert11xNodes4 : List NodeSpec := cert11xBlock4_0 ++ cert11xBlock4_1
def cert11xBucket4 : BT (List (List Nat)) := buildBucketsBT cert11xW cert11xNodes4
lemma cert11xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert11xG 4 xs.toFinset) cert11xBucket4 := buildBucketsBT_of_mem (forall_append cert11xBlock4_0Mem cert11xBlock4_1Mem)
def cert11xBlock5_0Specs : List PoolSpec := [(4,[])]
def cert11xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert11xW cert11xR cert11xSlices cert11xBlock5_0Specs
def cert11xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[],[]),([0,1,2,6,3,4],[],[]),([0,1,2,11,3,4],[0],[0])]
lemma cert11xBlock5_0Ok : checkNodesBT cert11xW cert11xG cert11xMask cert11xBlock5_0Pools cert11xAutos cert11xBucket4 5 cert11xBlock5_0 = true := by decide +kernel
lemma cert11xBlock5_0Mem : ∀ ns ∈ cert11xBlock5_0, Impossible cert11xG 5 (nodeValsBT cert11xW ns).toFinset := checkNodesBT_mem (by decide) cert11xPairs cert11xWOk (buildPoolsBT_sound cert11xSlicesOk) cert11xAutosOk cert11xBucket4Ok cert11xBlock5_0Ok
def cert11xBlock5_1Specs : List PoolSpec := [(3,[]),(0,[])]
def cert11xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert11xW cert11xR cert11xSlices cert11xBlock5_1Specs
def cert11xBlock5_1 : List NodeSpec := [([0,1,2,3,7,4],[0],[0]),([0,1,2,3,13,4],[],[]),([0,1,2,3,16,4],[1],[0])]
lemma cert11xBlock5_1Ok : checkNodesBT cert11xW cert11xG cert11xMask cert11xBlock5_1Pools cert11xAutos cert11xBucket4 5 cert11xBlock5_1 = true := by decide +kernel
lemma cert11xBlock5_1Mem : ∀ ns ∈ cert11xBlock5_1, Impossible cert11xG 5 (nodeValsBT cert11xW ns).toFinset := checkNodesBT_mem (by decide) cert11xPairs cert11xWOk (buildPoolsBT_sound cert11xSlicesOk) cert11xAutosOk cert11xBucket4Ok cert11xBlock5_1Ok
def cert11xBlock5_2Specs : List PoolSpec := [(2,[]),(1,[])]
def cert11xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert11xW cert11xR cert11xSlices cert11xBlock5_2Specs
def cert11xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[1],[0]),([0,1,2,3,4,18],[],[])]
lemma cert11xBlock5_2Ok : checkNodesBT cert11xW cert11xG cert11xMask cert11xBlock5_2Pools cert11xAutos cert11xBucket4 5 cert11xBlock5_2 = true := by decide +kernel
lemma cert11xBlock5_2Mem : ∀ ns ∈ cert11xBlock5_2, Impossible cert11xG 5 (nodeValsBT cert11xW ns).toFinset := checkNodesBT_mem (by decide) cert11xPairs cert11xWOk (buildPoolsBT_sound cert11xSlicesOk) cert11xAutosOk cert11xBucket4Ok cert11xBlock5_2Ok
def cert11xBlock5_3Specs : List PoolSpec := []
def cert11xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert11xW cert11xR cert11xSlices cert11xBlock5_3Specs
def cert11xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert11xBlock5_3Ok : checkNodesBT cert11xW cert11xG cert11xMask cert11xBlock5_3Pools cert11xAutos cert11xBucket4 5 cert11xBlock5_3 = true := by decide +kernel
lemma cert11xBlock5_3Mem : ∀ ns ∈ cert11xBlock5_3, Impossible cert11xG 5 (nodeValsBT cert11xW ns).toFinset := checkNodesBT_mem (by decide) cert11xPairs cert11xWOk (buildPoolsBT_sound cert11xSlicesOk) cert11xAutosOk cert11xBucket4Ok cert11xBlock5_3Ok
def cert11xNodes5 : List NodeSpec := cert11xBlock5_0 ++ cert11xBlock5_1 ++ cert11xBlock5_2 ++ cert11xBlock5_3
def cert11xBucket5 : BT (List (List Nat)) := buildBucketsBT cert11xW cert11xNodes5
lemma cert11xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert11xG 5 xs.toFinset) cert11xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert11xBlock5_0Mem cert11xBlock5_1Mem) cert11xBlock5_2Mem) cert11xBlock5_3Mem)
def cert11xBlock6_0Specs : List PoolSpec := [(3,[]),(2,[]),(4,[]),(1,[]),(0,[])]
def cert11xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert11xW cert11xR cert11xSlices cert11xBlock6_0Specs
def cert11xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert11xBlock6_0Ok : checkNodesBT cert11xW cert11xG cert11xMask cert11xBlock6_0Pools cert11xAutos cert11xBucket5 6 cert11xBlock6_0 = true := by decide +kernel
lemma cert11xBlock6_0Mem : ∀ ns ∈ cert11xBlock6_0, Impossible cert11xG 6 (nodeValsBT cert11xW ns).toFinset := checkNodesBT_mem (by decide) cert11xPairs cert11xWOk (buildPoolsBT_sound cert11xSlicesOk) cert11xAutosOk cert11xBucket5Ok cert11xBlock6_0Ok
def cert11xNodes6 : List NodeSpec := cert11xBlock6_0
def cert11xBucket6 : BT (List (List Nat)) := buildBucketsBT cert11xW cert11xNodes6
lemma cert11xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert11xG 6 xs.toFinset) cert11xBucket6 := buildBucketsBT_of_mem cert11xBlock6_0Mem
lemma cert11xBound : Lower cert11xR cert11xG 7 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,4,36),(VAR 6,8,72),(VAR 7,32,160)]) (by decide +kernel) cert11xBucket6Ok (by decide +kernel)
def cert16xR := varsOf 242
def cert16xG : Nat := 0xffffffffffffffffffffffffffff0000cccc0000cccc0000cccc0000cccc0000
lemma cert16xBound : Lower cert16xR cert16xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,128,192)]) (by decide +kernel) cert6xBound
def cert17xR := varsOf 242
def cert17xG : Nat := 0xffffffffffffffffffffffffffff0000ffffffffcccc0000ffffffffcccc0000
lemma cert17xBound : Lower cert17xR cert17xG 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) cert9xBound
def cert18xR := varsOf 242
def cert18xG : Nat := 0xffffffffffffffffffffffffffff0000ffffffffffffffffcccc0000cccc0000
lemma cert18xBound : Lower cert18xR cert18xG 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) cert6xBound
def cert20xR : List Nat := varsOf 180
def cert20xG : Nat := 0xffffffffffff0000ffffffffffff0000f0f0f0f000000000f0f0f0f000000000
def cert20xPos : List Nat := [36,36,52,52,144,148,160,160]
def cert20xNeg : List Nat := [4,32,20,48,16,20,32,128]
def cert20xMask : Nat := fullMask 8
def cert20xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert20xSteps : List (Nat × Nat × Nat) := []
def cert20xW : BT Decor := buildWiresBT 2 cert20xBase cert20xSteps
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
def cert20xSliceList : List (Option (Nat × Nat)) := []
def cert20xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert20xSliceList
lemma cert20xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert20xR cert20xG p.1 p.2) cert20xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert20xR cert20xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert20xEmpty : BT (List (List Nat)) := BT.empty
lemma cert20xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert20xG (3 - 1) xs.toFinset) cert20xEmpty := trivial
def cert20xBlock3_0Specs : List PoolSpec := []
def cert20xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert20xW cert20xR cert20xSlices cert20xBlock3_0Specs
def cert20xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert20xBlock3_0Ok : checkNodesBT cert20xW cert20xG cert20xMask cert20xBlock3_0Pools cert20xAutos cert20xEmpty 3 cert20xBlock3_0 = true := by decide +kernel
lemma cert20xBlock3_0Mem : ∀ ns ∈ cert20xBlock3_0, Impossible cert20xG 3 (nodeValsBT cert20xW ns).toFinset := checkNodesBT_mem (by decide) cert20xPairs cert20xWOk (buildPoolsBT_sound cert20xSlicesOk) cert20xAutosOk cert20xEmptyOk cert20xBlock3_0Ok
def cert20xNodes3 : List NodeSpec := cert20xBlock3_0
def cert20xBucket3 : BT (List (List Nat)) := buildBucketsBT cert20xW cert20xNodes3
lemma cert20xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert20xG 3 xs.toFinset) cert20xBucket3 := buildBucketsBT_of_mem cert20xBlock3_0Mem
lemma cert20xBound : Lower cert20xR cert20xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 4,128,144),(VAR 5,4,36),(VAR 7,16,144)]) (by decide +kernel) cert20xBucket3Ok (by decide +kernel)
def cert19xR : List Nat := varsOf 190
def cert19xG : Nat := 0xfffffffffffff000fffffffffffff000fcfcf0f0fcccf000fcfcf0f0fcccf000
def cert19xPos : List Nat := [12,12,14,14,18,18,22,22,26,26,28,28,36,36,38,50,50,52,140,140,144,144,148,152,160,162,168]
def cert19xNeg : List Nat := [4,8,6,10,2,16,6,20,10,24,20,24,4,32,6,34,48,20,132,136,16,128,20,24,128,34,136]
def cert19xMask : Nat := fullMask 27
def cert19xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x201c3fc,0x200c15c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4e7ccf,0x4654c5),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x48c0f0f,0x4880b0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf38ff0,0xd30ea0),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x703f000,0x201a000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7fc0000,0x52c0000)]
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
def cert19xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 2,4),some (subcubeFast 10 0,4),some (subcubeFast 4 8,4)]
def cert19xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert19xSliceList
lemma cert19xSlice0 : Slice cert19xR cert19xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert12xR) (qGoal := cert12xG) (by decide +kernel) cert12xBound
lemma cert19xSlice1 : Slice cert19xR cert19xG (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert20xR) (qGoal := cert20xG) (by decide +kernel) cert20xBound
lemma cert19xSlice2 : Slice cert19xR cert19xG (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert6xR) (qGoal := cert6xG) (by decide +kernel) cert6xBound
lemma cert19xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert19xR cert19xG p.1 p.2) cert19xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert19xR cert19xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert19xSlice0) (forall_cons (fun _ h => by cases h; exact cert19xSlice1) (forall_cons (fun _ h => by cases h; exact cert19xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert19xEmpty : BT (List (List Nat)) := BT.empty
lemma cert19xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert19xG (6 - 1) xs.toFinset) cert19xEmpty := trivial
def cert19xBlock6_0Specs : List PoolSpec := [(1,[]),(0,[]),(2,[])]
def cert19xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert19xW cert19xR cert19xSlices cert19xBlock6_0Specs
def cert19xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert19xBlock6_0Ok : checkNodesBT cert19xW cert19xG cert19xMask cert19xBlock6_0Pools cert19xAutos cert19xEmpty 6 cert19xBlock6_0 = true := by decide +kernel
lemma cert19xBlock6_0Mem : ∀ ns ∈ cert19xBlock6_0, Impossible cert19xG 6 (nodeValsBT cert19xW ns).toFinset := checkNodesBT_mem (by decide) cert19xPairs cert19xWOk (buildPoolsBT_sound cert19xSlicesOk) cert19xAutosOk cert19xEmptyOk cert19xBlock6_0Ok
def cert19xNodes6 : List NodeSpec := cert19xBlock6_0
def cert19xBucket6 : BT (List (List Nat)) := buildBucketsBT cert19xW cert19xNodes6
lemma cert19xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert19xG 6 xs.toFinset) cert19xBucket6 := buildBucketsBT_of_mem cert19xBlock6_0Mem
lemma cert19xBound : Lower cert19xR cert19xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,2,18),(VAR 5,4,36),(VAR 7,16,144)]) (by decide +kernel) cert19xBucket6Ok (by decide +kernel)
def cert22xR : List Nat := varsOf 216
def cert22xG : Nat := 0xffffffffffffffffffff0000ffff0000ff00ff00ff00ff000000000000000000
def cert22xPos : List Nat := [72,72,88,88,144,152,192,192]
def cert22xNeg : List Nat := [8,64,24,80,16,24,64,128]
def cert22xMask : Nat := fullMask 8
def cert22xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2f,0x25),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3c,0x3c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert22xSteps : List (Nat × Nat × Nat) := []
def cert22xW : BT Decor := buildWiresBT 2 cert22xBase cert22xSteps
def cert22xAutoList : List (List (Nat × Nat)) := [[]]
def cert22xAutos : BT (List (Nat × Nat)) := btOfList 1 cert22xAutoList
lemma cert22xPairs : goodPairs cert22xG cert22xPos cert22xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert22xBaseOk : ∀ x ∈ cert22xBase, faithful cert22xPos cert22xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert22xWOk : btAll (fun x => faithful cert22xPos cert22xNeg x ∧ x.1 < 2^256) cert22xW := buildWiresBT_faithful cert22xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert22xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert22xG = cert22xG) cert22xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert22xSliceList : List (Option (Nat × Nat)) := []
def cert22xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert22xSliceList
lemma cert22xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert22xR cert22xG p.1 p.2) cert22xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert22xR cert22xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert22xEmpty : BT (List (List Nat)) := BT.empty
lemma cert22xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert22xG (3 - 1) xs.toFinset) cert22xEmpty := trivial
def cert22xBlock3_0Specs : List PoolSpec := []
def cert22xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert22xW cert22xR cert22xSlices cert22xBlock3_0Specs
def cert22xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert22xBlock3_0Ok : checkNodesBT cert22xW cert22xG cert22xMask cert22xBlock3_0Pools cert22xAutos cert22xEmpty 3 cert22xBlock3_0 = true := by decide +kernel
lemma cert22xBlock3_0Mem : ∀ ns ∈ cert22xBlock3_0, Impossible cert22xG 3 (nodeValsBT cert22xW ns).toFinset := checkNodesBT_mem (by decide) cert22xPairs cert22xWOk (buildPoolsBT_sound cert22xSlicesOk) cert22xAutosOk cert22xEmptyOk cert22xBlock3_0Ok
def cert22xNodes3 : List NodeSpec := cert22xBlock3_0
def cert22xBucket3 : BT (List (List Nat)) := buildBucketsBT cert22xW cert22xNodes3
lemma cert22xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert22xG 3 xs.toFinset) cert22xBucket3 := buildBucketsBT_of_mem cert22xBlock3_0Mem
lemma cert22xBound : Lower cert22xR cert22xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 4,128,144),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert22xBucket3Ok (by decide +kernel)
def cert21xR : List Nat := varsOf 222
def cert21xG : Nat := 0xfffffffffffffffffffff000fffff000ffccff00ffccff00fcccf000fcccf000
def cert21xPos : List Nat := [12,12,14,14,18,18,22,22,26,26,28,28,72,72,74,82,82,88,140,140,144,144,148,152,194,196]
def cert21xNeg : List Nat := [4,8,6,10,2,16,6,20,10,24,20,24,8,64,10,66,80,24,132,136,16,128,20,24,66,132]
def cert21xMask : Nat := fullMask 26
def cert21xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x101c3fc,0x100c15c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x24c0ccf,0x24404c5),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8e7f0f,0x8a5b0a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf38ff0,0xd30ea0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x303f000,0x101a000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fc0000,0x22c0000)]
def cert21xSteps : List (Nat × Nat × Nat) := []
def cert21xW : BT Decor := buildWiresBT 3 cert21xBase cert21xSteps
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
def cert21xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 2,4),some (subcubeFast 8 4,4),some (subcubeFast 6 0,4)]
def cert21xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert21xSliceList
lemma cert21xSlice0 : Slice cert21xR cert21xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert13xR) (qGoal := cert13xG) (by decide +kernel) cert13xBound
lemma cert21xSlice1 : Slice cert21xR cert21xG (subcubeFast 8 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert21xSlice2 : Slice cert21xR cert21xG (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert22xR) (qGoal := cert22xG) (by decide +kernel) cert22xBound
lemma cert21xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert21xR cert21xG p.1 p.2) cert21xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert21xR cert21xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert21xSlice0) (forall_cons (fun _ h => by cases h; exact cert21xSlice1) (forall_cons (fun _ h => by cases h; exact cert21xSlice2) (fun _ h => (List.not_mem_nil h).elim))))
def cert21xEmpty : BT (List (List Nat)) := BT.empty
lemma cert21xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert21xG (6 - 1) xs.toFinset) cert21xEmpty := trivial
def cert21xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[]),(1,[])]
def cert21xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert21xW cert21xR cert21xSlices cert21xBlock6_0Specs
def cert21xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
lemma cert21xBlock6_0Ok : checkNodesBT cert21xW cert21xG cert21xMask cert21xBlock6_0Pools cert21xAutos cert21xEmpty 6 cert21xBlock6_0 = true := by decide +kernel
lemma cert21xBlock6_0Mem : ∀ ns ∈ cert21xBlock6_0, Impossible cert21xG 6 (nodeValsBT cert21xW ns).toFinset := checkNodesBT_mem (by decide) cert21xPairs cert21xWOk (buildPoolsBT_sound cert21xSlicesOk) cert21xAutosOk cert21xEmptyOk cert21xBlock6_0Ok
def cert21xNodes6 : List NodeSpec := cert21xBlock6_0
def cert21xBucket6 : BT (List (List Nat)) := buildBucketsBT cert21xW cert21xNodes6
lemma cert21xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert21xG 6 xs.toFinset) cert21xBucket6 := buildBucketsBT_of_mem cert21xBlock6_0Mem
lemma cert21xBound : Lower cert21xR cert21xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,2,18),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert21xBucket6Ok (by decide +kernel)
def cert23xR : List Nat := varsOf 246
def cert23xG : Nat := 0xffffffffffffffffffffffffffff0000fcfcf0f0cccc0000fcfcf0f0cccc0000
def cert23xPos : List Nat := [18,18,22,22,36,36,38,38,50,50,52,52,82,82,100,100,144,144,148,160,162,192,192,194,194,196,196]
def cert23xNeg : List Nat := [2,16,6,20,4,32,6,34,34,48,20,48,66,80,68,96,16,128,20,128,34,64,128,66,130,68,132]
def cert23xMask : Nat := fullMask 27
def cert23xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x19033cf,0x19011c5),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x604ccfc,0x604445c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x73f0f,0x52e0a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x18cff0,0x108ba0),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e0f000,0x2a0f000),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x54a0000)]
def cert23xSteps : List (Nat × Nat × Nat) := [(3,4,5)]
def cert23xW : BT Decor := buildWiresBT 3 cert23xBase cert23xSteps
def cert23xAutoList : List (List (Nat × Nat)) := [[]]
def cert23xAutos : BT (List (Nat × Nat)) := btOfList 1 cert23xAutoList
lemma cert23xPairs : goodPairs cert23xG cert23xPos cert23xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert23xBaseOk : ∀ x ∈ cert23xBase, faithful cert23xPos cert23xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert23xWOk : btAll (fun x => faithful cert23xPos cert23xNeg x ∧ x.1 < 2^256) cert23xW := buildWiresBT_faithful cert23xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert23xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert23xG = cert23xG) cert23xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert23xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 68 0,4),some (subcubeFast 32 4,4),some (subcubeFast 18 0,4),some (subcubeFast 16 2,4)]
def cert23xSlices : BT (Option (Nat × Nat)) := btOfList 2 cert23xSliceList
lemma cert23xSlice0 : Slice cert23xR cert23xG (subcubeFast 68 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert6xR) (qGoal := cert6xG) (by decide +kernel) cert6xBound
lemma cert23xSlice1 : Slice cert23xR cert23xG (subcubeFast 32 4) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert23xSlice2 : Slice cert23xR cert23xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert23xSlice3 : Slice cert23xR cert23xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert14xR) (qGoal := cert14xG) (by decide +kernel) cert14xBound
lemma cert23xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert23xR cert23xG p.1 p.2) cert23xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert23xR cert23xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert23xSlice0) (forall_cons (fun _ h => by cases h; exact cert23xSlice1) (forall_cons (fun _ h => by cases h; exact cert23xSlice2) (forall_cons (fun _ h => by cases h; exact cert23xSlice3) (fun _ h => (List.not_mem_nil h).elim)))))
def cert23xEmpty : BT (List (List Nat)) := BT.empty
lemma cert23xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert23xG (5 - 1) xs.toFinset) cert23xEmpty := trivial
def cert23xBlock5_0Specs : List PoolSpec := []
def cert23xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert23xW cert23xR cert23xSlices cert23xBlock5_0Specs
def cert23xBlock5_0 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
lemma cert23xBlock5_0Ok : checkNodesBT cert23xW cert23xG cert23xMask cert23xBlock5_0Pools cert23xAutos cert23xEmpty 5 cert23xBlock5_0 = true := by decide +kernel
lemma cert23xBlock5_0Mem : ∀ ns ∈ cert23xBlock5_0, Impossible cert23xG 5 (nodeValsBT cert23xW ns).toFinset := checkNodesBT_mem (by decide) cert23xPairs cert23xWOk (buildPoolsBT_sound cert23xSlicesOk) cert23xAutosOk cert23xEmptyOk cert23xBlock5_0Ok
def cert23xNodes5 : List NodeSpec := cert23xBlock5_0
def cert23xBucket5 : BT (List (List Nat)) := buildBucketsBT cert23xW cert23xNodes5
lemma cert23xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert23xG 5 xs.toFinset) cert23xBucket5 := buildBucketsBT_of_mem cert23xBlock5_0Mem
def cert23xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def cert23xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert23xW cert23xR cert23xSlices cert23xBlock6_0Specs
def cert23xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
lemma cert23xBlock6_0Ok : checkNodesBT cert23xW cert23xG cert23xMask cert23xBlock6_0Pools cert23xAutos cert23xBucket5 6 cert23xBlock6_0 = true := by decide +kernel
lemma cert23xBlock6_0Mem : ∀ ns ∈ cert23xBlock6_0, Impossible cert23xG 6 (nodeValsBT cert23xW ns).toFinset := checkNodesBT_mem (by decide) cert23xPairs cert23xWOk (buildPoolsBT_sound cert23xSlicesOk) cert23xAutosOk cert23xBucket5Ok cert23xBlock6_0Ok
def cert23xNodes6 : List NodeSpec := cert23xBlock6_0
def cert23xBucket6 : BT (List (List Nat)) := buildBucketsBT cert23xW cert23xNodes6
lemma cert23xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert23xG 6 xs.toFinset) cert23xBucket6 := buildBucketsBT_of_mem cert23xBlock6_0Mem
lemma cert23xBound : Lower cert23xR cert23xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,32,36),(VAR 4,2,18),(VAR 5,4,36),(VAR 6,128,192),(VAR 7,16,144)]) (by decide +kernel) cert23xBucket6Ok (by decide +kernel)
def cert24xR : List Nat := varsOf 250
def cert24xG : Nat := 0xffffffffffffffffffffffffffff0000ffccff00ffccff00cccc0000cccc0000
def cert24xPos : List Nat := [18,18,26,26,50,50,72,72,74,74,82,82,88,88,104,104,144,144,152,160,160,162,162,168,168,192,192]
def cert24xNeg : List Nat := [2,16,10,24,34,48,8,64,10,66,66,80,24,80,40,96,16,128,24,32,128,34,130,40,136,64,128]
def cert24xMask : Nat := fullMask 27
def cert24xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x600f3f,0x600715),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x184f3cc,0x184514c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x73c3f,0x5382a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1f8c030,0xa8c030),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x600ffc0,0x200ae80),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x7ff0000,0x5520000)]
def cert24xSteps : List (Nat × Nat × Nat) := [(3,3,5)]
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
def cert24xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 72 0,4),some (subcubeFast 64 8,4),some (subcubeFast 40 0,4),some (subcubeFast 18 0,4),some (subcubeFast 16 2,4)]
def cert24xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert24xSliceList
lemma cert24xSlice0 : Slice cert24xR cert24xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert6xR) (qGoal := cert6xG) (by decide +kernel) cert6xBound
lemma cert24xSlice1 : Slice cert24xR cert24xG (subcubeFast 64 8) 4 := slice_fast_direct (zDead := 0) (qRoots := cert6xR) (qGoal := cert6xG) (by decide +kernel) cert6xBound
lemma cert24xSlice2 : Slice cert24xR cert24xG (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert9xR) (qGoal := cert9xG) (by decide +kernel) cert9xBound
lemma cert24xSlice3 : Slice cert24xR cert24xG (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert24xSlice4 : Slice cert24xR cert24xG (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := cert15xR) (qGoal := cert15xG) (by decide +kernel) cert15xBound
lemma cert24xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert24xR cert24xG p.1 p.2) cert24xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert24xR cert24xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert24xSlice0) (forall_cons (fun _ h => by cases h; exact cert24xSlice1) (forall_cons (fun _ h => by cases h; exact cert24xSlice2) (forall_cons (fun _ h => by cases h; exact cert24xSlice3) (forall_cons (fun _ h => by cases h; exact cert24xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert24xEmpty : BT (List (List Nat)) := BT.empty
lemma cert24xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert24xG (5 - 1) xs.toFinset) cert24xEmpty := trivial
def cert24xBlock5_0Specs : List PoolSpec := []
def cert24xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert24xW cert24xR cert24xSlices cert24xBlock5_0Specs
def cert24xBlock5_0 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
lemma cert24xBlock5_0Ok : checkNodesBT cert24xW cert24xG cert24xMask cert24xBlock5_0Pools cert24xAutos cert24xEmpty 5 cert24xBlock5_0 = true := by decide +kernel
lemma cert24xBlock5_0Mem : ∀ ns ∈ cert24xBlock5_0, Impossible cert24xG 5 (nodeValsBT cert24xW ns).toFinset := checkNodesBT_mem (by decide) cert24xPairs cert24xWOk (buildPoolsBT_sound cert24xSlicesOk) cert24xAutosOk cert24xEmptyOk cert24xBlock5_0Ok
def cert24xNodes5 : List NodeSpec := cert24xBlock5_0
def cert24xBucket5 : BT (List (List Nat)) := buildBucketsBT cert24xW cert24xNodes5
lemma cert24xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert24xG 5 xs.toFinset) cert24xBucket5 := buildBucketsBT_of_mem cert24xBlock5_0Mem
def cert24xBlock6_0Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def cert24xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert24xW cert24xR cert24xSlices cert24xBlock6_0Specs
def cert24xBlock6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0])]
lemma cert24xBlock6_0Ok : checkNodesBT cert24xW cert24xG cert24xMask cert24xBlock6_0Pools cert24xAutos cert24xBucket5 6 cert24xBlock6_0 = true := by decide +kernel
lemma cert24xBlock6_0Mem : ∀ ns ∈ cert24xBlock6_0, Impossible cert24xG 6 (nodeValsBT cert24xW ns).toFinset := checkNodesBT_mem (by decide) cert24xPairs cert24xWOk (buildPoolsBT_sound cert24xSlicesOk) cert24xAutosOk cert24xBucket5Ok cert24xBlock6_0Ok
def cert24xNodes6 : List NodeSpec := cert24xBlock6_0
def cert24xBucket6 : BT (List (List Nat)) := buildBucketsBT cert24xW cert24xNodes6
lemma cert24xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert24xG 6 xs.toFinset) cert24xBucket6 := buildBucketsBT_of_mem cert24xBlock6_0Mem
lemma cert24xBound : Lower cert24xR cert24xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,64,72),(VAR 4,2,18),(VAR 5,128,160),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert24xBucket6Ok (by decide +kernel)
def cert1xR : List Nat := varsOf 254
def cert1xG : Nat := 0xfffffffffffffffffffffffffffff000fffcfff0ffccff00fcfcf0f0fcccf000
def cert1xPos : List Nat := [12,12,12,12,12,12,14,14,18,18,22,22,26,26,28,28,36,36,36,36,36,36,38,38,44,50,50,52,52,72,72,72,72,74,76,82,82,88,100,100,102,102,104,104,106,106,116,116,120,120,140,140,140,140,142,142,144,144,148,152,160,160,160,162,164,168,168,170,170,176,192,192,192,192,196,198,198,200,208,224]
def cert1xNeg : List Nat := [4,8,40,68,132,136,6,10,2,16,6,20,10,24,20,24,4,32,40,68,96,132,6,34,40,34,48,20,48,8,64,96,136,10,68,66,80,24,68,96,70,98,40,96,42,98,84,112,56,112,4,8,132,136,134,138,16,128,20,24,0,128,136,34,132,40,136,42,138,48,0,64,128,132,132,70,134,136,80,96]
def cert1xMask : Nat := fullMask 80
def cert1xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x181880c0331a06c03fc0,0x181880c0330a02c015c0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1c0104fcc3c419ffccff,0x1e010454414408694c59),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x201e08ff3c27e100f0ff,0x201e48a914232104b0a6),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x40200f03c0381e00ff00,0x40200d03c0301c00ea00),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x803ff003ffc01fff0000,0x802a8003be8097960004),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffc00003ffffe0000000,0xc8800002ebdcc0180008),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffffffc000000000000,0x371562f0000100200030)]
def cert1xSteps : List (Nat × Nat × Nat) := [(1,1,2),(1,1,4),(1,1,5),(3,2,9),(3,5,6),(0,2,9),(2,9,6),(1,1,6),(3,4,14),(3,5,14),(3,1,6),(1,17,2),(1,17,5),(1,2,4),(3,1,20),(3,4,6),(0,1,20),(2,20,6),(1,2,5),(1,2,6),(3,4,26),(3,5,26),(3,2,6),(1,29,1),(1,29,4),(1,4,5),(1,4,6),(1,5,6),(1,32,6),(2,32,6),(3,5,33),(1,22,5),(3,4,34),(1,11,4)]
def cert1xW : BT Decor := buildWiresBT 6 cert1xBase cert1xSteps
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
def cert1xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 2,5),some (subcubeFast 128 16,5),some (subcubeFast 72 0,5),some (subcubeFast 64 8,5),some (subcubeFast 36 0,5),some (subcubeFast 32 4,5),some (subcubeFast 18 0,7),some (subcubeFast 16 2,7),some (subcubeFast 12 0,5),some (subcubeFast 8 4,5),some (subcubeFast 4 8,5),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 8 0,7),some (subcubeFast 4 0,7)]
def cert1xSlices : BT (Option (Nat × Nat)) := btOfList 4 cert1xSliceList
lemma cert1xSlice0 : Slice cert1xR cert1xG (subcubeFast 128 2) 5 := slice_fast_direct (zDead := 0) (qRoots := cert2xR) (qGoal := cert2xG) (by decide +kernel) cert2xBound
lemma cert1xSlice1 : Slice cert1xR cert1xG (subcubeFast 128 16) 5 := slice_fast_direct (zDead := 0) (qRoots := cert4xR) (qGoal := cert4xG) (by decide +kernel) cert4xBound
lemma cert1xSlice2 : Slice cert1xR cert1xG (subcubeFast 72 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert5xR) (qGoal := cert5xG) (by decide +kernel) cert5xBound
lemma cert1xSlice3 : Slice cert1xR cert1xG (subcubeFast 64 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert7xR) (qGoal := cert7xG) (by decide +kernel) cert7xBound
lemma cert1xSlice4 : Slice cert1xR cert1xG (subcubeFast 36 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert8xR) (qGoal := cert8xG) (by decide +kernel) cert8xBound
lemma cert1xSlice5 : Slice cert1xR cert1xG (subcubeFast 32 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert10xR) (qGoal := cert10xG) (by decide +kernel) cert10xBound
lemma cert1xSlice6 : Slice cert1xR cert1xG (subcubeFast 18 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert1xSlice7 : Slice cert1xR cert1xG (subcubeFast 16 2) 7 := slice_fast_direct (zDead := 0) (qRoots := cert11xR) (qGoal := cert11xG) (by decide +kernel) cert11xBound
lemma cert1xSlice8 : Slice cert1xR cert1xG (subcubeFast 12 0) 5 := slice_fast_direct (zDead := 0) (qRoots := cert16xR) (qGoal := cert16xG) (by decide +kernel) cert16xBound
lemma cert1xSlice9 : Slice cert1xR cert1xG (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := cert17xR) (qGoal := cert17xG) (by decide +kernel) cert17xBound
lemma cert1xSlice10 : Slice cert1xR cert1xG (subcubeFast 4 8) 5 := slice_fast_direct (zDead := 0) (qRoots := cert18xR) (qGoal := cert18xG) (by decide +kernel) cert18xBound
lemma cert1xSlice11 : Slice cert1xR cert1xG (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert19xR) (qGoal := cert19xG) (by decide +kernel) cert19xBound
lemma cert1xSlice12 : Slice cert1xR cert1xG (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert21xR) (qGoal := cert21xG) (by decide +kernel) cert21xBound
lemma cert1xSlice13 : Slice cert1xR cert1xG (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert23xR) (qGoal := cert23xG) (by decide +kernel) cert23xBound
lemma cert1xSlice14 : Slice cert1xR cert1xG (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := cert24xR) (qGoal := cert24xG) (by decide +kernel) cert24xBound
lemma cert1xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert1xR cert1xG p.1 p.2) cert1xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert1xR cert1xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert1xSlice0) (forall_cons (fun _ h => by cases h; exact cert1xSlice1) (forall_cons (fun _ h => by cases h; exact cert1xSlice2) (forall_cons (fun _ h => by cases h; exact cert1xSlice3) (forall_cons (fun _ h => by cases h; exact cert1xSlice4) (forall_cons (fun _ h => by cases h; exact cert1xSlice5) (forall_cons (fun _ h => by cases h; exact cert1xSlice6) (forall_cons (fun _ h => by cases h; exact cert1xSlice7) (forall_cons (fun _ h => by cases h; exact cert1xSlice8) (forall_cons (fun _ h => by cases h; exact cert1xSlice9) (forall_cons (fun _ h => by cases h; exact cert1xSlice10) (forall_cons (fun _ h => by cases h; exact cert1xSlice11) (forall_cons (fun _ h => by cases h; exact cert1xSlice12) (forall_cons (fun _ h => by cases h; exact cert1xSlice13) (forall_cons (fun _ h => by cases h; exact cert1xSlice14) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))
def cert1xEmpty : BT (List (List Nat)) := BT.empty
lemma cert1xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG (6 - 1) xs.toFinset) cert1xEmpty := trivial
def cert1xBlock6_0Specs : List PoolSpec := []
def cert1xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock6_0Specs
def cert1xBlock6_0 : List NodeSpec := [([11,0,1,12,3,4,6],[],[]),([22,0,23,2,3,5,6],[],[])]
lemma cert1xBlock6_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock6_0Pools cert1xAutos cert1xEmpty 6 cert1xBlock6_0 = true := by decide +kernel
lemma cert1xBlock6_0Mem : ∀ ns ∈ cert1xBlock6_0, Impossible cert1xG 6 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xEmptyOk cert1xBlock6_0Ok
def cert1xNodes6 : List NodeSpec := cert1xBlock6_0
def cert1xBucket6 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes6
lemma cert1xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 6 xs.toFinset) cert1xBucket6 := buildBucketsBT_of_mem cert1xBlock6_0Mem
def cert1xBlock7_0Specs : List PoolSpec := [(8,[]),(4,[]),(7,[(1,4,5),(2,32,6)])]
def cert1xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 2 cert1xW cert1xR cert1xSlices cert1xBlock7_0Specs
def cert1xBlock7_0 : List NodeSpec := [([24,0,1,2,3,4,5,6],[0],[]),([13,0,1,2,3,4,5,6],[1],[]),([36,0,1,2,3,4,5,6],[2],[])]
lemma cert1xBlock7_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock7_0Pools cert1xAutos cert1xBucket6 7 cert1xBlock7_0 = true := by decide +kernel
lemma cert1xBlock7_0Mem : ∀ ns ∈ cert1xBlock7_0, Impossible cert1xG 7 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket6Ok cert1xBlock7_0Ok
def cert1xBlock7_1Specs : List PoolSpec := [(4,[]),(6,[(1,2,6),(3,5,26)]),(7,[(1,2,6),(3,5,26)])]
def cert1xBlock7_1Pools : BT (Option BoundPool) := buildPoolsBT 2 cert1xW cert1xR cert1xSlices cert1xBlock7_1Specs
def cert1xBlock7_1 : List NodeSpec := [([11,0,1,2,3,4,9,6],[0],[0]),([16,0,1,2,3,4,5,6],[],[]),([28,0,1,2,3,4,6],[1,2],[])]
lemma cert1xBlock7_1Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock7_1Pools cert1xAutos cert1xBucket6 7 cert1xBlock7_1 = true := by decide +kernel
lemma cert1xBlock7_1Mem : ∀ ns ∈ cert1xBlock7_1, Impossible cert1xG 7 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket6Ok cert1xBlock7_1Ok
def cert1xBlock7_2Specs : List PoolSpec := [(8,[]),(6,[(1,1,6),(3,4,14)]),(7,[(1,1,6),(3,4,14)])]
def cert1xBlock7_2Pools : BT (Option BoundPool) := buildPoolsBT 2 cert1xW cert1xR cert1xSlices cert1xBlock7_2Specs
def cert1xBlock7_2 : List NodeSpec := [([37,0,1,2,3,4,5,6],[],[]),([22,0,1,2,3,20,5,6],[0],[0]),([15,0,1,2,3,5,6],[1,2],[])]
lemma cert1xBlock7_2Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock7_2Pools cert1xAutos cert1xBucket6 7 cert1xBlock7_2 = true := by decide +kernel
lemma cert1xBlock7_2Mem : ∀ ns ∈ cert1xBlock7_2, Impossible cert1xG 7 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket6Ok cert1xBlock7_2Ok
def cert1xBlock7_3Specs : List PoolSpec := [(6,[(1,1,5),(3,2,9)]),(7,[(1,1,5),(3,2,9)])]
def cert1xBlock7_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock7_3Specs
def cert1xBlock7_3 : List NodeSpec := [([27,0,1,2,3,4,5,6],[],[]),([39,0,1,2,3,4,5,6],[],[]),([10,0,1,3,4,5,6],[0,1],[])]
lemma cert1xBlock7_3Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock7_3Pools cert1xAutos cert1xBucket6 7 cert1xBlock7_3 = true := by decide +kernel
lemma cert1xBlock7_3Mem : ∀ ns ∈ cert1xBlock7_3, Impossible cert1xG 7 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket6Ok cert1xBlock7_3Ok
def cert1xBlock7_4Specs : List PoolSpec := [(6,[(1,2,4),(3,1,20)]),(7,[(1,2,4),(3,1,20)])]
def cert1xBlock7_4Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock7_4Specs
def cert1xBlock7_4 : List NodeSpec := [([21,0,2,3,4,5,6],[0,1],[]),([0,1,2,3,4,40,5,6],[],[]),([0,1,2,3,4,31,5,6],[],[])]
lemma cert1xBlock7_4Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock7_4Pools cert1xAutos cert1xBucket6 7 cert1xBlock7_4 = true := by decide +kernel
lemma cert1xBlock7_4Mem : ∀ ns ∈ cert1xBlock7_4, Impossible cert1xG 7 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket6Ok cert1xBlock7_4Ok
def cert1xBlock7_5Specs : List PoolSpec := []
def cert1xBlock7_5Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock7_5Specs
def cert1xBlock7_5 : List NodeSpec := [([0,1,2,3,4,5,38,6],[],[]),([0,1,2,3,4,5,19,6],[],[]),([0,1,2,3,4,5,6,35],[],[])]
lemma cert1xBlock7_5Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock7_5Pools cert1xAutos cert1xBucket6 7 cert1xBlock7_5 = true := by decide +kernel
lemma cert1xBlock7_5Mem : ∀ ns ∈ cert1xBlock7_5, Impossible cert1xG 7 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket6Ok cert1xBlock7_5Ok
def cert1xBlock7_6Specs : List PoolSpec := [(0,[]),(1,[])]
def cert1xBlock7_6Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock7_6Specs
def cert1xBlock7_6 : List NodeSpec := [([0,1,2,3,4,32,6,34],[0],[]),([0,1,2,3,5,32,6,33],[0],[]),([0,1,18,3,4,5,6],[1],[])]
lemma cert1xBlock7_6Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock7_6Pools cert1xAutos cert1xBucket6 7 cert1xBlock7_6 = true := by decide +kernel
lemma cert1xBlock7_6Mem : ∀ ns ∈ cert1xBlock7_6, Impossible cert1xG 7 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket6Ok cert1xBlock7_6Ok
def cert1xBlock7_7Specs : List PoolSpec := [(1,[])]
def cert1xBlock7_7Pools : BT (Option BoundPool) := buildPoolsBT 1 cert1xW cert1xR cert1xSlices cert1xBlock7_7Specs
def cert1xBlock7_7 : List NodeSpec := [([0,30,2,3,4,5,6],[0],[])]
lemma cert1xBlock7_7Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock7_7Pools cert1xAutos cert1xBucket6 7 cert1xBlock7_7 = true := by decide +kernel
lemma cert1xBlock7_7Mem : ∀ ns ∈ cert1xBlock7_7, Impossible cert1xG 7 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket6Ok cert1xBlock7_7Ok
def cert1xNodes7 : List NodeSpec := cert1xBlock7_0 ++ cert1xBlock7_1 ++ cert1xBlock7_2 ++ cert1xBlock7_3 ++ cert1xBlock7_4 ++ cert1xBlock7_5 ++ cert1xBlock7_6 ++ cert1xBlock7_7
def cert1xBucket7 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes7
lemma cert1xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 7 xs.toFinset) cert1xBucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append cert1xBlock7_0Mem cert1xBlock7_1Mem) cert1xBlock7_2Mem) cert1xBlock7_3Mem) cert1xBlock7_4Mem) cert1xBlock7_5Mem) cert1xBlock7_6Mem) cert1xBlock7_7Mem)
def cert1xBlock8_0Specs : List PoolSpec := [(3,[]),(9,[]),(4,[]),(5,[]),(11,[]),(14,[]),(12,[]),(1,[]),(7,[]),(10,[]),(2,[]),(6,[(3,2,6)]),(6,[(3,4,6)]),(14,[(3,4,6)]),(6,[(3,5,6)]),(13,[(3,5,6)])]
def cert1xBlock8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 cert1xW cert1xR cert1xSlices cert1xBlock8_0Specs
def cert1xBlock8_0 : List NodeSpec := [([11,0,1,2,3,4,5,6],[0,1,2,4,7,8,14,15],[0]),([22,0,1,2,3,4,5,6],[3,6,7,8,9,10,12,13],[0]),([29,0,1,2,3,4,5,6],[0,2,5,7,8,9,11],[0])]
lemma cert1xBlock8_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock8_0Pools cert1xAutos cert1xBucket7 8 cert1xBlock8_0 = true := by decide +kernel
lemma cert1xBlock8_0Mem : ∀ ns ∈ cert1xBlock8_0, Impossible cert1xG 8 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket7Ok cert1xBlock8_0Ok
def cert1xBlock8_1Specs : List PoolSpec := [(3,[]),(8,[]),(6,[(1,1,2)]),(7,[(1,1,2)]),(9,[]),(4,[]),(6,[(1,1,4)]),(7,[(1,1,4)]),(5,[]),(13,[]),(1,[]),(6,[(3,1,6)]),(7,[])]
def cert1xBlock8_1Pools : BT (Option BoundPool) := buildPoolsBT 4 cert1xW cert1xR cert1xSlices cert1xBlock8_1Specs
def cert1xBlock8_1 : List NodeSpec := [([17,0,1,2,3,4,5,6],[0,4,8,9,10,11,12],[0]),([0,1,2,7,3,4,5,6],[0,1,2,3],[]),([0,1,2,3,4,8,5,6],[4,5,6,7],[])]
lemma cert1xBlock8_1Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock8_1Pools cert1xAutos cert1xBucket7 8 cert1xBlock8_1 = true := by decide +kernel
lemma cert1xBlock8_1Mem : ∀ ns ∈ cert1xBlock8_1, Impossible cert1xG 8 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket7Ok cert1xBlock8_1Ok
def cert1xBlock8_2Specs : List PoolSpec := [(3,[]),(9,[]),(6,[(1,1,5)]),(5,[]),(11,[]),(0,[]),(13,[]),(14,[]),(7,[(1,1,5)]),(12,[]),(6,[(1,2,4)]),(10,[]),(7,[(1,2,4)]),(2,[]),(6,[(1,2,5)]),(7,[(1,2,5)])]
def cert1xBlock8_2Pools : BT (Option BoundPool) := buildPoolsBT 4 cert1xW cert1xR cert1xSlices cert1xBlock8_2Specs
def cert1xBlock8_2 : List NodeSpec := [([0,1,2,3,4,20,5,6],[0,5,6,7,9,10,11,12],[0]),([0,1,2,3,4,5,9,6],[1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,5,25,6],[11,13,14,15],[])]
lemma cert1xBlock8_2Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock8_2Pools cert1xAutos cert1xBucket7 8 cert1xBlock8_2 = true := by decide +kernel
lemma cert1xBlock8_2Mem : ∀ ns ∈ cert1xBlock8_2, Impossible cert1xG 8 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket7Ok cert1xBlock8_2Ok
def cert1xBlock8_3Specs : List PoolSpec := [(3,[]),(8,[]),(9,[]),(4,[]),(5,[]),(11,[]),(0,[]),(13,[]),(14,[]),(6,[(1,1,6)]),(12,[]),(7,[(1,1,6)]),(10,[]),(6,[(1,2,6)]),(7,[(1,2,6)]),(6,[(1,4,5)]),(7,[(1,4,5)]),(13,[(1,4,5)]),(14,[(1,4,5)])]
def cert1xBlock8_3Pools : BT (Option BoundPool) := buildPoolsBT 5 cert1xW cert1xR cert1xSlices cert1xBlock8_3Specs
def cert1xBlock8_3 : List NodeSpec := [([0,1,2,3,4,5,32,6],[0,1,4,5,6,10,15,16,17,18],[0]),([0,1,2,3,4,5,6,14],[0,2,4,8,9,10,11],[0]),([0,1,2,3,4,5,6,26],[0,3,5,7,12,13,14],[0])]
lemma cert1xBlock8_3Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock8_3Pools cert1xAutos cert1xBucket7 8 cert1xBlock8_3 = true := by decide +kernel
lemma cert1xBlock8_3Mem : ∀ ns ∈ cert1xBlock8_3, Impossible cert1xG 8 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket7Ok cert1xBlock8_3Ok
def cert1xBlock8_4Specs : List PoolSpec := [(3,[]),(9,[]),(4,[]),(5,[]),(11,[]),(0,[]),(12,[]),(10,[]),(2,[]),(6,[(1,4,6)]),(7,[(1,4,6)]),(6,[(1,5,6)]),(7,[(1,5,6)])]
def cert1xBlock8_4Pools : BT (Option BoundPool) := buildPoolsBT 4 cert1xW cert1xR cert1xSlices cert1xBlock8_4Specs
def cert1xBlock8_4 : List NodeSpec := [([0,1,2,3,4,5,6,33],[3,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,34],[0,1,2,4,5,11,12],[0])]
lemma cert1xBlock8_4Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock8_4Pools cert1xAutos cert1xBucket7 8 cert1xBlock8_4 = true := by decide +kernel
lemma cert1xBlock8_4Mem : ∀ ns ∈ cert1xBlock8_4, Impossible cert1xG 8 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket7Ok cert1xBlock8_4Ok
def cert1xNodes8 : List NodeSpec := cert1xBlock8_0 ++ cert1xBlock8_1 ++ cert1xBlock8_2 ++ cert1xBlock8_3 ++ cert1xBlock8_4
def cert1xBucket8 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes8
lemma cert1xBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 8 xs.toFinset) cert1xBucket8 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append cert1xBlock8_0Mem cert1xBlock8_1Mem) cert1xBlock8_2Mem) cert1xBlock8_3Mem) cert1xBlock8_4Mem)
def cert1xBlock9_0Specs : List PoolSpec := [(11,[]),(13,[]),(14,[]),(12,[]),(7,[]),(6,[])]
def cert1xBlock9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert1xW cert1xR cert1xSlices cert1xBlock9_0Specs
def cert1xBlock9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5],[0])]
lemma cert1xBlock9_0Ok : checkNodesBT cert1xW cert1xG cert1xMask cert1xBlock9_0Pools cert1xAutos cert1xBucket8 9 cert1xBlock9_0 = true := by decide +kernel
lemma cert1xBlock9_0Mem : ∀ ns ∈ cert1xBlock9_0, Impossible cert1xG 9 (nodeValsBT cert1xW ns).toFinset := checkNodesBT_mem (by decide) cert1xPairs cert1xWOk (buildPoolsBT_sound cert1xSlicesOk) cert1xAutosOk cert1xBucket8Ok cert1xBlock9_0Ok
def cert1xNodes9 : List NodeSpec := cert1xBlock9_0
def cert1xBucket9 : BT (List (List Nat)) := buildBucketsBT cert1xW cert1xNodes9
lemma cert1xBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert1xG 9 xs.toFinset) cert1xBucket9 := buildBucketsBT_of_mem cert1xBlock9_0Mem
lemma cert1xBound : Lower cert1xR cert1xG 10 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,2,18),(VAR 5,4,36),(VAR 6,8,72),(VAR 7,16,144)]) (by decide +kernel) cert1xBucket9Ok (by decide +kernel)
def cert0xR := varsOf 255
def cert0xG : Nat := 0xfffffffffffffffffffffffffffff888fffcfff8ffccff88fcfcf8f8fcccf888
lemma cert0xBound : Lower cert0xR cert0xG 11 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,2,3)]) (by decide +kernel) cert1xBound
namespace Graph9
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool := (x 0 && x 1) || (x 1 && x 4) || (x 2 && x 3) || (x 2 && x 5) || (x 3 && x 6) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def upperCircuit : Circuit := ⟨[⟨.or,[0,4]⟩,⟨.and,[1,8]⟩,⟨.or,[3,5]⟩,⟨.and,[2,10]⟩,⟨.and,[3,6]⟩,⟨.or,[4,5]⟩,⟨.or,[13,6]⟩,⟨.and,[7,14]⟩,⟨.or,[9,11]⟩,⟨.or,[16,12]⟩,⟨.or,[17,15]⟩],18⟩

theorem upperSize : upperCircuit.size = 11 := by decide

theorem upperLegal : FanInTwo upperCircuit := by
  intro g hg
  simp [upperCircuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upperCorrect : ∀ x : Fin 8 → Bool,
    upperCircuit.eval (List.ofFn x) = edgeFunction x := by decide +kernel

theorem tableCorrect : ∀ r : Row, edgeFunction (evalInput r) = cert0xG.testBit r.val := by decide +kernel

theorem binaryLower (C : Circuit) (hg : FanInTwo C)
    (hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x) :
    11 ≤ C.gates.countP isBin := by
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

theorem exactSize (s : ℕ) : HasCircuitSize 8 edgeFunction s ↔ 11 ≤ s := by
  constructor
  · rintro ⟨C, legal, size, computes⟩
    exact (binaryLower C legal computes).trans (List.countP_le_length.trans size)
  · intro h
    exact ⟨upperCircuit, upperLegal, upperSize.le.trans h, upperCorrect⟩

end Graph9
end Frontier
