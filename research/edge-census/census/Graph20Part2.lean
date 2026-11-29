import Theta233Lower
import Graph20Part1
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert317xBlock5_1Specs : List PoolSpec := []
def cert317xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert317xW cert317xR cert317xSlices cert317xBlock5_1Specs
def cert317xBlock5_1 : List NodeSpec := [([10,0,1,3,4,5],[],[]),([19,0,2,3,4,5],[],[]),([17,1,2,3,4,5],[],[])]
lemma cert317xBlock5_1Ok : checkNodesBT cert317xW cert317xG cert317xMask cert317xBlock5_1Pools cert317xAutos cert317xEmpty 5 cert317xBlock5_1 = true := by decide +kernel
lemma cert317xBlock5_1Mem : ∀ ns ∈ cert317xBlock5_1, Impossible cert317xG 5 (nodeValsBT cert317xW ns).toFinset := checkNodesBT_mem (by decide) cert317xPairs cert317xWOk (buildPoolsBT_sound cert317xSlicesOk) cert317xAutosOk cert317xEmptyOk cert317xBlock5_1Ok
def cert317xNodes5 : List NodeSpec := cert317xBlock5_0 ++ cert317xBlock5_1
def cert317xBucket5 : BT (List (List Nat)) := buildBucketsBT cert317xW cert317xNodes5
lemma cert317xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert317xG 5 xs.toFinset) cert317xBucket5 := buildBucketsBT_of_mem (forall_append cert317xBlock5_0Mem cert317xBlock5_1Mem)
def cert317xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[])]
def cert317xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert317xW cert317xR cert317xSlices cert317xBlock6_0Specs
def cert317xBlock6_0 : List NodeSpec := [([0,1,6,2,3,4,5],[],[]),([0,1,2,11,3,4,5],[1],[0]),([0,1,2,3,7,4,5],[0],[0])]
lemma cert317xBlock6_0Ok : checkNodesBT cert317xW cert317xG cert317xMask cert317xBlock6_0Pools cert317xAutos cert317xBucket5 6 cert317xBlock6_0 = true := by decide +kernel
lemma cert317xBlock6_0Mem : ∀ ns ∈ cert317xBlock6_0, Impossible cert317xG 6 (nodeValsBT cert317xW ns).toFinset := checkNodesBT_mem (by decide) cert317xPairs cert317xWOk (buildPoolsBT_sound cert317xSlicesOk) cert317xAutosOk cert317xBucket5Ok cert317xBlock6_0Ok
def cert317xBlock6_1Specs : List PoolSpec := [(2,[]),(3,[])]
def cert317xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert317xW cert317xR cert317xSlices cert317xBlock6_1Specs
def cert317xBlock6_1 : List NodeSpec := [([0,1,2,3,15,4,5],[],[]),([0,1,2,3,4,13,5],[0],[0]),([0,1,2,3,4,16,5],[1],[0])]
lemma cert317xBlock6_1Ok : checkNodesBT cert317xW cert317xG cert317xMask cert317xBlock6_1Pools cert317xAutos cert317xBucket5 6 cert317xBlock6_1 = true := by decide +kernel
lemma cert317xBlock6_1Mem : ∀ ns ∈ cert317xBlock6_1, Impossible cert317xG 6 (nodeValsBT cert317xW ns).toFinset := checkNodesBT_mem (by decide) cert317xPairs cert317xWOk (buildPoolsBT_sound cert317xSlicesOk) cert317xAutosOk cert317xBucket5Ok cert317xBlock6_1Ok
def cert317xBlock6_2Specs : List PoolSpec := [(0,[]),(1,[])]
def cert317xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert317xW cert317xR cert317xSlices cert317xBlock6_2Specs
def cert317xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,18],[1],[0]),([0,1,2,3,4,5,20],[],[])]
lemma cert317xBlock6_2Ok : checkNodesBT cert317xW cert317xG cert317xMask cert317xBlock6_2Pools cert317xAutos cert317xBucket5 6 cert317xBlock6_2 = true := by decide +kernel
lemma cert317xBlock6_2Mem : ∀ ns ∈ cert317xBlock6_2, Impossible cert317xG 6 (nodeValsBT cert317xW ns).toFinset := checkNodesBT_mem (by decide) cert317xPairs cert317xWOk (buildPoolsBT_sound cert317xSlicesOk) cert317xAutosOk cert317xBucket5Ok cert317xBlock6_2Ok
def cert317xNodes6 : List NodeSpec := cert317xBlock6_0 ++ cert317xBlock6_1 ++ cert317xBlock6_2
def cert317xBucket6 : BT (List (List Nat)) := buildBucketsBT cert317xW cert317xNodes6
lemma cert317xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert317xG 6 xs.toFinset) cert317xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert317xBlock6_0Mem cert317xBlock6_1Mem) cert317xBlock6_2Mem)
def cert317xBlock7_0Specs : List PoolSpec := [(2,[]),(0,[]),(3,[]),(1,[]),(4,[]),(5,[])]
def cert317xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert317xW cert317xR cert317xSlices cert317xBlock7_0Specs
def cert317xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert317xBlock7_0Ok : checkNodesBT cert317xW cert317xG cert317xMask cert317xBlock7_0Pools cert317xAutos cert317xBucket6 7 cert317xBlock7_0 = true := by decide +kernel
lemma cert317xBlock7_0Mem : ∀ ns ∈ cert317xBlock7_0, Impossible cert317xG 7 (nodeValsBT cert317xW ns).toFinset := checkNodesBT_mem (by decide) cert317xPairs cert317xWOk (buildPoolsBT_sound cert317xSlicesOk) cert317xAutosOk cert317xBucket6Ok cert317xBlock7_0Ok
def cert317xNodes7 : List NodeSpec := cert317xBlock7_0
def cert317xBucket7 : BT (List (List Nat)) := buildBucketsBT cert317xW cert317xNodes7
lemma cert317xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert317xG 7 xs.toFinset) cert317xBucket7 := buildBucketsBT_of_mem cert317xBlock7_0Mem
lemma cert317xBound : Lower cert317xR cert317xG 8 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,32,36),(VAR 4,2,18),(VAR 5,4,36),(VAR 6,2,66),(VAR 7,4,132)]) (by decide +kernel) cert317xBucket7Ok (by decide +kernel)
def cert321xR : List Nat := varsOf 105
def cert321xG : Nat := 0xffffffffff00ff00aaaaaaaa00000000ffffffffff00ff00aaaaaaaa00000000
def cert321xPos : List Nat := [33,33,41,41,72,73,96,96]
def cert321xNeg : List Nat := [1,32,9,40,8,9,32,64]
def cert321xMask : Nat := fullMask 8
def cert321xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def cert321xSteps : List (Nat × Nat × Nat) := []
def cert321xW : BT Decor := buildWiresBT 2 cert321xBase cert321xSteps
def cert321xAutoList : List (List (Nat × Nat)) := [[]]
def cert321xAutos : BT (List (Nat × Nat)) := btOfList 1 cert321xAutoList
lemma cert321xPairs : goodPairs cert321xG cert321xPos cert321xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert321xBaseOk : ∀ x ∈ cert321xBase, faithful cert321xPos cert321xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert321xWOk : btAll (fun x => faithful cert321xPos cert321xNeg x ∧ x.1 < 2^256) cert321xW := buildWiresBT_faithful cert321xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert321xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert321xG = cert321xG) cert321xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert321xSliceList : List (Option (Nat × Nat)) := []
def cert321xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert321xSliceList
lemma cert321xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert321xR cert321xG p.1 p.2) cert321xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert321xR cert321xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert321xEmpty : BT (List (List Nat)) := BT.empty
lemma cert321xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert321xG (3 - 1) xs.toFinset) cert321xEmpty := trivial
def cert321xBlock3_0Specs : List PoolSpec := []
def cert321xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert321xW cert321xR cert321xSlices cert321xBlock3_0Specs
def cert321xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert321xBlock3_0Ok : checkNodesBT cert321xW cert321xG cert321xMask cert321xBlock3_0Pools cert321xAutos cert321xEmpty 3 cert321xBlock3_0 = true := by decide +kernel
lemma cert321xBlock3_0Mem : ∀ ns ∈ cert321xBlock3_0, Impossible cert321xG 3 (nodeValsBT cert321xW ns).toFinset := checkNodesBT_mem (by decide) cert321xPairs cert321xWOk (buildPoolsBT_sound cert321xSlicesOk) cert321xAutosOk cert321xEmptyOk cert321xBlock3_0Ok
def cert321xNodes3 : List NodeSpec := cert321xBlock3_0
def cert321xBucket3 : BT (List (List Nat)) := buildBucketsBT cert321xW cert321xNodes3
lemma cert321xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert321xG 3 xs.toFinset) cert321xBucket3 := buildBucketsBT_of_mem cert321xBlock3_0Mem
lemma cert321xBound : Lower cert321xR cert321xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 3,64,72),(VAR 5,1,33),(VAR 6,8,72)]) (by decide +kernel) cert321xBucket3Ok (by decide +kernel)
def cert322xR : List Nat := varsOf 153
def cert322xG : Nat := 0xffffff00ffffff00ffffff00ffffff00aaaa0000aaaa0000aaaa0000aaaa0000
def cert322xPos : List Nat := [17,17,25,25,136,137,144,144]
def cert322xNeg : List Nat := [1,16,9,24,8,9,16,128]
def cert322xMask : Nat := fullMask 8
def cert322xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert322xSteps : List (Nat × Nat × Nat) := []
def cert322xW : BT Decor := buildWiresBT 2 cert322xBase cert322xSteps
def cert322xAutoList : List (List (Nat × Nat)) := [[]]
def cert322xAutos : BT (List (Nat × Nat)) := btOfList 1 cert322xAutoList
lemma cert322xPairs : goodPairs cert322xG cert322xPos cert322xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert322xBaseOk : ∀ x ∈ cert322xBase, faithful cert322xPos cert322xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert322xWOk : btAll (fun x => faithful cert322xPos cert322xNeg x ∧ x.1 < 2^256) cert322xW := buildWiresBT_faithful cert322xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert322xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert322xG = cert322xG) cert322xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert322xSliceList : List (Option (Nat × Nat)) := []
def cert322xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert322xSliceList
lemma cert322xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert322xR cert322xG p.1 p.2) cert322xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert322xR cert322xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert322xEmpty : BT (List (List Nat)) := BT.empty
lemma cert322xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert322xG (3 - 1) xs.toFinset) cert322xEmpty := trivial
def cert322xBlock3_0Specs : List PoolSpec := []
def cert322xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert322xW cert322xR cert322xSlices cert322xBlock3_0Specs
def cert322xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert322xBlock3_0Ok : checkNodesBT cert322xW cert322xG cert322xMask cert322xBlock3_0Pools cert322xAutos cert322xEmpty 3 cert322xBlock3_0 = true := by decide +kernel
lemma cert322xBlock3_0Mem : ∀ ns ∈ cert322xBlock3_0, Impossible cert322xG 3 (nodeValsBT cert322xW ns).toFinset := checkNodesBT_mem (by decide) cert322xPairs cert322xWOk (buildPoolsBT_sound cert322xSlicesOk) cert322xAutosOk cert322xEmptyOk cert322xBlock3_0Ok
def cert322xNodes3 : List NodeSpec := cert322xBlock3_0
def cert322xBucket3 : BT (List (List Nat)) := buildBucketsBT cert322xW cert322xNodes3
lemma cert322xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert322xG 3 xs.toFinset) cert322xBucket3 := buildBucketsBT_of_mem cert322xBlock3_0Mem
lemma cert322xBound : Lower cert322xR cert322xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 3,128,136),(VAR 4,1,17),(VAR 7,8,136)]) (by decide +kernel) cert322xBucket3Ok (by decide +kernel)
def cert320xR : List Nat := varsOf 249
def cert320xG : Nat := 0xffffffffffffff00ffffffaaffffff00ffffffffffaaff00aaaaaaaaaaaa0000
def cert320xPos : List Nat := [17,17,17,17,17,25,25,33,33,33,41,41,72,72,72,73,73,81,81,88,88,96,96,96,112,136,136,136,137,137,144,144,144,161,161,168,168,176,208,224]
def cert320xNeg : List Nat := [1,9,16,24,65,9,24,1,9,129,9,40,8,9,64,9,65,65,80,24,80,32,64,80,80,8,9,128,9,129,16,80,128,129,160,40,160,160,80,160]
def cert320xMask : Nat := fullMask 40
def cert320xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x630078fff,0x23403a7b3),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x183e19fc60,0x81608bd6a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x61c11e007f,0x40c19c004c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xbe01e00f80,0xbc00200800),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xc001fff000,0x4081d74010),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xfffe000000,0xb728000200)]
def cert320xSteps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,4),(3,3,7),(1,0,5),(3,2,9),(1,1,2),(2,11,5),(1,1,3),(2,13,4),(1,2,3),(3,0,15),(1,2,4),(1,3,5),(1,4,5),(3,1,19)]
def cert320xW : BT Decor := buildWiresBT 5 cert320xBase cert320xSteps
def cert320xAutoList : List (List (Nat × Nat)) := [[]]
def cert320xAutos : BT (List (Nat × Nat)) := btOfList 1 cert320xAutoList
lemma cert320xPairs : goodPairs cert320xG cert320xPos cert320xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert320xBaseOk : ∀ x ∈ cert320xBase, faithful cert320xPos cert320xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert320xWOk : btAll (fun x => faithful cert320xPos cert320xNeg x ∧ x.1 < 2^256) cert320xW := buildWiresBT_faithful cert320xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert320xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert320xG = cert320xG) cert320xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert320xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 144 0,4),some (subcubeFast 136 0,4),some (subcubeFast 96 0,4),some (subcubeFast 72 0,4),some (subcubeFast 33 0,4),some (subcubeFast 17 0,4)]
def cert320xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert320xSliceList
lemma cert320xSlice0 : Slice cert320xR cert320xG (subcubeFast 144 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert321xR) (qGoal := cert321xG) (by decide +kernel) cert321xBound
lemma cert320xSlice1 : Slice cert320xR cert320xG (subcubeFast 136 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert288xR) (qGoal := cert288xG) (by decide +kernel) cert288xBound
lemma cert320xSlice2 : Slice cert320xR cert320xG (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert322xR) (qGoal := cert322xG) (by decide +kernel) cert322xBound
lemma cert320xSlice3 : Slice cert320xR cert320xG (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert296xR) (qGoal := cert296xG) (by decide +kernel) cert296xBound
lemma cert320xSlice4 : Slice cert320xR cert320xG (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert305xR) (qGoal := cert305xG) (by decide +kernel) cert305xBound
lemma cert320xSlice5 : Slice cert320xR cert320xG (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert313xR) (qGoal := cert313xG) (by decide +kernel) cert313xBound
lemma cert320xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert320xR cert320xG p.1 p.2) cert320xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert320xR cert320xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert320xSlice0) (forall_cons (fun _ h => by cases h; exact cert320xSlice1) (forall_cons (fun _ h => by cases h; exact cert320xSlice2) (forall_cons (fun _ h => by cases h; exact cert320xSlice3) (forall_cons (fun _ h => by cases h; exact cert320xSlice4) (forall_cons (fun _ h => by cases h; exact cert320xSlice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def cert320xEmpty : BT (List (List Nat)) := BT.empty
lemma cert320xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert320xG (5 - 1) xs.toFinset) cert320xEmpty := trivial
def cert320xBlock5_0Specs : List PoolSpec := []
def cert320xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert320xW cert320xR cert320xSlices cert320xBlock5_0Specs
def cert320xBlock5_0 : List NodeSpec := [([12,0,1,2,3,4],[],[]),([14,0,1,2,3,5],[],[]),([8,0,1,2,4,5],[],[])]
lemma cert320xBlock5_0Ok : checkNodesBT cert320xW cert320xG cert320xMask cert320xBlock5_0Pools cert320xAutos cert320xEmpty 5 cert320xBlock5_0 = true := by decide +kernel
lemma cert320xBlock5_0Mem : ∀ ns ∈ cert320xBlock5_0, Impossible cert320xG 5 (nodeValsBT cert320xW ns).toFinset := checkNodesBT_mem (by decide) cert320xPairs cert320xWOk (buildPoolsBT_sound cert320xSlicesOk) cert320xAutosOk cert320xEmptyOk cert320xBlock5_0Ok
def cert320xBlock5_1Specs : List PoolSpec := []
def cert320xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert320xW cert320xR cert320xSlices cert320xBlock5_1Specs
def cert320xBlock5_1 : List NodeSpec := [([10,0,1,3,4,5],[],[]),([20,0,2,3,4,5],[],[]),([16,1,2,3,4,5],[],[])]
lemma cert320xBlock5_1Ok : checkNodesBT cert320xW cert320xG cert320xMask cert320xBlock5_1Pools cert320xAutos cert320xEmpty 5 cert320xBlock5_1 = true := by decide +kernel
lemma cert320xBlock5_1Mem : ∀ ns ∈ cert320xBlock5_1, Impossible cert320xG 5 (nodeValsBT cert320xW ns).toFinset := checkNodesBT_mem (by decide) cert320xPairs cert320xWOk (buildPoolsBT_sound cert320xSlicesOk) cert320xAutosOk cert320xEmptyOk cert320xBlock5_1Ok
def cert320xNodes5 : List NodeSpec := cert320xBlock5_0 ++ cert320xBlock5_1
def cert320xBucket5 : BT (List (List Nat)) := buildBucketsBT cert320xW cert320xNodes5
lemma cert320xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert320xG 5 xs.toFinset) cert320xBucket5 := buildBucketsBT_of_mem (forall_append cert320xBlock5_0Mem cert320xBlock5_1Mem)
def cert320xBlock6_0Specs : List PoolSpec := [(2,[]),(0,[])]
def cert320xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert320xW cert320xR cert320xSlices cert320xBlock6_0Specs
def cert320xBlock6_0 : List NodeSpec := [([0,1,6,2,3,4,5],[],[]),([0,1,2,11,3,4,5],[1],[0]),([0,1,2,3,13,4,5],[0],[0])]
lemma cert320xBlock6_0Ok : checkNodesBT cert320xW cert320xG cert320xMask cert320xBlock6_0Pools cert320xAutos cert320xBucket5 6 cert320xBlock6_0 = true := by decide +kernel
lemma cert320xBlock6_0Mem : ∀ ns ∈ cert320xBlock6_0, Impossible cert320xG 6 (nodeValsBT cert320xW ns).toFinset := checkNodesBT_mem (by decide) cert320xPairs cert320xWOk (buildPoolsBT_sound cert320xSlicesOk) cert320xAutosOk cert320xBucket5Ok cert320xBlock6_0Ok
def cert320xBlock6_1Specs : List PoolSpec := [(2,[]),(4,[])]
def cert320xBlock6_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert320xW cert320xR cert320xSlices cert320xBlock6_1Specs
def cert320xBlock6_1 : List NodeSpec := [([0,1,2,3,15,4,5],[1],[0]),([0,1,2,3,4,7,5],[0],[0]),([0,1,2,3,4,17,5],[],[])]
lemma cert320xBlock6_1Ok : checkNodesBT cert320xW cert320xG cert320xMask cert320xBlock6_1Pools cert320xAutos cert320xBucket5 6 cert320xBlock6_1 = true := by decide +kernel
lemma cert320xBlock6_1Mem : ∀ ns ∈ cert320xBlock6_1, Impossible cert320xG 6 (nodeValsBT cert320xW ns).toFinset := checkNodesBT_mem (by decide) cert320xPairs cert320xWOk (buildPoolsBT_sound cert320xSlicesOk) cert320xAutosOk cert320xBucket5Ok cert320xBlock6_1Ok
def cert320xBlock6_2Specs : List PoolSpec := [(0,[]),(1,[])]
def cert320xBlock6_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert320xW cert320xR cert320xSlices cert320xBlock6_2Specs
def cert320xBlock6_2 : List NodeSpec := [([0,1,2,3,4,5,9],[0],[0]),([0,1,2,3,4,5,18],[],[]),([0,1,2,3,4,5,19],[1],[0])]
lemma cert320xBlock6_2Ok : checkNodesBT cert320xW cert320xG cert320xMask cert320xBlock6_2Pools cert320xAutos cert320xBucket5 6 cert320xBlock6_2 = true := by decide +kernel
lemma cert320xBlock6_2Mem : ∀ ns ∈ cert320xBlock6_2, Impossible cert320xG 6 (nodeValsBT cert320xW ns).toFinset := checkNodesBT_mem (by decide) cert320xPairs cert320xWOk (buildPoolsBT_sound cert320xSlicesOk) cert320xAutosOk cert320xBucket5Ok cert320xBlock6_2Ok
def cert320xNodes6 : List NodeSpec := cert320xBlock6_0 ++ cert320xBlock6_1 ++ cert320xBlock6_2
def cert320xBucket6 : BT (List (List Nat)) := buildBucketsBT cert320xW cert320xNodes6
lemma cert320xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert320xG 6 xs.toFinset) cert320xBucket6 := buildBucketsBT_of_mem (forall_append (forall_append cert320xBlock6_0Mem cert320xBlock6_1Mem) cert320xBlock6_2Mem)
def cert320xBlock7_0Specs : List PoolSpec := [(2,[]),(0,[]),(4,[]),(1,[]),(3,[]),(5,[])]
def cert320xBlock7_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert320xW cert320xR cert320xSlices cert320xBlock7_0Specs
def cert320xBlock7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0])]
lemma cert320xBlock7_0Ok : checkNodesBT cert320xW cert320xG cert320xMask cert320xBlock7_0Pools cert320xAutos cert320xBucket6 7 cert320xBlock7_0 = true := by decide +kernel
lemma cert320xBlock7_0Mem : ∀ ns ∈ cert320xBlock7_0, Impossible cert320xG 7 (nodeValsBT cert320xW ns).toFinset := checkNodesBT_mem (by decide) cert320xPairs cert320xWOk (buildPoolsBT_sound cert320xSlicesOk) cert320xAutosOk cert320xBucket6Ok cert320xBlock7_0Ok
def cert320xNodes7 : List NodeSpec := cert320xBlock7_0
def cert320xBucket7 : BT (List (List Nat)) := buildBucketsBT cert320xW cert320xNodes7
lemma cert320xBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert320xG 7 xs.toFinset) cert320xBucket7 := buildBucketsBT_of_mem cert320xBlock7_0Mem
lemma cert320xBound : Lower cert320xR cert320xG 8 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 3,64,72),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,8,72),(VAR 7,8,136)]) (by decide +kernel) cert320xBucket7Ok (by decide +kernel)
def cert323xR := varsOf 250
def cert323xG : Nat := 0xffffffffffffffccffffff00ffffff00ffffffffffccffcccccc0000cccc0000
lemma cert323xBound : Lower cert323xR cert323xG 8 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,64,96)]) (by decide +kernel) cert300xBound
def cert324xR := varsOf 252
def cert324xG : Nat := 0xfffffffffffffff0fffffff0fffffff0ffffffffff00ff00f0f0f0f000000000
lemma cert324xBound : Lower cert324xR cert324xG 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,128,144)]) (by decide +kernel) cert308xBound
def cert325xR : List Nat := varsOf 247
def cert325xG : Nat := 0xfffffffffffffcfcfffffafafffff0f0ffffffffeeeeccccfefefafaeeee0000
lemma cert325xBound : Lower cert325xR cert325xG 11 := carry_of (swaps := [(0, 1), (0, 5), (1, 3), (4, 6), (5, 7)]) (roots2 := SevenTheta.cert0xR) (T2 := SevenTheta.cert0xG) (by decide +kernel) SevenTheta.cert0xBound
def cert332xR : List Nat := varsOf 251
def cert332xG : Nat := 0xffffffffffffffccffffffaaffffff00ffffffffffeeffcceeeeaaaaeeee0000
lemma cert332xBound : Lower cert332xR cert332xG 11 := carry_of (swaps := [(0, 2), (1, 5), (4, 7)]) (roots2 := SevenTheta.cert0xR) (T2 := SevenTheta.cert0xG) (by decide +kernel) SevenTheta.cert0xBound
def cert339xR : List Nat := varsOf 253
def cert339xG : Nat := 0xfffffffffffffff0fffffffafffffff0ffffffffffaaff00fafafafaaaaa0000
lemma cert339xBound : Lower cert339xR cert339xG 11 := carry_of (swaps := [(0, 1), (0, 2), (0, 3), (2, 5), (5, 6)]) (roots2 := SevenTheta.cert0xR) (T2 := SevenTheta.cert0xG) (by decide +kernel) SevenTheta.cert0xBound
def cert346xR : List Nat := varsOf 254
def cert346xG : Nat := 0xfffffffffffffffcfffffff0fffffff0ffffffffffccffccfcfcf0f0cccc0000
lemma cert346xBound : Lower cert346xR cert346xG 11 := carry_of (swaps := [(1, 3), (3, 5)]) (roots2 := SevenTheta.cert0xR) (T2 := SevenTheta.cert0xG) (by decide +kernel) SevenTheta.cert0xBound
def extra2xR : List Nat := varsOf 108
def extra2xG : Nat := 0xffffffffff00ff00f0f0f0f000000000ffffffffff00ff00f0f0f0f000000000
def extra2xPos : List Nat := [36,36,44,44,72,76,96,96]
def extra2xNeg : List Nat := [4,32,12,40,8,12,32,64]
def extra2xMask : Nat := fullMask 8
def extra2xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def extra2xSteps : List (Nat × Nat × Nat) := []
def extra2xW : BT Decor := buildWiresBT 2 extra2xBase extra2xSteps
def extra2xAutoList : List (List (Nat × Nat)) := [[]]
def extra2xAutos : BT (List (Nat × Nat)) := btOfList 1 extra2xAutoList
lemma extra2xPairs : goodPairs extra2xG extra2xPos extra2xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra2xBaseOk : ∀ x ∈ extra2xBase, faithful extra2xPos extra2xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra2xWOk : btAll (fun x => faithful extra2xPos extra2xNeg x ∧ x.1 < 2^256) extra2xW := buildWiresBT_faithful extra2xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra2xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra2xG = extra2xG) extra2xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra2xSliceList : List (Option (Nat × Nat)) := []
def extra2xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra2xSliceList
lemma extra2xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra2xR extra2xG p.1 p.2) extra2xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra2xR extra2xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra2xEmpty : BT (List (List Nat)) := BT.empty
lemma extra2xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra2xG (3 - 1) xs.toFinset) extra2xEmpty := trivial
def extra2xBlock3_0Specs : List PoolSpec := []
def extra2xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra2xW extra2xR extra2xSlices extra2xBlock3_0Specs
def extra2xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra2xBlock3_0Ok : checkNodesBT extra2xW extra2xG extra2xMask extra2xBlock3_0Pools extra2xAutos extra2xEmpty 3 extra2xBlock3_0 = true := by decide +kernel
lemma extra2xBlock3_0Mem : ∀ ns ∈ extra2xBlock3_0, Impossible extra2xG 3 (nodeValsBT extra2xW ns).toFinset := checkNodesBT_mem (by decide) extra2xPairs extra2xWOk (buildPoolsBT_sound extra2xSlicesOk) extra2xAutosOk extra2xEmptyOk extra2xBlock3_0Ok
def extra2xNodes3 : List NodeSpec := extra2xBlock3_0
def extra2xBucket3 : BT (List (List Nat)) := buildBucketsBT extra2xW extra2xNodes3
lemma extra2xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra2xG 3 xs.toFinset) extra2xBucket3 := buildBucketsBT_of_mem extra2xBlock3_0Mem
lemma extra2xBound : Lower extra2xR extra2xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 3,64,72),(VAR 5,4,36),(VAR 6,8,72)]) (by decide +kernel) extra2xBucket3Ok (by decide +kernel)
def extra3xR : List Nat := varsOf 172
def extra3xG : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f000000000f0f0f0f000000000
def extra3xPos : List Nat := [36,36,44,44,132,132,136,168]
def extra3xNeg : List Nat := [4,32,12,40,4,128,8,40]
def extra3xMask : Nat := fullMask 8
def extra3xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcc,0xcc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x20)]
def extra3xSteps : List (Nat × Nat × Nat) := []
def extra3xW : BT Decor := buildWiresBT 2 extra3xBase extra3xSteps
def extra3xAutoList : List (List (Nat × Nat)) := [[]]
def extra3xAutos : BT (List (Nat × Nat)) := btOfList 1 extra3xAutoList
lemma extra3xPairs : goodPairs extra3xG extra3xPos extra3xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra3xBaseOk : ∀ x ∈ extra3xBase, faithful extra3xPos extra3xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra3xWOk : btAll (fun x => faithful extra3xPos extra3xNeg x ∧ x.1 < 2^256) extra3xW := buildWiresBT_faithful extra3xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra3xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra3xG = extra3xG) extra3xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra3xSliceList : List (Option (Nat × Nat)) := []
def extra3xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra3xSliceList
lemma extra3xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra3xR extra3xG p.1 p.2) extra3xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra3xR extra3xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra3xEmpty : BT (List (List Nat)) := BT.empty
lemma extra3xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra3xG (3 - 1) xs.toFinset) extra3xEmpty := trivial
def extra3xBlock3_0Specs : List PoolSpec := []
def extra3xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra3xW extra3xR extra3xSlices extra3xBlock3_0Specs
def extra3xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra3xBlock3_0Ok : checkNodesBT extra3xW extra3xG extra3xMask extra3xBlock3_0Pools extra3xAutos extra3xEmpty 3 extra3xBlock3_0 = true := by decide +kernel
lemma extra3xBlock3_0Mem : ∀ ns ∈ extra3xBlock3_0, Impossible extra3xG 3 (nodeValsBT extra3xW ns).toFinset := checkNodesBT_mem (by decide) extra3xPairs extra3xWOk (buildPoolsBT_sound extra3xSlicesOk) extra3xAutosOk extra3xEmptyOk extra3xBlock3_0Ok
def extra3xNodes3 : List NodeSpec := extra3xBlock3_0
def extra3xBucket3 : BT (List (List Nat)) := buildBucketsBT extra3xW extra3xNodes3
lemma extra3xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra3xG 3 xs.toFinset) extra3xBucket3 := buildBucketsBT_of_mem extra3xBlock3_0Mem
lemma extra3xBound : Lower extra3xR extra3xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 3,128,136),(VAR 5,4,36),(VAR 7,4,132)]) (by decide +kernel) extra3xBucket3Ok (by decide +kernel)
def extra4xR : List Nat := varsOf 204
def extra4xG : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff000000000000000000
def extra4xPos : List Nat := [72,72,76,76,132,136,136,196]
def extra4xNeg : List Nat := [8,64,12,68,4,8,128,68]
def extra4xMask : Nat := fullMask 8
def extra4xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c,0x9c),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f,0x25),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x40)]
def extra4xSteps : List (Nat × Nat × Nat) := []
def extra4xW : BT Decor := buildWiresBT 2 extra4xBase extra4xSteps
def extra4xAutoList : List (List (Nat × Nat)) := [[]]
def extra4xAutos : BT (List (Nat × Nat)) := btOfList 1 extra4xAutoList
lemma extra4xPairs : goodPairs extra4xG extra4xPos extra4xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra4xBaseOk : ∀ x ∈ extra4xBase, faithful extra4xPos extra4xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra4xWOk : btAll (fun x => faithful extra4xPos extra4xNeg x ∧ x.1 < 2^256) extra4xW := buildWiresBT_faithful extra4xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra4xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra4xG = extra4xG) extra4xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra4xSliceList : List (Option (Nat × Nat)) := []
def extra4xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra4xSliceList
lemma extra4xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra4xR extra4xG p.1 p.2) extra4xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra4xR extra4xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra4xEmpty : BT (List (List Nat)) := BT.empty
lemma extra4xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra4xG (3 - 1) xs.toFinset) extra4xEmpty := trivial
def extra4xBlock3_0Specs : List PoolSpec := []
def extra4xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra4xW extra4xR extra4xSlices extra4xBlock3_0Specs
def extra4xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra4xBlock3_0Ok : checkNodesBT extra4xW extra4xG extra4xMask extra4xBlock3_0Pools extra4xAutos extra4xEmpty 3 extra4xBlock3_0 = true := by decide +kernel
lemma extra4xBlock3_0Mem : ∀ ns ∈ extra4xBlock3_0, Impossible extra4xG 3 (nodeValsBT extra4xW ns).toFinset := checkNodesBT_mem (by decide) extra4xPairs extra4xWOk (buildPoolsBT_sound extra4xSlicesOk) extra4xAutosOk extra4xEmptyOk extra4xBlock3_0Ok
def extra4xNodes3 : List NodeSpec := extra4xBlock3_0
def extra4xBucket3 : BT (List (List Nat)) := buildBucketsBT extra4xW extra4xNodes3
lemma extra4xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra4xG 3 xs.toFinset) extra4xBucket3 := buildBucketsBT_of_mem extra4xBlock3_0Mem
lemma extra4xBound : Lower extra4xR extra4xG 4 := lower_of_forestBT (essPairs := [(VAR 2,128,132),(VAR 3,64,72),(VAR 6,8,72),(VAR 7,4,132)]) (by decide +kernel) extra4xBucket3Ok (by decide +kernel)
def extra5xR : List Nat := varsOf 228
def extra5xG : Nat := 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000f0f0f0f000000000
def extra5xPos : List Nat := [36,36,96,132,196,196,224]
def extra5xNeg : List Nat := [4,32,64,4,68,192,192]
def extra5xMask : Nat := fullMask 7
def extra5xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3b,0x19),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x47,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x74,0x74),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x78,0x60)]
def extra5xSteps : List (Nat × Nat × Nat) := []
def extra5xW : BT Decor := buildWiresBT 2 extra5xBase extra5xSteps
def extra5xAutoList : List (List (Nat × Nat)) := [[]]
def extra5xAutos : BT (List (Nat × Nat)) := btOfList 1 extra5xAutoList
lemma extra5xPairs : goodPairs extra5xG extra5xPos extra5xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra5xBaseOk : ∀ x ∈ extra5xBase, faithful extra5xPos extra5xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra5xWOk : btAll (fun x => faithful extra5xPos extra5xNeg x ∧ x.1 < 2^256) extra5xW := buildWiresBT_faithful extra5xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra5xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra5xG = extra5xG) extra5xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra5xSliceList : List (Option (Nat × Nat)) := []
def extra5xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra5xSliceList
lemma extra5xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra5xR extra5xG p.1 p.2) extra5xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra5xR extra5xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra5xEmpty : BT (List (List Nat)) := BT.empty
lemma extra5xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra5xG (3 - 1) xs.toFinset) extra5xEmpty := trivial
def extra5xBlock3_0Specs : List PoolSpec := []
def extra5xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra5xW extra5xR extra5xSlices extra5xBlock3_0Specs
def extra5xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra5xBlock3_0Ok : checkNodesBT extra5xW extra5xG extra5xMask extra5xBlock3_0Pools extra5xAutos extra5xEmpty 3 extra5xBlock3_0 = true := by decide +kernel
lemma extra5xBlock3_0Mem : ∀ ns ∈ extra5xBlock3_0, Impossible extra5xG 3 (nodeValsBT extra5xW ns).toFinset := checkNodesBT_mem (by decide) extra5xPairs extra5xWOk (buildPoolsBT_sound extra5xSlicesOk) extra5xAutosOk extra5xEmptyOk extra5xBlock3_0Ok
def extra5xNodes3 : List NodeSpec := extra5xBlock3_0
def extra5xBucket3 : BT (List (List Nat)) := buildBucketsBT extra5xW extra5xNodes3
lemma extra5xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra5xG 3 xs.toFinset) extra5xBucket3 := buildBucketsBT_of_mem extra5xBlock3_0Mem
lemma extra5xBound : Lower extra5xR extra5xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 5,4,36),(VAR 6,32,96),(VAR 7,4,132)]) (by decide +kernel) extra5xBucket3Ok (by decide +kernel)
def extra6xR : List Nat := varsOf 232
def extra6xG : Nat := 0xffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000
def extra6xPos : List Nat := [72,72,96,136,168,168,224]
def extra6xNeg : List Nat := [8,64,32,8,40,160,160]
def extra6xMask : Nat := fullMask 7
def extra6xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3b,0x19),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x74,0x74),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x47,0x2),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x78,0x60)]
def extra6xSteps : List (Nat × Nat × Nat) := []
def extra6xW : BT Decor := buildWiresBT 2 extra6xBase extra6xSteps
def extra6xAutoList : List (List (Nat × Nat)) := [[]]
def extra6xAutos : BT (List (Nat × Nat)) := btOfList 1 extra6xAutoList
lemma extra6xPairs : goodPairs extra6xG extra6xPos extra6xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra6xBaseOk : ∀ x ∈ extra6xBase, faithful extra6xPos extra6xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra6xWOk : btAll (fun x => faithful extra6xPos extra6xNeg x ∧ x.1 < 2^256) extra6xW := buildWiresBT_faithful extra6xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra6xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra6xG = extra6xG) extra6xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra6xSliceList : List (Option (Nat × Nat)) := []
def extra6xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra6xSliceList
lemma extra6xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra6xR extra6xG p.1 p.2) extra6xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra6xR extra6xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra6xEmpty : BT (List (List Nat)) := BT.empty
lemma extra6xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra6xG (3 - 1) xs.toFinset) extra6xEmpty := trivial
def extra6xBlock3_0Specs : List PoolSpec := []
def extra6xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra6xW extra6xR extra6xSlices extra6xBlock3_0Specs
def extra6xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra6xBlock3_0Ok : checkNodesBT extra6xW extra6xG extra6xMask extra6xBlock3_0Pools extra6xAutos extra6xEmpty 3 extra6xBlock3_0 = true := by decide +kernel
lemma extra6xBlock3_0Mem : ∀ ns ∈ extra6xBlock3_0, Impossible extra6xG 3 (nodeValsBT extra6xW ns).toFinset := checkNodesBT_mem (by decide) extra6xPairs extra6xWOk (buildPoolsBT_sound extra6xSlicesOk) extra6xAutosOk extra6xEmptyOk extra6xBlock3_0Ok
def extra6xNodes3 : List NodeSpec := extra6xBlock3_0
def extra6xBucket3 : BT (List (List Nat)) := buildBucketsBT extra6xW extra6xNodes3
lemma extra6xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra6xG 3 xs.toFinset) extra6xBucket3 := buildBucketsBT_of_mem extra6xBlock3_0Mem
lemma extra6xBound : Lower extra6xR extra6xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 5,64,96),(VAR 6,8,72),(VAR 7,8,136)]) (by decide +kernel) extra6xBucket3Ok (by decide +kernel)
def extra1xR : List Nat := varsOf 236
def extra1xG : Nat := 0xfffffffffff0fff0fff0fff0fff0fff0ffffffffff00ff00f0f0f0f000000000
def extra1xPos : List Nat := [36,36,36,36,36,44,44,72,72,72,76,76,96,96,96,96,132,132,132,132,136,136,136,136,168,168,196,196,224,224]
def extra1xNeg : List Nat := [4,12,32,40,68,12,40,8,12,64,12,68,32,40,64,68,4,12,68,128,8,12,40,128,40,160,68,192,160,192]
def extra1xMask : Nat := fullMask 30
def extra1xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc0f0c7f,0x4278d33),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f00fe0,0x17225ea),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3300f07f,0x1340304c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3c00ff80,0x2c04ca10),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3fff0000,0x3a880000)]
def extra1xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,4),(1,0,2),(1,0,3),(3,2,8),(1,0,4),(1,1,2),(2,11,3),(1,1,3),(1,1,4),(1,2,3),(1,2,4),(3,0,16),(1,3,4),(3,1,18)]
def extra1xW : BT Decor := buildWiresBT 5 extra1xBase extra1xSteps
def extra1xAutoList : List (List (Nat × Nat)) := [[]]
def extra1xAutos : BT (List (Nat × Nat)) := btOfList 1 extra1xAutoList
lemma extra1xPairs : goodPairs extra1xG extra1xPos extra1xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra1xBaseOk : ∀ x ∈ extra1xBase, faithful extra1xPos extra1xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra1xWOk : btAll (fun x => faithful extra1xPos extra1xNeg x ∧ x.1 < 2^256) extra1xW := buildWiresBT_faithful extra1xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra1xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra1xG = extra1xG) extra1xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra1xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 8 0,4),some (subcubeFast 4 0,4)]
def extra1xSlices : BT (Option (Nat × Nat)) := btOfList 3 extra1xSliceList
lemma extra1xSlice0 : Slice extra1xR extra1xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra2xR) (qGoal := extra2xG) (by decide +kernel) extra2xBound
lemma extra1xSlice1 : Slice extra1xR extra1xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra3xR) (qGoal := extra3xG) (by decide +kernel) extra3xBound
lemma extra1xSlice2 : Slice extra1xR extra1xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra4xR) (qGoal := extra4xG) (by decide +kernel) extra4xBound
lemma extra1xSlice3 : Slice extra1xR extra1xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra5xR) (qGoal := extra5xG) (by decide +kernel) extra5xBound
lemma extra1xSlice4 : Slice extra1xR extra1xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra6xR) (qGoal := extra6xG) (by decide +kernel) extra6xBound
lemma extra1xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra1xR extra1xG p.1 p.2) extra1xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra1xR extra1xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact extra1xSlice0) (forall_cons (fun _ h => by cases h; exact extra1xSlice1) (forall_cons (fun _ h => by cases h; exact extra1xSlice2) (forall_cons (fun _ h => by cases h; exact extra1xSlice3) (forall_cons (fun _ h => by cases h; exact extra1xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def extra1xEmpty : BT (List (List Nat)) := BT.empty
lemma extra1xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra1xG (4 - 1) xs.toFinset) extra1xEmpty := trivial
def extra1xBlock4_0Specs : List PoolSpec := []
def extra1xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra1xW extra1xR extra1xSlices extra1xBlock4_0Specs
def extra1xBlock4_0 : List NodeSpec := [([6,0,1,2,3],[],[]),([12,0,1,2,4],[],[]),([9,0,1,3,4],[],[])]
lemma extra1xBlock4_0Ok : checkNodesBT extra1xW extra1xG extra1xMask extra1xBlock4_0Pools extra1xAutos extra1xEmpty 4 extra1xBlock4_0 = true := by decide +kernel
lemma extra1xBlock4_0Mem : ∀ ns ∈ extra1xBlock4_0, Impossible extra1xG 4 (nodeValsBT extra1xW ns).toFinset := checkNodesBT_mem (by decide) extra1xPairs extra1xWOk (buildPoolsBT_sound extra1xSlicesOk) extra1xAutosOk extra1xEmptyOk extra1xBlock4_0Ok
def extra1xBlock4_1Specs : List PoolSpec := []
def extra1xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 extra1xW extra1xR extra1xSlices extra1xBlock4_1Specs
def extra1xBlock4_1 : List NodeSpec := [([19,0,2,3,4],[],[]),([17,1,2,3,4],[],[])]
lemma extra1xBlock4_1Ok : checkNodesBT extra1xW extra1xG extra1xMask extra1xBlock4_1Pools extra1xAutos extra1xEmpty 4 extra1xBlock4_1 = true := by decide +kernel
lemma extra1xBlock4_1Mem : ∀ ns ∈ extra1xBlock4_1, Impossible extra1xG 4 (nodeValsBT extra1xW ns).toFinset := checkNodesBT_mem (by decide) extra1xPairs extra1xWOk (buildPoolsBT_sound extra1xSlicesOk) extra1xAutosOk extra1xEmptyOk extra1xBlock4_1Ok
def extra1xNodes4 : List NodeSpec := extra1xBlock4_0 ++ extra1xBlock4_1
def extra1xBucket4 : BT (List (List Nat)) := buildBucketsBT extra1xW extra1xNodes4
lemma extra1xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra1xG 4 xs.toFinset) extra1xBucket4 := buildBucketsBT_of_mem (forall_append extra1xBlock4_0Mem extra1xBlock4_1Mem)
def extra1xBlock5_0Specs : List PoolSpec := [(0,[]),(1,[])]
def extra1xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra1xW extra1xR extra1xSlices extra1xBlock5_0Specs
def extra1xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[1],[0])]
lemma extra1xBlock5_0Ok : checkNodesBT extra1xW extra1xG extra1xMask extra1xBlock5_0Pools extra1xAutos extra1xBucket4 5 extra1xBlock5_0 = true := by decide +kernel
lemma extra1xBlock5_0Mem : ∀ ns ∈ extra1xBlock5_0, Impossible extra1xG 5 (nodeValsBT extra1xW ns).toFinset := checkNodesBT_mem (by decide) extra1xPairs extra1xWOk (buildPoolsBT_sound extra1xSlicesOk) extra1xAutosOk extra1xBucket4Ok extra1xBlock5_0Ok
def extra1xBlock5_1Specs : List PoolSpec := [(2,[])]
def extra1xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 extra1xW extra1xR extra1xSlices extra1xBlock5_1Specs
def extra1xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[0],[0]),([0,1,2,3,13,4],[],[]),([0,1,2,3,15,4],[],[])]
lemma extra1xBlock5_1Ok : checkNodesBT extra1xW extra1xG extra1xMask extra1xBlock5_1Pools extra1xAutos extra1xBucket4 5 extra1xBlock5_1 = true := by decide +kernel
lemma extra1xBlock5_1Mem : ∀ ns ∈ extra1xBlock5_1, Impossible extra1xG 5 (nodeValsBT extra1xW ns).toFinset := checkNodesBT_mem (by decide) extra1xPairs extra1xWOk (buildPoolsBT_sound extra1xSlicesOk) extra1xAutosOk extra1xBucket4Ok extra1xBlock5_1Ok
def extra1xBlock5_2Specs : List PoolSpec := [(4,[])]
def extra1xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 extra1xW extra1xR extra1xSlices extra1xBlock5_2Specs
def extra1xBlock5_2 : List NodeSpec := [([0,1,2,3,4,10],[],[]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,16],[0],[0])]
lemma extra1xBlock5_2Ok : checkNodesBT extra1xW extra1xG extra1xMask extra1xBlock5_2Pools extra1xAutos extra1xBucket4 5 extra1xBlock5_2 = true := by decide +kernel
lemma extra1xBlock5_2Mem : ∀ ns ∈ extra1xBlock5_2, Impossible extra1xG 5 (nodeValsBT extra1xW ns).toFinset := checkNodesBT_mem (by decide) extra1xPairs extra1xWOk (buildPoolsBT_sound extra1xSlicesOk) extra1xAutosOk extra1xBucket4Ok extra1xBlock5_2Ok
def extra1xBlock5_3Specs : List PoolSpec := [(3,[])]
def extra1xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 extra1xW extra1xR extra1xSlices extra1xBlock5_3Specs
def extra1xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma extra1xBlock5_3Ok : checkNodesBT extra1xW extra1xG extra1xMask extra1xBlock5_3Pools extra1xAutos extra1xBucket4 5 extra1xBlock5_3 = true := by decide +kernel
lemma extra1xBlock5_3Mem : ∀ ns ∈ extra1xBlock5_3, Impossible extra1xG 5 (nodeValsBT extra1xW ns).toFinset := checkNodesBT_mem (by decide) extra1xPairs extra1xWOk (buildPoolsBT_sound extra1xSlicesOk) extra1xAutosOk extra1xBucket4Ok extra1xBlock5_3Ok
def extra1xNodes5 : List NodeSpec := extra1xBlock5_0 ++ extra1xBlock5_1 ++ extra1xBlock5_2 ++ extra1xBlock5_3
def extra1xBucket5 : BT (List (List Nat)) := buildBucketsBT extra1xW extra1xNodes5
lemma extra1xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra1xG 5 xs.toFinset) extra1xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append extra1xBlock5_0Mem extra1xBlock5_1Mem) extra1xBlock5_2Mem) extra1xBlock5_3Mem)
def extra1xBlock6_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(4,[]),(3,[])]
def extra1xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 extra1xW extra1xR extra1xSlices extra1xBlock6_0Specs
def extra1xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma extra1xBlock6_0Ok : checkNodesBT extra1xW extra1xG extra1xMask extra1xBlock6_0Pools extra1xAutos extra1xBucket5 6 extra1xBlock6_0 = true := by decide +kernel
lemma extra1xBlock6_0Mem : ∀ ns ∈ extra1xBlock6_0, Impossible extra1xG 6 (nodeValsBT extra1xW ns).toFinset := checkNodesBT_mem (by decide) extra1xPairs extra1xWOk (buildPoolsBT_sound extra1xSlicesOk) extra1xAutosOk extra1xBucket5Ok extra1xBlock6_0Ok
def extra1xNodes6 : List NodeSpec := extra1xBlock6_0
def extra1xBucket6 : BT (List (List Nat)) := buildBucketsBT extra1xW extra1xNodes6
lemma extra1xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra1xG 6 xs.toFinset) extra1xBucket6 := buildBucketsBT_of_mem extra1xBlock6_0Mem
lemma extra1xBound : Lower extra1xR extra1xG 7 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 3,64,72),(VAR 5,4,36),(VAR 6,8,72),(VAR 7,4,132)]) (by decide +kernel) extra1xBucket6Ok (by decide +kernel)
def extra0xR := varsOf 239
def extra0xG : Nat := 0xfffffffffffcfffcfffafffafff0fff0ffffffffffccffccfafafafa00000000
lemma extra0xBound : Lower extra0xR extra0xG 9 := lift_of (z := 3) (o := 0) (essPairs := [(VAR 0,32,33),(VAR 1,64,66)]) (by decide +kernel) extra1xBound
def extra9xR : List Nat := varsOf 90
def extra9xG : Nat := 0xffccffccffccffcccccc0000cccc0000ffccffccffccffcccccc0000cccc0000
def extra9xPos : List Nat := [18,18,26,26,66,66,72,88]
def extra9xNeg : List Nat := [2,16,10,24,2,64,8,24]
def extra9xMask : Nat := fullMask 8
def extra9xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcc,0xcc),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x20)]
def extra9xSteps : List (Nat × Nat × Nat) := []
def extra9xW : BT Decor := buildWiresBT 2 extra9xBase extra9xSteps
def extra9xAutoList : List (List (Nat × Nat)) := [[]]
def extra9xAutos : BT (List (Nat × Nat)) := btOfList 1 extra9xAutoList
lemma extra9xPairs : goodPairs extra9xG extra9xPos extra9xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra9xBaseOk : ∀ x ∈ extra9xBase, faithful extra9xPos extra9xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra9xWOk : btAll (fun x => faithful extra9xPos extra9xNeg x ∧ x.1 < 2^256) extra9xW := buildWiresBT_faithful extra9xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra9xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra9xG = extra9xG) extra9xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra9xSliceList : List (Option (Nat × Nat)) := []
def extra9xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra9xSliceList
lemma extra9xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra9xR extra9xG p.1 p.2) extra9xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra9xR extra9xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra9xEmpty : BT (List (List Nat)) := BT.empty
lemma extra9xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra9xG (3 - 1) xs.toFinset) extra9xEmpty := trivial
def extra9xBlock3_0Specs : List PoolSpec := []
def extra9xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra9xW extra9xR extra9xSlices extra9xBlock3_0Specs
def extra9xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra9xBlock3_0Ok : checkNodesBT extra9xW extra9xG extra9xMask extra9xBlock3_0Pools extra9xAutos extra9xEmpty 3 extra9xBlock3_0 = true := by decide +kernel
lemma extra9xBlock3_0Mem : ∀ ns ∈ extra9xBlock3_0, Impossible extra9xG 3 (nodeValsBT extra9xW ns).toFinset := checkNodesBT_mem (by decide) extra9xPairs extra9xWOk (buildPoolsBT_sound extra9xSlicesOk) extra9xAutosOk extra9xEmptyOk extra9xBlock3_0Ok
def extra9xNodes3 : List NodeSpec := extra9xBlock3_0
def extra9xBucket3 : BT (List (List Nat)) := buildBucketsBT extra9xW extra9xNodes3
lemma extra9xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra9xG 3 xs.toFinset) extra9xBucket3 := buildBucketsBT_of_mem extra9xBlock3_0Mem
lemma extra9xBound : Lower extra9xR extra9xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,64,72),(VAR 4,2,18),(VAR 6,2,66)]) (by decide +kernel) extra9xBucket3Ok (by decide +kernel)
def extra10xR : List Nat := varsOf 154
def extra10xG : Nat := 0xffffff00ffffff00ffffff00ffffff00cccc0000cccc0000cccc0000cccc0000
def extra10xPos : List Nat := [18,18,26,26,136,138,144,144]
def extra10xNeg : List Nat := [2,16,10,24,8,10,16,128]
def extra10xMask : Nat := fullMask 8
def extra10xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def extra10xSteps : List (Nat × Nat × Nat) := []
def extra10xW : BT Decor := buildWiresBT 2 extra10xBase extra10xSteps
def extra10xAutoList : List (List (Nat × Nat)) := [[]]
def extra10xAutos : BT (List (Nat × Nat)) := btOfList 1 extra10xAutoList
lemma extra10xPairs : goodPairs extra10xG extra10xPos extra10xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra10xBaseOk : ∀ x ∈ extra10xBase, faithful extra10xPos extra10xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra10xWOk : btAll (fun x => faithful extra10xPos extra10xNeg x ∧ x.1 < 2^256) extra10xW := buildWiresBT_faithful extra10xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra10xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra10xG = extra10xG) extra10xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra10xSliceList : List (Option (Nat × Nat)) := []
def extra10xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra10xSliceList
lemma extra10xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra10xR extra10xG p.1 p.2) extra10xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra10xR extra10xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra10xEmpty : BT (List (List Nat)) := BT.empty
lemma extra10xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra10xG (3 - 1) xs.toFinset) extra10xEmpty := trivial
def extra10xBlock3_0Specs : List PoolSpec := []
def extra10xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra10xW extra10xR extra10xSlices extra10xBlock3_0Specs
def extra10xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra10xBlock3_0Ok : checkNodesBT extra10xW extra10xG extra10xMask extra10xBlock3_0Pools extra10xAutos extra10xEmpty 3 extra10xBlock3_0 = true := by decide +kernel
lemma extra10xBlock3_0Mem : ∀ ns ∈ extra10xBlock3_0, Impossible extra10xG 3 (nodeValsBT extra10xW ns).toFinset := checkNodesBT_mem (by decide) extra10xPairs extra10xWOk (buildPoolsBT_sound extra10xSlicesOk) extra10xAutosOk extra10xEmptyOk extra10xBlock3_0Ok
def extra10xNodes3 : List NodeSpec := extra10xBlock3_0
def extra10xBucket3 : BT (List (List Nat)) := buildBucketsBT extra10xW extra10xNodes3
lemma extra10xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra10xG 3 xs.toFinset) extra10xBucket3 := buildBucketsBT_of_mem extra10xBlock3_0Mem
lemma extra10xBound : Lower extra10xR extra10xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,128,136),(VAR 4,2,18),(VAR 7,8,136)]) (by decide +kernel) extra10xBucket3Ok (by decide +kernel)
def extra11xR : List Nat := varsOf 202
def extra11xG : Nat := 0xffccffccffccffccff00ff00ff00ff00ffccffccffccffcc0000000000000000
def extra11xPos : List Nat := [66,66,72,72,136,138,138,194]
def extra11xNeg : List Nat := [2,64,8,64,8,10,130,130]
def extra11xMask : Nat := fullMask 8
def extra11xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xe3,0xe1),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7c,0x34),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def extra11xSteps : List (Nat × Nat × Nat) := []
def extra11xW : BT Decor := buildWiresBT 2 extra11xBase extra11xSteps
def extra11xAutoList : List (List (Nat × Nat)) := [[]]
def extra11xAutos : BT (List (Nat × Nat)) := btOfList 1 extra11xAutoList
lemma extra11xPairs : goodPairs extra11xG extra11xPos extra11xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra11xBaseOk : ∀ x ∈ extra11xBase, faithful extra11xPos extra11xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra11xWOk : btAll (fun x => faithful extra11xPos extra11xNeg x ∧ x.1 < 2^256) extra11xW := buildWiresBT_faithful extra11xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra11xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra11xG = extra11xG) extra11xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra11xSliceList : List (Option (Nat × Nat)) := []
def extra11xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra11xSliceList
lemma extra11xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra11xR extra11xG p.1 p.2) extra11xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra11xR extra11xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra11xEmpty : BT (List (List Nat)) := BT.empty
lemma extra11xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra11xG (3 - 1) xs.toFinset) extra11xEmpty := trivial
def extra11xBlock3_0Specs : List PoolSpec := []
def extra11xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra11xW extra11xR extra11xSlices extra11xBlock3_0Specs
def extra11xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra11xBlock3_0Ok : checkNodesBT extra11xW extra11xG extra11xMask extra11xBlock3_0Pools extra11xAutos extra11xEmpty 3 extra11xBlock3_0 = true := by decide +kernel
lemma extra11xBlock3_0Mem : ∀ ns ∈ extra11xBlock3_0, Impossible extra11xG 3 (nodeValsBT extra11xW ns).toFinset := checkNodesBT_mem (by decide) extra11xPairs extra11xWOk (buildPoolsBT_sound extra11xSlicesOk) extra11xAutosOk extra11xEmptyOk extra11xBlock3_0Ok
def extra11xNodes3 : List NodeSpec := extra11xBlock3_0
def extra11xBucket3 : BT (List (List Nat)) := buildBucketsBT extra11xW extra11xNodes3
lemma extra11xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra11xG 3 xs.toFinset) extra11xBucket3 := buildBucketsBT_of_mem extra11xBlock3_0Mem
lemma extra11xBound : Lower extra11xR extra11xG 4 := lower_of_forestBT (essPairs := [(VAR 1,64,66),(VAR 3,64,72),(VAR 6,2,66),(VAR 7,8,136)]) (by decide +kernel) extra11xBucket3Ok (by decide +kernel)
def extra12xR : List Nat := varsOf 210
def extra12xG : Nat := 0xffffccccffffccccffff0000ffff0000cccccccccccccccccccc0000cccc0000
def extra12xPos : List Nat := [18,18,66,66,194,194,208]
def extra12xNeg : List Nat := [2,16,2,64,130,192,192]
def extra12xMask : Nat := fullMask 7
def extra12xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def extra12xSteps : List (Nat × Nat × Nat) := []
def extra12xW : BT Decor := buildWiresBT 2 extra12xBase extra12xSteps
def extra12xAutoList : List (List (Nat × Nat)) := [[]]
def extra12xAutos : BT (List (Nat × Nat)) := btOfList 1 extra12xAutoList
lemma extra12xPairs : goodPairs extra12xG extra12xPos extra12xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra12xBaseOk : ∀ x ∈ extra12xBase, faithful extra12xPos extra12xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra12xWOk : btAll (fun x => faithful extra12xPos extra12xNeg x ∧ x.1 < 2^256) extra12xW := buildWiresBT_faithful extra12xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra12xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra12xG = extra12xG) extra12xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra12xSliceList : List (Option (Nat × Nat)) := []
def extra12xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra12xSliceList
lemma extra12xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra12xR extra12xG p.1 p.2) extra12xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra12xR extra12xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra12xEmpty : BT (List (List Nat)) := BT.empty
lemma extra12xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra12xG (3 - 1) xs.toFinset) extra12xEmpty := trivial

end Frontier
