import Theta233Lower
import Graph20Part2
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def extra12xBlock3_0Specs : List PoolSpec := []
def extra12xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra12xW extra12xR extra12xSlices extra12xBlock3_0Specs
def extra12xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra12xBlock3_0Ok : checkNodesBT extra12xW extra12xG extra12xMask extra12xBlock3_0Pools extra12xAutos extra12xEmpty 3 extra12xBlock3_0 = true := by decide +kernel
lemma extra12xBlock3_0Mem : ∀ ns ∈ extra12xBlock3_0, Impossible extra12xG 3 (nodeValsBT extra12xW ns).toFinset := checkNodesBT_mem (by decide) extra12xPairs extra12xWOk (buildPoolsBT_sound extra12xSlicesOk) extra12xAutosOk extra12xEmptyOk extra12xBlock3_0Ok
def extra12xNodes3 : List NodeSpec := extra12xBlock3_0
def extra12xBucket3 : BT (List (List Nat)) := buildBucketsBT extra12xW extra12xNodes3
lemma extra12xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra12xG 3 xs.toFinset) extra12xBucket3 := buildBucketsBT_of_mem extra12xBlock3_0Mem
lemma extra12xBound : Lower extra12xR extra12xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 6,2,66),(VAR 7,16,144)]) (by decide +kernel) extra12xBucket3Ok (by decide +kernel)
def extra13xR : List Nat := varsOf 216
def extra13xG : Nat := 0xffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff000000000000000000
def extra13xPos : List Nat := [72,72,88,88,136,136,144,208]
def extra13xNeg : List Nat := [8,64,24,80,8,128,16,80]
def extra13xMask : Nat := fullMask 8
def extra13xBase : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcc,0xcc),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x20)]
def extra13xSteps : List (Nat × Nat × Nat) := []
def extra13xW : BT Decor := buildWiresBT 2 extra13xBase extra13xSteps
def extra13xAutoList : List (List (Nat × Nat)) := [[]]
def extra13xAutos : BT (List (Nat × Nat)) := btOfList 1 extra13xAutoList
lemma extra13xPairs : goodPairs extra13xG extra13xPos extra13xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra13xBaseOk : ∀ x ∈ extra13xBase, faithful extra13xPos extra13xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra13xWOk : btAll (fun x => faithful extra13xPos extra13xNeg x ∧ x.1 < 2^256) extra13xW := buildWiresBT_faithful extra13xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra13xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra13xG = extra13xG) extra13xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra13xSliceList : List (Option (Nat × Nat)) := []
def extra13xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra13xSliceList
lemma extra13xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra13xR extra13xG p.1 p.2) extra13xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra13xR extra13xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra13xEmpty : BT (List (List Nat)) := BT.empty
lemma extra13xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra13xG (3 - 1) xs.toFinset) extra13xEmpty := trivial
def extra13xBlock3_0Specs : List PoolSpec := []
def extra13xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra13xW extra13xR extra13xSlices extra13xBlock3_0Specs
def extra13xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra13xBlock3_0Ok : checkNodesBT extra13xW extra13xG extra13xMask extra13xBlock3_0Pools extra13xAutos extra13xEmpty 3 extra13xBlock3_0 = true := by decide +kernel
lemma extra13xBlock3_0Mem : ∀ ns ∈ extra13xBlock3_0, Impossible extra13xG 3 (nodeValsBT extra13xW ns).toFinset := checkNodesBT_mem (by decide) extra13xPairs extra13xWOk (buildPoolsBT_sound extra13xSlicesOk) extra13xAutosOk extra13xEmptyOk extra13xBlock3_0Ok
def extra13xNodes3 : List NodeSpec := extra13xBlock3_0
def extra13xBucket3 : BT (List (List Nat)) := buildBucketsBT extra13xW extra13xNodes3
lemma extra13xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra13xG 3 xs.toFinset) extra13xBucket3 := buildBucketsBT_of_mem extra13xBlock3_0Mem
lemma extra13xBound : Lower extra13xR extra13xG 4 := lower_of_forestBT (essPairs := [(VAR 3,64,72),(VAR 4,128,144),(VAR 6,8,72),(VAR 7,8,136)]) (by decide +kernel) extra13xBucket3Ok (by decide +kernel)
def extra8xR : List Nat := varsOf 218
def extra8xG : Nat := 0xffffffccffffffccffffff00ffffff00ffccffccffccffcccccc0000cccc0000
def extra8xPos : List Nat := [18,18,18,18,18,26,26,66,66,66,66,66,72,72,72,72,88,88,136,136,136,138,138,144,144,144,194,194,208,208]
def extra8xNeg : List Nat := [2,10,16,24,130,10,24,2,10,64,80,130,8,10,24,64,24,80,8,10,128,10,130,16,24,128,130,192,80,192]
def extra8xMask : Nat := fullMask 30
def extra8xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xc600fff,0x46829b3),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7ff060,0x12d716a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3383007f,0x1183444c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3c03ff80,0x38028600),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc0000,0x2e500810)]
def extra8xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,3),(1,0,2),(1,0,3),(1,0,4),(3,2,9),(1,1,2),(2,11,4),(1,1,3),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(1,3,4),(3,1,18)]
def extra8xW : BT Decor := buildWiresBT 5 extra8xBase extra8xSteps
def extra8xAutoList : List (List (Nat × Nat)) := [[]]
def extra8xAutos : BT (List (Nat × Nat)) := btOfList 1 extra8xAutoList
lemma extra8xPairs : goodPairs extra8xG extra8xPos extra8xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra8xBaseOk : ∀ x ∈ extra8xBase, faithful extra8xPos extra8xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra8xWOk : btAll (fun x => faithful extra8xPos extra8xNeg x ∧ x.1 < 2^256) extra8xW := buildWiresBT_faithful extra8xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra8xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra8xG = extra8xG) extra8xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra8xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 64 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4),some (subcubeFast 2 0,4)]
def extra8xSlices : BT (Option (Nat × Nat)) := btOfList 3 extra8xSliceList
lemma extra8xSlice0 : Slice extra8xR extra8xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra9xR) (qGoal := extra9xG) (by decide +kernel) extra9xBound
lemma extra8xSlice1 : Slice extra8xR extra8xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra10xR) (qGoal := extra10xG) (by decide +kernel) extra10xBound
lemma extra8xSlice2 : Slice extra8xR extra8xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra11xR) (qGoal := extra11xG) (by decide +kernel) extra11xBound
lemma extra8xSlice3 : Slice extra8xR extra8xG (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra12xR) (qGoal := extra12xG) (by decide +kernel) extra12xBound
lemma extra8xSlice4 : Slice extra8xR extra8xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra13xR) (qGoal := extra13xG) (by decide +kernel) extra13xBound
lemma extra8xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra8xR extra8xG p.1 p.2) extra8xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra8xR extra8xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact extra8xSlice0) (forall_cons (fun _ h => by cases h; exact extra8xSlice1) (forall_cons (fun _ h => by cases h; exact extra8xSlice2) (forall_cons (fun _ h => by cases h; exact extra8xSlice3) (forall_cons (fun _ h => by cases h; exact extra8xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def extra8xEmpty : BT (List (List Nat)) := BT.empty
lemma extra8xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra8xG (4 - 1) xs.toFinset) extra8xEmpty := trivial
def extra8xBlock4_0Specs : List PoolSpec := []
def extra8xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra8xW extra8xR extra8xSlices extra8xBlock4_0Specs
def extra8xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([6,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma extra8xBlock4_0Ok : checkNodesBT extra8xW extra8xG extra8xMask extra8xBlock4_0Pools extra8xAutos extra8xEmpty 4 extra8xBlock4_0 = true := by decide +kernel
lemma extra8xBlock4_0Mem : ∀ ns ∈ extra8xBlock4_0, Impossible extra8xG 4 (nodeValsBT extra8xW ns).toFinset := checkNodesBT_mem (by decide) extra8xPairs extra8xWOk (buildPoolsBT_sound extra8xSlicesOk) extra8xAutosOk extra8xEmptyOk extra8xBlock4_0Ok
def extra8xBlock4_1Specs : List PoolSpec := []
def extra8xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 extra8xW extra8xR extra8xSlices extra8xBlock4_1Specs
def extra8xBlock4_1 : List NodeSpec := [([19,0,2,3,4],[],[]),([16,1,2,3,4],[],[])]
lemma extra8xBlock4_1Ok : checkNodesBT extra8xW extra8xG extra8xMask extra8xBlock4_1Pools extra8xAutos extra8xEmpty 4 extra8xBlock4_1 = true := by decide +kernel
lemma extra8xBlock4_1Mem : ∀ ns ∈ extra8xBlock4_1, Impossible extra8xG 4 (nodeValsBT extra8xW ns).toFinset := checkNodesBT_mem (by decide) extra8xPairs extra8xWOk (buildPoolsBT_sound extra8xSlicesOk) extra8xAutosOk extra8xEmptyOk extra8xBlock4_1Ok
def extra8xNodes4 : List NodeSpec := extra8xBlock4_0 ++ extra8xBlock4_1
def extra8xBucket4 : BT (List (List Nat)) := buildBucketsBT extra8xW extra8xNodes4
lemma extra8xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra8xG 4 xs.toFinset) extra8xBucket4 := buildBucketsBT_of_mem (forall_append extra8xBlock4_0Mem extra8xBlock4_1Mem)
def extra8xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def extra8xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra8xW extra8xR extra8xSlices extra8xBlock5_0Specs
def extra8xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[1],[0])]
lemma extra8xBlock5_0Ok : checkNodesBT extra8xW extra8xG extra8xMask extra8xBlock5_0Pools extra8xAutos extra8xBucket4 5 extra8xBlock5_0 = true := by decide +kernel
lemma extra8xBlock5_0Mem : ∀ ns ∈ extra8xBlock5_0, Impossible extra8xG 5 (nodeValsBT extra8xW ns).toFinset := checkNodesBT_mem (by decide) extra8xPairs extra8xWOk (buildPoolsBT_sound extra8xSlicesOk) extra8xAutosOk extra8xBucket4Ok extra8xBlock5_0Ok
def extra8xBlock5_1Specs : List PoolSpec := [(4,[])]
def extra8xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 extra8xW extra8xR extra8xSlices extra8xBlock5_1Specs
def extra8xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[],[]),([0,1,2,3,15,4],[0],[0])]
lemma extra8xBlock5_1Ok : checkNodesBT extra8xW extra8xG extra8xMask extra8xBlock5_1Pools extra8xAutos extra8xBucket4 5 extra8xBlock5_1 = true := by decide +kernel
lemma extra8xBlock5_1Mem : ∀ ns ∈ extra8xBlock5_1, Impossible extra8xG 5 (nodeValsBT extra8xW ns).toFinset := checkNodesBT_mem (by decide) extra8xPairs extra8xWOk (buildPoolsBT_sound extra8xSlicesOk) extra8xAutosOk extra8xBucket4Ok extra8xBlock5_1Ok
def extra8xBlock5_2Specs : List PoolSpec := [(2,[])]
def extra8xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 extra8xW extra8xR extra8xSlices extra8xBlock5_2Specs
def extra8xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,17],[],[])]
lemma extra8xBlock5_2Ok : checkNodesBT extra8xW extra8xG extra8xMask extra8xBlock5_2Pools extra8xAutos extra8xBucket4 5 extra8xBlock5_2 = true := by decide +kernel
lemma extra8xBlock5_2Mem : ∀ ns ∈ extra8xBlock5_2, Impossible extra8xG 5 (nodeValsBT extra8xW ns).toFinset := checkNodesBT_mem (by decide) extra8xPairs extra8xWOk (buildPoolsBT_sound extra8xSlicesOk) extra8xAutosOk extra8xBucket4Ok extra8xBlock5_2Ok
def extra8xBlock5_3Specs : List PoolSpec := [(3,[])]
def extra8xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 extra8xW extra8xR extra8xSlices extra8xBlock5_3Specs
def extra8xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma extra8xBlock5_3Ok : checkNodesBT extra8xW extra8xG extra8xMask extra8xBlock5_3Pools extra8xAutos extra8xBucket4 5 extra8xBlock5_3 = true := by decide +kernel
lemma extra8xBlock5_3Mem : ∀ ns ∈ extra8xBlock5_3, Impossible extra8xG 5 (nodeValsBT extra8xW ns).toFinset := checkNodesBT_mem (by decide) extra8xPairs extra8xWOk (buildPoolsBT_sound extra8xSlicesOk) extra8xAutosOk extra8xBucket4Ok extra8xBlock5_3Ok
def extra8xNodes5 : List NodeSpec := extra8xBlock5_0 ++ extra8xBlock5_1 ++ extra8xBlock5_2 ++ extra8xBlock5_3
def extra8xBucket5 : BT (List (List Nat)) := buildBucketsBT extra8xW extra8xNodes5
lemma extra8xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra8xG 5 xs.toFinset) extra8xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append extra8xBlock5_0Mem extra8xBlock5_1Mem) extra8xBlock5_2Mem) extra8xBlock5_3Mem)
def extra8xBlock6_0Specs : List PoolSpec := [(1,[]),(2,[]),(0,[]),(4,[]),(3,[])]
def extra8xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 extra8xW extra8xR extra8xSlices extra8xBlock6_0Specs
def extra8xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma extra8xBlock6_0Ok : checkNodesBT extra8xW extra8xG extra8xMask extra8xBlock6_0Pools extra8xAutos extra8xBucket5 6 extra8xBlock6_0 = true := by decide +kernel
lemma extra8xBlock6_0Mem : ∀ ns ∈ extra8xBlock6_0, Impossible extra8xG 6 (nodeValsBT extra8xW ns).toFinset := checkNodesBT_mem (by decide) extra8xPairs extra8xWOk (buildPoolsBT_sound extra8xSlicesOk) extra8xAutosOk extra8xBucket5Ok extra8xBlock6_0Ok
def extra8xNodes6 : List NodeSpec := extra8xBlock6_0
def extra8xBucket6 : BT (List (List Nat)) := buildBucketsBT extra8xW extra8xNodes6
lemma extra8xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra8xG 6 xs.toFinset) extra8xBucket6 := buildBucketsBT_of_mem extra8xBlock6_0Mem
lemma extra8xBound : Lower extra8xR extra8xG 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,64,72),(VAR 4,2,18),(VAR 6,2,66),(VAR 7,8,136)]) (by decide +kernel) extra8xBucket6Ok (by decide +kernel)
def extra7xR := varsOf 223
def extra7xG : Nat := 0xfffffffcfffffffcfffffff0fffffff0ffeeffccffeeffcceeee0000eeee0000
lemma extra7xBound : Lower extra7xR extra7xG 9 := lift_of (z := 5) (o := 0) (essPairs := [(VAR 0,16,17),(VAR 2,128,132)]) (by decide +kernel) extra8xBound
def extra16xR : List Nat := varsOf 53
def extra16xG : Nat := 0xfafafafaaaaa0000fafafafaaaaa0000fafafafaaaaa0000fafafafaaaaa0000
def extra16xPos : List Nat := [17,17,21,21,33,33,36,52]
def extra16xNeg : List Nat := [1,16,5,20,1,32,4,20]
def extra16xMask : Nat := fullMask 8
def extra16xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcc,0xcc),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf0,0x20)]
def extra16xSteps : List (Nat × Nat × Nat) := []
def extra16xW : BT Decor := buildWiresBT 2 extra16xBase extra16xSteps
def extra16xAutoList : List (List (Nat × Nat)) := [[]]
def extra16xAutos : BT (List (Nat × Nat)) := btOfList 1 extra16xAutoList
lemma extra16xPairs : goodPairs extra16xG extra16xPos extra16xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra16xBaseOk : ∀ x ∈ extra16xBase, faithful extra16xPos extra16xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra16xWOk : btAll (fun x => faithful extra16xPos extra16xNeg x ∧ x.1 < 2^256) extra16xW := buildWiresBT_faithful extra16xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra16xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra16xG = extra16xG) extra16xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra16xSliceList : List (Option (Nat × Nat)) := []
def extra16xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra16xSliceList
lemma extra16xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra16xR extra16xG p.1 p.2) extra16xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra16xR extra16xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra16xEmpty : BT (List (List Nat)) := BT.empty
lemma extra16xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra16xG (3 - 1) xs.toFinset) extra16xEmpty := trivial
def extra16xBlock3_0Specs : List PoolSpec := []
def extra16xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra16xW extra16xR extra16xSlices extra16xBlock3_0Specs
def extra16xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra16xBlock3_0Ok : checkNodesBT extra16xW extra16xG extra16xMask extra16xBlock3_0Pools extra16xAutos extra16xEmpty 3 extra16xBlock3_0 = true := by decide +kernel
lemma extra16xBlock3_0Mem : ∀ ns ∈ extra16xBlock3_0, Impossible extra16xG 3 (nodeValsBT extra16xW ns).toFinset := checkNodesBT_mem (by decide) extra16xPairs extra16xWOk (buildPoolsBT_sound extra16xSlicesOk) extra16xAutosOk extra16xEmptyOk extra16xBlock3_0Ok
def extra16xNodes3 : List NodeSpec := extra16xBlock3_0
def extra16xBucket3 : BT (List (List Nat)) := buildBucketsBT extra16xW extra16xNodes3
lemma extra16xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra16xG 3 xs.toFinset) extra16xBucket3 := buildBucketsBT_of_mem extra16xBlock3_0Mem
lemma extra16xBound : Lower extra16xR extra16xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 2,32,36),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) extra16xBucket3Ok (by decide +kernel)
def extra17xR : List Nat := varsOf 149
def extra17xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0aaaa0000aaaa0000aaaa0000aaaa0000
def extra17xPos : List Nat := [17,17,21,21,132,133,144,144]
def extra17xNeg : List Nat := [1,16,5,20,4,5,16,128]
def extra17xMask : Nat := fullMask 8
def extra17xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def extra17xSteps : List (Nat × Nat × Nat) := []
def extra17xW : BT Decor := buildWiresBT 2 extra17xBase extra17xSteps
def extra17xAutoList : List (List (Nat × Nat)) := [[]]
def extra17xAutos : BT (List (Nat × Nat)) := btOfList 1 extra17xAutoList
lemma extra17xPairs : goodPairs extra17xG extra17xPos extra17xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra17xBaseOk : ∀ x ∈ extra17xBase, faithful extra17xPos extra17xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra17xWOk : btAll (fun x => faithful extra17xPos extra17xNeg x ∧ x.1 < 2^256) extra17xW := buildWiresBT_faithful extra17xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra17xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra17xG = extra17xG) extra17xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra17xSliceList : List (Option (Nat × Nat)) := []
def extra17xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra17xSliceList
lemma extra17xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra17xR extra17xG p.1 p.2) extra17xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra17xR extra17xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra17xEmpty : BT (List (List Nat)) := BT.empty
lemma extra17xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra17xG (3 - 1) xs.toFinset) extra17xEmpty := trivial
def extra17xBlock3_0Specs : List PoolSpec := []
def extra17xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra17xW extra17xR extra17xSlices extra17xBlock3_0Specs
def extra17xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra17xBlock3_0Ok : checkNodesBT extra17xW extra17xG extra17xMask extra17xBlock3_0Pools extra17xAutos extra17xEmpty 3 extra17xBlock3_0 = true := by decide +kernel
lemma extra17xBlock3_0Mem : ∀ ns ∈ extra17xBlock3_0, Impossible extra17xG 3 (nodeValsBT extra17xW ns).toFinset := checkNodesBT_mem (by decide) extra17xPairs extra17xWOk (buildPoolsBT_sound extra17xSlicesOk) extra17xAutosOk extra17xEmptyOk extra17xBlock3_0Ok
def extra17xNodes3 : List NodeSpec := extra17xBlock3_0
def extra17xBucket3 : BT (List (List Nat)) := buildBucketsBT extra17xW extra17xNodes3
lemma extra17xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra17xG 3 xs.toFinset) extra17xBucket3 := buildBucketsBT_of_mem extra17xBlock3_0Mem
lemma extra17xBound : Lower extra17xR extra17xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 2,128,132),(VAR 4,1,17),(VAR 7,4,132)]) (by decide +kernel) extra17xBucket3Ok (by decide +kernel)
def extra18xR : List Nat := varsOf 165
def extra18xG : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0fafafafa00000000fafafafa00000000
def extra18xPos : List Nat := [33,33,36,36,132,133,133,161]
def extra18xNeg : List Nat := [1,32,4,32,4,5,129,129]
def extra18xMask : Nat := fullMask 8
def extra18xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xe3,0xe1),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7c,0x34),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def extra18xSteps : List (Nat × Nat × Nat) := []
def extra18xW : BT Decor := buildWiresBT 2 extra18xBase extra18xSteps
def extra18xAutoList : List (List (Nat × Nat)) := [[]]
def extra18xAutos : BT (List (Nat × Nat)) := btOfList 1 extra18xAutoList
lemma extra18xPairs : goodPairs extra18xG extra18xPos extra18xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra18xBaseOk : ∀ x ∈ extra18xBase, faithful extra18xPos extra18xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra18xWOk : btAll (fun x => faithful extra18xPos extra18xNeg x ∧ x.1 < 2^256) extra18xW := buildWiresBT_faithful extra18xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra18xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra18xG = extra18xG) extra18xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra18xSliceList : List (Option (Nat × Nat)) := []
def extra18xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra18xSliceList
lemma extra18xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra18xR extra18xG p.1 p.2) extra18xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra18xR extra18xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra18xEmpty : BT (List (List Nat)) := BT.empty
lemma extra18xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra18xG (3 - 1) xs.toFinset) extra18xEmpty := trivial
def extra18xBlock3_0Specs : List PoolSpec := []
def extra18xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra18xW extra18xR extra18xSlices extra18xBlock3_0Specs
def extra18xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra18xBlock3_0Ok : checkNodesBT extra18xW extra18xG extra18xMask extra18xBlock3_0Pools extra18xAutos extra18xEmpty 3 extra18xBlock3_0 = true := by decide +kernel
lemma extra18xBlock3_0Mem : ∀ ns ∈ extra18xBlock3_0, Impossible extra18xG 3 (nodeValsBT extra18xW ns).toFinset := checkNodesBT_mem (by decide) extra18xPairs extra18xWOk (buildPoolsBT_sound extra18xSlicesOk) extra18xAutosOk extra18xEmptyOk extra18xBlock3_0Ok
def extra18xNodes3 : List NodeSpec := extra18xBlock3_0
def extra18xBucket3 : BT (List (List Nat)) := buildBucketsBT extra18xW extra18xNodes3
lemma extra18xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra18xG 3 xs.toFinset) extra18xBucket3 := buildBucketsBT_of_mem extra18xBlock3_0Mem
lemma extra18xBound : Lower extra18xR extra18xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 2,32,36),(VAR 5,1,33),(VAR 7,4,132)]) (by decide +kernel) extra18xBucket3Ok (by decide +kernel)
def extra19xR : List Nat := varsOf 177
def extra19xG : Nat := 0xffffaaaaffff0000ffffaaaaffff0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
def extra19xPos : List Nat := [17,17,33,33,161,161,176]
def extra19xNeg : List Nat := [1,16,1,32,129,160,160]
def extra19xMask : Nat := fullMask 7
def extra19xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def extra19xSteps : List (Nat × Nat × Nat) := []
def extra19xW : BT Decor := buildWiresBT 2 extra19xBase extra19xSteps
def extra19xAutoList : List (List (Nat × Nat)) := [[]]
def extra19xAutos : BT (List (Nat × Nat)) := btOfList 1 extra19xAutoList
lemma extra19xPairs : goodPairs extra19xG extra19xPos extra19xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra19xBaseOk : ∀ x ∈ extra19xBase, faithful extra19xPos extra19xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra19xWOk : btAll (fun x => faithful extra19xPos extra19xNeg x ∧ x.1 < 2^256) extra19xW := buildWiresBT_faithful extra19xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra19xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra19xG = extra19xG) extra19xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra19xSliceList : List (Option (Nat × Nat)) := []
def extra19xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra19xSliceList
lemma extra19xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra19xR extra19xG p.1 p.2) extra19xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra19xR extra19xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra19xEmpty : BT (List (List Nat)) := BT.empty
lemma extra19xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra19xG (3 - 1) xs.toFinset) extra19xEmpty := trivial
def extra19xBlock3_0Specs : List PoolSpec := []
def extra19xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra19xW extra19xR extra19xSlices extra19xBlock3_0Specs
def extra19xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra19xBlock3_0Ok : checkNodesBT extra19xW extra19xG extra19xMask extra19xBlock3_0Pools extra19xAutos extra19xEmpty 3 extra19xBlock3_0 = true := by decide +kernel
lemma extra19xBlock3_0Mem : ∀ ns ∈ extra19xBlock3_0, Impossible extra19xG 3 (nodeValsBT extra19xW ns).toFinset := checkNodesBT_mem (by decide) extra19xPairs extra19xWOk (buildPoolsBT_sound extra19xSlicesOk) extra19xAutosOk extra19xEmptyOk extra19xBlock3_0Ok
def extra19xNodes3 : List NodeSpec := extra19xBlock3_0
def extra19xBucket3 : BT (List (List Nat)) := buildBucketsBT extra19xW extra19xNodes3
lemma extra19xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra19xG 3 xs.toFinset) extra19xBucket3 := buildBucketsBT_of_mem extra19xBlock3_0Mem
lemma extra19xBound : Lower extra19xR extra19xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 4,1,17),(VAR 5,1,33),(VAR 7,16,144)]) (by decide +kernel) extra19xBucket3Ok (by decide +kernel)
def extra20xR : List Nat := varsOf 180
def extra20xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f000000000f0f0f0f000000000
def extra20xPos : List Nat := [36,36,52,52,132,132,144,176]
def extra20xNeg : List Nat := [4,32,20,48,4,128,16,48]
def extra20xMask : Nat := fullMask 8
def extra20xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcc,0xcc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x20)]
def extra20xSteps : List (Nat × Nat × Nat) := []
def extra20xW : BT Decor := buildWiresBT 2 extra20xBase extra20xSteps
def extra20xAutoList : List (List (Nat × Nat)) := [[]]
def extra20xAutos : BT (List (Nat × Nat)) := btOfList 1 extra20xAutoList
lemma extra20xPairs : goodPairs extra20xG extra20xPos extra20xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra20xBaseOk : ∀ x ∈ extra20xBase, faithful extra20xPos extra20xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra20xWOk : btAll (fun x => faithful extra20xPos extra20xNeg x ∧ x.1 < 2^256) extra20xW := buildWiresBT_faithful extra20xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra20xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra20xG = extra20xG) extra20xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra20xSliceList : List (Option (Nat × Nat)) := []
def extra20xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra20xSliceList
lemma extra20xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra20xR extra20xG p.1 p.2) extra20xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra20xR extra20xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra20xEmpty : BT (List (List Nat)) := BT.empty
lemma extra20xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra20xG (3 - 1) xs.toFinset) extra20xEmpty := trivial
def extra20xBlock3_0Specs : List PoolSpec := []
def extra20xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra20xW extra20xR extra20xSlices extra20xBlock3_0Specs
def extra20xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra20xBlock3_0Ok : checkNodesBT extra20xW extra20xG extra20xMask extra20xBlock3_0Pools extra20xAutos extra20xEmpty 3 extra20xBlock3_0 = true := by decide +kernel
lemma extra20xBlock3_0Mem : ∀ ns ∈ extra20xBlock3_0, Impossible extra20xG 3 (nodeValsBT extra20xW ns).toFinset := checkNodesBT_mem (by decide) extra20xPairs extra20xWOk (buildPoolsBT_sound extra20xSlicesOk) extra20xAutosOk extra20xEmptyOk extra20xBlock3_0Ok
def extra20xNodes3 : List NodeSpec := extra20xBlock3_0
def extra20xBucket3 : BT (List (List Nat)) := buildBucketsBT extra20xW extra20xNodes3
lemma extra20xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra20xG 3 xs.toFinset) extra20xBucket3 := buildBucketsBT_of_mem extra20xBlock3_0Mem
lemma extra20xBound : Lower extra20xR extra20xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 4,128,144),(VAR 5,4,36),(VAR 7,4,132)]) (by decide +kernel) extra20xBucket3Ok (by decide +kernel)
def extra15xR : List Nat := varsOf 181
def extra15xG : Nat := 0xfffffafafffff0f0fffffafafffff0f0fafafafaaaaa0000fafafafaaaaa0000
def extra15xPos : List Nat := [17,17,17,17,17,21,21,33,33,33,33,33,36,36,36,36,52,52,132,132,132,133,133,144,144,144,161,161,176,176]
def extra15xNeg : List Nat := [1,5,16,20,129,5,20,1,5,32,48,129,4,5,20,32,20,48,4,5,128,5,129,16,20,128,129,160,48,160]
def extra15xMask : Nat := fullMask 30
def extra15xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc600fff,0x46829b3),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7ff060,0x12d716a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3383007f,0x1183444c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c03ff80,0x38028600),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc0000,0x2e500810)]
def extra15xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,3),(1,0,2),(1,0,3),(1,0,4),(3,2,9),(1,1,2),(2,11,4),(1,1,3),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(1,3,4),(3,1,18)]
def extra15xW : BT Decor := buildWiresBT 5 extra15xBase extra15xSteps
def extra15xAutoList : List (List (Nat × Nat)) := [[]]
def extra15xAutos : BT (List (Nat × Nat)) := btOfList 1 extra15xAutoList
lemma extra15xPairs : goodPairs extra15xG extra15xPos extra15xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra15xBaseOk : ∀ x ∈ extra15xBase, faithful extra15xPos extra15xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra15xWOk : btAll (fun x => faithful extra15xPos extra15xNeg x ∧ x.1 < 2^256) extra15xW := buildWiresBT_faithful extra15xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra15xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra15xG = extra15xG) extra15xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra15xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 4 0,4),some (subcubeFast 1 0,4)]
def extra15xSlices : BT (Option (Nat × Nat)) := btOfList 3 extra15xSliceList
lemma extra15xSlice0 : Slice extra15xR extra15xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra16xR) (qGoal := extra16xG) (by decide +kernel) extra16xBound
lemma extra15xSlice1 : Slice extra15xR extra15xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra17xR) (qGoal := extra17xG) (by decide +kernel) extra17xBound
lemma extra15xSlice2 : Slice extra15xR extra15xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra18xR) (qGoal := extra18xG) (by decide +kernel) extra18xBound
lemma extra15xSlice3 : Slice extra15xR extra15xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra19xR) (qGoal := extra19xG) (by decide +kernel) extra19xBound
lemma extra15xSlice4 : Slice extra15xR extra15xG (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra20xR) (qGoal := extra20xG) (by decide +kernel) extra20xBound
lemma extra15xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra15xR extra15xG p.1 p.2) extra15xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra15xR extra15xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact extra15xSlice0) (forall_cons (fun _ h => by cases h; exact extra15xSlice1) (forall_cons (fun _ h => by cases h; exact extra15xSlice2) (forall_cons (fun _ h => by cases h; exact extra15xSlice3) (forall_cons (fun _ h => by cases h; exact extra15xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def extra15xEmpty : BT (List (List Nat)) := BT.empty
lemma extra15xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra15xG (4 - 1) xs.toFinset) extra15xEmpty := trivial
def extra15xBlock4_0Specs : List PoolSpec := []
def extra15xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra15xW extra15xR extra15xSlices extra15xBlock4_0Specs
def extra15xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([6,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma extra15xBlock4_0Ok : checkNodesBT extra15xW extra15xG extra15xMask extra15xBlock4_0Pools extra15xAutos extra15xEmpty 4 extra15xBlock4_0 = true := by decide +kernel
lemma extra15xBlock4_0Mem : ∀ ns ∈ extra15xBlock4_0, Impossible extra15xG 4 (nodeValsBT extra15xW ns).toFinset := checkNodesBT_mem (by decide) extra15xPairs extra15xWOk (buildPoolsBT_sound extra15xSlicesOk) extra15xAutosOk extra15xEmptyOk extra15xBlock4_0Ok
def extra15xBlock4_1Specs : List PoolSpec := []
def extra15xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 extra15xW extra15xR extra15xSlices extra15xBlock4_1Specs
def extra15xBlock4_1 : List NodeSpec := [([19,0,2,3,4],[],[]),([16,1,2,3,4],[],[])]
lemma extra15xBlock4_1Ok : checkNodesBT extra15xW extra15xG extra15xMask extra15xBlock4_1Pools extra15xAutos extra15xEmpty 4 extra15xBlock4_1 = true := by decide +kernel
lemma extra15xBlock4_1Mem : ∀ ns ∈ extra15xBlock4_1, Impossible extra15xG 4 (nodeValsBT extra15xW ns).toFinset := checkNodesBT_mem (by decide) extra15xPairs extra15xWOk (buildPoolsBT_sound extra15xSlicesOk) extra15xAutosOk extra15xEmptyOk extra15xBlock4_1Ok
def extra15xNodes4 : List NodeSpec := extra15xBlock4_0 ++ extra15xBlock4_1
def extra15xBucket4 : BT (List (List Nat)) := buildBucketsBT extra15xW extra15xNodes4
lemma extra15xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra15xG 4 xs.toFinset) extra15xBucket4 := buildBucketsBT_of_mem (forall_append extra15xBlock4_0Mem extra15xBlock4_1Mem)
def extra15xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def extra15xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra15xW extra15xR extra15xSlices extra15xBlock5_0Specs
def extra15xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[1],[0])]
lemma extra15xBlock5_0Ok : checkNodesBT extra15xW extra15xG extra15xMask extra15xBlock5_0Pools extra15xAutos extra15xBucket4 5 extra15xBlock5_0 = true := by decide +kernel
lemma extra15xBlock5_0Mem : ∀ ns ∈ extra15xBlock5_0, Impossible extra15xG 5 (nodeValsBT extra15xW ns).toFinset := checkNodesBT_mem (by decide) extra15xPairs extra15xWOk (buildPoolsBT_sound extra15xSlicesOk) extra15xAutosOk extra15xBucket4Ok extra15xBlock5_0Ok
def extra15xBlock5_1Specs : List PoolSpec := [(4,[])]
def extra15xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 extra15xW extra15xR extra15xSlices extra15xBlock5_1Specs
def extra15xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[],[]),([0,1,2,3,15,4],[0],[0])]
lemma extra15xBlock5_1Ok : checkNodesBT extra15xW extra15xG extra15xMask extra15xBlock5_1Pools extra15xAutos extra15xBucket4 5 extra15xBlock5_1 = true := by decide +kernel
lemma extra15xBlock5_1Mem : ∀ ns ∈ extra15xBlock5_1, Impossible extra15xG 5 (nodeValsBT extra15xW ns).toFinset := checkNodesBT_mem (by decide) extra15xPairs extra15xWOk (buildPoolsBT_sound extra15xSlicesOk) extra15xAutosOk extra15xBucket4Ok extra15xBlock5_1Ok
def extra15xBlock5_2Specs : List PoolSpec := [(2,[])]
def extra15xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 extra15xW extra15xR extra15xSlices extra15xBlock5_2Specs
def extra15xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,17],[],[])]
lemma extra15xBlock5_2Ok : checkNodesBT extra15xW extra15xG extra15xMask extra15xBlock5_2Pools extra15xAutos extra15xBucket4 5 extra15xBlock5_2 = true := by decide +kernel
lemma extra15xBlock5_2Mem : ∀ ns ∈ extra15xBlock5_2, Impossible extra15xG 5 (nodeValsBT extra15xW ns).toFinset := checkNodesBT_mem (by decide) extra15xPairs extra15xWOk (buildPoolsBT_sound extra15xSlicesOk) extra15xAutosOk extra15xBucket4Ok extra15xBlock5_2Ok
def extra15xBlock5_3Specs : List PoolSpec := [(3,[])]
def extra15xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 extra15xW extra15xR extra15xSlices extra15xBlock5_3Specs
def extra15xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma extra15xBlock5_3Ok : checkNodesBT extra15xW extra15xG extra15xMask extra15xBlock5_3Pools extra15xAutos extra15xBucket4 5 extra15xBlock5_3 = true := by decide +kernel
lemma extra15xBlock5_3Mem : ∀ ns ∈ extra15xBlock5_3, Impossible extra15xG 5 (nodeValsBT extra15xW ns).toFinset := checkNodesBT_mem (by decide) extra15xPairs extra15xWOk (buildPoolsBT_sound extra15xSlicesOk) extra15xAutosOk extra15xBucket4Ok extra15xBlock5_3Ok
def extra15xNodes5 : List NodeSpec := extra15xBlock5_0 ++ extra15xBlock5_1 ++ extra15xBlock5_2 ++ extra15xBlock5_3
def extra15xBucket5 : BT (List (List Nat)) := buildBucketsBT extra15xW extra15xNodes5
lemma extra15xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra15xG 5 xs.toFinset) extra15xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append extra15xBlock5_0Mem extra15xBlock5_1Mem) extra15xBlock5_2Mem) extra15xBlock5_3Mem)
def extra15xBlock6_0Specs : List PoolSpec := [(1,[]),(2,[]),(0,[]),(4,[]),(3,[])]
def extra15xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 extra15xW extra15xR extra15xSlices extra15xBlock6_0Specs
def extra15xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma extra15xBlock6_0Ok : checkNodesBT extra15xW extra15xG extra15xMask extra15xBlock6_0Pools extra15xAutos extra15xBucket5 6 extra15xBlock6_0 = true := by decide +kernel
lemma extra15xBlock6_0Mem : ∀ ns ∈ extra15xBlock6_0, Impossible extra15xG 6 (nodeValsBT extra15xW ns).toFinset := checkNodesBT_mem (by decide) extra15xPairs extra15xWOk (buildPoolsBT_sound extra15xSlicesOk) extra15xAutosOk extra15xBucket5Ok extra15xBlock6_0Ok
def extra15xNodes6 : List NodeSpec := extra15xBlock6_0
def extra15xBucket6 : BT (List (List Nat)) := buildBucketsBT extra15xW extra15xNodes6
lemma extra15xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra15xG 6 xs.toFinset) extra15xBucket6 := buildBucketsBT_of_mem extra15xBlock6_0Mem
lemma extra15xBound : Lower extra15xR extra15xG 7 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 2,32,36),(VAR 4,1,17),(VAR 5,1,33),(VAR 7,4,132)]) (by decide +kernel) extra15xBucket6Ok (by decide +kernel)
def extra14xR := varsOf 191
def extra14xG : Nat := 0xfffffffafffffff0fffffffafffffff0fefefafaeeee0000fefefafaeeee0000
lemma extra14xBound : Lower extra14xR extra14xG 9 := lift_of (z := 10) (o := 0) (essPairs := [(VAR 1,16,18),(VAR 3,128,136)]) (by decide +kernel) extra15xBound
def extra23xR : List Nat := varsOf 51
def extra23xG : Nat := 0xeeeeaaaaeeee0000eeeeaaaaeeee0000eeeeaaaaeeee0000eeeeaaaaeeee0000
def extra23xPos : List Nat := [17,17,18,33,35,35,50]
def extra23xNeg : List Nat := [1,16,2,1,3,34,34]
def extra23xMask : Nat := fullMask 7
def extra23xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3b,0x19),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x74,0x74),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x47,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78,0x60)]
def extra23xSteps : List (Nat × Nat × Nat) := []
def extra23xW : BT Decor := buildWiresBT 2 extra23xBase extra23xSteps
def extra23xAutoList : List (List (Nat × Nat)) := [[]]
def extra23xAutos : BT (List (Nat × Nat)) := btOfList 1 extra23xAutoList
lemma extra23xPairs : goodPairs extra23xG extra23xPos extra23xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra23xBaseOk : ∀ x ∈ extra23xBase, faithful extra23xPos extra23xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra23xWOk : btAll (fun x => faithful extra23xPos extra23xNeg x ∧ x.1 < 2^256) extra23xW := buildWiresBT_faithful extra23xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra23xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra23xG = extra23xG) extra23xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra23xSliceList : List (Option (Nat × Nat)) := []
def extra23xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra23xSliceList
lemma extra23xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra23xR extra23xG p.1 p.2) extra23xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra23xR extra23xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra23xEmpty : BT (List (List Nat)) := BT.empty
lemma extra23xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra23xG (3 - 1) xs.toFinset) extra23xEmpty := trivial
def extra23xBlock3_0Specs : List PoolSpec := []
def extra23xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra23xW extra23xR extra23xSlices extra23xBlock3_0Specs
def extra23xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra23xBlock3_0Ok : checkNodesBT extra23xW extra23xG extra23xMask extra23xBlock3_0Pools extra23xAutos extra23xEmpty 3 extra23xBlock3_0 = true := by decide +kernel
lemma extra23xBlock3_0Mem : ∀ ns ∈ extra23xBlock3_0, Impossible extra23xG 3 (nodeValsBT extra23xW ns).toFinset := checkNodesBT_mem (by decide) extra23xPairs extra23xWOk (buildPoolsBT_sound extra23xSlicesOk) extra23xAutosOk extra23xEmptyOk extra23xBlock3_0Ok
def extra23xNodes3 : List NodeSpec := extra23xBlock3_0
def extra23xBucket3 : BT (List (List Nat)) := buildBucketsBT extra23xW extra23xNodes3
lemma extra23xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra23xG 3 xs.toFinset) extra23xBucket3 := buildBucketsBT_of_mem extra23xBlock3_0Mem
lemma extra23xBound : Lower extra23xR extra23xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,16,18),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) extra23xBucket3Ok (by decide +kernel)
def extra24xR : List Nat := varsOf 83
def extra24xG : Nat := 0xeeeecccceeeecccceeee0000eeee0000eeeecccceeeecccceeee0000eeee0000
def extra24xPos : List Nat := [17,17,18,18,66,67,67,81]
def extra24xNeg : List Nat := [1,16,2,16,2,3,65,65]
def extra24xMask : Nat := fullMask 8
def extra24xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xe3,0xe1),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x7c,0x34),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0xa),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0xc0)]
def extra24xSteps : List (Nat × Nat × Nat) := []
def extra24xW : BT Decor := buildWiresBT 2 extra24xBase extra24xSteps
def extra24xAutoList : List (List (Nat × Nat)) := [[]]
def extra24xAutos : BT (List (Nat × Nat)) := btOfList 1 extra24xAutoList
lemma extra24xPairs : goodPairs extra24xG extra24xPos extra24xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra24xBaseOk : ∀ x ∈ extra24xBase, faithful extra24xPos extra24xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra24xWOk : btAll (fun x => faithful extra24xPos extra24xNeg x ∧ x.1 < 2^256) extra24xW := buildWiresBT_faithful extra24xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra24xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra24xG = extra24xG) extra24xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra24xSliceList : List (Option (Nat × Nat)) := []
def extra24xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra24xSliceList
lemma extra24xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra24xR extra24xG p.1 p.2) extra24xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra24xR extra24xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra24xEmpty : BT (List (List Nat)) := BT.empty
lemma extra24xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra24xG (3 - 1) xs.toFinset) extra24xEmpty := trivial
def extra24xBlock3_0Specs : List PoolSpec := []
def extra24xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra24xW extra24xR extra24xSlices extra24xBlock3_0Specs
def extra24xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra24xBlock3_0Ok : checkNodesBT extra24xW extra24xG extra24xMask extra24xBlock3_0Pools extra24xAutos extra24xEmpty 3 extra24xBlock3_0 = true := by decide +kernel
lemma extra24xBlock3_0Mem : ∀ ns ∈ extra24xBlock3_0, Impossible extra24xG 3 (nodeValsBT extra24xW ns).toFinset := checkNodesBT_mem (by decide) extra24xPairs extra24xWOk (buildPoolsBT_sound extra24xSlicesOk) extra24xAutosOk extra24xEmptyOk extra24xBlock3_0Ok
def extra24xNodes3 : List NodeSpec := extra24xBlock3_0
def extra24xBucket3 : BT (List (List Nat)) := buildBucketsBT extra24xW extra24xNodes3
lemma extra24xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra24xG 3 xs.toFinset) extra24xBucket3 := buildBucketsBT_of_mem extra24xBlock3_0Mem
lemma extra24xBound : Lower extra24xR extra24xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,16,18),(VAR 4,1,17),(VAR 6,2,66)]) (by decide +kernel) extra24xBucket3Ok (by decide +kernel)
def extra25xR : List Nat := varsOf 99
def extra25xG : Nat := 0xffffffffccccccccaaaaaaaa00000000ffffffffccccccccaaaaaaaa00000000
def extra25xPos : List Nat := [33,33,35,35,66,67,96,96]
def extra25xNeg : List Nat := [1,32,3,34,2,3,32,64]
def extra25xMask : Nat := fullMask 8
def extra25xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def extra25xSteps : List (Nat × Nat × Nat) := []
def extra25xW : BT Decor := buildWiresBT 2 extra25xBase extra25xSteps
def extra25xAutoList : List (List (Nat × Nat)) := [[]]
def extra25xAutos : BT (List (Nat × Nat)) := btOfList 1 extra25xAutoList
lemma extra25xPairs : goodPairs extra25xG extra25xPos extra25xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra25xBaseOk : ∀ x ∈ extra25xBase, faithful extra25xPos extra25xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra25xWOk : btAll (fun x => faithful extra25xPos extra25xNeg x ∧ x.1 < 2^256) extra25xW := buildWiresBT_faithful extra25xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra25xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra25xG = extra25xG) extra25xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra25xSliceList : List (Option (Nat × Nat)) := []
def extra25xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra25xSliceList
lemma extra25xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra25xR extra25xG p.1 p.2) extra25xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra25xR extra25xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra25xEmpty : BT (List (List Nat)) := BT.empty
lemma extra25xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra25xG (3 - 1) xs.toFinset) extra25xEmpty := trivial
def extra25xBlock3_0Specs : List PoolSpec := []
def extra25xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra25xW extra25xR extra25xSlices extra25xBlock3_0Specs
def extra25xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra25xBlock3_0Ok : checkNodesBT extra25xW extra25xG extra25xMask extra25xBlock3_0Pools extra25xAutos extra25xEmpty 3 extra25xBlock3_0 = true := by decide +kernel
lemma extra25xBlock3_0Mem : ∀ ns ∈ extra25xBlock3_0, Impossible extra25xG 3 (nodeValsBT extra25xW ns).toFinset := checkNodesBT_mem (by decide) extra25xPairs extra25xWOk (buildPoolsBT_sound extra25xSlicesOk) extra25xAutosOk extra25xEmptyOk extra25xBlock3_0Ok
def extra25xNodes3 : List NodeSpec := extra25xBlock3_0
def extra25xBucket3 : BT (List (List Nat)) := buildBucketsBT extra25xW extra25xNodes3
lemma extra25xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra25xG 3 xs.toFinset) extra25xBucket3 := buildBucketsBT_of_mem extra25xBlock3_0Mem
lemma extra25xBound : Lower extra25xR extra25xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 1,64,66),(VAR 5,1,33),(VAR 6,2,66)]) (by decide +kernel) extra25xBucket3Ok (by decide +kernel)
def extra26xR : List Nat := varsOf 113
def extra26xG : Nat := 0xffffffffaaaa0000aaaaaaaaaaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000
def extra26xPos : List Nat := [17,17,33,33,81,81,112]
def extra26xNeg : List Nat := [1,16,1,32,65,80,80]
def extra26xMask : Nat := fullMask 7
def extra26xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def extra26xSteps : List (Nat × Nat × Nat) := []
def extra26xW : BT Decor := buildWiresBT 2 extra26xBase extra26xSteps
def extra26xAutoList : List (List (Nat × Nat)) := [[]]
def extra26xAutos : BT (List (Nat × Nat)) := btOfList 1 extra26xAutoList
lemma extra26xPairs : goodPairs extra26xG extra26xPos extra26xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra26xBaseOk : ∀ x ∈ extra26xBase, faithful extra26xPos extra26xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra26xWOk : btAll (fun x => faithful extra26xPos extra26xNeg x ∧ x.1 < 2^256) extra26xW := buildWiresBT_faithful extra26xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra26xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra26xG = extra26xG) extra26xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra26xSliceList : List (Option (Nat × Nat)) := []
def extra26xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra26xSliceList
lemma extra26xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra26xR extra26xG p.1 p.2) extra26xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra26xR extra26xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra26xEmpty : BT (List (List Nat)) := BT.empty
lemma extra26xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra26xG (3 - 1) xs.toFinset) extra26xEmpty := trivial
def extra26xBlock3_0Specs : List PoolSpec := []
def extra26xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra26xW extra26xR extra26xSlices extra26xBlock3_0Specs
def extra26xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra26xBlock3_0Ok : checkNodesBT extra26xW extra26xG extra26xMask extra26xBlock3_0Pools extra26xAutos extra26xEmpty 3 extra26xBlock3_0 = true := by decide +kernel
lemma extra26xBlock3_0Mem : ∀ ns ∈ extra26xBlock3_0, Impossible extra26xG 3 (nodeValsBT extra26xW ns).toFinset := checkNodesBT_mem (by decide) extra26xPairs extra26xWOk (buildPoolsBT_sound extra26xSlicesOk) extra26xAutosOk extra26xEmptyOk extra26xBlock3_0Ok
def extra26xNodes3 : List NodeSpec := extra26xBlock3_0
def extra26xBucket3 : BT (List (List Nat)) := buildBucketsBT extra26xW extra26xNodes3
lemma extra26xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra26xG 3 xs.toFinset) extra26xBucket3 := buildBucketsBT_of_mem extra26xBlock3_0Mem
lemma extra26xBound : Lower extra26xR extra26xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) extra26xBucket3Ok (by decide +kernel)
def extra27xR : List Nat := varsOf 114
def extra27xG : Nat := 0xffffffffcccccccccccc0000cccc0000ffffffffcccccccccccc0000cccc0000
def extra27xPos : List Nat := [18,18,50,50,66,66,112]
def extra27xNeg : List Nat := [2,16,34,48,2,64,48]
def extra27xMask : Nat := fullMask 7
def extra27xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def extra27xSteps : List (Nat × Nat × Nat) := []
def extra27xW : BT Decor := buildWiresBT 2 extra27xBase extra27xSteps
def extra27xAutoList : List (List (Nat × Nat)) := [[]]
def extra27xAutos : BT (List (Nat × Nat)) := btOfList 1 extra27xAutoList
lemma extra27xPairs : goodPairs extra27xG extra27xPos extra27xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra27xBaseOk : ∀ x ∈ extra27xBase, faithful extra27xPos extra27xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra27xWOk : btAll (fun x => faithful extra27xPos extra27xNeg x ∧ x.1 < 2^256) extra27xW := buildWiresBT_faithful extra27xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra27xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra27xG = extra27xG) extra27xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra27xSliceList : List (Option (Nat × Nat)) := []
def extra27xSlices : BT (Option (Nat × Nat)) := btOfList 1 extra27xSliceList
lemma extra27xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra27xR extra27xG p.1 p.2) extra27xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra27xR extra27xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def extra27xEmpty : BT (List (List Nat)) := BT.empty
lemma extra27xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra27xG (3 - 1) xs.toFinset) extra27xEmpty := trivial
def extra27xBlock3_0Specs : List PoolSpec := []
def extra27xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 extra27xW extra27xR extra27xSlices extra27xBlock3_0Specs
def extra27xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma extra27xBlock3_0Ok : checkNodesBT extra27xW extra27xG extra27xMask extra27xBlock3_0Pools extra27xAutos extra27xEmpty 3 extra27xBlock3_0 = true := by decide +kernel
lemma extra27xBlock3_0Mem : ∀ ns ∈ extra27xBlock3_0, Impossible extra27xG 3 (nodeValsBT extra27xW ns).toFinset := checkNodesBT_mem (by decide) extra27xPairs extra27xWOk (buildPoolsBT_sound extra27xSlicesOk) extra27xAutosOk extra27xEmptyOk extra27xBlock3_0Ok
def extra27xNodes3 : List NodeSpec := extra27xBlock3_0
def extra27xBucket3 : BT (List (List Nat)) := buildBucketsBT extra27xW extra27xNodes3
lemma extra27xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible extra27xG 3 xs.toFinset) extra27xBucket3 := buildBucketsBT_of_mem extra27xBlock3_0Mem
lemma extra27xBound : Lower extra27xR extra27xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) extra27xBucket3Ok (by decide +kernel)
def extra22xR : List Nat := varsOf 115
def extra22xG : Nat := 0xffffffffeeeecccceeeeaaaaeeee0000ffffffffeeeecccceeeeaaaaeeee0000
def extra22xPos : List Nat := [17,17,17,17,17,18,18,18,18,18,33,33,33,33,33,35,35,50,50,66,66,66,67,67,81,81,96,96,112,112]
def extra22xNeg : List Nat := [1,3,16,48,65,2,3,16,34,80,1,3,32,34,65,3,34,34,48,2,3,64,3,65,65,80,32,64,48,80]
def extra22xMask : Nat := fullMask 30
def extra22xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3c1fc1f,0x1d0cc53),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xff83e0,0x5ba962),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x330603ff,0x3204028c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c07fc00,0x14073108),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff80000,0x2ba04210)]
def extra22xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,2),(1,0,2),(1,0,3),(1,0,4),(3,3,9),(1,1,2),(1,1,3),(2,12,4),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(3,1,17),(1,3,4)]
def extra22xW : BT Decor := buildWiresBT 5 extra22xBase extra22xSteps
def extra22xAutoList : List (List (Nat × Nat)) := [[]]
def extra22xAutos : BT (List (Nat × Nat)) := btOfList 1 extra22xAutoList
lemma extra22xPairs : goodPairs extra22xG extra22xPos extra22xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra22xBaseOk : ∀ x ∈ extra22xBase, faithful extra22xPos extra22xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra22xWOk : btAll (fun x => faithful extra22xPos extra22xNeg x ∧ x.1 < 2^256) extra22xW := buildWiresBT_faithful extra22xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma extra22xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw extra22xG = extra22xG) extra22xAutos := btAll_ofList (autos_of (by decide +kernel))
def extra22xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 2 0,4),some (subcubeFast 1 0,4)]
def extra22xSlices : BT (Option (Nat × Nat)) := btOfList 3 extra22xSliceList
lemma extra22xSlice0 : Slice extra22xR extra22xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra23xR) (qGoal := extra23xG) (by decide +kernel) extra23xBound
lemma extra22xSlice1 : Slice extra22xR extra22xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra24xR) (qGoal := extra24xG) (by decide +kernel) extra24xBound
lemma extra22xSlice2 : Slice extra22xR extra22xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra25xR) (qGoal := extra25xG) (by decide +kernel) extra25xBound
lemma extra22xSlice3 : Slice extra22xR extra22xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra26xR) (qGoal := extra26xG) (by decide +kernel) extra26xBound
lemma extra22xSlice4 : Slice extra22xR extra22xG (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := extra27xR) (qGoal := extra27xG) (by decide +kernel) extra27xBound
lemma extra22xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice extra22xR extra22xG p.1 p.2) extra22xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice extra22xR extra22xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact extra22xSlice0) (forall_cons (fun _ h => by cases h; exact extra22xSlice1) (forall_cons (fun _ h => by cases h; exact extra22xSlice2) (forall_cons (fun _ h => by cases h; exact extra22xSlice3) (forall_cons (fun _ h => by cases h; exact extra22xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def extra22xEmpty : BT (List (List Nat)) := BT.empty
lemma extra22xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible extra22xG (4 - 1) xs.toFinset) extra22xEmpty := trivial

end Frontier
