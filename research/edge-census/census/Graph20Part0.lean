import Theta233Lower
import Graph19
namespace Frontier
open CycleLeaves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cert285xR : List Nat := varsOf 51
def cert285xG : Nat := 0xeeeeaaaaeeee0000eeeeaaaaeeee0000eeeeaaaaeeee0000eeeeaaaaeeee0000
def cert285xPos : List Nat := [17,17,18,33,35,35,50]
def cert285xNeg : List Nat := [1,16,2,1,3,34,34]
def cert285xMask : Nat := fullMask 7
def cert285xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3b,0x19),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x74,0x74),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x47,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78,0x60)]
def cert285xSteps : List (Nat × Nat × Nat) := []
def cert285xW : BT Decor := buildWiresBT 2 cert285xBase cert285xSteps
def cert285xAutoList : List (List (Nat × Nat)) := [[]]
def cert285xAutos : BT (List (Nat × Nat)) := btOfList 1 cert285xAutoList
lemma cert285xPairs : goodPairs cert285xG cert285xPos cert285xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert285xBaseOk : ∀ x ∈ cert285xBase, faithful cert285xPos cert285xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert285xWOk : btAll (fun x => faithful cert285xPos cert285xNeg x ∧ x.1 < 2^256) cert285xW := buildWiresBT_faithful cert285xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert285xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert285xG = cert285xG) cert285xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert285xSliceList : List (Option (Nat × Nat)) := []
def cert285xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert285xSliceList
lemma cert285xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert285xR cert285xG p.1 p.2) cert285xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert285xR cert285xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert285xEmpty : BT (List (List Nat)) := BT.empty
lemma cert285xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert285xG (3 - 1) xs.toFinset) cert285xEmpty := trivial
def cert285xBlock3_0Specs : List PoolSpec := []
def cert285xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert285xW cert285xR cert285xSlices cert285xBlock3_0Specs
def cert285xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert285xBlock3_0Ok : checkNodesBT cert285xW cert285xG cert285xMask cert285xBlock3_0Pools cert285xAutos cert285xEmpty 3 cert285xBlock3_0 = true := by decide +kernel
lemma cert285xBlock3_0Mem : ∀ ns ∈ cert285xBlock3_0, Impossible cert285xG 3 (nodeValsBT cert285xW ns).toFinset := checkNodesBT_mem (by decide) cert285xPairs cert285xWOk (buildPoolsBT_sound cert285xSlicesOk) cert285xAutosOk cert285xEmptyOk cert285xBlock3_0Ok
def cert285xNodes3 : List NodeSpec := cert285xBlock3_0
def cert285xBucket3 : BT (List (List Nat)) := buildBucketsBT cert285xW cert285xNodes3
lemma cert285xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert285xG 3 xs.toFinset) cert285xBucket3 := buildBucketsBT_of_mem cert285xBlock3_0Mem
lemma cert285xBound : Lower cert285xR cert285xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,16,18),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) cert285xBucket3Ok (by decide +kernel)
def cert286xR : List Nat := varsOf 83
def cert286xG : Nat := 0xeeeecccceeeecccceeee0000eeee0000eeeecccceeeecccceeee0000eeee0000
def cert286xPos : List Nat := [17,17,18,18,66,67,67,81]
def cert286xNeg : List Nat := [1,16,2,16,2,3,65,65]
def cert286xMask : Nat := fullMask 8
def cert286xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xe3,0xe1),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x7c,0x34),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0xa),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0xc0)]
def cert286xSteps : List (Nat × Nat × Nat) := []
def cert286xW : BT Decor := buildWiresBT 2 cert286xBase cert286xSteps
def cert286xAutoList : List (List (Nat × Nat)) := [[]]
def cert286xAutos : BT (List (Nat × Nat)) := btOfList 1 cert286xAutoList
lemma cert286xPairs : goodPairs cert286xG cert286xPos cert286xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert286xBaseOk : ∀ x ∈ cert286xBase, faithful cert286xPos cert286xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert286xWOk : btAll (fun x => faithful cert286xPos cert286xNeg x ∧ x.1 < 2^256) cert286xW := buildWiresBT_faithful cert286xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert286xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert286xG = cert286xG) cert286xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert286xSliceList : List (Option (Nat × Nat)) := []
def cert286xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert286xSliceList
lemma cert286xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert286xR cert286xG p.1 p.2) cert286xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert286xR cert286xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert286xEmpty : BT (List (List Nat)) := BT.empty
lemma cert286xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert286xG (3 - 1) xs.toFinset) cert286xEmpty := trivial
def cert286xBlock3_0Specs : List PoolSpec := []
def cert286xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert286xW cert286xR cert286xSlices cert286xBlock3_0Specs
def cert286xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert286xBlock3_0Ok : checkNodesBT cert286xW cert286xG cert286xMask cert286xBlock3_0Pools cert286xAutos cert286xEmpty 3 cert286xBlock3_0 = true := by decide +kernel
lemma cert286xBlock3_0Mem : ∀ ns ∈ cert286xBlock3_0, Impossible cert286xG 3 (nodeValsBT cert286xW ns).toFinset := checkNodesBT_mem (by decide) cert286xPairs cert286xWOk (buildPoolsBT_sound cert286xSlicesOk) cert286xAutosOk cert286xEmptyOk cert286xBlock3_0Ok
def cert286xNodes3 : List NodeSpec := cert286xBlock3_0
def cert286xBucket3 : BT (List (List Nat)) := buildBucketsBT cert286xW cert286xNodes3
lemma cert286xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert286xG 3 xs.toFinset) cert286xBucket3 := buildBucketsBT_of_mem cert286xBlock3_0Mem
lemma cert286xBound : Lower cert286xR cert286xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,16,18),(VAR 4,1,17),(VAR 6,2,66)]) (by decide +kernel) cert286xBucket3Ok (by decide +kernel)
def cert287xR : List Nat := varsOf 99
def cert287xG : Nat := 0xffffffffccccccccaaaaaaaa00000000ffffffffccccccccaaaaaaaa00000000
def cert287xPos : List Nat := [33,33,35,35,66,67,96,96]
def cert287xNeg : List Nat := [1,32,3,34,2,3,32,64]
def cert287xMask : Nat := fullMask 8
def cert287xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c,0x3c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcf,0x4a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x80)]
def cert287xSteps : List (Nat × Nat × Nat) := []
def cert287xW : BT Decor := buildWiresBT 2 cert287xBase cert287xSteps
def cert287xAutoList : List (List (Nat × Nat)) := [[]]
def cert287xAutos : BT (List (Nat × Nat)) := btOfList 1 cert287xAutoList
lemma cert287xPairs : goodPairs cert287xG cert287xPos cert287xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert287xBaseOk : ∀ x ∈ cert287xBase, faithful cert287xPos cert287xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert287xWOk : btAll (fun x => faithful cert287xPos cert287xNeg x ∧ x.1 < 2^256) cert287xW := buildWiresBT_faithful cert287xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert287xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert287xG = cert287xG) cert287xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert287xSliceList : List (Option (Nat × Nat)) := []
def cert287xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert287xSliceList
lemma cert287xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert287xR cert287xG p.1 p.2) cert287xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert287xR cert287xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert287xEmpty : BT (List (List Nat)) := BT.empty
lemma cert287xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert287xG (3 - 1) xs.toFinset) cert287xEmpty := trivial
def cert287xBlock3_0Specs : List PoolSpec := []
def cert287xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert287xW cert287xR cert287xSlices cert287xBlock3_0Specs
def cert287xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert287xBlock3_0Ok : checkNodesBT cert287xW cert287xG cert287xMask cert287xBlock3_0Pools cert287xAutos cert287xEmpty 3 cert287xBlock3_0 = true := by decide +kernel
lemma cert287xBlock3_0Mem : ∀ ns ∈ cert287xBlock3_0, Impossible cert287xG 3 (nodeValsBT cert287xW ns).toFinset := checkNodesBT_mem (by decide) cert287xPairs cert287xWOk (buildPoolsBT_sound cert287xSlicesOk) cert287xAutosOk cert287xEmptyOk cert287xBlock3_0Ok
def cert287xNodes3 : List NodeSpec := cert287xBlock3_0
def cert287xBucket3 : BT (List (List Nat)) := buildBucketsBT cert287xW cert287xNodes3
lemma cert287xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert287xG 3 xs.toFinset) cert287xBucket3 := buildBucketsBT_of_mem cert287xBlock3_0Mem
lemma cert287xBound : Lower cert287xR cert287xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 1,64,66),(VAR 5,1,33),(VAR 6,2,66)]) (by decide +kernel) cert287xBucket3Ok (by decide +kernel)
def cert288xR : List Nat := varsOf 113
def cert288xG : Nat := 0xffffffffaaaa0000aaaaaaaaaaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000
def cert288xPos : List Nat := [17,17,33,33,81,81,112]
def cert288xNeg : List Nat := [1,16,1,32,65,80,80]
def cert288xMask : Nat := fullMask 7
def cert288xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x73,0x62),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x8),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x70)]
def cert288xSteps : List (Nat × Nat × Nat) := []
def cert288xW : BT Decor := buildWiresBT 2 cert288xBase cert288xSteps
def cert288xAutoList : List (List (Nat × Nat)) := [[]]
def cert288xAutos : BT (List (Nat × Nat)) := btOfList 1 cert288xAutoList
lemma cert288xPairs : goodPairs cert288xG cert288xPos cert288xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert288xBaseOk : ∀ x ∈ cert288xBase, faithful cert288xPos cert288xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert288xWOk : btAll (fun x => faithful cert288xPos cert288xNeg x ∧ x.1 < 2^256) cert288xW := buildWiresBT_faithful cert288xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert288xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert288xG = cert288xG) cert288xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert288xSliceList : List (Option (Nat × Nat)) := []
def cert288xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert288xSliceList
lemma cert288xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert288xR cert288xG p.1 p.2) cert288xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert288xR cert288xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert288xEmpty : BT (List (List Nat)) := BT.empty
lemma cert288xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert288xG (3 - 1) xs.toFinset) cert288xEmpty := trivial
def cert288xBlock3_0Specs : List PoolSpec := []
def cert288xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert288xW cert288xR cert288xSlices cert288xBlock3_0Specs
def cert288xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert288xBlock3_0Ok : checkNodesBT cert288xW cert288xG cert288xMask cert288xBlock3_0Pools cert288xAutos cert288xEmpty 3 cert288xBlock3_0 = true := by decide +kernel
lemma cert288xBlock3_0Mem : ∀ ns ∈ cert288xBlock3_0, Impossible cert288xG 3 (nodeValsBT cert288xW ns).toFinset := checkNodesBT_mem (by decide) cert288xPairs cert288xWOk (buildPoolsBT_sound cert288xSlicesOk) cert288xAutosOk cert288xEmptyOk cert288xBlock3_0Ok
def cert288xNodes3 : List NodeSpec := cert288xBlock3_0
def cert288xBucket3 : BT (List (List Nat)) := buildBucketsBT cert288xW cert288xNodes3
lemma cert288xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert288xG 3 xs.toFinset) cert288xBucket3 := buildBucketsBT_of_mem cert288xBlock3_0Mem
lemma cert288xBound : Lower cert288xR cert288xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,32,96)]) (by decide +kernel) cert288xBucket3Ok (by decide +kernel)
def cert289xR : List Nat := varsOf 114
def cert289xG : Nat := 0xffffffffcccccccccccc0000cccc0000ffffffffcccccccccccc0000cccc0000
def cert289xPos : List Nat := [18,18,50,50,66,66,112]
def cert289xNeg : List Nat := [2,16,34,48,2,64,48]
def cert289xMask : Nat := fullMask 7
def cert289xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x4f,0x4a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x4c,0x4c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x70,0x20)]
def cert289xSteps : List (Nat × Nat × Nat) := []
def cert289xW : BT Decor := buildWiresBT 2 cert289xBase cert289xSteps
def cert289xAutoList : List (List (Nat × Nat)) := [[]]
def cert289xAutos : BT (List (Nat × Nat)) := btOfList 1 cert289xAutoList
lemma cert289xPairs : goodPairs cert289xG cert289xPos cert289xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert289xBaseOk : ∀ x ∈ cert289xBase, faithful cert289xPos cert289xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert289xWOk : btAll (fun x => faithful cert289xPos cert289xNeg x ∧ x.1 < 2^256) cert289xW := buildWiresBT_faithful cert289xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert289xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert289xG = cert289xG) cert289xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert289xSliceList : List (Option (Nat × Nat)) := []
def cert289xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert289xSliceList
lemma cert289xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert289xR cert289xG p.1 p.2) cert289xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert289xR cert289xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert289xEmpty : BT (List (List Nat)) := BT.empty
lemma cert289xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert289xG (3 - 1) xs.toFinset) cert289xEmpty := trivial
def cert289xBlock3_0Specs : List PoolSpec := []
def cert289xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert289xW cert289xR cert289xSlices cert289xBlock3_0Specs
def cert289xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert289xBlock3_0Ok : checkNodesBT cert289xW cert289xG cert289xMask cert289xBlock3_0Pools cert289xAutos cert289xEmpty 3 cert289xBlock3_0 = true := by decide +kernel
lemma cert289xBlock3_0Mem : ∀ ns ∈ cert289xBlock3_0, Impossible cert289xG 3 (nodeValsBT cert289xW ns).toFinset := checkNodesBT_mem (by decide) cert289xPairs cert289xWOk (buildPoolsBT_sound cert289xSlicesOk) cert289xAutosOk cert289xEmptyOk cert289xBlock3_0Ok
def cert289xNodes3 : List NodeSpec := cert289xBlock3_0
def cert289xBucket3 : BT (List (List Nat)) := buildBucketsBT cert289xW cert289xNodes3
lemma cert289xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert289xG 3 xs.toFinset) cert289xBucket3 := buildBucketsBT_of_mem cert289xBlock3_0Mem
lemma cert289xBound : Lower cert289xR cert289xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 5,64,96),(VAR 6,2,66)]) (by decide +kernel) cert289xBucket3Ok (by decide +kernel)
def cert284xR : List Nat := varsOf 115
def cert284xG : Nat := 0xffffffffeeeecccceeeeaaaaeeee0000ffffffffeeeecccceeeeaaaaeeee0000
def cert284xPos : List Nat := [17,17,17,17,17,18,18,18,18,18,33,33,33,33,33,35,35,50,50,66,66,66,67,67,81,81,96,96,112,112]
def cert284xNeg : List Nat := [1,3,16,48,65,2,3,16,34,80,1,3,32,34,65,3,34,34,48,2,3,64,3,65,65,80,32,64,48,80]
def cert284xMask : Nat := fullMask 30
def cert284xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3c1fc1f,0x1d0cc53),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xff83e0,0x5ba962),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x330603ff,0x3204028c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c07fc00,0x14073108),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3ff80000,0x2ba04210)]
def cert284xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,2),(1,0,2),(1,0,3),(1,0,4),(3,3,9),(1,1,2),(1,1,3),(2,12,4),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(3,1,17),(1,3,4)]
def cert284xW : BT Decor := buildWiresBT 5 cert284xBase cert284xSteps
def cert284xAutoList : List (List (Nat × Nat)) := [[]]
def cert284xAutos : BT (List (Nat × Nat)) := btOfList 1 cert284xAutoList
lemma cert284xPairs : goodPairs cert284xG cert284xPos cert284xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert284xBaseOk : ∀ x ∈ cert284xBase, faithful cert284xPos cert284xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert284xWOk : btAll (fun x => faithful cert284xPos cert284xNeg x ∧ x.1 < 2^256) cert284xW := buildWiresBT_faithful cert284xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert284xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert284xG = cert284xG) cert284xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert284xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 2 0,4),some (subcubeFast 1 0,4)]
def cert284xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert284xSliceList
lemma cert284xSlice0 : Slice cert284xR cert284xG (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert285xR) (qGoal := cert285xG) (by decide +kernel) cert285xBound
lemma cert284xSlice1 : Slice cert284xR cert284xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert286xR) (qGoal := cert286xG) (by decide +kernel) cert286xBound
lemma cert284xSlice2 : Slice cert284xR cert284xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert287xR) (qGoal := cert287xG) (by decide +kernel) cert287xBound
lemma cert284xSlice3 : Slice cert284xR cert284xG (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert288xR) (qGoal := cert288xG) (by decide +kernel) cert288xBound
lemma cert284xSlice4 : Slice cert284xR cert284xG (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert289xR) (qGoal := cert289xG) (by decide +kernel) cert289xBound
lemma cert284xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert284xR cert284xG p.1 p.2) cert284xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert284xR cert284xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert284xSlice0) (forall_cons (fun _ h => by cases h; exact cert284xSlice1) (forall_cons (fun _ h => by cases h; exact cert284xSlice2) (forall_cons (fun _ h => by cases h; exact cert284xSlice3) (forall_cons (fun _ h => by cases h; exact cert284xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert284xEmpty : BT (List (List Nat)) := BT.empty
lemma cert284xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert284xG (4 - 1) xs.toFinset) cert284xEmpty := trivial
def cert284xBlock4_0Specs : List PoolSpec := []
def cert284xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert284xW cert284xR cert284xSlices cert284xBlock4_0Specs
def cert284xBlock4_0 : List NodeSpec := [([13,0,1,2,3],[],[]),([10,0,1,2,4],[],[]),([6,0,1,3,4],[],[])]
lemma cert284xBlock4_0Ok : checkNodesBT cert284xW cert284xG cert284xMask cert284xBlock4_0Pools cert284xAutos cert284xEmpty 4 cert284xBlock4_0 = true := by decide +kernel
lemma cert284xBlock4_0Mem : ∀ ns ∈ cert284xBlock4_0, Impossible cert284xG 4 (nodeValsBT cert284xW ns).toFinset := checkNodesBT_mem (by decide) cert284xPairs cert284xWOk (buildPoolsBT_sound cert284xSlicesOk) cert284xAutosOk cert284xEmptyOk cert284xBlock4_0Ok
def cert284xBlock4_1Specs : List PoolSpec := []
def cert284xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert284xW cert284xR cert284xSlices cert284xBlock4_1Specs
def cert284xBlock4_1 : List NodeSpec := [([18,0,2,3,4],[],[]),([16,1,2,3,4],[],[])]
lemma cert284xBlock4_1Ok : checkNodesBT cert284xW cert284xG cert284xMask cert284xBlock4_1Pools cert284xAutos cert284xEmpty 4 cert284xBlock4_1 = true := by decide +kernel
lemma cert284xBlock4_1Mem : ∀ ns ∈ cert284xBlock4_1, Impossible cert284xG 4 (nodeValsBT cert284xW ns).toFinset := checkNodesBT_mem (by decide) cert284xPairs cert284xWOk (buildPoolsBT_sound cert284xSlicesOk) cert284xAutosOk cert284xEmptyOk cert284xBlock4_1Ok
def cert284xNodes4 : List NodeSpec := cert284xBlock4_0 ++ cert284xBlock4_1
def cert284xBucket4 : BT (List (List Nat)) := buildBucketsBT cert284xW cert284xNodes4
lemma cert284xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert284xG 4 xs.toFinset) cert284xBucket4 := buildBucketsBT_of_mem (forall_append cert284xBlock4_0Mem cert284xBlock4_1Mem)
def cert284xBlock5_0Specs : List PoolSpec := [(2,[])]
def cert284xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert284xW cert284xR cert284xSlices cert284xBlock5_0Specs
def cert284xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[],[])]
lemma cert284xBlock5_0Ok : checkNodesBT cert284xW cert284xG cert284xMask cert284xBlock5_0Pools cert284xAutos cert284xBucket4 5 cert284xBlock5_0 = true := by decide +kernel
lemma cert284xBlock5_0Mem : ∀ ns ∈ cert284xBlock5_0, Impossible cert284xG 5 (nodeValsBT cert284xW ns).toFinset := checkNodesBT_mem (by decide) cert284xPairs cert284xWOk (buildPoolsBT_sound cert284xSlicesOk) cert284xAutosOk cert284xBucket4Ok cert284xBlock5_0Ok
def cert284xBlock5_1Specs : List PoolSpec := [(0,[]),(4,[])]
def cert284xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert284xW cert284xR cert284xSlices cert284xBlock5_1Specs
def cert284xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,12,4],[0],[0]),([0,1,2,3,15,4],[1],[0])]
lemma cert284xBlock5_1Ok : checkNodesBT cert284xW cert284xG cert284xMask cert284xBlock5_1Pools cert284xAutos cert284xBucket4 5 cert284xBlock5_1 = true := by decide +kernel
lemma cert284xBlock5_1Mem : ∀ ns ∈ cert284xBlock5_1, Impossible cert284xG 5 (nodeValsBT cert284xW ns).toFinset := checkNodesBT_mem (by decide) cert284xPairs cert284xWOk (buildPoolsBT_sound cert284xSlicesOk) cert284xAutosOk cert284xBucket4Ok cert284xBlock5_1Ok
def cert284xBlock5_2Specs : List PoolSpec := [(1,[]),(3,[])]
def cert284xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert284xW cert284xR cert284xSlices cert284xBlock5_2Specs
def cert284xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,17],[1],[0])]
lemma cert284xBlock5_2Ok : checkNodesBT cert284xW cert284xG cert284xMask cert284xBlock5_2Pools cert284xAutos cert284xBucket4 5 cert284xBlock5_2 = true := by decide +kernel
lemma cert284xBlock5_2Mem : ∀ ns ∈ cert284xBlock5_2, Impossible cert284xG 5 (nodeValsBT cert284xW ns).toFinset := checkNodesBT_mem (by decide) cert284xPairs cert284xWOk (buildPoolsBT_sound cert284xSlicesOk) cert284xAutosOk cert284xBucket4Ok cert284xBlock5_2Ok
def cert284xBlock5_3Specs : List PoolSpec := []
def cert284xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert284xW cert284xR cert284xSlices cert284xBlock5_3Specs
def cert284xBlock5_3 : List NodeSpec := [([0,1,2,3,4,19],[],[])]
lemma cert284xBlock5_3Ok : checkNodesBT cert284xW cert284xG cert284xMask cert284xBlock5_3Pools cert284xAutos cert284xBucket4 5 cert284xBlock5_3 = true := by decide +kernel
lemma cert284xBlock5_3Mem : ∀ ns ∈ cert284xBlock5_3, Impossible cert284xG 5 (nodeValsBT cert284xW ns).toFinset := checkNodesBT_mem (by decide) cert284xPairs cert284xWOk (buildPoolsBT_sound cert284xSlicesOk) cert284xAutosOk cert284xBucket4Ok cert284xBlock5_3Ok
def cert284xNodes5 : List NodeSpec := cert284xBlock5_0 ++ cert284xBlock5_1 ++ cert284xBlock5_2 ++ cert284xBlock5_3
def cert284xBucket5 : BT (List (List Nat)) := buildBucketsBT cert284xW cert284xNodes5
lemma cert284xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert284xG 5 xs.toFinset) cert284xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert284xBlock5_0Mem cert284xBlock5_1Mem) cert284xBlock5_2Mem) cert284xBlock5_3Mem)
def cert284xBlock6_0Specs : List PoolSpec := [(2,[]),(1,[]),(0,[]),(4,[]),(3,[])]
def cert284xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert284xW cert284xR cert284xSlices cert284xBlock6_0Specs
def cert284xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert284xBlock6_0Ok : checkNodesBT cert284xW cert284xG cert284xMask cert284xBlock6_0Pools cert284xAutos cert284xBucket5 6 cert284xBlock6_0 = true := by decide +kernel
lemma cert284xBlock6_0Mem : ∀ ns ∈ cert284xBlock6_0, Impossible cert284xG 6 (nodeValsBT cert284xW ns).toFinset := checkNodesBT_mem (by decide) cert284xPairs cert284xWOk (buildPoolsBT_sound cert284xSlicesOk) cert284xAutosOk cert284xBucket5Ok cert284xBlock6_0Ok
def cert284xNodes6 : List NodeSpec := cert284xBlock6_0
def cert284xBucket6 : BT (List (List Nat)) := buildBucketsBT cert284xW cert284xNodes6
lemma cert284xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert284xG 6 xs.toFinset) cert284xBucket6 := buildBucketsBT_of_mem cert284xBlock6_0Mem
lemma cert284xBound : Lower cert284xR cert284xG 7 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,16,18),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,2,66)]) (by decide +kernel) cert284xBucket6Ok (by decide +kernel)
def cert283xR := varsOf 119
def cert283xG : Nat := 0xffffffffeeeeccccfefefafaeeee0000ffffffffeeeeccccfefefafaeeee0000
lemma cert283xBound : Lower cert283xR cert283xG 8 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,32,36)]) (by decide +kernel) cert284xBound
def cert290xR := varsOf 123
def cert290xG : Nat := 0xffffffffffeeffcceeeeaaaaeeee0000ffffffffffeeffcceeeeaaaaeeee0000
lemma cert290xBound : Lower cert290xR cert290xG 8 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,64,72)]) (by decide +kernel) cert284xBound
def cert293xR : List Nat := varsOf 53
def cert293xG : Nat := 0xfafafafaaaaa0000fafafafaaaaa0000fafafafaaaaa0000fafafafaaaaa0000
def cert293xPos : List Nat := [17,17,21,21,33,33,36,52]
def cert293xNeg : List Nat := [1,16,5,20,1,32,4,20]
def cert293xMask : Nat := fullMask 8
def cert293xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcc,0xcc),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf0,0x20)]
def cert293xSteps : List (Nat × Nat × Nat) := []
def cert293xW : BT Decor := buildWiresBT 2 cert293xBase cert293xSteps
def cert293xAutoList : List (List (Nat × Nat)) := [[]]
def cert293xAutos : BT (List (Nat × Nat)) := btOfList 1 cert293xAutoList
lemma cert293xPairs : goodPairs cert293xG cert293xPos cert293xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert293xBaseOk : ∀ x ∈ cert293xBase, faithful cert293xPos cert293xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert293xWOk : btAll (fun x => faithful cert293xPos cert293xNeg x ∧ x.1 < 2^256) cert293xW := buildWiresBT_faithful cert293xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert293xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert293xG = cert293xG) cert293xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert293xSliceList : List (Option (Nat × Nat)) := []
def cert293xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert293xSliceList
lemma cert293xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert293xR cert293xG p.1 p.2) cert293xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert293xR cert293xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert293xEmpty : BT (List (List Nat)) := BT.empty
lemma cert293xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert293xG (3 - 1) xs.toFinset) cert293xEmpty := trivial
def cert293xBlock3_0Specs : List PoolSpec := []
def cert293xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert293xW cert293xR cert293xSlices cert293xBlock3_0Specs
def cert293xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert293xBlock3_0Ok : checkNodesBT cert293xW cert293xG cert293xMask cert293xBlock3_0Pools cert293xAutos cert293xEmpty 3 cert293xBlock3_0 = true := by decide +kernel
lemma cert293xBlock3_0Mem : ∀ ns ∈ cert293xBlock3_0, Impossible cert293xG 3 (nodeValsBT cert293xW ns).toFinset := checkNodesBT_mem (by decide) cert293xPairs cert293xWOk (buildPoolsBT_sound cert293xSlicesOk) cert293xAutosOk cert293xEmptyOk cert293xBlock3_0Ok
def cert293xNodes3 : List NodeSpec := cert293xBlock3_0
def cert293xBucket3 : BT (List (List Nat)) := buildBucketsBT cert293xW cert293xNodes3
lemma cert293xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert293xG 3 xs.toFinset) cert293xBucket3 := buildBucketsBT_of_mem cert293xBlock3_0Mem
lemma cert293xBound : Lower cert293xR cert293xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 2,32,36),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) cert293xBucket3Ok (by decide +kernel)
def cert294xR : List Nat := varsOf 149
def cert294xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0aaaa0000aaaa0000aaaa0000aaaa0000
def cert294xPos : List Nat := [17,17,21,21,132,133,144,144]
def cert294xNeg : List Nat := [1,16,5,20,4,5,16,128]
def cert294xMask : Nat := fullMask 8
def cert294xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2f,0x25),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert294xSteps : List (Nat × Nat × Nat) := []
def cert294xW : BT Decor := buildWiresBT 2 cert294xBase cert294xSteps
def cert294xAutoList : List (List (Nat × Nat)) := [[]]
def cert294xAutos : BT (List (Nat × Nat)) := btOfList 1 cert294xAutoList
lemma cert294xPairs : goodPairs cert294xG cert294xPos cert294xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert294xBaseOk : ∀ x ∈ cert294xBase, faithful cert294xPos cert294xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert294xWOk : btAll (fun x => faithful cert294xPos cert294xNeg x ∧ x.1 < 2^256) cert294xW := buildWiresBT_faithful cert294xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert294xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert294xG = cert294xG) cert294xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert294xSliceList : List (Option (Nat × Nat)) := []
def cert294xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert294xSliceList
lemma cert294xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert294xR cert294xG p.1 p.2) cert294xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert294xR cert294xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert294xEmpty : BT (List (List Nat)) := BT.empty
lemma cert294xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert294xG (3 - 1) xs.toFinset) cert294xEmpty := trivial
def cert294xBlock3_0Specs : List PoolSpec := []
def cert294xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert294xW cert294xR cert294xSlices cert294xBlock3_0Specs
def cert294xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert294xBlock3_0Ok : checkNodesBT cert294xW cert294xG cert294xMask cert294xBlock3_0Pools cert294xAutos cert294xEmpty 3 cert294xBlock3_0 = true := by decide +kernel
lemma cert294xBlock3_0Mem : ∀ ns ∈ cert294xBlock3_0, Impossible cert294xG 3 (nodeValsBT cert294xW ns).toFinset := checkNodesBT_mem (by decide) cert294xPairs cert294xWOk (buildPoolsBT_sound cert294xSlicesOk) cert294xAutosOk cert294xEmptyOk cert294xBlock3_0Ok
def cert294xNodes3 : List NodeSpec := cert294xBlock3_0
def cert294xBucket3 : BT (List (List Nat)) := buildBucketsBT cert294xW cert294xNodes3
lemma cert294xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert294xG 3 xs.toFinset) cert294xBucket3 := buildBucketsBT_of_mem cert294xBlock3_0Mem
lemma cert294xBound : Lower cert294xR cert294xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 2,128,132),(VAR 4,1,17),(VAR 7,4,132)]) (by decide +kernel) cert294xBucket3Ok (by decide +kernel)
def cert295xR : List Nat := varsOf 165
def cert295xG : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0fafafafa00000000fafafafa00000000
def cert295xPos : List Nat := [33,33,36,36,132,133,133,161]
def cert295xNeg : List Nat := [1,32,4,32,4,5,129,129]
def cert295xMask : Nat := fullMask 8
def cert295xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xe3,0xe1),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7c,0x34),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0xa),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0xc0)]
def cert295xSteps : List (Nat × Nat × Nat) := []
def cert295xW : BT Decor := buildWiresBT 2 cert295xBase cert295xSteps
def cert295xAutoList : List (List (Nat × Nat)) := [[]]
def cert295xAutos : BT (List (Nat × Nat)) := btOfList 1 cert295xAutoList
lemma cert295xPairs : goodPairs cert295xG cert295xPos cert295xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert295xBaseOk : ∀ x ∈ cert295xBase, faithful cert295xPos cert295xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert295xWOk : btAll (fun x => faithful cert295xPos cert295xNeg x ∧ x.1 < 2^256) cert295xW := buildWiresBT_faithful cert295xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert295xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert295xG = cert295xG) cert295xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert295xSliceList : List (Option (Nat × Nat)) := []
def cert295xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert295xSliceList
lemma cert295xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert295xR cert295xG p.1 p.2) cert295xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert295xR cert295xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert295xEmpty : BT (List (List Nat)) := BT.empty
lemma cert295xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert295xG (3 - 1) xs.toFinset) cert295xEmpty := trivial
def cert295xBlock3_0Specs : List PoolSpec := []
def cert295xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert295xW cert295xR cert295xSlices cert295xBlock3_0Specs
def cert295xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert295xBlock3_0Ok : checkNodesBT cert295xW cert295xG cert295xMask cert295xBlock3_0Pools cert295xAutos cert295xEmpty 3 cert295xBlock3_0 = true := by decide +kernel
lemma cert295xBlock3_0Mem : ∀ ns ∈ cert295xBlock3_0, Impossible cert295xG 3 (nodeValsBT cert295xW ns).toFinset := checkNodesBT_mem (by decide) cert295xPairs cert295xWOk (buildPoolsBT_sound cert295xSlicesOk) cert295xAutosOk cert295xEmptyOk cert295xBlock3_0Ok
def cert295xNodes3 : List NodeSpec := cert295xBlock3_0
def cert295xBucket3 : BT (List (List Nat)) := buildBucketsBT cert295xW cert295xNodes3
lemma cert295xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert295xG 3 xs.toFinset) cert295xBucket3 := buildBucketsBT_of_mem cert295xBlock3_0Mem
lemma cert295xBound : Lower cert295xR cert295xG 4 := lower_of_forestBT (essPairs := [(VAR 0,32,33),(VAR 2,32,36),(VAR 5,1,33),(VAR 7,4,132)]) (by decide +kernel) cert295xBucket3Ok (by decide +kernel)
def cert296xR : List Nat := varsOf 177
def cert296xG : Nat := 0xffffaaaaffff0000ffffaaaaffff0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
def cert296xPos : List Nat := [17,17,33,33,161,161,176]
def cert296xNeg : List Nat := [1,16,1,32,129,160,160]
def cert296xMask : Nat := fullMask 7
def cert296xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x43,0x2),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7c,0x68),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x70,0x70)]
def cert296xSteps : List (Nat × Nat × Nat) := []
def cert296xW : BT Decor := buildWiresBT 2 cert296xBase cert296xSteps
def cert296xAutoList : List (List (Nat × Nat)) := [[]]
def cert296xAutos : BT (List (Nat × Nat)) := btOfList 1 cert296xAutoList
lemma cert296xPairs : goodPairs cert296xG cert296xPos cert296xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert296xBaseOk : ∀ x ∈ cert296xBase, faithful cert296xPos cert296xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert296xWOk : btAll (fun x => faithful cert296xPos cert296xNeg x ∧ x.1 < 2^256) cert296xW := buildWiresBT_faithful cert296xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert296xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert296xG = cert296xG) cert296xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert296xSliceList : List (Option (Nat × Nat)) := []
def cert296xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert296xSliceList
lemma cert296xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert296xR cert296xG p.1 p.2) cert296xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert296xR cert296xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert296xEmpty : BT (List (List Nat)) := BT.empty
lemma cert296xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert296xG (3 - 1) xs.toFinset) cert296xEmpty := trivial
def cert296xBlock3_0Specs : List PoolSpec := []
def cert296xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert296xW cert296xR cert296xSlices cert296xBlock3_0Specs
def cert296xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert296xBlock3_0Ok : checkNodesBT cert296xW cert296xG cert296xMask cert296xBlock3_0Pools cert296xAutos cert296xEmpty 3 cert296xBlock3_0 = true := by decide +kernel
lemma cert296xBlock3_0Mem : ∀ ns ∈ cert296xBlock3_0, Impossible cert296xG 3 (nodeValsBT cert296xW ns).toFinset := checkNodesBT_mem (by decide) cert296xPairs cert296xWOk (buildPoolsBT_sound cert296xSlicesOk) cert296xAutosOk cert296xEmptyOk cert296xBlock3_0Ok
def cert296xNodes3 : List NodeSpec := cert296xBlock3_0
def cert296xBucket3 : BT (List (List Nat)) := buildBucketsBT cert296xW cert296xNodes3
lemma cert296xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert296xG 3 xs.toFinset) cert296xBucket3 := buildBucketsBT_of_mem cert296xBlock3_0Mem
lemma cert296xBound : Lower cert296xR cert296xG 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 4,1,17),(VAR 5,1,33),(VAR 7,16,144)]) (by decide +kernel) cert296xBucket3Ok (by decide +kernel)
def cert297xR : List Nat := varsOf 180
def cert297xG : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f000000000f0f0f0f000000000
def cert297xPos : List Nat := [36,36,52,52,132,132,144,176]
def cert297xNeg : List Nat := [4,32,20,48,4,128,16,48]
def cert297xMask : Nat := fullMask 8
def cert297xBase : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f,0x15),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcc,0xcc),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x8f,0x8a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x20)]
def cert297xSteps : List (Nat × Nat × Nat) := []
def cert297xW : BT Decor := buildWiresBT 2 cert297xBase cert297xSteps
def cert297xAutoList : List (List (Nat × Nat)) := [[]]
def cert297xAutos : BT (List (Nat × Nat)) := btOfList 1 cert297xAutoList
lemma cert297xPairs : goodPairs cert297xG cert297xPos cert297xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert297xBaseOk : ∀ x ∈ cert297xBase, faithful cert297xPos cert297xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert297xWOk : btAll (fun x => faithful cert297xPos cert297xNeg x ∧ x.1 < 2^256) cert297xW := buildWiresBT_faithful cert297xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert297xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert297xG = cert297xG) cert297xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert297xSliceList : List (Option (Nat × Nat)) := []
def cert297xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert297xSliceList
lemma cert297xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert297xR cert297xG p.1 p.2) cert297xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert297xR cert297xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert297xEmpty : BT (List (List Nat)) := BT.empty
lemma cert297xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert297xG (3 - 1) xs.toFinset) cert297xEmpty := trivial
def cert297xBlock3_0Specs : List PoolSpec := []
def cert297xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert297xW cert297xR cert297xSlices cert297xBlock3_0Specs
def cert297xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert297xBlock3_0Ok : checkNodesBT cert297xW cert297xG cert297xMask cert297xBlock3_0Pools cert297xAutos cert297xEmpty 3 cert297xBlock3_0 = true := by decide +kernel
lemma cert297xBlock3_0Mem : ∀ ns ∈ cert297xBlock3_0, Impossible cert297xG 3 (nodeValsBT cert297xW ns).toFinset := checkNodesBT_mem (by decide) cert297xPairs cert297xWOk (buildPoolsBT_sound cert297xSlicesOk) cert297xAutosOk cert297xEmptyOk cert297xBlock3_0Ok
def cert297xNodes3 : List NodeSpec := cert297xBlock3_0
def cert297xBucket3 : BT (List (List Nat)) := buildBucketsBT cert297xW cert297xNodes3
lemma cert297xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert297xG 3 xs.toFinset) cert297xBucket3 := buildBucketsBT_of_mem cert297xBlock3_0Mem
lemma cert297xBound : Lower cert297xR cert297xG 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 4,128,144),(VAR 5,4,36),(VAR 7,4,132)]) (by decide +kernel) cert297xBucket3Ok (by decide +kernel)
def cert292xR : List Nat := varsOf 181
def cert292xG : Nat := 0xfffffafafffff0f0fffffafafffff0f0fafafafaaaaa0000fafafafaaaaa0000
def cert292xPos : List Nat := [17,17,17,17,17,21,21,33,33,33,33,33,36,36,36,36,52,52,132,132,132,133,133,144,144,144,161,161,176,176]
def cert292xNeg : List Nat := [1,5,16,20,129,5,20,1,5,32,48,129,4,5,20,32,20,48,4,5,128,5,129,16,20,128,129,160,48,160]
def cert292xMask : Nat := fullMask 30
def cert292xBase : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc600fff,0x46829b3),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7ff060,0x12d716a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3383007f,0x1183444c),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3c03ff80,0x38028600),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x3ffc0000,0x2e500810)]
def cert292xSteps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,3),(1,0,2),(1,0,3),(1,0,4),(3,2,9),(1,1,2),(2,11,4),(1,1,3),(1,1,4),(1,2,3),(3,0,15),(1,2,4),(1,3,4),(3,1,18)]
def cert292xW : BT Decor := buildWiresBT 5 cert292xBase cert292xSteps
def cert292xAutoList : List (List (Nat × Nat)) := [[]]
def cert292xAutos : BT (List (Nat × Nat)) := btOfList 1 cert292xAutoList
lemma cert292xPairs : goodPairs cert292xG cert292xPos cert292xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert292xBaseOk : ∀ x ∈ cert292xBase, faithful cert292xPos cert292xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert292xWOk : btAll (fun x => faithful cert292xPos cert292xNeg x ∧ x.1 < 2^256) cert292xW := buildWiresBT_faithful cert292xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert292xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert292xG = cert292xG) cert292xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert292xSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 128 0,4),some (subcubeFast 32 0,4),some (subcubeFast 16 0,4),some (subcubeFast 4 0,4),some (subcubeFast 1 0,4)]
def cert292xSlices : BT (Option (Nat × Nat)) := btOfList 3 cert292xSliceList
lemma cert292xSlice0 : Slice cert292xR cert292xG (subcubeFast 128 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert293xR) (qGoal := cert293xG) (by decide +kernel) cert293xBound
lemma cert292xSlice1 : Slice cert292xR cert292xG (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert294xR) (qGoal := cert294xG) (by decide +kernel) cert294xBound
lemma cert292xSlice2 : Slice cert292xR cert292xG (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert295xR) (qGoal := cert295xG) (by decide +kernel) cert295xBound
lemma cert292xSlice3 : Slice cert292xR cert292xG (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert296xR) (qGoal := cert296xG) (by decide +kernel) cert296xBound
lemma cert292xSlice4 : Slice cert292xR cert292xG (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := cert297xR) (qGoal := cert297xG) (by decide +kernel) cert297xBound
lemma cert292xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert292xR cert292xG p.1 p.2) cert292xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert292xR cert292xG p.1 p.2) (forall_cons (fun _ h => by cases h; exact cert292xSlice0) (forall_cons (fun _ h => by cases h; exact cert292xSlice1) (forall_cons (fun _ h => by cases h; exact cert292xSlice2) (forall_cons (fun _ h => by cases h; exact cert292xSlice3) (forall_cons (fun _ h => by cases h; exact cert292xSlice4) (fun _ h => (List.not_mem_nil h).elim))))))
def cert292xEmpty : BT (List (List Nat)) := BT.empty
lemma cert292xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert292xG (4 - 1) xs.toFinset) cert292xEmpty := trivial
def cert292xBlock4_0Specs : List PoolSpec := []
def cert292xBlock4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert292xW cert292xR cert292xSlices cert292xBlock4_0Specs
def cert292xBlock4_0 : List NodeSpec := [([12,0,1,2,3],[],[]),([6,0,1,2,4],[],[]),([10,0,1,3,4],[],[])]
lemma cert292xBlock4_0Ok : checkNodesBT cert292xW cert292xG cert292xMask cert292xBlock4_0Pools cert292xAutos cert292xEmpty 4 cert292xBlock4_0 = true := by decide +kernel
lemma cert292xBlock4_0Mem : ∀ ns ∈ cert292xBlock4_0, Impossible cert292xG 4 (nodeValsBT cert292xW ns).toFinset := checkNodesBT_mem (by decide) cert292xPairs cert292xWOk (buildPoolsBT_sound cert292xSlicesOk) cert292xAutosOk cert292xEmptyOk cert292xBlock4_0Ok
def cert292xBlock4_1Specs : List PoolSpec := []
def cert292xBlock4_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert292xW cert292xR cert292xSlices cert292xBlock4_1Specs
def cert292xBlock4_1 : List NodeSpec := [([19,0,2,3,4],[],[]),([16,1,2,3,4],[],[])]
lemma cert292xBlock4_1Ok : checkNodesBT cert292xW cert292xG cert292xMask cert292xBlock4_1Pools cert292xAutos cert292xEmpty 4 cert292xBlock4_1 = true := by decide +kernel
lemma cert292xBlock4_1Mem : ∀ ns ∈ cert292xBlock4_1, Impossible cert292xG 4 (nodeValsBT cert292xW ns).toFinset := checkNodesBT_mem (by decide) cert292xPairs cert292xWOk (buildPoolsBT_sound cert292xSlicesOk) cert292xAutosOk cert292xEmptyOk cert292xBlock4_1Ok
def cert292xNodes4 : List NodeSpec := cert292xBlock4_0 ++ cert292xBlock4_1
def cert292xBucket4 : BT (List (List Nat)) := buildBucketsBT cert292xW cert292xNodes4
lemma cert292xBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert292xG 4 xs.toFinset) cert292xBucket4 := buildBucketsBT_of_mem (forall_append cert292xBlock4_0Mem cert292xBlock4_1Mem)
def cert292xBlock5_0Specs : List PoolSpec := [(1,[]),(0,[])]
def cert292xBlock5_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert292xW cert292xR cert292xSlices cert292xBlock5_0Specs
def cert292xBlock5_0 : List NodeSpec := [([0,1,5,2,3,4],[0],[0]),([0,1,2,7,3,4],[],[]),([0,1,2,11,3,4],[1],[0])]
lemma cert292xBlock5_0Ok : checkNodesBT cert292xW cert292xG cert292xMask cert292xBlock5_0Pools cert292xAutos cert292xBucket4 5 cert292xBlock5_0 = true := by decide +kernel
lemma cert292xBlock5_0Mem : ∀ ns ∈ cert292xBlock5_0, Impossible cert292xG 5 (nodeValsBT cert292xW ns).toFinset := checkNodesBT_mem (by decide) cert292xPairs cert292xWOk (buildPoolsBT_sound cert292xSlicesOk) cert292xAutosOk cert292xBucket4Ok cert292xBlock5_0Ok
def cert292xBlock5_1Specs : List PoolSpec := [(4,[])]
def cert292xBlock5_1Pools : BT (Option BoundPool) := buildPoolsBT 1 cert292xW cert292xR cert292xSlices cert292xBlock5_1Specs
def cert292xBlock5_1 : List NodeSpec := [([0,1,2,3,8,4],[],[]),([0,1,2,3,13,4],[],[]),([0,1,2,3,15,4],[0],[0])]
lemma cert292xBlock5_1Ok : checkNodesBT cert292xW cert292xG cert292xMask cert292xBlock5_1Pools cert292xAutos cert292xBucket4 5 cert292xBlock5_1 = true := by decide +kernel
lemma cert292xBlock5_1Mem : ∀ ns ∈ cert292xBlock5_1, Impossible cert292xG 5 (nodeValsBT cert292xW ns).toFinset := checkNodesBT_mem (by decide) cert292xPairs cert292xWOk (buildPoolsBT_sound cert292xSlicesOk) cert292xAutosOk cert292xBucket4Ok cert292xBlock5_1Ok
def cert292xBlock5_2Specs : List PoolSpec := [(2,[])]
def cert292xBlock5_2Pools : BT (Option BoundPool) := buildPoolsBT 1 cert292xW cert292xR cert292xSlices cert292xBlock5_2Specs
def cert292xBlock5_2 : List NodeSpec := [([0,1,2,3,4,9],[0],[0]),([0,1,2,3,4,14],[],[]),([0,1,2,3,4,17],[],[])]
lemma cert292xBlock5_2Ok : checkNodesBT cert292xW cert292xG cert292xMask cert292xBlock5_2Pools cert292xAutos cert292xBucket4 5 cert292xBlock5_2 = true := by decide +kernel
lemma cert292xBlock5_2Mem : ∀ ns ∈ cert292xBlock5_2, Impossible cert292xG 5 (nodeValsBT cert292xW ns).toFinset := checkNodesBT_mem (by decide) cert292xPairs cert292xWOk (buildPoolsBT_sound cert292xSlicesOk) cert292xAutosOk cert292xBucket4Ok cert292xBlock5_2Ok
def cert292xBlock5_3Specs : List PoolSpec := [(3,[])]
def cert292xBlock5_3Pools : BT (Option BoundPool) := buildPoolsBT 1 cert292xW cert292xR cert292xSlices cert292xBlock5_3Specs
def cert292xBlock5_3 : List NodeSpec := [([0,1,2,3,4,18],[0],[0])]
lemma cert292xBlock5_3Ok : checkNodesBT cert292xW cert292xG cert292xMask cert292xBlock5_3Pools cert292xAutos cert292xBucket4 5 cert292xBlock5_3 = true := by decide +kernel
lemma cert292xBlock5_3Mem : ∀ ns ∈ cert292xBlock5_3, Impossible cert292xG 5 (nodeValsBT cert292xW ns).toFinset := checkNodesBT_mem (by decide) cert292xPairs cert292xWOk (buildPoolsBT_sound cert292xSlicesOk) cert292xAutosOk cert292xBucket4Ok cert292xBlock5_3Ok
def cert292xNodes5 : List NodeSpec := cert292xBlock5_0 ++ cert292xBlock5_1 ++ cert292xBlock5_2 ++ cert292xBlock5_3
def cert292xBucket5 : BT (List (List Nat)) := buildBucketsBT cert292xW cert292xNodes5
lemma cert292xBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert292xG 5 xs.toFinset) cert292xBucket5 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append cert292xBlock5_0Mem cert292xBlock5_1Mem) cert292xBlock5_2Mem) cert292xBlock5_3Mem)
def cert292xBlock6_0Specs : List PoolSpec := [(1,[]),(2,[]),(0,[]),(4,[]),(3,[])]
def cert292xBlock6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 cert292xW cert292xR cert292xSlices cert292xBlock6_0Specs
def cert292xBlock6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
lemma cert292xBlock6_0Ok : checkNodesBT cert292xW cert292xG cert292xMask cert292xBlock6_0Pools cert292xAutos cert292xBucket5 6 cert292xBlock6_0 = true := by decide +kernel
lemma cert292xBlock6_0Mem : ∀ ns ∈ cert292xBlock6_0, Impossible cert292xG 6 (nodeValsBT cert292xW ns).toFinset := checkNodesBT_mem (by decide) cert292xPairs cert292xWOk (buildPoolsBT_sound cert292xSlicesOk) cert292xAutosOk cert292xBucket5Ok cert292xBlock6_0Ok
def cert292xNodes6 : List NodeSpec := cert292xBlock6_0
def cert292xBucket6 : BT (List (List Nat)) := buildBucketsBT cert292xW cert292xNodes6
lemma cert292xBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert292xG 6 xs.toFinset) cert292xBucket6 := buildBucketsBT_of_mem cert292xBlock6_0Mem
lemma cert292xBound : Lower cert292xR cert292xG 7 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 2,32,36),(VAR 4,1,17),(VAR 5,1,33),(VAR 7,4,132)]) (by decide +kernel) cert292xBucket6Ok (by decide +kernel)
def cert291xR := varsOf 183
def cert291xG : Nat := 0xfffffafafffff0f0fffffafafffff0f0fefefafaeeee0000fefefafaeeee0000
lemma cert291xBound : Lower cert291xR cert291xG 8 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,16,18)]) (by decide +kernel) cert292xBound
def cert298xR := varsOf 189
def cert298xG : Nat := 0xfffffffafffffff0fffffffafffffff0fafafafaaaaa0000fafafafaaaaa0000
lemma cert298xBound : Lower cert298xR cert298xG 8 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,128,136)]) (by decide +kernel) cert292xBound
def cert301xR : List Nat := varsOf 90
def cert301xG : Nat := 0xffccffccffccffcccccc0000cccc0000ffccffccffccffcccccc0000cccc0000
def cert301xPos : List Nat := [18,18,26,26,66,66,72,88]
def cert301xNeg : List Nat := [2,16,10,24,2,64,8,24]
def cert301xMask : Nat := fullMask 8
def cert301xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3f,0x15),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xcc,0xcc),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x8f,0x8a),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0,0x20)]
def cert301xSteps : List (Nat × Nat × Nat) := []
def cert301xW : BT Decor := buildWiresBT 2 cert301xBase cert301xSteps
def cert301xAutoList : List (List (Nat × Nat)) := [[]]
def cert301xAutos : BT (List (Nat × Nat)) := btOfList 1 cert301xAutoList
lemma cert301xPairs : goodPairs cert301xG cert301xPos cert301xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert301xBaseOk : ∀ x ∈ cert301xBase, faithful cert301xPos cert301xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert301xWOk : btAll (fun x => faithful cert301xPos cert301xNeg x ∧ x.1 < 2^256) cert301xW := buildWiresBT_faithful cert301xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert301xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert301xG = cert301xG) cert301xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert301xSliceList : List (Option (Nat × Nat)) := []
def cert301xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert301xSliceList
lemma cert301xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert301xR cert301xG p.1 p.2) cert301xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert301xR cert301xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert301xEmpty : BT (List (List Nat)) := BT.empty
lemma cert301xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert301xG (3 - 1) xs.toFinset) cert301xEmpty := trivial
def cert301xBlock3_0Specs : List PoolSpec := []
def cert301xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert301xW cert301xR cert301xSlices cert301xBlock3_0Specs
def cert301xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert301xBlock3_0Ok : checkNodesBT cert301xW cert301xG cert301xMask cert301xBlock3_0Pools cert301xAutos cert301xEmpty 3 cert301xBlock3_0 = true := by decide +kernel
lemma cert301xBlock3_0Mem : ∀ ns ∈ cert301xBlock3_0, Impossible cert301xG 3 (nodeValsBT cert301xW ns).toFinset := checkNodesBT_mem (by decide) cert301xPairs cert301xWOk (buildPoolsBT_sound cert301xSlicesOk) cert301xAutosOk cert301xEmptyOk cert301xBlock3_0Ok
def cert301xNodes3 : List NodeSpec := cert301xBlock3_0
def cert301xBucket3 : BT (List (List Nat)) := buildBucketsBT cert301xW cert301xNodes3
lemma cert301xBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible cert301xG 3 xs.toFinset) cert301xBucket3 := buildBucketsBT_of_mem cert301xBlock3_0Mem
lemma cert301xBound : Lower cert301xR cert301xG 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,64,72),(VAR 4,2,18),(VAR 6,2,66)]) (by decide +kernel) cert301xBucket3Ok (by decide +kernel)
def cert302xR : List Nat := varsOf 154
def cert302xG : Nat := 0xffffff00ffffff00ffffff00ffffff00cccc0000cccc0000cccc0000cccc0000
def cert302xPos : List Nat := [18,18,26,26,136,138,144,144]
def cert302xNeg : List Nat := [2,16,10,24,8,10,16,128]
def cert302xMask : Nat := fullMask 8
def cert302xBase : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x2f,0x25),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c,0x3c),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcf,0x4a),(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xf0,0x80)]
def cert302xSteps : List (Nat × Nat × Nat) := []
def cert302xW : BT Decor := buildWiresBT 2 cert302xBase cert302xSteps
def cert302xAutoList : List (List (Nat × Nat)) := [[]]
def cert302xAutos : BT (List (Nat × Nat)) := btOfList 1 cert302xAutoList
lemma cert302xPairs : goodPairs cert302xG cert302xPos cert302xNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert302xBaseOk : ∀ x ∈ cert302xBase, faithful cert302xPos cert302xNeg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert302xWOk : btAll (fun x => faithful cert302xPos cert302xNeg x ∧ x.1 < 2^256) cert302xW := buildWiresBT_faithful cert302xBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cert302xAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw cert302xG = cert302xG) cert302xAutos := btAll_ofList (autos_of (by decide +kernel))
def cert302xSliceList : List (Option (Nat × Nat)) := []
def cert302xSlices : BT (Option (Nat × Nat)) := btOfList 1 cert302xSliceList
lemma cert302xSlicesOk : btAll (fun o => ∀ p, o = some p → Slice cert302xR cert302xG p.1 p.2) cert302xSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice cert302xR cert302xG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def cert302xEmpty : BT (List (List Nat)) := BT.empty
lemma cert302xEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible cert302xG (3 - 1) xs.toFinset) cert302xEmpty := trivial
def cert302xBlock3_0Specs : List PoolSpec := []
def cert302xBlock3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 cert302xW cert302xR cert302xSlices cert302xBlock3_0Specs
def cert302xBlock3_0 : List NodeSpec := [([0,1,2,3],[],[])]
lemma cert302xBlock3_0Ok : checkNodesBT cert302xW cert302xG cert302xMask cert302xBlock3_0Pools cert302xAutos cert302xEmpty 3 cert302xBlock3_0 = true := by decide +kernel
lemma cert302xBlock3_0Mem : ∀ ns ∈ cert302xBlock3_0, Impossible cert302xG 3 (nodeValsBT cert302xW ns).toFinset := checkNodesBT_mem (by decide) cert302xPairs cert302xWOk (buildPoolsBT_sound cert302xSlicesOk) cert302xAutosOk cert302xEmptyOk cert302xBlock3_0Ok

end Frontier
