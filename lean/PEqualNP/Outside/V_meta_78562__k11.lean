import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78562__k11_aux
namespace GraphWideHeader



open PEqualNP.CircuitLowerBounds
abbrev Row := Fin 256
abbrev Wire := Row → Bool
def bin (d a b : Nat) : Nat :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
def flipOp (d : Nat) : Nat :=
  match d with
  | 2 => 3
  | 3 => 2
  | _ => d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_comm_flip (d : Nat) (hd : d < 4) (a b : Nat) : bin d a b = bin (flipOp d) b a := by
  interval_cases d <;> simp [bin, flipOp, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma flipOp_lt {d : Nat} (hd : d < 4) : flipOp d < 4 := by
  interval_cases d <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_bin (d a b r : Nat) :
    (bin d a b).testBit r =
      match d with
      | 0 => a.testBit r && b.testBit r
      | 1 => a.testBit r || b.testBit r
      | 2 => a.testBit r && !b.testBit r
      | _ => !a.testBit r && b.testBit r := by
  rcases d with _ | _ | _ | d <;>
    simp [bin, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit r <;> cases b.testBit r <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_lt (d a b : Nat) (ha : a < 2^256) (hb : b < 2^256) : bin d a b < 2^256 := by
  have h1 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x &&& y) < 2^256 := fun x y hx _ =>
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  have h2 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x ||| y) < 2^256 := fun x y hx hy =>
    Nat.or_lt_two_pow hx hy
  have h3 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x ^^^ y) < 2^256 := fun x y hx hy =>
    Nat.xor_lt_two_pow hx hy
  rcases d with _ | _ | _ | d
  · exact h1 a b ha hb
  · exact h2 a b ha hb
  · exact h3 a (a &&& b) ha (h1 a b ha hb)
  · exact h3 b (a &&& b) hb (h1 a b ha hb)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_bit0 (d a b : Nat) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) :
    (bin d a b).testBit 0 = false := by
  rw [testBit_bin]
  rcases d with _ | _ | _ | d <;> simp [ha, hb]
def Live (T : Nat) : Nat → Finset Nat → Prop
  | 0, S => S = {T} ∧ T ≠ 0
  | k + 1, S => ∃ (U : Finset Nat) (a b d : Nat),
      d < 4 ∧ S = insert a (insert b U) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live T k (insert (bin d a b) U)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_nonzero {T k S} (h : Live T k S) : ∀ a ∈ S, a ≠ 0 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, hT⟩ := h; simpa using hT
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, ha, hb, _, _, tail⟩ := h
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    exact ih tail x (Finset.mem_insert_of_mem hx)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_size {T k S} (h : Live T k S) : S.card ≤ k + 1 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; simp
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, hf, tail⟩ := h
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have ht := ih tail
    rw [Finset.card_insert_of_notMem hu] at ht
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_sep {T k S} (h : Live T k S) {r s : Nat} (hd : T.testBit r ≠ T.testBit s) :
    ∃ a ∈ S, a.testBit r ≠ a.testBit s := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; exact ⟨T, by simp, hd⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, _, tail⟩ := h
    obtain ⟨v, hv, hvd⟩ := ih tail
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ha : a.testBit r = a.testBit s
      · refine ⟨b, by simp, fun hb => hvd ?_⟩
        rw [testBit_bin, testBit_bin, ha, hb]
      · exact ⟨a, by simp, ha⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hvd⟩
abbrev SWire := Bool × Nat
def swZero : SWire := (false, 0)
def swFlip (a : SWire) : SWire := (!a.1, a.2)
def opIdx (s t : Bool) : Nat := if s then (if t then 1 else 3) else (if t then 2 else 0)
def swMeet (a b : SWire) : SWire := (a.1 && b.1, bin (opIdx a.1 b.1) a.2 b.2)
def swJoin (a b : SWire) : SWire := swFlip (swMeet (swFlip a) (swFlip b))
def swRead (j : Nat) (a : SWire) : Bool := a.1 != a.2.testBit j
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_zero (j : Nat) : swRead j swZero = false := by simp [swRead, swZero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_flip (j : Nat) (a : SWire) : swRead j (swFlip a) = !(swRead j a) := by
  cases a with | mk s v => cases s <;> cases h : v.testBit j <;> simp [swRead, swFlip, h]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_meet (j : Nat) (a b : SWire) : swRead j (swMeet a b) = (swRead j a && swRead j b) := by
  obtain ⟨s, u⟩ := a; obtain ⟨t, v⟩ := b
  cases s <;> cases t <;> cases hu : u.testBit j <;> cases hv : v.testBit j <;>
    simp [swRead, swMeet, opIdx, testBit_bin, hu, hv]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_join (j : Nat) (a b : SWire) : swRead j (swJoin a b) = (swRead j a || swRead j b) := by
  simp only [swJoin, swRead_flip, swRead_meet]
  cases swRead j a <;> cases swRead j b <;> rfl
def swGate (w : List SWire) (g : Gate) : SWire :=
  let arg := fun i => w.getD i swZero
  match g.op, g.inputs with
  | .not, xs => swFlip (arg (xs.headD w.length))
  | .and, [] => swFlip swZero
  | .or, [] => swZero
  | .and, [i] | .or, [i] => arg i
  | .and, i :: j :: _ => swMeet (arg i) (arg j)
  | .or, i :: j :: _ => swJoin (arg i) (arg j)
  | _, _ => swZero
def swExec (gs : List Gate) (w : List SWire) : List SWire :=
  gs.foldl (fun w g => w ++ [swGate w g]) w
def isBin (g : Gate) : Bool := match g.op with | .not => false | _ => true
def reps (w : List SWire) : List Nat := w.map Prod.snd
def simple (w : List SWire) (z : Nat) : Prop := z = 0 ∨ z ∈ reps w
def priced (w : List SWire) (paid : Bool) (z : Nat) : Prop :=
  simple w z ∨ (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ z = bin d a b)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_eq_cases (d a b : Nat) (hd : d < 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    bin d a b = 0 ∨ bin d a b = a ∨ bin d a b = b := by
  rcases h with rfl | rfl | rfl <;> interval_cases d <;> simp [bin]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma opIdx_lt (s t : Bool) : opIdx s t < 4 := by cases s <;> cases t <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma get_simple (w : List SWire) (i : Nat) : simple w (w.getD i swZero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a, List.mem_of_getElem? eq, rfl⟩)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma made_priced (w : List SWire) (d : Nat) (a b : SWire) (hd : d < 4)
    (pa : simple w a.2) (pb : simple w b.2) : priced w true (bin d a.2 b.2) := by
  by_cases h : a.2 = 0 ∨ b.2 = 0 ∨ a.2 = b.2
  · rcases bin_eq_cases d a.2 b.2 hd h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨rfl, d, hd, a.2, pa.resolve_left h.1, b.2, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_priced (w : List SWire) (g : Gate) : priced w (isBin g) (swGate w g).2 := by
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | not => exact Or.inl (get_simple w _)
  | _ => exact Or.inl (Or.inl rfl)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_lt (w : List SWire) (hw : ∀ u ∈ w, u.2 < 2^256 ∧ u.2.testBit 0 = false) (g : Gate) :
    (swGate w g).2 < 2^256 ∧ (swGate w g).2.testBit 0 = false := by
  have hz : (0 : Nat) < 2^256 ∧ (0 : Nat).testBit 0 = false := ⟨by decide, by decide⟩
  have hg (i : Nat) : (w.getD i swZero).2 < 2^256 ∧ (w.getD i swZero).2.testBit 0 = false := by
    simp only [List.getD_eq_getElem?_getD]
    cases eq : w[i]? with
    | none => exact hz
    | some a => exact hw a (List.mem_of_getElem? eq)
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | not => exact hg (xs.headD w.length)
  | _ => exact hz
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swExec_lt (gs : List Gate) (w : List SWire)
    (hw : ∀ u ∈ w, u.2 < 2^256 ∧ u.2.testBit 0 = false) :
    ∀ u ∈ swExec gs w, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact swGate_lt w hw g
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_get (j : Nat) (w : List SWire) (i : Nat) :
    (w.map (swRead j)).getD i false = swRead j (w.getD i swZero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [swRead_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_read (w : List SWire) (g : Gate)
    (legal : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (j : Nat) :
    swRead j (swGate w g) = g.op.eval (g.inputs.map fun i => (w.map (swRead j)).getD i false) := by
  simp_rw [swRead_get]
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hlen⟩ := legal
  rcases hop with rfl | rfl | rfl <;>
    rcases xs with _ | ⟨i, _ | ⟨k, _ | ⟨h, rest⟩⟩⟩ <;>
    simp_all [swGate, GateOp.eval, swRead_flip, swRead_meet, swRead_join, swRead_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swExec_read (j : Nat) (gs : List Gate) (w : List SWire)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (swExec gs w).map (swRead j) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (swRead j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (swExec gs (w ++ [swGate w g])).map (swRead j) = _
    rw [ih _ (fun v hv => legal v (List.mem_cons_of_mem _ hv))]
    simp [swGate_read w g (legal g List.mem_cons_self) j]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma pull_live {T k S w z p} (h : Live T k S) (op : priced w p z)
    (sub : ∀ a ∈ S, a ∈ reps w ++ [z]) :
    ∃ l V, l ≤ k + p.toNat ∧ Live T l V ∧ ∀ a ∈ V, a ∈ reps w := by
  by_cases needed : z ∈ S
  · by_cases avail : z ∈ reps w
    · refine ⟨k, S, by omega, h, fun a ha => ?_⟩
      rcases (by simpa using sub a ha : a ∈ reps w ∨ a = z) with old | rfl
      · exact old
      · exact avail
    · rcases op with easy | ⟨rfl, d, hd, a, ha, b, hb, na, nb, ab, rfl⟩
      · rcases easy with rfl | hm
        · exact (live_nonzero h 0 needed rfl).elim
        · exact (avail hm).elim
      · let U := S.erase (bin d a b)
        have tail : Live T k (insert (bin d a b) U) := by
          simpa [U, Finset.insert_erase needed] using h
        have old (x : Nat) (hx : x ∈ U) : x ∈ reps w := by
          obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
          exact (by simpa using sub x mem : x ∈ reps w ∨ x = bin d a b).resolve_right ne
        have fresh : bin d a b ∉ insert a (insert b U) := by
          intro eq
          rcases Finset.mem_insert.mp eq with e | h'
          · exact avail (e.symm ▸ ha)
          rcases Finset.mem_insert.mp h' with e | u
          · exact avail (e.symm ▸ hb)
          · exact avail (old _ u)
        exact ⟨k + 1, insert a (insert b U), by simp,
          ⟨U, a, b, d, hd, rfl, na, nb, ab, fresh, tail⟩, by simpa using And.intro ha (And.intro hb old)⟩
  · exact ⟨k, S, by omega, h, fun a ha => (by simpa [show a ≠ z from fun e => needed (e ▸ ha)] using sub a ha)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma extract_live {T} (hT : T ≠ 0) (gs : List Gate) (w : List SWire)
    (found : T ∈ reps (swExec gs w)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, by simp, ⟨rfl, hT⟩, by simpa [swExec] using found⟩
  | cons g gs ih =>
    obtain ⟨k, S, lim, h, sub⟩ := ih (w ++ [swGate w g]) found
    have sub' : ∀ a ∈ S, a ∈ reps w ++ [(swGate w g).2] := by simpa [reps] using sub
    obtain ⟨l, V, cost, hl, raw⟩ := pull_live h (swGate_priced w g) sub'
    refine ⟨l, V, ?_, hl, raw⟩
    rw [List.countP_cons]
    cases e : isBin g <;> simp [e] at cost ⊢ <;> omega
def invW (a : Wire) : Wire := fun r => !(a r)
def comb2 (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb4 (d : Nat) (a b : Wire) : Wire :=
  match d with
  | 0 => comb2 false a b
  | 1 => comb2 true a b
  | 2 => comb2 false a (invW b)
  | _ => comb2 false (invW a) b
def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def wcost (a : Wire) : Nat := by classical exact if Constant a then 1 else 0
noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum
def Avail (pool : List Wire) (v : Wire) : Prop := v ∈ pool ∨ Constant v ∨ invW v ∈ pool
def Supply (pool xs : List Wire) : Prop := ∀ a ∈ xs, Avail pool a
def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ c = comb2 op a b :: bank
def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α := if save then x :: xs else xs
def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire) (rest : List Wire),
      op < 4 ∧ (a :: b :: rest).Perm zs ∧ Run goal s (comb4 op a b :: kept ka a (kept kb b rest))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma invW_inv (a : Wire) : invW (invW a) = a := by funext r; simp [invW]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma invW_const {a : Wire} (h : Constant a) : Constant (invW a) := by
  obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wcost_inv (a : Wire) : wcost (invW a) = wcost a := by
  have h : Constant (invW a) ↔ Constant a := ⟨fun hc => invW_inv a ▸ invW_const hc, invW_const⟩
  by_cases hc : Constant a
  · simp [wcost, hc, h.mpr hc]
  · simp [wcost, hc, mt h.mp hc]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_inv {bank : List Wire} {a : Wire} (h : Avail bank a) : Avail bank (invW a) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (by rwa [invW_inv]))
  · exact Or.inr (Or.inl (invW_const h))
  · exact Or.inl h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) : Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb2 op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using hb
  · simpa [comb2] using hb
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using ha
  · simpa [comb2] using ha
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb2 op a b) := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; cases op <;> exact ⟨_, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma extend_comb (roots : List Wire) {p bank a b} (d : Nat) (hd : d < 4)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb4 d a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧ q + wcost a + wcost b ≤ p + 1 + wcost (comb4 d a b) := by
  have hprep : ∃ op x y, comb4 d a b = comb2 op x y ∧ Avail bank x ∧ Avail bank y ∧
      wcost x = wcost a ∧ wcost y = wcost b := by
    interval_cases d
    · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨false, a, invW b, rfl, ha, avail_inv hb, rfl, wcost_inv b⟩
    · exact ⟨false, invW a, b, rfl, avail_inv ha, hb, wcost_inv a, rfl⟩
  obtain ⟨op, x, y, eq, hx, hy, cx, cy⟩ := hprep
  rw [eq, ← cx, ← cy]
  classical
  by_cases c : Constant x ∨ Constant y
  · refine ⟨p, bank, hp, from_const op c hx hy, fun _ h => h, ?_⟩
    by_cases hcx : Constant x <;> by_cases hcy : Constant y
    · simp [wcost, hcx, hcy, both_const op hcx hcy]
    · simp [wcost, hcx, hcy]
    · simp [wcost, hcx, hcy]
    · exact (c.elim hcx hcy).elim
  · have hcx : ¬Constant x := fun h => c (Or.inl h)
    have hcy : ¬Constant y := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, hcx, hcy]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) : wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma contraction {goal : Wire} (nc : ¬Constant goal) {s ws} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have := (h.map wcost).sum_eq
      simpa [wmass] using this.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp hsa hsb
    have ht : Supply T (comb4 op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc; apply hs; apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using this.symm
    have hcons : wmass (comb4 op a b :: kept ka a (kept kb b rest)) =
        wcost (comb4 op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩
def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have htail := ih tail
    have hk : ∀ (k : Bool) (x : Wire) (l : List Wire),
        (kept k x l).map (restrictW f) = kept k (restrictW f x) (l.map (restrictW f)) := by
      intro k x l; cases k <;> rfl
    have hc : restrictW f (comb4 op a b) = comb4 op (restrictW f a) (restrictW f b) := by
      funext r; rcases op with _ | _ | _ | op <;> rfl
    simp only [List.map_cons, hk, hc] at htail
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f), hd,
      by simpa using perm.map (restrictW f), htail⟩
def obs (a : Nat) : Wire := fun r => a.testBit r.val
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_bin (d a b : Nat) : obs (bin d a b) = comb4 d (obs a) (obs b) := by
  funext r
  simp only [obs, testBit_bin, comb4, comb2, invW]
  rcases d with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma kept_nodup {α : Type} (c : Bool) (x : α) (l : List α) (hl : l.Nodup) (hx : x ∉ l) :
    (kept c x l).Nodup := by
  cases c <;> simp [kept, hl, hx]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_to_run {T k S} (h : Live T k S) (v : List Nat) (nd : v.Nodup) (eqv : v.toFinset = S) :
    Run (obs T) k (v.map obs) := by
  classical
  induction k generalizing S v with
  | zero =>
    obtain ⟨rfl, _⟩ := h
    have hp : [T].Perm v := List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact hp.map obs
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, fresh, tail⟩ := h
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tl := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm : mid.Nodup := kept_nodup kb b rest hr br
    have am : a ∉ mid := by cases hkb : kb <;> simp [mid, kept, hkb, hab, ar]
    have ntl : tl.Nodup := kept_nodup ka a mid bm am
    have htl : tl.toFinset = U := by
      have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kf, kf, er]
      ext j
      by_cases ha' : a ∈ U <;> by_cases hb' : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;>
        simp_all [ka, kb]
    have hf : bin d a b ∉ tl := fun hm =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htl ▸ List.mem_toFinset.mpr hm)))
    have prog := ih tail (bin d a b :: tl) (List.nodup_cons.mpr ⟨hf, ntl⟩) (by simp [htl])
    have hk : ∀ (c : Bool) (x : Nat) (l : List Nat), (kept c x l).map obs = kept c (obs x) (l.map obs) := by
      intro c x l; cases c <;> rfl
    change Run (obs T) k ((bin d a b :: kept ka a (kept kb b rest)).map obs) at prog
    rw [List.map_cons, hk, hk, obs_bin] at prog
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) nd
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all
    exact ⟨d, ka, kb, obs a, obs b, rest.map obs, hd, by simpa using perm.map obs, prog⟩
def normPack (f : Wire) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).toNat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_normPack (f : Wire) (r : Nat) :
    (normPack f).testBit r = if h : r < 256 then (f ⟨r, h⟩ != f 0) else false := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).getLsbD r = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : r < 256 <;> simp [h]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_eq_of_obs {a : Nat} (ha : a < 2^256) (h0 : a.testBit 0 = false) :
    normPack (obs a) = a := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256
  · simp [hr, obs, h0]
  · simp only [hr, dite_false]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))).symm
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_inv (f : Wire) : normPack (invW f) = normPack f := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true, invW]
    cases f ⟨r, hr⟩ <;> cases f 0 <;> rfl
  · simp [hr]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_const {f : Wire} (h : Constant f) : normPack f = 0 := by
  obtain ⟨b, rfl⟩ := h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256 <;> simp [hr]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_comb2 (op : Bool) (a b : Wire) :
    ∃ d < 4, normPack (comb2 op a b) = bin d (normPack a) (normPack b) := by
  refine ⟨opIdx (if op then !(a 0) else a 0) (if op then !(b 0) else b 0), opIdx_lt _ _, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_bin, testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true]
    cases op <;> cases ha0 : a 0 <;> cases hb0 : b 0 <;>
      cases har : a ⟨r, hr⟩ <;> cases hbr : b ⟨r, hr⟩ <;>
      simp [comb2, opIdx, ha0, hb0, har, hbr]
  · simp only [hr, dite_false]
    rcases opIdx _ _ with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_normPack {bank : List Wire} {v : Wire} (h : Avail bank v) :
    normPack v = 0 ∨ normPack v ∈ bank.map normPack := by
  rcases h with hm | hc | hi
  · exact Or.inr (List.mem_map_of_mem hm)
  · exact Or.inl (normPack_const hc)
  · exact Or.inr (by rw [← normPack_inv v]; exact List.mem_map_of_mem hi)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma reach_to_live_sub {roots : List Wire} {p bank} (h : Reach roots p bank)
    {T k S} (run : Live T k S) (sub : ∀ a ∈ S, a ∈ bank.map normPack) :
    ∃ l V, l ≤ p + k ∧ Live T l V ∧ ∀ a ∈ V, a ∈ roots.map normPack := by
  induction p generalizing bank k S with
  | zero =>
    rcases h with rfl
    exact ⟨k, S, by omega, run, sub⟩
  | succ p ih =>
    obtain ⟨op, prev, a, b, hr, ha, hb, rfl⟩ := h
    obtain ⟨d, hd, eq⟩ := normPack_comb2 op a b
    let w := prev.map (fun f => (false, normPack f))
    have hreps : reps w = prev.map normPack := by simp [w, reps, List.map_map, Function.comp_def]
    have hp : priced w true (normPack (comb2 op a b)) := by
      rw [eq]
      exact made_priced w d (false, normPack a) (false, normPack b) hd
        (by simpa [simple, hreps] using avail_normPack ha)
        (by simpa [simple, hreps] using avail_normPack hb)
    have hsub' : ∀ x ∈ S, x ∈ reps w ++ [normPack (comb2 op a b)] := by
      intro x hx
      rcases List.mem_cons.mp (sub x hx) with rfl | hm
      · simp
      · simp [hreps, hm]
    obtain ⟨k', S', hk', run', sub'⟩ := pull_live run hp hsub'
    obtain ⟨l, V, hl, run'', sub''⟩ := ih hr run' (by simpa [hreps] using sub')
    simp only [Bool.toNat_true] at hk'
    exact ⟨l, V, by omega, run'', sub''⟩
def Lower (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs T) → L ≤ p
def Impossible (T : Nat) (cap : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ cap, ¬Live T k S
def Essential (T : Nat) (roots : List Nat) (a : Nat) : Prop :=
  ∃ r s : Row, T.testBit r.val ≠ T.testBit s.val ∧ ∀ v ∈ roots, v ≠ a → v.testBit r.val = v.testBit s.val
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma raw_required {T k S} (h : Live T k S) (roots : List Nat) (a : Nat)
    (sub : ∀ v ∈ S, v ∈ roots) (he : Essential T roots a) : a ∈ S := by
  obtain ⟨r, s, hd, hiso⟩ := he
  obtain ⟨v, hv, hvd⟩ := live_sep h hd
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact (hvd (hiso v (sub v hv) veq)).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_of_impossible {roots : List Nat} {T L : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
    (ess : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible T L roots.toFinset) : Lower roots T (L + 1) := by
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hnz : normPack (obs T) ≠ 0 := by rwa [hnormT]
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left hnz
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id roots]
    apply List.map_congr_left
    intro a ha'
    exact normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have heq : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    exact ⟨fun ha' => raw_required run roots a sub (ess a ha'), sub a⟩
  by_contra! small
  exact noRun k (by omega) (heq.symm ▸ run)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_not_const {T : Nat} (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false) :
    ¬Constant (obs T) := by
  intro hc
  have h := normPack_const hc
  rw [normPack_eq_of_obs hTlt hTb0] at h
  exact hT0 h
def Slice (raw : List Nat) (T d : Nat) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Nat),
    (∀ r : Row, d.testBit (f r).val = true) ∧
    (∀ a ∈ raw, Avail (roots.map obs) (restrictW f (obs a))) ∧
    ¬Constant (restrictW f (obs T)) ∧
    ∀ p bank, Reach (roots.map obs) p bank → Avail bank (restrictW f (obs T)) → L ≤ p
def isConstM (d a : Nat) : Bool := (a &&& d == 0) || (a &&& d == d)
def availM (d : Nat) (pm : List Nat) (a : Nat) : Bool :=
  let m := a &&& d
  m == 0 || m == d || pm.contains m || pm.contains (d ^^^ m)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_eq_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (b &&& d)) : restrictW f (obs a) = restrictW f (obs b) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_zero_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = 0) : restrictW f (obs a) = fun _ => false := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_one_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = d) : restrictW f (obs a) = fun _ => true := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_comp_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (d ^^^ (b &&& d))) : restrictW f (obs a) = invW (restrictW f (obs b)) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simp only [Nat.testBit_and, Nat.testBit_xor, dom r, Bool.and_true] at h
  simp only [restrictW, obs, invW, h]
  cases b.testBit (f r).val <;> rfl
def poolSupply (f : Row → Row) (bank : List Wire) (pool : List Nat) : Prop :=
  ∀ a ∈ pool, Avail bank (restrictW f (obs a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma availM_sound {f : Row → Row} {d a : Nat} {bank : List Wire} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hs : poolSupply f bank pool)
    (ok : availM d (pool.map (· &&& d)) a = true) :
    Avail bank (restrictW f (obs a)) := by
  simp only [availM, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at ok
  rcases ok with ((h0 | h1) | ⟨v, hv, he⟩) | ⟨v, hv, he⟩
  · exact Or.inr (Or.inl ⟨false, masked_zero_obs dom h0⟩)
  · exact Or.inr (Or.inl ⟨true, masked_one_obs dom h1⟩)
  · exact (masked_eq_obs dom he.symm) ▸ hs v hv
  · have hinv := avail_inv (hs v hv)
    have hcomp : restrictW f (obs a) = invW (restrictW f (obs v)) := by
      have hx : (a &&& d) = d ^^^ (v &&& d) := by
        have := congrArg (d ^^^ ·) he
        simpa [Nat.xor_assoc, Nat.xor_comm, Nat.xor_self] using this.symm
      exact masked_comp_obs dom hx
    exact hcomp ▸ hinv
abbrev Choice := Nat × Nat × Nat
def choiceVal (c : Choice) : Nat := bin c.1 c.2.1 c.2.2
def choiceOK (d : Nat) (pm : List Nat) (c : Choice) : Bool :=
  decide (c.1 < 4) && availM d pm c.2.1 && availM d pm c.2.2
def makePool (d : Nat) (pool : List Nat) : List Choice → Option (List Nat)
  | [] => some pool
  | c :: cs => if choiceOK d (pool.map (· &&& d)) c then makePool d (choiceVal c :: pool) cs else none
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma pay_choice {f : Row → Row} {d : Nat} {roots bank q} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (c : Choice) (valid : choiceOK d (pool.map (· &&& d)) c = true) :
    ∃ next, Reach roots (q + 1) next ∧ poolSupply f next (choiceVal c :: pool) := by
  simp only [choiceOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  have ha := availM_sound dom hs valid.1.2
  have hb := availM_sound dom hs valid.2
  have hprep : ∃ op x y, comb4 c.1 (restrictW f (obs c.2.1)) (restrictW f (obs c.2.2)) = comb2 op x y ∧
      Avail bank x ∧ Avail bank y := by
    have hd := valid.1.1
    interval_cases c.1
    · exact ⟨false, _, _, rfl, ha, hb⟩
    · exact ⟨true, _, _, rfl, ha, hb⟩
    · exact ⟨false, _, _, rfl, ha, avail_inv hb⟩
    · exact ⟨false, _, _, rfl, avail_inv ha, hb⟩
  obtain ⟨op, x, y, eq, hx, hy⟩ := hprep
  refine ⟨comb2 op x y :: bank, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, fun v hv => ?_⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · have hcv : restrictW f (obs (choiceVal c)) = comb2 op x y := by
      rw [← eq]; funext r; simp only [choiceVal, restrictW, obs, testBit_bin, comb4, comb2, invW]
      rcases c.1 with _ | _ | _ | d' <;> rfl
    exact hcv ▸ Or.inl (by simp)
  · exact avail_cons _ (hs v hv)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma makePool_sound {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    {roots bank q pool} (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (cs : List Choice) {res} (ok : makePool d pool cs = some res) :
    ∃ next, Reach roots (q + cs.length) next ∧ poolSupply f next res := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨bank, hp, hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next, hr, sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out, hr', sh'⟩ := ih hr sh ok
      exact ⟨out, by simpa [Nat.add_assoc, Nat.add_comm 1] using hr', sh'⟩
    next => contradiction
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_constM {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (ws : List Nat) : ws.countP (isConstM d) ≤ wmass ((ws.map obs).map (restrictW f)) := by
  classical
  induction ws with
  | nil => simp [wmass]
  | cons a ws ih =>
    simp only [List.countP_cons, List.map_cons, wmass, List.sum_cons] at ih ⊢
    cases h : isConstM d a
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih.trans (Nat.le_add_left _ _)
    · have hc : Constant (restrictW f (obs a)) := by
        simp only [isConstM, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h0 | h1
        · exact ⟨false, masked_zero_obs dom h0⟩
        · exact ⟨true, masked_one_obs dom h1⟩
      simp only [ite_true, wcost, hc]
      omega
structure BoundPool where
  dom : Nat
  lb : Nat
  paid : Nat
  wires : List Nat
  pm : List Nat
def ValidPool (_raw : List Nat) (T : Nat) (c : BoundPool) : Prop :=
  c.pm = c.wires.map (· &&& c.dom) ∧
  ∃ (f : Row → Row) (roots : List Nat) (bank : List Wire),
    (∀ r : Row, c.dom.testBit (f r).val = true) ∧ ¬Constant (restrictW f (obs T)) ∧
    (∀ q ws, Reach (roots.map obs) q ws → Avail ws (restrictW f (obs T)) → c.lb ≤ q) ∧
    Reach (roots.map obs) c.paid bank ∧ poolSupply f bank c.wires
def materialize (raw : List Nat) (cs : List Choice) (d lb : Nat) : Option BoundPool :=
  (makePool d raw cs).map fun pool => ⟨d, lb, cs.length, pool, pool.map (· &&& d)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma materialize_sound {raw T d L cs c} (sl : Slice raw T d L)
    (h : materialize raw cs d L = some c) : ValidPool raw T c := by
  unfold materialize at h
  cases he : makePool d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst c
    obtain ⟨f, roots, dom, base, nc, lo⟩ := sl
    obtain ⟨bank, hr, hs⟩ := makePool_sound dom (show Reach (roots.map obs) 0 (roots.map obs) from rfl) base cs he
    exact ⟨rfl, f, roots, bank, dom, nc, lo, by simpa using hr, hs⟩
def scalarPoolCut (c : BoundPool) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let z := choiceVal op
  let extra := !(availM c.dom c.pm z)
  decide (k + c.paid + extra.toNat < c.lb + (z :: rest).countP (isConstM c.dom)) &&
    rest.all (availM c.dom c.pm) && (!extra || choiceOK c.dom c.pm op)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma scalarPoolCut_sound {raw T c} (valid : ValidPool raw T c) {k rest op}
    (nd : (choiceVal op :: rest).Nodup) (cut : scalarPoolCut c k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  obtain ⟨hpm, f, roots, bank, dom, nc, lo, hp, hs⟩ := valid
  simp only [scalarPoolCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at cut
  intro t ht run
  have finish (n : Nat) (out : List Wire) (hr : Reach (roots.map obs) n out)
      (hsup : poolSupply f out (choiceVal op :: rest))
      (hle : n = c.paid + (!(availM c.dom c.pm (choiceVal op))).toNat) : False := by
    have hcov : Supply out (((choiceVal op :: rest).map obs).map (restrictW f)) := by
      intro v hv
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact hsup a ha
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction nc (restrict_run f (live_to_run run (choiceVal op :: rest) nd rfl)) (roots.map obs) hr hcov
    have hlo := lo q next hq hav
    have hcm := count_constM dom (choiceVal op :: rest)
    have hineq := cut.1.1
    omega
  cases hav : availM c.dom c.pm (choiceVal op) with
  | true =>
    apply finish c.paid bank hp _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact availM_sound dom hs (hpm ▸ hav)
    · exact availM_sound dom hs (hpm ▸ cut.1.2 a ha)
  | false =>
    have hok : choiceOK c.dom (c.wires.map (· &&& c.dom)) op = true := by
      have h2 := cut.2
      simp only [hav, Bool.not_false, Bool.not_true, Bool.false_eq_true, false_or] at h2
      exact hpm ▸ h2
    obtain ⟨out, hr, hc⟩ := pay_choice dom hp hs op hok
    apply finish (c.paid + 1) out hr _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc (choiceVal op) (by simp)
    · have hpt : poolSupply f out c.wires := fun v hv => hc v (List.mem_cons_of_mem _ hv)
      exact availM_sound dom hpt (hpm ▸ cut.1.2 a ha)
def fixRow (z o : Nat) (r : Row) : Row :=
  ⟨((r.val &&& (255 ^^^ z)) ||| o) % 256, Nat.mod_lt _ (by decide)⟩
def renameW (f : Row → Row) (a : Nat) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).toNat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_renameW (f : Row → Row) (a : Nat) (r : Row) :
    (renameW f a).testBit r.val = a.testBit (f r).val := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).getLsbD r.val = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_lt (f : Row → Row) (a : Nat) : renameW f a < 2^256 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).isLt
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_renameW (f : Row → Row) (a : Nat) : obs (renameW f a) = restrictW f (obs a) := by
  funext r; exact testBit_renameW f a r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_bin (f : Row → Row) (d a b : Nat) :
    renameW f (bin d a b) = bin d (renameW f a) (renameW f b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 256
  · rw [testBit_renameW f _ ⟨r, hr⟩, testBit_bin, testBit_bin, testBit_renameW f _ ⟨r, hr⟩, testBit_renameW f _ ⟨r, hr⟩]
  · have hlt (x : Nat) : (renameW f x).testBit r = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f x) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hlt, testBit_bin, hlt, hlt]
    rcases d with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_zero (f : Row → Row) : renameW f 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · simpa using testBit_renameW f 0 ⟨r, hr⟩
  · rw [Nat.zero_testBit]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f 0) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 ≤ r)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_inj (f : Row → Row) (onto : Function.Surjective f) {a b : Nat}
    (ha : a < 2^256) (hb : b < 2^256) (eq : renameW f a = renameW f b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · obtain ⟨q, hq⟩ := onto ⟨r, hr⟩
    have h := congrArg (fun x => x.testBit q.val) eq
    rw [testBit_renameW, testBit_renameW, hq] at h
    exact h
  · have hge : 256 ≤ r := by omega
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hge)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_renameW {T k S} (h : Live T k S) (hS : ∀ a ∈ S, a < 2^256) (f : Row → Row)
    (onto : Function.Surjective f) : Live (renameW f T) k (S.image (renameW f)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hT⟩ := h
    have hTlt : T < 2^256 := hS T (by simp)
    refine ⟨by simp, fun hz => hT (renameW_inj f onto hTlt (by decide) (hz.trans (renameW_zero f).symm))⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, fresh, tail⟩ := h
    have halt : a < 2^256 := hS a (by simp)
    have hblt : b < 2^256 := hS b (by simp)
    have hUlt : ∀ x ∈ U, x < 2^256 := fun x hx => hS x (by simp [hx])
    have hzlt : bin d a b < 2^256 := bin_lt d a b halt hblt
    have htail_lt : ∀ x ∈ insert (bin d a b) U, x < 2^256 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exact hzlt; exact hUlt x hx
    have nr := ih tail htail_lt
    simp only [Finset.image_insert, renameW_bin] at nr ⊢
    refine ⟨U.image (renameW f), renameW f a, renameW f b, d, hd, rfl,
      fun hz => ha (renameW_inj f onto halt (by decide) (hz.trans (renameW_zero f).symm)),
      fun hz => hb (renameW_inj f onto hblt (by decide) (hz.trans (renameW_zero f).symm)),
      fun heq => hab (renameW_inj f onto halt hblt heq), ?_, nr⟩
    intro hm
    rw [← renameW_bin] at hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt halt heq]; simp)
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt hblt heq]; simp)
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
    exact fresh (by rw [renameW_inj f onto hzlt (hUlt x hx) heq.symm]; simp [hx])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_append (a b : List Wire) : wmass (a ++ b) = wmass a + wmass b := by simp [wmass]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_consts (xs : List Wire) (hc : ∀ x ∈ xs, Constant x) : wmass xs = xs.length := by
  classical
  induction xs with
  | nil => simp [wmass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [wmass, List.map_cons, List.sum_cons, List.length_cons, wcost, ha, ite_true]
    have := ih (fun x hx => hc x (by simp [hx]))
    simp only [wmass] at this
    omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_slice {roots other : List Nat} {T G : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
    (hG0 : G ≠ 0) (hGlt : G < 2^256) (hGb0 : G.testBit 0 = false)
    (f : Row → Row) (eq : renameW f T = G)
    (covered : ∀ a ∈ roots, Avail (other.map obs) (restrictW f (obs a)))
    (singles : Finset Nat) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (restrictW f (obs a)))
    (L : Nat) (prior : Lower other G L) : Lower roots T (L + singles.card) := by
  classical
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left (by rwa [hnormT])
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id roots]
    exact List.map_congr_left fun a ha' => normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have subS : singles ⊆ S := fun a hs => raw_required run roots a sub (necessary a hs)
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb he => ?_⟩
    subst b; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset = S := by ext a; simp [front, Finset.union_sdiff_of_subset subS]
  have gc : restrictW f (obs T) = obs G := (obs_renameW f T).symm.trans (congrArg obs eq)
  have hsup : Supply (other.map obs) ((front.map obs).map (restrictW f)) := by
    intro v hv
    obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
    exact covered a (sub a (fe ▸ List.mem_toFinset.mpr ha'))
  obtain ⟨q, next, hq, hav, hbound⟩ :=
    contraction (gc ▸ obs_not_const hG0 hGlt hGb0) (restrict_run f (live_to_run run front nd fe))
      (other.map obs) (show Reach (other.map obs) 0 (other.map obs) from rfl) hsup
  have hlo := prior q next hq (gc ▸ hav)
  have hmass : singles.card ≤ wmass ((front.map obs).map (restrictW f)) := by
    simp only [front, List.map_append, wmass_append]
    let xs := (singles.toList.map obs).map (restrictW f)
    have hc : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
      exact constant a (Finset.mem_toList.mp ha')
    have hlen := wmass_consts xs hc
    simp only [xs, List.length_map, Finset.length_toList] at hlen
    change singles.card ≤ wmass xs + _
    rw [← hlen]
    exact Nat.le_add_right _ _
  have := hbound
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_count {roots : List Nat} {T : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
    (singles : Finset Nat) (ess : ∀ a ∈ singles, Essential T roots a) :
    Lower roots T (singles.card - 1) := by
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left (by rwa [hnormT])
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id roots]
    exact List.map_congr_left fun a ha' => normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have hsub : singles ⊆ S := fun a ha' => raw_required run roots a sub (ess a ha')
  have hle := (Finset.card_le_card hsub).trans (live_size run)
  omega
def VAR (i : Nat) : Nat :=
  match i with
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | _ => 0
def ALL256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def swapRow (i j : Nat) (r : Row) : Row :=
  let bi := r.val.testBit i
  let bj := r.val.testBit j
  if bi == bj then r
  else ⟨(r.val ^^^ (1 <<< i) ^^^ (1 <<< j)) % 256, Nat.mod_lt _ (by decide)⟩
def swapWord (i j : Nat) (w : Nat) : Nat :=
  let a := VAR i
  let b := VAR j
  let m10 := a ^^^ (a &&& b)
  let m01 := b ^^^ (a &&& b)
  let msame := ALL256 ^^^ (m10 ||| m01)
  let d := (1 <<< j) - (1 <<< i)
  (w &&& msame) ||| ((w &&& m10) <<< d) ||| ((w &&& m01) >>> d)
def permRow (swaps : List (Nat × Nat)) (r : Row) : Row :=
  swaps.foldl (fun x p => swapRow p.1 p.2 x) r
def permWord (swaps : List (Nat × Nat)) (w : Nat) : Nat :=
  swaps.foldr (fun p x => swapWord p.1 p.2 x) w
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapRow_invol (i j : Nat) (hi : i < 8) (hj : j < 8) (r : Row) :
    swapRow i j (swapRow i j r) = r := by
  revert r
  interval_cases i <;> interval_cases j <;> decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_testBit (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) (hw : w < 2^256) (r : Row) :
    (swapWord i j w).testBit r.val = w.testBit (swapRow i j r).val := by
  have hi : i < 8 := by omega
  have hspec : ∀ r : Row,
      let a := VAR i; let b := VAR j
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL256 ^^^ (m10 ||| m01)
      let d := (1 <<< j) - (1 <<< i)
      (msame.testBit r.val = true → (swapRow i j r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i j r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i j r).val = r.val + d)) := by
    revert r; interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have hr := hspec r
  simp only [swapWord, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm]
  cases hms : (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))).testBit r.val with
  | true =>
    obtain ⟨heq, h10, h01⟩ := hr.1 hms
    rw [heq]
    by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
    · simp [hd, h10 hd, h01]
    · simp [hd, h01]
  | false =>
    rcases hr.2 hms with ⟨hd, h10, heq, h01⟩ | ⟨h10, h01, heq⟩
    · simp [hd, h10, heq, h01]
    · by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
      · simp [hd, h10 hd, h01, heq]
      · simp [hd, h01, heq]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_lt (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) : swapWord i j w < 2^256 := by
  have hi : i < 8 := by omega
  have h1 : (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  unfold swapWord
  have e1 : (w &&& (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j))))) < 2^256 :=
    Nat.lt_of_le_of_lt Nat.and_le_right h1
  have e2 : ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i))) < 2^256 := by
    have hle : (w &&& (VAR i ^^^ (VAR i &&& VAR j))) ≤ (VAR i ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR i ^^^ (VAR i &&& VAR j))) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftLeft_eq _ _
      _ ≤ (VAR i ^^^ (VAR i &&& VAR j)) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.mul_le_mul_right _ hle
      _ = ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) := (Nat.shiftLeft_eq _ _).symm
      _ < 2^256 := h2
  have e3 : ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i))) < 2^256 := by
    have hle : (w &&& (VAR j ^^^ (VAR i &&& VAR j))) ≤ (VAR j ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR j ^^^ (VAR i &&& VAR j))) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftRight_eq_div_pow _ _
      _ ≤ (VAR j ^^^ (VAR i &&& VAR j)) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.div_le_div_right hle
      _ = ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) := (Nat.shiftRight_eq_div_pow _ _).symm
      _ < 2^256 := h3
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow e1 e2) e3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_eq_renameW (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) (hw : w < 2^256) :
    swapWord i j w = renameW (swapRow i j) w := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · rw [swapWord_testBit i j hij hj w hw ⟨r, hr⟩, ← testBit_renameW (swapRow i j) w ⟨r, hr⟩]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (swapWord_lt i j hij hj w) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
def swapsValid (swaps : List (Nat × Nat)) : Bool :=
  swaps.all fun p => decide (p.1 < p.2) && decide (p.2 < 8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permWord_eq_renameW (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (w : Nat) (hw : w < 2^256) : permWord swaps w = renameW (permRow swaps) w := by
  induction swaps generalizing w with
  | nil =>
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · exact (testBit_renameW (permRow []) w ⟨r, hr⟩).symm
    · rw [show permWord [] w = w from rfl,
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ihw := ih hv.2 w hw
    have hlt : permWord ps w < 2^256 := ihw ▸ renameW_lt _ w
    change swapWord p.1 p.2 (permWord ps w) = renameW (permRow (p :: ps)) w
    rw [swapWord_eq_renameW p.1 p.2 hv.1.1 hv.1.2 _ hlt, ihw]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · rw [testBit_renameW _ _ ⟨r, hr⟩, testBit_renameW _ _ (swapRow p.1 p.2 ⟨r, hr⟩), testBit_renameW _ _ ⟨r, hr⟩]
      rfl
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permRow_surj (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) :
    Function.Surjective (permRow swaps) := by
  induction swaps with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro r
    obtain ⟨q, hq⟩ := ih hv.2 r
    refine ⟨swapRow p.1 p.2 q, ?_⟩
    change permRow ps (swapRow p.1 p.2 (swapRow p.1 p.2 q)) = r
    rw [swapRow_invol p.1 p.2 (by omega) hv.1.2, hq]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permRow_rev_cancel (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) (r : Row) :
    permRow swaps.reverse (permRow swaps r) = r := by
  induction swaps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
        swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
      simp [permRow, List.reverse_cons, List.foldl_append]
    rw [h1, ih hv.2, swapRow_invol p.1 p.2 (by omega) hv.1.2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma rotate_impossible {T n : Nat} {ws : List Nat} (hi : Impossible T n ws.toFinset)
    (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (hT : T < 2^256) (hfix : permWord swaps T = T)
    (hw : ∀ a ∈ ws, a < 2^256) :
    Impossible T n (ws.map (permWord swaps)).toFinset := by
  intro k hk run
  have hr : ∀ a ∈ (ws.map (permWord swaps)).toFinset, a < 2^256 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [permWord_eq_renameW swaps hv x (hw x hx)]
    exact renameW_lt _ x
  have hvr : swapsValid swaps.reverse = true := by
    simp only [swapsValid, List.all_reverse]; exact hv
  have hinv_row2 : ∀ r : Row, permRow swaps (permRow swaps.reverse r) = r := by
    intro r; simpa using permRow_rev_cancel swaps.reverse hvr r
  have hinv_word : ∀ x : Nat, x < 2^256 → renameW (permRow swaps.reverse) (permWord swaps x) = x := by
    intro x hx
    rw [permWord_eq_renameW swaps hv x hx]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hrr : r < 256
    · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
  have run' := live_renameW run hr (permRow swaps.reverse) (permRow_surj swaps.reverse hvr)
  have hT' : renameW (permRow swaps.reverse) T = T := by
    conv_lhs => rw [← hfix]
    exact hinv_word T hT
  have hS' : (ws.map (permWord swaps)).toFinset.image (renameW (permRow swaps.reverse)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hinv_word x (hw x hx)]
    · intro ha
      exact ⟨permWord swaps a, ⟨a, ha, rfl⟩, hinv_word a (hw a ha)⟩
  rw [hT', hS'] at run'
  exact hi k hk run'
abbrev Decor := Nat × Nat × Nat
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1, bin d x.2.1 y.2.1, bin d x.2.2 y.2.2)
def dsep (x : Decor) : Nat := x.2.1 ^^^ x.2.2
def projBits (rows : List Nat) (w : Nat) : Nat :=
  rows.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_projBits (rows : List Nat) (w i : Nat) :
    (projBits rows w).testBit i = match rows[i]? with | none => false | some r => w.testBit r := by
  induction rows generalizing i with
  | nil => simp [projBits]
  | cons r rs ih =>
    simp only [projBits, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Nat.not_le.mpr (by decide : 0 < 1)]
      cases w.testBit r <;> rfl
    | succ i =>
      simp only [List.getElem?_cons_succ, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      have h0 : (if w.testBit r then (1 : Nat) else 0).testBit (i + 1) = false := by
        cases w.testBit r
        · simp
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i + 1)))
      rw [h0, Bool.or_false]
      exact ih i
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma projBits_bin (rows : List Nat) (d a b : Nat) :
    projBits rows (bin d a b) = bin d (projBits rows a) (projBits rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_projBits, testBit_bin, testBit_projBits, testBit_projBits]
  cases rows[i]? with
  | none => rcases d with _ | _ | _ | d <;> rfl
  | some r => exact testBit_bin d a b r
def faithful (pos neg : List Nat) (x : Decor) : Prop :=
  x.2.1 = projBits pos x.1 ∧ x.2.2 = projBits neg x.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma faithful_bin {pos neg x y} (d : Nat) (hx : faithful pos neg x) (hy : faithful pos neg y) :
    faithful pos neg (dbin d x y) :=
  ⟨by rw [dbin, hx.1, hy.1, projBits_bin], by rw [dbin, hx.2, hy.2, projBits_bin]⟩
def goodPairs (T : Nat) (pos neg : List Nat) : Prop :=
  pos.length = neg.length ∧ ∀ i < pos.length,
    T.testBit (pos.getD i 0) = true ∧ T.testBit (neg.getD i 0) = false
def fullMask (n : Nat) : Nat := (1 <<< n) - 1
abbrev Cov := Nat × Nat × Nat
def addCov (z : Nat) (c : Cov) : Cov :=
  (z ||| c.1, (z ^^^ (z &&& c.1)) ||| (c.2.1 ^^^ (c.2.1 &&& z)),
   (z &&& c.2.1) ||| (c.2.2 ^^^ (c.2.2 &&& z)))
def coverage (v : List Decor) : Cov := v.foldr (fun a c => addCov (dsep a) c) (0, 0, 0)
def takeOne (c : Cov) (a : Nat) : Nat := c.1 ^^^ (c.1 &&& (c.2.1 &&& a))
def takeTwo (c : Cov) (a b : Nat) : Nat :=
  c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_one (c : Cov) (a : Nat) : takeOne (addCov a c) a = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeOne, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases c.1.testBit i <;> cases c.2.1.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_two (c : Cov) (a b : Nat) : takeTwo (addCov a (addCov b c)) a b = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeTwo, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
    cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma addCov_swap (c : Cov) (a b : Nat) : addCov a (addCov b c) = addCov b (addCov a c) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [addCov, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
  · apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      simp only [addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor] <;>
      cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
      cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_perm {l r : List Decor} (h : l.Perm r) : coverage l = coverage r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (dsep a)) ih
  | swap _ _ _ => exact addCov_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
def delOne (ws : List Decor) (a : Decor) (k : Bool) : List Decor := if k then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) : List Decor := delOne (delOne ws a ka) b kb
def restCov (c : Cov) (a b : Nat) (ka kb : Bool) : Nat :=
  if ka then (if kb then c.1 else takeOne c b) else if kb then takeOne c a else takeTwo c a b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_delOne {ws : List Decor} (a : Decor) (ha : a ∈ ws) (k : Bool) :
    (coverage (delOne ws a k)).1 = if k then (coverage ws).1 else takeOne (coverage ws) (dsep a) := by
  cases k
  · change (coverage (ws.erase a)).1 = _
    rw [cov_perm (List.perm_cons_erase ha)]
    exact (cov_one _ _).symm
  · rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_delTwo {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    (coverage (delTwo ws a b ka kb)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb := by
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
    have hp : ws.Perm (a :: b :: (ws.erase a).erase b) :=
      (List.perm_cons_erase ha).trans (List.Perm.cons _ (List.perm_cons_erase hbm))
    change (coverage ((ws.erase a).erase b)).1 = takeTwo (coverage ws) _ _
    rw [cov_perm hp]
    exact (cov_two _ _ _).symm
  · exact cov_delOne a ha false
  · exact cov_delOne b hb false
  · rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_testBit (ws : List Decor) (i : Nat) :
    (coverage ws).1.testBit i = true ↔ ∃ x ∈ ws, (dsep x).testBit i = true := by
  induction ws with
  | nil => simp [coverage]
  | cons a ws ih =>
    change (dsep a ||| (coverage ws).1).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_required {T k pos neg} {ws : List Decor}
    (gp : goodPairs T pos neg) (hf : ∀ x ∈ ws, faithful pos neg x)
    (h : Live T k (ws.map Prod.fst).toFinset) :
    ((coverage ws).1 &&& fullMask pos.length) = fullMask pos.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hfm : (fullMask pos.length).testBit i = decide (i < pos.length) := by
    simp [fullMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < pos.length
  · have ⟨hp, hn⟩ := gp.2 i hi
    have hsep : T.testBit (pos.getD i 0) ≠ T.testBit (neg.getD i 0) := by rw [hp, hn]; decide
    obtain ⟨v, hv, hvd⟩ := live_sep h hsep
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hfx := hf x hx
    have hpi : pos[i]? = some (pos.getD i 0) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hni : neg[i]? = some (neg.getD i 0) := by
      have hi' : i < neg.length := gp.1 ▸ hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hbit : (dsep x).testBit i = true := by
      simp only [dsep, Nat.testBit_xor, hfx.1, hfx.2, testBit_projBits, hpi, hni]
      have h12 : x.1.testBit (pos.getD i 0) ≠ x.1.testBit (neg.getD i 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        exact hvd
      cases h1 : x.1.testBit (pos.getD i 0) <;> cases h2 : x.1.testBit (neg.getD i 0)
      · exact absurd (h1.trans h2.symm) h12
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) h12
    have hc := (cov_testBit ws i).mpr ⟨x, hx, hbit⟩
    simp [hfm, hi, hc]
  · simp [hfm, hi]
def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs
def sortNats : List Nat → List Nat
  | [] => []
  | a :: bs => insertNat a (sortNats bs)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma insertNat_perm (a : Nat) (l : List Nat) : (insertNat a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : a ≤ b
    · simp [insertNat, h]
    · exact by simpa [insertNat, h] using (List.Perm.cons b ih).trans (.swap a b bs)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma sortNats_perm (l : List Nat) : (sortNats l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a bs ih => exact (insertNat_perm a (sortNats bs)).trans (.cons a ih)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma sortNats_toFinset (l : List Nat) : (sortNats l).toFinset = l.toFinset := by
  ext x; simpa only [List.mem_toFinset] using (sortNats_perm l).mem_iff
def childTwo (ws : List Nat) (a b d : Nat) (ka kb : Bool) : List Nat :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma erase_toFinset {l : List Nat} (nd : l.Nodup) (a : Nat) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [nd.mem_erase_iff]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma enum_step {T cap : Nat} {ws : List Nat} (nd : ws.Nodup) (out : T ∉ ws)
    (stepOK : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d < 4, ∀ ka kb : Bool,
      a ≠ b → bin d a b ≠ 0 → bin d a b ∉ ws → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible T cap ws.toFinset := by
  classical
  intro k hk h
  cases k with
  | zero =>
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  | succ k =>
    obtain ⟨U, a, b, d, hd, he, _, _, hab, hf, tail⟩ := h
    have am : a ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_self a _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have fresh : bin d a b ∉ ws := fun hm => hf (he ▸ List.mem_toFinset.mpr hm)
    have hnz : bin d a b ≠ 0 := live_nonzero tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b from rfl, erase_toFinset (nd.erase _) b, erase_toFinset nd a]
    have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
      cases c <;> simp [kept]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kf, kf, er, he]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (nd.erase _).erase _
    have ar : a ∉ rest := fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (nd.erase a).not_mem_erase
    have nk := kept_nodup kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have ndc : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr hm))),
        kept_nodup ka a _ nk ax⟩
    have eqc : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have hlen : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [← List.toFinset_card_of_nodup ndc, eqc]; omega
    exact stepOK a am b bm d hd ka kb hab hnz fresh hlen k (by omega) (eqc.symm ▸ tail)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k; exact List.erase_sublist; exact List.Sublist.refl _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) : (delTwo ws a b ka kb).Sublist ws :=
  (delOne_sub _ _ _).trans (delOne_sub _ _ _)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_len (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
  cases ka <;> cases kb <;> simp [delTwo, delOne, List.length_erase_of_mem ha, List.length_erase_of_mem hb, List.length_erase_of_mem hm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma unique_fst {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (eq : a.1 = b.1) : a = b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hn (eq ▸ List.mem_map_of_mem hb')).elim
    · exact (hn (eq.symm ▸ List.mem_map_of_mem ha')).elim
    · exact ih ht ha' hb'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_map_toFinset {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a.1 ≠ b.1) (d : Nat) (ka kb : Bool) :
    ((dbin d a b).1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  have wn : ws.Nodup := nd.of_map
  have dn : (delOne ws a ka).Nodup := wn.sublist (delOne_sub ws a ka)
  have m1 (l : List Decor) (hl : l.Nodup) (x y : Decor) (c : Bool) :
      y ∈ delOne l x c ↔ y ∈ l ∧ (y ≠ x ∨ c = true) := by
    cases c <;> simp [delOne, hl.mem_erase_iff, and_comm]
  have km (v : Nat) : v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
      v ∈ ws.map Prod.fst ∧ (v ≠ a.1 ∨ ka = true) ∧ (v ≠ b.1 ∨ kb = true) := by
    simp only [delTwo, List.mem_map, m1 _ wn, m1 _ dn]
    constructor
    · rintro ⟨w, ⟨⟨hw, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, h1.imp (fun h e => h (unique_fst nd hw ha e)) id,
        h2.imp (fun h e => h (unique_fst nd hw hb e)) id⟩
    · rintro ⟨⟨w, hw, rfl⟩, h1, h2⟩
      exact ⟨w, ⟨⟨hw, h1.imp (fun h e => h (congrArg Prod.fst e)) id⟩,
        h2.imp (fun h e => h (congrArg Prod.fst e)) id⟩, rfl⟩
  have av := List.mem_map_of_mem (f := Prod.fst) ha
  have bv := List.mem_map_of_mem (f := Prod.fst) hb
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (v : Nat) : v ∈ kept c x l ↔ (v = x ∧ c = true) ∨ v ∈ l := by
    cases c <;> simp [kept]
  ext v
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, km, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, dbin]
  by_cases va : v = a.1 <;> by_cases vb : v = b.1 <;> cases ka <;> cases kb <;> simp_all
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma childTwo_swap (v : List Nat) (nd : v.Nodup) (a b : Nat) (d : Nat) (hd : d < 4) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (y : Nat) : y ∈ kept c x l ↔ (y = x ∧ c = true) ∨ y ∈ l := by
    cases c <;> simp [kept]
  ext x
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, bin_comm_flip d hd a b]
  tauto
def varsOf (m : Nat) : List Nat :=
  (List.range 8).filterMap fun i => if m.testBit i then some (VAR i) else none
def subcube (z o : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    if (r &&& z == 0) && (r &&& o == o) then acc ||| (1 <<< r) else acc) 0
def fixWord (z o w : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    let fr := ((r &&& (255 ^^^ z)) ||| o) % 256
    if w.testBit fr then acc ||| (1 <<< r) else acc) 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_foldr_bits (p : Nat → Bool) (l : List Nat) (r : Nat) :
    (l.foldr (fun i acc => if p i then acc ||| (1 <<< i) else acc) 0).testBit r =
      (decide (r ∈ l) && p r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hra : r = a
      · subst hra; simp [hpa]
      · have h1 : (decide (a ≤ r) && (1 : Nat).testBit (r - a)) = false := by
          by_cases hle : a ≤ r
          · have hpos : r - a ≠ 0 := by omega
            simp only [hle, decide_true, Bool.true_and]
            exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r - a)))
          · simp [hle]
        simp [h1, hra]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases hra : r = a
      · subst hra; simp [hpf]
      · simp [hra]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fixWord_eq_renameW (z o w : Nat) : fixWord z o w = renameW (fixRow z o) w := by
  apply Nat.eq_of_testBit_eq; intro r
  unfold fixWord
  rw [testBit_foldr_bits]
  by_cases hr : r < 256
  · rw [testBit_renameW (fixRow z o) w ⟨r, hr⟩]
    simp [hr, fixRow]
  · simp only [List.mem_range, hr, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcube_fixRow (z o : Nat) (hz : z < 256) (ho : o < 256) (hzo : (z &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow z o r).val = true := by
  unfold subcube
  rw [testBit_foldr_bits]
  have hmem : (fixRow z o r).val ∈ List.range 256 := List.mem_range.mpr (fixRow z o r).isLt
  simp only [hmem, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  have h127 : ((r.val &&& (255 ^^^ z)) ||| o) < 256 := by
    have hr := r.isLt
    have hlt1 : (r.val &&& (255 ^^^ z)) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hr
    exact Nat.or_lt_two_pow (n := 8) hlt1 ho
  have hval : (fixRow z o r).val = ((r.val &&& (255 ^^^ z)) ||| o) := Nat.mod_eq_of_lt h127
  rw [hval]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    have hzi : (z.testBit i && o.testBit i) = false := by
      have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
    by_cases hi : i < 8
    · have h7 : (255 : Nat).testBit i = true := by interval_cases i <;> decide
      cases hzb : z.testBit i <;> cases hob : o.testBit i <;> simp_all [h7]
    · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
      simp [hzf]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases o.testBit i <;> simp
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 256) && decide (s < 256) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
def freeIn (other : List Nat) (w : Nat) : Bool := w == 0 || w == ALL256 || other.contains w
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma freeIn_sound {other : List Nat} {f : Row → Row} {a : Nat} (ok : freeIn other (renameW f a) = true) :
    Avail (other.map obs) (restrictW f (obs a)) := by
  rw [← obs_renameW]
  simp only [freeIn, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at ok
  rcases ok with (h0 | h1) | hm
  · exact Or.inr (Or.inl ⟨false, by rw [h0]; funext r; simp [obs]⟩)
  · exact Or.inr (Or.inl ⟨true, by rw [h1]; funext r; simp only [obs, ALL256]; have := r.isLt; exact Nat.testBit_two_pow_sub_one 256 r.val |> fun e => by simpa [this] using e⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkProper (w : Nat) : Bool := w != 0 && decide (w < 2^256) && !w.testBit 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkProper_sound {w : Nat} (h : checkProper w = true) : w ≠ 0 ∧ w < 2^256 ∧ w.testBit 0 = false := by
  simp only [checkProper, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def checkRoots (rs : List Nat) : Bool := rs.all fun a => decide (a < 2^256) && !a.testBit 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkRoots_sound {rs : List Nat} (h : checkRoots rs = true) :
    ∀ a ∈ rs, a < 2^256 ∧ a.testBit 0 = false := by
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h
def carryOK (swaps : List (Nat × Nat)) (roots1 : List Nat) (T1 : Nat) (roots2 : List Nat) (T2 : Nat) : Bool :=
  swapsValid swaps && checkProper T1 && checkRoots roots1 && checkProper T2 &&
    (permWord swaps T1 == T2) && roots1.all (fun a => freeIn roots2 (permWord swaps a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma carry_of {swaps roots1 T1 roots2 T2 L} (ok : carryOK swaps roots1 T1 roots2 T2 = true)
    (hL : Lower roots2 T2 L) : Lower roots1 T1 L := by
  simp only [carryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hsv, hT1⟩, hR1⟩, hT2⟩, heq⟩, hcov⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT1
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hT2
  have hR1' := checkRoots_sound hR1
  have heq' : renameW (permRow swaps) T1 = T2 := (permWord_eq_renameW swaps hsv T1 p1b).symm.trans heq
  have hcov' : ∀ a ∈ roots1, Avail (roots2.map obs) (restrictW (permRow swaps) (obs a)) := fun a ha =>
    freeIn_sound (permWord_eq_renameW swaps hsv a (hR1' a ha).1 ▸ hcov a ha)
  simpa using lower_slice p1a p1b p1c hR1' p2a p2b p2c (permRow swaps) heq' hcov' ∅ (by simp) (by simp) L hL
def countCheck (roots : List Nat) (T L : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    decide (essPairs.map Prod.fst).Nodup &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2) &&
    decide (L ≤ essPairs.length - 1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_of {roots T L essPairs} (ok : countCheck roots T L essPairs = true) :
    Lower roots T L := by
  simp only [countCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨hT, hR⟩, hnd⟩, hess⟩, hle⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hl := lower_count p1 p2 p3 hR' (essPairs.map Prod.fst).toFinset (fun a ha => by
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact checkEss1_sound (hess (v, r, s) hm))
  have hcard : (essPairs.map Prod.fst).toFinset.card = essPairs.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hcard] at hl
  exact fun p bank hr hav => hle.trans (hl p bank hr hav)
def liftCheck (z o : Nat) (roots : List Nat) (T : Nat) (other : List Nat) (G : Nat)
    (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots && checkProper G &&
    decide (essPairs.map Prod.fst).Nodup &&
    (fixWord z o T == G) &&
    roots.all (fun a => freeIn other (fixWord z o a)) &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2 &&
      (fixWord z o e.1 == 0 || fixWord z o e.1 == ALL256))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lift_of {z o roots T other G essPairs L} (ok : liftCheck z o roots T other G essPairs = true)
    (hL : Lower other G L) : Lower roots T (L + essPairs.length) := by
  simp only [liftCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hT, hR⟩, hG⟩, hnd⟩, heq⟩, hcov⟩, hess⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hG
  have hR' := checkRoots_sound hR
  have heq' : renameW (fixRow z o) T = G := (fixWord_eq_renameW z o T).symm.trans heq
  have hcov' : ∀ a ∈ roots, Avail (other.map obs) (restrictW (fixRow z o) (obs a)) := fun a ha =>
    freeIn_sound ((fixWord_eq_renameW z o a).symm ▸ hcov a ha)
  have hcard : (essPairs.map Prod.fst).toFinset.card = essPairs.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← hcard]
  apply lower_slice p1a p1b p1c hR' p2a p2b p2c (fixRow z o) heq' hcov' (essPairs.map Prod.fst).toFinset _ _ L hL
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact checkEss1_sound (hess (v, r, s) hm).1
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := (hess (v, r, s) hm).2
    simp only [Bool.or_eq_true, beq_iff_eq, fixWord_eq_renameW] at hc
    rw [← obs_renameW]
    rcases hc with h0 | h1
    · exact ⟨false, by rw [h0]; funext r'; simp [obs]⟩
    · exact ⟨true, by rw [h1]; funext r'; simp only [obs, ALL256]; have := r'.isLt; exact Nat.testBit_two_pow_sub_one 256 r'.val |> fun e => by simpa [this] using e⟩
def goodPairsCheck (T : Nat) (pos neg : List Nat) : Bool :=
  (pos.length == neg.length) &&
    (List.range pos.length).all fun i => T.testBit (pos.getD i 0) && !(T.testBit (neg.getD i 0))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma goodPairs_of {T pos neg} (ok : goodPairsCheck T pos neg = true) : goodPairs T pos neg := by
  simp only [goodPairsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at ok
  exact ok
def autosCheck (T : Nat) (autos : List (List (Nat × Nat))) : Bool :=
  autos.all fun sw => swapsValid sw && (permWord sw T == T)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma autos_of {T autos} (ok : autosCheck T autos = true) :
    ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T := by
  simp only [autosCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok
def baseCheck (pos neg : List Nat) (base : List Decor) : Bool :=
  base.all fun x => (x.2.1 == projBits pos x.1) && (x.2.2 == projBits neg x.1) && decide (x.1 < 2^256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma base_of {pos neg base} (ok : baseCheck pos neg base = true) :
    ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^256 := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  intro x hx
  have h := ok x hx
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
def forestRootCheck (roots : List Nat) (T : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    roots.all fun a => essPairs.any fun e => (e.1 == a) && checkEss1 T roots e.1 e.2.1 e.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma faithful_zero (pos neg : List Nat) : faithful pos neg (0, 0, 0) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases pos[i]? <;> simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases neg[i]? <;> simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma forall_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact hl x hx
abbrev PoolSpec := Nat × List (Nat × Nat × Nat)
abbrev NodeSpec := List Nat × List Nat × List Nat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma var_testBit (i : Fin 8) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
def sliceDirectCheck (z o zDead : Nat) (raw : List Nat) (T : Nat) (qRoots : List Nat) (qGoal : Nat) : Bool :=
  decide (z < 256) && decide (o < 256) && ((z &&& o) == 0) &&
    decide (zDead < 256) && (((z ||| zDead) &&& o) == 0) &&
    checkProper qGoal && checkRoots qRoots &&
    (fixWord (z ||| zDead) o T == qGoal) &&
    raw.all (fun a => freeIn qRoots (fixWord (z ||| zDead) o a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcube_fixRow_sup (z o zDead : Nat) (hz : z < 256) (hd : zDead < 256) (ho : o < 256)
    (hzo : ((z ||| zDead) &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow (z ||| zDead) o r).val = true := by
  have hsub := subcube_fixRow (z ||| zDead) o (Nat.or_lt_two_pow (n := 8) hz hd) ho hzo r
  unfold subcube at hsub ⊢
  rw [testBit_foldr_bits] at hsub ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub ⊢
  refine ⟨hsub.1, ?_, hsub.2.2⟩
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun x => x.testBit i) hsub.2.1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
  cases hfa : (fixRow (z ||| zDead) o r).val.testBit i <;> cases hzb : z.testBit i <;> simp_all
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma slice_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcube z o) qL := by
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, ho⟩, _hzo0⟩, hd⟩, hzo⟩, hGp⟩, hQR⟩, heq⟩, hcov⟩ := ok
  have ⟨g0, glt, gb0⟩ := checkProper_sound hGp
  refine ⟨fixRow (z ||| zDead) o, qRoots, subcube_fixRow_sup z o zDead hz hd ho hzo,
    fun a ha => freeIn_sound ((fixWord_eq_renameW (z ||| zDead) o a).symm ▸ hcov a ha),
    by rw [← obs_renameW, ← fixWord_eq_renameW, heq]; exact obs_not_const g0 glt gb0, ?_⟩
  rw [← obs_renameW, ← fixWord_eq_renameW, heq]
  exact hPrior
inductive BT (α : Type) where
  | empty : BT α
  | leaf : α → BT α
  | node : BT α → BT α → BT α
def btGet {α : Type} (d : α) : BT α → Nat → α
  | .empty, _ => d
  | .leaf x, _ => x
  | .node l r, i => if i &&& 1 == 0 then btGet d l (i >>> 1) else btGet d r (i >>> 1)
def btSet {α : Type} : Nat → BT α → Nat → α → BT α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, i, v =>
    if i &&& 1 == 0 then .node (btSet d .empty (i >>> 1) v) .empty
    else .node .empty (btSet d .empty (i >>> 1) v)
  | d + 1, .leaf x, i, v =>
    if i &&& 1 == 0 then .node (btSet d (.leaf x) (i >>> 1) v) .empty
    else .node .empty (btSet d (.leaf x) (i >>> 1) v)
  | d + 1, .node l r, i, v =>
    if i &&& 1 == 0 then .node (btSet d l (i >>> 1) v) r
    else .node l (btSet d r (i >>> 1) v)
def btUpdate {α : Type} (d0 : α) : Nat → BT α → Nat → (α → α) → BT α
  | 0, .leaf x, _, f => .leaf (f x)
  | 0, _, _, f => .leaf (f d0)
  | d + 1, .empty, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d .empty (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d .empty (i >>> 1) f)
  | d + 1, .leaf x, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d (.leaf x) (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d (.leaf x) (i >>> 1) f)
  | d + 1, .node l r, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d l (i >>> 1) f) r
    else .node l (btUpdate d0 d r (i >>> 1) f)
def btAll {α : Type} (P : α → Prop) : BT α → Prop
  | .empty => True
  | .leaf x => P x
  | .node l r => btAll P l ∧ btAll P r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_get {α : Type} {P : α → Prop} {d : α} {t : BT α} (ht : btAll P t) (hd : P d) (i : Nat) :
    P (btGet d t i) := by
  induction t generalizing i with
  | empty => exact hd
  | leaf x => exact ht
  | node l r ihl ihr =>
    unfold btGet
    split
    · exact ihl ht.1 _
    · exact ihr ht.2 _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_set {α : Type} {P : α → Prop} {depth : Nat} {t : BT α} {i : Nat} {v : α}
    (ht : btAll P t) (hv : P v) : btAll P (btSet depth t i v) := by
  induction depth generalizing t i with
  | zero => exact hv
  | succ d ih =>
    cases t with
    | empty =>
      unfold btSet; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btSet; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btSet; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_update {α : Type} {P : α → Prop} {d0 : α} {depth : Nat} {t : BT α} {i : Nat} {f : α → α}
    (ht : btAll P t) (hd0 : P d0) (hf : ∀ x, P x → P (f x)) : btAll P (btUpdate d0 depth t i f) := by
  induction depth generalizing t i with
  | zero =>
    cases t with
    | leaf x => exact hf x ht
    | empty => exact hf d0 hd0
    | node _ _ => exact hf d0 hd0
  | succ d ih =>
    cases t with
    | empty =>
      unfold btUpdate; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btUpdate; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btUpdate; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
def btOfList {α : Type} (depth : Nat) (l : List α) : BT α :=
  (l.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) (0, BT.empty)).2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_ofList {α : Type} {P : α → Prop} {depth : Nat} {l : List α}
    (h : ∀ x ∈ l, P x) : btAll P (btOfList depth l) := by
  unfold btOfList
  have hgo : ∀ (xs : List α) (acc : Nat × BT α),
      (∀ x ∈ xs, P x) → btAll P acc.2 →
      btAll P (xs.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) acc).2 := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hx hacc
      exact ih (acc.1 + 1, btSet depth acc.2 acc.1 x)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (btAll_set hacc (hx x (List.mem_cons_self ..)))
  exact hgo l (0, BT.empty) h trivial
def fastBitMask (z o i : Nat) : Nat :=
  if z.testBit i then ALL256 ^^^ VAR i else if o.testBit i then VAR i else ALL256
def subcubeFast (z o : Nat) : Nat :=
  fastBitMask z o 0 &&& fastBitMask z o 1 &&& fastBitMask z o 2 &&&
  fastBitMask z o 3 &&& fastBitMask z o 4 &&& fastBitMask z o 5 &&& fastBitMask z o 6 &&& fastBitMask z o 7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fastBitMask_testBit (z o i : Nat) (hi : i < 8) (r : Row) :
    (fastBitMask z o i).testBit r.val =
      (if z.testBit i then !(r.val.testBit i) else if o.testBit i then r.val.testBit i else true) := by
  have hall : ALL256.testBit r.val = true := by
    simp only [ALL256]; have hr := r.isLt; simpa [hr] using Nat.testBit_two_pow_sub_one 256 r.val
  have hvar : (VAR i).testBit r.val = r.val.testBit i := var_testBit ⟨i, hi⟩ r
  unfold fastBitMask
  split
  · simp [Nat.testBit_xor, hall, hvar]
  · split
    · exact hvar
    · exact hall
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcubeFast_eq_subcube (z o : Nat) (hz : z < 256) (ho : o < 256) (hzo : (z &&& o) = 0) :
    subcubeFast z o = subcube z o := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · have hsub : (subcube z o).testBit r = ((r &&& z == 0) && (r &&& o == o)) := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and,
      fastBitMask_testBit z o 0 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 1 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 2 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 3 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 4 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 5 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 6 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 7 (by decide) ⟨r, hr⟩]
    have hbit (i : Nat) (hi : i < 8) :
        ((r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i) ↔
          (if z.testBit i then !r.testBit i else if o.testBit i then r.testBit i else true) = true := by
      have hzi : (z.testBit i && o.testBit i) = false := by
        have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
      simp only [Nat.testBit_and]
      cases hz' : z.testBit i <;> cases ho' : o.testBit i <;> cases hr' : r.testBit i <;> simp_all
    have heq_iff : (((r &&& z == 0) && (r &&& o == o)) = true) ↔
        ∀ i < 8, (r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩ i _; rw [h1, h2, Nat.zero_testBit]; exact ⟨rfl, rfl⟩
      · intro h
        constructor
        · apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < 8
          · exact (h i hi).1
          · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
            simp [Nat.testBit_and, hzf]
        · apply Nat.eq_of_testBit_eq; intro i
          by_cases hi : i < 8
          · exact (h i hi).2
          · have hof : o.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
            simp [Nat.testBit_and, hof]
    apply Bool.eq_iff_iff.mpr
    rw [heq_iff]
    simp only [Bool.and_eq_true]
    constructor
    · intro h i hi
      have := hbit i hi
      interval_cases i <;> tauto
    · intro h
      refine ⟨⟨⟨⟨⟨⟨⟨(hbit 0 (by decide)).mp (h 0 (by decide)), (hbit 1 (by decide)).mp (h 1 (by decide))⟩,
        (hbit 2 (by decide)).mp (h 2 (by decide))⟩, (hbit 3 (by decide)).mp (h 3 (by decide))⟩,
        (hbit 4 (by decide)).mp (h 4 (by decide))⟩, (hbit 5 (by decide)).mp (h 5 (by decide))⟩,
        (hbit 6 (by decide)).mp (h 6 (by decide))⟩,
        (hbit 7 (by decide)).mp (h 7 (by decide))⟩
  · have hlt_f (i : Nat) : (fastBitMask z o i).testBit r = false := by
      have hle : 256 ≤ r := by omega
      have ha : ALL256 < 2^256 := by decide
      have hv : VAR i < 2^256 := by
        unfold VAR; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · change (0 : Nat) < 2^256; decide
      have hlt_m : fastBitMask z o i < 2^256 := by
        unfold fastBitMask; split
        · exact Nat.xor_lt_two_pow ha hv
        · split; exact hv; exact ha
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    have hsub : (subcube z o).testBit r = false := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and, hlt_f]
    rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma slice_fast_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcubeFast z o) qL := by
  have ok2 := ok
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok2
  rw [subcubeFast_eq_subcube z o ok2.1.1.1.1.1.1.1.1 ok2.1.1.1.1.1.1.1.2 ok2.1.1.1.1.1.1.2]
  exact slice_direct ok hPrior
def hashWs64 (ws : List Nat) : Nat :=
  (ws.foldl (fun h w => h + (w % 1000003) * 31) 0) &&& 63
def bucketContainsBT (bks : BT (List (List Nat))) (ws : List Nat) : Bool :=
  let s := sortNats ws
  (btGet [] bks (hashWs64 s)).contains s
def closeChildBT (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let ws := choiceVal op :: rest
  pools.any (fun c => scalarPoolCut c k rest op) ||
    autos.any (fun sw => bucketContainsBT prevBks (ws.map (permWord sw)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma closeChildBT_sound {raw T pools autos prevBks k rest op}
    (hT : T < 2^256)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun b => ∀ xs ∈ b, Impossible T k xs.toFinset) prevBks)
    (nd : (choiceVal op :: rest).Nodup)
    (hlt : ∀ x ∈ choiceVal op :: rest, x < 2^256)
    (h : closeChildBT pools autos prevBks k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  simp only [closeChildBT, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hcut⟩ | ⟨sw, hsw, hhit⟩
  · exact scalarPoolCut_sound (hPools c hc) nd hcut
  · unfold bucketContainsBT at hhit
    have hmem := List.contains_iff_mem.mp hhit
    have hb : ∀ xs ∈ btGet [] prevBks (hashWs64 (sortNats ((choiceVal op :: rest).map (permWord sw)))),
        Impossible T k xs.toFinset :=
      btAll_get hPrev (fun _ hx => (List.not_mem_nil hx).elim) _
    have himp := hb _ hmem
    rw [sortNats_toFinset] at himp
    have ⟨hsv, hfix⟩ := hAutos sw hsw
    have hvr : swapsValid sw.reverse = true := by simp only [swapsValid, List.all_reverse]; exact hsv
    have hinv_row_gen : ∀ (l : List (Nat × Nat)), swapsValid l = true →
        ∀ r : Row, permRow l.reverse (permRow l r) = r := by
      intro l hl
      induction l with
      | nil => intro r; rfl
      | cons p ps ih =>
        simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        intro r
        have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
            swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
          simp [permRow, List.reverse_cons, List.foldl_append]
        rw [h1, ih hl.2, swapRow_invol p.1 p.2 (by omega) hl.1.2]
    have hinv_row2 : ∀ r : Row, permRow sw (permRow sw.reverse r) = r := by
      simpa using hinv_row_gen sw.reverse hvr
    have hinv_w : ∀ x : Nat, x < 2^256 → permWord sw.reverse (permWord sw x) = x := by
      intro x hx
      have h1 := permWord_eq_renameW sw hsv x hx
      have h2 := permWord_eq_renameW sw.reverse hvr (permWord sw x) (h1 ▸ renameW_lt _ x)
      rw [h2, h1]
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hrr : r < 256
      · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
    have hfixr : permWord sw.reverse T = T := by
      have := hinv_w T hT; rwa [hfix] at this
    have hmap_lt : ∀ a ∈ (choiceVal op :: rest).map (permWord sw), a < 2^256 := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [permWord_eq_renameW sw hsv x (hlt x hx)]
      exact renameW_lt _ x
    have hrot := rotate_impossible himp sw.reverse hvr hT hfixr hmap_lt
    have hback : (((choiceVal op :: rest).map (permWord sw)).map (permWord sw.reverse)) = (choiceVal op :: rest) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (choiceVal op :: rest)]
      exact List.map_congr_left fun x hx => hinv_w x (hlt x hx)
    rwa [hback] at hrot
abbrev FastPool := BoundPool × List Nat × Nat
def prepPool (vals : List Nat) (c : BoundPool) : Option FastPool :=
  let miss := vals.filter (fun w => !availM c.dom c.pm w)
  if miss.length > 2 then none
  else some (c, miss, vals.countP (isConstM c.dom))
def fastPoolCut (fp : FastPool) (k : Nat) (a b d : Nat) (ka kb : Bool) : Bool :=
  let c := fp.1
  let miss := fp.2.1
  let totC := fp.2.2
  if !miss.all (fun m => (!ka && m == a) || (!kb && m == b)) then false
  else
    let dropA := if !ka && isConstM c.dom a then 1 else 0
    let dropB := if !kb && isConstM c.dom b then 1 else 0
    let z := bin d a b
    let cRest := totC - dropA - dropB + (if isConstM c.dom z then 1 else 0)
    let zIn := availM c.dom c.pm z
    let extra := if zIn then 0 else 1
    decide (k + c.paid + extra < c.lb + cRest) && (zIn || choiceOK c.dom c.pm (d, a, b))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma countP_erase {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).countP p + (if p x then 1 else 0) = l.countP p := by
  have hp := List.perm_cons_erase hx
  have h1 := List.Perm.countP_eq p hp
  simp only [List.countP_cons] at h1
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma countP_delTwo_fst (p : Nat → Bool) {ws : List Decor} {a b : Decor}
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map Prod.fst).countP p =
      (ws.map Prod.fst).countP p - (if !ka && p a.1 then 1 else 0) - (if !kb && p b.1 then 1 else 0) := by
  have hne : a ≠ b := fun e => hab (congrArg Prod.fst e)
  have hmap_erase : ∀ (l : List Decor) (x : Decor), (l.map Prod.fst).Nodup → x ∈ l →
      (l.erase x).map Prod.fst = (l.map Prod.fst).erase x.1 := by
    intro l x hnd hx
    induction l with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne1 : y.1 ≠ x.1 := by
          intro eq; apply hnd.1; rw [eq]
          exact List.mem_map_of_mem ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))
        have h1 : (y == x) = false := beq_false_of_ne hyx
        have h2 : (y.1 == x.1) = false := beq_false_of_ne hne1
        simp only [List.erase_cons, h1, h2, List.map_cons]
        exact congrArg (y.1 :: ·) (ih hnd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx)))
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne hne.symm).mpr hb
    have hnd1 : ((ws.erase a).map Prod.fst).Nodup := ((List.erase_sublist).map Prod.fst).nodup nd
    change (((ws.erase a).erase b).map Prod.fst).countP p = _
    rw [hmap_erase _ b hnd1 hbm, hmap_erase ws a nd ha]
    have ha1 : a.1 ∈ ws.map Prod.fst := List.mem_map_of_mem ha
    have hb1 : b.1 ∈ (ws.map Prod.fst).erase a.1 := (List.mem_erase_of_ne hab.symm).mpr (List.mem_map_of_mem hb)
    have c1 := countP_erase p ha1
    have c2 := countP_erase p hb1
    cases hpa : p a.1 <;> cases hpb : p b.1 <;> simp [hpa, hpb] at c1 c2 ⊢ <;> omega
  · change ((ws.erase a).map Prod.fst).countP p = _
    rw [hmap_erase ws a nd ha]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) ha)
    cases hpa : p a.1 <;> simp [hpa] at c1 ⊢ <;> omega
  · change ((ws.erase b).map Prod.fst).countP p = _
    rw [hmap_erase ws b nd hb]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) hb)
    cases hpb : p b.1 <;> simp [hpb] at c1 ⊢ <;> omega
  · simp [delTwo, delOne]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fastPoolCut_sound {raw T ws a b d ka kb k c fp}
    (hP : ValidPool raw T c) (hprep : prepPool (ws.map Prod.fst) c = some fp)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1)
    (ndc : (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).Nodup)
    (hcut : fastPoolCut fp k a.1 b.1 d ka kb = true) :
    Impossible T k (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset := by
  unfold prepPool at hprep
  dsimp only at hprep
  split at hprep
  · simp at hprep
  · simp only [Option.some.injEq] at hprep
    subst hprep
    unfold fastPoolCut at hcut
    dsimp only at hcut
    split at hcut
    · simp at hcut
    · next hmiss =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_filter, Bool.not_eq_true'] at hmiss
      have hsub := (delTwo_sub ws a b ka kb).map Prod.fst
      have h_all_avail : ((delTwo ws a b ka kb).map Prod.fst).all (availM c.dom c.pm) = true := by
        rw [List.all_eq_true]; intro w hw
        by_contra hna
        have hnf : availM c.dom c.pm w = false := Bool.eq_false_iff.mpr hna
        have hmem_ws : w ∈ ws.map Prod.fst := hsub.subset hw
        have hm := hmiss w ⟨hmem_ws, hnf⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
        have hne_ab : a ≠ b := fun e => hab (congrArg Prod.fst e)
        have hnot_in : ∀ (x : Decor) (kx : Bool), kx = false → x ∈ ws → x.1 ∉ (delTwo ws a b ka kb).map Prod.fst → True := fun _ _ _ _ _ => trivial
        have hmem_del : ∀ u ∈ delTwo ws a b ka kb, u.1 = w → (ka = false → u ≠ a) ∧ (kb = false → u ≠ b) := by
          intro u hu _
          constructor
          · intro hka; subst hka
            have hsub1 : (delTwo ws a b false kb).Sublist (ws.erase a) := by
              cases kb <;> simp [delTwo, delOne, List.erase_sublist]
            have hu1 := hsub1.subset hu
            intro heq; subst heq
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            exact List.Nodup.not_mem_erase hnd_ws hu1
          · intro hkb; subst hkb
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            have hnd2 : (delOne ws a ka).Nodup := by cases ka; exact hnd_ws.erase a; exact hnd_ws
            have h2 := List.Nodup.not_mem_erase hnd2 (a := b)
            exact fun heq => h2 (heq ▸ hu)
        obtain ⟨u, hu, huw⟩ := List.mem_map.mp hw
        have ⟨hna', hnb'⟩ := hmem_del u hu huw
        rcases hm with ⟨hka, hwa⟩ | ⟨hkb, hwb⟩
        · have hu_eq : u = a := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) ha (huw.trans hwa)
          exact hna' hka hu_eq
        · have hu_eq : u = b := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) hb (huw.trans hwb)
          exact hnb' hkb hu_eq
      have hcnt := countP_delTwo_fst (isConstM c.dom) nd ha hb hab ka kb
      apply scalarPoolCut_sound (op := (d, a.1, b.1)) (rest := (delTwo ws a b ka kb).map Prod.fst) hP ndc
      unfold scalarPoolCut
      simp only [choiceVal, h_all_avail, Bool.true_and, Bool.and_true, List.countP_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hcut ⊢
      rw [hcnt]
      rcases hcut with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          cases hcz : isConstM c.dom (bin d a.1 b.1) <;>
          simp only [hz, hcz, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
            Bool.and_eq_true, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          simp only [hz, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] at h2 ⊢ <;>
          exact h2
def evalMoveBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat)))
    (d : Nat) (a b z : Decor) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
    let rs := restCov cov (dsep a) (dsep b) ka kb
    if ((rs ||| dsep z) &&& fmask) != fmask then true else
    if z.1 == 0 || ws.any (fun v => v.1 == z.1) then true else
    if fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChildBT [] autos prevBks (cap - 1) rest (d, a.1, b.1)
def testPairBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  let go := evalMoveBT cap n fmask ws cov fpools autos prevBks d a b z
  go false false && go true false && go false true && go true true
def testAllBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) : List Decor → Bool
  | [] => true
  | a :: bs =>
    bs.all (fun b => [0, 1, 2, 3].all (testPairBT cap n fmask ws cov fpools autos prevBks a b)) &&
      testAllBT cap n fmask ws cov fpools autos prevBks bs
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma evalMoveBT_sound {raw T pos neg ws fpools autos prevBks cap a b d ka kb}
    (hT : T < 2^256) (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^256)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (hcap : 0 < cap) (_hd : d < 4)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (hnz : bin d a.1 b.1 ≠ 0) (hfr : bin d a.1 b.1 ∉ ws.map Prod.fst)
    (test : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d a b (dbin d a b) ka kb = true) :
    Impossible T (cap - 1) ((dbin d a b :: delTwo ws a b ka kb).map Prod.fst).toFinset := by
  let z := dbin d a b
  let rest := delTwo ws a b ka kb
  let child := (z :: rest).map Prod.fst
  have sub : rest.Sublist ws := delTwo_sub ws a b ka kb
  have ndc : child.Nodup := by
    simp only [child, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hfr ((sub.map Prod.fst).subset hm), (sub.map Prod.fst).nodup nd⟩
  have hltc : ∀ x ∈ child, x < 2^256 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bin_lt d a.1 b.1 (hlt a ha) (hlt b hb)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hlt w (sub.subset hw)
  have hnz_b : (z.1 == 0) = false := beq_false_of_ne hnz
  have hfr_b : (ws.any (fun v => v.1 == z.1)) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp h
    have hvz : v.1 = bin d a.1 b.1 := beq_iff_eq.mp heq
    exact hfr (hvz ▸ List.mem_map_of_mem hv)
  have hleq : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = child.length := by
    have hdl := delTwo_len ws a b ka kb ha hb ne
    simp only [child, rest, List.length_map, List.length_cons]
    omega
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k + 1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have hlen : child.length ≤ cap := by omega
  have hcov := cov_required gp (ws := z :: rest)
    (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact faithful_bin d (hf a ha) (hf b hb); exact hf w (sub.subset hw)) h
  have hcov_eq : (coverage (z :: rest)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z := by
    change dsep z ||| (coverage rest).1 = _
    rw [cov_delTwo a b ha hb ne ka kb, Nat.or_comm]
  rw [hcov_eq] at hcov
  have hcov_b : (((restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z) &&& fullMask pos.length) != fullMask pos.length) = false := by
    simp [hcov]
  unfold evalMoveBT at test
  dsimp only at test
  have hnotgt : ¬(child.length > cap) := by omega
  dsimp only [z] at hcov_b hnz_b hfr_b
  simp only [hleq, hnotgt, ↓reduceIte, hcov_b, hnz_b, hfr_b, Bool.false_or, Bool.false_eq_true] at test
  have hab1 : a.1 ≠ b.1 := fun eq => ne (unique_fst nd ha hb eq)
  by_cases hfp : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = true
  · obtain ⟨fp, hmem, hcut⟩ := List.any_eq_true.mp hfp
    have ⟨hv, hpr⟩ := hPools fp hmem
    exact fastPoolCut_sound hv hpr nd ha hb hab1 ndc hcut k hk h
  · have hfp_f : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = false := Bool.eq_false_iff.mpr hfp
    simp only [hfp_f, Bool.false_eq_true, ↓reduceIte] at test
    exact closeChildBT_sound (raw := raw) (op := (d, a.1, b.1)) (rest := rest.map Prod.fst) hT (fun _ hm => (List.not_mem_nil hm).elim) hAutos hPrev ndc hltc test k hk h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testAllBT_pair {cap n fmask ws cov fpools autos prevBks l}
    (h : testAllBT cap n fmask ws cov fpools autos prevBks l = true)
    {a b : Decor} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks a b d = true) ∨
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks b a d = true) := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    simp only [testAllBT, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · have bm := (List.mem_cons.mp hb).resolve_left ne.symm
      exact Or.inl fun d hd => h.1 b bm d (by interval_cases d <;> decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr fun d hd => h.1 a ha' d (by interval_cases d <;> decide)
      · exact ih h.2 ha' hb'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBT_sound {raw T pos neg ws fpools autos prevBks cap}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^256) (out : T ∉ ws.map Prod.fst)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (checks : cap = 0 ∨ testAllBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  rcases checks with rfl | hcheck
  · intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  by_cases h0 : cap = 0
  · subst h0
    intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  have hcap : 0 < cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne hnz hfr _
  obtain ⟨a, haW, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, hbW, rfl⟩ := List.mem_map.mp hb
  have ab : a ≠ b := fun e => ne (congrArg Prod.fst e)
  have one (x y : Decor) (d' : Nat) (hd' : d' < 4) (hx : x ∈ ws) (hy : y ∈ ws) (nxy : x.1 ≠ y.1)
      (k1 k2 : Bool) (hnz' : bin d' x.1 y.1 ≠ 0) (hfr' : bin d' x.1 y.1 ∉ ws.map Prod.fst)
      (ht : testPairBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks x y d' = true) :
      Impossible T (cap - 1) (childTwo (ws.map Prod.fst) x.1 y.1 d' k1 k2).toFinset := by
    rw [← delTwo_map_toFinset nd hx hy nxy d' k1 k2]
    have hem : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d' x y (dbin d' x y) k1 k2 = true := by
      simp only [testPairBT, Bool.and_eq_true] at ht
      cases k1 <;> cases k2 <;> first | exact ht.1.1.1 | exact ht.1.2 | exact ht.1.1.2 | exact ht.2
    exact evalMoveBT_sound hT gp hf nd hlt hx hy (fun e => nxy (congrArg Prod.fst e)) hcap hd' hPools hAutos hPrev hnz' hfr' hem
  rcases testAllBT_pair hcheck haW hbW ab with hh | hh
  · exact one a b d hd haW hbW ne ka kb hnz hfr (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    have hfl := flipOp_lt hd
    exact one b a (flipOp d) hfl hbW haW ne.symm kb ka
      (bin_comm_flip d hd a.1 b.1 ▸ hnz) (bin_comm_flip d hd a.1 b.1 ▸ hfr) (hh _ hfl)
def buildWiresBT (depth : Nat) (base : List Decor) (steps : List (Nat × Nat × Nat)) : BT Decor :=
  let init := (base.length, btOfList depth base)
  (steps.foldl (fun p s =>
    let a := btGet (0, 0, 0) p.2 s.2.1
    let b := btGet (0, 0, 0) p.2 s.2.2
    (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 a b))) init).2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildWiresBT_faithful {depth pos neg base steps}
    (hbase : ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^256) :
    btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) (buildWiresBT depth base steps) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^256 := ⟨faithful_zero pos neg, by decide⟩
  unfold buildWiresBT
  have h0 : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) (btOfList depth base) := btAll_ofList hbase
  have hgo : ∀ (ss : List (Nat × Nat × Nat)) (acc : Nat × BT Decor),
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) acc.2 →
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^256)
        (ss.foldl (fun p s => (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 (btGet (0, 0, 0) p.2 s.2.1) (btGet (0, 0, 0) p.2 s.2.2)))) acc).2 := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s ss ih =>
      intro acc hacc
      have ha := btAll_get hacc hdef s.2.1
      have hb := btAll_get hacc hdef s.2.2
      exact ih _ (btAll_set hacc ⟨faithful_bin s.1 ha.1 hb.1, bin_lt s.1 _ _ ha.2 hb.2⟩)
  exact hgo steps (base.length, btOfList depth base) h0
def buildPoolsBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : List PoolSpec) : BT (Option BoundPool) :=
  btOfList pdepth (pspecs.map fun (slIdx, chIdxs) =>
    match btGet none slices slIdx with
    | none => none
    | some (dom, lb) =>
      let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
      materialize raw cs dom lb)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildPoolsBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))} {pspecs : List PoolSpec}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsBT pdepth W raw slices pspecs) := by
  apply btAll_ofList
  intro o ho c hc
  obtain ⟨⟨slIdx, chIdxs⟩, _, hmat⟩ := List.mem_map.mp ho
  dsimp only at hmat
  have hsl := btAll_get (d := none) hSlices (fun _ h => by simp at h) slIdx
  cases heq : btGet none slices slIdx with
  | none => rw [heq] at hmat; exact absurd (hmat.trans hc) (by simp)
  | some sl =>
    rw [heq] at hmat
    exact materialize_sound (hsl sl heq) (hmat.trans hc)
def checkNodeBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (ns : NodeSpec) : Bool :=
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  let vals := ws.map Prod.fst
  let fpools := ns.2.1.filterMap fun pIdx =>
    match btGet none poolTable pIdx with
    | none => none
    | some c => prepPool vals c
  let nodeAutos := ns.2.2.map fun aIdx => btGet [] autosTable aIdx
  decide vals.Nodup && !(vals.contains T) &&
    (k == 0 || testAllBT k ws.length fmask ws (coverage ws) fpools nodeAutos prevBks ws)
def checkNodesBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (nodes : List NodeSpec) : Bool :=
  nodes.all (checkNodeBT W T fmask poolTable autosTable prevBks k)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkNodeBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k ns}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (ok : checkNodeBT W T (fullMask pos.length) poolTable autosTable prevBks k ns = true) :
    Impossible T k ((ns.1.map fun idx => (btGet (0, 0, 0) W idx).1).toFinset) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^256 := ⟨faithful_zero pos neg, by decide⟩
  have hget (idx : Nat) : faithful pos neg (btGet (0, 0, 0) W idx) ∧ (btGet (0, 0, 0) W idx).1 < 2^256 :=
    btAll_get hW hdef idx
  unfold checkNodeBT at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq] at ok
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  have hmap : ws.map Prod.fst = ns.1.map fun idx => (btGet (0, 0, 0) W idx).1 := by simp [ws, List.map_map, Function.comp_def]
  rw [← hmap]
  apply nodeBT_sound hT gp
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).1)
    ok.1.1
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).2)
    (of_decide_eq_false ok.1.2)
    (fun fp hfp => by
      obtain ⟨pIdx, _, hmat⟩ := List.mem_filterMap.mp hfp
      cases heq : btGet none poolTable pIdx with
      | none => simp [heq] at hmat
      | some c =>
        simp only [heq] at hmat
        have hvc := btAll_get hPoolTable (fun _ h => by simp at h) pIdx c heq
        have hfp_eq : fp.1 = c := by
          unfold prepPool at hmat
          dsimp only at hmat
          split at hmat
          · simp at hmat
          · simp only [Option.some.injEq] at hmat; rw [← hmat]
        rw [hfp_eq]
        exact ⟨hvc, hmat⟩)
    (fun sw hsw => by
      obtain ⟨aIdx, _, rfl⟩ := List.mem_map.mp hsw
      exact btAll_get hAutos ⟨rfl, rfl⟩ aIdx)
    hPrev ok.2
def nodeValsBT (W : BT Decor) (ns : NodeSpec) : List Nat :=
  sortNats (ns.1.map fun idx => (btGet (0, 0, 0) W idx).1)
def buildBucketsBT (W : BT Decor) (nodes : List NodeSpec) : BT (List (List Nat)) :=
  nodes.foldl (fun acc ns =>
    let xs := nodeValsBT W ns
    btUpdate [] 6 acc (hashWs64 xs) (fun b => if b.contains xs then b else xs :: b)) BT.empty
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildBucketsBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k}
    {nodes : List NodeSpec}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
  have hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := fun ns hns => by
    unfold nodeValsBT; rw [sortNats_toFinset]
    exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
  clear hNodes
  unfold buildBucketsBT
  have hinit : btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (BT.empty : BT (List (List Nat))) := trivial
  generalize (BT.empty : BT (List (List Nat))) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    apply ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    apply btAll_update hinit (fun _ h => (List.not_mem_nil h).elim)
    intro b hb ys hys
    split at hys
    · exact hb ys hys
    · rcases List.mem_cons.mp hys with rfl | hys'
      · exact hmem ns (List.mem_cons_self ..)
      · exact hb ys hys'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_of_forestBT {roots T cap} {topBks : BT (List (List Nat))} {essPairs : List (Nat × Nat × Nat)}
    (ok : forestRootCheck roots T essPairs = true)
    (hTop : btAll (fun bk => ∀ xs ∈ bk, Impossible T cap xs.toFinset) topBks)
    (hRoot : bucketContainsBT topBks roots = true) :
    Lower roots T (cap + 1) := by
  simp only [forestRootCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hT, hR⟩, hess⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hEss' : ∀ a ∈ roots, Essential T roots a := fun a ha => by
    obtain ⟨⟨v, r, s⟩, _, rfl, he⟩ := hess a ha
    exact checkEss1_sound he
  have hImp : Impossible T cap (sortNats roots).toFinset := by
    unfold bucketContainsBT at hRoot
    exact btAll_get hTop (fun _ h => (List.not_mem_nil h).elim) _ _ (List.contains_iff_mem.mp hRoot)
  rw [sortNats_toFinset] at hImp
  exact lower_of_impossible p1 p2 p3 hR' hEss' hImp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkNodesBT_mem {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k nodes}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := by
  intro ns hns
  unfold nodeValsBT; rw [sortNats_toFinset]
  exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma forall_append {α : Type} {P : α → Prop} {l1 l2 : List α}
    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x := by
  intro x hx; rcases List.mem_append.mp hx with h | h; exact h1 x h; exact h2 x h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildBucketsBT_of_mem {W : BT Decor} {T k nodes}
    (hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
  unfold buildBucketsBT
  have hinit : btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (BT.empty : BT (List (List Nat))) := trivial
  generalize (BT.empty : BT (List (List Nat))) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    apply ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    apply btAll_update hinit (fun _ h => (List.not_mem_nil h).elim)
    intro b hb ys hys
    split at hys
    · exact hb ys hys
    · rcases List.mem_cons.mp hys with rfl | hys'
      · exact hmem ns (List.mem_cons_self ..)
      · exact hb ys hys'
def buildPoolsSubBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : BT (Option PoolSpec)) (used : List Nat) : BT (Option BoundPool) :=
  used.foldl (fun acc pIdx =>
    match btGet none pspecs pIdx with
    | none => acc
    | some (slIdx, chIdxs) =>
      match btGet none slices slIdx with
      | none => acc
      | some (dom, lb) =>
        let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
        btSet pdepth acc pIdx (materialize raw cs dom lb)) BT.empty
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildPoolsSubBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))}
    {pspecs : BT (Option PoolSpec)} {used : List Nat}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsSubBT pdepth W raw slices pspecs used) := by
  unfold buildPoolsSubBT
  have hinit : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (BT.empty : BT (Option BoundPool)) := trivial
  generalize (BT.empty : BT (Option BoundPool)) = acc at hinit ⊢
  induction used generalizing acc with
  | nil => exact hinit
  | cons pIdx rest ih =>
    apply ih
    dsimp only
    cases hps : btGet none pspecs pIdx with
    | none => simp only [hps]; exact hinit
    | some spec =>
      cases hsl : btGet none slices spec.1 with
      | none => simp only [hps, hsl]; exact hinit
      | some sl =>
        simp only [hps, hsl]
        apply btAll_set hinit
        intro c hc
        exact materialize_sound (btAll_get (d := none) hSlices (fun _ h => by simp at h) spec.1 sl hsl) hc

def dualRow (r : Row) : Row := ⟨(r.val ^^^ 255) % 256, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma map_available (f : Row → Row) {b c : List Wire}
    (cover : ∀ w ∈ b, Avail c (restrictW f w)) {w : Wire} (hw : Avail b w) :
    Avail c (restrictW f w) := by
  rcases hw with hb | ⟨bit,rfl⟩ | hi
  · exact cover _ hb
  · exact Or.inr (Or.inl ⟨bit,rfl⟩)
  · have h : Avail c (invW (restrictW f w)) := cover _ hi
    simpa only [invW_inv] using avail_inv h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma map_reach (f : Row → Row) {R S : List Wire}
    (cover : ∀ w ∈ R, Avail S (restrictW f w)) {p b} (hr : Reach R p b) :
    ∃ c, Reach S p c ∧ ∀ w ∈ b, Avail c (restrictW f w) := by
  induction p generalizing b with
  | zero =>
    have hb : b = R := hr
    exact ⟨S,rfl,hb.symm ▸ cover⟩
  | succ p ih =>
    obtain ⟨op,b,a,d,prev,ha,hd,rfl⟩ := hr
    obtain ⟨c,hc,hmap⟩ := ih prev
    let w := comb2 op (restrictW f a) (restrictW f d)
    have eq : restrictW f (comb2 op a d) = w := by cases op <;> rfl
    refine ⟨w :: c,⟨op,c,_,_,hc,map_available f hmap ha,map_available f hmap hd,rfl⟩,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hold
    · rw [eq]
      exact Or.inl List.mem_cons_self
    · exact avail_cons w (hmap t hold)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma dualLower {roots : List Nat} {T G L : Nat}
    (hvars : ∀ r : Row, roots.all (fun a => decide (obs a (dualRow r) = !(obs a r))) = true)
    (hgoal : ∀ r : Row, (!(obs T (dualRow r))) = obs G r)
    (prior : Lower roots G L) : Lower roots T L := by
  intro p bank hr hav
  have maps (w : Wire) (hw : w ∈ roots.map obs) : Avail (roots.map obs) (restrictW dualRow w) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    have eq : restrictW dualRow (obs a) = invW (obs a) :=
      funext fun r => of_decide_eq_true (List.all_eq_true.mp (hvars r) a ha)
    rw [eq]
    exact avail_inv (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))
  obtain ⟨c,hc,hmap⟩ := map_reach dualRow maps hr
  have eq : invW (restrictW dualRow (obs T)) = obs G := funext hgoal
  exact prior p c hc (eq ▸ avail_inv (map_available dualRow hmap hav))

def identifyRow (z o i j : Nat) (r : Row) : Row :=
  let mask := if r.val.testBit i then 1 <<< j else 0
  ⟨((fixRow z o r).val &&& (255 ^^^ (1 <<< j)) ||| mask) % 256, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma mappedSlice {f : Row → Row} {raw R : List Nat} {T G D L : Nat}
    (proper : checkProper G = true) (inDomain : ∀ r : Row, D.testBit (f r).val = true)
    (covered : raw.all (fun v => freeIn R (renameW f v)) = true)
    (mapped : renameW f T = G) (bound : Lower R G L) : Slice raw T D L := by
  have ⟨g0,glt,gb0⟩ := checkProper_sound proper
  refine ⟨f, R, inDomain, fun a ha => freeIn_sound (List.all_eq_true.mp covered a ha), ?_, ?_⟩
  · rw [← obs_renameW, mapped]
    exact obs_not_const g0 glt gb0
  · rw [← obs_renameW, mapped]
    exact bound

def evalInput (r : Row) : Fin 8 → Bool := fun i => r.val.testBit i.val
def packInput (x : Fin 8 → Bool) : Row :=
  ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat +
    16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat + 128 * (x 7).toNat, by
    have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
    have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5)
    have h6 := Bool.toNat_le (x 6); have h7 := Bool.toNat_le (x 7); omega⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma evalInput_packInput (x : Fin 8 → Bool) : evalInput (packInput x) = x := by
  funext i
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (j : Fin 8),
      ((b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat).testBit j.val) =
        ([b0, b1, b2, b3, b4, b5, b6, b7].getD j.val false) := by decide +kernel
  have hi := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) i
  fin_cases i <;> simpa [evalInput, packInput] using hi

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma sw_extract_samples {n : ℕ} (roots : List Nat) (T : Nat) (sign : Bool)
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hr : roots.all (fun a => decide (a < 2^256) && !a.testBit 0) = true)
    (samples : Row → Fin n → Bool)
    (inputs : ∀ r : Row, roots.map (fun a => a.testBit r.val) = List.ofFn (samples r))
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (samples r)) = (sign != T.testBit r.val)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ roots := by
  let seeds : List SWire := (roots).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have h1 := List.all_eq_true.mp hr v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  let final := swExec gs seeds
  let out := final.getD o swZero
  have hfinal_lt : out.2 < 2^256 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[o]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt gs seeds hseeds_lt a (List.mem_of_getElem? eq)
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (samples r) := by
    simpa [seeds, List.map_map, Function.comp_def, swRead] using inputs r
  have hev (r : Row) : swRead r.val out = (sign != T.testBit r.val) := by
    have h1 := (swRead_get r.val final o).symm
    rw [show final = swExec gs seeds from rfl, swExec_read r.val gs seeds legal, hread_seeds r] at h1
    exact h1.trans (he r)
  have hout0 : out.1 = sign := by
    have h0 := hev 0
    simp only [swRead, Fin.val_zero, hfinal_lt.2, hTb0, Bool.bne_false] at h0
    exact h0
  have hout2 : out.2 = T := by
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · have h := hev ⟨r, hr⟩
      cases hs : sign <;> simpa [swRead, hout0, hs] using h
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfinal_lt.1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hfound : T ∈ reps final := by
    rw [← hout2]
    exact (get_simple final o).resolve_left (hout2.symm ▸ hT0)
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract_live hT0 gs seeds hfound
  refine ⟨k, S, hk, hlive, ?_⟩
  simpa [reps, seeds, List.map_map, Function.comp_def] using hsub

theorem circuit_lower_on_samples {n : Nat} {f : (Fin n → Bool) → Bool} (roots : List Nat)
    (T : Nat) (sign : Bool) (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hr : roots.all (fun a => decide (a < 2^256) && !a.testBit 0) = true)
    (samples : Row → Fin n → Bool)
    (inputs : ∀ r : Row, roots.map (fun a => a.testBit r.val) = List.ofFn (samples r))
    (wanted : ∀ r : Row, f (samples r) = (sign != T.testBit r.val))
    {L : Nat} (lb : Lower roots T L)
    {C : Circuit} (fan : FanInTwo C) (ev : ∀ a, C.eval (List.ofFn a) = f a) :
    L ≤ C.gates.countP isBin := by
  obtain ⟨k, S, hk, live, sub⟩ := sw_extract_samples roots T sign hT0 hTlt hTb0 hr samples inputs
    C.gates C.output (by
      intro g hg
      obtain ⟨ops,len⟩ := fan g hg
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ops,len⟩)
    (fun r => (ev (samples r)).trans (wanted r))
  have run := live_to_run live S.toList (Finset.nodup_toList _) (by simp)
  have sup : Supply (roots.map obs) (S.toList.map obs) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, w, reach, av, bound⟩ :=
    contraction (obs_not_const hT0 hTlt hTb0) run (roots.map obs)
      (show Reach (roots.map obs) 0 (roots.map obs) from rfl) sup
  have lo := lb q w reach av
  omega
def v1R : List Nat := varsOf 13
def v1G : Nat := 0xfaa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0
def v1Pos : List Nat := [9,12,5,5,12,9]
def v1Neg : List Nat := [8,8,1,4,4,1]
def v1Mask : Nat := fullMask 6
def v1Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v1Steps : List (Nat × Nat × Nat) := []
def v1W : BT Decor := buildWiresBT 2 v1Base v1Steps
def v1AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(0,2)],[(0,3)],[(2,3),(0,2)],[(2,3),(0,3)]]
def v1Autos : BT (List (Nat × Nat)) := btOfList 3 v1AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Pairs : goodPairs v1G v1Pos v1Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1BaseOk : ∀ x ∈ v1Base, faithful v1Pos v1Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1WOk : btAll (fun x => faithful v1Pos v1Neg x ∧ x.1 < 2^256) v1W := buildWiresBT_faithful v1BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v1G = v1G) v1Autos := btAll_ofList (autos_of (by decide +kernel))
def v1SliceList : List (Option (Nat × Nat)) := []
def v1Slices : BT (Option (Nat × Nat)) := btOfList 1 v1SliceList
def v1Specs : List PoolSpec := []
def v1Pools : BT (Option BoundPool) := buildPoolsBT 1 v1W v1R v1Slices v1Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v1R v1G p.1 p.2) v1Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v1R v1G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v1R v1G c) v1Pools := buildPoolsBT_sound v1SlicesOk
def v1Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G (3 - 1) xs.toFinset) v1Empty := trivial
def v1Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test3_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Empty 3 v1Block3_0 = true := by decide +kernel
def v1Nodes3 : List NodeSpec := v1Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Check3 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Empty 3 v1Nodes3 = true := v1Test3_0
def v1Bucket3 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 3 xs.toFinset) v1Bucket3 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1EmptyOk v1Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bound : Lower v1R v1G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9)]) (by decide +kernel) v1Bucket3Ok (by decide +kernel)
def v2R : List Nat := varsOf 14
def v2G : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def v2Pos : List Nat := [10,12,6,6,12,10]
def v2Neg : List Nat := [8,8,2,4,4,2]
def v2Mask : Nat := fullMask 6
def v2Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v2Steps : List (Nat × Nat × Nat) := []
def v2W : BT Decor := buildWiresBT 2 v2Base v2Steps
def v2AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(2,3),(1,2)],[(2,3),(1,3)]]
def v2Autos : BT (List (Nat × Nat)) := btOfList 3 v2AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Pairs : goodPairs v2G v2Pos v2Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2BaseOk : ∀ x ∈ v2Base, faithful v2Pos v2Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2WOk : btAll (fun x => faithful v2Pos v2Neg x ∧ x.1 < 2^256) v2W := buildWiresBT_faithful v2BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v2G = v2G) v2Autos := btAll_ofList (autos_of (by decide +kernel))
def v2SliceList : List (Option (Nat × Nat)) := []
def v2Slices : BT (Option (Nat × Nat)) := btOfList 1 v2SliceList
def v2Specs : List PoolSpec := []
def v2Pools : BT (Option BoundPool) := buildPoolsBT 1 v2W v2R v2Slices v2Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v2R v2G p.1 p.2) v2Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v2R v2G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v2R v2G c) v2Pools := buildPoolsBT_sound v2SlicesOk
def v2Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G (3 - 1) xs.toFinset) v2Empty := trivial
def v2Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Test3_0 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Empty 3 v2Block3_0 = true := by decide +kernel
def v2Nodes3 : List NodeSpec := v2Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Check3 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Empty 3 v2Nodes3 = true := v2Test3_0
def v2Bucket3 : BT (List (List Nat)) := buildBucketsBT v2W v2Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G 3 xs.toFinset) v2Bucket3 := buildBucketsBT_sound (by decide) v2Pairs v2WOk v2PoolsOk v2AutosOk v2EmptyOk v2Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bound : Lower v2R v2G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10)]) (by decide +kernel) v2Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 7
def v4G : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def v4Pos : List Nat := [5,6,3,3,6,5]
def v4Neg : List Nat := [4,4,1,2,2,1]
def v4Mask : Nat := fullMask 6
def v4Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,51,3)]
def v4Steps : List (Nat × Nat × Nat) := []
def v4W : BT Decor := buildWiresBT 2 v4Base v4Steps
def v4AutoList : List (List (Nat × Nat)) := [[],[(1,2)],[(0,1)],[(0,2)],[(1,2),(0,1)],[(1,2),(0,2)]]
def v4Autos : BT (List (Nat × Nat)) := btOfList 3 v4AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Pairs : goodPairs v4G v4Pos v4Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4BaseOk : ∀ x ∈ v4Base, faithful v4Pos v4Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4WOk : btAll (fun x => faithful v4Pos v4Neg x ∧ x.1 < 2^256) v4W := buildWiresBT_faithful v4BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v4G = v4G) v4Autos := btAll_ofList (autos_of (by decide +kernel))
def v4SliceList : List (Option (Nat × Nat)) := []
def v4Slices : BT (Option (Nat × Nat)) := btOfList 1 v4SliceList
def v4Specs : List PoolSpec := []
def v4Pools : BT (Option BoundPool) := buildPoolsBT 1 v4W v4R v4Slices v4Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v4R v4G p.1 p.2) v4Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v4R v4G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v4R v4G c) v4Pools := buildPoolsBT_sound v4SlicesOk
def v4Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v4G (3 - 1) xs.toFinset) v4Empty := trivial
def v4Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Test3_0 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Empty 3 v4Block3_0 = true := by decide +kernel
def v4Nodes3 : List NodeSpec := v4Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Check3 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Empty 3 v4Nodes3 = true := v4Test3_0
def v4Bucket3 : BT (List (List Nat)) := buildBucketsBT v4W v4Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v4G 3 xs.toFinset) v4Bucket3 := buildBucketsBT_sound (by decide) v4Pairs v4WOk v4PoolsOk v4AutosOk v4EmptyOk v4Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)]) (by decide +kernel) v4Bucket3Ok (by decide +kernel)
def v5R : List Nat := varsOf 11
def v5G : Nat := 0xee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88
def v5Pos : List Nat := [9,10,3,3,10,9]
def v5Neg : List Nat := [8,8,1,2,2,1]
def v5Mask : Nat := fullMask 6
def v5Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v5Steps : List (Nat × Nat × Nat) := []
def v5W : BT Decor := buildWiresBT 2 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(1,3)],[(0,1)],[(0,3)],[(1,3),(0,1)],[(1,3),(0,3)]]
def v5Autos : BT (List (Nat × Nat)) := btOfList 3 v5AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Pairs : goodPairs v5G v5Pos v5Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5BaseOk : ∀ x ∈ v5Base, faithful v5Pos v5Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5WOk : btAll (fun x => faithful v5Pos v5Neg x ∧ x.1 < 2^256) v5W := buildWiresBT_faithful v5BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v5G = v5G) v5Autos := btAll_ofList (autos_of (by decide +kernel))
def v5SliceList : List (Option (Nat × Nat)) := []
def v5Slices : BT (Option (Nat × Nat)) := btOfList 1 v5SliceList
def v5Specs : List PoolSpec := []
def v5Pools : BT (Option BoundPool) := buildPoolsBT 1 v5W v5R v5Slices v5Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v5R v5G p.1 p.2) v5Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v5R v5G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v5R v5G c) v5Pools := buildPoolsBT_sound v5SlicesOk
def v5Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v5G (3 - 1) xs.toFinset) v5Empty := trivial
def v5Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Test3_0 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Empty 3 v5Block3_0 = true := by decide +kernel
def v5Nodes3 : List NodeSpec := v5Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Check3 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Empty 3 v5Nodes3 = true := v5Test3_0
def v5Bucket3 : BT (List (List Nat)) := buildBucketsBT v5W v5Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v5G 3 xs.toFinset) v5Bucket3 := buildBucketsBT_sound (by decide) v5Pairs v5WOk v5PoolsOk v5AutosOk v5EmptyOk v5Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bound : Lower v5R v5G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9)]) (by decide +kernel) v5Bucket3Ok (by decide +kernel)
def v3R : List Nat := varsOf 15
def v3G : Nat := 0xe880e880e880e880e880e880e880e880e880e880e880e880e880e880e880e880
def v3Pos : List Nat := [13,14,14,13,11,14,7,7,11,7,13,11]
def v3Neg : List Nat := [12,12,10,5,3,6,6,5,10,3,9,9]
def v3Mask : Nat := fullMask 12
def v3Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1775,235),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,3391,3335)]
def v3Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v3W : BT Decor := buildWiresBT 4 v3Base v3Steps
def v3AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(0,1)],[(0,2)],[(0,3)],[(2,3),(1,2)],[(2,3),(1,3)],[(2,3),(0,1)],[(1,2),(0,1)],[(1,3),(0,1)],[(1,2),(0,2)],[(2,3),(0,2)],[(1,3),(0,2)],[(1,3),(0,3)],[(2,3),(0,3)],[(1,2),(0,3)],[(2,3),(1,2),(0,1)],[(2,3),(1,3),(0,1)],[(2,3),(1,2),(0,2)],[(2,3),(1,3),(0,2)],[(2,3),(1,3),(0,3)],[(2,3),(1,2),(0,3)]]
def v3Autos : BT (List (Nat × Nat)) := btOfList 5 v3AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Pairs : goodPairs v3G v3Pos v3Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3BaseOk : ∀ x ∈ v3Base, faithful v3Pos v3Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3WOk : btAll (fun x => faithful v3Pos v3Neg x ∧ x.1 < 2^256) v3W := buildWiresBT_faithful v3BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v3G = v3G) v3Autos := btAll_ofList (autos_of (by decide +kernel))
def v3SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4)]
def v3Slices : BT (Option (Nat × Nat)) := btOfList 2 v3SliceList
def v3Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v3Pools : BT (Option BoundPool) := buildPoolsBT 2 v3W v3R v3Slices v3Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Slice3 : Slice v3R v3G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Slice2 : Slice v3R v3G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Slice1 : Slice v3R v3G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Slice0 : Slice v3R v3G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v3R v3G p.1 p.2) v3Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v3R v3G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v3Slice0) (forall_cons (fun _ h => by cases h; exact v3Slice1) (forall_cons (fun _ h => by cases h; exact v3Slice2) (forall_cons (fun _ h => by cases h; exact v3Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v3R v3G c) v3Pools := buildPoolsBT_sound v3SlicesOk
def v3Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G (3 - 1) xs.toFinset) v3Empty := trivial
def v3Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test3_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Empty 3 v3Block3_0 = true := by decide +kernel
def v3Nodes3 : List NodeSpec := v3Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check3 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Empty 3 v3Nodes3 = true := v3Test3_0
def v3Bucket3 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 3 xs.toFinset) v3Bucket3 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3EmptyOk v3Check3
def v3Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test4_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket3 4 v3Block4_0 = true := by decide +kernel
def v3Nodes4 : List NodeSpec := v3Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check4 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket3 4 v3Nodes4 = true := v3Test4_0
def v3Bucket4 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 4 xs.toFinset) v3Bucket4 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3Bucket3Ok v3Check4
def v3Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test5_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket4 5 v3Block5_0 = true := by decide +kernel
def v3Nodes5 : List NodeSpec := v3Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check5 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket4 5 v3Nodes5 = true := v3Test5_0
def v3Bucket5 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 5 xs.toFinset) v3Bucket5 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3Bucket4Ok v3Check5
def v3Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test6_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket5 6 v3Block6_0 = true := by decide +kernel
def v3Nodes6 : List NodeSpec := v3Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check6 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket5 6 v3Nodes6 = true := v3Test6_0
def v3Bucket6 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 6 xs.toFinset) v3Bucket6 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3Bucket5Ok v3Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11)]) (by decide +kernel) v3Bucket6Ok (by decide +kernel)
def v6R : List Nat := varsOf 26
def v6G : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00
def v6Pos : List Nat := [18,24,10,10,24,18]
def v6Neg : List Nat := [16,16,2,8,8,2]
def v6Mask : Nat := fullMask 6
def v6Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v6Steps : List (Nat × Nat × Nat) := []
def v6W : BT Decor := buildWiresBT 2 v6Base v6Steps
def v6AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(1,3)],[(1,4)],[(3,4),(1,3)],[(3,4),(1,4)]]
def v6Autos : BT (List (Nat × Nat)) := btOfList 3 v6AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Pairs : goodPairs v6G v6Pos v6Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6BaseOk : ∀ x ∈ v6Base, faithful v6Pos v6Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6WOk : btAll (fun x => faithful v6Pos v6Neg x ∧ x.1 < 2^256) v6W := buildWiresBT_faithful v6BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v6G = v6G) v6Autos := btAll_ofList (autos_of (by decide +kernel))
def v6SliceList : List (Option (Nat × Nat)) := []
def v6Slices : BT (Option (Nat × Nat)) := btOfList 1 v6SliceList
def v6Specs : List PoolSpec := []
def v6Pools : BT (Option BoundPool) := buildPoolsBT 1 v6W v6R v6Slices v6Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v6R v6G p.1 p.2) v6Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v6R v6G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v6R v6G c) v6Pools := buildPoolsBT_sound v6SlicesOk
def v6Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v6G (3 - 1) xs.toFinset) v6Empty := trivial
def v6Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Test3_0 : checkNodesBT v6W v6G v6Mask v6Pools v6Autos v6Empty 3 v6Block3_0 = true := by decide +kernel
def v6Nodes3 : List NodeSpec := v6Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Check3 : checkNodesBT v6W v6G v6Mask v6Pools v6Autos v6Empty 3 v6Nodes3 = true := v6Test3_0
def v6Bucket3 : BT (List (List Nat)) := buildBucketsBT v6W v6Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v6G 3 xs.toFinset) v6Bucket3 := buildBucketsBT_sound (by decide) v6Pairs v6WOk v6PoolsOk v6AutosOk v6EmptyOk v6Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bound : Lower v6R v6G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) v6Bucket3Ok (by decide +kernel)
def v7R : List Nat := varsOf 27
def v7G : Nat := 0xaa888800aa888800aa888800aa888800aa888800aa888800aa888800aa888800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bound : Lower v7R v7G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v6Bound
def v8R : List Nat := varsOf 15
def v8G : Nat := 0xea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,10,14)]) (by decide +kernel) v5Bound
def v9R : List Nat := varsOf 23
def v9G : Nat := 0xeaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v4Bound
def v10R : List Nat := varsOf 29
def v10G : Nat := 0xfaaafaa0faaafaa0faaafaa0faaafaa0faaafaa0faaafaa0faaafaa0faaafaa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v1Bound
def v11R : List Nat := varsOf 30
def v11G : Nat := 0xffccfcc0ffccfcc0ffccfcc0ffccfcc0ffccfcc0ffccfcc0ffccfcc0ffccfcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bound : Lower v11R v11G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,2,6)]) (by decide +kernel) v6Bound
def v12R : List Nat := varsOf 31
def v12G : Nat := 0xea88e880ea88e880ea88e880ea88e880ea88e880ea88e880ea88e880ea88e880
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bound : Lower v12R v12G 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,3,19)]) (by decide +kernel) v3Bound
def v13R : List Nat := varsOf 15
def v13G : Nat := 0xe8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v2Bound
def v14R : List Nat := varsOf 43
def v14G : Nat := 0xeecceeccee88ee88eecceeccee88ee88eecceeccee88ee88eecceeccee88ee88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,2,34)]) (by decide +kernel) v5Bound
def v15R : List Nat := varsOf 45
def v15G : Nat := 0xfaf0faf0faa0faa0faf0faf0faa0faa0faf0faf0faa0faa0faf0faf0faa0faa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bound : Lower v15R v15G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,4,36)]) (by decide +kernel) v1Bound
def v16R : List Nat := varsOf 47
def v16G : Nat := 0xe8c0e8c0e880e880e8c0e8c0e880e880e8c0e8c0e880e880e8c0e8c0e880e880
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 8 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,6,38)]) (by decide +kernel) v3Bound
def v17R : List Nat := varsOf 22
def v17G : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
def v17Pos : List Nat := [18,20,6,6,20,18]
def v17Neg : List Nat := [16,16,2,4,4,2]
def v17Mask : Nat := fullMask 6
def v17Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v17Steps : List (Nat × Nat × Nat) := []
def v17W : BT Decor := buildWiresBT 2 v17Base v17Steps
def v17AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(2,4),(1,2)],[(2,4),(1,4)]]
def v17Autos : BT (List (Nat × Nat)) := btOfList 3 v17AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Pairs : goodPairs v17G v17Pos v17Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17BaseOk : ∀ x ∈ v17Base, faithful v17Pos v17Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17WOk : btAll (fun x => faithful v17Pos v17Neg x ∧ x.1 < 2^256) v17W := buildWiresBT_faithful v17BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v17G = v17G) v17Autos := btAll_ofList (autos_of (by decide +kernel))
def v17SliceList : List (Option (Nat × Nat)) := []
def v17Slices : BT (Option (Nat × Nat)) := btOfList 1 v17SliceList
def v17Specs : List PoolSpec := []
def v17Pools : BT (Option BoundPool) := buildPoolsBT 1 v17W v17R v17Slices v17Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v17R v17G p.1 p.2) v17Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v17R v17G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v17R v17G c) v17Pools := buildPoolsBT_sound v17SlicesOk
def v17Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G (3 - 1) xs.toFinset) v17Empty := trivial
def v17Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Test3_0 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Empty 3 v17Block3_0 = true := by decide +kernel
def v17Nodes3 : List NodeSpec := v17Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Check3 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Empty 3 v17Nodes3 = true := v17Test3_0
def v17Bucket3 : BT (List (List Nat)) := buildBucketsBT v17W v17Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G 3 xs.toFinset) v17Bucket3 := buildBucketsBT_sound (by decide) v17Pairs v17WOk v17PoolsOk v17AutosOk v17EmptyOk v17Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,2,18)]) (by decide +kernel) v17Bucket3Ok (by decide +kernel)
def v18R : List Nat := varsOf 23
def v18G : Nat := 0xe8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,18,19)]) (by decide +kernel) v17Bound
def v19R : List Nat := varsOf 35
def v19G : Nat := 0xeeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888
def v19Pos : List Nat := [33,34,3,3,34,33]
def v19Neg : List Nat := [32,32,1,2,2,1]
def v19Mask : Nat := fullMask 6
def v19Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v19Steps : List (Nat × Nat × Nat) := []
def v19W : BT Decor := buildWiresBT 2 v19Base v19Steps
def v19AutoList : List (List (Nat × Nat)) := [[],[(1,5)],[(0,1)],[(0,5)],[(1,5),(0,1)],[(1,5),(0,5)]]
def v19Autos : BT (List (Nat × Nat)) := btOfList 3 v19AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Pairs : goodPairs v19G v19Pos v19Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19BaseOk : ∀ x ∈ v19Base, faithful v19Pos v19Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19WOk : btAll (fun x => faithful v19Pos v19Neg x ∧ x.1 < 2^256) v19W := buildWiresBT_faithful v19BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v19G = v19G) v19Autos := btAll_ofList (autos_of (by decide +kernel))
def v19SliceList : List (Option (Nat × Nat)) := []
def v19Slices : BT (Option (Nat × Nat)) := btOfList 1 v19SliceList
def v19Specs : List PoolSpec := []
def v19Pools : BT (Option BoundPool) := buildPoolsBT 1 v19W v19R v19Slices v19Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v19R v19G p.1 p.2) v19Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v19R v19G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v19R v19G c) v19Pools := buildPoolsBT_sound v19SlicesOk
def v19Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G (3 - 1) xs.toFinset) v19Empty := trivial
def v19Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Test3_0 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Empty 3 v19Block3_0 = true := by decide +kernel
def v19Nodes3 : List NodeSpec := v19Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Check3 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Empty 3 v19Nodes3 = true := v19Test3_0
def v19Bucket3 : BT (List (List Nat)) := buildBucketsBT v19W v19Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G 3 xs.toFinset) v19Bucket3 := buildBucketsBT_sound (by decide) v19Pairs v19WOk v19PoolsOk v19AutosOk v19EmptyOk v19Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,1,33)]) (by decide +kernel) v19Bucket3Ok (by decide +kernel)
def v20R : List Nat := varsOf 39
def v20G : Nat := 0xe8e8e8e888888888e8e8e8e888888888e8e8e8e888888888e8e8e8e888888888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bound : Lower v20R v20G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,33,37)]) (by decide +kernel) v19Bound
def v21R : List Nat := varsOf 51
def v21G : Nat := 0xeeeecccc88888888eeeecccc88888888eeeecccc88888888eeeecccc88888888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bound : Lower v21R v21G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,33,49)]) (by decide +kernel) v19Bound
def v22R : List Nat := varsOf 53
def v22G : Nat := 0xfafaf0f0aaaaa0a0fafaf0f0aaaaa0a0fafaf0f0aaaaa0a0fafaf0f0aaaaa0a0
def v22Pos : List Nat := [17,5,5,49,52,17,49]
def v22Neg : List Nat := [16,1,4,48,48,1,33]
def v22Mask : Nat := fullMask 7
def v22Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,111,98),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,22,4),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,121,25),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,88,88)]
def v22Steps : List (Nat × Nat × Nat) := []
def v22W : BT Decor := buildWiresBT 2 v22Base v22Steps
def v22AutoList : List (List (Nat × Nat)) := [[],[(4,5),(0,2)]]
def v22Autos : BT (List (Nat × Nat)) := btOfList 1 v22AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Pairs : goodPairs v22G v22Pos v22Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22BaseOk : ∀ x ∈ v22Base, faithful v22Pos v22Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22WOk : btAll (fun x => faithful v22Pos v22Neg x ∧ x.1 < 2^256) v22W := buildWiresBT_faithful v22BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v22G = v22G) v22Autos := btAll_ofList (autos_of (by decide +kernel))
def v22SliceList : List (Option (Nat × Nat)) := []
def v22Slices : BT (Option (Nat × Nat)) := btOfList 1 v22SliceList
def v22Specs : List PoolSpec := []
def v22Pools : BT (Option BoundPool) := buildPoolsBT 1 v22W v22R v22Slices v22Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v22R v22G p.1 p.2) v22Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v22R v22G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v22R v22G c) v22Pools := buildPoolsBT_sound v22SlicesOk
def v22Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G (3 - 1) xs.toFinset) v22Empty := trivial
def v22Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Test3_0 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Empty 3 v22Block3_0 = true := by decide +kernel
def v22Nodes3 : List NodeSpec := v22Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Check3 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Empty 3 v22Nodes3 = true := v22Test3_0
def v22Bucket3 : BT (List (List Nat)) := buildBucketsBT v22W v22Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G 3 xs.toFinset) v22Bucket3 := buildBucketsBT_sound (by decide) v22Pairs v22WOk v22PoolsOk v22AutosOk v22EmptyOk v22Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bound : Lower v22R v22G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17),(VAR 5,4,36)]) (by decide +kernel) v22Bucket3Ok (by decide +kernel)
def v23R : List Nat := varsOf 54
def v23G : Nat := 0xfcfcc0c0ccccc0c0fcfcc0c0ccccc0c0fcfcc0c0ccccc0c0fcfcc0c0ccccc0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,20,52)]) (by decide +kernel) v17Bound
def v24R : List Nat := varsOf 55
def v24G : Nat := 0xe8e8c0c088888080e8e8c0c088888080e8e8c0c088888080e8e8c0c088888080
def v24Pos : List Nat := [38,53,7,7,19,38,7,19,38,53,19,53,53]
def v24Neg : List Nat := [36,52,5,6,18,34,3,3,6,21,17,49,37]
def v24Mask : Nat := fullMask 13
def v24Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7902,7876),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1533,504),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7023,4879),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,7826,3602),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,6947,6179)]
def v24Steps : List (Nat × Nat × Nat) := []
def v24W : BT Decor := buildWiresBT 3 v24Base v24Steps
def v24AutoList : List (List (Nat × Nat)) := [[],[(4,5),(0,2)]]
def v24Autos : BT (List (Nat × Nat)) := btOfList 1 v24AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Pairs : goodPairs v24G v24Pos v24Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24BaseOk : ∀ x ∈ v24Base, faithful v24Pos v24Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24WOk : btAll (fun x => faithful v24Pos v24Neg x ∧ x.1 < 2^256) v24W := buildWiresBT_faithful v24BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v24G = v24G) v24Autos := btAll_ofList (autos_of (by decide +kernel))
def v24SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 4,5),some (subcubeFast 0 16,5),some (subcubeFast 0 32,5)]
def v24Slices : BT (Option (Nat × Nat)) := btOfList 2 v24SliceList
def v24Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v24Pools : BT (Option BoundPool) := buildPoolsBT 2 v24W v24R v24Slices v24Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice3 : Slice v24R v24G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice2 : Slice v24R v24G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice1 : Slice v24R v24G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice0 : Slice v24R v24G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v24R v24G p.1 p.2) v24Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v24R v24G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v24Slice0) (forall_cons (fun _ h => by cases h; exact v24Slice1) (forall_cons (fun _ h => by cases h; exact v24Slice2) (forall_cons (fun _ h => by cases h; exact v24Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v24R v24G c) v24Pools := buildPoolsBT_sound v24SlicesOk
def v24Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G (6 - 1) xs.toFinset) v24Empty := trivial
def v24Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test6_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Empty 6 v24Block6_0 = true := by decide +kernel
def v24Nodes6 : List NodeSpec := v24Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check6 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Empty 6 v24Nodes6 = true := v24Test6_0
def v24Bucket6 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 6 xs.toFinset) v24Bucket6 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24EmptyOk v24Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 4,3,19),(VAR 5,6,38)]) (by decide +kernel) v24Bucket6Ok (by decide +kernel)
def v25R : List Nat := varsOf 28
def v25G : Nat := 0xfff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000
def v25Pos : List Nat := [20,24,12,12,24,20]
def v25Neg : List Nat := [16,16,4,8,8,4]
def v25Mask : Nat := fullMask 6
def v25Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v25Steps : List (Nat × Nat × Nat) := []
def v25W : BT Decor := buildWiresBT 2 v25Base v25Steps
def v25AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(3,4),(2,3)],[(3,4),(2,4)]]
def v25Autos : BT (List (Nat × Nat)) := btOfList 3 v25AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Pairs : goodPairs v25G v25Pos v25Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25BaseOk : ∀ x ∈ v25Base, faithful v25Pos v25Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25WOk : btAll (fun x => faithful v25Pos v25Neg x ∧ x.1 < 2^256) v25W := buildWiresBT_faithful v25BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v25G = v25G) v25Autos := btAll_ofList (autos_of (by decide +kernel))
def v25SliceList : List (Option (Nat × Nat)) := []
def v25Slices : BT (Option (Nat × Nat)) := btOfList 1 v25SliceList
def v25Specs : List PoolSpec := []
def v25Pools : BT (Option BoundPool) := buildPoolsBT 1 v25W v25R v25Slices v25Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v25R v25G p.1 p.2) v25Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v25R v25G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v25R v25G c) v25Pools := buildPoolsBT_sound v25SlicesOk
def v25Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v25G (3 - 1) xs.toFinset) v25Empty := trivial
def v25Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Test3_0 : checkNodesBT v25W v25G v25Mask v25Pools v25Autos v25Empty 3 v25Block3_0 = true := by decide +kernel
def v25Nodes3 : List NodeSpec := v25Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Check3 : checkNodesBT v25W v25G v25Mask v25Pools v25Autos v25Empty 3 v25Nodes3 = true := v25Test3_0
def v25Bucket3 : BT (List (List Nat)) := buildBucketsBT v25W v25Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v25G 3 xs.toFinset) v25Bucket3 := buildBucketsBT_sound (by decide) v25Pairs v25WOk v25PoolsOk v25AutosOk v25EmptyOk v25Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bound : Lower v25R v25G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20)]) (by decide +kernel) v25Bucket3Ok (by decide +kernel)
def v26R : List Nat := varsOf 29
def v26G : Nat := 0xaaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,12,13)]) (by decide +kernel) v25Bound
def v27R : List Nat := varsOf 60
def v27G : Nat := 0xfff0f000ff00f000fff0f000ff00f000fff0f000ff00f000fff0f000ff00f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bound : Lower v27R v27G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,20,52)]) (by decide +kernel) v25Bound
def v28R : List Nat := varsOf 61
def v28G : Nat := 0xaaa0a000aa00a000aaa0a000aa00a000aaa0a000aa00a000aaa0a000aa00a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bound : Lower v28R v28G 6 := lift_of (z := 0) (o := 33) (essPairs := [(VAR 0,12,13),(VAR 5,21,53)]) (by decide +kernel) v25Bound
def v29R : List Nat := varsOf 15
def v29G : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bound : Lower v29R v29G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,1,9)]) (by decide +kernel) v4Bound
def v30R : List Nat := varsOf 30
def v30G : Nat := 0xfffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0
def v30Pos : List Nat := [10,12,6,6,12,10,18,24,20,24,18,20]
def v30Neg : List Nat := [8,8,2,4,4,2,2,8,4,16,16,16]
def v30Mask : Nat := fullMask 12
def v30Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,691,131),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,4032,3584)]
def v30Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v30W : BT Decor := buildWiresBT 4 v30Base v30Steps
def v30AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(1,2)],[(1,3)],[(1,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(1,2)],[(2,3),(1,2)],[(2,4),(1,2)],[(2,3),(1,3)],[(3,4),(1,3)],[(2,4),(1,3)],[(2,4),(1,4)],[(3,4),(1,4)],[(2,3),(1,4)],[(3,4),(2,3),(1,2)],[(3,4),(2,4),(1,2)],[(3,4),(2,3),(1,3)],[(3,4),(2,4),(1,3)],[(3,4),(2,4),(1,4)],[(3,4),(2,3),(1,4)]]
def v30Autos : BT (List (Nat × Nat)) := btOfList 5 v30AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Pairs : goodPairs v30G v30Pos v30Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30BaseOk : ∀ x ∈ v30Base, faithful v30Pos v30Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30WOk : btAll (fun x => faithful v30Pos v30Neg x ∧ x.1 < 2^256) v30W := buildWiresBT_faithful v30BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v30G = v30G) v30Autos := btAll_ofList (autos_of (by decide +kernel))
def v30SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4)]
def v30Slices : BT (Option (Nat × Nat)) := btOfList 2 v30SliceList
def v30Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v30Pools : BT (Option BoundPool) := buildPoolsBT 2 v30W v30R v30Slices v30Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice3 : Slice v30R v30G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice2 : Slice v30R v30G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice1 : Slice v30R v30G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice0 : Slice v30R v30G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v30R v30G p.1 p.2) v30Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v30R v30G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v30Slice0) (forall_cons (fun _ h => by cases h; exact v30Slice1) (forall_cons (fun _ h => by cases h; exact v30Slice2) (forall_cons (fun _ h => by cases h; exact v30Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v30R v30G c) v30Pools := buildPoolsBT_sound v30SlicesOk
def v30Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G (3 - 1) xs.toFinset) v30Empty := trivial
def v30Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test3_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Empty 3 v30Block3_0 = true := by decide +kernel
def v30Nodes3 : List NodeSpec := v30Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check3 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Empty 3 v30Nodes3 = true := v30Test3_0
def v30Bucket3 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 3 xs.toFinset) v30Bucket3 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30EmptyOk v30Check3
def v30Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test4_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket3 4 v30Block4_0 = true := by decide +kernel
def v30Nodes4 : List NodeSpec := v30Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check4 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket3 4 v30Nodes4 = true := v30Test4_0
def v30Bucket4 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 4 xs.toFinset) v30Bucket4 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30Bucket3Ok v30Check4
def v30Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test5_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket4 5 v30Block5_0 = true := by decide +kernel
def v30Nodes5 : List NodeSpec := v30Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check5 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket4 5 v30Nodes5 = true := v30Test5_0
def v30Bucket5 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 5 xs.toFinset) v30Bucket5 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30Bucket4Ok v30Check5
def v30Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test6_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket5 6 v30Block6_0 = true := by decide +kernel
def v30Nodes6 : List NodeSpec := v30Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check6 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket5 6 v30Nodes6 = true := v30Test6_0
def v30Bucket6 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 6 xs.toFinset) v30Bucket6 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30Bucket5Ok v30Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) v30Bucket6Ok (by decide +kernel)
def v31R : List Nat := varsOf 31
def v31G : Nat := 0xeae8e8c0eae8e8c0eae8e8c0eae8e8c0eae8e8c0eae8e8c0eae8e8c0eae8e8c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bound : Lower v31R v31G 8 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v30Bound
def v32R : List Nat := varsOf 43
def v32G : Nat := 0xeeeeeeeeee88ee88eeeeeeeeee88ee88eeeeeeeeee88ee88eeeeeeeeee88ee88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bound : Lower v32R v32G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,1,9)]) (by decide +kernel) v19Bound
def v33R : List Nat := varsOf 47
def v33G : Nat := 0xeae8eae8ea88ea88eae8eae8ea88ea88eae8eae8ea88ea88eae8eae8ea88ea88
def v33Pos : List Nat := [9,14,9,13,14,9,37,37,3,37,14,38,3,41,3,35]
def v33Neg : List Nat := [8,12,10,12,6,1,5,36,2,33,10,6,1,33,0,33]
def v33Mask : Nat := fullMask 16
def v33Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xf3ed,0xb260),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xdd12,3348),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3802,2266),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,9279,1039),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xaac0,0xa280)]
def v33Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(2,2,5),(1,3,5),(0,2,6),(3,3,6)]
def v33W : BT Decor := buildWiresBT 4 v33Base v33Steps
def v33AutoList : List (List (Nat × Nat)) := [[]]
def v33Autos : BT (List (Nat × Nat)) := btOfList 1 v33AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Pairs : goodPairs v33G v33Pos v33Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33BaseOk : ∀ x ∈ v33Base, faithful v33Pos v33Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33WOk : btAll (fun x => faithful v33Pos v33Neg x ∧ x.1 < 2^256) v33W := buildWiresBT_faithful v33BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v33G = v33G) v33Autos := btAll_ofList (autos_of (by decide +kernel))
def v33SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 4,5),some (subcubeFast 0 32,5),some (subcubeFast 8 0,5),some (subcubeFast 32 0,5)]
def v33Slices : BT (Option (Nat × Nat)) := btOfList 2 v33SliceList
def v33Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def v33Pools : BT (Option BoundPool) := buildPoolsBT 2 v33W v33R v33Slices v33Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice3 : Slice v33R v33G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice2 : Slice v33R v33G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice1 : Slice v33R v33G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice0 : Slice v33R v33G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v33R v33G p.1 p.2) v33Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v33R v33G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v33Slice0) (forall_cons (fun _ h => by cases h; exact v33Slice1) (forall_cons (fun _ h => by cases h; exact v33Slice2) (forall_cons (fun _ h => by cases h; exact v33Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v33R v33G c) v33Pools := buildPoolsBT_sound v33SlicesOk
def v33Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G (4 - 1) xs.toFinset) v33Empty := trivial
def v33Block4_0 : List NodeSpec := [([0,1,3,4,9],[],[0]),([0,1,2,4,10],[],[0]),([0,1,3,4,11],[],[0]),([0,1,2,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test4_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Empty 4 v33Block4_0 = true := by decide +kernel
def v33Nodes4 : List NodeSpec := v33Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check4 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Empty 4 v33Nodes4 = true := v33Test4_0
def v33Bucket4 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 4 xs.toFinset) v33Bucket4 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33EmptyOk v33Check4
def v33Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,6],[0,1,2,3],[0]),([0,1,2,3,4,7],[],[0]),([0,1,2,3,4,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test5_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket4 5 v33Block5_0 = true := by decide +kernel
def v33Nodes5 : List NodeSpec := v33Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check5 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket4 5 v33Nodes5 = true := v33Test5_0
def v33Bucket5 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 5 xs.toFinset) v33Bucket5 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33Bucket4Ok v33Check5
def v33Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test6_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket5 6 v33Block6_0 = true := by decide +kernel
def v33Nodes6 : List NodeSpec := v33Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check6 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket5 6 v33Nodes6 = true := v33Test6_0
def v33Bucket6 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 6 xs.toFinset) v33Bucket6 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33Bucket5Ok v33Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bound : Lower v33R v33G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,10,14),(VAR 3,1,9),(VAR 5,5,37)]) (by decide +kernel) v33Bucket6Ok (by decide +kernel)
def v34R : List Nat := varsOf 59
def v34G : Nat := 0xeeeeeeccee88ee88eeeeeeccee88ee88eeeeeeccee88ee88eeeeeeccee88ee88
def v34Pos : List Nat := [9,10,34,10,9,25,41,3,26,34,34,3,25,41,49,49,19,19,3]
def v34Neg : List Nat := [8,8,33,2,1,24,40,2,24,2,32,1,17,33,17,33,18,17,0]
def v34Mask : Nat := fullMask 19
def v34Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x7f8f1,0x2f814),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x70f8e,0x10288),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x317b,355),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3d120,0x35120),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xe644,0xa444)]
def v34Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(1,2,5),(1,4,5),(3,2,6),(3,4,6)]
def v34W : BT Decor := buildWiresBT 4 v34Base v34Steps
def v34AutoList : List (List (Nat × Nat)) := [[]]
def v34Autos : BT (List (Nat × Nat)) := btOfList 1 v34AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Pairs : goodPairs v34G v34Pos v34Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34BaseOk : ∀ x ∈ v34Base, faithful v34Pos v34Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34WOk : btAll (fun x => faithful v34Pos v34Neg x ∧ x.1 < 2^256) v34W := buildWiresBT_faithful v34BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v34G = v34G) v34Autos := btAll_ofList (autos_of (by decide +kernel))
def v34SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 16,5),some (subcubeFast 8 0,5),some (subcubeFast 16 0,5),some (subcubeFast 32 16,4)]
def v34Slices : BT (Option (Nat × Nat)) := btOfList 2 v34SliceList
def v34Specs : List PoolSpec := [(1,[]),(0,[]),(2,[]),(3,[])]
def v34Pools : BT (Option BoundPool) := buildPoolsBT 2 v34W v34R v34Slices v34Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Slice3 : Slice v34R v34G (subcubeFast 32 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Slice2 : Slice v34R v34G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Slice1 : Slice v34R v34G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Slice0 : Slice v34R v34G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v34R v34G p.1 p.2) v34Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v34R v34G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v34Slice0) (forall_cons (fun _ h => by cases h; exact v34Slice1) (forall_cons (fun _ h => by cases h; exact v34Slice2) (forall_cons (fun _ h => by cases h; exact v34Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v34R v34G c) v34Pools := buildPoolsBT_sound v34SlicesOk
def v34Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v34G (4 - 1) xs.toFinset) v34Empty := trivial
def v34Block4_0 : List NodeSpec := [([0,1,3,4,9],[],[0]),([0,1,2,3,10],[],[0]),([0,1,3,4,11],[],[0]),([0,1,2,3,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Test4_0 : checkNodesBT v34W v34G v34Mask v34Pools v34Autos v34Empty 4 v34Block4_0 = true := by decide +kernel
def v34Nodes4 : List NodeSpec := v34Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Check4 : checkNodesBT v34W v34G v34Mask v34Pools v34Autos v34Empty 4 v34Nodes4 = true := v34Test4_0
def v34Bucket4 : BT (List (List Nat)) := buildBucketsBT v34W v34Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v34G 4 xs.toFinset) v34Bucket4 := buildBucketsBT_sound (by decide) v34Pairs v34WOk v34PoolsOk v34AutosOk v34EmptyOk v34Check4
def v34Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,6],[0,1,2,3],[0]),([0,1,2,3,4,7],[1,2],[0]),([0,1,2,3,4,8],[1,2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Test5_0 : checkNodesBT v34W v34G v34Mask v34Pools v34Autos v34Bucket4 5 v34Block5_0 = true := by decide +kernel
def v34Nodes5 : List NodeSpec := v34Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Check5 : checkNodesBT v34W v34G v34Mask v34Pools v34Autos v34Bucket4 5 v34Nodes5 = true := v34Test5_0
def v34Bucket5 : BT (List (List Nat)) := buildBucketsBT v34W v34Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v34G 5 xs.toFinset) v34Bucket5 := buildBucketsBT_sound (by decide) v34Pairs v34WOk v34PoolsOk v34AutosOk v34Bucket4Ok v34Check5
def v34Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Test6_0 : checkNodesBT v34W v34G v34Mask v34Pools v34Autos v34Bucket5 6 v34Block6_0 = true := by decide +kernel
def v34Nodes6 : List NodeSpec := v34Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Check6 : checkNodesBT v34W v34G v34Mask v34Pools v34Autos v34Bucket5 6 v34Nodes6 = true := v34Test6_0
def v34Bucket6 : BT (List (List Nat)) := buildBucketsBT v34W v34Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v34G 6 xs.toFinset) v34Bucket6 := buildBucketsBT_sound (by decide) v34Pairs v34WOk v34PoolsOk v34AutosOk v34Bucket5Ok v34Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bound : Lower v34R v34G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 4,33,49),(VAR 5,2,34)]) (by decide +kernel) v34Bucket6Ok (by decide +kernel)
def v35R : List Nat := varsOf 61
def v35G : Nat := 0xfafafaf0faaafaa0fafafaf0faaafaa0fafafaf0faaafaa0fafafaf0faaafaa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bound : Lower v35R v35G 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,1,17),(VAR 5,4,36)]) (by decide +kernel) v1Bound
def v36R : List Nat := varsOf 62
def v36G : Nat := 0xfffcfcc0ffccfcc0fffcfcc0ffccfcc0fffcfcc0ffccfcc0fffcfcc0ffccfcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bound : Lower v36R v36G 8 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,20,52)]) (by decide +kernel) v30Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xeae8e8c0ea88e880eae8e8c0ea88e880eae8e8c0ea88e880eae8e8c0ea88e880
def v0Pos : List Nat := [13,14,25,13,7,13,38,11,25,19,30,53,38,7,14,25,30,45,7,11,45,14,43,19,13,43,25,53,53,25,38,53,11,19,57,19,43,13,25,7,38,39,11,51,23,14,14,38,46,39,30,54,14,51,19,19,51,14,51,38,11,14,29,38,7,7,45,13,45,7,7,57,7,29,54,19,11,7,14,53,53,53,11,29,13,19,11,23,46,54,53,38,25,13,27,7,57,53,19,53,38,54,23,13,39,27,43,62,54,62,45,53,38]
def v0Neg : List Nat := [12,12,26,9,3,5,36,3,9,3,28,21,6,4,10,21,26,41,6,10,37,6,42,18,1,35,17,37,52,24,37,49,9,21,49,17,41,21,1,5,34,37,1,49,21,8,4,44,44,35,22,52,28,35,22,26,50,3,58,35,26,26,9,42,12,37,44,37,5,22,18,41,1,28,22,16,8,2,5,60,50,56,5,21,28,1,2,22,42,50,48,4,16,4,26,21,56,33,2,36,32,60,17,44,6,17,33,60,58,58,33,20,50]
def v0Mask : Nat := fullMask 113
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xc7cff4ffbbff55e21effbfdeabbd,0x4642802c419a4a221effcf128bb8),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x13f74cbe47d63bfffff9b42ed76d2,0x1310443c12460bfe6010002ed5294),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1f9faaf9be77fea1ff3a0d9377c7b,0x89a8a89cc63f005dd2a25834bc63),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6e81715c529c72156475277bc5af,0x38a141129285f491a011204b450f),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xba6f56ab8e8045ec184ebc818f04,0x1ba61d69b8e6035dc182eb4818c04),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1fd3b0f0384948d2b8b14da521840,0x17cbb0703808e8d2b8b14da520040)]
def v0Steps : List (Nat × Nat × Nat) := [(0,0,1),(2,0,1),(0,1,2),(1,1,2),(2,1,2),(3,1,2),(0,1,3),(1,1,3),(2,1,3),(3,1,3),(1,1,4),(2,1,4),(0,2,3),(1,2,3),(0,1,19),(3,1,19),(2,2,3),(3,2,3),(1,2,4),(2,2,4),(3,2,4),(0,2,5),(2,2,5),(0,2,6),(1,2,6),(2,2,6),(0,2,7),(2,2,7),(0,3,4),(1,3,4),(2,3,4),(3,3,4),(1,3,5),(3,3,5),(1,3,6),(2,3,6),(3,3,6),(1,3,7),(3,3,7),(1,4,6),(2,5,6),(0,6,19),(3,6,19),(0,7,19),(3,7,19),(0,1,22),(1,1,22),(2,1,22),(3,1,22),(0,5,22),(3,5,22),(1,6,22),(0,0,2),(2,0,2),(0,0,3),(2,0,3),(0,0,4),(2,0,4),(2,0,8),(0,0,35),(0,2,65),(2,2,65),(1,3,8),(2,3,8),(1,4,8),(2,4,8),(0,6,65),(3,6,65),(1,8,65),(0,2,74),(1,3,74),(3,3,74),(3,8,65),(0,2,35),(3,6,35),(2,0,80),(3,8,35),(2,0,36),(2,2,36),(1,6,36),(1,8,36),(0,0,9),(0,0,40),(3,3,9),(2,5,40),(0,0,89),(1,2,89),(2,0,11),(1,3,11),(2,3,11),(1,6,11),(1,11,65),(3,11,65),(3,11,35),(2,0,41),(0,0,45),(3,3,45),(0,0,94),(0,2,94),(0,2,13),(3,2,13),(1,3,31),(2,2,15),(1,15,31),(2,0,109),(1,6,15),(0,2,16),(3,3,16),(0,0,113),(2,0,18),(1,1,18),(2,1,18),(1,4,18),(0,0,118),(0,1,119),(1,1,119),(3,3,121),(3,6,119),(3,119,121),(2,0,120),(2,2,120),(2,118,120),(2,0,127),(1,6,18),(0,0,129),(0,0,19),(1,1,131),(1,3,131),(3,3,131),(1,3,132),(3,3,132),(3,131,132),(1,3,137),(2,2,39),(1,6,39),(0,40,131),(1,40,131),(1,6,21),(2,19,31),(1,1,144),(1,3,144),(3,31,40),(2,19,39),(0,19,46),(2,0,47),(2,0,22),(3,3,30),(0,0,57),(2,0,23),(0,0,145),(2,1,23),(2,46,147),(1,3,27),(0,0,24),(0,1,159),(1,1,159),(1,3,159),(3,3,159),(3,3,161),(1,4,159),(3,6,159),(3,159,161),(0,1,24),(3,1,24),(2,0,169),(1,6,169),(3,3,24),(2,24,31),(1,1,173),(3,6,24),(2,0,160),(1,3,160),(2,0,25),(1,1,25),(2,1,25),(1,3,25),(1,6,25),(0,0,182),(0,0,158),(0,1,158),(3,1,158),(0,2,158),(0,6,158),(1,6,158),(3,6,158),(1,6,27),(0,3,191),(2,3,191),(3,3,191),(2,6,27),(3,4,189),(2,0,190),(1,27,41),(1,4,185),(2,1,184),(2,0,185),(1,4,192),(2,1,29),(1,1,65),(2,1,65),(1,29,65),(0,1,35),(3,1,35),(3,29,35),(2,0,209),(1,1,36),(2,1,36),(3,31,35),(2,0,213),(1,40,65),(2,0,72),(0,0,85),(1,4,139),(1,6,139),(1,1,88),(0,2,88),(1,2,88),(2,2,88),(3,2,88),(1,4,88),(3,4,88),(2,5,88),(2,0,42),(2,1,42),(3,7,35),(2,2,115),(3,7,118),(3,7,24),(3,7,158),(1,1,32),(3,33,35),(1,1,44),(2,3,58),(2,4,58),(1,58,208),(2,35,58),(1,36,58),(2,0,10),(1,3,10),(1,10,39),(1,10,58),(3,1,133),(2,0,12),(2,2,12),(1,4,12),(0,0,250),(0,2,251),(2,2,251),(1,12,58),(1,27,88),(1,1,255),(3,1,255),(3,4,255),(3,4,222),(1,1,238),(2,2,227),(1,4,105),(2,13,58),(1,44,58),(2,13,203),(2,133,203),(2,0,105),(1,4,221),(1,14,58),(0,2,101),(2,2,101),(2,16,58),(1,1,272),(2,0,17),(2,2,17),(1,3,17),(1,17,58),(1,1,63),(2,1,63),(1,2,63),(2,2,63),(1,3,63),(2,3,63),(2,5,63),(0,38,235),(3,1,165),(1,23,203),(1,26,203),(1,1,34),(1,34,203),(2,35,203),(3,58,211),(1,1,59),(2,1,59),(1,3,59),(2,13,59),(1,39,59),(2,1,60),(2,2,60),(1,8,60),(1,11,60),(1,27,60),(1,27,298),(3,27,303),(0,1,302),(0,0,70),(0,61,70),(1,12,27),(0,0,308),(2,0,308),(2,24,229),(1,8,62),(0,3,312),(2,0,313),(2,3,312),(1,3,206),(1,12,62),(0,2,317),(2,2,317),(1,62,221),(0,88,320),(3,62,222),(1,18,62),(0,1,323),(1,1,323),(2,1,323),(3,1,323),(3,62,132),(1,8,63),(1,12,63),(1,27,63),(2,13,63),(1,63,105),(1,39,63),(2,2,284),(1,3,284),(1,1,332),(1,3,332),(3,3,278),(1,18,63),(1,5,110),(3,1,280),(1,63,139),(3,8,9),(1,3,344),(3,3,344),(1,8,15),(3,8,158),(1,1,187),(2,1,187),(2,9,14),(0,9,38),(2,9,39),(1,10,187),(3,10,38),(3,11,158),(3,12,13),(0,2,357),(1,12,28),(2,0,321),(2,24,88),(3,221,222),(2,13,159),(0,13,24),(1,88,187),(2,13,187),(3,14,16),(3,14,24),(2,0,368),(1,14,187),(0,100,158),(2,0,371),(3,15,158),(1,15,27),(1,15,28),(2,16,28),(0,16,38),(3,47,132),(2,38,110),(3,160,161),(2,38,170),(0,24,38),(1,28,36),(3,72,204),(2,38,81)]
def v0W : BT Decor := buildWiresBT 9 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[]]
def v0Autos : BT (List (Nat × Nat)) := btOfList 1 v0AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Pairs : goodPairs v0G v0Pos v0Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0BaseOk : ∀ x ∈ v0Base, faithful v0Pos v0Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0WOk : btAll (fun x => faithful v0Pos v0Neg x ∧ x.1 < 2^256) v0W := buildWiresBT_faithful v0BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v0G = v0G) v0Autos := btAll_ofList (autos_of (by decide +kernel))
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,8),some (subcubeFast 0 2,6),some (subcubeFast 0 4,7),some (subcubeFast 0 16,7),some (subcubeFast 0 20,5),some (subcubeFast 0 32,8),some (subcubeFast 0 33,7),some (subcubeFast 0 40,5),some (subcubeFast 0 48,5),some (subcubeFast 2 0,6),some (subcubeFast 2 1,5),some (subcubeFast 2 32,5),some (subcubeFast 2 33,4),some (subcubeFast 4 32,5),some (subcubeFast 4 33,4),some (subcubeFast 8 0,7),some (subcubeFast 8 1,5),some (subcubeFast 8 2,4),some (subcubeFast 8 4,5),some (subcubeFast 8 16,5),some (subcubeFast 8 20,4),some (subcubeFast 8 32,5),some (subcubeFast 8 33,4),some (subcubeFast 8 48,4),some (subcubeFast 16 0,8),some (subcubeFast 16 2,5),some (subcubeFast 16 4,5),some (subcubeFast 16 32,5),some (subcubeFast 16 33,4),some (subcubeFast 16 40,4),some (subcubeFast 32 0,8),some (subcubeFast 32 1,5),some (subcubeFast 32 2,5),some (subcubeFast 32 8,5),some (subcubeFast 32 16,5),some (subcubeFast 32 20,4),some (subcubeFast 36 0,5),some (subcubeFast 36 1,4),some (subcubeFast 48 0,7),some (subcubeFast 48 1,4),some (subcubeFast 48 2,4)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 6 v0SliceList
def v0Specs : List PoolSpec := [(0,[]),(9,[]),(1,[]),(24,[(0,0,1),(2,0,1)]),(30,[(0,0,1),(2,0,1)]),(5,[(0,0,1),(2,0,1)]),(17,[]),(0,[(1,2,3)]),(10,[]),(0,[(2,2,3)]),(25,[]),(32,[]),(6,[]),(0,[(0,1,2)]),(13,[(0,0,1)]),(2,[(0,0,1)]),(24,[(0,0,1),(0,1,2)]),(14,[]),(30,[(0,0,1),(0,1,2)]),(5,[(0,0,1),(0,1,2)]),(6,[(0,1,2)]),(2,[]),(0,[(1,3,4)]),(0,[(2,3,4)]),(37,[]),(0,[(1,1,2)]),(13,[]),(6,[(1,1,2)]),(15,[(1,1,2)]),(15,[(0,0,1)]),(7,[]),(30,[(0,0,1),(1,3,6)]),(5,[(0,0,1),(1,3,6)]),(5,[(1,1,2)]),(30,[(1,1,2)]),(16,[]),(5,[(1,1,2),(3,3,9)]),(30,[(1,1,2),(3,3,9)]),(30,[(0,0,1)]),(5,[(0,0,1)]),(18,[]),(15,[]),(24,[(1,1,2)]),(3,[(1,1,2)]),(24,[(0,0,1)]),(3,[(0,0,1)]),(0,[(3,1,2)]),(24,[(0,0,1),(3,1,2)]),(30,[(0,0,1),(3,1,2)]),(5,[(0,0,1),(3,1,2)]),(6,[(3,1,2)]),(24,[(3,1,2),(0,0,1)]),(0,[(3,1,2),(1,6,11)]),(6,[(3,1,2),(1,6,11)]),(15,[(3,1,2)]),(5,[(3,1,2)]),(30,[(3,1,2)]),(5,[(3,1,2),(1,3,11)]),(30,[(3,1,2),(1,3,11)]),(24,[(3,1,2)]),(3,[(3,1,2)]),(24,[]),(3,[]),(30,[]),(5,[]),(0,[(1,1,3)]),(6,[(1,1,3)]),(2,[(1,1,3)]),(30,[(1,1,3)]),(5,[(1,1,3)]),(24,[(1,1,3)]),(3,[(1,1,3)]),(0,[(3,1,3)]),(30,[(0,0,1),(3,1,3)]),(6,[(3,1,3)]),(2,[(3,1,3)]),(5,[(0,0,1),(2,2,6)]),(30,[(0,0,1),(2,2,6)]),(30,[(3,1,3)]),(5,[(3,1,3)]),(24,[(3,1,3)]),(3,[(3,1,3)]),(0,[(3,1,3),(1,6,15)]),(6,[(3,1,3),(1,6,15)]),(0,[(1,1,4)]),(38,[(0,0,1)]),(6,[(1,1,4)]),(2,[(1,1,4)]),(3,[(0,0,1),(2,2,6)]),(30,[(1,1,4)]),(5,[(1,1,4)]),(28,[]),(15,[(1,1,4)]),(29,[]),(5,[(1,1,4),(3,3,16)]),(30,[(1,1,4),(3,3,16)]),(19,[]),(0,[(0,2,3)]),(6,[(0,2,3)]),(24,[(0,2,3)]),(3,[(0,2,3)]),(0,[(0,2,3),(1,4,18)]),(13,[(0,0,1),(0,0,118)]),(6,[(0,2,3),(1,4,18)]),(15,[(0,0,1),(0,0,118)]),(2,[(1,4,18)]),(7,[(1,4,18)]),(30,[(0,2,3),(1,4,18)]),(5,[(0,2,3),(1,4,18)]),(30,[(0,2,3)]),(5,[(0,2,3)]),(0,[(0,2,3),(1,6,18)]),(2,[(0,0,1),(1,6,18)]),(6,[(0,2,3),(1,6,18)]),(6,[(1,2,3)]),(2,[(3,3,5)]),(24,[(1,2,3),(0,0,19)]),(2,[(0,0,1),(2,5,6)]),(0,[(1,2,3),(3,1,19)]),(6,[(1,2,3),(3,1,19)]),(24,[(1,2,3),(3,1,19)]),(0,[(1,2,3),(2,2,6)]),(6,[(1,2,3),(2,2,6)]),(36,[]),(0,[(3,3,5)]),(9,[(3,3,5)]),(22,[]),(11,[]),(21,[]),(30,[(1,2,3)]),(2,[(0,0,1),(1,3,6)]),(6,[(1,2,3),(1,3,6)]),(33,[]),(2,[(0,0,1),(2,3,6)]),(6,[(1,2,3),(2,3,6)]),(24,[(1,2,3)]),(3,[(1,2,3)]),(5,[(1,2,3)]),(0,[(2,5,6)]),(0,[(1,2,3),(3,6,19)]),(6,[(1,2,3),(3,6,19)]),(6,[(2,2,3)]),(6,[(2,2,3),(1,2,6)]),(35,[]),(24,[(2,2,3)]),(3,[(2,2,3)]),(30,[(2,2,3)]),(5,[(2,2,3)]),(6,[(2,2,3),(1,6,22)]),(0,[(3,2,3)]),(4,[]),(6,[(3,2,3)]),(0,[(3,2,3),(1,3,6)]),(3,[(0,0,1),(1,3,6)]),(6,[(3,2,3),(1,3,6)]),(24,[(3,2,3)]),(3,[(3,2,3)]),(30,[(3,2,3)]),(5,[(3,2,3)]),(15,[(0,0,1),(2,5,6)]),(0,[(1,2,4)]),(24,[(0,0,1),(0,0,24)]),(6,[(1,2,4)]),(38,[(0,0,1),(0,0,24)]),(15,[(1,2,4),(0,0,24)]),(30,[(0,0,1),(1,2,4),(0,0,24)]),(0,[(1,2,4),(3,1,24)]),(24,[(0,0,1),(3,1,24)]),(6,[(1,2,4),(3,1,24)]),(38,[(0,0,1),(3,1,24)]),(15,[(1,2,4),(3,1,24)]),(0,[(1,2,4),(2,2,6)]),(24,[(0,0,1),(2,2,6)]),(6,[(1,2,4),(2,2,6)]),(38,[(0,0,1),(2,2,6)]),(30,[(1,2,4),(0,0,1),(2,2,6)]),(15,[(1,2,4)]),(24,[(3,3,24)]),(5,[(1,2,4),(3,3,24)]),(30,[(1,2,4),(3,3,24)]),(30,[(0,0,1),(1,2,4)]),(30,[(1,2,4)]),(5,[(1,2,4)]),(2,[(0,1,159)]),(0,[(1,2,4),(3,6,24)]),(24,[(0,0,1),(3,6,24)]),(6,[(1,2,4),(3,6,24)]),(38,[(0,0,1),(3,6,24)]),(0,[(2,2,4)]),(6,[(2,2,4)]),(6,[(2,2,4),(1,2,6)]),(38,[(0,0,1),(1,2,6)]),(3,[(0,0,1),(1,2,6)]),(15,[(2,2,4)]),(2,[(1,3,25)]),(5,[(2,2,4),(1,3,25)]),(30,[(2,2,4),(1,3,25)]),(30,[(2,2,4)]),(5,[(2,2,4)]),(26,[]),(6,[(2,2,4),(1,6,25)]),(38,[(0,0,1),(1,6,25)]),(0,[(0,2,5)]),(9,[(0,2,5)]),(24,[(0,0,1),(0,2,5)]),(15,[(0,2,5)]),(2,[(0,0,1),(1,6,27)]),(31,[]),(30,[(0,0,1),(2,3,6)]),(0,[(0,2,5),(1,3,27)]),(0,[(0,2,5),(1,3,27),(3,1,158)]),(2,[(1,3,27)]),(24,[(0,2,5),(1,3,27)]),(3,[(0,2,5),(1,3,27)]),(0,[(0,2,5),(1,3,27),(3,6,158)]),(38,[(0,0,1),(3,6,158)]),(24,[(0,2,5)]),(3,[(0,2,5)]),(0,[(0,2,5),(1,6,27)]),(24,[(0,0,1),(0,2,5),(1,6,27)]),(6,[(1,6,27)]),(5,[(0,0,1),(1,6,27)]),(1,[(0,2,5)]),(0,[(0,2,5),(2,6,27)]),(10,[(0,2,5)]),(5,[(0,0,1),(2,6,27)]),(0,[(0,2,6)]),(24,[(0,0,1),(0,2,6)]),(30,[(0,0,1),(0,2,6)]),(5,[(0,0,1),(0,2,6)]),(6,[(0,2,6)]),(5,[(1,3,4),(0,0,35)]),(5,[(1,3,4)]),(30,[(1,3,4)]),(5,[(2,3,4)]),(30,[(2,3,4)]),(2,[(0,0,1),(1,3,144)]),(0,[(1,2,6)]),(6,[(1,2,6)]),(0,[(3,3,5),(1,6,39)]),(30,[(0,0,1),(1,2,6)]),(0,[(1,3,6)]),(5,[(0,0,1),(1,2,6)]),(6,[(1,2,6),(3,3,30)]),(24,[(0,0,1),(1,2,6)]),(0,[(2,2,6)]),(6,[(2,2,6)]),(5,[(0,0,1),(2,3,6)]),(6,[(2,2,6),(1,3,31)]),(30,[(0,0,1),(1,4,6)]),(5,[(0,0,1),(1,4,6)]),(24,[(0,0,1),(0,0,35)]),(0,[(1,3,4),(1,1,65)]),(38,[(0,0,1),(0,0,35)]),(6,[(1,3,4)]),(24,[(0,0,1),(1,3,6),(0,0,35)]),(6,[(1,3,6),(1,3,4)]),(38,[(0,0,1),(1,3,6),(0,0,35)]),(6,[(2,3,6),(1,3,4)]),(2,[(1,3,4)]),(24,[(0,0,1),(1,3,6)]),(6,[(1,3,4),(1,3,6)]),(38,[(0,0,1),(1,3,6)]),(3,[(0,0,1),(2,3,6)]),(24,[(0,0,1),(2,3,6)]),(6,[(1,3,4),(2,3,6)]),(38,[(0,0,1),(2,3,6)]),(0,[(1,3,4),(3,6,35)]),(24,[(0,0,1),(3,6,35)]),(38,[(0,0,1),(3,6,35)]),(6,[(1,3,4),(3,6,35)]),(6,[(2,3,4)]),(2,[(2,3,4)]),(6,[(2,3,4),(1,3,6)]),(6,[(2,3,4),(1,6,36)]),(38,[(0,0,1),(1,6,36)]),(24,[(0,0,1),(3,3,5)]),(0,[(3,3,5),(2,2,39)]),(15,[(2,2,39)]),(24,[(3,3,5),(2,2,39)]),(3,[(3,3,5),(2,2,39)]),(24,[(3,3,5)]),(3,[(3,3,5)]),(15,[(0,0,1),(1,6,39)]),(6,[(1,6,39)]),(24,[(0,0,1),(3,3,5),(1,6,39)]),(5,[(0,0,1),(1,6,39)]),(6,[(1,3,6)]),(9,[(2,5,40)]),(15,[(0,0,1),(2,5,40)]),(0,[(2,3,6)]),(6,[(2,3,6)]),(0,[(2,3,6),(2,5,6)]),(1,[(2,5,6)]),(24,[(0,0,1),(2,5,6)]),(3,[(0,0,1),(2,5,6)]),(0,[(3,3,6)]),(24,[(0,0,1),(3,3,6)]),(30,[(0,0,1),(3,3,6)]),(5,[(0,0,1),(3,3,6)]),(6,[(3,3,6)]),(0,[(1,4,6)]),(6,[(1,4,6)]),(6,[(1,4,6),(3,3,45)]),(38,[(0,0,1),(3,3,45)]),(34,[]),(13,[(2,0,1)]),(2,[(2,0,1)]),(24,[(2,0,1),(0,1,2)]),(30,[(2,0,1),(0,1,2)]),(5,[(2,0,1),(0,1,2)]),(24,[(2,0,1),(3,1,2)]),(30,[(2,0,1),(3,1,2)]),(5,[(2,0,1),(3,1,2)]),(24,[(2,0,1)]),(30,[(2,0,1)]),(5,[(2,0,1)]),(15,[(2,0,1)]),(3,[(2,0,1)]),(10,[(3,3,5)]),(1,[(3,3,5)]),(38,[(2,0,1)]),(30,[(2,0,1),(1,2,4)]),(24,[(2,0,1),(0,2,5)]),(1,[(0,2,5),(1,3,27)]),(0,[(0,2,7)]),(24,[(2,0,1),(0,2,7)]),(30,[(2,0,1),(0,2,7)]),(5,[(2,0,1),(0,2,7)]),(6,[(0,2,7)]),(0,[(2,2,7)]),(24,[(2,0,1),(2,2,7)]),(30,[(2,0,1),(2,2,7)]),(5,[(2,0,1),(2,2,7)]),(6,[(2,2,7)]),(24,[(2,0,1),(3,3,5)]),(0,[(1,3,7)]),(24,[(2,0,1),(1,3,7)]),(30,[(2,0,1),(1,3,7)]),(5,[(2,0,1),(1,3,7)]),(6,[(1,3,7)]),(0,[(3,3,7)]),(24,[(2,0,1),(3,3,7)]),(30,[(2,0,1),(3,3,7)]),(5,[(2,0,1),(3,3,7)]),(6,[(3,3,7)]),(9,[(0,0,2)]),(24,[(0,1,2),(0,0,2)]),(30,[(0,1,2),(0,0,2)]),(5,[(0,1,2),(0,0,2)]),(0,[(2,1,2)]),(24,[(2,1,2),(0,0,2)]),(30,[(2,1,2),(0,0,2)]),(5,[(2,1,2),(0,0,2)]),(6,[(2,1,2)]),(0,[(2,1,2),(3,3,5)]),(0,[(2,1,2),(1,10,58)]),(6,[(2,1,2),(1,10,58)]),(0,[(0,1,3)]),(2,[(0,1,3)]),(15,[(0,0,2)]),(6,[(0,1,3)]),(24,[(0,0,2)]),(0,[(0,1,3),(1,4,12)]),(2,[(0,1,3),(1,4,12)]),(9,[(0,0,2),(0,0,250)]),(6,[(0,1,3),(1,4,12)]),(15,[(0,0,2),(0,0,250)]),(3,[(0,0,2)]),(1,[(1,4,12)]),(7,[(1,4,12)]),(30,[(0,1,3),(1,4,12)]),(5,[(0,1,3),(1,4,12)]),(24,[(0,1,3)]),(3,[(0,1,3)]),(30,[(0,0,2)]),(5,[(0,0,2)]),(30,[(0,1,3)]),(5,[(0,1,3)]),(0,[(0,1,3),(1,12,58)]),(2,[(0,1,3),(1,12,58)]),(6,[(0,1,3),(1,12,58)]),(24,[(0,0,1),(1,3,6),(0,0,40)]),(30,[(0,0,1),(1,3,6),(0,0,40)]),(12,[]),(1,[(2,5,88)]),(15,[(0,0,19)]),(0,[(1,1,3),(0,2,13)]),(0,[(1,1,3),(3,2,13)]),(0,[(1,1,3),(2,13,58)]),(6,[(1,1,3),(2,13,58)]),(0,[(2,1,3)]),(2,[(2,1,3)]),(6,[(2,1,3)]),(24,[(2,1,3)]),(3,[(2,1,3)]),(30,[(2,1,3)]),(5,[(2,1,3)]),(0,[(2,1,3),(1,14,58)]),(6,[(2,1,3),(1,14,58)]),(0,[(3,1,3),(1,2,3)]),(6,[(3,1,3),(1,2,3)]),(24,[(0,0,2),(0,0,1)]),(38,[(0,0,2),(0,0,1)]),(38,[(0,0,2)]),(20,[]),(0,[(1,1,4),(2,16,58)]),(38,[(0,0,2),(2,16,58)]),(6,[(1,1,4),(2,16,58)]),(24,[(0,0,2),(2,16,58)]),(0,[(2,1,4)]),(2,[(2,1,4)]),(6,[(2,1,4)]),(15,[(2,1,4)]),(30,[(2,1,4)]),(5,[(2,1,4)]),(0,[(0,2,7),(1,1,32)]),(6,[(0,2,7),(1,1,32)]),(30,[(2,0,3)]),(5,[(2,0,3)]),(2,[(2,0,4)]),(1,[(2,0,4)]),(32,[(2,0,4)]),(15,[(2,0,4)]),(7,[(2,0,4)]),(30,[(2,0,4)]),(5,[(2,0,4)]),(0,[(2,2,5)]),(1,[(2,2,5)]),(0,[(1,2,3),(3,3,5),(2,19,39)]),(15,[(2,19,39)]),(15,[(2,2,5)]),(24,[(2,2,5)]),(3,[(2,2,5)]),(2,[(1,3,5)]),(0,[(1,3,5)]),(1,[(1,3,5)]),(24,[(1,3,5)]),(3,[(1,3,5)]),(24,[(0,0,24)]),(38,[(0,0,24)]),(0,[(0,2,6),(2,1,29)]),(6,[(0,2,6),(2,1,29)]),(24,[(0,2,5),(0,0,2)]),(15,[(0,0,2),(0,2,5)]),(6,[(1,3,27)]),(5,[(1,3,27)]),(16,[(0,2,5)]),(24,[(0,0,2),(0,0,35)]),(2,[(1,3,4),(0,0,35)]),(38,[(0,0,2),(0,0,35)]),(24,[(3,1,35)]),(0,[(1,3,4),(2,35,58)]),(24,[(0,0,2),(2,35,58)]),(38,[(0,0,2),(2,35,58)]),(6,[(1,3,4),(2,35,58)]),(24,[(3,3,5),(0,0,2)]),(2,[(1,3,131)]),(0,[(2,3,58)]),(2,[(2,3,58)]),(6,[(2,3,58)]),(24,[(0,0,2),(2,3,58)]),(30,[(0,0,2),(2,3,58)]),(5,[(0,0,2),(2,3,58)]),(0,[(1,2,3),(3,3,131)]),(2,[(3,3,131)]),(6,[(1,2,3),(3,3,131)]),(2,[(1,4,159)]),(9,[(2,0,2)]),(24,[(0,1,2),(2,0,2)]),(30,[(0,1,2),(2,0,2)]),(5,[(0,1,2),(2,0,2)]),(5,[(2,0,2)]),(30,[(2,0,2)]),(15,[(2,0,2)]),(30,[(1,1,3),(0,2,13)]),(24,[(2,0,2)]),(3,[(2,0,2)]),(0,[(1,1,59)]),(24,[(2,0,2),(1,1,59)]),(30,[(2,0,2),(1,1,59)]),(5,[(2,0,2),(1,1,59)]),(6,[(1,1,59)]),(0,[(2,1,59)]),(24,[(2,0,2),(2,1,59)]),(30,[(2,0,2),(2,1,59)]),(5,[(2,0,2),(2,1,59)]),(6,[(2,1,59)]),(24,[(3,3,5),(2,0,2)]),(38,[(2,0,2)]),(0,[(3,3,5),(1,39,59)]),(15,[(2,0,2),(1,39,59)]),(24,[(3,3,5),(2,0,2),(1,39,59)]),(5,[(2,0,2),(1,39,59)]),(0,[(1,3,59)]),(24,[(2,0,2),(1,3,59)]),(30,[(2,0,2),(1,3,59)]),(5,[(2,0,2),(1,3,59)]),(6,[(1,3,59)]),(15,[(0,1,2)]),(2,[(0,0,3)]),(9,[(0,0,3)]),(13,[(0,0,3)]),(5,[(0,1,2),(0,0,3)]),(24,[(0,0,3)]),(3,[(0,0,3)]),(24,[(0,1,2)]),(3,[(0,1,2)]),(30,[(0,0,3)]),(5,[(0,0,3)]),(30,[(0,1,2)]),(5,[(0,1,2)]),(0,[(0,1,2),(1,8,60)]),(2,[(0,0,3),(1,8,60)]),(6,[(0,1,2),(1,8,60)]),(5,[(0,1,2),(0,0,3),(1,8,60)]),(5,[(3,1,2),(0,0,3)]),(0,[(3,1,2),(1,3,11)]),(6,[(3,1,2),(1,3,11)]),(0,[(3,1,2),(1,11,60)]),(2,[(0,0,3),(1,11,60)]),(6,[(3,1,2),(1,11,60)]),(24,[(2,1,3),(0,0,3)]),(30,[(2,1,3),(0,0,3)]),(5,[(2,1,3),(0,0,3)]),(0,[(2,1,3),(0,2,5)]),(0,[(2,1,60)]),(24,[(0,0,3),(2,1,60)]),(30,[(0,0,3),(2,1,60)]),(5,[(0,0,3),(2,1,60)]),(0,[(0,2,5),(2,1,60)]),(2,[(0,0,3),(2,1,60)]),(38,[(0,0,3),(2,1,60)]),(6,[(2,1,60)]),(24,[(2,2,3),(0,0,3)]),(30,[(2,2,3),(0,0,3)]),(5,[(2,2,3),(0,0,3)]),(24,[(0,2,5),(0,0,3)]),(38,[(0,0,3)]),(2,[(0,0,3),(1,3,27)]),(24,[(0,0,3),(0,2,5),(1,3,27)]),(19,[(0,2,5)]),(5,[(0,0,3),(1,3,27)]),(0,[(0,2,5),(1,27,60)]),(2,[(0,0,3),(1,27,60)]),(24,[(0,2,5),(0,0,3),(1,27,60)]),(5,[(0,0,3),(1,27,60)]),(6,[(1,27,60)]),(0,[(2,2,60)]),(24,[(0,0,3),(2,2,60)]),(30,[(0,0,3),(2,2,60)]),(5,[(0,0,3),(2,2,60)]),(6,[(2,2,60)]),(9,[(2,0,3)]),(13,[(2,0,3)]),(5,[(2,0,3),(0,1,2),(2,0,8)]),(5,[(0,1,2),(2,0,8)]),(2,[(2,0,3)]),(5,[(0,1,2),(2,0,3)]),(24,[(2,0,3)]),(15,[(0,1,2),(1,4,8)]),(0,[(0,1,2),(1,4,8)]),(3,[(2,0,3)]),(1,[(1,4,8)]),(6,[(0,1,2),(1,4,8)]),(2,[(1,4,8)]),(5,[(2,0,3),(0,1,2),(1,4,8)]),(30,[(0,1,2),(1,4,8)]),(5,[(0,1,2),(1,4,8)]),(5,[(1,1,2),(2,0,3)]),(15,[(2,1,2)]),(5,[(2,1,2),(2,0,3)]),(24,[(2,1,2)]),(3,[(2,1,2)]),(30,[(2,1,2)]),(5,[(2,1,2)]),(5,[(3,1,2),(2,0,3)]),(24,[(0,1,3),(2,0,3)]),(30,[(0,1,3),(2,0,3)]),(5,[(0,1,3),(2,0,3)]),(0,[(0,1,3),(0,2,5)]),(0,[(0,1,3),(0,2,5),(1,12,27)]),(1,[(0,2,5),(1,12,27)]),(24,[(2,1,3),(2,0,3)]),(30,[(2,1,3),(2,0,3)]),(5,[(2,1,3),(2,0,3)]),(38,[(2,0,3)]),(5,[(1,1,4),(2,0,3)]),(5,[(2,1,4),(2,0,3)]),(0,[(3,3,7),(1,1,44)]),(6,[(3,3,7),(1,1,44)]),(0,[(3,3,6),(2,1,42)]),(6,[(3,3,6),(2,1,42)]),(24,[(0,2,3),(2,0,3)]),(30,[(0,2,3),(2,0,3)]),(5,[(0,2,3),(2,0,3)]),(24,[(2,2,3),(2,0,3)]),(30,[(2,2,3),(2,0,3)]),(5,[(2,2,3),(2,0,3)]),(24,[(3,1,24)]),(5,[(1,2,4),(2,0,3)]),(30,[(1,2,4),(2,0,3)]),(6,[(2,2,4),(1,1,25)]),(5,[(2,2,4),(2,0,3)]),(24,[(0,2,5),(2,0,3)]),(2,[(2,0,3),(1,3,27)]),(24,[(2,0,3),(0,2,5),(1,3,27)]),(5,[(2,0,3),(1,3,27)]),(2,[(2,0,18)]),(15,[(2,2,115)]),(24,[(3,3,5),(2,0,3)]),(2,[(0,0,4)]),(9,[(0,0,4)]),(30,[(0,1,2),(0,0,4)]),(5,[(0,1,2),(0,0,4)]),(13,[(0,0,4)]),(38,[(0,1,2)]),(15,[(0,0,4)]),(30,[(0,0,4)]),(5,[(0,0,4)]),(0,[(0,1,2),(1,8,62)]),(2,[(0,0,4),(1,8,62)]),(30,[(0,1,2),(0,0,4),(1,8,62)]),(5,[(0,1,2),(0,0,4),(1,8,62)]),(6,[(0,1,2),(1,8,62)]),(1,[(0,0,4)]),(7,[(0,0,4)]),(30,[(0,0,4),(1,1,2),(0,0,9)]),(5,[(0,0,4),(1,1,2),(0,0,9)]),(24,[(1,1,2),(0,0,9)]),(38,[(1,1,2),(0,0,9)]),(18,[(0,0,4)]),(30,[(1,1,2),(0,0,4)]),(5,[(1,1,2),(0,0,4)]),(38,[(1,1,2)]),(30,[(2,1,2),(0,0,4)]),(5,[(2,1,2),(0,0,4)]),(38,[(2,1,2)]),(30,[(3,1,2),(0,0,4)]),(5,[(3,1,2),(0,0,4)]),(38,[(3,1,2)]),(30,[(0,1,3),(0,0,4)]),(5,[(0,1,3),(0,0,4)]),(38,[(0,1,3)]),(0,[(0,1,3),(1,12,62)]),(30,[(0,1,3),(0,0,4),(1,12,62)]),(5,[(0,1,3),(0,0,4),(1,12,62)]),(6,[(0,1,3),(1,12,62)]),(15,[(0,0,4),(0,0,1)]),(40,[]),(38,[(0,0,1),(1,3,6),(0,0,40)]),(30,[(1,1,3),(0,0,4)]),(5,[(1,1,3),(0,0,4)]),(38,[(1,1,3)]),(30,[(2,1,3),(0,0,4)]),(5,[(2,1,3),(0,0,4)]),(38,[(2,1,3)]),(30,[(3,1,3),(0,0,4)]),(5,[(3,1,3),(0,0,4)]),(38,[(3,1,3)]),(30,[(0,2,3),(0,0,4)]),(5,[(0,2,3),(0,0,4)]),(38,[(0,2,3)]),(0,[(0,2,3),(1,18,62)]),(2,[(0,0,4),(1,18,62)]),(30,[(0,2,3),(0,0,4),(1,18,62)]),(5,[(0,2,3),(0,0,4),(1,18,62)]),(6,[(0,2,3),(1,18,62)]),(15,[(0,0,4),(0,0,19)]),(30,[(0,0,4),(1,2,3),(0,0,19)]),(5,[(0,0,4),(1,2,3),(0,0,19)]),(38,[(1,2,3),(0,0,19)]),(30,[(1,2,3),(0,0,4)]),(5,[(1,2,3),(0,0,4)]),(38,[(1,2,3)]),(30,[(2,2,3),(0,0,4)]),(5,[(2,2,3),(0,0,4)]),(38,[(2,2,3)]),(30,[(3,2,3),(0,0,4)]),(5,[(3,2,3),(0,0,4)]),(38,[]),(9,[(2,0,4)]),(30,[(0,1,2),(2,0,4)]),(5,[(0,1,2),(2,0,4)]),(13,[(2,0,4)]),(0,[(0,1,2),(1,3,8)]),(24,[(0,1,2),(1,3,8)]),(33,[(2,0,4)]),(6,[(0,1,2),(1,3,8)]),(5,[(2,0,4),(0,1,2),(1,3,8)]),(0,[(0,1,2),(1,8,63)]),(2,[(2,0,4),(1,8,63)]),(30,[(0,1,2),(2,0,4),(1,8,63)]),(5,[(0,1,2),(2,0,4),(1,8,63)]),(6,[(0,1,2),(1,8,63)]),(30,[(1,1,2),(2,0,4)]),(5,[(1,1,2),(2,0,4)]),(30,[(2,1,2),(2,0,4)]),(5,[(2,1,2),(2,0,4)]),(30,[(3,1,2),(2,0,4)]),(5,[(3,1,2),(2,0,4)]),(24,[(3,1,2),(1,3,11)]),(30,[(0,1,3),(2,0,4)]),(5,[(0,1,3),(2,0,4)]),(18,[(2,0,4)]),(0,[(0,1,3),(1,12,63)]),(30,[(0,1,3),(2,0,4),(1,12,63)]),(5,[(0,1,3),(2,0,4),(1,12,63)]),(6,[(0,1,3),(1,12,63)]),(30,[(1,1,3),(2,0,4)]),(5,[(1,1,3),(2,0,4)]),(0,[(0,2,5),(1,3,6)]),(0,[(1,1,3),(0,2,5)]),(24,[(1,1,3),(0,2,5)]),(15,[(0,2,5),(2,0,4)]),(0,[(1,3,6),(0,2,5),(1,3,27)]),(0,[(1,1,3),(0,2,5),(1,3,27)]),(24,[(1,1,3),(0,2,5),(1,3,27)]),(15,[(2,0,4),(0,2,5)]),(0,[(1,1,3),(3,3,5)]),(24,[(1,1,3),(3,3,5)]),(36,[(2,0,4)]),(2,[(3,3,5),(2,0,4)]),(0,[(1,3,6),(2,5,63)]),(24,[(2,5,63)]),(0,[(2,5,63)]),(0,[(1,1,3),(2,5,63)]),(24,[(1,1,3),(2,5,63)]),(10,[(2,5,63)]),(15,[(2,0,4),(2,5,63)]),(2,[(2,0,4),(2,5,63)]),(0,[(1,3,6),(2,5,63),(1,3,284)]),(24,[(2,5,63),(1,3,284)]),(0,[(1,1,3),(2,5,63),(1,3,284)]),(24,[(1,1,3),(2,5,63),(1,3,284)]),(2,[(2,0,4),(2,5,63),(1,3,284)]),(3,[(1,1,3),(1,3,284)]),(8,[]),(24,[(1,1,3),(2,13,63)]),(30,[(2,1,3),(2,0,4)]),(5,[(2,1,3),(2,0,4)]),(24,[(2,1,3),(0,2,5)]),(0,[(2,1,3),(3,3,5)]),(24,[(2,1,3),(3,3,5)]),(0,[(2,1,3),(2,5,63)]),(24,[(2,1,3),(2,5,63)]),(30,[(3,1,3),(2,0,4)]),(5,[(3,1,3),(2,0,4)]),(0,[(1,1,63)]),(24,[(1,1,63)]),(30,[(2,0,4),(1,1,63)]),(5,[(2,0,4),(1,1,63)]),(39,[]),(6,[(1,1,63)]),(0,[(1,1,63),(3,3,278)]),(24,[(1,1,63),(3,3,278)]),(6,[(1,1,63),(3,3,278)]),(3,[(3,3,278)]),(0,[(2,1,63)]),(24,[(2,1,63)]),(30,[(2,0,4),(2,1,63)]),(5,[(2,0,4),(2,1,63)]),(6,[(2,1,63)]),(0,[(1,1,3),(2,13,63),(1,3,332)]),(6,[(1,1,3),(2,13,63),(1,3,332)]),(30,[(0,2,3),(2,0,4)]),(5,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(1,1,18)]),(24,[(0,2,3),(1,1,18)]),(6,[(0,2,3),(1,1,18)]),(0,[(0,2,3),(1,18,63)]),(2,[(2,0,4),(1,18,63)]),(30,[(0,2,3),(2,0,4),(1,18,63)]),(5,[(0,2,3),(2,0,4),(1,18,63)]),(6,[(0,2,3),(1,18,63)]),(30,[(1,2,3),(2,0,4)]),(5,[(1,2,3),(2,0,4)]),(30,[(2,2,3),(2,0,4)]),(5,[(2,2,3),(2,0,4)]),(30,[(3,2,3),(2,0,4)]),(5,[(3,2,3),(2,0,4)]),(2,[(2,0,4),(1,3,27)]),(4,[(1,3,27)]),(5,[(2,0,4),(1,3,27)]),(0,[(0,2,5),(1,27,63)]),(24,[(0,2,5),(1,27,63)]),(2,[(2,0,4),(1,27,63)]),(5,[(2,0,4),(1,27,63)]),(0,[(1,2,63)]),(24,[(1,2,63)]),(30,[(2,0,4),(1,2,63)]),(5,[(2,0,4),(1,2,63)]),(0,[(1,2,63),(3,1,280)]),(24,[(1,2,63),(3,1,280)]),(3,[(3,1,280)]),(6,[(1,2,63),(3,1,280)]),(6,[(1,2,63)]),(0,[(1,2,63),(2,5,63)]),(18,[(2,0,4),(2,5,63)]),(0,[(2,2,63)]),(24,[(2,2,63)]),(30,[(2,0,4),(2,2,63)]),(5,[(2,0,4),(2,2,63)]),(6,[(2,2,63)]),(2,[(2,0,4),(3,3,5)]),(15,[(2,0,4),(2,2,39)]),(6,[(2,2,39)]),(4,[(3,3,5)]),(19,[(2,2,39)]),(5,[(2,0,4),(2,2,39)]),(0,[(3,3,5),(2,2,39),(1,63,139)]),(2,[(2,0,4),(3,3,5),(1,63,139)]),(15,[(2,0,4),(2,2,39),(1,63,139)]),(23,[]),(6,[(2,2,39),(1,63,139)]),(30,[(2,0,4),(1,63,139)]),(0,[(3,3,5),(1,39,63)]),(24,[(3,3,5),(1,39,63)]),(15,[(2,0,4),(1,39,63)]),(21,[(2,0,4)]),(5,[(2,0,4),(1,39,63)]),(0,[(1,3,63)]),(24,[(1,3,63)]),(30,[(2,0,4),(1,3,63)]),(5,[(2,0,4),(1,3,63)]),(6,[(1,3,63)]),(0,[(2,3,63)]),(24,[(2,3,63)]),(30,[(2,0,4),(2,3,63)]),(5,[(2,0,4),(2,3,63)]),(0,[(1,1,3),(2,13,63),(1,1,332)]),(6,[(2,3,63)]),(0,[(2,5,63),(2,2,284)]),(24,[(2,5,63),(2,2,284)]),(19,[(2,2,284)]),(3,[(2,2,284)]),(6,[(2,2,284)]),(5,[(2,0,4),(2,2,284)]),(0,[(2,5,63),(1,3,284)]),(4,[(1,3,284)]),(3,[(1,3,284)]),(5,[(2,0,4),(1,3,284)]),(38,[(1,1,63)]),(38,[(2,1,63)]),(38,[(2,2,63)]),(38,[(1,3,63)]),(2,[(2,0,8)]),(24,[(0,1,2),(2,0,8)]),(30,[(0,1,2),(2,0,8)]),(0,[(0,1,2),(1,1,2)]),(24,[(0,1,2),(1,1,2)]),(30,[(0,1,2),(1,1,2)]),(5,[(0,1,2),(1,1,2)]),(0,[(0,1,2),(1,1,2),(3,8,9)]),(24,[(0,1,2),(1,1,2),(3,8,9)]),(30,[(0,1,2),(1,1,2),(3,8,9)]),(5,[(0,1,2),(1,1,2),(3,8,9)]),(0,[(0,1,2),(3,1,2)]),(24,[(0,1,2),(3,1,2)]),(30,[(0,1,2),(3,1,2)]),(5,[(0,1,2),(3,1,2)]),(32,[(1,4,8)]),(24,[(0,1,2),(3,1,3)]),(0,[(0,1,2),(0,2,5)]),(24,[(0,1,2),(0,2,5)]),(15,[(0,1,2),(0,2,5)]),(0,[(0,2,5),(0,1,2),(1,4,8)]),(18,[(1,4,8)]),(24,[(0,2,5),(0,1,2)]),(0,[(0,1,2),(2,2,5)]),(24,[(0,1,2),(2,2,5)]),(9,[(2,2,5)]),(24,[(1,2,3),(3,3,5),(2,19,39)]),(0,[(2,2,5),(0,1,2),(1,4,8)]),(24,[(2,2,5),(0,1,2)]),(24,[(0,0,35)]),(24,[(0,1,2),(3,1,35)]),(2,[(1,3,4),(3,1,35)]),(38,[(0,1,2),(3,1,35)]),(24,[(0,1,2),(3,8,35)]),(2,[(1,3,4),(3,8,35)]),(38,[(0,1,2),(3,8,35)]),(24,[(2,0,36)]),(24,[(0,1,2),(1,8,36)]),(0,[(0,1,2),(1,3,5)]),(24,[(0,1,2),(1,3,5)]),(9,[(1,3,5)]),(38,[(0,1,2),(0,2,158)]),(38,[(0,1,2),(1,3,8),(0,2,158)]),(2,[(1,3,8),(1,3,27)]),(5,[(0,1,2),(1,3,8)]),(30,[(0,1,2),(1,3,8),(0,2,158)]),(30,[(0,1,2),(0,2,158)]),(3,[(0,2,5),(1,3,27),(0,2,158)]),(15,[(0,1,2),(1,4,8),(0,2,5)]),(2,[(1,4,8),(1,3,27)]),(30,[(0,1,2),(1,4,8),(0,2,158)]),(0,[(1,3,5),(0,1,2),(1,3,8)]),(2,[(1,3,5),(1,3,8)]),(24,[(1,3,5),(0,1,2),(1,3,8)]),(0,[(1,3,5),(0,1,2),(1,4,8)]),(2,[(1,3,5),(1,4,8)]),(24,[(1,3,5),(0,1,2)]),(0,[(0,1,2),(3,3,5)]),(24,[(0,1,2),(3,3,5)]),(0,[(3,3,5),(0,1,2),(1,4,8)]),(2,[(3,3,5),(1,4,8)]),(24,[(3,3,5),(0,1,2)]),(2,[(1,3,8)]),(30,[(0,1,2),(1,3,8)]),(0,[(1,3,6),(1,2,3),(0,40,131)]),(6,[(1,3,6),(1,2,3),(0,40,131)]),(0,[(0,1,2),(1,3,8),(1,4,8)]),(5,[(0,1,2),(1,3,8),(1,4,8)]),(0,[(0,1,2),(2,3,8)]),(2,[(2,3,8)]),(5,[(0,1,2),(2,3,8)]),(24,[(0,1,2),(2,3,8)]),(0,[(0,1,2),(2,3,8),(2,4,8)]),(15,[(0,1,2),(2,4,8)]),(0,[(0,1,2),(2,4,8)]),(2,[(2,4,8)]),(1,[(2,4,8)]),(38,[(0,1,2),(2,3,8)]),(5,[(0,1,2),(2,3,8),(2,4,8)]),(30,[(0,1,2),(2,4,8)]),(5,[(0,1,2),(2,4,8)]),(30,[(0,1,2),(2,3,8)]),(0,[(2,2,3),(0,1,22)]),(2,[(0,1,22)]),(15,[(0,1,22)]),(24,[(2,2,3),(0,1,22)]),(30,[(2,2,3),(0,1,22)]),(5,[(2,2,3),(0,1,22)]),(2,[(1,4,8),(0,0,70)]),(9,[(0,0,70)]),(30,[(0,1,2),(1,4,8),(0,0,70)]),(5,[(0,1,2),(1,4,8),(0,0,70)]),(24,[(0,1,2),(0,0,70)]),(13,[(0,0,70)]),(30,[(1,1,2),(0,0,9)]),(5,[(1,1,2),(0,0,9)]),(0,[(3,3,5),(1,1,2)]),(15,[(1,1,2),(0,0,9)]),(24,[(3,3,5),(1,1,2),(0,0,9)]),(0,[(1,1,2),(2,1,3)]),(0,[(1,1,2),(1,3,5)]),(24,[(1,1,2),(1,3,5)]),(0,[(1,3,5),(1,1,2)]),(24,[(1,3,5),(1,1,2),(0,0,9)]),(4,[(1,3,5)]),(0,[(1,1,2),(1,3,5),(0,9,38)]),(24,[(1,1,2),(1,3,5),(0,9,38)]),(15,[(1,1,2),(0,9,38)]),(30,[(1,1,2),(0,9,38)]),(0,[(1,1,2),(3,3,5)]),(24,[(1,1,2),(3,3,5)]),(0,[(1,1,2),(3,3,5),(2,9,39)]),(15,[(1,1,2),(2,9,39)]),(24,[(1,1,2),(3,3,5),(2,9,39)]),(5,[(1,1,2),(2,9,39)]),(0,[(1,1,2),(3,3,9)]),(24,[(1,1,2),(3,3,9)]),(24,[(2,1,2),(2,0,10)]),(30,[(2,1,2),(2,0,10)]),(5,[(2,1,2),(2,0,10)]),(0,[(3,3,5),(2,1,2)]),(0,[(2,1,2),(3,1,2)]),(24,[(2,1,2),(3,1,2)]),(30,[(2,1,2),(3,1,2)]),(5,[(2,1,2),(3,1,2)]),(0,[(2,1,2),(1,1,3)]),(0,[(2,1,2),(1,3,5)]),(24,[(2,1,2),(1,3,5)]),(15,[(2,1,2),(0,2,5)]),(38,[(2,1,2),(0,2,158)]),(30,[(2,1,2),(0,2,158)]),(6,[(2,1,2),(1,10,187)]),(5,[(2,1,2),(1,10,187)]),(0,[(2,1,2),(1,3,5),(3,10,38)]),(24,[(2,1,2),(1,3,5),(3,10,38)]),(15,[(2,1,2),(3,10,38)]),(30,[(2,1,2),(3,10,38)]),(24,[(2,1,2),(3,3,5)]),(0,[(2,1,2),(3,3,5),(1,10,39)]),(15,[(2,1,2),(1,10,39)]),(24,[(2,1,2),(3,3,5),(1,10,39)]),(5,[(2,1,2),(1,10,39)]),(0,[(2,1,2),(1,3,10)]),(24,[(2,1,2),(1,3,10)]),(30,[(2,1,2),(1,3,10)]),(5,[(2,1,2),(1,3,10)]),(2,[(2,0,11)]),(24,[(3,1,2),(2,0,11)]),(30,[(3,1,2),(2,0,11)]),(5,[(3,1,2),(2,0,11)]),(24,[(3,1,2),(0,1,3)]),(0,[(3,1,2),(0,2,5)]),(24,[(3,1,2),(0,2,5)]),(0,[(3,1,2),(2,2,5)]),(24,[(3,1,2),(2,2,5)]),(24,[(3,1,2),(0,1,35)]),(38,[(3,1,2),(0,1,35)]),(24,[(3,1,2),(3,11,35)]),(38,[(3,1,2),(3,11,35)]),(0,[(3,1,2),(1,3,5)]),(24,[(3,1,2),(1,3,5)]),(0,[(3,1,2),(3,3,5)]),(24,[(3,1,2),(3,3,5)]),(2,[(1,3,11)]),(13,[(0,0,94)]),(0,[(3,1,2),(2,3,11)]),(2,[(2,3,11)]),(24,[(3,1,2),(2,3,11)]),(30,[(3,1,2),(2,3,11)]),(5,[(3,1,2),(2,3,11)]),(0,[(2,2,3),(3,1,22)]),(2,[(3,1,22)]),(15,[(3,1,22)]),(24,[(2,2,3),(3,1,22)]),(30,[(2,2,3),(3,1,22)]),(5,[(2,2,3),(3,1,22)]),(24,[(0,1,3),(2,0,12)]),(30,[(0,1,3),(2,0,12)]),(5,[(0,1,3),(2,0,12)]),(0,[(0,2,5),(0,1,3)]),(2,[(0,1,3),(2,0,12)]),(38,[(0,1,3),(2,0,12)]),(0,[(0,1,3),(1,1,3)]),(24,[(0,1,3),(1,1,3)]),(30,[(0,1,3),(1,1,3)]),(5,[(0,1,3),(1,1,3)]),(0,[(0,1,3),(1,1,3),(3,12,13)]),(24,[(0,1,3),(1,1,3),(3,12,13)]),(30,[(0,1,3),(1,1,3),(3,12,13)]),(5,[(0,1,3),(1,1,3),(3,12,13)]),(24,[(0,1,3),(0,2,5)]),(0,[(0,2,5),(0,1,3),(1,4,12)]),(5,[(0,1,3),(1,4,12),(0,0,250)]),(18,[(0,0,250)]),(30,[(0,1,3),(1,4,12),(0,0,250)]),(24,[(0,2,5),(0,1,3)]),(2,[(0,1,3),(1,12,27)]),(24,[(0,1,3),(0,2,5),(1,12,27)]),(6,[(0,1,3),(1,12,27)]),(5,[(0,1,3),(1,12,27)]),(0,[(0,1,3),(2,2,5)]),(24,[(0,1,3),(2,2,5)]),(0,[(2,2,5),(0,1,3),(1,4,12)]),(24,[(2,2,5),(0,1,3)]),(0,[(0,1,3),(2,2,5),(1,12,28)]),(2,[(0,1,3),(1,12,28)]),(24,[(0,1,3),(2,2,5),(1,12,28)]),(30,[(0,1,3),(1,12,28)]),(0,[(0,1,3),(2,2,12)]),(24,[(0,1,3),(2,2,12)]),(30,[(0,1,3),(2,2,12)]),(5,[(0,1,3),(2,2,12)]),(9,[(0,0,250)]),(15,[(0,0,250)]),(24,[(0,1,3),(0,0,250)]),(0,[(0,2,5),(1,3,6),(1,27,88)]),(1,[(0,2,5),(1,27,88)]),(6,[(1,3,6),(0,2,88),(1,4,221)]),(6,[(1,3,6),(0,2,88)]),(6,[(1,3,6),(1,2,88),(3,4,222)]),(6,[(1,3,6),(1,2,88)]),(6,[(1,3,6),(2,2,88)]),(6,[(1,3,6),(3,2,88)]),(0,[(3,3,5),(1,3,6)]),(6,[(1,3,6),(1,4,88)]),(6,[(1,3,6),(3,4,88)]),(0,[(1,3,6),(2,5,88)]),(10,[(2,5,88)]),(15,[(0,0,1),(2,5,88)]),(2,[(1,1,3),(1,4,105)]),(5,[(1,1,3),(0,2,13),(1,4,105)]),(30,[(1,1,3),(0,2,13),(1,4,105)]),(5,[(1,1,3),(0,2,13)]),(30,[(1,1,3),(3,2,13)]),(5,[(1,1,3),(3,2,13)]),(0,[(1,1,3),(2,1,3)]),(24,[(1,1,3),(2,1,3)]),(30,[(1,1,3),(2,1,3)]),(5,[(1,1,3),(2,1,3)]),(30,[(1,1,3),(1,2,4)]),(24,[(1,1,3),(0,13,24)]),(15,[(1,2,4),(0,13,24)]),(38,[(1,1,3),(0,13,24)]),(30,[(1,1,3),(1,2,4),(0,13,24)]),(24,[(2,0,25)]),(0,[(0,2,5),(1,1,3),(0,2,13)]),(15,[(0,2,5),(0,2,13)]),(38,[(1,1,3),(0,2,13)]),(24,[(0,2,5),(1,1,3),(0,2,13)]),(6,[(1,1,3),(0,2,13),(1,3,27)]),(2,[(1,1,3),(1,3,27)]),(15,[(0,2,13),(0,2,5)]),(5,[(1,1,3),(0,2,13),(1,3,27)]),(5,[(1,1,3),(1,3,27)]),(0,[(1,1,3),(2,2,5)]),(24,[(1,1,3),(2,2,5)]),(0,[(2,2,5),(1,3,6)]),(15,[(0,2,13)]),(24,[(1,1,3),(0,2,13)]),(0,[(1,1,3),(0,2,13),(1,4,105)]),(1,[(1,4,105)]),(0,[(1,3,6),(0,2,88),(1,62,221)]),(15,[(0,2,13),(1,4,105)]),(32,[(1,4,105)]),(7,[(1,4,105)]),(0,[(3,3,7),(1,44,58)]),(15,[(3,2,13)]),(24,[(1,1,3),(3,2,13)]),(0,[(1,1,3),(1,3,5)]),(24,[(1,1,3),(1,3,5)]),(0,[(1,3,5),(1,3,6)]),(0,[(0,2,5),(1,3,27),(0,2,158)]),(24,[(0,2,5),(1,3,27),(0,2,158)]),(30,[(0,2,158)]),(5,[(2,2,39)]),(0,[(0,2,5),(3,3,6)]),(0,[(3,3,5),(3,3,6)]),(0,[(2,1,3),(3,1,3)]),(24,[(2,1,3),(3,1,3)]),(30,[(2,1,3),(3,1,3)]),(5,[(2,1,3),(3,1,3)]),(0,[(2,1,3),(1,1,4)]),(24,[(2,1,3),(3,14,16)]),(38,[(2,1,3),(3,14,16)]),(30,[(2,1,3),(1,2,4)]),(24,[(2,1,3),(3,14,24)]),(15,[(1,2,4),(3,14,24)]),(38,[(2,1,3),(3,14,24)]),(0,[(2,1,3),(2,2,5)]),(24,[(2,1,3),(2,2,5)]),(0,[(2,1,3),(1,3,5)]),(24,[(2,1,3),(1,3,5)]),(0,[(0,2,5),(2,3,6)]),(0,[(2,3,6),(0,2,5),(1,3,27)]),(0,[(3,1,3),(0,2,5)]),(24,[(3,1,3),(0,2,5)]),(0,[(3,1,3),(0,2,5),(1,3,27)]),(2,[(3,1,3),(1,3,27)]),(24,[(3,1,3),(0,2,5),(1,3,27)]),(5,[(3,1,3),(1,3,27)]),(38,[(3,1,3),(3,15,158)]),(30,[(3,1,3),(3,15,158)]),(0,[(3,1,3),(0,2,5),(1,15,27)]),(2,[(3,1,3),(1,15,27)]),(24,[(3,1,3),(0,2,5),(1,15,27)]),(5,[(3,1,3),(1,15,27)]),(0,[(3,1,3),(2,2,5)]),(24,[(3,1,3),(2,2,5)]),(0,[(3,1,3),(2,2,5),(1,15,28)]),(2,[(3,1,3),(1,15,28)]),(24,[(3,1,3),(2,2,5),(1,15,28)]),(30,[(3,1,3),(1,15,28)]),(19,[(2,2,5)]),(0,[(3,1,3),(2,2,15)]),(24,[(3,1,3),(2,2,15)]),(30,[(3,1,3),(2,2,15)]),(5,[(3,1,3),(2,2,15)]),(3,[(0,2,101)]),(0,[(1,4,6),(0,2,101)]),(3,[(2,2,101)]),(0,[(1,4,6),(2,2,101)]),(3,[(0,0,113)]),(0,[(1,1,4),(3,3,16)]),(0,[(1,1,4),(2,2,5)]),(0,[(2,2,5),(1,4,6)]),(24,[(2,2,5),(0,0,1)]),(0,[(1,1,4),(2,2,5),(2,16,28)]),(2,[(1,1,4),(2,16,28)]),(24,[(2,2,5),(2,16,28)]),(30,[(1,1,4),(2,16,28)]),(0,[(1,1,4),(0,2,16)]),(24,[(0,2,16)]),(30,[(1,1,4),(0,2,16)]),(5,[(1,1,4),(0,2,16)]),(38,[(0,2,16)]),(0,[(1,1,4),(1,3,5)]),(0,[(1,3,5),(1,4,6)]),(24,[(1,3,5),(0,0,1)]),(0,[(1,1,4),(1,3,5),(0,16,38)]),(24,[(1,3,5),(0,16,38)]),(15,[(1,1,4),(0,16,38)]),(30,[(1,1,4),(0,16,38)]),(24,[(3,3,16)]),(38,[(3,3,16)]),(24,[(2,0,17)]),(30,[(2,1,4),(2,0,17)]),(5,[(2,1,4),(2,0,17)]),(38,[(2,0,17)]),(0,[(2,1,4),(2,2,5)]),(0,[(2,1,4),(2,2,17)]),(24,[(2,2,17)]),(30,[(2,1,4),(2,2,17)]),(5,[(2,1,4),(2,2,17)]),(38,[(2,2,17)]),(0,[(2,1,4),(1,3,5)]),(0,[(2,1,4),(1,3,17)]),(24,[(1,3,17)]),(30,[(2,1,4),(1,3,17)]),(5,[(2,1,4),(1,3,17)]),(38,[(1,3,17)]),(24,[(0,2,3),(2,0,18)]),(30,[(0,2,3),(2,0,18)]),(5,[(0,2,3),(2,0,18)]),(2,[(1,1,18)]),(30,[(0,2,3),(1,1,18)]),(5,[(0,2,3),(1,1,18)]),(0,[(2,2,5),(0,2,3),(1,1,18)]),(0,[(0,2,3),(2,1,18)]),(2,[(2,1,18)]),(24,[(0,2,3),(2,1,18)]),(30,[(0,2,3),(2,1,18)]),(5,[(0,2,3),(2,1,18)]),(0,[(0,2,5),(0,2,3),(2,1,18)]),(38,[(0,2,3),(2,1,18)]),(0,[(0,2,3),(0,2,5)]),(24,[(0,2,3),(0,2,5)]),(0,[(0,2,3),(0,2,5),(1,3,27)]),(24,[(0,2,3),(0,2,5),(1,3,27)]),(25,[(0,2,5),(1,3,27)]),(2,[(1,4,18),(1,3,27)]),(5,[(0,2,3),(1,3,27)]),(6,[(0,2,3),(1,4,18),(1,3,27)]),(5,[(0,2,3),(1,4,18),(1,3,27)]),(0,[(0,2,5),(0,2,3),(1,4,18)]),(24,[(0,2,5),(0,2,3)]),(0,[(0,2,3),(2,2,5)]),(24,[(0,2,3),(2,2,5)]),(38,[(0,2,3),(1,2,3)]),(30,[(0,2,3),(1,2,3)]),(0,[(2,2,5),(0,2,3),(1,4,18)]),(24,[(2,2,5),(0,2,3)]),(13,[(0,0,118)]),(2,[(1,4,18),(0,0,118)]),(15,[(0,0,118)]),(30,[(0,2,3),(1,4,18),(0,0,118)]),(5,[(0,2,3),(1,4,18),(0,0,118)]),(24,[(0,2,3),(0,0,118)]),(30,[(1,2,3),(0,0,19)]),(5,[(1,2,3),(0,0,19)]),(0,[(3,3,5),(1,2,3)]),(24,[(3,3,5),(1,2,3),(0,0,19)]),(0,[(1,2,3),(0,1,19)]),(15,[(0,1,19)]),(24,[(1,2,3),(0,1,19)]),(30,[(1,2,3),(0,1,19)]),(5,[(1,2,3),(0,1,19)]),(38,[(1,2,3),(0,1,19)]),(24,[(1,2,3),(0,1,19),(3,3,5)]),(15,[(3,1,19)]),(30,[(1,2,3),(3,1,19)]),(5,[(1,2,3),(3,1,19)]),(24,[(1,2,3),(3,1,19),(1,3,5)]),(0,[(1,2,3),(1,3,5)]),(24,[(1,2,3),(1,3,5)]),(0,[(1,3,5),(1,2,3)]),(24,[(1,3,5),(1,2,3),(0,0,19)]),(38,[(1,2,3),(0,2,158)]),(30,[(1,2,3),(0,2,158)]),(0,[(1,2,3),(3,3,5)]),(24,[(1,2,3),(3,3,5)]),(0,[(1,2,3),(3,3,5),(2,2,39)]),(24,[(1,2,3),(3,3,5),(2,2,39)]),(5,[(1,2,3),(2,2,39)]),(2,[(2,0,22)]),(15,[(2,0,22)]),(24,[(2,2,3),(2,0,22)]),(30,[(2,2,3),(2,0,22)]),(5,[(2,2,3),(2,0,22)]),(0,[(2,2,3),(1,1,22)]),(2,[(1,1,22)]),(15,[(1,1,22)]),(24,[(2,2,3),(1,1,22)]),(30,[(2,2,3),(1,1,22)]),(5,[(2,2,3),(1,1,22)]),(0,[(2,2,3),(1,6,22)]),(0,[(2,2,3),(2,1,22)]),(2,[(2,1,22)]),(15,[(2,1,22)]),(24,[(2,2,3),(2,1,22)]),(30,[(2,2,3),(2,1,22)]),(5,[(2,2,3),(2,1,22)]),(0,[(2,2,3),(0,2,5)]),(24,[(2,2,3),(0,2,5)]),(0,[(2,2,3),(0,2,5),(1,3,27)]),(24,[(2,2,3),(0,2,5),(1,3,27)]),(5,[(2,2,3),(1,3,27)]),(0,[(2,2,3),(2,2,5)]),(24,[(2,2,3),(2,2,5)]),(38,[(2,2,3),(1,2,3)]),(0,[(2,2,3),(1,3,5)]),(24,[(2,2,3),(1,3,5)]),(38,[(2,2,3),(0,2,158)]),(0,[(2,2,3),(3,3,5)]),(24,[(2,2,3),(3,3,5)]),(0,[(2,2,3),(3,3,5),(2,2,39)]),(24,[(2,2,3),(3,3,5),(2,2,39)]),(5,[(2,2,3),(2,2,39)]),(0,[(2,2,3),(0,5,22)]),(2,[(0,5,22)]),(15,[(0,5,22)]),(24,[(2,2,3),(0,5,22)]),(0,[(2,2,3),(3,5,22)]),(2,[(3,5,22)]),(24,[(2,2,3),(3,5,22)]),(15,[(3,5,22)]),(24,[(3,2,3),(2,0,23)]),(30,[(3,2,3),(2,0,23)]),(5,[(3,2,3),(2,0,23)]),(2,[(0,0,145)]),(15,[(0,0,145)]),(0,[(3,2,3),(2,1,23)]),(24,[(3,2,3),(2,1,23)]),(30,[(3,2,3),(2,1,23)]),(5,[(3,2,3),(2,1,23)]),(30,[(1,2,4),(0,0,24)]),(5,[(1,2,4),(0,0,24)]),(3,[(0,1,159)]),(3,[(0,1,159),(1,3,160)]),(0,[(1,2,4),(0,1,159),(1,3,160)]),(0,[(1,2,4),(0,1,159)]),(3,[(1,1,159)]),(3,[(1,1,159),(3,3,161)]),(0,[(1,2,4),(1,1,159),(3,3,161)]),(0,[(1,2,4),(1,1,159)]),(0,[(1,2,4),(3,6,159)]),(3,[(1,3,159)]),(0,[(1,2,4),(1,3,159)]),(3,[(3,3,159)]),(0,[(1,2,4),(3,3,159)]),(0,[(1,2,4),(0,1,24)]),(24,[(0,1,24)]),(30,[(1,2,4),(0,1,24)]),(5,[(1,2,4),(0,1,24)]),(38,[(0,1,24)]),(30,[(1,2,4),(3,1,24)]),(5,[(1,2,4),(3,1,24)]),(2,[(2,0,169)]),(3,[(2,0,169)]),(24,[(3,1,24),(2,0,169)]),(38,[(3,1,24),(2,0,169)]),(24,[(1,3,5),(3,1,24)]),(38,[(3,1,24)]),(0,[(1,2,4),(1,3,5)]),(0,[(1,3,5),(1,2,4)]),(24,[(1,3,5),(0,0,24)]),(27,[]),(15,[(1,2,4),(0,2,5)]),(38,[(0,2,158)]),(38,[(0,2,158),(2,1,187)]),(30,[(1,2,4),(0,2,158)]),(0,[(1,2,4),(1,3,5),(0,24,38)]),(24,[(1,3,5),(0,24,38)]),(15,[(1,2,4),(0,24,38)]),(30,[(1,2,4),(0,24,38)]),(0,[(1,2,4),(3,3,24)]),(38,[(3,3,24)]),(2,[(2,0,25)]),(30,[(2,2,4),(2,0,25)]),(5,[(2,2,4),(2,0,25)]),(38,[(2,0,25)]),(0,[(2,2,4),(1,1,25)]),(2,[(1,1,25)]),(24,[(1,1,25)]),(30,[(2,2,4),(1,1,25)]),(5,[(2,2,4),(1,1,25)]),(0,[(2,2,4),(1,6,25)]),(24,[(0,0,1),(1,6,25),(0,0,182)]),(38,[(1,1,25)]),(24,[(1,3,5),(1,1,25)]),(2,[(1,3,5),(1,1,25)]),(0,[(2,2,4),(2,1,25)]),(2,[(2,1,25)]),(24,[(2,1,25)]),(30,[(2,2,4),(2,1,25)]),(5,[(2,2,4),(2,1,25)]),(38,[(2,1,25)]),(0,[(2,2,4),(2,2,5)]),(0,[(2,2,4),(1,3,5)]),(15,[(2,2,4),(0,2,5)]),(30,[(2,2,4),(0,2,158)]),(0,[(2,2,4),(1,3,25)]),(24,[(1,3,25)]),(38,[(1,3,25)]),(30,[(0,0,158)]),(5,[(1,3,27),(0,0,158)]),(38,[(0,0,158)]),(38,[(0,1,158)]),(5,[(1,3,27),(0,1,158)]),(30,[(0,1,158)]),(24,[(0,2,5),(1,3,27),(0,1,158)]),(7,[(1,4,185)]),(30,[(0,1,158),(1,4,185)]),(38,[(3,1,158)]),(30,[(3,1,158)]),(5,[(1,3,27),(3,1,158)]),(0,[(2,2,5),(1,3,4)]),(24,[(2,2,5),(0,0,35)]),(30,[(1,3,4),(0,0,35)]),(24,[(2,2,5),(3,1,35)]),(30,[(1,3,4),(3,1,35)]),(5,[(1,3,4),(3,1,35)]),(0,[(2,2,5),(2,3,4)]),(0,[(2,2,5),(2,3,4),(1,28,36)]),(2,[(2,3,4),(1,28,36)]),(24,[(2,2,5),(1,28,36)]),(30,[(2,3,4),(1,28,36)]),(15,[(0,0,35)]),(3,[(0,1,119),(2,2,120)]),(0,[(1,3,4),(0,6,65)]),(3,[(1,1,65)]),(3,[(2,1,65)]),(0,[(1,3,4),(2,1,65)]),(0,[(1,3,4),(3,6,65)]),(38,[(0,0,35)]),(3,[(0,2,65)]),(0,[(1,3,4),(0,2,65)]),(3,[(2,2,65)]),(0,[(1,3,4),(2,2,65)]),(0,[(1,3,4),(0,1,35)]),(15,[(0,1,35)]),(24,[(0,1,35)]),(30,[(1,3,4),(0,1,35)]),(5,[(1,3,4),(0,1,35)]),(38,[(0,1,35)]),(0,[(1,3,4),(3,1,35)]),(15,[(3,1,35)]),(38,[(3,1,35)]),(6,[(1,3,4),(3,1,35)]),(24,[(1,3,5),(3,1,35)]),(0,[(1,3,4),(0,2,35)]),(15,[(0,2,35)]),(24,[(0,2,35)]),(30,[(1,3,4),(0,2,35)]),(5,[(1,3,4),(0,2,35)]),(38,[(0,2,35)]),(0,[(1,3,4),(1,3,5)]),(0,[(1,3,5),(1,3,4)]),(24,[(1,3,5),(0,0,35)]),(30,[(2,3,4),(2,0,36)]),(5,[(2,3,4),(2,0,36)]),(38,[(2,0,36)]),(0,[(2,3,4),(1,1,36)]),(24,[(1,1,36)]),(30,[(2,3,4),(1,1,36)]),(5,[(2,3,4),(1,1,36)]),(0,[(2,3,4),(1,6,36)]),(24,[(0,0,1),(1,6,36),(0,0,85)]),(38,[(1,1,36)]),(0,[(2,3,4),(2,1,36)]),(24,[(2,1,36)]),(30,[(2,3,4),(2,1,36)]),(5,[(2,3,4),(2,1,36)]),(38,[(2,1,36)]),(0,[(2,3,4),(2,2,36)]),(24,[(2,2,36)]),(30,[(2,3,4),(2,2,36)]),(5,[(2,3,4),(2,2,36)]),(38,[(2,2,36)]),(6,[(1,1,187)]),(5,[(1,1,187)]),(30,[(0,2,158),(1,1,187)]),(6,[(2,1,187)]),(5,[(2,1,187)]),(30,[(0,2,158),(2,1,187)]),(0,[(3,3,5),(2,2,39),(1,4,139)]),(2,[(3,3,5),(1,4,139)]),(15,[(2,2,39),(1,4,139)]),(30,[(1,4,139)]),(5,[(2,2,39),(1,4,139)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 11 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice40 : Slice v0R v0G (subcubeFast 48 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice39 : Slice v0R v0G (subcubeFast 48 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice38 : Slice v0R v0G (subcubeFast 48 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice37 : Slice v0R v0G (subcubeFast 36 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice36 : Slice v0R v0G (subcubeFast 36 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice35 : Slice v0R v0G (subcubeFast 32 20) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice34 : Slice v0R v0G (subcubeFast 32 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice33 : Slice v0R v0G (subcubeFast 32 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice32 : Slice v0R v0G (subcubeFast 32 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice31 : Slice v0R v0G (subcubeFast 32 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice30 : Slice v0R v0G (subcubeFast 32 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice29 : Slice v0R v0G (subcubeFast 16 40) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice28 : Slice v0R v0G (subcubeFast 16 33) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice27 : Slice v0R v0G (subcubeFast 16 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice26 : Slice v0R v0G (subcubeFast 16 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice25 : Slice v0R v0G (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice24 : Slice v0R v0G (subcubeFast 16 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice23 : Slice v0R v0G (subcubeFast 8 48) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice22 : Slice v0R v0G (subcubeFast 8 33) 4 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 8 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 8 20) 4 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 8 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 8 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 4 33) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 4 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 2 33) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 2 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 2 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 2 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 0 48) 5 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 0 40) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 0 33) 7 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 0 32) 8 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 20) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 16) 7 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 1) 8 := slice_fast_direct (zDead := 0) (qRoots := v36R) (qGoal := v36G) (by decide +kernel) v36Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (forall_cons (fun _ h => by cases h; exact v0Slice14) (forall_cons (fun _ h => by cases h; exact v0Slice15) (forall_cons (fun _ h => by cases h; exact v0Slice16) (forall_cons (fun _ h => by cases h; exact v0Slice17) (forall_cons (fun _ h => by cases h; exact v0Slice18) (forall_cons (fun _ h => by cases h; exact v0Slice19) (forall_cons (fun _ h => by cases h; exact v0Slice20) (forall_cons (fun _ h => by cases h; exact v0Slice21) (forall_cons (fun _ h => by cases h; exact v0Slice22) (forall_cons (fun _ h => by cases h; exact v0Slice23) (forall_cons (fun _ h => by cases h; exact v0Slice24) (forall_cons (fun _ h => by cases h; exact v0Slice25) (forall_cons (fun _ h => by cases h; exact v0Slice26) (forall_cons (fun _ h => by cases h; exact v0Slice27) (forall_cons (fun _ h => by cases h; exact v0Slice28) (forall_cons (fun _ h => by cases h; exact v0Slice29) (forall_cons (fun _ h => by cases h; exact v0Slice30) (forall_cons (fun _ h => by cases h; exact v0Slice31) (forall_cons (fun _ h => by cases h; exact v0Slice32) (forall_cons (fun _ h => by cases h; exact v0Slice33) (forall_cons (fun _ h => by cases h; exact v0Slice34) (forall_cons (fun _ h => by cases h; exact v0Slice35) (forall_cons (fun _ h => by cases h; exact v0Slice36) (forall_cons (fun _ h => by cases h; exact v0Slice37) (forall_cons (fun _ h => by cases h; exact v0Slice38) (forall_cons (fun _ h => by cases h; exact v0Slice39) (forall_cons (fun _ h => by cases h; exact v0Slice40) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (5 - 1) xs.toFinset) v0Empty := trivial
def v0Block5_0 : List NodeSpec := [([2,3,4,5,6,74],[],[0]),([2,3,5,6,119,121],[102],[0]),([2,3,5,6,119,124],[],[0]),([0,1,2,3,4,190],[],[0]),([0,1,2,4,41,194],[],[0]),([2,3,4,6,184,185],[209],[0]),([0,1,2,3,191,202],[],[0]),([0,1,2,3,191,196],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Block5_0 = true := by decide +kernel
def v0Block5_1 : List NodeSpec := [([3,4,5,6,65,75],[10],[0]),([1,3,5,58,251,253],[],[0]),([1,2,4,58,88,158],[],[0]),([1,2,3,4,58,255],[],[0]),([0,2,4,13,158,203],[26],[0]),([1,2,4,60,158,201],[],[0]),([1,2,3,4,201,302],[],[0]),([1,2,3,5,312,314],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Block5_1 = true := by decide +kernel
def v0Block5_2 : List NodeSpec := [([1,2,3,5,206,312],[],[0]),([1,2,3,5,88,320],[],[0]),([1,2,3,5,88,322],[],[0]),([1,2,3,5,125,323],[],[0]),([1,2,3,5,131,328],[],[0]),([0,1,2,3,63,255],[680],[0]),([0,1,2,63,88,158],[715],[0]),([0,1,2,63,88,336],[731,732],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Block5_2 = true := by decide +kernel
def v0Block5_3 : List NodeSpec := [([0,1,3,27,251,253],[],[0]),([0,1,2,3,255,258],[],[0]),([0,1,3,4,5,362],[],[0]),([0,1,2,3,4,365],[64],[0]),([1,2,4,100,158,184],[],[0]),([0,1,2,4,158,371],[26],[0]),([0,1,2,4,184,373],[],[0]),([0,1,2,4,158,372],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Block5_3 = true := by decide +kernel
def v0Block5_4 : List NodeSpec := [([0,1,2,118,158,185],[213,1224],[0]),([0,1,2,118,158,186],[26,1225],[0]),([1,2,3,5,119,125],[],[0]),([0,1,2,5,119,122],[],[0]),([1,2,3,5,119,128],[],[0]),([0,2,3,4,5,378],[],[0]),([0,1,2,3,4,379],[],[0]),([0,2,4,5,161,177],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Block5_4 = true := by decide +kernel
def v0Block5_5 : List NodeSpec := [([0,2,3,4,5,380],[],[0]),([0,1,2,3,4,381],[],[0]),([0,3,4,5,72,75],[],[0]),([0,2,3,4,5,384],[],[0]),([1,3,5,63,65,75],[],[0]),([0,1,2,3,4,385],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Block5_5 = true := by decide +kernel
def v0Nodes5 : List NodeSpec := v0Block5_0 ++ v0Block5_1 ++ v0Block5_2 ++ v0Block5_3 ++ v0Block5_4 ++ v0Block5_5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Nodes5 = true := by
  unfold v0Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨v0Test5_0,v0Test5_1⟩,v0Test5_2⟩,v0Test5_3⟩,v0Test5_4⟩,v0Test5_5⟩
def v0Bucket5 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 5 xs.toFinset) v0Bucket5 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0EmptyOk v0Check5
def v0Block6_0 : List NodeSpec := [([2,3,4,5,6,8,65],[],[0]),([0,2,3,4,5,8,80],[],[0]),([2,3,4,5,6,11,65],[],[0]),([0,2,3,4,5,11,80],[],[0]),([0,2,3,4,5,40,96],[],[0]),([0,1,2,3,4,5,109],[63,64],[0]),([1,2,3,5,6,119],[17,24,62,101,102,103,104],[0]),([0,1,2,3,5,118,120],[26,41,99,107,108],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [([0,1,2,3,5,118,127],[],[0]),([2,3,4,5,6,131,132],[7],[0]),([2,3,4,5,6,131,137],[],[0]),([1,3,4,5,6,31,131],[],[0]),([1,2,3,4,6,39,131],[115],[0]),([1,2,4,5,6,40,131],[],[0]),([1,2,4,5,6,41,131],[],[0]),([1,2,3,4,6,46,131],[117],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [([0,2,3,4,5,6,143],[],[0]),([0,1,3,4,5,19,144],[15],[0]),([0,1,4,5,19,31,40],[1],[0]),([0,1,4,5,19,31,41],[],[0]),([0,1,2,3,4,39,48],[63,127],[0]),([0,1,2,4,19,41,46],[127],[0]),([0,1,2,3,4,46,48],[63,64],[0]),([0,1,2,3,4,5,48],[63,64],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Block6_3 : List NodeSpec := [([0,1,2,3,4,48,149],[64],[0]),([0,1,2,3,4,46,147],[63,64],[0]),([0,1,2,3,4,27,147],[21,30,63],[0]),([0,1,2,3,4,147,157],[64],[0]),([2,3,4,5,6,159,161],[160],[0]),([2,3,4,5,6,159,167],[],[0]),([1,3,4,5,6,31,159],[],[0]),([0,2,3,4,5,6,171],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_3 = true := by decide +kernel
def v0Block6_4 : List NodeSpec := [([0,1,3,4,5,31,172],[],[0]),([0,1,3,4,5,24,173],[],[0]),([0,1,2,3,4,5,175],[63,64],[0]),([0,1,2,4,6,40,158],[205],[0]),([0,1,2,3,4,40,191],[17,30,63,206],[0]),([0,1,2,3,4,6,189],[39],[0]),([0,1,2,4,6,41,158],[30],[0]),([0,1,2,3,4,41,191],[30,207],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_4 = true := by decide +kernel
def v0Block6_5 : List NodeSpec := [([0,1,2,3,4,6,198],[30],[0]),([1,2,3,4,6,158,184],[30],[0]),([0,2,3,4,6,158,185],[30,209],[0]),([0,2,3,4,6,158,186],[30,210],[0]),([0,1,2,3,4,158,188],[26,63,205,211,212,213],[0]),([0,1,2,3,4,190],[63,127,214,215],[0]),([0,1,2,3,4,6,190],[30],[0]),([0,1,2,3,4,158,190],[63,205],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_5 = true := by decide +kernel
def v0Block6_6 : List NodeSpec := [([0,1,2,3,4,191,192],[17,30,206,219],[0]),([0,1,2,3,4,189,191],[11,30,206,218,219,221],[0]),([0,1,2,3,4,191,193],[30],[0]),([0,1,2,3,4,191,194],[30],[0]),([0,1,2,3,4,6,194],[30,63,207],[0]),([0,1,2,3,4,191],[30,64,218],[0]),([1,2,3,4,5,29,65],[30,62,231],[0]),([0,1,2,3,4,5,209],[41,61],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_6 = true := by decide +kernel
def v0Block6_7 : List NodeSpec := [([0,1,2,3,4,30,140],[17,26,125,207,239],[0]),([1,2,3,4,5,31,65],[62,231],[0]),([0,1,2,3,4,5,213],[1,63,64],[0]),([0,1,2,4,5,41,107],[],[0]),([2,3,4,5,6,65,204],[252],[0]),([2,3,4,5,6,65,205],[],[0]),([1,2,4,5,6,40,65],[153,255,256,257],[0]),([1,2,4,5,6,41,65],[30,258],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_7 = true := by decide +kernel
def v0Block6_8 : List NodeSpec := [([0,1,3,4,5,35,126],[],[0]),([0,1,2,3,4,5,80],[],[0]),([0,1,2,3,4,6,219],[26],[0]),([0,1,2,3,5,118,232],[],[0]),([0,2,3,4,7,158,185],[30],[0]),([0,1,2,3,4,158,234],[63,205,212,213],[0]),([0,1,2,3,4,5,236],[61],[0]),([1,3,4,5,8,58,65],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_8 = true := by decide +kernel
def v0Block6_9 : List NodeSpec := [([0,3,4,5,8,58,208],[],[0]),([0,1,3,4,5,8,241],[],[0]),([0,1,3,4,5,133,246],[],[0]),([1,2,3,5,58,251],[62,150,363,365,366,367],[0]),([2,3,4,5,58,88,235],[],[0]),([2,3,4,5,58,88,203],[],[0]),([1,2,3,4,27,58,88],[21],[0]),([1,3,4,5,58,88,222],[241],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_9 = true := by decide +kernel
def v0Block6_10 : List NodeSpec := [([1,3,4,5,58,88,223],[],[0]),([1,2,3,4,39,58,88],[30,115],[0]),([1,2,4,5,58,88,133],[],[0]),([1,2,4,5,58,88,238],[],[0]),([1,2,3,4,58,88,227],[384,385],[0]),([1,3,4,5,58,88,105],[67,241],[0]),([1,3,4,5,58,88,106],[21],[0]),([1,2,3,4,5,58,88],[21],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_10 = true := by decide +kernel
def v0Block6_11 : List NodeSpec := [([0,2,4,5,13,133,235],[8,386],[0]),([0,2,3,4,13,27,203],[26],[0]),([0,2,3,4,13,39,203],[41],[0]),([0,2,3,4,5,13,265],[],[0]),([0,2,4,5,13,133,203],[1],[0]),([0,2,4,5,13,203,238],[],[0]),([0,1,2,4,13,58,158],[26,324],[0]),([0,1,2,3,4,27,263],[21],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_11 = true := by decide +kernel
def v0Block6_12 : List NodeSpec := [([0,1,2,3,4,39,263],[],[0]),([0,1,2,3,4,5,263],[],[0]),([0,1,2,3,4,27,269],[30,63],[0]),([1,3,4,5,58,101,271],[],[0]),([0,2,3,4,5,40,235],[],[0]),([0,1,2,3,4,148,235],[26,30,128,429,430],[0]),([0,1,2,3,4,285],[12,63,384,417,436],[0]),([0,2,3,4,5,21,203],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_12 = true := by decide +kernel
def v0Block6_13 : List NodeSpec := [([0,2,3,4,5,145,203],[],[0]),([0,1,3,4,23,27,203],[],[0]),([0,1,2,3,4,5,287],[],[0]),([0,2,3,4,5,169,203],[],[0]),([0,2,3,4,5,174,203],[],[0]),([0,1,2,3,4,5,288],[],[0]),([0,1,2,3,4,158,203],[30,205,442],[0]),([0,2,3,4,5,203,289],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_13 = true := by decide +kernel
def v0Block6_14 : List NodeSpec := [([0,1,2,3,4,5,290],[],[0]),([1,2,3,4,5,65,203],[62],[0]),([0,1,2,3,4,5,291],[],[0]),([0,2,3,4,5,203,211],[],[0]),([0,2,3,4,5,203,247],[],[0]),([0,2,3,4,5,203,260],[],[0]),([0,1,2,4,5,138,238],[],[0]),([0,2,3,4,5,203,286],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_14 = true := by decide +kernel
def v0Block6_15 : List NodeSpec := [([0,2,3,4,5,203,273],[],[0]),([1,3,4,5,58,65,67],[],[0]),([0,1,2,3,4,5,240],[],[0]),([0,1,2,3,4,5,292],[],[0]),([1,2,3,4,5,58,155],[21],[0]),([0,1,2,3,4,27,303],[],[0]),([0,1,2,4,60,158,185],[11,205,207,209,540,541],[0]),([0,1,2,4,60,158,186],[205,324],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_15 = true := by decide +kernel
def v0Block6_16 : List NodeSpec := [([0,1,2,3,4,302,305],[17,205,508,541,543,544,545],[0]),([0,1,2,3,4,256,302],[132,541,543,544,545,546],[0]),([0,1,2,3,4,302,304],[],[0]),([0,1,2,3,4,257,302],[],[0]),([0,1,2,4,61,308],[205,419,581,582],[0]),([0,2,3,4,5,169,229],[62],[0]),([0,1,2,3,4,5,311],[61],[0]),([0,1,2,3,5,312,313],[506,612,615,620,622,623],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_16 = true := by decide +kernel
def v0Block6_17 : List NodeSpec := [([0,1,2,3,5,76,312],[10,615,620,621,622,623],[0]),([0,1,2,3,5,312,315],[622,623],[0]),([0,1,2,3,5,77,312],[622,623],[0]),([1,2,3,5,62,87,142],[405,629,631],[0]),([1,2,3,5,62,87,91],[],[0]),([0,1,2,3,5,317,318],[405,631,644],[0]),([0,1,2,3,5,317,319],[],[0]),([1,2,3,5,62,88,221],[8,287,382,626,648,650],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_17 = true := by decide +kernel
def v0Block6_18 : List NodeSpec := [([1,2,3,5,62,88,222],[241,287,382,625,626,650],[0]),([1,2,3,5,62,88,223],[287,650],[0]),([1,2,3,5,62,88,224],[287,650],[0]),([0,1,2,3,5,323,324],[99,615,617,663,665,666],[0]),([0,1,2,3,5,323,325],[93,96,615,663,664,665,666],[0]),([0,1,2,3,5,323,326],[],[0]),([0,1,2,3,5,323,327],[],[0]),([1,2,3,5,47,62,131],[17,116,150,611,626,668,669,670],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_18 = true := by decide +kernel
def v0Block6_19 : List NodeSpec := [([1,2,3,5,62,131,132],[7,116,611,626,669,670],[0]),([1,2,3,5,62,131,137],[],[0]),([1,2,3,5,49,62,131],[],[0]),([0,1,2,3,27,63,88],[287,425,711],[0]),([0,1,2,13,63,158],[17,213,424,425,684,716,717,718],[0]),([0,1,2,3,5,13,333],[],[0]),([0,1,2,3,63,88,284],[62,287,424,425,723,724],[0]),([0,1,2,13,63,336],[91,93,96,405,424,425,729,733,734,735,736],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_19 = true := by decide +kernel
def v0Block6_20 : List NodeSpec := [([0,1,2,3,5,63,110],[425,426],[0]),([0,1,2,3,63,158,185],[213,424,425,718,752],[0]),([0,1,2,3,63,158,186],[424,425,718],[0]),([0,1,2,3,343],[405,684,810,811,812,813,814,815],[0]),([0,1,2,3,4,5,78],[61],[0]),([1,2,3,4,5,64,83],[62],[0]),([0,1,3,4,5,344,345],[150,854],[0]),([0,1,3,4,5,344,346],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_20 = true := by decide +kernel
def v0Block6_21 : List NodeSpec := [([0,1,2,3,4,158,348],[63,205],[0]),([0,1,2,3,4,5,74],[0,2,21,62,63,64],[0]),([0,2,3,4,5,8,81],[],[0]),([0,1,2,3,4,5,210],[41,61,63,64],[0]),([0,1,4,68,187],[26,30,127,384,688,865,888,889,890,891],[0]),([0,1,3,70,187],[26,127,384,564,568,737,887,893,894,895,896],[0]),([0,1,2,3,5,71,82],[],[0]),([0,1,2,3,5,306,316],[62,96,561],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_21 = true := by decide +kernel
def v0Block6_22 : List NodeSpec := [([0,1,2,3,5,306,307],[96],[0]),([0,1,3,4,187,354],[30,64,127,211,384,893,977,978],[0]),([1,2,3,4,5,65,93],[62,231],[0]),([0,1,2,3,4,5,98],[1,63,64],[0]),([0,1,2,3,4,158,356],[63,205],[0]),([0,1,2,3,4,5,97],[0,21],[0]),([0,1,2,3,4,5,214],[],[0]),([0,1,2,3,4,27,310],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_22 = true := by decide +kernel
def v0Block6_23 : List NodeSpec := [([0,1,2,4,5,357,358],[96,1033],[0]),([0,1,2,3,27,251],[150,217,1037,1038,1039,1040],[0]),([0,1,2,3,4,308,309],[1042,1044],[0]),([0,1,2,3,4,308,310],[],[0]),([0,1,2,3,4,27,309],[12,21,127],[0]),([0,1,2,3,5,251,252],[150],[0]),([0,1,2,3,5,251,253],[62,363],[0]),([1,2,3,4,5,88,159],[21,241],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_23 = true := by decide +kernel
def v0Block6_24 : List NodeSpec := [([0,1,2,3,4,5,321],[1,41,61,62,63,64],[0]),([0,1,2,3,4,5,361],[63,64],[0]),([1,2,3,4,5,88,178],[62,241],[0]),([0,1,2,4,88,158],[26,30,93,205,213,324,650,715],[0]),([0,1,2,3,4,255],[11,30,64,649,1061,1062],[0]),([0,1,2,3,4,88,255],[63,649],[0]),([1,2,3,4,5,88,267],[0,382],[0]),([0,1,3,4,5,221,222],[150],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_24 = true := by decide +kernel
def v0Block6_25 : List NodeSpec := [([0,1,2,3,5,88,268],[26,150,305,1063],[0]),([0,1,2,3,5,88,259],[10,305,1065],[0]),([0,1,3,4,5,223,224],[],[0]),([1,2,3,4,5,88,264],[0],[0]),([0,1,2,3,4,88,261],[26,30,64,143,649],[0]),([0,1,2,3,5,88,262],[26,1075,1076,1077],[0]),([0,1,3,4,5,106,223],[1079],[0]),([0,1,2,3,4,5,363],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_25 = true := by decide +kernel
def v0Block6_26 : List NodeSpec := [([0,1,2,3,4,5,360],[62],[0]),([0,1,4,105,158],[11,17,26,30,324,475,1093,1095,1096,1097,1098],[0]),([0,1,2,3,5,13,320],[1107],[0]),([0,1,2,3,4,88,187],[26,211,287,1117],[0]),([0,1,2,3,4,187,366],[64,211],[0]),([1,2,3,4,5,159,228],[21,62],[0]),([0,1,2,3,4,5,369],[63,64],[0]),([0,1,2,3,4,187,370],[64,211],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_26 = true := by decide +kernel
def v0Block6_27 : List NodeSpec := [([0,1,2,4,100,158],[26,205,213,324,447,1139],[0]),([0,1,2,4,15,158,184],[205],[0]),([0,1,2,4,158,373],[26,30,63,205,213,324,405,1146,1147],[0]),([0,1,2,4,18,158,185],[11,205,782,1223],[0]),([0,1,2,4,18,158,186],[26,205,211,324],[0]),([0,1,2,118,158],[17,26,106,107,213,1223,1225,1227,1228],[0]),([0,1,2,3,5,119,120],[1237,1239,1240,1241,1242],[0]),([0,1,2,3,5,119,121],[62,101,1237,1238,1239,1240,1241],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_27 = true := by decide +kernel
def v0Block6_28 : List NodeSpec := [([0,1,2,3,5,119,124],[62,101],[0]),([0,1,2,3,5,119,123],[],[0]),([1,2,3,4,5,131,150],[0,116],[0]),([0,2,3,4,5,47,132],[],[0]),([0,2,3,4,5,49,137],[],[0]),([1,2,3,4,5,110,131],[0],[0]),([0,1,2,3,4,28,110],[64,143],[0]),([0,1,2,3,4,38,110],[64],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_28 = true := by decide +kernel
def v0Block6_29 : List NodeSpec := [([0,1,2,3,4,110,341],[63],[0]),([0,1,3,4,131,187],[30,114,127,128,211,447,893],[0]),([0,1,3,4,19,187,349],[127,211],[0]),([0,1,3,4,19,187,350],[30,127,211],[0]),([1,2,3,4,5,159,176],[0,62],[0]),([0,2,3,4,5,160,161],[],[0]),([0,1,2,4,5,159,177],[1,1323,1324],[0]),([0,1,2,4,5,159,164],[1327,1328],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_29 = true := by decide +kernel
def v0Block6_30 : List NodeSpec := [([1,2,3,5,63,159,167],[],[0]),([0,2,3,4,5,166,167],[],[0]),([1,2,3,5,63,159,166],[],[0]),([1,2,3,4,5,159,170],[0],[0]),([0,1,2,3,4,38,170],[64],[0]),([0,1,3,4,159,187],[30,127,162,211,893,1351],[0]),([0,1,3,4,24,187,349],[127,211,893,1118],[0]),([0,1,3,4,24,187,350],[127,211,893,1118,1354],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_30 = true := by decide +kernel
def v0Block6_31 : List NodeSpec := [([0,1,2,3,4,184,185],[30,207,209,1389],[0]),([0,1,2,3,4,158,200],[30,209],[0]),([0,1,2,3,4,158,201],[30,205,212,213],[0]),([0,1,2,3,158,185,199],[212,541,1396,1397],[0]),([0,1,2,3,4,158,197],[30,205],[0]),([0,1,2,3,4,186,187],[40,127,211],[0]),([0,1,2,3,4,158,350],[30,40,211],[0]),([0,1,2,3,4,28,81],[64,143],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_31 = true := by decide +kernel
def v0Block6_32 : List NodeSpec := [([1,2,3,4,5,65,216],[0,62],[0]),([0,2,3,4,5,72,204],[],[0]),([0,1,3,4,5,65,126],[8,1413],[0]),([0,1,3,4,5,65,75],[2,10],[0]),([0,2,3,4,5,73,205],[],[0]),([1,2,3,5,63,65,73],[],[0]),([1,2,3,4,5,65,81],[0,30,231],[0]),([0,1,2,3,4,38,81],[64],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_32 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0 ++ v0Block6_1 ++ v0Block6_2 ++ v0Block6_3 ++ v0Block6_4 ++ v0Block6_5 ++ v0Block6_6 ++ v0Block6_7 ++ v0Block6_8 ++ v0Block6_9 ++ v0Block6_10 ++ v0Block6_11 ++ v0Block6_12 ++ v0Block6_13 ++ v0Block6_14 ++ v0Block6_15 ++ v0Block6_16 ++ v0Block6_17 ++ v0Block6_18 ++ v0Block6_19 ++ v0Block6_20 ++ v0Block6_21 ++ v0Block6_22 ++ v0Block6_23 ++ v0Block6_24 ++ v0Block6_25 ++ v0Block6_26 ++ v0Block6_27 ++ v0Block6_28 ++ v0Block6_29 ++ v0Block6_30 ++ v0Block6_31 ++ v0Block6_32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := by
  unfold v0Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test6_0,v0Test6_1⟩,v0Test6_2⟩,v0Test6_3⟩,v0Test6_4⟩,v0Test6_5⟩,v0Test6_6⟩,v0Test6_7⟩,v0Test6_8⟩,v0Test6_9⟩,v0Test6_10⟩,v0Test6_11⟩,v0Test6_12⟩,v0Test6_13⟩,v0Test6_14⟩,v0Test6_15⟩,v0Test6_16⟩,v0Test6_17⟩,v0Test6_18⟩,v0Test6_19⟩,v0Test6_20⟩,v0Test6_21⟩,v0Test6_22⟩,v0Test6_23⟩,v0Test6_24⟩,v0Test6_25⟩,v0Test6_26⟩,v0Test6_27⟩,v0Test6_28⟩,v0Test6_29⟩,v0Test6_30⟩,v0Test6_31⟩,v0Test6_32⟩
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [([1,2,3,4,5,6,7,19],[1,2,4,5,7,8],[0]),([1,2,3,4,5,6,7,22],[4,5,9],[0]),([0,2,3,4,5,6,8,35],[1,13,14,15,22],[0]),([0,2,3,4,5,6,8,36],[18,19,23],[0]),([0,1,2,3,4,5,9,40],[1,21,29,30,31,32,33,34,35],[0]),([0,1,2,3,4,5,6,89],[1,28,30,36,37,38,39,40,41],[0]),([0,2,3,4,5,6,11,35],[1,46],[0]),([0,2,3,4,5,6,11,36],[48,49],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([0,2,3,4,5,6,11,40],[1,48,49],[0]),([0,2,3,4,5,6,11,41],[48,49],[0]),([0,2,3,4,5,6,11,45],[51],[0]),([0,2,3,4,5,6,96],[0,1,2,15,17,24,52,53],[0]),([0,1,2,3,4,5,11,40],[1,2,29,30,35,41,46,55,56],[0]),([0,1,2,3,4,5,6,94],[0,1,6,15,30,40,41,54,57,58],[0]),([0,1,2,3,4,5,96],[0,1,2,11,21,30,41,52,53,61,62,63,64],[0]),([0,1,2,3,4,5,13,31],[2,15,21,26,35,68,69],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([0,1,2,3,4,5,15,31],[15,21,26,41,76,77,78,79],[0]),([0,1,2,3,4,5,111],[0,1,2,11,21,26,29,41,61,62,63,64,82,83],[0]),([0,1,2,3,4,5,16,31],[15,21,26,61,62,76,77,88,89,90,91],[0]),([0,1,2,3,4,5,6,113],[1,30,38,39,41,92,94,95,96],[0]),([0,1,2,3,5,6,118],[6,14,17,24,26,29,35,41,45,62,101,103,105,106,107,108],[0]),([0,1,2,3,4,5,129],[0,1,2,6,14,17,21,24,29,30,41,61,62,63,64,111,112,113],[0]),([0,1,2,3,4,5,6,129],[6,24,38,39,41,111,113],[0]),([1,2,3,4,5,6,131],[2,7,15,21,30,114,116],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([0,1,2,3,4,5,6,131],[1,2,7,21],[0]),([0,2,3,4,5,6,21],[0,2,11,15,21,30,118,119,120],[0]),([0,1,3,4,5,19,31],[1,15,17,26,41,88,121,122,123],[0]),([0,1,3,4,5,6,19,31],[1,15,21,122,123],[0]),([0,1,2,3,4,6,19,39],[11,30,38,39,41,115,123,124,125,126,128,129],[0]),([0,1,2,4,5,6,19,40],[1,41,130,131,132],[0]),([0,1,2,4,5,6,19,41],[1,30,133,134],[0]),([0,1,2,3,4,6,19,46],[1,11,38,117,123,127,132,137,138],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Block7_4 : List NodeSpec := [([0,1,2,3,4,5,19,47],[15,21,26,30,41,129,135,136,137],[0]),([0,1,2,3,4,5,48],[0,1,2,15,21,30,41,61,62,63,64,139,140],[0]),([0,1,2,3,4,5,6,48],[0,2,15,21,38,39,140],[0]),([0,1,2,3,4,5,19,48],[1,15,21,26,30,41,129,137],[0]),([0,1,3,4,5,6,22,30],[1,26,142,143],[0]),([0,1,2,3,4,5,6,57],[24,30,38,39,148],[0]),([0,2,3,4,5,6,145],[0,2,11,15,21,29,35,41,126,150],[0]),([0,1,2,4,5,23,40],[1,26,30,35,130,152,153,154],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_4 = true := by decide +kernel
def v0Block7_5 : List NodeSpec := [([0,1,2,4,5,6,23,40],[1,41,130,132,154],[0]),([0,1,2,3,4,6,23,46],[1,11,38,117,127,132,158,159],[0]),([0,1,2,3,4,5,147],[0,1,2,21,35,41,61,62,63,64,126],[0]),([0,1,2,3,4,5,6,147],[0,15,21,38,39,126],[0]),([1,2,3,4,5,6,159],[2,15,21,45,62,160,161,162,163,164,165],[0]),([0,1,2,3,4,5,6,159],[0,1,2,21,160],[0]),([0,2,3,4,5,6,169],[0,2,15,21,45,62,166,167,168,169,170],[0]),([0,1,3,4,5,24,31],[1,15,17,26,61,88,171,172,173,174,175],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_5 = true := by decide +kernel
def v0Block7_6 : List NodeSpec := [([0,1,3,4,5,6,24,31],[1,15,21,88,172,173,174],[0]),([0,1,2,3,4,5,6,172],[1,21,30,38,39,40,62,176,177,178,179],[0]),([0,1,2,3,4,5,24,160],[26,61,62,93,176,181,182,183],[0]),([0,1,2,3,4,5,175],[0,1,2,15,21,30,41,45,61,62,63,64,184,185,186,187],[0]),([0,1,2,3,4,5,6,175],[0,2,15,21,38,39,186,187],[0]),([0,1,2,3,4,5,24,175],[1,15,26,61,62,181,182],[0]),([0,1,3,4,5,6,25,30],[1,26,190,191,192],[0]),([0,1,2,3,4,5,6,181],[1,26,30,96,193,194,195,196],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_6 = true := by decide +kernel
def v0Block7_7 : List NodeSpec := [([0,1,2,3,4,5,6,182],[62,200,201],[0]),([0,1,2,3,4,6,27,40],[15,17,31,38,203,205],[0]),([0,1,2,3,4,6,27,41],[30,38,203,205,208],[0]),([0,1,2,3,4,6,158],[11,17,26,30,38,39,85,205,209,211,212,213],[0]),([0,1,2,3,4,191],[11,17,30,38,64,85,203,206,218,219,220,221],[0]),([0,1,2,3,4,6,191],[11,17,38,39,63,85,203,206,218,219],[0]),([0,1,2,3,4,27,191],[21,30,38,63,64,202,203,205,207,216,217,218,219,221,222],[0]),([0,1,2,3,4,27,195],[21,30,38,64,203,205,207,216,217,223,224,225],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_7 = true := by decide +kernel
def v0Block7_8 : List NodeSpec := [([0,1,2,3,4,5,29,35],[1,30,41,61,62,226,232,233],[0]),([0,1,2,3,4,5,29,36],[1,30,41,61,62,93,228,229,234,235],[0]),([0,1,2,4,5,146],[1,8,26,30,236],[0]),([0,1,2,3,4,6,30,39],[11,26,38,115,124,125,126,240],[0]),([0,1,2,3,4,5,30,40],[1,17,21,29,30,31,32,35,130,240,241,242],[0]),([0,1,2,3,4,5,6,152],[1,30,38,39,40,41,132,243],[0]),([0,1,2,3,4,5,31,35],[15,26,61,62,88,232,233,245],[0]),([0,1,2,3,4,5,31,36],[15,26,62,76,77,93,234,235],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_8 = true := by decide +kernel
def v0Block7_9 : List NodeSpec := [([0,1,2,3,4,5,31,40],[15,21,26,29,30,31,32,35,41,76,77],[0]),([0,1,2,3,4,5,31,41],[15,21,26,30,41,76,77,208,247],[0]),([0,1,2,3,4,5,6,107],[0,1,6,15,21,30,38,39,41,132,248],[0]),([0,1,2,3,4,5,31,45],[10,15,21,26,44,61,62,88,249,250],[0]),([1,2,3,4,5,6,65],[2,22,30,45,62,231,251,253,254],[0]),([0,1,2,3,4,5,6,65],[0,1,2,22,62],[0]),([0,1,2,4,5,6,35,40],[1,41,44,153,260,261,262],[0]),([0,1,2,4,5,6,35,41],[1,30,263,264,265,266],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_9 = true := by decide +kernel
def v0Block7_10 : List NodeSpec := [([0,1,2,3,4,5,35,72],[41,61,62,232,233,259],[0]),([0,1,2,3,4,5,80],[0,2,21,26,41,45,61,62,63,64,267,268,269,270],[0]),([0,1,2,3,4,5,6,80],[0,2,62,269,270],[0]),([0,1,2,3,4,5,35,80],[1,41,61,62],[0]),([0,1,2,4,5,6,36,40],[1,41,153,262,273],[0]),([0,1,2,3,4,5,6,85],[38,39,62,274,275],[0]),([0,1,2,3,4,6,139],[11,14,17,26,30,38,39,85,115,126,143,277,278,279,280],[0]),([0,1,2,3,4,6,39,40],[29,31,38,39,41,125,126],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_10 = true := by decide +kernel
def v0Block7_11 : List NodeSpec := [([0,1,2,3,4,140],[11,26,38,64,85,125,128,239,283,284,285,286],[0]),([0,1,2,3,4,6,140],[17,24,38,39,63,85,125,126,239,283,284,285],[0]),([0,1,2,3,4,5,88],[0,1,2,21,26,41,61,62,63,64,241],[0]),([0,1,2,3,4,5,40,45],[29,30,35,44,61,62,153,249,250],[0]),([0,1,2,3,4,6,40,90],[39,126,127,288,289],[0]),([0,1,2,3,4,41,46],[1,8,12,39,63,117,123,127,138,159,208,266,291,292,293,294,295],[0]),([0,1,2,3,4,5,6,102],[1,30,41,61,96,303,304],[0]),([0,2,3,4,5,7,8,35],[2,8,306,307],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_11 = true := by decide +kernel
def v0Block7_12 : List NodeSpec := [([0,2,3,4,5,7,8,36],[309,310],[0]),([1,2,3,4,5,7,115],[1,17,26,35,41,97,98,306,317],[0]),([0,1,2,3,5,7,118],[6,17,26,35,41,62,101,103,105,106,107,108,306,317,318],[0]),([0,1,2,3,4,5,7,131],[1,2,7,21],[0]),([0,1,2,3,4,7,19,39],[115,126,315,316,319,320],[0]),([0,1,2,3,4,5,19,49],[8,307],[0]),([0,1,2,3,4,5,19,50],[2,135,136,307],[0]),([0,1,2,3,4,5,7,159],[0,1,2,21,160],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_12 = true := by decide +kernel
def v0Block7_13 : List NodeSpec := [([0,1,2,3,4,5,7,172],[2,8,30,62,176,177,315,316],[0]),([0,1,2,3,4,5,24,233],[2,61,62,307],[0]),([0,1,2,3,4,5,7,181],[2,8,30],[0]),([0,1,2,3,4,7,158],[11,17,26,30,205,209,211,212,213,315,316,321,324],[0]),([0,1,2,3,4,5,33,35],[8,26,61,62,307],[0]),([0,1,2,3,4,5,33,36],[8,61,62,93,332,333],[0]),([0,1,2,3,4,5,7,65],[0,1,2,22,62],[0]),([0,1,2,3,4,5,35,230],[2,61,62],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_13 = true := by decide +kernel
def v0Block7_14 : List NodeSpec := [([0,1,2,3,4,7,139],[11,17,26,30,115,126,277,278,279,280,306,315,316,321],[0]),([0,1,3,4,5,8,35,58],[13,22,26,346],[0]),([0,1,3,4,5,8,36,58],[23,348,349],[0]),([0,1,3,4,10,39,58],[40,115,123,124,319,320,352,353,355],[0]),([0,1,3,4,5,10,58,133],[],[0]),([0,1,3,4,5,58,246],[0,21,26,123,150,346,356,357],[0]),([0,1,2,3,5,58,250],[1,8,41,62,150,346,360,363,364,366,368,369,370,371,372],[0]),([0,1,2,3,4,5,254],[0,1,2,8,21,30,40,41,61,62,63,64,346,360,379,380,381],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_14 = true := by decide +kernel
def v0Block7_15 : List NodeSpec := [([0,1,2,3,4,5,58,254],[41,379,380],[0]),([1,2,3,4,5,58,88],[2,8,21,30,241,287,382,383],[0]),([0,1,2,3,4,5,58,88],[2,21,26,241,375,376],[0]),([1,2,3,4,5,13,58,88],[0,2,8,30,67],[0]),([0,1,2,3,4,5,44,58],[2,21,26,341],[0]),([0,2,3,4,5,13,58,235],[1,2,6,26,360],[0]),([0,2,3,4,5,13,203],[1,8,26,41,127],[0]),([0,2,3,4,5,13,58,203],[2,26],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_15 = true := by decide +kernel
def v0Block7_16 : List NodeSpec := [([0,1,2,3,4,13,27,58],[21,26,30,202,205,222],[0]),([0,1,3,4,5,13,58,105],[2,21,30,65,387],[0]),([0,1,3,4,5,13,58,106],[2,26,30,388],[0]),([0,1,2,3,4,13,39,58],[26,30,41,115,124,320,360],[0]),([0,1,2,4,5,13,58,133],[8,26,30,41],[0]),([0,1,2,4,5,13,58,238],[6,26,30],[0]),([0,1,2,3,4,5,13,221],[1,41,68,69,70,71],[0]),([0,1,2,3,4,5,58,135],[0,21,362,368,375,376],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_16 = true := by decide +kernel
def v0Block7_17 : List NodeSpec := [([0,1,2,3,4,5,263],[0,1,21,41,61,62,63,64,389,390],[0]),([0,1,2,3,4,5,13,263],[1,26,41],[0]),([0,1,2,3,4,5,58,263],[0,2,21],[0]),([0,2,3,4,5,14,235],[2,8,11,26,41,384],[0]),([0,2,3,4,5,14,58,235],[1,8,26],[0]),([0,1,2,3,4,14,27,58],[11,21,26,203],[0]),([0,1,2,3,4,14,39,58],[6,11,26,125],[0]),([0,1,2,3,4,5,13,58],[0,2,21,26,65],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_17 = true := by decide +kernel
def v0Block7_18 : List NodeSpec := [([0,1,2,3,4,5,269],[0,2,6,8,21,41,61,62,63,64,346,398,399],[0]),([0,1,2,3,4,5,58,269],[1,375,376],[0]),([0,1,2,4,5,15,133],[1,26,30,35,40,386,400,401],[0]),([0,1,2,4,5,15,58,133],[26,41,386],[0]),([0,1,2,3,4,5,266],[0,1,2,21,30,35,40,41,61,62,63,64],[0]),([0,1,2,3,4,5,58,266],[0,21,41],[0]),([1,2,3,4,5,58,101],[2,8,21,62,96,150,301,302,368,402,403],[0]),([0,1,2,3,4,5,58,101],[0,21,26,62,150,301],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_18 = true := by decide +kernel
def v0Block7_19 : List NodeSpec := [([0,1,2,3,4,5,272],[0,1,21,30,41,61,62,63,64,368,406,407,408,409],[0]),([0,1,2,3,4,5,58,272],[0,21,62],[0]),([0,1,2,3,4,5,58,277],[62],[0]),([0,2,3,4,5,6,235],[0,2,8,11,416,417],[0]),([0,1,2,3,4,5,61,235],[0,2,8,21,30,35,41,417,418,419],[0]),([0,1,2,3,5,63,235],[0,8,10,91,416,417,420,421,422,423,424,425,426],[0]),([0,1,2,3,4,5,19,235],[2,7,8,11,21,26,30,41,129,137,417],[0]),([0,1,2,3,4,28,235],[11,21,26,30,64,143,384,417,427,428,431,432,433],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_19 = true := by decide +kernel
def v0Block7_20 : List NodeSpec := [([0,1,2,3,4,38,235],[11,26,30,41,64,384,417,434,435,436,437,438],[0]),([0,1,2,3,4,5,133,235],[1,2,7,8,26,30,41,114,132,386],[0]),([0,1,2,3,4,5,58,136],[1,6,8,30,41,375,376],[0]),([0,1,2,3,4,5,165,235],[2,8,61,62,160,162,439,440],[0]),([0,1,2,3,4,5,19,203],[1,21,35,123,442],[0]),([0,1,2,3,4,5,23,203],[1,21,123,442],[0]),([0,1,2,3,4,5,24,203],[1,21,61,62,91,123,442],[0]),([0,1,2,3,4,5,26,203],[1,61,62,123,442],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_20 = true := by decide +kernel
def v0Block7_21 : List NodeSpec := [([0,1,2,3,4,27,203],[21,26,30,202,203,205,216,217,224,442],[0]),([0,1,2,3,4,5,34,203],[1,61,123,442],[0]),([0,1,2,3,4,5,35,203],[1,61,62,441],[0]),([0,1,2,3,4,5,36,203],[1,62,93,123,442],[0]),([0,1,2,3,4,5,37,203],[1,61,62,96],[0]),([0,1,2,3,4,39,203],[26,30,41,63,115,124,125,128,281,282,319,442],[0]),([0,1,2,3,4,5,133,203],[1,2,30,35,41,386],[0]),([0,1,2,3,4,5,203,238],[1,41,123,442],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_21 = true := by decide +kernel
def v0Block7_22 : List NodeSpec := [([0,1,2,3,4,5,58,138],[0,2,21,26,30,40,41],[0]),([0,1,2,3,4,5,165,203],[1,61,62,199,439],[0]),([0,1,2,3,4,5,203,239],[1,61,62,150,368],[0]),([0,1,2,3,4,58,158],[11,26,30,40,205,209,211,212,213,375,376,404,444,445,446,447],[0]),([1,2,3,4,5,58,65],[21,22,30,62,150,231,254,368,448,449,450],[0]),([0,1,2,3,4,5,58,65],[0,21,22,26,62,150],[0]),([0,1,2,3,4,5,58,208],[2,21,26,62,451],[0]),([0,1,2,3,4,5,241],[0,1,2,21,41,61,62,63,64,150,368,452,453,454,455],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_22 = true := by decide +kernel
def v0Block7_23 : List NodeSpec := [([0,1,2,3,4,5,58,241],[0,21,62],[0]),([0,1,2,3,4,5,58,211],[2,21,26],[0]),([0,1,2,3,4,5,58,242],[62],[0]),([0,1,2,3,4,5,58,247],[1,2,8,21,35,41],[0]),([0,1,2,3,4,5,58,260],[0,1,2,8,21],[0]),([0,1,2,3,4,5,58,286],[1,2,8,61,199,362],[0]),([0,1,2,3,4,5,59,88],[2,21,26,241,472,473],[0]),([0,1,2,3,4,5,44,59],[2,21,26,341],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_23 = true := by decide +kernel
def v0Block7_24 : List NodeSpec := [([0,1,3,4,5,13,59,105],[2,21,67,475],[0]),([0,1,2,3,4,5,13,296],[21,70,71],[0]),([0,1,2,3,4,297],[40,63,64,115,128,473,489,490,491,492,493],[0]),([0,1,2,3,4,5,300],[0,1,2,8,21,30,40,41,61,62,63,64,499,501,502,512,513,514,515],[0]),([0,1,2,4,5,60,94],[0,2,8,26,30,40,41,54,501,509,517,518],[0]),([0,1,2,3,4,5,301],[0,1,2,21,30,40,41,54,61,62,63,64,502,519,520,521],[0]),([0,1,2,4,14,27,60],[40,132,202,205,222,224,502,523,524,525],[0]),([0,1,2,3,4,27,298],[21,26,40,63,202,203,205,216,217,224,528,529,530,531,532],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_24 = true := by decide +kernel
def v0Block7_25 : List NodeSpec := [([0,1,2,4,60,158],[11,26,30,40,205,207,209,213,445,509,538,539,540,542],[0]),([0,1,2,3,4,302],[40,63,64,205,508,538,543,544,545,546,547],[0]),([0,1,2,3,4,27,302],[21,30,63,64,202,203,205,207,216,217,222,508,543,545,546],[0]),([1,2,3,4,5,61,64],[1,8,13,17,20,24,26,41,553,554,555,556],[0]),([0,1,2,3,5,61,70],[1,8,17,26,62,96,553,554,560,561,562,563,564,565,566,567,568],[0]),([0,1,2,3,4,5,61,87],[21,25,30,41],[0]),([0,1,2,4,12,27,61],[30,40,132,202,205,222,447,554,578,579,580],[0]),([0,1,2,3,4,5,61,101],[0,30,41,62,301],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_25 = true := by decide +kernel
def v0Block7_26 : List NodeSpec := [([0,1,2,3,4,5,24,229],[1,21,30,35,61,62,132,592],[0]),([0,1,2,3,4,5,25,229],[1,61,62,199],[0]),([0,1,2,3,4,27,229],[21,26,30,63,132,202,203,205,216,217,224,592],[0]),([0,1,2,3,4,5,61,159],[0,21,30,41,160],[0]),([0,1,2,3,4,5,61,169],[2,30,35,40,41,62,168,599],[0]),([0,1,2,3,4,5,61,179],[2,30,35,41,602],[0]),([0,1,2,4,61,158],[11,17,26,30,63,205,209,213,418,419,445,586,605,606,607],[0]),([0,1,2,3,5,312],[8,62,506,612,615,616,620,621,622,623,624],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_26 = true := by decide +kernel
def v0Block7_27 : List NodeSpec := [([0,1,2,3,5,62,312],[0,61,62,506,611,612,615,617,618,619,620,623,625,626],[0]),([1,2,3,5,62,87],[8,25,27,62,611,625,627,628,629,630,631],[0]),([0,1,2,3,5,62,87],[0,25,61,62,611,617,618,619,625,626],[0]),([0,1,2,3,5,317],[8,62,373,612,617,631,643,644,645,646,647],[0]),([0,1,2,3,5,62,317],[0,61,62,373,611,612,615,617,618,619,644,646],[0]),([1,2,3,5,62,88],[8,10,62,93,241,287,382,625,626,648,649],[0]),([0,1,2,3,5,62,88],[0,61,62,241,611,612,615,617,618,619,625,626],[0]),([0,1,2,3,5,323],[62,99,615,617,662,663,664,665,666,667],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_27 = true := by decide +kernel
def v0Block7_28 : List NodeSpec := [([0,1,2,3,5,62,323],[0,61,62,99,611,612,615,617,618,619,625,626,663,666],[0]),([1,2,3,5,62,131],[7,62,114,116,611,626,668,669,670,671],[0]),([0,1,2,3,5,62,131],[0,7,61,62,611,612,618,619,625,626],[0]),([0,1,2,3,5,63,68],[0,8,62,405,420,421,423,424,425,426,681,684,685,686,687,688,689],[0]),([0,1,2,3,5,329],[8,17,24,61,91,405,507,681,684,690,691,692,693,694],[0]),([0,1,2,3,5,63,87],[0,25,61,420,421,423,424,425,426],[0]),([0,1,2,3,5,63,94],[0,8,17,62,405,420,421,423,424,425,426,517,518,681,684,687,701],[0]),([0,1,2,3,5,330],[8,61,96,374,405,423,681,704,705,706,707,708],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_28 = true := by decide +kernel
def v0Block7_29 : List NodeSpec := [([0,1,2,3,5,63,88],[0,61,62,241,420,421,423,424,425,426,681,684],[0]),([0,1,2,3,5,44,63],[8,61,62,341,420,421,424,425,426,684],[0]),([0,1,2,3,13,27,63],[17,202,217,224,405,420,422,424,425,684,709,710,712,713,714],[0]),([0,1,2,3,5,13,63,105],[71,420,421,422],[0]),([0,1,2,3,13,39,63],[35,96,124,282,405,423,424,425,426,709,710,719,720,721,722],[0]),([0,1,2,3,13,63,284],[62,71,91,96,405,422,424,425,649,709,710,721,725,726,727,728,729,730,737],[0]),([0,1,2,3,5,13,63,332],[62,71,421,422,738],[0]),([0,1,2,3,14,27,63],[202,217,224,405,420,422,424,425,525,684,687,714,739,740,741],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_29 = true := by decide +kernel
def v0Block7_30 : List NodeSpec := [([0,1,2,3,14,39,63],[96,124,282,319,405,423,424,425,426,721,722,739,740,742,743],[0]),([0,1,2,3,5,13,63],[0,8,62,65,96,420,421,423,425,426,684],[0]),([0,1,2,3,14,63,284],[62,96,395,405,424,425,721,725,728,729,730,737,739,740,744,745],[0]),([0,1,2,3,5,63,339],[0,8,62,91,405,420,421,423,424,425,426,681,684,687,754,755,756,757],[0]),([0,1,2,3,5,63,338],[0,8,62,71,96,384,420,421,423,424,425,426,681,684,687,763,764],[0]),([0,1,2,3,5,63,116],[0,35,62,96,420,421,422,423,425,426,684,767,768,769],[0]),([0,1,2,3,5,340],[17,61,96,100,423,684,770,771,772,773,774],[0]),([0,1,2,3,5,63,131],[0,7,61,420,421,424,425,426,681],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_30 = true := by decide +kernel
def v0Block7_31 : List NodeSpec := [([0,1,2,3,5,21,63],[0,62,118,119,120,150,420,421,422,423,424,425,426],[0]),([0,1,2,3,5,63,145],[0,35,62,150,420,421,423,425,426],[0]),([0,1,2,3,63,158],[17,209,212,213,405,424,425,426,445,718,781,782,783],[0]),([0,1,2,3,63,331],[91,150,217,305,405,425,426,541,784,785,786,787],[0]),([0,1,2,3,5,63,342],[0,62,91,150,405,420,421,422,423,424,425,426,792,793,794,795],[0]),([0,1,2,3,280,284],[12,150,405,426,724,730,790,791,796,797,798],[0]),([0,1,2,3,63,139],[17,277,279,280,405,425,426,684,804,805,806,807,808,809],[0]),([0,1,2,3,63,334],[17,96,282,305,405,425,426,807,816,817,818,819,820],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_31 = true := by decide +kernel
def v0Block7_32 : List NodeSpec := [([0,1,2,3,5,63,337],[0,35,62,71,96,405,420,421,422,423,425,426,684,830],[0]),([0,1,2,3,63,335],[12,150,405,425,426,730,737,832,833,834,835,836,837],[0]),([0,1,2,3,63,336],[17,96,405,424,425,426,729,732,737,838,839,840,841],[0]),([0,1,2,3,4,5,63,88],[61,62,241,425,426],[0]),([0,1,2,3,4,5,35,64],[8,61,62],[0]),([0,1,2,3,4,5,36,64],[8,13,61,62,93,556,848],[0]),([0,1,3,4,5,344],[2,8,11,21,40,127,150,853,854,855,856],[0]),([0,1,2,3,5,13,70],[1,8,26,62,71,96,127,506,560,561,563,565,567,568,861],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_32 = true := by decide +kernel
def v0Block7_33 : List NodeSpec := [([0,1,2,3,4,5,347],[0,1,2,8,21,40,41,61,62,63,64,127,499],[0]),([0,1,2,3,4,8,158],[11,17,26,30,40,205,209,211,212,213,405,446,510,511,616,865],[0]),([0,1,2,3,27,70],[17,26,150,203,217,224,405,565,567,568,861,866,867,868],[0]),([0,1,2,3,4,8,148],[20,30,115,127,128,129,384,405,429,430,510,511,674,807,872],[0]),([0,1,2,3,28,70],[127,384,405,433,564,565,567,568,616,680,871,873,874],[0]),([0,1,2,3,4,5,8,65],[1,2,13,21,22,26,62,507,875],[0]),([0,2,3,4,5,8,208],[2,21,30,62,150,405,507,876,877,878],[0]),([0,1,2,3,4,5,82],[0,2,21,41,61,62,63,64,150,405,507,879,880,881],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_33 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_33 = true := by decide +kernel
def v0Block7_34 : List NodeSpec := [([0,1,2,3,4,5,8,82],[2,21,62,506,507,879],[0]),([0,1,2,3,4,5,8,83],[1,13,23,35,62,93,507,882],[0]),([0,1,2,3,4,5,8,86],[62,506,507,883],[0]),([0,1,3,4,8,187],[20,26,30,64,127,211,384,405,511,737,865,887,892],[0]),([0,1,2,4,38,68],[26,30,63,127,384,499,688,886,890,897,898,899],[0]),([0,1,2,3,38,70],[26,127,384,438,560,564,567,568,737,886,900,901,902],[0]),([0,1,2,3,39,70],[24,26,96,125,282,319,560,567,568,905,906,907],[0]),([0,1,2,3,4,5,141],[0,1,8,17,21,26,30,41,61,62,63,64,93,132,384,910,911],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_34 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_34 = true := by decide +kernel
def v0Block7_35 : List NodeSpec := [([0,1,2,3,5,68,70],[1,8,26,62,123,127,405,506,560,561,563,565,567,568,912,913],[0]),([0,1,2,3,5,69,71],[1,8,26,61,127,507,917,918,919,920,921,922,923,924,925,926],[0]),([0,1,2,3,5,306],[8,17,24,62,96,561,564,934,935,936,937,938,939],[0]),([0,1,2,3,5,70,71],[8,61,150,405,506,507,561,568,919,920,921,925,926],[0]),([0,1,2,3,4,39,87],[30,40,41,63,115,124,128,281,282,319,320,630,940,941,942,943,944],[0]),([0,1,2,3,4,5,87,142],[21,25,30,40,41,150,629],[0]),([0,1,2,3,4,5,87,91],[30,40,41],[0]),([0,1,2,3,4,5,351],[0,1,2,8,21,40,41,61,62,63,64,127,392],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_35 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_35 = true := by decide +kernel
def v0Block7_36 : List NodeSpec := [([0,1,2,3,4,38,87],[27,30,41,64,384,434,435,436,437,438,940,941,948,949],[0]),([0,1,2,3,4,352],[27,33,63,64,127,434,436,950,951,952,953,954],[0]),([0,1,2,3,4,38,352],[33,63,64,384,434,435,436,437,438,951],[0]),([0,1,2,3,4,353],[11,34,40,63,64,115,128,320,405,634,957,958,959,960],[0]),([0,1,2,3,4,39,243],[30,40,41,63,115,124,125,128,281,282,319,964,965,966],[0]),([0,1,3,4,10,187],[30,127,211,354,384,575,737,782,974,975,976],[0]),([0,1,2,3,4,355],[63,64,127,354,434,575,886,950,979,980,981,982],[0]),([0,1,2,3,4,245],[40,63,64,115,125,128,319,405,574,637,984,985,986,987],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_36 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_36 = true := by decide +kernel
def v0Block7_37 : List NodeSpec := [([0,1,2,3,4,5,35,93],[17,46,61,62,232,233],[0]),([0,1,2,3,4,5,36,93],[17,62,93,234,235,994,995],[0]),([0,1,2,3,5,11,250],[1,8,41,54,60,62,150,363,364,369,370,371,372,373,996],[0]),([0,1,2,3,4,11,158],[11,17,26,30,40,55,56,205,209,211,212,213,324,446,640],[0]),([0,1,2,3,4,11,148],[17,26,30,50,55,56,115,127,128,129,429,430,807,872],[0]),([0,1,2,3,4,5,11,65],[1,2,21,22,26,46,60,62,875],[0]),([0,2,3,4,5,11,207],[1,8,21,30,60,62,127,150,1001,1002],[0]),([0,1,2,3,4,5,99],[0,1,10,21,41,60,61,62,63,64,150,405,1003,1004],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_37 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_37 = true := by decide +kernel
def v0Block7_38 : List NodeSpec := [([0,1,2,3,4,5,11,83],[2,35,46,60,93],[0]),([0,1,2,3,4,5,103],[0,2,6,8,21,30,41,61,62,63,64,132,517,518,1010],[0]),([0,1,2,3,4,27,248],[21,26,40,63,202,203,205,216,217,224,1023,1024,1025,1026,1027],[0]),([0,1,2,4,5,357],[2,6,8,11,40,41,96,127,1032,1033,1034,1035],[0]),([0,1,2,3,27,250],[40,150,203,205,217,224,364,371,372,1037,1041],[0]),([0,1,2,3,4,308],[11,40,63,64,203,205,224,377,405,581,643,1042,1043,1045],[0]),([0,1,2,3,4,27,308],[21,63,64,202,203,205,216,217,377,581,1043,1045],[0]),([0,1,2,3,28,250],[40,150,364,366,371,372,384,431,433,737,871,1048,1049],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_38 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_38 = true := by decide +kernel
def v0Block7_39 : List NodeSpec := [([0,1,2,3,4,359],[40,63,64,127,361,378,431,871,1050,1051,1052,1053],[0]),([0,1,2,3,5,251],[8,62,150,363,366,1038,1040,1058,1059,1060],[0]),([0,1,2,3,4,5,24,88],[10,11,21,26,61,62,181,182,241,287],[0]),([0,1,2,3,4,5,25,88],[10,21,26,61,62,197,198,199,241],[0]),([0,1,2,3,4,27,88],[11,21,26,30,63,202,203,205,216,217,222,224,287,383,649,650,711],[0]),([0,1,2,3,4,5,88,221],[8,10,11,21,26,29,30,123,287,1064],[0]),([0,1,2,3,4,5,88,222],[2,10,11,21,26,30,143,241,287,1066],[0]),([0,1,2,3,4,5,88,223],[2,11,21,26,123,241,287,1067],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_39 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_39 = true := by decide +kernel
def v0Block7_40 : List NodeSpec := [([0,1,2,3,4,5,88,224],[11,21,26,143,287,1068],[0]),([0,1,2,3,4,39,88],[12,26,29,30,41,63,93,115,124,125,126,281,282,287,320,383,650,1069],[0]),([0,1,2,3,4,5,88,225],[2,10,61,62,241,305,1070],[0]),([0,1,2,3,4,5,88,226],[10,11,61,62,287,305,1071],[0]),([0,1,2,3,4,88,227],[11,30,64,123,143,287,305,383,384,385,649,650,680,1072,1073,1074],[0]),([0,1,2,3,4,5,88,105],[0,8,10,11,21,26,67,241,475,1078],[0]),([0,1,2,3,4,5,88,106],[0,8,10,11,21,26,241,287,1079,1080],[0]),([0,1,2,3,4,5,13,223],[0,2,8,21,26,68,69],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_40 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_40 = true := by decide +kernel
def v0Block7_41 : List NodeSpec := [([0,1,2,3,4,5,13,159],[1,2,30,41,62,65,71,160,439],[0]),([0,1,2,3,4,5,364],[0,1,2,10,21,40,41,61,62,63,64,67,71,1086,1087,1088,1089],[0]),([0,1,2,3,4,5,13,178],[2,17,62,65,71,188,199,1090],[0]),([0,1,3,4,27,105],[11,17,26,30,64,67,222,475,1078,1091,1092,1093,1094],[0]),([0,1,2,4,13,158],[11,26,30,63,68,205,213,324,653,716,717,1096,1099],[0]),([0,1,2,3,4,28,88],[21,26,30,64,143,287,427,428,431,432,433,871,1102],[0]),([0,1,2,3,4,5,13,267],[0,2,21,40,70,71,387],[0]),([0,1,2,3,5,13,262],[26,62,71,96,1075,1076,1077,1104,1105,1106,1108,1109,1110],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_41 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_41 = true := by decide +kernel
def v0Block7_42 : List NodeSpec := [([0,1,2,3,5,13,105,262],[70,1075,1106,1109],[0]),([0,1,2,3,4,5,13,264],[0,1,2,26,30,41,1111],[0]),([0,1,2,3,4,38,88],[26,30,41,64,207,287,434,435,436,437,438,886,1116],[0]),([0,1,2,3,4,13,187],[26,30,40,66,68,69,127,205,211,541,782,1096,1117,1118,1119],[0]),([0,1,2,3,4,13,139],[26,30,68,69,115,126,128,277,278,279,280,405,653,1120],[0]),([0,1,2,3,4,5,24,228],[6,8,21,30,35,61,62,132,296,300],[0]),([0,1,2,3,4,5,25,228],[8,62,199],[0]),([0,1,2,3,4,27,228],[21,26,30,63,132,202,203,205,216,217,222,224,300,1121],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_42 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_42 = true := by decide +kernel
def v0Block7_43 : List NodeSpec := [([0,1,2,3,4,39,228],[12,26,30,41,63,115,124,125,126,281,282,300,319,320,1122],[0]),([0,1,2,3,4,5,367],[0,1,2,8,21,26,41,61,62,63,64,127,395,1128,1129],[0]),([0,1,2,3,4,5,14,159],[1,2,6,30,40,41,62,160,391,395,439],[0]),([0,1,2,3,4,5,368],[0,1,2,6,21,40,41,61,62,63,64,93,392,395,1131,1132,1133],[0]),([0,1,2,3,4,5,14,178],[1,17,199,391,395],[0]),([0,1,2,3,4,14,187],[26,30,40,127,205,211,384,393,396,397,541,782,1117,1118,1119],[0]),([0,1,2,3,4,14,139],[26,30,115,126,128,277,278,279,280,396,397,405,656,1120],[0]),([0,1,2,3,4,27,100],[11,21,26,40,63,202,205,216,217,222,224,291,447,1138],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_43 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_43 = true := by decide +kernel
def v0Block7_44 : List NodeSpec := [([0,1,2,4,15,158],[11,26,30,40,78,205,213,324,405,659,1142,1143,1144,1145],[0]),([0,1,2,3,4,374],[11,40,63,64,78,205,222,405,659,1148,1149,1150,1151],[0]),([0,1,2,3,4,375],[40,63,64,74,79,127,428,431,1154,1155,1156,1157,1158],[0]),([0,1,2,3,4,5,101,270],[21,26,44,62,150,1163,1164],[0]),([0,1,2,3,4,5,101,271],[21,26,62,150,301,1165,1166],[0]),([0,1,2,3,4,5,101,215],[30,41,62,93,96,301],[0]),([0,1,2,3,4,5,101,114],[30,41,44,62,96,1167,1168],[0]),([0,1,2,3,4,28,101],[21,30,64,150,302,427,431,432,433,737,1170,1171],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_44 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_44 = true := by decide +kernel
def v0Block7_45 : List NodeSpec := [([0,1,2,3,4,376],[30,63,86,90,127,150,428,433,737,1172,1173,1174,1175],[0]),([0,1,2,3,4,38,101],[26,30,41,64,302,434,435,437,438,737,1182,1183],[0]),([0,1,2,3,4,377],[26,63,86,90,96,127,436,438,737,950,1184,1185,1186,1187],[0]),([0,1,2,3,4,5,130],[0,1,2,10,11,14,21,26,29,41,61,62,63,64,111,113],[0]),([0,1,2,3,4,28,116],[17,21,26,30,40,64,427,428,431,432,433,769,1209,1210,1211,1212],[0]),([0,1,2,3,4,27,117],[21,26,40,63,202,203,205,216,217,224,1214,1216,1217,1218,1219],[0]),([0,1,2,4,18,158],[11,17,26,30,109,143,205,211,213,662,1222,1223,1226],[0]),([0,1,2,3,27,118],[17,26,40,105,107,108,205,217,1229,1230],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_45 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_45 = true := by decide +kernel
def v0Block7_46 : List NodeSpec := [([0,1,2,4,18,148],[26,30,98,110,115,128,430,807,1233,1234],[0]),([0,1,2,3,28,118],[17,40,103,105,107,108,431,433,680,1235,1236],[0]),([0,1,2,3,5,119],[17,62,101,103,1237,1238,1239,1240,1241,1242],[0]),([0,1,2,3,4,5,47,131],[1,2,17,21,30,116,150,386,1243,1244],[0]),([0,1,2,3,4,5,131,132],[1,2,7,21,30,116,150,1243,1244],[0]),([0,1,2,3,4,5,131,137],[1,2,7,21],[0]),([0,1,2,3,4,5,49,131],[1,2],[0]),([0,1,2,3,4,39,131],[12,30,40,63,115,124,125,281,282,320,386,671,1243,1244,1245,1246],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_46 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_46 = true := by decide +kernel
def v0Block7_47 : List NodeSpec := [([0,1,2,3,4,20,39],[30,40,41,63,115,124,125,281,282,319,1248,1250,1251,1252,1253],[0]),([0,1,2,3,4,5,110],[0,1,2,10,11,21,30,41,61,62,63,64],[0]),([0,1,2,3,4,21,38],[30,40,41,64,119,434,435,436,437,438,950,1254,1255,1256,1257],[0]),([0,1,2,3,4,38,131],[30,64,114,434,435,436,437,438,886,1243,1244,1260,1261],[0]),([0,1,3,4,19,187],[26,30,114,127,128,137,205,211,737,782,1262,1263],[0]),([0,1,3,4,19,139],[26,30,115,126,128,129,278,405,674,1266,1267,1268],[0]),([0,1,2,3,4,5,153],[0,2,14,21,26,30,40,41,61,62,63,64,148,1280],[0]),([0,1,2,4,22,158],[17,30,40,63,146,205,209,211,213,677,1289,1290,1291],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_47 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_47 = true := by decide +kernel
def v0Block7_48 : List NodeSpec := [([0,1,2,4,22,148],[30,64,115,141,147,430,807,1294],[0]),([0,1,3,4,22,187],[26,30,40,64,127,141,147,205,211,541,737,1297],[0]),([0,1,3,4,22,139],[17,26,30,63,115,146,277,278,677,1300,1301,1302],[0]),([0,1,2,3,4,5,155],[0,1,2,11,21,35,41,61,62,63,64,126,1314,1315],[0]),([0,1,2,3,4,5,159,160],[1,2,17,40,62,439,1320,1321,1322,1325],[0]),([0,1,2,3,4,5,159,161],[1,2,21,40,62,160,1320,1321,1326,1329],[0]),([0,1,2,3,4,5,159,167],[1,2,8,21,62,160],[0]),([0,1,2,3,4,5,159,166],[1,2,62,439,1330],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_48 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_48 = true := by decide +kernel
def v0Block7_49 : List NodeSpec := [([0,1,2,3,4,5,159,162],[21,30,40,41,62,160,1331,1332],[0]),([0,1,2,3,4,5,159,163],[30,40,41,62,439,1333,1334],[0]),([0,1,2,3,4,5,170],[0,1,2,21,30,41,61,62,63,64,166,168,1342,1343,1344,1345],[0]),([0,1,2,3,4,38,169],[30,40,41,64,168,170,434,435,436,437,438,737,1340,1341,1346],[0]),([0,1,2,3,4,38,159],[30,41,64,162,434,435,436,437,438,737,886,1320,1321,1349,1350],[0]),([0,1,3,4,24,187],[26,30,40,127,162,182,211,737,893,1118,1351,1352,1353,1355],[0]),([0,1,2,3,4,382],[40,63,64,162,182,434,438,737,1356,1357,1358,1359],[0]),([0,1,2,3,4,5,183],[0,2,10,11,14,21,26,30,41,45,61,62,63,64,199,200,1371,1372],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_49 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_49 = true := by decide +kernel
def v0Block7_50 : List NodeSpec := [([0,1,2,3,4,38,179],[17,26,30,41,64,434,435,436,437,438,602,737,1369,1370,1374,1375],[0]),([0,1,3,4,25,187],[17,26,30,64,127,189,198,211,541,737,893,1118,1353,1384,1385],[0]),([0,1,2,3,4,158,184],[11,17,30,63,209,211,212,213,445,1389,1390,1391],[0]),([0,1,2,3,4,158,185],[11,26,30,63,127,205,209,211,212,213,405,1392,1393,1394,1395],[0]),([0,1,2,3,4,158,186],[11,26,30,63,205,209,210,211,212,213,324,1398,1399,1400],[0]),([0,1,2,3,4,158,187],[11,17,26,30,63,64,127,205,209,211,212,213,445,446,1117,1118,1119,1353],[0]),([0,1,2,3,4,28,65],[21,30,64,150,231,254,427,428,432,433,449,871,1401,1402,1403],[0]),([0,1,2,3,4,28,208],[21,30,64,150,427,428,431,432,433,877,1404,1405,1406],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_50 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_50 = true := by decide +kernel
def v0Block7_51 : List NodeSpec := [([0,1,2,3,4,383],[63,64,150,234,271,431,433,737,1408,1409,1410,1411],[0]),([0,1,2,3,4,5,65,72],[1,2,45,62,150,231,875,1403,1412,1414],[0]),([0,1,2,3,4,5,65,204],[1,2,22,30,62,150,231,252,1403,1415],[0]),([0,1,2,3,4,5,65,205],[1,2,22,62,1416,1417],[0]),([0,1,2,3,4,5,65,73],[1,2,62,875,1418],[0]),([0,1,2,3,4,5,65,66],[21,26,62,150,875,1420,1421],[0]),([0,1,2,3,4,5,65,67],[21,22,26,62,150,1422,1423],[0]),([0,1,2,3,4,5,81],[0,2,10,11,21,26,30,41,45,61,62,63,64,267,270],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_51 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_51 = true := by decide +kernel
def v0Block7_52 : List NodeSpec := [([0,1,2,3,4,38,208],[26,30,41,64,405,434,435,436,437,438,950,1405,1406,1431,1433,1434],[0]),([0,1,2,3,4,38,65],[26,30,64,231,254,434,435,436,437,438,886,1403,1442,1443],[0]),([0,1,2,3,4,5,217],[0,1,2,10,11,21,26,29,41,45,61,62,63,64,274,1451,1452],[0]),([0,1,2,3,4,187,349],[11,17,26,30,64,127,211,782,1117,1118,1464,1465,1466],[0]),([0,1,2,3,4,187,350],[26,30,64,127,211,384,782,1117,1118,1354,1467,1468,1469],[0]),([0,1,2,3,139,218],[17,26,128,279,280,405,808,1470,1471,1472,1473,1474],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_52 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_52 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3 ++ v0Block7_4 ++ v0Block7_5 ++ v0Block7_6 ++ v0Block7_7 ++ v0Block7_8 ++ v0Block7_9 ++ v0Block7_10 ++ v0Block7_11 ++ v0Block7_12 ++ v0Block7_13 ++ v0Block7_14 ++ v0Block7_15 ++ v0Block7_16 ++ v0Block7_17 ++ v0Block7_18 ++ v0Block7_19 ++ v0Block7_20 ++ v0Block7_21 ++ v0Block7_22 ++ v0Block7_23 ++ v0Block7_24 ++ v0Block7_25 ++ v0Block7_26 ++ v0Block7_27 ++ v0Block7_28 ++ v0Block7_29 ++ v0Block7_30 ++ v0Block7_31 ++ v0Block7_32 ++ v0Block7_33 ++ v0Block7_34 ++ v0Block7_35 ++ v0Block7_36 ++ v0Block7_37 ++ v0Block7_38 ++ v0Block7_39 ++ v0Block7_40 ++ v0Block7_41 ++ v0Block7_42 ++ v0Block7_43 ++ v0Block7_44 ++ v0Block7_45 ++ v0Block7_46 ++ v0Block7_47 ++ v0Block7_48 ++ v0Block7_49 ++ v0Block7_50 ++ v0Block7_51 ++ v0Block7_52
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩,v0Test7_4⟩,v0Test7_5⟩,v0Test7_6⟩,v0Test7_7⟩,v0Test7_8⟩,v0Test7_9⟩,v0Test7_10⟩,v0Test7_11⟩,v0Test7_12⟩,v0Test7_13⟩,v0Test7_14⟩,v0Test7_15⟩,v0Test7_16⟩,v0Test7_17⟩,v0Test7_18⟩,v0Test7_19⟩,v0Test7_20⟩,v0Test7_21⟩,v0Test7_22⟩,v0Test7_23⟩,v0Test7_24⟩,v0Test7_25⟩,v0Test7_26⟩,v0Test7_27⟩,v0Test7_28⟩,v0Test7_29⟩,v0Test7_30⟩,v0Test7_31⟩,v0Test7_32⟩,v0Test7_33⟩,v0Test7_34⟩,v0Test7_35⟩,v0Test7_36⟩,v0Test7_37⟩,v0Test7_38⟩,v0Test7_39⟩,v0Test7_40⟩,v0Test7_41⟩,v0Test7_42⟩,v0Test7_43⟩,v0Test7_44⟩,v0Test7_45⟩,v0Test7_46⟩,v0Test7_47⟩,v0Test7_48⟩,v0Test7_49⟩,v0Test7_50⟩,v0Test7_51⟩,v0Test7_52⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([1,2,3,4,5,6,7],[0,1,2,3,4,5,6,10,11,12],[0]),([0,2,3,4,5,6,8],[0,1,13,14,15,16,17,18,19,20,21,24],[0]),([0,1,2,3,4,5,6,9],[0,1,2,8,11,15,17,21,25,26,27,28,29,33,34,38,39,42,43,44,45],[0]),([0,2,3,4,5,6,11],[0,1,2,10,14,15,17,21,24,46,47,48,49,50],[0]),([0,1,2,3,4,5,6,11],[0,1,2,8,11,15,21,29,38,39,44,45,46,47,48,49,50,54,55,56,59,60],[0]),([0,1,2,3,4,5,6,13],[0,1,2,8,11,15,17,29,35,38,39,41,44,45,65,66,67,68,69,70,71],[0]),([0,1,2,3,4,5,6,15],[0,1,2,8,11,15,17,29,30,38,39,41,44,45,72,73,74,75,78,79,80,81],[0]),([0,1,2,3,4,5,6,16],[0,1,2,15,17,29,38,39,44,45,61,62,84,85,86,87,89,90,91,92,93],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([0,1,2,3,4,5,6,18],[0,1,2,6,14,15,17,21,24,26,29,30,35,38,39,41,44,45,97,98,99,100,109,110],[0]),([0,1,2,3,4,5,6,19],[0,1,2,7,15,17,21,26,29,30,38,39,41,44,45,114,129,135,136,137],[0]),([0,1,2,3,4,5,6,22],[0,1,2,9,14,15,17,21,24,26,29,30,38,39,40,41,44,45,141,144,145,146,147],[0]),([0,1,2,3,4,5,6,23],[0,1,2,6,15,21,26,29,30,35,38,39,41,44,45,149,151,155,156,157,158],[0]),([0,1,2,3,4,5,6,24],[0,1,2,10,15,21,26,29,38,39,44,45,61,62,85,93,160,162,176,180,181,182],[0]),([0,1,2,3,4,5,6,25],[0,1,2,10,14,15,17,21,26,29,38,39,44,45,61,62,85,93,188,189,193,197,198,199],[0]),([0,1,2,3,4,6,27],[11,15,17,21,26,38,39,63,85,132,202,203,204,205,216,217],[0]),([0,1,2,3,4,5,29],[1,8,15,26,30,41,61,62,63,64,123,226,227,228,229,230],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([0,1,2,3,4,5,6,30],[0,1,2,8,15,17,21,26,29,38,39,40,44,45,143,150,237,238,240,242,244],[0]),([0,1,2,3,4,5,31],[0,1,2,15,17,21,26,30,41,61,62,63,64,76,77,123,172,245,246],[0]),([0,1,2,3,4,5,6,31],[0,1,2,8,15,17,21,24,29,38,39,44,45,76,77,123,172,245,246],[0]),([0,1,2,3,4,5,6,35],[0,1,2,10,15,17,22,30,38,39,41,44,45,61,62,85,232,233,254,259],[0]),([0,1,2,3,4,5,6,36],[0,1,2,10,15,17,23,29,30,35,38,39,41,44,45,61,62,85,93,234,235,271,272],[0]),([0,1,2,3,4,6,39],[11,24,29,30,38,39,41,63,85,115,123,124,125,128,276,281,282],[0]),([0,1,2,3,4,5,40],[0,1,2,21,26,29,30,31,32,41,61,62,63,64,93,132,241,260,287],[0]),([0,1,2,3,4,5,6,40],[0,1,2,8,15,17,29,31,32,38,39,41,44,45,132,241,260,287],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([0,1,2,3,4,5,6,41],[0,1,2,8,15,17,29,30,35,38,39,40,41,44,45,96,208,247,264,290,291],[0]),([0,1,2,3,4,5,42],[1,8,21,26,29,30,61,62,63,64,93,132,296,297,298,299,300],[0]),([0,1,2,3,4,5,6,45],[0,1,15,17,29,38,39,44,45,61,62,85,96,150,249,250,301,302],[0]),([0,1,2,3,4,6,46],[1,24,38,39,64,85,123,127,132,138,143,294,305],[0]),([0,2,3,4,5,7,8],[0,1,2,8,13,17,20,21,24,306,307,308,309,310],[0]),([0,2,3,4,5,7,11],[0,2,8,10,11,21,46,50,306,307,311,312,313],[0]),([0,1,2,3,4,5,7,18],[0,1,2,6,8,17,21,26,30,35,41,97,98,99,100,109,110,306,307,314,315,316,317,318],[0]),([0,1,2,3,4,5,7,19],[0,1,2,7,8,17,21,26,30,41,114,129,135,136,137,307,314,315,316,317,318],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([0,1,2,3,4,5,7,22],[0,1,2,8,9,17,21,24,26,30,40,41,141,144,145,146,147,306,307,314,315,316,317,318],[0]),([0,1,2,3,4,5,7,23],[0,1,2,6,8,21,26,30,35,41,149,151,155,156,157,158,307,314,315,316,317,318],[0]),([0,1,2,3,4,5,7,24],[0,1,2,8,10,21,26,61,62,93,160,162,176,181,182,307,314,315,316,317,318,321,322],[0]),([0,1,2,3,4,5,7,25],[0,1,2,8,10,17,21,26,61,62,93,188,189,193,197,198,199,306,307,314,315,316,317,318,321],[0]),([0,1,2,3,4,7,27],[11,17,21,26,63,132,202,205,216,217,222,224,307,315,316,321,323],[0]),([0,1,2,3,4,5,32],[2,8,10,11,17,26,30,41,61,62,63,64,307,325,326,327,328,329],[0]),([0,1,2,3,4,5,33],[0,1,2,8,21,26,30,41,61,62,63,64,123,307,330,331,332,333,334],[0]),([0,1,2,3,4,5,7,35],[0,1,2,8,10,17,22,30,41,61,62,232,233,254,259,307,314,315,316,318,321],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([0,1,2,3,4,5,7,36],[0,1,2,8,10,17,23,30,35,41,61,62,234,235,271,272,307,314,315,316,317,318,321],[0]),([0,1,2,3,4,7,39],[11,24,30,41,63,115,123,124,128,281,282,315,316,317,319,320,321,335],[0]),([0,1,2,3,4,5,43],[0,1,2,8,21,26,30,41,61,62,63,64,93,132,317,336,337,338,339,340],[0]),([0,1,2,3,4,5,44],[2,10,11,21,26,30,61,62,63,64,317,341,342,343,344,345],[0]),([0,1,3,4,5,8,58],[0,2,8,13,20,21,26,123,346,347,348,349],[0]),([0,1,3,4,5,10,58],[0,2,8,21,26,40,150,346,350,351,352,353,354],[0]),([0,1,2,3,4,5,12,58],[0,1,2,8,21,26,30,40,41,346,358,359,360,361,362,368,373,374,375,376,377,378],[0]),([0,1,2,3,4,5,13,58],[0,1,2,8,21,26,30,41,65,66,67,68,69,70,71,360,362,368,375,376],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Block8_6 : List NodeSpec := [([0,1,2,3,4,5,14,58],[0,1,2,8,21,26,30,41,346,360,362,368,375,376,391,392,393,394,395,396,397],[0]),([0,1,2,3,4,5,15,58],[0,1,2,8,21,26,30,35,40,41,72,74,75,78,79,80,81,360,362,368,375,376],[0]),([0,1,2,3,4,5,16,58],[0,1,2,8,21,26,61,62,84,86,87,89,90,92,150,360,362,368,375,376,404,405],[0]),([0,1,2,3,4,5,17,58],[0,1,2,8,10,21,26,61,62,150,346,360,362,368,375,376,404,405,410,411,412,413,414,415],[0]),([0,1,2,3,4,5,235],[0,2,6,10,11,17,21,26,30,41,61,62,63,64,416,417],[0]),([0,1,2,3,4,5,58,235],[0,1,2,6,8,10,17,21,26,123,360,362,368,375,376,416,417],[0]),([0,1,2,3,4,5,203],[0,1,8,21,26,30,41,61,62,63,64,127,441,442],[0]),([0,1,2,3,4,5,58,203],[0,1,2,8,21,26,123,346,360,362,368,375,376,441,442],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_6 = true := by decide +kernel
def v0Block8_7 : List NodeSpec := [([0,1,2,3,4,27,58],[11,21,26,40,64,132,202,205,216,217,375,376,404,443],[0]),([0,1,2,3,4,5,35,58],[0,8,10,21,22,26,30,41,61,62,150,232,233,254,259,362,368,375,376,404],[0]),([0,1,2,3,4,5,36,58],[0,8,10,21,23,26,30,35,41,61,62,93,150,234,235,271,272,360,362,368,375,376,404],[0]),([0,1,2,3,4,39,58],[11,26,30,41,63,115,123,124,128,281,282,360,375,376,404,456],[0]),([0,1,2,3,4,5,133],[0,1,2,7,21,26,30,61,62,63,64,93,114,132,386,405,457],[0]),([0,1,2,3,4,5,58,133],[0,7,8,21,26,30,41,93,114,123,360,362,368,375,376,386,405,457],[0]),([0,1,2,3,4,5,58,238],[0,6,8,21,26,30,35,40,41,96,360,362,368,375,376,458,459,460,461,462,463],[0]),([0,1,2,3,4,5,134],[1,2,17,26,30,40,61,62,63,64,93,386,405,464,465,466],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_7 = true := by decide +kernel
def v0Block8_8 : List NodeSpec := [([0,1,2,3,4,5,58,165],[0,8,21,26,61,62,96,150,160,162,360,362,368,375,376,404,405,439,467],[0]),([0,1,3,4,5,8,59],[0,2,8,13,20,21,24,150,468,469,470,471],[0]),([0,1,2,3,4,5,13,59],[0,1,2,8,17,21,26,30,40,41,65,66,67,68,69,70,71,472,473,474,476,477],[0]),([0,1,2,3,4,5,14,59],[0,1,2,8,17,21,26,30,40,41,391,392,393,394,395,396,397,468,472,473,474,476,477],[0]),([0,1,2,3,4,5,293],[0,2,11,17,21,30,41,61,62,63,64,150,478,479,480,481,482],[0]),([0,1,2,3,4,5,294],[0,1,8,21,24,30,41,61,62,63,64,150,483,484,485,486,487],[0]),([0,1,2,3,4,39,59],[11,24,30,40,41,63,115,124,128,281,282,472,473,474,488,489],[0]),([0,1,2,3,4,5,295],[0,1,2,21,30,40,61,62,63,64,150,474,494,495,496,497,498],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_8 = true := by decide +kernel
def v0Block8_9 : List NodeSpec := [([0,1,2,3,4,5,8,60],[0,1,2,8,13,20,21,26,30,40,41,96,499,500,501,502,503,504,505,506,507,508,509,510,511],[0]),([0,1,2,3,4,5,11,60],[0,1,2,8,17,21,26,30,40,41,46,50,54,55,56,59,60,500,502,504,505,508,509,516],[0]),([0,1,2,4,5,14,60],[0,2,8,17,40,41,96,391,393,501,509,522,523,524],[0]),([0,1,2,3,4,5,220],[0,2,10,11,21,26,40,41,61,62,63,64,96,241,287],[0]),([0,1,2,3,4,5,298],[0,1,8,21,26,40,41,61,62,63,64,96,526,527,528,529,533],[0]),([0,1,2,4,5,22,60],[0,8,9,21,30,40,41,96,141,500,502,509,534,535,536],[0]),([0,1,2,3,4,27,60],[11,21,26,40,63,202,205,216,217,500,508,509,537,538],[0]),([0,1,2,3,4,5,299],[0,1,2,21,26,30,40,41,61,62,63,64,96,500,548,549,550,551,552],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_9 = true := by decide +kernel
def v0Block8_10 : List NodeSpec := [([0,1,2,3,4,5,8,61],[0,1,2,8,13,17,20,21,24,26,30,35,41,418,419,499,506,507,510,511,553,554,557,558,559,562],[0]),([0,1,2,3,4,5,9,61],[0,1,2,8,17,21,25,26,27,28,30,33,34,35,40,41,42,43,418,419,557,559,562,569],[0]),([0,1,2,3,4,5,10,61],[0,1,2,8,21,26,30,35,40,41,350,354,418,419,553,557,559,562,570,571,572,573,574,575],[0]),([0,1,2,3,4,5,11,61],[0,1,2,8,17,21,24,26,30,35,41,46,50,54,55,56,59,60,418,419,554,557,559,562,576],[0]),([0,1,2,4,5,12,61],[0,2,8,17,30,35,40,41,96,358,361,419,553,577,578,579],[0]),([0,1,2,4,5,14,61],[0,2,8,17,30,41,93,132,391,393,419,553,583,584,585],[0]),([0,1,2,3,4,5,16,61],[0,1,2,8,17,30,35,41,61,62,84,86,87,89,90,92,96,405,418,419,557,559,562,586,587],[0]),([0,1,2,3,4,5,17,61],[0,1,2,8,17,30,35,41,61,62,96,405,410,411,412,413,414,415,418,419,553,557,559,562,586,588],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_10 = true := by decide +kernel
def v0Block8_11 : List NodeSpec := [([0,1,2,3,4,5,237],[0,2,10,11,21,26,30,35,41,61,62,63,64,126,589,590],[0]),([0,1,2,3,4,5,229],[0,1,8,21,26,30,35,41,61,62,63,64,93,127,591,592],[0]),([0,1,2,4,5,18,61],[0,8,17,21,30,35,41,96,97,98,419,554,557,593,594,595],[0]),([0,1,2,4,5,22,61],[0,8,9,21,30,41,132,141,405,419,554,557,596,597,598],[0]),([0,1,2,3,4,5,24,61],[0,8,10,21,26,30,35,40,41,61,62,93,160,162,176,181,182,418,419,557,559,562,586,600,601],[0]),([0,1,2,3,4,5,25,61],[0,8,10,17,21,26,30,35,41,61,62,93,96,188,189,193,197,198,418,419,554,557,559,562,586,603],[0]),([0,1,2,3,4,27,61],[11,17,21,26,30,63,132,202,205,216,217,418,419,447,557,586,604],[0]),([0,1,2,3,4,5,231],[0,1,2,21,26,30,35,41,61,62,63,64,93,97,98,405,608,609],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_11 = true := by decide +kernel
def v0Block8_12 : List NodeSpec := [([0,1,2,3,4,39,61],[24,30,35,40,41,64,115,124,126,281,282,418,419,586,610],[0]),([0,1,2,3,5,8,62],[0,8,10,13,20,61,93,506,611,612,613,614,615,616,617,618,619],[0]),([0,1,2,3,5,9,62],[0,8,10,25,27,42,61,93,611,617,618,619,625,632,633,634],[0]),([0,1,2,3,5,10,62],[0,8,61,93,199,350,354,572,611,612,617,618,619,635,636,637],[0]),([0,1,2,3,5,11,62],[0,8,10,17,46,50,59,61,93,611,615,617,618,619,625,638,639,640],[0]),([0,1,2,3,5,12,62],[0,8,17,61,358,361,373,611,612,617,618,619,641,642,643],[0]),([0,1,2,3,5,13,62],[0,8,10,17,61,65,66,70,611,617,618,619,625,626,651,652,653],[0]),([0,1,2,3,5,14,62],[0,8,10,17,61,93,391,393,394,611,612,617,618,619,626,654,655,656],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_12 = true := by decide +kernel
def v0Block8_13 : List NodeSpec := [([0,1,2,3,5,15,62],[0,8,10,17,35,61,72,74,80,611,617,618,619,625,657,658,659],[0]),([0,1,2,3,5,18,62],[0,8,10,17,35,61,97,98,99,611,615,617,618,619,660,661,662],[0]),([0,1,2,3,5,19,62],[0,7,8,10,17,61,114,135,199,611,617,618,619,626,672,673,674],[0]),([0,1,2,3,5,22,62],[0,8,9,10,17,61,93,141,144,611,615,617,618,619,626,631,675,676,677],[0]),([0,1,2,3,5,23,62],[0,8,10,35,61,149,151,155,199,611,617,618,619,678,679],[0]),([0,1,2,3,5,8,63],[0,8,13,17,20,24,62,91,150,405,420,423,425,426,506,507,681,682,683,684],[0]),([0,1,2,3,5,9,63],[0,8,17,25,27,42,43,62,150,405,420,421,423,425,426,695,696],[0]),([0,1,2,3,5,10,63],[0,8,62,150,350,354,405,420,423,425,426,572,573,681,697,698],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_13 = true := by decide +kernel
def v0Block8_14 : List NodeSpec := [([0,1,2,3,5,11,63],[0,8,17,24,46,50,59,60,62,91,150,405,420,421,423,425,426,684,699,700],[0]),([0,1,2,3,5,12,63],[0,8,17,62,96,358,361,373,374,405,420,423,425,426,681,702,703,704],[0]),([0,1,2,3,5,13,63],[0,8,17,62,65,66,70,71,91,405,420,421,423,424,425,426,709,710],[0]),([0,1,2,3,5,14,63],[0,8,17,62,91,391,393,394,395,405,420,423,424,425,426,681,739,740],[0]),([0,1,2,3,5,15,63],[0,8,17,35,62,72,74,80,81,96,405,420,421,423,425,426,704,746,747],[0]),([0,1,2,3,5,63,278],[0,8,17,61,62,91,96,150,405,420,421,423,425,426,748,749,750,751,752,753],[0]),([0,1,2,3,5,63,279],[0,8,17,61,62,96,150,405,420,423,425,426,681,752,758,759,760,761,762],[0]),([0,1,2,3,5,18,63],[0,8,17,35,62,96,97,98,99,100,150,420,423,425,426,684,765,766],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_14 = true := by decide +kernel
def v0Block8_15 : List NodeSpec := [([0,1,2,3,5,19,63],[0,7,8,17,62,114,135,136,150,405,420,423,424,425,426,775,776],[0]),([0,1,2,3,5,22,63],[0,8,9,17,62,141,144,145,150,405,420,423,424,425,426,684,704,777,778],[0]),([0,1,2,3,5,23,63],[0,8,35,62,149,150,151,155,156,420,423,425,426,779,780],[0]),([0,1,2,3,27,63],[17,150,202,216,217,405,420,425,426,752],[0]),([0,1,2,3,5,63,280],[0,8,61,62,91,150,405,420,423,425,426,704,788,789,790,791,796],[0]),([0,1,2,3,5,63,281],[0,8,17,61,62,96,150,405,420,423,425,426,799,800,801,802,803],[0]),([0,1,2,3,39,63],[24,96,124,281,282,405,423,425,426,752],[0]),([0,1,2,3,5,63,282],[0,8,17,61,62,91,96,150,405,420,423,424,425,426,821,822,823,824,825],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_15 = true := by decide +kernel
def v0Block8_16 : List NodeSpec := [([0,1,2,3,5,63,283],[0,8,17,35,61,62,150,405,420,423,425,426,826,827,828,829,831],[0]),([0,1,2,3,63,284],[24,62,96,150,405,425,426,724,725],[0]),([0,1,2,3,4,5,8,63],[0,1,2,8,13,20,21,61,62,91,150,405,420,423,425,426,499,506,507,510,511,616,682,683],[0]),([0,1,2,3,4,5,11,63],[0,1,2,8,10,17,21,46,50,54,55,56,59,60,61,62,91,150,405,420,423,425,426,640,699,700],[0]),([0,1,2,3,4,5,13,63],[0,1,2,8,10,17,30,41,61,62,65,66,67,68,69,70,71,91,96,405,420,423,425,426,653,709,710],[0]),([0,1,2,3,4,5,14,63],[0,1,2,8,17,30,41,61,62,91,96,391,392,393,394,395,396,397,405,420,423,425,426,656,739,740],[0]),([0,1,2,3,4,5,278],[0,2,21,26,30,41,61,62,63,64,96,150,405,748,749,750,751,753,842],[0]),([0,1,2,3,4,5,279],[0,1,21,26,30,41,61,62,63,64,96,150,405,758,759,760,761,762,843],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_16 = true := by decide +kernel
def v0Block8_17 : List NodeSpec := [([0,1,2,3,4,5,281],[0,1,2,30,41,61,62,63,64,96,150,405,420,799,800,801,802,803,844],[0]),([0,1,2,3,4,5,282],[0,1,2,21,26,30,61,62,63,64,150,405,423,821,822,823,824,825,845],[0]),([0,1,2,3,4,5,64],[0,1,2,8,13,17,20,21,24,26,30,41,61,62,63,64,556,846,847,848],[0]),([0,1,3,4,5,8,9],[1,2,8,11,21,127,150,849,850,851,852],[0]),([0,1,3,4,5,8,11],[0,1,2,8,10,11,13,21,46,127,857,858,859,860],[0]),([0,1,2,3,4,5,8,13],[1,2,8,11,13,21,26,30,40,41,65,67,68,69,70,71,127,499,506,507,510,511],[0]),([0,1,2,3,4,5,8,15],[1,2,8,13,21,26,30,40,41,72,75,78,79,80,81,96,127,499,506,507,510,511,862],[0]),([0,1,2,3,4,5,8,16],[1,2,8,13,21,61,62,84,87,89,90,92,127,150,199,405,499,506,507,510,511,616],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_17 = true := by decide +kernel
def v0Block8_18 : List NodeSpec := [([0,1,2,3,4,8,27],[11,17,21,26,40,63,64,132,202,203,205,216,217,224,510,511,616,863,864],[0]),([0,1,2,3,4,8,28],[20,21,30,63,64,127,150,384,427,431,432,433,510,511,869,870,871],[0]),([0,1,2,3,4,5,11],[0,2,17,21,30,41,46,54,55,56,59,61,62,63,64],[0]),([0,1,2,3,4,5,8,35],[1,2,10,13,21,22,26,30,41,61,62,150,232,233,259,405,506,507,510,511,616],[0]),([0,1,2,3,4,5,8,36],[1,2,10,13,21,23,30,41,61,62,93,150,234,235,272,499,506,507,510,511,616],[0]),([0,1,2,3,4,8,38],[20,26,30,41,64,127,384,405,434,435,437,438,499,510,511,884,885,886],[0]),([0,1,2,3,4,8,39],[11,24,26,30,41,63,115,123,124,125,128,281,282,319,499,510,511,616,903,904],[0]),([0,1,2,3,4,5,68],[0,1,2,8,21,26,30,41,61,62,63,64,93,132,405,499,685,686,890,908,909],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_18 = true := by decide +kernel
def v0Block8_19 : List NodeSpec := [([0,1,2,3,4,5,8,68],[1,2,8,13,21,26,41,93,123,127,405,499,506,507,510,511,685,686,890,908,909],[0]),([0,1,2,3,4,5,8,69],[1,2,8,13,21,26,30,40,41,96,127,499,506,507,510,511,914,915,916,917,927],[0]),([0,1,2,3,4,5,51],[0,1,8,26,30,61,62,63,64,928,929,930,931,932,933],[0]),([0,1,2,3,5,70],[1,8,26,62,96,506,561,565,567,568],[0]),([0,1,2,3,5,8,70],[1,8,26,61,96,123,127,150,405,506,507,561,565,567,568],[0]),([0,1,2,3,4,5,8,70],[1,8,13,21,61,62,96,127,150,405,499,506,507,510,511,561,565,567,568,616],[0]),([0,1,2,3,5,8,71],[1,8,26,62,93,127,506,616,920,921,925,926],[0]),([0,1,2,3,4,5,87],[0,2,8,21,25,27,30,40,41,61,62,63,64,150,629,940,941],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_19 = true := by decide +kernel
def v0Block8_20 : List NodeSpec := [([0,1,2,3,4,5,9,14],[1,2,8,21,25,26,28,30,33,34,40,41,42,43,127,391,392,394,395,396,397,945],[0]),([0,1,2,3,4,9,38],[26,27,28,30,33,34,40,41,64,127,434,435,436,437,438,946,947,950],[0]),([0,1,2,3,4,9,39],[11,28,30,33,34,40,41,63,115,124,128,281,282,320,405,634,955,956],[0]),([0,1,2,3,4,5,89],[0,2,21,28,30,36,37,40,41,61,62,63,64,93,150,405,961,962],[0]),([0,1,2,3,4,5,243],[0,1,8,21,30,41,61,62,63,64,150,350,354,963,964,965],[0]),([0,1,3,4,5,10,11],[2,8,11,21,127,150,967,968,969,970],[0]),([0,1,2,3,4,5,10,13],[1,2,8,21,26,30,40,41,65,67,68,69,70,71,127,350,570,572,573,574,575,971],[0]),([0,1,2,3,4,5,8],[0,1,2,8,13,21,30,41,61,62,63,64,499,506,510,511],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_20 = true := by decide +kernel
def v0Block8_21 : List NodeSpec := [([0,1,2,3,4,10,38],[30,40,41,64,127,354,384,434,435,437,438,570,574,575,886,950,972,973],[0]),([0,1,2,3,4,10,39],[11,30,40,41,63,115,123,124,125,128,281,282,319,355,405,570,574,575,637,983],[0]),([0,1,2,3,4,5,244],[0,1,8,21,30,40,41,61,62,63,64,93,150,405,570,988,989,990,991],[0]),([0,1,2,3,4,5,93],[0,1,2,8,17,21,24,26,30,41,46,50,61,62,63,64,992,993,994,995],[0]),([0,1,2,3,4,5,11,12],[1,2,8,21,26,30,40,41,46,54,55,56,59,60,127,358,359,373,374,377,378,996],[0]),([0,1,2,3,4,5,11,14],[1,2,8,11,21,26,30,40,41,46,54,55,56,59,60,127,391,392,394,395,396,397],[0]),([0,1,2,3,4,11,27],[11,17,21,26,40,55,56,63,64,132,202,205,216,217,222,640,997,998],[0]),([0,1,2,3,4,11,28],[17,21,26,30,50,55,56,63,64,127,150,427,428,431,432,433,999,1000],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_21 = true := by decide +kernel
def v0Block8_22 : List NodeSpec := [([0,1,2,3,4,5,11,35],[1,2,10,21,22,30,41,46,55,56,59,60,61,62,150,232,233,259,405,640],[0]),([0,1,2,3,4,5,11,36],[1,2,10,21,23,30,41,46,54,55,56,59,60,61,62,93,150,234,235,272,640],[0]),([0,1,2,3,4,11,38],[17,26,30,41,50,54,55,56,64,127,405,434,435,436,437,438,1005,1006],[0]),([0,1,2,3,4,11,39],[11,24,26,30,41,54,55,56,63,115,123,124,128,281,282,320,640,1007,1008],[0]),([0,1,2,3,4,5,94],[0,1,2,10,21,26,30,41,54,57,58,61,62,63,64,93,132,405,517,701,1009],[0]),([0,1,2,3,4,5,11,94],[1,2,10,11,17,21,26,41,46,54,55,56,57,58,59,60,517,701,1009],[0]),([0,1,2,3,4,5,11,95],[2,10,17,21,26,30,40,41,46,54,55,56,59,60,96,1011,1012,1013,1014,1015],[0]),([0,1,2,3,4,5,54],[0,2,10,17,26,30,61,62,63,64,1016,1017,1018,1019,1020,1021],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_22 = true := by decide +kernel
def v0Block8_23 : List NodeSpec := [([0,1,2,3,4,5,248],[0,1,8,21,26,40,41,61,62,63,64,96,358,361,1022,1023,1024],[0]),([0,1,2,4,5,12,13],[1,2,8,11,40,41,96,127,1028,1029,1030,1031],[0]),([0,1,2,3,4,5,14],[0,1,2,8,21,26,41,61,62,63,64,391,392,394,396,397],[0]),([0,1,2,3,4,12,27],[11,21,26,40,63,132,202,203,205,216,217,224,359,377,378,405,580,643,1036],[0]),([0,1,2,3,4,12,28],[21,26,30,40,64,127,359,361,377,378,384,427,431,432,433,871,1046,1047],[0]),([0,1,2,3,4,5,249],[0,1,8,17,21,26,40,41,61,62,63,64,96,359,1054,1055,1056,1057],[0]),([0,1,2,3,5,250],[1,8,41,62,150,363,371,372,373],[0]),([0,1,2,3,4,5,88],[0,1,2,8,10,21,26,29,30,41,61,62,63,64,241,287],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_23 = true := by decide +kernel
def v0Block8_24 : List NodeSpec := [([0,1,2,3,4,5,13,88],[0,1,2,8,10,11,29,30,41,65,66,67,68,69,70,71,241,287],[0]),([0,1,2,4,5,13,14],[0,1,2,8,10,11,30,41,65,391,1081,1082,1083,1084],[0]),([0,1,2,3,4,5,13,24],[1,2,10,21,26,30,40,41,61,62,65,67,68,69,70,71,160,176,181,182,653,1085],[0]),([0,1,2,3,4,5,13,25],[1,2,10,21,26,30,41,61,62,65,67,68,69,70,71,96,188,193,197,198,199,405,653],[0]),([0,1,2,3,4,13,27],[11,21,26,30,63,67,68,69,132,202,205,216,217,222,653,712,713],[0]),([0,1,2,3,4,13,28],[21,26,30,64,66,67,68,69,127,405,427,428,431,432,433,1100,1101],[0]),([0,1,2,3,4,5,105],[0,1,2,10,17,21,26,30,41,61,62,63,64,67,123,387,475,1078,1103,1104],[0]),([0,1,2,3,4,5,13,105],[1,2,10,11,21,30,41,65,67,68,69,70,71,387,475,1078,1103,1104],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_24 = true := by decide +kernel
def v0Block8_25 : List NodeSpec := [([0,1,2,3,4,5,13,106],[2,10,11,21,26,30,40,41,65,67,68,69,70,71,150,388,405,1079,1080,1112,1113],[0]),([0,1,2,3,4,13,38],[26,30,40,41,63,64,66,68,69,96,127,434,435,436,437,438,1114,1115],[0]),([0,1,2,3,4,13,39],[11,30,40,41,63,64,68,69,115,123,124,281,282,320,653,719,720],[0]),([0,1,2,3,4,5,228],[0,1,2,8,21,26,30,35,41,61,62,63,64,93,296,300],[0]),([0,1,2,4,5,14,15],[1,2,8,11,40,41,96,127,1123,1124,1125,1126],[0]),([0,1,2,3,4,5,14,16],[1,2,6,8,41,61,62,84,87,89,90,92,127,391,392,394,395,396,397,405,656,1127],[0]),([0,1,2,3,4,5,14,24],[1,2,6,10,21,26,30,40,41,61,62,93,160,176,181,182,391,392,394,395,396,397,656,1130],[0]),([0,1,2,3,4,5,14,25],[1,2,6,10,21,26,30,41,61,62,93,96,188,193,197,198,199,391,392,394,395,396,397,405,656],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_25 = true := by decide +kernel
def v0Block8_26 : List NodeSpec := [([0,1,2,3,4,14,27],[11,21,26,30,63,132,202,203,205,216,217,224,392,396,397,525,656,741],[0]),([0,1,2,3,4,14,28],[21,26,30,64,127,384,392,393,396,397,405,427,431,432,433,871,1134,1135],[0]),([0,1,2,3,4,5,14,92],[1,2,8,21,26,28,30,40,41,150,199,391,392,394,395,396,397],[0]),([0,1,2,3,4,5,104],[0,1,2,6,8,17,21,26,30,41,54,61,62,63,64,123,127,1009],[0]),([0,1,2,3,4,5,14,104],[1,2,6,8,21,30,41,54,132,391,392,394,395,396,397,1009],[0]),([0,1,2,3,4,14,38],[26,30,40,41,63,64,96,127,384,393,396,397,434,435,437,438,886,1136,1137],[0]),([0,1,2,3,4,14,39],[11,30,40,41,63,64,115,123,124,125,281,282,319,396,397,656,742,743],[0]),([0,1,2,3,4,5,13],[0,2,21,26,41,61,62,63,64,65,67,68,69,70],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_26 = true := by decide +kernel
def v0Block8_27 : List NodeSpec := [([0,1,2,3,4,5,100],[0,2,8,10,21,26,35,40,41,61,62,63,64,96,290,291],[0]),([0,1,2,3,4,15,27],[11,21,26,40,63,75,78,79,202,205,216,217,222,405,659,1140,1141],[0]),([0,1,2,3,4,15,28],[21,26,30,40,64,74,75,78,79,126,127,128,427,428,431,432,433,1152,1153],[0]),([0,1,2,3,4,5,108],[0,2,17,21,26,40,41,61,62,63,64,75,96,1159,1160,1161,1162],[0]),([0,1,2,3,4,5,101],[0,2,8,21,26,30,41,44,61,62,63,64,85,96,150,301,302,405],[0]),([0,1,2,3,4,16,28],[21,30,64,86,87,89,90,127,150,405,427,428,431,432,433,737,1169],[0]),([0,1,2,3,4,5,112],[0,2,17,21,26,30,41,61,62,63,64,87,96,150,405,1176,1177,1178,1179,1180],[0]),([0,1,2,3,4,16,38],[26,30,41,64,86,89,90,92,96,127,405,434,435,436,437,438,737,950,1181],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_27 = true := by decide +kernel
def v0Block8_28 : List NodeSpec := [([0,1,2,3,4,5,113],[0,2,21,26,30,41,61,62,63,64,92,94,95,96,150,405,1168,1188,1189],[0]),([0,1,2,3,4,5,274],[0,1,8,21,26,30,41,61,62,63,64,96,150,405,410,412,1190,1191,1192,1193],[0]),([0,1,2,3,4,17,28],[21,30,64,127,150,384,405,411,412,414,415,427,431,432,433,737,871,1194],[0]),([0,1,2,3,4,5,275],[0,1,8,10,17,21,26,30,41,61,62,63,64,96,150,411,1195,1196,1197,1198,1199],[0]),([0,1,2,3,4,17,38],[26,30,41,64,96,127,384,405,412,413,414,415,434,435,437,438,737,886,950,1200],[0]),([0,1,2,3,4,5,276],[0,1,8,10,21,26,30,41,61,62,63,64,96,150,405,413,1201,1202,1203,1204,1205],[0]),([0,1,2,3,4,5,115],[0,1,2,17,21,26,30,35,41,61,62,63,64,96,97,98,608,1206,1207,1208],[0]),([0,1,2,3,4,5,116],[0,2,10,11,21,26,41,61,62,63,64,96,767,768,1209,1210,1211],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_28 = true := by decide +kernel
def v0Block8_29 : List NodeSpec := [([0,1,2,3,4,5,117],[0,1,8,21,26,41,61,62,63,64,127,1213,1214,1215,1216,1217],[0]),([0,1,2,3,4,18,27],[11,17,21,26,40,63,64,109,110,202,205,216,217,662,1220,1221],[0]),([0,1,2,3,4,18,28],[17,21,26,40,63,64,98,109,110,127,150,427,431,432,433,1231,1232],[0]),([0,1,2,3,4,5,22],[0,1,2,9,21,30,40,41,61,62,63,64,144,146,147],[0]),([0,1,2,3,5,118],[26,41,62,99,101,105,107,108],[0]),([0,1,2,3,4,5,131],[0,1,2,7,21,30,61,62,63,64,114,116,150,386,1243,1244],[0]),([0,1,2,3,4,5,20],[0,1,8,21,30,41,61,62,63,64,127,150,1247,1248,1249,1250,1251],[0]),([0,1,2,3,4,5,21],[0,2,10,11,21,30,41,61,62,63,64,118,120,150,1254,1255,1256],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_29 = true := by decide +kernel
def v0Block8_30 : List NodeSpec := [([0,1,2,3,4,19,38],[30,40,41,63,64,114,127,129,137,434,435,437,438,950,1258,1259],[0]),([0,1,2,3,4,19,39],[11,30,40,41,63,64,115,124,129,137,281,282,405,674,1264,1265],[0]),([0,1,2,3,4,5,151],[0,1,2,9,21,26,30,40,41,61,62,63,64,141,405,1269,1270,1271,1272,1273],[0]),([0,1,2,3,4,5,52],[0,2,10,21,26,30,40,41,61,62,63,64,405,1274,1275,1276,1277,1278,1279],[0]),([0,1,2,3,4,5,53],[0,1,8,21,26,30,40,41,61,62,63,64,127,1281,1282,1283,1284,1285,1286],[0]),([0,1,2,3,4,22,27],[17,21,26,30,40,63,64,132,146,147,202,205,216,217,677,1287,1288],[0]),([0,1,2,3,4,22,28],[21,30,40,63,64,127,141,146,147,150,427,431,432,433,1292,1293],[0]),([0,1,2,3,4,22,38],[26,30,40,41,63,64,96,127,141,146,147,434,435,437,438,1295,1296],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_30 = true := by decide +kernel
def v0Block8_31 : List NodeSpec := [([0,1,2,3,4,22,39],[24,26,30,40,41,63,64,115,124,146,147,281,282,405,677,1298,1299],[0]),([0,1,2,3,4,22,55],[17,26,30,40,64,146,147,677,1303,1304,1305,1306],[0]),([0,1,2,3,4,22,56],[26,30,40,63,127,141,146,147,405,737,1307,1308,1309,1310],[0]),([0,1,2,3,4,5,154],[0,1,2,21,35,41,61,62,63,64,149,150,151,1311,1312,1313],[0]),([0,1,2,3,4,5,145],[0,2,10,11,21,35,41,61,62,63,64,128,150],[0]),([0,1,2,3,4,5,156],[0,1,8,21,41,61,62,63,64,150,1316,1317,1318,1319],[0]),([0,1,2,3,4,5,159],[0,1,2,21,30,40,41,61,62,63,64,160,162,439,440,1320,1321],[0]),([0,1,2,3,4,5,168],[0,1,8,21,30,40,41,61,62,63,64,127,1335,1336,1337,1338,1339],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_31 = true := by decide +kernel
def v0Block8_32 : List NodeSpec := [([0,1,2,3,4,5,169],[0,2,21,30,40,41,61,62,63,64,166,599,1340,1341,1347],[0]),([0,1,2,3,4,24,38],[30,40,41,64,127,162,176,181,182,434,435,437,438,737,1348],[0]),([0,1,2,3,4,5,172],[0,1,2,21,30,40,61,62,63,64,176,177,178,179,1360,1361],[0]),([0,1,2,3,4,5,178],[0,1,2,21,26,30,41,61,62,63,64,96,188,189,199,1090,1362,1363,1364,1365],[0]),([0,1,2,3,4,5,179],[0,2,21,26,30,41,61,62,63,64,96,199,1366,1367,1368,1369,1370,1373],[0]),([0,1,2,3,4,5,180],[0,1,8,21,26,30,41,61,62,63,64,127,1376,1377,1378,1379,1380,1381],[0]),([0,1,2,3,4,25,28],[21,30,40,63,64,127,189,197,198,199,405,427,431,432,433,1382],[0]),([0,1,2,3,4,25,38],[17,26,30,41,64,96,127,189,193,197,198,434,435,437,438,737,1383],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_32 = true := by decide +kernel
def v0Block8_33 : List NodeSpec := [([0,1,2,3,4,5,181],[0,1,2,21,26,30,61,62,63,64,96,193,194,195,196,1386,1387,1388],[0]),([0,1,2,3,4,158],[30,63,64,205,209,211,212,446,680],[0]),([0,1,2,3,4,28,35],[21,30,64,127,150,232,233,254,259,427,431,432,433,1401],[0]),([0,1,2,3,4,28,36],[21,40,64,93,126,127,150,234,235,271,272,427,431,432,433,737,1407],[0]),([0,1,2,3,4,148],[12,30,63,64,115,128,129,405,430,674],[0]),([0,1,2,3,4,5,65],[0,1,2,21,22,26,30,61,62,63,64,150,231,254,875,1403,1412,1419],[0]),([0,1,2,3,4,5,207],[0,1,8,21,26,30,41,61,62,63,64,127,150,1424,1425,1426,1427,1428,1429],[0]),([0,1,2,3,4,5,208],[0,2,21,26,30,41,61,62,63,64,150,451,1405,1406,1430,1431,1432],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_33 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_33 = true := by decide +kernel
def v0Block8_34 : List NodeSpec := [([0,1,2,3,4,5,79],[0,1,2,17,21,26,30,61,62,63,64,150,259,1435,1436,1437,1438,1439,1440],[0]),([0,1,2,3,4,35,38],[26,30,41,63,64,127,232,233,254,405,434,435,437,438,950,1441],[0]),([0,1,2,3,4,5,83],[0,1,2,21,23,26,35,41,61,62,63,64,150,271,882,1444,1445,1446],[0]),([0,1,2,3,4,5,211],[0,2,21,26,41,61,62,63,64,93,150,1447,1448,1449,1450,1453],[0]),([0,1,2,3,4,5,212],[0,1,8,21,26,41,61,62,63,64,127,150,1454,1455,1456,1457,1458],[0]),([0,1,2,3,4,5,84],[0,1,2,17,21,26,41,61,62,63,64,150,272,1459,1460,1461,1462,1463],[0]),([0,1,2,3,4,187],[12,26,63,64,205,211,405,1119,1353],[0]),([0,1,2,3,4,139],[17,26,63,64,115,126,128,143,277,278,279,680,1120],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_34 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_34 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0 ++ v0Block8_1 ++ v0Block8_2 ++ v0Block8_3 ++ v0Block8_4 ++ v0Block8_5 ++ v0Block8_6 ++ v0Block8_7 ++ v0Block8_8 ++ v0Block8_9 ++ v0Block8_10 ++ v0Block8_11 ++ v0Block8_12 ++ v0Block8_13 ++ v0Block8_14 ++ v0Block8_15 ++ v0Block8_16 ++ v0Block8_17 ++ v0Block8_18 ++ v0Block8_19 ++ v0Block8_20 ++ v0Block8_21 ++ v0Block8_22 ++ v0Block8_23 ++ v0Block8_24 ++ v0Block8_25 ++ v0Block8_26 ++ v0Block8_27 ++ v0Block8_28 ++ v0Block8_29 ++ v0Block8_30 ++ v0Block8_31 ++ v0Block8_32 ++ v0Block8_33 ++ v0Block8_34
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := by
  unfold v0Nodes8 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test8_0,v0Test8_1⟩,v0Test8_2⟩,v0Test8_3⟩,v0Test8_4⟩,v0Test8_5⟩,v0Test8_6⟩,v0Test8_7⟩,v0Test8_8⟩,v0Test8_9⟩,v0Test8_10⟩,v0Test8_11⟩,v0Test8_12⟩,v0Test8_13⟩,v0Test8_14⟩,v0Test8_15⟩,v0Test8_16⟩,v0Test8_17⟩,v0Test8_18⟩,v0Test8_19⟩,v0Test8_20⟩,v0Test8_21⟩,v0Test8_22⟩,v0Test8_23⟩,v0Test8_24⟩,v0Test8_25⟩,v0Test8_26⟩,v0Test8_27⟩,v0Test8_28⟩,v0Test8_29⟩,v0Test8_30⟩,v0Test8_31⟩,v0Test8_32⟩,v0Test8_33⟩,v0Test8_34⟩
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,12,21,38,39,41,44,61,62,63,64],[0]),([0,1,2,3,4,5,7],[0,2,8,12,21,41,61,62,63,64,314,315,316],[0]),([0,1,2,3,4,5,58],[0,12,21,26,41,61,62,63,64,362,375,376],[0]),([0,1,2,3,4,5,59],[0,12,21,40,41,61,62,63,64,150,472,473,476],[0]),([0,1,2,3,4,5,60],[0,12,21,40,41,61,62,63,64,96,504,508,509],[0]),([0,1,2,3,4,5,61],[0,12,21,30,35,41,61,62,63,64,418,419,559],[0]),([0,1,2,3,5,62],[0,12,61,618,619,680],[0]),([0,1,2,3,5,63],[0,12,61,62,425,426],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,2,3,4,5,63],[0,12,21,41,61,62,63,64,96,150,405,425,426,680],[0]),([0,1,2,3,4,5,8],[0,1,8,13,21,26,41,61,62,63,64,506,510,511],[0]),([0,1,2,3,4,5,9],[0,2,21,25,33,34,40,41,42,61,62,63,64,150],[0]),([0,1,2,3,4,5,10],[0,1,8,21,40,41,61,62,63,64,150,350,572,574,575],[0]),([0,1,2,3,4,5,11],[0,2,10,17,21,26,41,46,55,56,59,61,62,63,64],[0]),([0,1,2,3,4,5,12],[0,1,8,21,40,41,61,62,63,64,96,358,373,377,378],[0]),([0,1,2,3,4,5,13],[0,2,10,21,30,41,61,62,63,64,65,68,69,70],[0]),([0,1,2,3,4,5,14],[0,1,8,21,30,41,61,62,63,64,93,391,394,396,397],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Block9_2 : List NodeSpec := [([0,1,2,3,4,5,15],[0,2,21,40,41,61,62,63,64,72,78,79,80,96],[0]),([0,1,2,3,4,5,16],[0,2,21,41,61,62,63,64,84,89,90,96,150,405,680],[0]),([0,1,2,3,4,5,17],[0,1,8,10,21,41,61,62,63,64,96,150,405,410,414,415,680],[0]),([0,1,2,3,4,5,18],[0,21,26,41,61,62,63,64,96,97,99,109,110],[0]),([0,1,2,3,4,5,19],[0,7,21,30,41,61,62,63,64,129,135,137,150],[0]),([0,1,2,3,4,5,22],[0,9,21,26,30,40,41,61,62,63,64,144,146,147,405],[0]),([0,1,2,3,4,5,23],[0,21,41,61,62,63,64,149,150,155,157,158],[0]),([0,1,2,3,4,5,24],[0,21,40,41,61,62,63,64,160,181,182,680],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_2 = true := by decide +kernel
def v0Block9_3 : List NodeSpec := [([0,1,2,3,4,5,25],[0,21,26,41,61,62,63,64,96,188,197,198,680],[0]),([0,1,2,3,4,27],[21,63,64,202,216,680],[0]),([0,1,2,3,4,28],[12,21,63,64,427,432],[0]),([0,1,2,3,4,5,35],[0,21,22,30,41,61,62,63,64,150,232,233,680],[0]),([0,1,2,3,4,5,36],[0,21,23,41,61,62,63,64,150,234,235,680],[0]),([0,1,2,3,4,38],[12,41,63,64,435,437],[0]),([0,1,2,3,4,39],[41,63,64,124,281,680],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_3 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0 ++ v0Block9_1 ++ v0Block9_2 ++ v0Block9_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := by
  unfold v0Nodes9 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨v0Test9_0,v0Test9_1⟩,v0Test9_2⟩,v0Test9_3⟩
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5],[0,61,63,64],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_0 = true := by decide +kernel
def v0Nodes10 : List NodeSpec := v0Block10_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Nodes10 = true := v0Test10_0
def v0Bucket10 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 10 xs.toFinset) v0Bucket10 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket9Ok v0Check10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bound : Lower v0R v0G 11 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 4,3,19),(VAR 5,6,38)]) (by decide +kernel) v0Bucket10Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn (x : Fin 6 → Bool) := (16927035114738215040 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.and, [1,2]⟩, ⟨.or, [2,4]⟩, ⟨.and, [2,5]⟩, ⟨.or, [3,4]⟩, ⟨.and, [0,10]⟩, ⟨.or, [3,9]⟩, ⟨.or, [7,11]⟩, ⟨.and, [8,12]⟩, ⟨.or, [6,14]⟩, ⟨.and, [13,15]⟩], 16⟩
theorem upper : HasCircuitSize 6 fn 11 :=
  ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

theorem lower (s : Nat) (has : HasCircuitSize 6 fn s) : 11 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  have cnt := circuit_lower_on_samples (f:=fn) v0R v0G false (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 11 ≤ C.gates.countP isBin at cnt
  change C.gates.length ≤ s at sz
  exact cnt.trans (List.countP_le_length.trans sz)
end GraphWideHeader
end PEqualNP.Outside.V_meta_78562__k11_aux
theorem PEqualNP.Outside.V_meta_78562__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035114738215040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035114738215040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨PEqualNP.Outside.V_meta_78562__k11_aux.GraphWideHeader.upper, PEqualNP.Outside.V_meta_78562__k11_aux.GraphWideHeader.lower⟩
