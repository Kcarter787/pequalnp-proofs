import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_79853__k12_aux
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
def v1R : List Nat := varsOf 14
def v1G : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def v1Pos : List Nat := [10,12,6,6,12,10]
def v1Neg : List Nat := [8,8,2,4,4,2]
def v1Mask : Nat := fullMask 6
def v1Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v1Steps : List (Nat × Nat × Nat) := []
def v1W : BT Decor := buildWiresBT 2 v1Base v1Steps
def v1AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(2,3),(1,2)],[(2,3),(1,3)]]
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
lemma v1Bound : Lower v1R v1G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10)]) (by decide +kernel) v1Bucket3Ok (by decide +kernel)
def v2R : List Nat := varsOf 15
def v2G : Nat := 0xa880a880a880a880a880a880a880a880a880a880a880a880a880a880a880a880
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bound : Lower v2R v2G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,6,7)]) (by decide +kernel) v1Bound
def v3R : List Nat := varsOf 19
def v3G : Nat := 0xeeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888
def v3Pos : List Nat := [17,18,3,3,18,17]
def v3Neg : List Nat := [16,16,1,2,2,1]
def v3Mask : Nat := fullMask 6
def v3Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v3Steps : List (Nat × Nat × Nat) := []
def v3W : BT Decor := buildWiresBT 2 v3Base v3Steps
def v3AutoList : List (List (Nat × Nat)) := [[],[(1,4)],[(0,1)],[(0,4)],[(1,4),(0,1)],[(1,4),(0,4)]]
def v3Autos : BT (List (Nat × Nat)) := btOfList 3 v3AutoList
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
def v3SliceList : List (Option (Nat × Nat)) := []
def v3Slices : BT (Option (Nat × Nat)) := btOfList 1 v3SliceList
def v3Specs : List PoolSpec := []
def v3Pools : BT (Option BoundPool) := buildPoolsBT 1 v3W v3R v3Slices v3Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v3R v3G p.1 p.2) v3Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v3R v3G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v3R v3G c) v3Pools := buildPoolsBT_sound v3SlicesOk
def v3Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G (3 - 1) xs.toFinset) v3Empty := trivial
def v3Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,1,17)]) (by decide +kernel) v3Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 21
def v4G : Nat := 0xfafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0
def v4Pos : List Nat := [17,20,5,5,20,17]
def v4Neg : List Nat := [16,16,1,4,4,1]
def v4Mask : Nat := fullMask 6
def v4Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v4Steps : List (Nat × Nat × Nat) := []
def v4W : BT Decor := buildWiresBT 2 v4Base v4Steps
def v4AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(0,2)],[(0,4)],[(2,4),(0,2)],[(2,4),(0,4)]]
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
lemma v4Bound : Lower v4R v4G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17)]) (by decide +kernel) v4Bucket3Ok (by decide +kernel)
def v6R : List Nat := varsOf 7
def v6G : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def v6Pos : List Nat := [5,6,3,3,6,5]
def v6Neg : List Nat := [4,4,1,2,2,1]
def v6Mask : Nat := fullMask 6
def v6Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,51,3)]
def v6Steps : List (Nat × Nat × Nat) := []
def v6W : BT Decor := buildWiresBT 2 v6Base v6Steps
def v6AutoList : List (List (Nat × Nat)) := [[],[(1,2)],[(0,1)],[(0,2)],[(1,2),(0,1)],[(1,2),(0,2)]]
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
lemma v6Bound : Lower v6R v6G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)]) (by decide +kernel) v6Bucket3Ok (by decide +kernel)
def v7R : List Nat := varsOf 22
def v7G : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
def v7Pos : List Nat := [18,20,6,6,20,18]
def v7Neg : List Nat := [16,16,2,4,4,2]
def v7Mask : Nat := fullMask 6
def v7Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v7Steps : List (Nat × Nat × Nat) := []
def v7W : BT Decor := buildWiresBT 2 v7Base v7Steps
def v7AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(2,4),(1,2)],[(2,4),(1,4)]]
def v7Autos : BT (List (Nat × Nat)) := btOfList 3 v7AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Pairs : goodPairs v7G v7Pos v7Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7BaseOk : ∀ x ∈ v7Base, faithful v7Pos v7Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7WOk : btAll (fun x => faithful v7Pos v7Neg x ∧ x.1 < 2^256) v7W := buildWiresBT_faithful v7BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v7G = v7G) v7Autos := btAll_ofList (autos_of (by decide +kernel))
def v7SliceList : List (Option (Nat × Nat)) := []
def v7Slices : BT (Option (Nat × Nat)) := btOfList 1 v7SliceList
def v7Specs : List PoolSpec := []
def v7Pools : BT (Option BoundPool) := buildPoolsBT 1 v7W v7R v7Slices v7Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v7R v7G p.1 p.2) v7Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v7R v7G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v7R v7G c) v7Pools := buildPoolsBT_sound v7SlicesOk
def v7Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v7G (3 - 1) xs.toFinset) v7Empty := trivial
def v7Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Test3_0 : checkNodesBT v7W v7G v7Mask v7Pools v7Autos v7Empty 3 v7Block3_0 = true := by decide +kernel
def v7Nodes3 : List NodeSpec := v7Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Check3 : checkNodesBT v7W v7G v7Mask v7Pools v7Autos v7Empty 3 v7Nodes3 = true := v7Test3_0
def v7Bucket3 : BT (List (List Nat)) := buildBucketsBT v7W v7Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v7G 3 xs.toFinset) v7Bucket3 := buildBucketsBT_sound (by decide) v7Pairs v7WOk v7PoolsOk v7AutosOk v7EmptyOk v7Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bound : Lower v7R v7G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,2,18)]) (by decide +kernel) v7Bucket3Ok (by decide +kernel)
def v5R : List Nat := varsOf 23
def v5G : Nat := 0xe8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080
def v5Pos : List Nat := [21,22,22,21,19,22,7,7,19,7,21,19]
def v5Neg : List Nat := [20,20,18,5,3,6,6,5,18,3,17,17]
def v5Mask : Nat := fullMask 12
def v5Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1775,235),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3391,3335)]
def v5Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v5W : BT Decor := buildWiresBT 4 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(0,1)],[(0,2)],[(0,4)],[(2,4),(1,2)],[(2,4),(1,4)],[(2,4),(0,1)],[(1,2),(0,1)],[(1,4),(0,1)],[(1,2),(0,2)],[(2,4),(0,2)],[(1,4),(0,2)],[(1,4),(0,4)],[(2,4),(0,4)],[(1,2),(0,4)],[(2,4),(1,2),(0,1)],[(2,4),(1,4),(0,1)],[(2,4),(1,2),(0,2)],[(2,4),(1,4),(0,2)],[(2,4),(1,4),(0,4)],[(2,4),(1,2),(0,4)]]
def v5Autos : BT (List (Nat × Nat)) := btOfList 5 v5AutoList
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
def v5SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 16,4)]
def v5Slices : BT (Option (Nat × Nat)) := btOfList 2 v5SliceList
def v5Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v5Pools : BT (Option BoundPool) := buildPoolsBT 2 v5W v5R v5Slices v5Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Slice3 : Slice v5R v5G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Slice2 : Slice v5R v5G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Slice1 : Slice v5R v5G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Slice0 : Slice v5R v5G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v5R v5G p.1 p.2) v5Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v5R v5G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v5Slice0) (forall_cons (fun _ h => by cases h; exact v5Slice1) (forall_cons (fun _ h => by cases h; exact v5Slice2) (forall_cons (fun _ h => by cases h; exact v5Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v5R v5G c) v5Pools := buildPoolsBT_sound v5SlicesOk
def v5Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v5G (3 - 1) xs.toFinset) v5Empty := trivial
def v5Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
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
def v5Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Test4_0 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Bucket3 4 v5Block4_0 = true := by decide +kernel
def v5Nodes4 : List NodeSpec := v5Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Check4 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Bucket3 4 v5Nodes4 = true := v5Test4_0
def v5Bucket4 : BT (List (List Nat)) := buildBucketsBT v5W v5Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v5G 4 xs.toFinset) v5Bucket4 := buildBucketsBT_sound (by decide) v5Pairs v5WOk v5PoolsOk v5AutosOk v5Bucket3Ok v5Check4
def v5Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Test5_0 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Bucket4 5 v5Block5_0 = true := by decide +kernel
def v5Nodes5 : List NodeSpec := v5Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Check5 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Bucket4 5 v5Nodes5 = true := v5Test5_0
def v5Bucket5 : BT (List (List Nat)) := buildBucketsBT v5W v5Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v5G 5 xs.toFinset) v5Bucket5 := buildBucketsBT_sound (by decide) v5Pairs v5WOk v5PoolsOk v5AutosOk v5Bucket4Ok v5Check5
def v5Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Test6_0 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Bucket5 6 v5Block6_0 = true := by decide +kernel
def v5Nodes6 : List NodeSpec := v5Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Check6 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Bucket5 6 v5Nodes6 = true := v5Test6_0
def v5Bucket6 : BT (List (List Nat)) := buildBucketsBT v5W v5Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v5G 6 xs.toFinset) v5Bucket6 := buildBucketsBT_sound (by decide) v5Pairs v5WOk v5PoolsOk v5AutosOk v5Bucket5Ok v5Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bound : Lower v5R v5G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 4,3,19)]) (by decide +kernel) v5Bucket6Ok (by decide +kernel)
def v8R : List Nat := varsOf 25
def v8G : Nat := 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00
def v8Pos : List Nat := [17,24,9,9,24,17]
def v8Neg : List Nat := [16,16,1,8,8,1]
def v8Mask : Nat := fullMask 6
def v8Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v8Steps : List (Nat × Nat × Nat) := []
def v8W : BT Decor := buildWiresBT 2 v8Base v8Steps
def v8AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(0,3)],[(0,4)],[(3,4),(0,3)],[(3,4),(0,4)]]
def v8Autos : BT (List (Nat × Nat)) := btOfList 3 v8AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Pairs : goodPairs v8G v8Pos v8Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8BaseOk : ∀ x ∈ v8Base, faithful v8Pos v8Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8WOk : btAll (fun x => faithful v8Pos v8Neg x ∧ x.1 < 2^256) v8W := buildWiresBT_faithful v8BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v8G = v8G) v8Autos := btAll_ofList (autos_of (by decide +kernel))
def v8SliceList : List (Option (Nat × Nat)) := []
def v8Slices : BT (Option (Nat × Nat)) := btOfList 1 v8SliceList
def v8Specs : List PoolSpec := []
def v8Pools : BT (Option BoundPool) := buildPoolsBT 1 v8W v8R v8Slices v8Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v8R v8G p.1 p.2) v8Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v8R v8G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v8R v8G c) v8Pools := buildPoolsBT_sound v8SlicesOk
def v8Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G (3 - 1) xs.toFinset) v8Empty := trivial
def v8Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Test3_0 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Empty 3 v8Block3_0 = true := by decide +kernel
def v8Nodes3 : List NodeSpec := v8Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Check3 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Empty 3 v8Nodes3 = true := v8Test3_0
def v8Bucket3 : BT (List (List Nat)) := buildBucketsBT v8W v8Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G 3 xs.toFinset) v8Bucket3 := buildBucketsBT_sound (by decide) v8Pairs v8WOk v8PoolsOk v8AutosOk v8EmptyOk v8Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 4,1,17)]) (by decide +kernel) v8Bucket3Ok (by decide +kernel)
def v10R : List Nat := varsOf 11
def v10G : Nat := 0xee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88
def v10Pos : List Nat := [9,10,3,3,10,9]
def v10Neg : List Nat := [8,8,1,2,2,1]
def v10Mask : Nat := fullMask 6
def v10Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v10Steps : List (Nat × Nat × Nat) := []
def v10W : BT Decor := buildWiresBT 2 v10Base v10Steps
def v10AutoList : List (List (Nat × Nat)) := [[],[(1,3)],[(0,1)],[(0,3)],[(1,3),(0,1)],[(1,3),(0,3)]]
def v10Autos : BT (List (Nat × Nat)) := btOfList 3 v10AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Pairs : goodPairs v10G v10Pos v10Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10BaseOk : ∀ x ∈ v10Base, faithful v10Pos v10Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10WOk : btAll (fun x => faithful v10Pos v10Neg x ∧ x.1 < 2^256) v10W := buildWiresBT_faithful v10BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v10G = v10G) v10Autos := btAll_ofList (autos_of (by decide +kernel))
def v10SliceList : List (Option (Nat × Nat)) := []
def v10Slices : BT (Option (Nat × Nat)) := btOfList 1 v10SliceList
def v10Specs : List PoolSpec := []
def v10Pools : BT (Option BoundPool) := buildPoolsBT 1 v10W v10R v10Slices v10Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v10R v10G p.1 p.2) v10Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v10R v10G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v10R v10G c) v10Pools := buildPoolsBT_sound v10SlicesOk
def v10Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G (3 - 1) xs.toFinset) v10Empty := trivial
def v10Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test3_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Empty 3 v10Block3_0 = true := by decide +kernel
def v10Nodes3 : List NodeSpec := v10Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check3 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Empty 3 v10Nodes3 = true := v10Test3_0
def v10Bucket3 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 3 xs.toFinset) v10Bucket3 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10EmptyOk v10Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9)]) (by decide +kernel) v10Bucket3Ok (by decide +kernel)
def v11R : List Nat := varsOf 26
def v11G : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00
def v11Pos : List Nat := [18,24,10,10,24,18]
def v11Neg : List Nat := [16,16,2,8,8,2]
def v11Mask : Nat := fullMask 6
def v11Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v11Steps : List (Nat × Nat × Nat) := []
def v11W : BT Decor := buildWiresBT 2 v11Base v11Steps
def v11AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(1,3)],[(1,4)],[(3,4),(1,3)],[(3,4),(1,4)]]
def v11Autos : BT (List (Nat × Nat)) := btOfList 3 v11AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Pairs : goodPairs v11G v11Pos v11Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11BaseOk : ∀ x ∈ v11Base, faithful v11Pos v11Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11WOk : btAll (fun x => faithful v11Pos v11Neg x ∧ x.1 < 2^256) v11W := buildWiresBT_faithful v11BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v11G = v11G) v11Autos := btAll_ofList (autos_of (by decide +kernel))
def v11SliceList : List (Option (Nat × Nat)) := []
def v11Slices : BT (Option (Nat × Nat)) := btOfList 1 v11SliceList
def v11Specs : List PoolSpec := []
def v11Pools : BT (Option BoundPool) := buildPoolsBT 1 v11W v11R v11Slices v11Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v11R v11G p.1 p.2) v11Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v11R v11G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v11R v11G c) v11Pools := buildPoolsBT_sound v11SlicesOk
def v11Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G (3 - 1) xs.toFinset) v11Empty := trivial
def v11Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Test3_0 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Empty 3 v11Block3_0 = true := by decide +kernel
def v11Nodes3 : List NodeSpec := v11Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Check3 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Empty 3 v11Nodes3 = true := v11Test3_0
def v11Bucket3 : BT (List (List Nat)) := buildBucketsBT v11W v11Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G 3 xs.toFinset) v11Bucket3 := buildBucketsBT_sound (by decide) v11Pairs v11WOk v11PoolsOk v11AutosOk v11EmptyOk v11Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bound : Lower v11R v11G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) v11Bucket3Ok (by decide +kernel)
def v9R : List Nat := varsOf 27
def v9G : Nat := 0xee888800ee888800ee888800ee888800ee888800ee888800ee888800ee888800
def v9Pos : List Nat := [25,26,26,25,19,26,11,11,19,11,25,19]
def v9Neg : List Nat := [24,24,18,9,3,10,10,9,18,3,17,17]
def v9Mask : Nat := fullMask 12
def v9Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3391,3335)]
def v9Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v9W : BT Decor := buildWiresBT 4 v9Base v9Steps
def v9AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(1,3)],[(1,4)],[(0,1)],[(0,3)],[(0,4)],[(3,4),(1,3)],[(3,4),(1,4)],[(3,4),(0,1)],[(1,3),(0,1)],[(1,4),(0,1)],[(1,3),(0,3)],[(3,4),(0,3)],[(1,4),(0,3)],[(1,4),(0,4)],[(3,4),(0,4)],[(1,3),(0,4)],[(3,4),(1,3),(0,1)],[(3,4),(1,4),(0,1)],[(3,4),(1,3),(0,3)],[(3,4),(1,4),(0,3)],[(3,4),(1,4),(0,4)],[(3,4),(1,3),(0,4)]]
def v9Autos : BT (List (Nat × Nat)) := btOfList 5 v9AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Pairs : goodPairs v9G v9Pos v9Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9BaseOk : ∀ x ∈ v9Base, faithful v9Pos v9Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9WOk : btAll (fun x => faithful v9Pos v9Neg x ∧ x.1 < 2^256) v9W := buildWiresBT_faithful v9BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v9G = v9G) v9Autos := btAll_ofList (autos_of (by decide +kernel))
def v9SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 8,4),some (subcubeFast 0 16,4)]
def v9Slices : BT (Option (Nat × Nat)) := btOfList 2 v9SliceList
def v9Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v9Pools : BT (Option BoundPool) := buildPoolsBT 2 v9W v9R v9Slices v9Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Slice3 : Slice v9R v9G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Slice2 : Slice v9R v9G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Slice1 : Slice v9R v9G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Slice0 : Slice v9R v9G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v9R v9G p.1 p.2) v9Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v9R v9G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v9Slice0) (forall_cons (fun _ h => by cases h; exact v9Slice1) (forall_cons (fun _ h => by cases h; exact v9Slice2) (forall_cons (fun _ h => by cases h; exact v9Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v9R v9G c) v9Pools := buildPoolsBT_sound v9SlicesOk
def v9Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v9G (3 - 1) xs.toFinset) v9Empty := trivial
def v9Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Test3_0 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Empty 3 v9Block3_0 = true := by decide +kernel
def v9Nodes3 : List NodeSpec := v9Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Check3 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Empty 3 v9Nodes3 = true := v9Test3_0
def v9Bucket3 : BT (List (List Nat)) := buildBucketsBT v9W v9Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v9G 3 xs.toFinset) v9Bucket3 := buildBucketsBT_sound (by decide) v9Pairs v9WOk v9PoolsOk v9AutosOk v9EmptyOk v9Check3
def v9Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Test4_0 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Bucket3 4 v9Block4_0 = true := by decide +kernel
def v9Nodes4 : List NodeSpec := v9Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Check4 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Bucket3 4 v9Nodes4 = true := v9Test4_0
def v9Bucket4 : BT (List (List Nat)) := buildBucketsBT v9W v9Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v9G 4 xs.toFinset) v9Bucket4 := buildBucketsBT_sound (by decide) v9Pairs v9WOk v9PoolsOk v9AutosOk v9Bucket3Ok v9Check4
def v9Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Test5_0 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Bucket4 5 v9Block5_0 = true := by decide +kernel
def v9Nodes5 : List NodeSpec := v9Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Check5 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Bucket4 5 v9Nodes5 = true := v9Test5_0
def v9Bucket5 : BT (List (List Nat)) := buildBucketsBT v9W v9Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v9G 5 xs.toFinset) v9Bucket5 := buildBucketsBT_sound (by decide) v9Pairs v9WOk v9PoolsOk v9AutosOk v9Bucket4Ok v9Check5
def v9Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Test6_0 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Bucket5 6 v9Block6_0 = true := by decide +kernel
def v9Nodes6 : List NodeSpec := v9Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Check6 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Bucket5 6 v9Nodes6 = true := v9Test6_0
def v9Bucket6 : BT (List (List Nat)) := buildBucketsBT v9W v9Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v9G 6 xs.toFinset) v9Bucket6 := buildBucketsBT_sound (by decide) v9Pairs v9WOk v9PoolsOk v9AutosOk v9Bucket5Ok v9Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 7 := lower_of_forestBT (essPairs := [(VAR 0,10,11),(VAR 1,9,11),(VAR 3,3,11),(VAR 4,3,19)]) (by decide +kernel) v9Bucket6Ok (by decide +kernel)
def v13R : List Nat := varsOf 13
def v13G : Nat := 0xfaa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0
def v13Pos : List Nat := [9,12,5,5,12,9]
def v13Neg : List Nat := [8,8,1,4,4,1]
def v13Mask : Nat := fullMask 6
def v13Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v13Steps : List (Nat × Nat × Nat) := []
def v13W : BT Decor := buildWiresBT 2 v13Base v13Steps
def v13AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(0,2)],[(0,3)],[(2,3),(0,2)],[(2,3),(0,3)]]
def v13Autos : BT (List (Nat × Nat)) := btOfList 3 v13AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Pairs : goodPairs v13G v13Pos v13Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13BaseOk : ∀ x ∈ v13Base, faithful v13Pos v13Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13WOk : btAll (fun x => faithful v13Pos v13Neg x ∧ x.1 < 2^256) v13W := buildWiresBT_faithful v13BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v13G = v13G) v13Autos := btAll_ofList (autos_of (by decide +kernel))
def v13SliceList : List (Option (Nat × Nat)) := []
def v13Slices : BT (Option (Nat × Nat)) := btOfList 1 v13SliceList
def v13Specs : List PoolSpec := []
def v13Pools : BT (Option BoundPool) := buildPoolsBT 1 v13W v13R v13Slices v13Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v13R v13G p.1 p.2) v13Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v13R v13G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v13R v13G c) v13Pools := buildPoolsBT_sound v13SlicesOk
def v13Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v13G (3 - 1) xs.toFinset) v13Empty := trivial
def v13Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Test3_0 : checkNodesBT v13W v13G v13Mask v13Pools v13Autos v13Empty 3 v13Block3_0 = true := by decide +kernel
def v13Nodes3 : List NodeSpec := v13Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Check3 : checkNodesBT v13W v13G v13Mask v13Pools v13Autos v13Empty 3 v13Nodes3 = true := v13Test3_0
def v13Bucket3 : BT (List (List Nat)) := buildBucketsBT v13W v13Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v13G 3 xs.toFinset) v13Bucket3 := buildBucketsBT_sound (by decide) v13Pairs v13WOk v13PoolsOk v13AutosOk v13EmptyOk v13Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9)]) (by decide +kernel) v13Bucket3Ok (by decide +kernel)
def v14R : List Nat := varsOf 28
def v14G : Nat := 0xfff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000
def v14Pos : List Nat := [20,24,12,12,24,20]
def v14Neg : List Nat := [16,16,4,8,8,4]
def v14Mask : Nat := fullMask 6
def v14Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v14Steps : List (Nat × Nat × Nat) := []
def v14W : BT Decor := buildWiresBT 2 v14Base v14Steps
def v14AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(3,4),(2,3)],[(3,4),(2,4)]]
def v14Autos : BT (List (Nat × Nat)) := btOfList 3 v14AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Pairs : goodPairs v14G v14Pos v14Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14BaseOk : ∀ x ∈ v14Base, faithful v14Pos v14Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14WOk : btAll (fun x => faithful v14Pos v14Neg x ∧ x.1 < 2^256) v14W := buildWiresBT_faithful v14BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v14G = v14G) v14Autos := btAll_ofList (autos_of (by decide +kernel))
def v14SliceList : List (Option (Nat × Nat)) := []
def v14Slices : BT (Option (Nat × Nat)) := btOfList 1 v14SliceList
def v14Specs : List PoolSpec := []
def v14Pools : BT (Option BoundPool) := buildPoolsBT 1 v14W v14R v14Slices v14Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v14R v14G p.1 p.2) v14Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v14R v14G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v14R v14G c) v14Pools := buildPoolsBT_sound v14SlicesOk
def v14Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v14G (3 - 1) xs.toFinset) v14Empty := trivial
def v14Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Test3_0 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Empty 3 v14Block3_0 = true := by decide +kernel
def v14Nodes3 : List NodeSpec := v14Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Check3 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Empty 3 v14Nodes3 = true := v14Test3_0
def v14Bucket3 : BT (List (List Nat)) := buildBucketsBT v14W v14Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v14G 3 xs.toFinset) v14Bucket3 := buildBucketsBT_sound (by decide) v14Pairs v14WOk v14PoolsOk v14AutosOk v14EmptyOk v14Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20)]) (by decide +kernel) v14Bucket3Ok (by decide +kernel)
def v12R : List Nat := varsOf 29
def v12G : Nat := 0xfaa0a000faa0a000faa0a000faa0a000faa0a000faa0a000faa0a000faa0a000
def v12Pos : List Nat := [25,28,28,25,21,28,13,13,21,13,25,21]
def v12Neg : List Nat := [24,24,20,9,5,12,12,9,20,5,17,17]
def v12Mask : Nat := fullMask 12
def v12Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3391,3335)]
def v12Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v12W : BT Decor := buildWiresBT 4 v12Base v12Steps
def v12AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(0,2)],[(0,3)],[(0,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(0,2)],[(2,3),(0,2)],[(2,4),(0,2)],[(2,3),(0,3)],[(3,4),(0,3)],[(2,4),(0,3)],[(2,4),(0,4)],[(3,4),(0,4)],[(2,3),(0,4)],[(3,4),(2,3),(0,2)],[(3,4),(2,4),(0,2)],[(3,4),(2,3),(0,3)],[(3,4),(2,4),(0,3)],[(3,4),(2,4),(0,4)],[(3,4),(2,3),(0,4)]]
def v12Autos : BT (List (Nat × Nat)) := btOfList 5 v12AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Pairs : goodPairs v12G v12Pos v12Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12BaseOk : ∀ x ∈ v12Base, faithful v12Pos v12Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12WOk : btAll (fun x => faithful v12Pos v12Neg x ∧ x.1 < 2^256) v12W := buildWiresBT_faithful v12BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v12G = v12G) v12Autos := btAll_ofList (autos_of (by decide +kernel))
def v12SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 16,4)]
def v12Slices : BT (Option (Nat × Nat)) := btOfList 2 v12SliceList
def v12Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v12Pools : BT (Option BoundPool) := buildPoolsBT 2 v12W v12R v12Slices v12Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Slice3 : Slice v12R v12G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Slice2 : Slice v12R v12G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Slice1 : Slice v12R v12G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Slice0 : Slice v12R v12G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v12R v12G p.1 p.2) v12Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v12R v12G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v12Slice0) (forall_cons (fun _ h => by cases h; exact v12Slice1) (forall_cons (fun _ h => by cases h; exact v12Slice2) (forall_cons (fun _ h => by cases h; exact v12Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v12R v12G c) v12Pools := buildPoolsBT_sound v12SlicesOk
def v12Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G (3 - 1) xs.toFinset) v12Empty := trivial
def v12Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Test3_0 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Empty 3 v12Block3_0 = true := by decide +kernel
def v12Nodes3 : List NodeSpec := v12Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Check3 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Empty 3 v12Nodes3 = true := v12Test3_0
def v12Bucket3 : BT (List (List Nat)) := buildBucketsBT v12W v12Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G 3 xs.toFinset) v12Bucket3 := buildBucketsBT_sound (by decide) v12Pairs v12WOk v12PoolsOk v12AutosOk v12EmptyOk v12Check3
def v12Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Test4_0 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket3 4 v12Block4_0 = true := by decide +kernel
def v12Nodes4 : List NodeSpec := v12Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Check4 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket3 4 v12Nodes4 = true := v12Test4_0
def v12Bucket4 : BT (List (List Nat)) := buildBucketsBT v12W v12Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G 4 xs.toFinset) v12Bucket4 := buildBucketsBT_sound (by decide) v12Pairs v12WOk v12PoolsOk v12AutosOk v12Bucket3Ok v12Check4
def v12Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Test5_0 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket4 5 v12Block5_0 = true := by decide +kernel
def v12Nodes5 : List NodeSpec := v12Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Check5 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket4 5 v12Nodes5 = true := v12Test5_0
def v12Bucket5 : BT (List (List Nat)) := buildBucketsBT v12W v12Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G 5 xs.toFinset) v12Bucket5 := buildBucketsBT_sound (by decide) v12Pairs v12WOk v12PoolsOk v12AutosOk v12Bucket4Ok v12Check5
def v12Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Test6_0 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket5 6 v12Block6_0 = true := by decide +kernel
def v12Nodes6 : List NodeSpec := v12Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Check6 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket5 6 v12Nodes6 = true := v12Test6_0
def v12Bucket6 : BT (List (List Nat)) := buildBucketsBT v12W v12Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G 6 xs.toFinset) v12Bucket6 := buildBucketsBT_sound (by decide) v12Pairs v12WOk v12PoolsOk v12AutosOk v12Bucket5Ok v12Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bound : Lower v12R v12G 7 := lower_of_forestBT (essPairs := [(VAR 0,12,13),(VAR 2,9,13),(VAR 3,5,13),(VAR 4,5,21)]) (by decide +kernel) v12Bucket6Ok (by decide +kernel)
def v15R : List Nat := varsOf 30
def v15G : Nat := 0xfcc00000fcc00000fcc00000fcc00000fcc00000fcc00000fcc00000fcc00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bound : Lower v15R v15G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,6,22)]) (by decide +kernel) v1Bound
def v16R : List Nat := varsOf 23
def v16G : Nat := 0xfefea8a8fefea8a8fefea8a8fefea8a8fefea8a8fefea8a8fefea8a8fefea8a8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,1,3)]) (by decide +kernel) v4Bound
def v17R : List Nat := varsOf 27
def v17G : Nat := 0xffeeaa88ffeeaa88ffeeaa88ffeeaa88ffeeaa88ffeeaa88ffeeaa88ffeeaa88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,1,3)]) (by decide +kernel) v8Bound
def v18R : List Nat := varsOf 29
def v18G : Nat := 0xfffaaaa0fffaaaa0fffaaaa0fffaaaa0fffaaaa0fffaaaa0fffaaaa0fffaaaa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,1,5)]) (by decide +kernel) v8Bound
def v19R : List Nat := varsOf 30
def v19G : Nat := 0xfffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0
def v19Pos : List Nat := [10,12,6,6,12,10,18,24,20,24,18,20]
def v19Neg : List Nat := [8,8,2,4,4,2,2,8,4,16,16,16]
def v19Mask : Nat := fullMask 12
def v19Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,691,131),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,4032,3584)]
def v19Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v19W : BT Decor := buildWiresBT 4 v19Base v19Steps
def v19AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(1,2)],[(1,3)],[(1,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(1,2)],[(2,3),(1,2)],[(2,4),(1,2)],[(2,3),(1,3)],[(3,4),(1,3)],[(2,4),(1,3)],[(2,4),(1,4)],[(3,4),(1,4)],[(2,3),(1,4)],[(3,4),(2,3),(1,2)],[(3,4),(2,4),(1,2)],[(3,4),(2,3),(1,3)],[(3,4),(2,4),(1,3)],[(3,4),(2,4),(1,4)],[(3,4),(2,3),(1,4)]]
def v19Autos : BT (List (Nat × Nat)) := btOfList 5 v19AutoList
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
def v19SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4)]
def v19Slices : BT (Option (Nat × Nat)) := btOfList 2 v19SliceList
def v19Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v19Pools : BT (Option BoundPool) := buildPoolsBT 2 v19W v19R v19Slices v19Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Slice3 : Slice v19R v19G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Slice2 : Slice v19R v19G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Slice1 : Slice v19R v19G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Slice0 : Slice v19R v19G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v19R v19G p.1 p.2) v19Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v19R v19G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v19Slice0) (forall_cons (fun _ h => by cases h; exact v19Slice1) (forall_cons (fun _ h => by cases h; exact v19Slice2) (forall_cons (fun _ h => by cases h; exact v19Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v19R v19G c) v19Pools := buildPoolsBT_sound v19SlicesOk
def v19Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G (3 - 1) xs.toFinset) v19Empty := trivial
def v19Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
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
def v19Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Test4_0 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Bucket3 4 v19Block4_0 = true := by decide +kernel
def v19Nodes4 : List NodeSpec := v19Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Check4 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Bucket3 4 v19Nodes4 = true := v19Test4_0
def v19Bucket4 : BT (List (List Nat)) := buildBucketsBT v19W v19Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G 4 xs.toFinset) v19Bucket4 := buildBucketsBT_sound (by decide) v19Pairs v19WOk v19PoolsOk v19AutosOk v19Bucket3Ok v19Check4
def v19Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Test5_0 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Bucket4 5 v19Block5_0 = true := by decide +kernel
def v19Nodes5 : List NodeSpec := v19Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Check5 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Bucket4 5 v19Nodes5 = true := v19Test5_0
def v19Bucket5 : BT (List (List Nat)) := buildBucketsBT v19W v19Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G 5 xs.toFinset) v19Bucket5 := buildBucketsBT_sound (by decide) v19Pairs v19WOk v19PoolsOk v19AutosOk v19Bucket4Ok v19Check5
def v19Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Test6_0 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Bucket5 6 v19Block6_0 = true := by decide +kernel
def v19Nodes6 : List NodeSpec := v19Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Check6 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Bucket5 6 v19Nodes6 = true := v19Test6_0
def v19Bucket6 : BT (List (List Nat)) := buildBucketsBT v19W v19Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G 6 xs.toFinset) v19Bucket6 := buildBucketsBT_sound (by decide) v19Pairs v19WOk v19PoolsOk v19AutosOk v19Bucket5Ok v19Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) v19Bucket6Ok (by decide +kernel)
def v21R : List Nat := varsOf 15
def v21G : Nat := 0xfee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8
def v21Pos : List Nat := [5,6,3,3,6,5,9,12,10,12,9,10]
def v21Neg : List Nat := [4,4,1,2,2,1,1,4,2,8,8,8]
def v21Mask : Nat := fullMask 12
def v21Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,2334,280),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,691,131),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,4032,3584)]
def v21Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v21W : BT Decor := buildWiresBT 4 v21Base v21Steps
def v21AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(0,1)],[(0,2)],[(0,3)],[(2,3),(1,2)],[(2,3),(1,3)],[(2,3),(0,1)],[(1,2),(0,1)],[(1,3),(0,1)],[(1,2),(0,2)],[(2,3),(0,2)],[(1,3),(0,2)],[(1,3),(0,3)],[(2,3),(0,3)],[(1,2),(0,3)],[(2,3),(1,2),(0,1)],[(2,3),(1,3),(0,1)],[(2,3),(1,2),(0,2)],[(2,3),(1,3),(0,2)],[(2,3),(1,3),(0,3)],[(2,3),(1,2),(0,3)]]
def v21Autos : BT (List (Nat × Nat)) := btOfList 5 v21AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Pairs : goodPairs v21G v21Pos v21Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21BaseOk : ∀ x ∈ v21Base, faithful v21Pos v21Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21WOk : btAll (fun x => faithful v21Pos v21Neg x ∧ x.1 < 2^256) v21W := buildWiresBT_faithful v21BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v21G = v21G) v21Autos := btAll_ofList (autos_of (by decide +kernel))
def v21SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,4)]
def v21Slices : BT (Option (Nat × Nat)) := btOfList 2 v21SliceList
def v21Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v21Pools : BT (Option BoundPool) := buildPoolsBT 2 v21W v21R v21Slices v21Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice3 : Slice v21R v21G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice2 : Slice v21R v21G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice1 : Slice v21R v21G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice0 : Slice v21R v21G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v21R v21G p.1 p.2) v21Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v21R v21G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v21Slice0) (forall_cons (fun _ h => by cases h; exact v21Slice1) (forall_cons (fun _ h => by cases h; exact v21Slice2) (forall_cons (fun _ h => by cases h; exact v21Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v21R v21G c) v21Pools := buildPoolsBT_sound v21SlicesOk
def v21Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G (3 - 1) xs.toFinset) v21Empty := trivial
def v21Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test3_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Empty 3 v21Block3_0 = true := by decide +kernel
def v21Nodes3 : List NodeSpec := v21Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check3 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Empty 3 v21Nodes3 = true := v21Test3_0
def v21Bucket3 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 3 xs.toFinset) v21Bucket3 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21EmptyOk v21Check3
def v21Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test4_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket3 4 v21Block4_0 = true := by decide +kernel
def v21Nodes4 : List NodeSpec := v21Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check4 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket3 4 v21Nodes4 = true := v21Test4_0
def v21Bucket4 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 4 xs.toFinset) v21Bucket4 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21Bucket3Ok v21Check4
def v21Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test5_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket4 5 v21Block5_0 = true := by decide +kernel
def v21Nodes5 : List NodeSpec := v21Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check5 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket4 5 v21Nodes5 = true := v21Test5_0
def v21Bucket5 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 5 xs.toFinset) v21Bucket5 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21Bucket4Ok v21Check5
def v21Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test6_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket5 6 v21Block6_0 = true := by decide +kernel
def v21Nodes6 : List NodeSpec := v21Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check6 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket5 6 v21Nodes6 = true := v21Test6_0
def v21Bucket6 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 6 xs.toFinset) v21Bucket6 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21Bucket5Ok v21Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bound : Lower v21R v21G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,1,9)]) (by decide +kernel) v21Bucket6Ok (by decide +kernel)
def v20R : List Nat := varsOf 31
def v20G : Nat := 0xfee8a880fee8a880fee8a880fee8a880fee8a880fee8a880fee8a880fee8a880
def v20Pos : List Nat := [13,22,7,7,11,22,7,26,11,22,19,19,11,13,13,21,25]
def v20Neg : List Nat := [12,20,5,6,10,18,3,18,3,6,3,18,9,9,5,5,9]
def v20Mask : Nat := fullMask 17
def v20Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1fd5d,0x1f544),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,8190,4088),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe26f,0xc20f),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x17191,0x13011),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x18ea2,2210)]
def v20Steps : List (Nat × Nat × Nat) := []
def v20W : BT Decor := buildWiresBT 3 v20Base v20Steps
def v20AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(0,4)],[(2,3),(1,2)],[(2,3),(1,3)],[(2,3),(0,4)],[(1,2),(0,4)],[(1,3),(0,4)],[(2,3),(1,2),(0,4)],[(2,3),(1,3),(0,4)]]
def v20Autos : BT (List (Nat × Nat)) := btOfList 4 v20AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Pairs : goodPairs v20G v20Pos v20Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20BaseOk : ∀ x ∈ v20Base, faithful v20Pos v20Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20WOk : btAll (fun x => faithful v20Pos v20Neg x ∧ x.1 < 2^256) v20W := buildWiresBT_faithful v20BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v20G = v20G) v20Autos := btAll_ofList (autos_of (by decide +kernel))
def v20SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,7),some (subcubeFast 0 16,7),some (subcubeFast 2 0,7),some (subcubeFast 4 0,7)]
def v20Slices : BT (Option (Nat × Nat)) := btOfList 2 v20SliceList
def v20Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def v20Pools : BT (Option BoundPool) := buildPoolsBT 2 v20W v20R v20Slices v20Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Slice3 : Slice v20R v20G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Slice2 : Slice v20R v20G (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Slice1 : Slice v20R v20G (subcubeFast 0 16) 7 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Slice0 : Slice v20R v20G (subcubeFast 0 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v20R v20G p.1 p.2) v20Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v20R v20G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v20Slice0) (forall_cons (fun _ h => by cases h; exact v20Slice1) (forall_cons (fun _ h => by cases h; exact v20Slice2) (forall_cons (fun _ h => by cases h; exact v20Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v20R v20G c) v20Pools := buildPoolsBT_sound v20SlicesOk
def v20Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v20G (8 - 1) xs.toFinset) v20Empty := trivial
def v20Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Test8_0 : checkNodesBT v20W v20G v20Mask v20Pools v20Autos v20Empty 8 v20Block8_0 = true := by decide +kernel
def v20Nodes8 : List NodeSpec := v20Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Check8 : checkNodesBT v20W v20G v20Mask v20Pools v20Autos v20Empty 8 v20Nodes8 = true := v20Test8_0
def v20Bucket8 : BT (List (List Nat)) := buildBucketsBT v20W v20Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v20G 8 xs.toFinset) v20Bucket8 := buildBucketsBT_sound (by decide) v20Pairs v20WOk v20PoolsOk v20AutosOk v20EmptyOk v20Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bound : Lower v20R v20G 9 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 4,3,19)]) (by decide +kernel) v20Bucket8Ok (by decide +kernel)
def v22R : List Nat := varsOf 35
def v22G : Nat := 0xeeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888
def v22Pos : List Nat := [33,34,3,3,34,33]
def v22Neg : List Nat := [32,32,1,2,2,1]
def v22Mask : Nat := fullMask 6
def v22Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v22Steps : List (Nat × Nat × Nat) := []
def v22W : BT Decor := buildWiresBT 2 v22Base v22Steps
def v22AutoList : List (List (Nat × Nat)) := [[],[(1,5)],[(0,1)],[(0,5)],[(1,5),(0,1)],[(1,5),(0,5)]]
def v22Autos : BT (List (Nat × Nat)) := btOfList 3 v22AutoList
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
def v22Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
lemma v22Bound : Lower v22R v22G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,1,33)]) (by decide +kernel) v22Bucket3Ok (by decide +kernel)
def v23R : List Nat := varsOf 37
def v23G : Nat := 0xfafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0
def v23Pos : List Nat := [33,36,5,5,36,33]
def v23Neg : List Nat := [32,32,1,4,4,1]
def v23Mask : Nat := fullMask 6
def v23Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v23Steps : List (Nat × Nat × Nat) := []
def v23W : BT Decor := buildWiresBT 2 v23Base v23Steps
def v23AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(0,2)],[(0,5)],[(2,5),(0,2)],[(2,5),(0,5)]]
def v23Autos : BT (List (Nat × Nat)) := btOfList 3 v23AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Pairs : goodPairs v23G v23Pos v23Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23BaseOk : ∀ x ∈ v23Base, faithful v23Pos v23Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23WOk : btAll (fun x => faithful v23Pos v23Neg x ∧ x.1 < 2^256) v23W := buildWiresBT_faithful v23BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v23G = v23G) v23Autos := btAll_ofList (autos_of (by decide +kernel))
def v23SliceList : List (Option (Nat × Nat)) := []
def v23Slices : BT (Option (Nat × Nat)) := btOfList 1 v23SliceList
def v23Specs : List PoolSpec := []
def v23Pools : BT (Option BoundPool) := buildPoolsBT 1 v23W v23R v23Slices v23Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v23R v23G p.1 p.2) v23Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v23R v23G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v23R v23G c) v23Pools := buildPoolsBT_sound v23SlicesOk
def v23Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G (3 - 1) xs.toFinset) v23Empty := trivial
def v23Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test3_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Empty 3 v23Block3_0 = true := by decide +kernel
def v23Nodes3 : List NodeSpec := v23Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check3 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Empty 3 v23Nodes3 = true := v23Test3_0
def v23Bucket3 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 3 xs.toFinset) v23Bucket3 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23EmptyOk v23Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 5,1,33)]) (by decide +kernel) v23Bucket3Ok (by decide +kernel)
def v25R : List Nat := varsOf 38
def v25G : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def v25Pos : List Nat := [34,36,6,6,36,34]
def v25Neg : List Nat := [32,32,2,4,4,2]
def v25Mask : Nat := fullMask 6
def v25Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v25Steps : List (Nat × Nat × Nat) := []
def v25W : BT Decor := buildWiresBT 2 v25Base v25Steps
def v25AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(2,5),(1,2)],[(2,5),(1,5)]]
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
lemma v25Bound : Lower v25R v25G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,2,34)]) (by decide +kernel) v25Bucket3Ok (by decide +kernel)
def v24R : List Nat := varsOf 39
def v24G : Nat := 0xe8e8e8e880808080e8e8e8e880808080e8e8e8e880808080e8e8e8e880808080
def v24Pos : List Nat := [37,38,38,37,35,38,7,7,35,7,37,35]
def v24Neg : List Nat := [36,36,34,5,3,6,6,5,34,3,33,33]
def v24Mask : Nat := fullMask 12
def v24Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v24Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v24W : BT Decor := buildWiresBT 4 v24Base v24Steps
def v24AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(0,1)],[(0,2)],[(0,5)],[(2,5),(1,2)],[(2,5),(1,5)],[(2,5),(0,1)],[(1,2),(0,1)],[(1,5),(0,1)],[(1,2),(0,2)],[(2,5),(0,2)],[(1,5),(0,2)],[(1,5),(0,5)],[(2,5),(0,5)],[(1,2),(0,5)],[(2,5),(1,2),(0,1)],[(2,5),(1,5),(0,1)],[(2,5),(1,2),(0,2)],[(2,5),(1,5),(0,2)],[(2,5),(1,5),(0,5)],[(2,5),(1,2),(0,5)]]
def v24Autos : BT (List (Nat × Nat)) := btOfList 5 v24AutoList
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
def v24SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 32,4)]
def v24Slices : BT (Option (Nat × Nat)) := btOfList 2 v24SliceList
def v24Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v24Pools : BT (Option BoundPool) := buildPoolsBT 2 v24W v24R v24Slices v24Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice3 : Slice v24R v24G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice2 : Slice v24R v24G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice1 : Slice v24R v24G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice0 : Slice v24R v24G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v24R v24G p.1 p.2) v24Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v24R v24G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v24Slice0) (forall_cons (fun _ h => by cases h; exact v24Slice1) (forall_cons (fun _ h => by cases h; exact v24Slice2) (forall_cons (fun _ h => by cases h; exact v24Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v24R v24G c) v24Pools := buildPoolsBT_sound v24SlicesOk
def v24Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G (3 - 1) xs.toFinset) v24Empty := trivial
def v24Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test3_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Empty 3 v24Block3_0 = true := by decide +kernel
def v24Nodes3 : List NodeSpec := v24Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check3 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Empty 3 v24Nodes3 = true := v24Test3_0
def v24Bucket3 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 3 xs.toFinset) v24Bucket3 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24EmptyOk v24Check3
def v24Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test4_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket3 4 v24Block4_0 = true := by decide +kernel
def v24Nodes4 : List NodeSpec := v24Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check4 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket3 4 v24Nodes4 = true := v24Test4_0
def v24Bucket4 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 4 xs.toFinset) v24Bucket4 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24Bucket3Ok v24Check4
def v24Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test5_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket4 5 v24Block5_0 = true := by decide +kernel
def v24Nodes5 : List NodeSpec := v24Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check5 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket4 5 v24Nodes5 = true := v24Test5_0
def v24Bucket5 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 5 xs.toFinset) v24Bucket5 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24Bucket4Ok v24Check5
def v24Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test6_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket5 6 v24Block6_0 = true := by decide +kernel
def v24Nodes6 : List NodeSpec := v24Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check6 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket5 6 v24Nodes6 = true := v24Test6_0
def v24Bucket6 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 6 xs.toFinset) v24Bucket6 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24Bucket5Ok v24Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 5,3,35)]) (by decide +kernel) v24Bucket6Ok (by decide +kernel)
def v26R : List Nat := varsOf 41
def v26G : Nat := 0xffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00
def v26Pos : List Nat := [33,40,9,9,40,33]
def v26Neg : List Nat := [32,32,1,8,8,1]
def v26Mask : Nat := fullMask 6
def v26Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v26Steps : List (Nat × Nat × Nat) := []
def v26W : BT Decor := buildWiresBT 2 v26Base v26Steps
def v26AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(0,3)],[(0,5)],[(3,5),(0,3)],[(3,5),(0,5)]]
def v26Autos : BT (List (Nat × Nat)) := btOfList 3 v26AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Pairs : goodPairs v26G v26Pos v26Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26BaseOk : ∀ x ∈ v26Base, faithful v26Pos v26Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26WOk : btAll (fun x => faithful v26Pos v26Neg x ∧ x.1 < 2^256) v26W := buildWiresBT_faithful v26BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v26G = v26G) v26Autos := btAll_ofList (autos_of (by decide +kernel))
def v26SliceList : List (Option (Nat × Nat)) := []
def v26Slices : BT (Option (Nat × Nat)) := btOfList 1 v26SliceList
def v26Specs : List PoolSpec := []
def v26Pools : BT (Option BoundPool) := buildPoolsBT 1 v26W v26R v26Slices v26Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v26R v26G p.1 p.2) v26Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v26R v26G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v26R v26G c) v26Pools := buildPoolsBT_sound v26SlicesOk
def v26Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v26G (3 - 1) xs.toFinset) v26Empty := trivial
def v26Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Test3_0 : checkNodesBT v26W v26G v26Mask v26Pools v26Autos v26Empty 3 v26Block3_0 = true := by decide +kernel
def v26Nodes3 : List NodeSpec := v26Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Check3 : checkNodesBT v26W v26G v26Mask v26Pools v26Autos v26Empty 3 v26Nodes3 = true := v26Test3_0
def v26Bucket3 : BT (List (List Nat)) := buildBucketsBT v26W v26Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v26G 3 xs.toFinset) v26Bucket3 := buildBucketsBT_sound (by decide) v26Pairs v26WOk v26PoolsOk v26AutosOk v26EmptyOk v26Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 5,1,33)]) (by decide +kernel) v26Bucket3Ok (by decide +kernel)
def v27R : List Nat := varsOf 42
def v27G : Nat := 0xffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00
def v27Pos : List Nat := [34,40,10,10,40,34]
def v27Neg : List Nat := [32,32,2,8,8,2]
def v27Mask : Nat := fullMask 6
def v27Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v27Steps : List (Nat × Nat × Nat) := []
def v27W : BT Decor := buildWiresBT 2 v27Base v27Steps
def v27AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(1,3)],[(1,5)],[(3,5),(1,3)],[(3,5),(1,5)]]
def v27Autos : BT (List (Nat × Nat)) := btOfList 3 v27AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Pairs : goodPairs v27G v27Pos v27Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27BaseOk : ∀ x ∈ v27Base, faithful v27Pos v27Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27WOk : btAll (fun x => faithful v27Pos v27Neg x ∧ x.1 < 2^256) v27W := buildWiresBT_faithful v27BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v27G = v27G) v27Autos := btAll_ofList (autos_of (by decide +kernel))
def v27SliceList : List (Option (Nat × Nat)) := []
def v27Slices : BT (Option (Nat × Nat)) := btOfList 1 v27SliceList
def v27Specs : List PoolSpec := []
def v27Pools : BT (Option BoundPool) := buildPoolsBT 1 v27W v27R v27Slices v27Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v27R v27G p.1 p.2) v27Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v27R v27G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v27R v27G c) v27Pools := buildPoolsBT_sound v27SlicesOk
def v27Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G (3 - 1) xs.toFinset) v27Empty := trivial
def v27Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Test3_0 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Empty 3 v27Block3_0 = true := by decide +kernel
def v27Nodes3 : List NodeSpec := v27Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Check3 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Empty 3 v27Nodes3 = true := v27Test3_0
def v27Bucket3 : BT (List (List Nat)) := buildBucketsBT v27W v27Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G 3 xs.toFinset) v27Bucket3 := buildBucketsBT_sound (by decide) v27Pairs v27WOk v27PoolsOk v27AutosOk v27EmptyOk v27Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bound : Lower v27R v27G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 5,2,34)]) (by decide +kernel) v27Bucket3Ok (by decide +kernel)
def v28R : List Nat := varsOf 43
def v28G : Nat := 0xee88ee8888008800ee88ee8888008800ee88ee8888008800ee88ee8888008800
def v28Pos : List Nat := [41,42,42,41,35,42,11,11,35,11,41,35]
def v28Neg : List Nat := [40,40,34,9,3,10,10,9,34,3,33,33]
def v28Mask : Nat := fullMask 12
def v28Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v28Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v28W : BT Decor := buildWiresBT 4 v28Base v28Steps
def v28AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(1,3)],[(1,5)],[(0,1)],[(0,3)],[(0,5)],[(3,5),(1,3)],[(3,5),(1,5)],[(3,5),(0,1)],[(1,3),(0,1)],[(1,5),(0,1)],[(1,3),(0,3)],[(3,5),(0,3)],[(1,5),(0,3)],[(1,5),(0,5)],[(3,5),(0,5)],[(1,3),(0,5)],[(3,5),(1,3),(0,1)],[(3,5),(1,5),(0,1)],[(3,5),(1,3),(0,3)],[(3,5),(1,5),(0,3)],[(3,5),(1,5),(0,5)],[(3,5),(1,3),(0,5)]]
def v28Autos : BT (List (Nat × Nat)) := btOfList 5 v28AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Pairs : goodPairs v28G v28Pos v28Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28BaseOk : ∀ x ∈ v28Base, faithful v28Pos v28Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28WOk : btAll (fun x => faithful v28Pos v28Neg x ∧ x.1 < 2^256) v28W := buildWiresBT_faithful v28BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v28G = v28G) v28Autos := btAll_ofList (autos_of (by decide +kernel))
def v28SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 8,4),some (subcubeFast 0 32,4)]
def v28Slices : BT (Option (Nat × Nat)) := btOfList 2 v28SliceList
def v28Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v28Pools : BT (Option BoundPool) := buildPoolsBT 2 v28W v28R v28Slices v28Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Slice3 : Slice v28R v28G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Slice2 : Slice v28R v28G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Slice1 : Slice v28R v28G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Slice0 : Slice v28R v28G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v28R v28G p.1 p.2) v28Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v28R v28G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v28Slice0) (forall_cons (fun _ h => by cases h; exact v28Slice1) (forall_cons (fun _ h => by cases h; exact v28Slice2) (forall_cons (fun _ h => by cases h; exact v28Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v28R v28G c) v28Pools := buildPoolsBT_sound v28SlicesOk
def v28Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G (3 - 1) xs.toFinset) v28Empty := trivial
def v28Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Test3_0 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Empty 3 v28Block3_0 = true := by decide +kernel
def v28Nodes3 : List NodeSpec := v28Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Check3 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Empty 3 v28Nodes3 = true := v28Test3_0
def v28Bucket3 : BT (List (List Nat)) := buildBucketsBT v28W v28Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G 3 xs.toFinset) v28Bucket3 := buildBucketsBT_sound (by decide) v28Pairs v28WOk v28PoolsOk v28AutosOk v28EmptyOk v28Check3
def v28Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Test4_0 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket3 4 v28Block4_0 = true := by decide +kernel
def v28Nodes4 : List NodeSpec := v28Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Check4 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket3 4 v28Nodes4 = true := v28Test4_0
def v28Bucket4 : BT (List (List Nat)) := buildBucketsBT v28W v28Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G 4 xs.toFinset) v28Bucket4 := buildBucketsBT_sound (by decide) v28Pairs v28WOk v28PoolsOk v28AutosOk v28Bucket3Ok v28Check4
def v28Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Test5_0 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket4 5 v28Block5_0 = true := by decide +kernel
def v28Nodes5 : List NodeSpec := v28Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Check5 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket4 5 v28Nodes5 = true := v28Test5_0
def v28Bucket5 : BT (List (List Nat)) := buildBucketsBT v28W v28Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G 5 xs.toFinset) v28Bucket5 := buildBucketsBT_sound (by decide) v28Pairs v28WOk v28PoolsOk v28AutosOk v28Bucket4Ok v28Check5
def v28Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Test6_0 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket5 6 v28Block6_0 = true := by decide +kernel
def v28Nodes6 : List NodeSpec := v28Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Check6 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket5 6 v28Nodes6 = true := v28Test6_0
def v28Bucket6 : BT (List (List Nat)) := buildBucketsBT v28W v28Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G 6 xs.toFinset) v28Bucket6 := buildBucketsBT_sound (by decide) v28Pairs v28WOk v28PoolsOk v28AutosOk v28Bucket5Ok v28Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bound : Lower v28R v28G 7 := lower_of_forestBT (essPairs := [(VAR 0,10,11),(VAR 1,9,11),(VAR 3,3,11),(VAR 5,3,35)]) (by decide +kernel) v28Bucket6Ok (by decide +kernel)
def v29R : List Nat := varsOf 44
def v29G : Nat := 0xfff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000
def v29Pos : List Nat := [36,40,12,12,40,36]
def v29Neg : List Nat := [32,32,4,8,8,4]
def v29Mask : Nat := fullMask 6
def v29Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v29Steps : List (Nat × Nat × Nat) := []
def v29W : BT Decor := buildWiresBT 2 v29Base v29Steps
def v29AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(3,5),(2,3)],[(3,5),(2,5)]]
def v29Autos : BT (List (Nat × Nat)) := btOfList 3 v29AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Pairs : goodPairs v29G v29Pos v29Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29BaseOk : ∀ x ∈ v29Base, faithful v29Pos v29Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29WOk : btAll (fun x => faithful v29Pos v29Neg x ∧ x.1 < 2^256) v29W := buildWiresBT_faithful v29BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v29G = v29G) v29Autos := btAll_ofList (autos_of (by decide +kernel))
def v29SliceList : List (Option (Nat × Nat)) := []
def v29Slices : BT (Option (Nat × Nat)) := btOfList 1 v29SliceList
def v29Specs : List PoolSpec := []
def v29Pools : BT (Option BoundPool) := buildPoolsBT 1 v29W v29R v29Slices v29Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v29R v29G p.1 p.2) v29Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v29R v29G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v29R v29G c) v29Pools := buildPoolsBT_sound v29SlicesOk
def v29Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G (3 - 1) xs.toFinset) v29Empty := trivial
def v29Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Test3_0 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Empty 3 v29Block3_0 = true := by decide +kernel
def v29Nodes3 : List NodeSpec := v29Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Check3 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Empty 3 v29Nodes3 = true := v29Test3_0
def v29Bucket3 : BT (List (List Nat)) := buildBucketsBT v29W v29Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G 3 xs.toFinset) v29Bucket3 := buildBucketsBT_sound (by decide) v29Pairs v29WOk v29PoolsOk v29AutosOk v29EmptyOk v29Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bound : Lower v29R v29G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,4,36)]) (by decide +kernel) v29Bucket3Ok (by decide +kernel)
def v30R : List Nat := varsOf 45
def v30G : Nat := 0xaaa0aaa0a000a000aaa0aaa0a000a000aaa0aaa0a000a000aaa0aaa0a000a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,12,13)]) (by decide +kernel) v29Bound
def v31R : List Nat := varsOf 15
def v31G : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8eee8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bound : Lower v31R v31G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,1,5)]) (by decide +kernel) v10Bound
def v32R : List Nat := varsOf 39
def v32G : Nat := 0xeeeeeeeea8a8a8a8eeeeeeeea8a8a8a8eeeeeeeea8a8a8a8eeeeeeeea8a8a8a8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bound : Lower v32R v32G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,1,5)]) (by decide +kernel) v22Bound
def v33R : List Nat := varsOf 43
def v33G : Nat := 0xeeeeeeeeaa88aa88eeeeeeeeaa88aa88eeeeeeeeaa88aa88eeeeeeeeaa88aa88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bound : Lower v33R v33G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,1,9)]) (by decide +kernel) v22Bound
def v34R : List Nat := varsOf 45
def v34G : Nat := 0xfffafffaaaa0aaa0fffafffaaaa0aaa0fffafffaaaa0aaa0fffafffaaaa0aaa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bound : Lower v34R v34G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,1,5)]) (by decide +kernel) v26Bound
def v35R : List Nat := varsOf 46
def v35G : Nat := 0xfffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0
def v35Pos : List Nat := [10,12,6,6,12,10,34,40,36,40,34,36]
def v35Neg : List Nat := [8,8,2,4,4,2,2,8,4,32,32,32]
def v35Mask : Nat := fullMask 12
def v35Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v35Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v35W : BT Decor := buildWiresBT 4 v35Base v35Steps
def v35AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(1,2)],[(1,3)],[(1,5)],[(3,5),(2,3)],[(3,5),(2,5)],[(3,5),(1,2)],[(2,3),(1,2)],[(2,5),(1,2)],[(2,3),(1,3)],[(3,5),(1,3)],[(2,5),(1,3)],[(2,5),(1,5)],[(3,5),(1,5)],[(2,3),(1,5)],[(3,5),(2,3),(1,2)],[(3,5),(2,5),(1,2)],[(3,5),(2,3),(1,3)],[(3,5),(2,5),(1,3)],[(3,5),(2,5),(1,5)],[(3,5),(2,3),(1,5)]]
def v35Autos : BT (List (Nat × Nat)) := btOfList 5 v35AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Pairs : goodPairs v35G v35Pos v35Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35BaseOk : ∀ x ∈ v35Base, faithful v35Pos v35Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35WOk : btAll (fun x => faithful v35Pos v35Neg x ∧ x.1 < 2^256) v35W := buildWiresBT_faithful v35BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v35G = v35G) v35Autos := btAll_ofList (autos_of (by decide +kernel))
def v35SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 32 0,4)]
def v35Slices : BT (Option (Nat × Nat)) := btOfList 2 v35SliceList
def v35Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v35Pools : BT (Option BoundPool) := buildPoolsBT 2 v35W v35R v35Slices v35Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice3 : Slice v35R v35G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice2 : Slice v35R v35G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice1 : Slice v35R v35G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice0 : Slice v35R v35G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v35R v35G p.1 p.2) v35Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v35R v35G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v35Slice0) (forall_cons (fun _ h => by cases h; exact v35Slice1) (forall_cons (fun _ h => by cases h; exact v35Slice2) (forall_cons (fun _ h => by cases h; exact v35Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v35R v35G c) v35Pools := buildPoolsBT_sound v35SlicesOk
def v35Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G (3 - 1) xs.toFinset) v35Empty := trivial
def v35Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test3_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Empty 3 v35Block3_0 = true := by decide +kernel
def v35Nodes3 : List NodeSpec := v35Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check3 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Empty 3 v35Nodes3 = true := v35Test3_0
def v35Bucket3 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 3 xs.toFinset) v35Bucket3 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35EmptyOk v35Check3
def v35Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test4_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket3 4 v35Block4_0 = true := by decide +kernel
def v35Nodes4 : List NodeSpec := v35Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check4 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket3 4 v35Nodes4 = true := v35Test4_0
def v35Bucket4 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 4 xs.toFinset) v35Bucket4 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35Bucket3Ok v35Check4
def v35Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test5_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket4 5 v35Block5_0 = true := by decide +kernel
def v35Nodes5 : List NodeSpec := v35Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check5 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket4 5 v35Nodes5 = true := v35Test5_0
def v35Bucket5 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 5 xs.toFinset) v35Bucket5 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35Bucket4Ok v35Check5
def v35Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test6_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket5 6 v35Block6_0 = true := by decide +kernel
def v35Nodes6 : List NodeSpec := v35Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check6 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket5 6 v35Nodes6 = true := v35Test6_0
def v35Bucket6 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 6 xs.toFinset) v35Bucket6 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35Bucket5Ok v35Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bound : Lower v35R v35G 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10),(VAR 5,2,34)]) (by decide +kernel) v35Bucket6Ok (by decide +kernel)
def v36R : List Nat := varsOf 47
def v36G : Nat := 0xeee8eee8a880a880eee8eee8a880a880eee8eee8a880a880eee8eee8a880a880
def v36Pos : List Nat := [13,38,7,7,11,38,7,42,11,38,35,35,11,13,13,37,42,35,41,35,42]
def v36Neg : List Nat := [12,36,5,6,10,34,3,34,3,6,3,34,9,9,5,5,10,1,9,33,40]
def v36Mask : Nat := fullMask 21
def v36Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xefd5d,0xef544),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1b1ffe,0x10ff8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe26f,0xc20f),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x157191,0x153011),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1f8ea2,0x1808a2)]
def v36Steps : List (Nat × Nat × Nat) := [(0,1,4),(1,1,4),(0,0,6),(2,1,4)]
def v36W : BT Decor := buildWiresBT 4 v36Base v36Steps
def v36AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,5)],[(2,3),(1,5)]]
def v36Autos : BT (List (Nat × Nat)) := btOfList 2 v36AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Pairs : goodPairs v36G v36Pos v36Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36BaseOk : ∀ x ∈ v36Base, faithful v36Pos v36Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36WOk : btAll (fun x => faithful v36Pos v36Neg x ∧ x.1 < 2^256) v36W := buildWiresBT_faithful v36BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v36G = v36G) v36Autos := btAll_ofList (autos_of (by decide +kernel))
def v36SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,7),some (subcubeFast 0 2,5),some (subcubeFast 0 4,5),some (subcubeFast 0 8,5),some (subcubeFast 0 32,5),some (subcubeFast 2 0,5),some (subcubeFast 2 1,4),some (subcubeFast 4 0,7),some (subcubeFast 8 0,7)]
def v36Slices : BT (Option (Nat × Nat)) := btOfList 4 v36SliceList
def v36Specs : List PoolSpec := [(0,[]),(7,[]),(8,[]),(0,[(0,1,4)]),(5,[]),(6,[]),(7,[(0,1,4)]),(8,[(0,1,4)]),(0,[(0,1,4),(1,1,4)]),(1,[]),(7,[(0,1,4),(1,1,4)]),(8,[(0,1,4),(1,1,4)]),(4,[]),(2,[]),(3,[]),(0,[(1,1,4)]),(7,[(1,1,4)]),(8,[(1,1,4)]),(0,[(2,1,4)]),(7,[(2,1,4)]),(8,[(2,1,4)])]
def v36Pools : BT (Option BoundPool) := buildPoolsBT 5 v36W v36R v36Slices v36Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice8 : Slice v36R v36G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice7 : Slice v36R v36G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice6 : Slice v36R v36G (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice5 : Slice v36R v36G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice4 : Slice v36R v36G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice3 : Slice v36R v36G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice2 : Slice v36R v36G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice1 : Slice v36R v36G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice0 : Slice v36R v36G (subcubeFast 0 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v36R v36G p.1 p.2) v36Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v36R v36G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v36Slice0) (forall_cons (fun _ h => by cases h; exact v36Slice1) (forall_cons (fun _ h => by cases h; exact v36Slice2) (forall_cons (fun _ h => by cases h; exact v36Slice3) (forall_cons (fun _ h => by cases h; exact v36Slice4) (forall_cons (fun _ h => by cases h; exact v36Slice5) (forall_cons (fun _ h => by cases h; exact v36Slice6) (forall_cons (fun _ h => by cases h; exact v36Slice7) (forall_cons (fun _ h => by cases h; exact v36Slice8) (fun _ h => (List.not_mem_nil h).elim))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v36R v36G c) v36Pools := buildPoolsBT_sound v36SlicesOk
def v36Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G (6 - 1) xs.toFinset) v36Empty := trivial
def v36Block6_0 : List NodeSpec := [([0,2,3,5,6],[4,5,8,9,10,11],[0]),([0,1,2,3,4,7],[0,1,2,9,12,13,14,15],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Empty 6 v36Block6_0 = true := by decide +kernel
def v36Nodes6 : List NodeSpec := v36Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check6 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Empty 6 v36Nodes6 = true := v36Test6_0
def v36Bucket6 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 6 xs.toFinset) v36Bucket6 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36EmptyOk v36Check6
def v36Block7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,9,12,13,14],[0]),([0,1,2,3,4,6],[0,1,2,9,12,13,14,15,16,17],[0]),([0,1,2,3,4,8],[0,1,2,4,5,9,12,13,14,18,19,20],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test7_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket6 7 v36Block7_0 = true := by decide +kernel
def v36Nodes7 : List NodeSpec := v36Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check7 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket6 7 v36Nodes7 = true := v36Test7_0
def v36Bucket7 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 7 xs.toFinset) v36Bucket7 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket6Ok v36Check7
def v36Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test8_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket7 8 v36Block8_0 = true := by decide +kernel
def v36Nodes8 : List NodeSpec := v36Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check8 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket7 8 v36Nodes8 = true := v36Test8_0
def v36Bucket8 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 8 xs.toFinset) v36Bucket8 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket7Ok v36Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bound : Lower v36R v36G 9 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 5,3,35)]) (by decide +kernel) v36Bucket8Ok (by decide +kernel)
def v37R : List Nat := varsOf 51
def v37G : Nat := 0xeeeeeeeeeeee8888eeeeeeeeeeee8888eeeeeeeeeeee8888eeeeeeeeeeee8888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bound : Lower v37R v37G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v22Bound
def v38R : List Nat := varsOf 53
def v38G : Nat := 0xfafafafafafaa0a0fafafafafafaa0a0fafafafafafaa0a0fafafafafafaa0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Bound : Lower v38R v38G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v23Bound
def v39R : List Nat := varsOf 54
def v39G : Nat := 0xfcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bound : Lower v39R v39G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) v25Bound
def v40R : List Nat := varsOf 55
def v40G : Nat := 0xe8e8e8e8e8e88080e8e8e8e8e8e88080e8e8e8e8e8e88080e8e8e8e8e8e88080
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v40Bound : Lower v40R v40G 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,3,19)]) (by decide +kernel) v24Bound
def v41R : List Nat := varsOf 57
def v41G : Nat := 0xffaaffaaffaaaa00ffaaffaaffaaaa00ffaaffaaffaaaa00ffaaffaaffaaaa00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v41Bound : Lower v41R v41G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v26Bound
def v42R : List Nat := varsOf 58
def v42G : Nat := 0xffccffccffcccc00ffccffccffcccc00ffccffccffcccc00ffccffccffcccc00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bound : Lower v42R v42G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) v27Bound
def v43R : List Nat := varsOf 59
def v43G : Nat := 0xee88ee88ee888800ee88ee88ee888800ee88ee88ee888800ee88ee88ee888800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bound : Lower v43R v43G 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,3,19)]) (by decide +kernel) v28Bound
def v44R : List Nat := varsOf 29
def v44G : Nat := 0xfaa0aaa0faa0aaa0faa0aaa0faa0aaa0faa0aaa0faa0aaa0faa0aaa0faa0aaa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bound : Lower v44R v44G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,12,28)]) (by decide +kernel) v13Bound
def v45R : List Nat := varsOf 53
def v45G : Nat := 0xfafaaaaafafaa0a0fafaaaaafafaa0a0fafaaaaafafaa0a0fafaaaaafafaa0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Bound : Lower v45R v45G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) v4Bound
def v46R : List Nat := varsOf 57
def v46G : Nat := 0xffaaaaaaffaaaa00ffaaaaaaffaaaa00ffaaaaaaffaaaa00ffaaaaaaffaaaa00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v46Bound : Lower v46R v46G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) v8Bound
def v47R : List Nat := varsOf 60
def v47G : Nat := 0xfff0fff0fff0f000fff0fff0fff0f000fff0fff0fff0f000fff0fff0fff0f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v47Bound : Lower v47R v47G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,4,20)]) (by decide +kernel) v29Bound
def v48R : List Nat := varsOf 61
def v48G : Nat := 0xfaa0aaa0faa0a000faa0aaa0faa0a000faa0aaa0faa0a000faa0aaa0faa0a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bound : Lower v48R v48G 8 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,5,37)]) (by decide +kernel) v12Bound
def v49R : List Nat := varsOf 30
def v49G : Nat := 0xfcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Bound : Lower v49R v49G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,12,28)]) (by decide +kernel) v1Bound
def v50R : List Nat := varsOf 54
def v50G : Nat := 0xfcfcccccfcfc0000fcfcccccfcfc0000fcfcccccfcfc0000fcfcccccfcfc0000
def v50Pos : List Nat := [18,38,18,20,20,38,34,52]
def v50Neg : List Nat := [16,36,2,4,16,6,2,36]
def v50Mask : Nat := fullMask 8
def v50Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,103,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,186,170),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,157,17),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,226,130)]
def v50Steps : List (Nat × Nat × Nat) := []
def v50W : BT Decor := buildWiresBT 2 v50Base v50Steps
def v50AutoList : List (List (Nat × Nat)) := [[],[(2,5),(1,4)]]
def v50Autos : BT (List (Nat × Nat)) := btOfList 1 v50AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Pairs : goodPairs v50G v50Pos v50Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50BaseOk : ∀ x ∈ v50Base, faithful v50Pos v50Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50WOk : btAll (fun x => faithful v50Pos v50Neg x ∧ x.1 < 2^256) v50W := buildWiresBT_faithful v50BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v50G = v50G) v50Autos := btAll_ofList (autos_of (by decide +kernel))
def v50SliceList : List (Option (Nat × Nat)) := []
def v50Slices : BT (Option (Nat × Nat)) := btOfList 1 v50SliceList
def v50Specs : List PoolSpec := []
def v50Pools : BT (Option BoundPool) := buildPoolsBT 1 v50W v50R v50Slices v50Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v50R v50G p.1 p.2) v50Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v50R v50G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v50R v50G c) v50Pools := buildPoolsBT_sound v50SlicesOk
def v50Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v50G (3 - 1) xs.toFinset) v50Empty := trivial
def v50Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Test3_0 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Empty 3 v50Block3_0 = true := by decide +kernel
def v50Nodes3 : List NodeSpec := v50Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Check3 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Empty 3 v50Nodes3 = true := v50Test3_0
def v50Bucket3 : BT (List (List Nat)) := buildBucketsBT v50W v50Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v50G 3 xs.toFinset) v50Bucket3 := buildBucketsBT_sound (by decide) v50Pairs v50WOk v50PoolsOk v50AutosOk v50EmptyOk v50Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bound : Lower v50R v50G 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,16,20),(VAR 4,2,18),(VAR 5,2,34)]) (by decide +kernel) v50Bucket3Ok (by decide +kernel)
def v51R : List Nat := varsOf 58
def v51G : Nat := 0xffccccccffcc0000ffccccccffcc0000ffccccccffcc0000ffccccccffcc0000
def v51Pos : List Nat := [18,42,18,24,24,42,34,56]
def v51Neg : List Nat := [16,40,2,8,16,10,2,40]
def v51Mask : Nat := fullMask 8
def v51Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,103,100),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,186,170),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,157,17),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,226,130)]
def v51Steps : List (Nat × Nat × Nat) := []
def v51W : BT Decor := buildWiresBT 2 v51Base v51Steps
def v51AutoList : List (List (Nat × Nat)) := [[],[(3,5),(1,4)]]
def v51Autos : BT (List (Nat × Nat)) := btOfList 1 v51AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Pairs : goodPairs v51G v51Pos v51Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51BaseOk : ∀ x ∈ v51Base, faithful v51Pos v51Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51WOk : btAll (fun x => faithful v51Pos v51Neg x ∧ x.1 < 2^256) v51W := buildWiresBT_faithful v51BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v51G = v51G) v51Autos := btAll_ofList (autos_of (by decide +kernel))
def v51SliceList : List (Option (Nat × Nat)) := []
def v51Slices : BT (Option (Nat × Nat)) := btOfList 1 v51SliceList
def v51Specs : List PoolSpec := []
def v51Pools : BT (Option BoundPool) := buildPoolsBT 1 v51W v51R v51Slices v51Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v51R v51G p.1 p.2) v51Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v51R v51G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v51R v51G c) v51Pools := buildPoolsBT_sound v51SlicesOk
def v51Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v51G (3 - 1) xs.toFinset) v51Empty := trivial
def v51Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Test3_0 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Empty 3 v51Block3_0 = true := by decide +kernel
def v51Nodes3 : List NodeSpec := v51Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Check3 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Empty 3 v51Nodes3 = true := v51Test3_0
def v51Bucket3 : BT (List (List Nat)) := buildBucketsBT v51W v51Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v51G 3 xs.toFinset) v51Bucket3 := buildBucketsBT_sound (by decide) v51Pairs v51WOk v51PoolsOk v51AutosOk v51EmptyOk v51Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Bound : Lower v51R v51G 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,16,24),(VAR 4,2,18),(VAR 5,2,34)]) (by decide +kernel) v51Bucket3Ok (by decide +kernel)
def v52R : List Nat := varsOf 62
def v52G : Nat := 0xfcc0ccc0fcc00000fcc0ccc0fcc00000fcc0ccc0fcc00000fcc0ccc0fcc00000
def v52Pos : List Nat := [26,28,42,28,26,28,22,38,42,22,26,42,22,60,22,46,46,38,42]
def v52Neg : List Nat := [24,24,44,20,18,12,6,6,40,20,10,10,18,44,16,44,14,34,34]
def v52Mask : Nat := fullMask 19
def v52Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x7dfd5,0x71cd0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3f2ea,0x1a2ec),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x5ad3f,0x1ad27),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x767b,0x521b),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7a984,0x6a104)]
def v52Steps : List (Nat × Nat × Nat) := [(0,0,1),(3,0,1),(0,1,2),(2,2,5)]
def v52W : BT Decor := buildWiresBT 4 v52Base v52Steps
def v52AutoList : List (List (Nat × Nat)) := [[],[(2,3)]]
def v52Autos : BT (List (Nat × Nat)) := btOfList 1 v52AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Pairs : goodPairs v52G v52Pos v52Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52BaseOk : ∀ x ∈ v52Base, faithful v52Pos v52Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52WOk : btAll (fun x => faithful v52Pos v52Neg x ∧ x.1 < 2^256) v52W := buildWiresBT_faithful v52BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v52G = v52G) v52Autos := btAll_ofList (autos_of (by decide +kernel))
def v52SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 32,5),some (subcubeFast 0 48,4),some (subcubeFast 32 0,5)]
def v52Slices : BT (Option (Nat × Nat)) := btOfList 3 v52SliceList
def v52Specs : List PoolSpec := [(1,[]),(0,[]),(2,[]),(4,[]),(3,[])]
def v52Pools : BT (Option BoundPool) := buildPoolsBT 3 v52W v52R v52Slices v52Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice4 : Slice v52R v52G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice3 : Slice v52R v52G (subcubeFast 0 48) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice2 : Slice v52R v52G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v49R) (qGoal := v49G) (by decide +kernel) v49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice1 : Slice v52R v52G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v50R) (qGoal := v50G) (by decide +kernel) v50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice0 : Slice v52R v52G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v52R v52G p.1 p.2) v52Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v52R v52G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v52Slice0) (forall_cons (fun _ h => by cases h; exact v52Slice1) (forall_cons (fun _ h => by cases h; exact v52Slice2) (forall_cons (fun _ h => by cases h; exact v52Slice3) (forall_cons (fun _ h => by cases h; exact v52Slice4) (fun _ h => (List.not_mem_nil h).elim))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v52R v52G c) v52Pools := buildPoolsBT_sound v52SlicesOk
def v52Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G (4 - 1) xs.toFinset) v52Empty := trivial
def v52Block4_0 : List NodeSpec := [([0,1,3,4,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test4_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Empty 4 v52Block4_0 = true := by decide +kernel
def v52Nodes4 : List NodeSpec := v52Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check4 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Empty 4 v52Nodes4 = true := v52Test4_0
def v52Bucket4 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 4 xs.toFinset) v52Bucket4 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52EmptyOk v52Check4
def v52Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0],[0]),([0,1,2,3,4,6],[2,3],[0]),([0,1,2,3,4,7],[1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test5_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket4 5 v52Block5_0 = true := by decide +kernel
def v52Nodes5 : List NodeSpec := v52Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check5 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket4 5 v52Nodes5 = true := v52Test5_0
def v52Bucket5 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 5 xs.toFinset) v52Bucket5 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52Bucket4Ok v52Check5
def v52Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test6_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket5 6 v52Block6_0 = true := by decide +kernel
def v52Nodes6 : List NodeSpec := v52Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check6 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket5 6 v52Nodes6 = true := v52Test6_0
def v52Bucket6 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 6 xs.toFinset) v52Bucket6 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52Bucket5Ok v52Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bound : Lower v52R v52G 7 := lower_of_forestBT (essPairs := [(VAR 1,20,22),(VAR 2,18,22),(VAR 3,18,26),(VAR 4,6,22),(VAR 5,6,38)]) (by decide +kernel) v52Bucket6Ok (by decide +kernel)
def v53R : List Nat := varsOf 31
def v53G : Nat := 0xfee8eee8fee8eee8fee8eee8fee8eee8fee8eee8fee8eee8fee8eee8fee8eee8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v53Bound : Lower v53R v53G 8 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,12,28)]) (by decide +kernel) v21Bound
def v54R : List Nat := varsOf 55
def v54G : Nat := 0xfefeeeeefefea8a8fefeeeeefefea8a8fefeeeeefefea8a8fefeeeeefefea8a8
def v54Pos : List Nat := [5,18,3,3,20,5,18,17,17,34,33,33,38,20,38,52,52]
def v54Neg : List Nat := [4,16,1,2,16,1,2,1,16,2,1,32,36,4,6,48,36]
def v54Mask : Nat := fullMask 17
def v54Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3501,1188),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x524e,0x4248),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1f031,0x17001),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1a1d2,0x8112),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1de00,0x19800)]
def v54Steps : List (Nat × Nat × Nat) := []
def v54W : BT Decor := buildWiresBT 3 v54Base v54Steps
def v54AutoList : List (List (Nat × Nat)) := [[],[(2,5),(1,4)]]
def v54Autos : BT (List (Nat × Nat)) := btOfList 1 v54AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Pairs : goodPairs v54G v54Pos v54Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54BaseOk : ∀ x ∈ v54Base, faithful v54Pos v54Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54WOk : btAll (fun x => faithful v54Pos v54Neg x ∧ x.1 < 2^256) v54W := buildWiresBT_faithful v54BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v54G = v54G) v54Autos := btAll_ofList (autos_of (by decide +kernel))
def v54SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,5),some (subcubeFast 4 0,5),some (subcubeFast 16 0,5),some (subcubeFast 32 0,5)]
def v54Slices : BT (Option (Nat × Nat)) := btOfList 2 v54SliceList
def v54Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v54Pools : BT (Option BoundPool) := buildPoolsBT 2 v54W v54R v54Slices v54Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Slice3 : Slice v54R v54G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Slice2 : Slice v54R v54G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Slice1 : Slice v54R v54G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Slice0 : Slice v54R v54G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v45R) (qGoal := v45G) (by decide +kernel) v45Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v54R v54G p.1 p.2) v54Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v54R v54G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v54Slice0) (forall_cons (fun _ h => by cases h; exact v54Slice1) (forall_cons (fun _ h => by cases h; exact v54Slice2) (forall_cons (fun _ h => by cases h; exact v54Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v54R v54G c) v54Pools := buildPoolsBT_sound v54SlicesOk
def v54Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v54G (6 - 1) xs.toFinset) v54Empty := trivial
def v54Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Test6_0 : checkNodesBT v54W v54G v54Mask v54Pools v54Autos v54Empty 6 v54Block6_0 = true := by decide +kernel
def v54Nodes6 : List NodeSpec := v54Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Check6 : checkNodesBT v54W v54G v54Mask v54Pools v54Autos v54Empty 6 v54Nodes6 = true := v54Test6_0
def v54Bucket6 : BT (List (List Nat)) := buildBucketsBT v54W v54Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v54G 6 xs.toFinset) v54Bucket6 := buildBucketsBT_sound (by decide) v54Pairs v54WOk v54PoolsOk v54AutosOk v54EmptyOk v54Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Bound : Lower v54R v54G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v54Bucket6Ok (by decide +kernel)
def v55R : List Nat := varsOf 59
def v55G : Nat := 0xffeeeeeeffeeaa88ffeeeeeeffeeaa88ffeeeeeeffeeaa88ffeeeeeeffeeaa88
def v55Pos : List Nat := [9,18,3,3,24,9,18,17,17,34,33,33,42,24,42,56,56]
def v55Neg : List Nat := [8,16,1,2,16,1,2,1,16,2,1,32,40,8,10,48,40]
def v55Mask : Nat := fullMask 17
def v55Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3501,1188),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x524e,0x4248),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1f031,0x17001),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1a1d2,0x8112),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1de00,0x19800)]
def v55Steps : List (Nat × Nat × Nat) := []
def v55W : BT Decor := buildWiresBT 3 v55Base v55Steps
def v55AutoList : List (List (Nat × Nat)) := [[],[(3,5),(1,4)]]
def v55Autos : BT (List (Nat × Nat)) := btOfList 1 v55AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Pairs : goodPairs v55G v55Pos v55Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55BaseOk : ∀ x ∈ v55Base, faithful v55Pos v55Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55WOk : btAll (fun x => faithful v55Pos v55Neg x ∧ x.1 < 2^256) v55W := buildWiresBT_faithful v55BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v55G = v55G) v55Autos := btAll_ofList (autos_of (by decide +kernel))
def v55SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,5),some (subcubeFast 8 0,5),some (subcubeFast 16 0,5),some (subcubeFast 32 0,5)]
def v55Slices : BT (Option (Nat × Nat)) := btOfList 2 v55SliceList
def v55Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v55Pools : BT (Option BoundPool) := buildPoolsBT 2 v55W v55R v55Slices v55Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice3 : Slice v55R v55G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice2 : Slice v55R v55G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice1 : Slice v55R v55G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice0 : Slice v55R v55G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v46R) (qGoal := v46G) (by decide +kernel) v46Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v55R v55G p.1 p.2) v55Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v55R v55G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v55Slice0) (forall_cons (fun _ h => by cases h; exact v55Slice1) (forall_cons (fun _ h => by cases h; exact v55Slice2) (forall_cons (fun _ h => by cases h; exact v55Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v55R v55G c) v55Pools := buildPoolsBT_sound v55SlicesOk
def v55Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v55G (6 - 1) xs.toFinset) v55Empty := trivial
def v55Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Test6_0 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Empty 6 v55Block6_0 = true := by decide +kernel
def v55Nodes6 : List NodeSpec := v55Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Check6 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Empty 6 v55Nodes6 = true := v55Test6_0
def v55Bucket6 : BT (List (List Nat)) := buildBucketsBT v55W v55Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v55G 6 xs.toFinset) v55Bucket6 := buildBucketsBT_sound (by decide) v55Pairs v55WOk v55PoolsOk v55AutosOk v55EmptyOk v55Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bound : Lower v55R v55G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v55Bucket6Ok (by decide +kernel)
def v56R : List Nat := varsOf 61
def v56G : Nat := 0xfffafffafffaaaa0fffafffafffaaaa0fffafffafffaaaa0fffafffafffaaaa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v56Bound : Lower v56R v56G 6 := lift_of (z := 20) (o := 0) (essPairs := [(VAR 2,1,5),(VAR 4,1,17)]) (by decide +kernel) v26Bound
def v57R : List Nat := varsOf 62
def v57G : Nat := 0xfffcfffcfffcfcc0fffcfffcfffcfcc0fffcfffcfffcfcc0fffcfffcfffcfcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Bound : Lower v57R v57G 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) v35Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xfee8eee8fee8a880fee8eee8fee8a880fee8eee8fee8a880fee8eee8fee8a880
def v0Pos : List Nat := [13,22,13,22,25,7,21,26,11,22,19,38,35,37,7,7,11,19,35,13,26,13,21,38,37,7,28,28,60,25,41,60,60,21,25,46,37,41,46,15,15,19,35,11,41,42,26,26,21,37,38,42,54,7,22,28,60,38,28,45,11,19,28,28,21,42,35,19,15,11,7,42,11,19,22,25,25,41,21,35,51,42,58,38,54,19,13,35,37,25,41,11,15,41,41,13,42,45,38,7,7,30,13,35,35,13,28,13]
def v0Neg : List Nat := [12,20,14,18,24,3,20,18,3,6,3,6,3,36,6,4,10,18,34,9,24,5,5,36,5,5,24,20,56,9,9,52,44,17,17,44,33,33,14,14,3,17,33,9,40,40,14,10,1,1,34,44,52,1,16,18,50,44,16,33,8,16,14,44,49,10,1,1,12,14,2,34,1,49,14,1,49,1,16,50,50,50,34,52,36,2,44,2,44,18,44,2,5,10,12,8,8,44,33,17,33,24,3,6,10,17,17,33]
def v0Mask : Nat := fullMask 108
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xbdaffe1fb7d38231fb6636ff575,0xe5c10003b0d08230f3663681520),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1bd18bf87fe327cefc80297dfaa,0x1c02aa784e24184c1c000075fac),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe7e91584451cff701db9fe8ea6f,0x8255580430c21840c98be0ea47),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xe63fe4639b2dd88f9edfc390195,0x123e5400432d208f8c974190015),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x42002355e09e5d1c207bc5206da,0x628020bd20125d002069c1200da),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x187659fa0860b1e3479d1843800,0x816055f92818b1c343990842000)]
def v0Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,0,2),(1,0,2),(2,0,2),(3,0,2),(1,0,4),(2,0,4),(1,0,5),(2,0,5),(0,1,2),(1,1,2),(2,1,2),(3,1,2),(0,1,3),(1,1,3),(2,1,3),(3,1,3),(1,1,4),(2,1,4),(1,1,5),(2,1,5),(0,2,3),(1,2,3),(0,0,31),(2,0,31),(3,0,31),(0,1,31),(1,1,31),(3,1,31),(2,2,3),(1,2,4),(2,2,4),(1,2,5),(2,2,5),(1,2,8),(2,2,8),(3,2,8),(1,3,4),(2,3,4),(1,3,5),(2,3,5),(1,4,5),(3,4,5),(1,4,8),(3,4,31),(1,5,8),(3,5,31),(0,8,31),(3,8,31),(2,0,30),(1,1,30),(0,0,59),(3,0,59),(1,2,6),(0,2,59),(0,3,59),(1,6,30),(3,30,31),(3,6,31),(1,2,37),(1,3,37),(0,0,50),(3,2,50),(3,3,50),(3,6,50),(0,0,73),(2,0,73),(0,1,50),(3,1,50),(1,2,77),(3,2,77),(0,31,50),(3,31,50),(2,31,77),(2,0,38),(1,1,38),(0,0,62),(1,6,38),(2,0,40),(1,1,40),(1,3,40),(1,6,40),(0,0,71),(2,0,71),(1,1,71),(1,3,71),(1,1,85),(3,2,7),(1,3,85),(1,4,85),(3,5,7),(1,5,85),(3,0,19),(3,3,19),(3,4,19),(3,5,19),(2,0,21),(1,1,105),(3,3,96),(0,7,31),(0,31,59),(2,31,59),(0,0,66),(3,0,66),(1,1,66),(2,7,30),(1,1,108),(3,30,108),(1,1,114),(1,1,107),(2,7,38),(1,1,119),(3,8,19),(0,0,43),(3,1,43),(0,0,26),(3,2,26),(3,3,26),(3,8,50),(2,0,35),(1,8,30),(1,1,57),(3,30,57),(1,2,35),(1,3,35),(3,35,50),(2,0,76),(1,2,76),(2,31,76),(1,3,57),(1,8,38),(3,1,89),(1,8,40),(2,0,42),(1,1,42),(1,3,42),(3,1,144),(1,8,42),(2,0,44),(0,0,138),(3,1,138),(0,0,52),(3,1,52),(1,1,74),(0,0,54),(3,1,54),(3,9,31),(3,9,59),(1,2,9),(1,9,30),(1,3,32),(1,4,32),(1,5,32),(0,1,157),(1,9,38),(0,0,23),(3,2,23),(1,3,12),(2,3,12),(1,4,12),(1,5,12),(0,12,23),(3,12,23),(1,10,22),(1,3,165),(3,10,23),(1,10,24),(2,0,25),(3,1,159),(1,10,25),(3,3,123),(3,3,11),(1,1,180),(2,11,22),(0,11,23),(2,11,24),(2,11,25),(1,12,22),(3,12,50),(1,1,171),(1,3,171),(1,12,24),(1,12,25),(3,1,191),(3,12,26),(1,2,27),(1,3,27),(1,12,27),(1,2,29),(1,3,29),(1,12,29),(2,0,47),(1,1,47),(1,12,47),(2,0,49),(1,1,49),(1,12,49),(2,0,72),(3,2,168),(1,2,91),(3,2,169),(1,3,13),(1,13,22),(1,1,164),(3,13,23),(1,13,24),(1,13,25),(3,3,14),(0,14,19),(1,3,217),(3,3,217),(0,14,31),(2,14,31),(0,14,50),(2,14,217),(0,19,50),(0,0,36),(0,14,36),(1,1,226),(3,1,226),(0,36,50),(1,1,223),(2,14,20),(3,20,50),(2,31,151),(0,1,220),(2,1,220),(2,14,35),(2,14,37),(2,50,234),(0,50,227),(2,227,234),(3,3,16),(0,16,19),(0,16,31),(1,1,209),(3,0,133),(0,85,109),(3,85,109),(2,19,148),(1,0,109),(2,0,109),(1,4,246),(1,5,246),(2,3,18),(1,25,85),(0,50,85),(2,50,85),(2,19,38),(2,0,64),(2,1,70),(1,3,70),(1,19,70),(2,19,70),(2,0,224),(1,2,262),(1,3,101),(0,31,70),(1,31,70),(2,31,70),(2,19,47),(2,19,49),(2,36,70),(2,36,51),(3,3,208),(0,14,208),(3,2,152),(3,1,208),(3,3,261),(1,20,47),(1,20,70),(3,21,31),(2,31,124),(0,26,31),(3,32,50),(2,26,32),(2,0,80),(3,27,31),(3,29,31),(2,31,60),(3,32,59),(3,34,59),(2,31,61),(3,5,115),(3,4,249),(3,5,249),(1,30,32),(1,30,128),(3,1,267),(1,1,87),(1,1,142)]
def v0W : BT Decor := buildWiresBT 9 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[],[(2,3)]]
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
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,8),some (subcubeFast 0 2,6),some (subcubeFast 0 4,7),some (subcubeFast 0 8,7),some (subcubeFast 0 32,8),some (subcubeFast 0 48,7),some (subcubeFast 1 0,7),some (subcubeFast 1 4,4),some (subcubeFast 1 8,4),some (subcubeFast 1 32,5),some (subcubeFast 1 48,4),some (subcubeFast 2 0,8),some (subcubeFast 2 1,5),some (subcubeFast 2 4,5),some (subcubeFast 2 8,5),some (subcubeFast 2 32,5),some (subcubeFast 2 48,4),some (subcubeFast 4 0,8),some (subcubeFast 4 1,5),some (subcubeFast 4 2,5),some (subcubeFast 4 8,5),some (subcubeFast 4 48,4),some (subcubeFast 8 0,8),some (subcubeFast 8 1,5),some (subcubeFast 8 2,5),some (subcubeFast 8 4,5),some (subcubeFast 8 48,4),some (subcubeFast 16 0,9),some (subcubeFast 16 1,7),some (subcubeFast 16 2,5),some (subcubeFast 16 4,5),some (subcubeFast 16 8,5),some (subcubeFast 16 32,5),some (subcubeFast 18 0,5),some (subcubeFast 18 1,4),some (subcubeFast 20 0,7),some (subcubeFast 20 1,4),some (subcubeFast 20 2,4),some (subcubeFast 20 8,4),some (subcubeFast 24 0,7),some (subcubeFast 24 2,4),some (subcubeFast 24 4,4),some (subcubeFast 32 0,9),some (subcubeFast 32 1,7),some (subcubeFast 32 2,5),some (subcubeFast 32 4,5),some (subcubeFast 32 8,5),some (subcubeFast 33 0,5),some (subcubeFast 34 0,7),some (subcubeFast 34 4,4),some (subcubeFast 34 8,4),some (subcubeFast 36 0,7),some (subcubeFast 36 2,4),some (subcubeFast 36 8,4),some (subcubeFast 40 0,7),some (subcubeFast 40 2,4),some (subcubeFast 40 4,4),some (subcubeFast 48 0,5),some (subcubeFast 48 1,4)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 6 v0SliceList
def v0Specs : List PoolSpec := [(0,[]),(11,[]),(6,[]),(27,[(0,0,1)]),(42,[(0,0,1)]),(27,[(2,0,1)]),(42,[(2,0,1)]),(17,[(2,0,1)]),(11,[(1,2,3)]),(0,[(1,2,3)]),(2,[(2,0,1)]),(1,[]),(22,[(2,0,1)]),(17,[]),(2,[]),(22,[]),(3,[]),(27,[(2,0,1),(1,2,3)]),(27,[(1,2,3)]),(5,[(1,2,3)]),(5,[(2,0,1)]),(42,[(1,2,3)]),(4,[(1,2,3)]),(4,[(2,0,1)]),(6,[(1,2,3)]),(12,[]),(13,[]),(27,[]),(5,[]),(42,[]),(4,[]),(0,[(0,2,3)]),(11,[(0,2,3)]),(17,[(0,0,1)]),(22,[(0,0,1)]),(27,[(0,0,1),(0,2,3)]),(6,[(0,2,3)]),(42,[(0,0,1),(0,2,3)]),(19,[]),(0,[(0,2,3),(1,1,30)]),(42,[(0,0,1),(0,2,3),(1,1,30)]),(27,[(0,2,3),(1,1,30)]),(5,[(0,0,1)]),(42,[(0,2,3),(1,1,30)]),(4,[(0,2,3),(1,1,30)]),(4,[(0,0,1)]),(18,[]),(0,[(0,2,3),(1,2,3)]),(11,[(0,2,3),(1,2,3)]),(27,[(0,0,1),(0,2,3),(1,2,3)]),(6,[(0,2,3),(1,2,3)]),(42,[(0,0,1),(0,2,3),(1,2,3)]),(2,[(0,0,1)]),(35,[(0,0,1)]),(27,[(0,2,3),(1,2,3)]),(5,[(0,2,3),(1,2,3)]),(42,[(0,2,3),(1,2,3)]),(4,[(0,2,3),(1,2,3)]),(48,[(0,2,3),(1,2,3)]),(11,[(1,2,3),(0,2,3)]),(0,[(1,2,3),(0,2,3),(1,6,30)]),(6,[(1,2,3),(0,2,3)]),(2,[(0,0,1),(1,6,30)]),(28,[(1,2,3),(0,2,3),(1,6,30)]),(43,[(1,2,3),(0,2,3),(1,6,30)]),(48,[(1,2,3),(0,2,3)]),(0,[(0,2,3),(1,2,3),(1,6,30)]),(27,[(0,2,3)]),(5,[(0,2,3)]),(42,[(0,2,3)]),(4,[(0,2,3)]),(0,[(0,2,3),(1,6,30)]),(27,[(0,0,1),(0,2,3),(1,6,30)]),(42,[(0,0,1),(0,2,3),(1,6,30)]),(48,[(0,2,3)]),(3,[(0,0,1)]),(27,[(0,0,1),(1,2,3)]),(42,[(0,0,1),(1,2,3)]),(17,[(0,0,1),(3,1,31)]),(0,[(1,2,3),(3,1,31)]),(22,[(0,0,1),(3,1,31)]),(27,[(0,0,1),(1,2,3),(3,1,31)]),(6,[(1,2,3),(3,1,31)]),(42,[(0,0,1),(1,2,3),(3,1,31)]),(0,[(1,2,3),(3,1,31),(1,4,5)]),(28,[(1,2,3),(3,1,31)]),(11,[(1,2,3),(1,4,5)]),(1,[(1,4,5)]),(0,[(1,4,5)]),(17,[(0,0,1),(3,1,31),(1,4,5)]),(2,[(1,4,5)]),(22,[(0,0,1),(3,1,31),(1,4,5)]),(3,[(1,4,5)]),(13,[(1,4,5)]),(29,[]),(48,[(1,2,3)]),(0,[(1,2,3),(1,4,5)]),(28,[(1,2,3)]),(6,[(1,4,5)]),(11,[(1,4,5)]),(6,[(1,4,5),(3,1,50)]),(0,[(1,4,5),(3,1,50)]),(35,[(0,0,1),(3,1,50)]),(27,[(0,0,1),(3,1,50)]),(15,[]),(17,[(0,0,1),(1,4,5)]),(22,[(0,0,1),(1,4,5)]),(17,[(1,4,5)]),(22,[(1,4,5)]),(0,[(1,4,5),(1,2,3),(3,6,31)]),(27,[(0,0,1),(1,2,3),(3,6,31)]),(11,[(1,4,5),(1,2,3)]),(17,[(1,4,5),(0,0,1),(3,6,31)]),(22,[(1,4,5),(0,0,1),(3,6,31)]),(42,[(0,0,1),(1,2,3),(3,6,31)]),(57,[]),(0,[(1,4,5),(3,6,50)]),(35,[(0,0,1),(3,6,50)]),(27,[(0,0,1),(3,6,50)]),(9,[]),(58,[]),(0,[(1,2,3),(3,6,31)]),(17,[(0,0,1),(3,6,31)]),(22,[(0,0,1),(3,6,31)]),(0,[(2,2,3)]),(11,[(2,2,3)]),(27,[(0,0,1),(2,2,3)]),(6,[(2,2,3)]),(42,[(0,0,1),(2,2,3)]),(14,[]),(0,[(2,2,3),(1,2,6)]),(22,[(0,0,1),(1,2,6)]),(3,[(0,0,1),(1,2,6)]),(27,[(2,2,3),(0,0,1),(1,2,6)]),(42,[(2,2,3),(0,0,1),(1,2,6)]),(5,[(0,0,1),(1,2,6)]),(4,[(0,0,1),(1,2,6)]),(27,[(2,2,3)]),(5,[(2,2,3)]),(42,[(2,2,3)]),(4,[(2,2,3)]),(0,[(2,2,3),(1,6,38)]),(22,[(0,0,1),(1,6,38)]),(27,[(0,0,1),(2,2,3),(1,6,38)]),(42,[(0,0,1),(2,2,3),(1,6,38)]),(48,[(2,2,3)]),(0,[(1,2,4)]),(11,[(1,2,4)]),(6,[(1,2,4)]),(42,[(0,0,1),(1,2,4)]),(28,[]),(38,[]),(22,[(1,2,4)]),(42,[(1,2,4)]),(4,[(1,2,4)]),(35,[]),(0,[(2,2,4)]),(11,[(2,2,4)]),(6,[(2,2,4)]),(42,[(0,0,1),(2,2,4)]),(16,[]),(27,[(0,0,1),(1,2,6)]),(0,[(2,2,4),(1,2,6)]),(42,[(2,2,4),(0,0,1),(1,2,6)]),(0,[(2,2,4),(1,4,5),(1,2,6)]),(11,[(2,2,4),(1,4,5)]),(6,[(2,2,4),(1,4,5)]),(17,[(1,4,5),(0,0,1)]),(4,[(2,2,4),(0,0,1),(1,2,6)]),(30,[]),(20,[]),(22,[(2,2,4)]),(0,[(2,2,4),(1,4,5)]),(4,[(0,0,1),(2,2,4)]),(20,[(1,4,5)]),(22,[(2,2,4),(1,4,5)]),(27,[(0,0,1),(1,6,40)]),(0,[(1,4,5),(2,2,4),(1,6,40)]),(11,[(1,4,5),(2,2,4)]),(6,[(1,4,5),(2,2,4)]),(4,[(0,0,1),(2,2,4),(1,6,40)]),(39,[(0,0,1),(1,6,40)]),(48,[]),(10,[]),(4,[(2,2,4)]),(42,[(2,2,4)]),(0,[(2,2,4),(1,6,40)]),(42,[(0,0,1),(2,2,4),(1,6,40)]),(0,[(1,2,6)]),(42,[(0,0,1),(1,2,6)]),(41,[]),(25,[]),(0,[(1,4,5),(1,2,6)]),(25,[(1,4,5)]),(39,[(0,0,1),(1,2,6)]),(28,[(3,1,50)]),(39,[(0,0,1),(3,1,50)]),(42,[(0,0,1),(3,1,50)]),(39,[(0,0,1)]),(0,[(1,4,5),(3,2,50)]),(11,[(1,4,5),(3,2,50)]),(6,[(1,4,5),(3,2,50)]),(27,[(0,0,1),(3,2,50)]),(28,[(3,2,50)]),(22,[(1,4,5),(3,2,50)]),(14,[(1,4,5)]),(27,[(3,2,50)]),(42,[(0,0,1),(3,2,50)]),(21,[]),(39,[(0,0,1),(3,6,50)]),(42,[(0,0,1),(3,6,50)]),(27,[(1,0,1)]),(42,[(1,0,1)]),(0,[(1,1,2)]),(27,[(1,0,1),(1,1,2)]),(42,[(1,0,1),(1,1,2)]),(11,[(0,0,62)]),(17,[(1,0,1),(0,0,1)]),(28,[(1,2,6)]),(43,[(1,2,6)]),(2,[(1,0,1)]),(24,[]),(17,[(1,0,1)]),(28,[(1,1,2)]),(43,[(1,1,2)]),(22,[(1,1,2)]),(22,[(1,0,1)]),(27,[(1,1,2)]),(5,[(1,1,2)]),(5,[(1,0,1)]),(42,[(1,1,2)]),(27,[(1,1,2),(1,0,1),(3,5,7)]),(6,[(3,5,7)]),(42,[(1,1,2),(1,0,1)]),(11,[(3,5,7)]),(17,[(1,0,1),(3,5,7)]),(4,[(1,1,2)]),(2,[(1,0,1),(3,5,7)]),(22,[(1,0,1),(3,5,7)]),(27,[(1,0,1),(3,5,7)]),(43,[]),(4,[(1,0,1)]),(0,[(3,1,2)]),(27,[(1,0,1),(3,1,2)]),(42,[(1,0,1),(3,1,2)]),(11,[(2,0,21)]),(27,[(1,0,1),(3,1,2),(2,0,21)]),(42,[(1,0,1),(3,1,2),(2,0,21)]),(28,[(3,1,2)]),(43,[(3,1,2)]),(27,[(3,1,2),(1,0,1),(3,2,7)]),(42,[(3,1,2),(1,0,1),(3,2,7)]),(11,[(3,2,7)]),(22,[(1,0,1),(3,2,7)]),(3,[(3,1,2)]),(27,[(1,0,1),(3,2,7)]),(22,[(3,1,2)]),(27,[(3,1,2)]),(5,[(3,1,2)]),(42,[(3,1,2)]),(27,[(3,1,2),(1,0,1),(3,5,7)]),(42,[(3,1,2),(1,0,1)]),(4,[(3,1,2)]),(27,[(3,1,2),(2,0,21),(1,1,105)]),(42,[(3,1,2),(2,0,21),(1,1,105)]),(17,[(1,1,105)]),(27,[(1,0,1),(0,2,3)]),(42,[(1,0,1),(0,2,3)]),(28,[(0,2,3)]),(43,[(0,2,3)]),(27,[(1,0,1),(0,2,3),(1,1,30)]),(42,[(1,0,1),(0,2,3),(1,1,30)]),(0,[(1,2,3),(0,2,3),(1,1,30)]),(1,[(1,2,3)]),(28,[(1,2,3),(0,2,3),(1,1,30)]),(5,[(1,2,3),(0,2,3),(1,1,30)]),(2,[(1,0,1),(1,1,30)]),(42,[(1,2,3),(0,2,3),(1,1,30)]),(43,[(1,2,3),(0,2,3),(1,1,30)]),(0,[(0,2,3),(1,1,30),(1,2,3)]),(28,[(0,2,3),(1,1,30),(1,2,3)]),(2,[(1,1,30),(1,0,1)]),(11,[(0,2,3),(1,2,3),(0,7,31)]),(28,[(0,2,3),(1,1,30)]),(5,[(0,2,3),(1,1,30)]),(43,[(0,2,3),(1,1,30)]),(27,[(1,0,1),(0,2,3),(1,2,3)]),(42,[(1,0,1),(0,2,3),(1,2,3)]),(28,[(0,2,3),(1,2,3)]),(43,[(0,2,3),(1,2,3)]),(42,[(0,2,3),(1,2,3),(1,0,1)]),(11,[(0,2,3),(1,2,3),(3,5,7)]),(13,[(3,5,7)]),(5,[(1,2,3),(0,2,3),(3,30,31)]),(4,[(1,2,3),(0,2,3),(3,30,31)]),(0,[(0,2,3),(1,2,3),(3,30,31)]),(17,[(1,0,1),(0,7,31)]),(0,[(1,2,3),(0,2,3),(3,30,31)]),(11,[(1,2,3),(0,2,3),(3,30,31)]),(28,[(1,2,3),(0,2,3),(3,30,31)]),(27,[(1,2,3),(0,2,3),(3,30,31)]),(42,[(1,2,3),(0,2,3),(3,30,31)]),(0,[(0,2,3),(1,2,3),(3,30,108)]),(27,[(0,2,3),(1,0,1),(3,2,7)]),(42,[(0,2,3),(1,0,1),(3,2,7)]),(11,[(0,2,3),(3,2,7)]),(27,[(0,2,3),(1,0,1),(3,5,7)]),(42,[(0,2,3),(1,0,1)]),(11,[(0,2,3),(3,5,7)]),(27,[(1,0,1),(0,2,3),(2,7,30)]),(42,[(1,0,1),(0,2,3),(2,7,30)]),(11,[(0,2,3),(2,7,30)]),(27,[(1,0,1),(1,2,3)]),(42,[(1,0,1),(1,2,3)]),(3,[(1,0,1)]),(43,[(1,2,3)]),(27,[(1,2,3),(1,0,1),(3,5,7)]),(42,[(1,2,3),(1,0,1)]),(11,[(1,2,3),(3,5,7)]),(3,[(1,0,1),(3,5,7)]),(11,[(1,2,3),(0,7,31)]),(27,[(1,0,1),(1,2,3),(0,7,31)]),(42,[(1,0,1),(1,2,3),(0,7,31)]),(22,[(1,0,1),(0,7,31)]),(0,[(3,3,96)]),(27,[(1,0,1),(3,2,7),(3,3,96)]),(42,[(1,0,1),(3,2,7),(3,3,96)]),(27,[(1,0,1),(2,2,3)]),(42,[(1,0,1),(2,2,3)]),(28,[(2,2,3)]),(43,[(2,2,3)]),(27,[(2,2,3),(1,0,1),(3,5,7)]),(42,[(2,2,3),(1,0,1)]),(11,[(2,2,3),(3,5,7)]),(27,[(1,0,1),(2,2,3),(2,7,38)]),(42,[(1,0,1),(2,2,3),(2,7,38)]),(11,[(2,2,3),(2,7,38)]),(22,[(1,0,1),(2,7,38)]),(42,[(1,0,1),(3,2,7)]),(6,[(1,1,2)]),(27,[(2,0,1),(1,1,2)]),(42,[(2,0,1),(1,1,2)]),(6,[(3,1,2)]),(27,[(2,0,1),(3,1,2)]),(42,[(2,0,1),(3,1,2)]),(11,[(1,2,8)]),(0,[(3,1,2),(1,2,8)]),(27,[(3,1,2),(2,0,1),(1,2,8)]),(42,[(3,1,2),(2,0,1),(1,2,8)]),(35,[(2,0,1)]),(48,[(1,2,8)]),(0,[(1,1,4)]),(6,[(1,1,4)]),(42,[(2,0,1),(1,1,4)]),(39,[(2,0,1)]),(17,[(1,1,4)]),(22,[(1,1,4)]),(0,[(1,1,4),(1,4,5)]),(6,[(1,1,4),(1,4,5)]),(4,[(2,0,1),(1,1,4)]),(19,[(1,4,5)]),(17,[(1,1,4),(1,4,5)]),(17,[(2,0,1),(1,4,5)]),(22,[(1,1,4),(1,4,5)]),(24,[(1,4,5)]),(22,[(2,0,1),(1,4,5)]),(4,[(1,1,4)]),(42,[(1,1,4)]),(27,[(2,0,1),(0,2,3)]),(42,[(2,0,1),(0,2,3)]),(27,[(2,0,1),(0,2,3),(1,2,3)]),(42,[(2,0,1),(0,2,3),(1,2,3)]),(6,[(0,2,3),(1,2,3),(0,1,31)]),(35,[(2,0,1),(0,1,31)]),(17,[(2,0,1),(0,1,31)]),(51,[(2,0,1)]),(11,[(0,2,3),(1,2,3),(3,8,31)]),(17,[(2,0,1),(3,8,31)]),(35,[(2,0,1),(3,8,31)]),(11,[(0,2,3),(1,8,30)]),(0,[(0,2,3),(1,8,30)]),(27,[(2,0,1),(0,2,3),(1,8,30)]),(42,[(2,0,1),(0,2,3),(1,8,30)]),(48,[(0,2,3),(1,8,30)]),(3,[(2,0,1)]),(42,[(2,0,1),(1,2,3)]),(6,[(1,2,3),(0,1,31)]),(0,[(1,2,3),(0,1,31)]),(22,[(2,0,1),(0,1,31)]),(27,[(2,0,1),(1,2,3),(0,1,31)]),(42,[(2,0,1),(1,2,3),(0,1,31)]),(7,[]),(17,[(2,0,1),(3,1,31)]),(22,[(2,0,1),(3,1,31)]),(27,[(2,0,1),(1,2,3),(3,1,31)]),(42,[(2,0,1),(1,2,3),(3,1,31)]),(37,[]),(49,[]),(35,[(2,0,1),(0,1,50)]),(27,[(2,0,1),(0,1,50)]),(6,[(1,4,5),(0,1,50)]),(12,[(1,4,5)]),(57,[(2,0,1)]),(34,[]),(27,[(2,0,1),(1,2,3),(3,8,31)]),(11,[(1,4,5),(3,8,50)]),(35,[(2,0,1),(3,8,50)]),(27,[(2,0,1),(3,8,50)]),(42,[(2,0,1),(3,8,50)]),(11,[(1,2,3),(3,4,5)]),(0,[(1,2,3),(3,4,5)]),(6,[(3,4,5)]),(0,[(3,4,5)]),(11,[(3,4,5)]),(1,[(3,4,5)]),(17,[(2,0,1),(3,4,5)]),(22,[(2,0,1),(3,4,5)]),(17,[(3,4,5)]),(2,[(3,4,5)]),(22,[(3,4,5)]),(3,[(3,4,5)]),(12,[(3,4,5)]),(52,[]),(11,[(1,2,3),(0,8,31)]),(0,[(1,2,3),(0,8,31)]),(17,[(2,0,1),(0,8,31)]),(22,[(2,0,1),(0,8,31)]),(27,[(2,0,1),(1,2,3),(0,8,31)]),(42,[(2,0,1),(1,2,3),(0,8,31)]),(11,[(1,2,3),(3,8,31)]),(0,[(1,2,3),(3,8,31)]),(22,[(2,0,1),(3,8,31)]),(42,[(2,0,1),(1,2,3),(3,8,31)]),(48,[(1,2,3),(3,8,31)]),(27,[(2,0,1),(2,2,3)]),(42,[(2,0,1),(2,2,3)]),(11,[(2,2,3),(1,8,38)]),(0,[(2,2,3),(1,8,38)]),(22,[(2,0,1),(1,8,38)]),(27,[(2,0,1),(2,2,3),(1,8,38)]),(42,[(2,0,1),(2,2,3),(1,8,38)]),(48,[(2,2,3),(1,8,38)]),(42,[(2,0,1),(1,2,4)]),(42,[(2,0,1),(2,2,4)]),(11,[(2,2,4),(1,3,40)]),(0,[(2,2,4),(1,3,40)]),(6,[(2,2,4),(1,3,40)]),(2,[(1,3,40)]),(27,[(2,0,1),(1,3,40)]),(27,[(1,3,40)]),(42,[(2,2,4),(1,3,40)]),(4,[(2,2,4),(1,3,40)]),(4,[(2,0,1),(2,2,4)]),(11,[(1,4,5),(2,2,4),(1,8,40)]),(0,[(1,4,5),(2,2,4),(1,8,40)]),(27,[(2,0,1),(1,8,40)]),(17,[(1,4,5),(2,0,1)]),(4,[(2,0,1),(2,2,4),(1,8,40)]),(39,[(2,0,1),(1,8,40)]),(11,[(2,2,4),(1,8,40)]),(0,[(2,2,4),(1,8,40)]),(42,[(2,0,1),(2,2,4),(1,8,40)]),(11,[(1,2,5)]),(0,[(1,2,5)]),(6,[(1,2,5)]),(27,[(2,0,1),(1,2,5)]),(22,[(1,2,5)]),(53,[]),(54,[(2,0,1)]),(27,[(1,2,5)]),(51,[]),(11,[(2,2,5)]),(0,[(2,2,5)]),(6,[(2,2,5)]),(27,[(2,0,1),(2,2,5)]),(22,[(2,2,5)]),(11,[(2,2,5),(1,3,42)]),(0,[(2,2,5),(1,3,42)]),(48,[(1,3,42)]),(2,[(1,3,42)]),(42,[(2,0,1),(1,3,42)]),(27,[(2,2,5),(1,3,42)]),(42,[(1,3,42)]),(27,[(2,2,5)]),(11,[(2,2,5),(1,8,42)]),(0,[(2,2,5),(1,8,42)]),(42,[(2,0,1),(1,8,42)]),(27,[(2,0,1),(2,2,5),(1,8,42)]),(48,[(1,8,42)]),(54,[(2,0,1),(1,8,42)]),(0,[(1,2,8)]),(27,[(2,0,1),(1,2,8)]),(42,[(2,0,1),(1,2,8)]),(56,[]),(11,[(1,2,8),(1,4,5)]),(0,[(1,2,8),(1,4,5)]),(4,[(2,0,1),(1,2,8)]),(39,[(2,0,1),(1,2,8)]),(5,[(2,0,1),(1,2,8)]),(22,[(2,0,1),(1,2,8)]),(11,[(1,2,8),(3,4,5)]),(0,[(1,2,8),(3,4,5)]),(32,[]),(11,[(2,2,8)]),(0,[(2,2,8)]),(27,[(2,0,1),(2,2,8)]),(42,[(2,0,1),(2,2,8)]),(48,[(2,2,8)]),(11,[(3,2,8)]),(0,[(3,2,8)]),(27,[(2,0,1),(3,2,8)]),(42,[(2,0,1),(3,2,8)]),(48,[(3,2,8)]),(11,[(3,2,8),(1,4,5)]),(0,[(3,2,8),(1,4,5)]),(4,[(2,0,1),(3,2,8)]),(39,[(2,0,1),(3,2,8)]),(11,[(3,2,8),(3,4,5)]),(0,[(3,2,8),(3,4,5)]),(0,[(1,4,5),(0,1,50)]),(39,[(2,0,1),(0,1,50)]),(42,[(2,0,1),(0,1,50)]),(27,[(2,0,1),(3,1,50)]),(35,[(2,0,1),(3,1,50)]),(39,[(2,0,1),(3,1,50)]),(42,[(2,0,1),(3,1,50)]),(27,[(2,0,1),(3,2,50)]),(5,[(1,3,71)]),(27,[(3,2,50),(1,3,71)]),(42,[(2,0,1),(3,2,50)]),(11,[(1,4,5),(1,4,8)]),(0,[(1,4,5),(1,4,8)]),(4,[(2,0,1),(1,4,8)]),(42,[(2,0,1),(1,4,8)]),(11,[(1,4,5),(0,0,73)]),(27,[(0,0,1),(3,6,50),(0,0,73)]),(5,[(0,0,1),(0,0,73)]),(4,[(0,0,1),(0,0,73)]),(28,[(3,6,50)]),(43,[(3,6,50)]),(0,[(1,4,5),(3,8,50)]),(39,[(2,0,1),(3,8,50)]),(42,[(3,2,50)]),(48,[(3,8,50)]),(11,[(1,4,8)]),(0,[(1,4,8)]),(11,[(1,5,8)]),(0,[(1,5,8)]),(27,[(2,0,1),(1,5,8)]),(44,[]),(27,[(3,0,1)]),(42,[(3,0,1)]),(27,[(3,0,1),(0,2,3)]),(42,[(3,0,1),(0,2,3)]),(17,[(3,0,1)]),(27,[(3,0,1),(0,2,3),(1,1,30)]),(42,[(3,0,1),(0,2,3),(1,1,30)]),(2,[(3,0,1),(1,1,30)]),(22,[(3,0,1)]),(17,[(3,0,1),(3,9,59)]),(22,[(3,0,1),(3,9,59)]),(5,[(3,0,1)]),(4,[(3,0,1)]),(27,[(3,0,1),(0,2,3),(1,2,3)]),(42,[(3,0,1),(0,2,3),(1,2,3)]),(2,[(3,0,1)]),(0,[(1,2,3),(0,2,3)]),(28,[(1,2,3),(0,2,3)]),(2,[(3,0,1),(1,9,30)]),(43,[(1,2,3),(0,2,3)]),(27,[(3,0,1),(0,2,3),(1,9,30)]),(42,[(3,0,1),(0,2,3),(1,9,30)]),(27,[(3,0,1),(1,2,3)]),(42,[(3,0,1),(1,2,3)]),(11,[(1,2,3),(0,0,31)]),(27,[(3,0,1),(1,2,3),(0,0,31)]),(42,[(3,0,1),(1,2,3),(0,0,31)]),(17,[(3,0,1),(0,0,31)]),(22,[(3,0,1),(0,0,31)]),(3,[(3,0,1)]),(27,[(3,0,1),(1,2,3),(3,9,31)]),(42,[(3,0,1),(1,2,3),(3,9,31)]),(17,[(3,0,1),(3,9,31)]),(22,[(3,0,1),(3,9,31)]),(27,[(3,0,1),(2,2,3)]),(42,[(3,0,1),(2,2,3)]),(27,[(2,2,3),(3,0,1),(1,2,9)]),(42,[(2,2,3),(3,0,1),(1,2,9)]),(3,[(3,0,1),(1,2,9)]),(22,[(3,0,1),(1,2,9)]),(27,[(3,0,1),(2,2,3),(1,9,38)]),(42,[(3,0,1),(2,2,3),(1,9,38)]),(22,[(3,0,1),(1,9,38)]),(27,[(3,0,1),(1,2,9)]),(42,[(3,0,1),(1,2,9)]),(27,[(0,0,2)]),(42,[(0,0,2)]),(27,[(2,0,2)]),(42,[(2,0,2)]),(11,[(2,0,2)]),(17,[(1,1,3)]),(0,[(1,1,3)]),(3,[(2,0,2)]),(22,[(2,0,2)]),(2,[(1,1,3)]),(27,[(2,0,2),(1,1,3)]),(27,[(1,1,3)]),(5,[(1,1,3)]),(5,[(2,0,2)]),(42,[(1,1,3)]),(4,[(1,1,3)]),(4,[(2,0,2)]),(11,[(0,0,2)]),(0,[(0,1,3)]),(17,[(0,1,3)]),(22,[(0,0,2)]),(27,[(0,0,2),(0,1,3)]),(6,[(0,1,3)]),(42,[(0,0,2),(0,1,3)]),(35,[(0,1,31)]),(48,[(0,0,2)]),(17,[(0,1,31)]),(3,[(1,2,35)]),(27,[(1,2,3),(0,1,31),(1,2,35)]),(42,[(1,2,3),(0,1,31),(1,2,35)]),(51,[(0,1,31)]),(35,[(0,1,3)]),(27,[(0,1,3)]),(5,[(0,1,3)]),(5,[(0,0,2)]),(42,[(0,1,3)]),(4,[(0,1,3)]),(4,[(0,0,2)]),(0,[(0,1,3),(1,10,22)]),(27,[(0,0,2),(0,1,3),(1,10,22)]),(42,[(0,0,2),(0,1,3),(1,10,22)]),(2,[(0,1,3)]),(6,[(1,1,3)]),(3,[(0,0,2)]),(27,[(0,0,2),(1,1,3)]),(42,[(0,0,2),(1,1,3)]),(35,[(1,1,3)]),(0,[(1,1,3),(1,2,6)]),(28,[(1,1,3),(1,2,6)]),(43,[(1,1,3),(1,2,6)]),(51,[(1,1,3)]),(11,[(0,0,2),(3,2,23)]),(0,[(1,1,3),(3,2,23)]),(6,[(1,1,3),(3,2,23)]),(22,[(0,0,2),(3,2,23)]),(27,[(0,0,2),(1,1,3),(3,2,23)]),(42,[(0,0,2),(1,1,3),(3,2,23)]),(48,[(0,0,2),(3,2,23)]),(11,[(0,0,2),(3,10,23)]),(0,[(1,1,3),(3,10,23)]),(22,[(0,0,2),(3,10,23)]),(27,[(0,0,2),(1,1,3),(3,10,23)]),(42,[(0,0,2),(1,1,3),(3,10,23)]),(48,[(0,0,2),(3,10,23)]),(0,[(2,1,3)]),(17,[(2,1,3)]),(27,[(0,0,2),(2,1,3)]),(6,[(2,1,3)]),(42,[(0,0,2),(2,1,3)]),(0,[(2,1,3),(1,2,6)]),(28,[(2,1,3),(1,2,6)]),(35,[(2,1,3)]),(43,[(2,1,3),(1,2,6)]),(48,[(0,0,62)]),(27,[(2,1,3)]),(5,[(2,1,3)]),(42,[(2,1,3)]),(4,[(2,1,3)]),(0,[(2,1,3),(1,10,24)]),(22,[(0,0,2),(1,10,24)]),(27,[(0,0,2),(2,1,3),(1,10,24)]),(42,[(0,0,2),(2,1,3),(1,10,24)]),(0,[(3,1,3)]),(6,[(3,1,3)]),(17,[(3,1,3)]),(27,[(0,0,2),(3,1,3)]),(42,[(0,0,2),(3,1,3)]),(35,[(3,1,3)]),(0,[(3,1,3),(1,2,3)]),(22,[(0,0,31)]),(28,[(3,1,3),(1,2,3)]),(43,[(3,1,3),(1,2,3)]),(51,[(3,1,3)]),(39,[(0,0,31)]),(54,[(0,0,31)]),(27,[(3,1,3)]),(5,[(3,1,3)]),(42,[(3,1,3)]),(4,[(3,1,3)]),(11,[(0,0,2),(1,10,25)]),(0,[(3,1,3),(1,10,25)]),(27,[(0,0,2),(3,1,3),(1,10,25)]),(42,[(0,0,2),(3,1,3),(1,10,25)]),(48,[(0,0,2),(1,10,25)]),(6,[(3,1,159)]),(0,[(1,2,3),(3,1,159)]),(17,[(3,1,159)]),(22,[(0,0,31),(3,1,159)]),(28,[(1,2,3),(3,1,159)]),(35,[(3,1,159)]),(43,[(1,2,3),(3,1,159)]),(51,[(3,1,159)]),(27,[(1,0,2)]),(42,[(1,0,2)]),(27,[(1,0,2),(0,1,3)]),(42,[(1,0,2),(0,1,3)]),(11,[(1,0,2)]),(22,[(1,0,2)]),(17,[(0,1,3),(2,0,1)]),(22,[(2,0,1),(1,2,8),(3,1,43)]),(28,[(0,1,3)]),(43,[(0,1,3)]),(27,[(0,1,3),(1,0,2),(3,3,11)]),(42,[(0,1,3),(1,0,2),(3,3,11)]),(11,[(1,0,2),(3,3,11)]),(17,[(0,1,3),(3,3,11)]),(5,[(1,0,2)]),(4,[(1,0,2)]),(27,[(1,0,2),(0,1,3),(2,11,22)]),(42,[(1,0,2),(0,1,3),(2,11,22)]),(17,[(0,1,3),(2,11,22)]),(27,[(1,0,2),(1,1,3)]),(42,[(1,0,2),(1,1,3)]),(28,[(1,1,3)]),(43,[(1,1,3)]),(3,[(1,0,2)]),(17,[(1,1,3),(0,11,23)]),(27,[(1,0,2),(1,1,3),(0,11,23)]),(42,[(1,0,2),(1,1,3),(0,11,23)]),(11,[(1,0,2),(0,11,23)]),(22,[(1,0,2),(0,11,23)]),(0,[(3,3,123)]),(27,[(1,0,2),(2,1,3)]),(42,[(1,0,2),(2,1,3)]),(2,[(2,1,3)]),(28,[(2,1,3)]),(27,[(1,0,2),(2,1,3),(2,11,24)]),(42,[(1,0,2),(2,1,3),(2,11,24)]),(22,[(1,0,2),(2,11,24)]),(17,[(2,1,3),(2,11,24)]),(43,[(2,1,3)]),(27,[(1,0,2),(3,1,3)]),(42,[(1,0,2),(3,1,3)]),(2,[(3,1,3)]),(28,[(3,1,3)]),(43,[(3,1,3)]),(17,[(3,1,3),(2,0,1)]),(27,[(1,0,2),(3,1,3),(2,11,25)]),(42,[(1,0,2),(3,1,3),(2,11,25)]),(11,[(1,0,2),(2,11,25)]),(17,[(3,1,3),(2,11,25)]),(23,[]),(27,[(1,0,2),(3,3,11)]),(42,[(1,0,2),(3,3,11)]),(17,[(3,3,11)]),(0,[(1,1,180)]),(27,[(1,0,2),(3,3,11),(1,1,180)]),(42,[(1,0,2),(3,3,11),(1,1,180)]),(2,[(1,1,180)]),(17,[(3,3,11),(1,1,180)]),(28,[(1,1,180)]),(43,[(1,1,180)]),(22,[(1,0,2),(1,1,180)]),(27,[(2,0,2),(0,1,3)]),(42,[(2,0,2),(0,1,3)]),(39,[(2,0,2)]),(48,[(2,0,2)]),(0,[(0,1,3),(1,12,22)]),(17,[(0,1,3),(1,12,22)]),(27,[(2,0,2),(0,1,3),(1,12,22)]),(42,[(2,0,2),(0,1,3),(1,12,22)]),(42,[(2,0,2),(1,1,3)]),(8,[]),(11,[(2,0,2),(0,2,3)]),(22,[(2,0,2),(0,2,59)]),(48,[(2,0,2),(0,2,3)]),(2,[(1,1,30)]),(11,[(2,0,2),(3,2,23)]),(22,[(2,0,2),(3,2,23)]),(27,[(2,0,2),(1,1,3),(3,2,23)]),(42,[(2,0,2),(1,1,3),(3,2,23)]),(17,[(1,1,3),(1,4,5)]),(0,[(1,1,3),(1,4,5)]),(11,[(2,0,2),(1,4,5)]),(22,[(2,0,2),(1,4,5)]),(2,[(1,1,3),(1,4,5)]),(18,[(1,4,5)]),(36,[]),(17,[(1,4,5),(3,12,50)]),(27,[(2,0,2),(3,12,50)]),(42,[(2,0,2),(3,12,50)]),(17,[(1,1,3),(3,4,5)]),(0,[(1,1,3),(3,4,5)]),(11,[(2,0,2),(3,4,5)]),(22,[(2,0,2),(3,4,5)]),(2,[(1,1,3),(3,4,5)]),(18,[(3,4,5)]),(17,[(1,1,3),(0,12,23)]),(0,[(1,1,3),(0,12,23)]),(11,[(2,0,2),(0,12,23)]),(22,[(2,0,2),(0,12,23)]),(27,[(2,0,2),(1,1,3),(0,12,23)]),(42,[(2,0,2),(1,1,3),(0,12,23)]),(11,[(2,0,2),(3,12,23)]),(0,[(1,1,3),(3,12,23)]),(17,[(1,1,3),(3,12,23)]),(22,[(2,0,2),(3,12,23)]),(27,[(2,0,2),(1,1,3),(3,12,23)]),(42,[(2,0,2),(1,1,3),(3,12,23)]),(48,[(2,0,2),(3,12,23)]),(27,[(2,0,2),(2,1,3)]),(42,[(2,0,2),(2,1,3)]),(17,[(2,1,3),(1,4,5)]),(0,[(2,1,3),(1,4,5)]),(0,[(2,1,3),(1,12,24)]),(17,[(2,1,3),(1,12,24)]),(22,[(2,0,2),(1,12,24)]),(27,[(2,0,2),(2,1,3),(1,12,24)]),(42,[(2,0,2),(2,1,3),(1,12,24)]),(27,[(2,0,2),(3,1,3)]),(42,[(2,0,2),(3,1,3)]),(54,[(2,0,2)]),(11,[(2,0,2),(1,12,25)]),(0,[(3,1,3),(1,12,25)]),(17,[(3,1,3),(1,12,25)]),(27,[(2,0,2),(3,1,3),(1,12,25)]),(42,[(2,0,2),(3,1,3),(1,12,25)]),(48,[(2,0,2),(1,12,25)]),(42,[(2,0,2),(1,1,4)]),(2,[(1,1,4)]),(3,[(1,1,4)]),(0,[(1,3,12)]),(5,[(2,0,2),(1,3,12)]),(27,[(2,0,2),(1,3,12)]),(11,[(2,0,2),(1,3,12)]),(17,[(1,3,12)]),(3,[(1,1,4),(1,4,5)]),(0,[(1,4,5),(1,3,12)]),(2,[(1,1,4),(1,4,5)]),(17,[(1,4,5),(1,3,12)]),(22,[(1,4,5),(2,0,2)]),(42,[(2,0,2),(1,3,12)]),(33,[]),(4,[(2,0,2),(1,3,12)]),(17,[(1,1,4),(3,3,26)]),(0,[(1,1,4),(3,3,26)]),(6,[(1,1,4),(3,3,26)]),(11,[(3,3,26)]),(27,[(2,0,2),(3,3,26)]),(27,[(3,3,26)]),(42,[(1,1,4),(3,3,26)]),(4,[(1,1,4),(3,3,26)]),(4,[(2,0,2),(1,1,4)]),(11,[(1,4,5),(2,0,2),(3,12,26)]),(0,[(1,4,5),(1,1,4),(3,12,26)]),(6,[(1,4,5),(1,1,4)]),(17,[(1,4,5),(1,1,4),(3,12,26)]),(27,[(2,0,2),(3,12,26)]),(4,[(2,0,2),(1,1,4),(3,12,26)]),(2,[(1,4,5),(1,1,4)]),(39,[(2,0,2),(3,12,26)]),(45,[]),(11,[(2,0,2),(3,12,26)]),(0,[(1,1,4),(3,12,26)]),(17,[(1,1,4),(3,12,26)]),(42,[(2,0,2),(1,1,4),(3,12,26)]),(0,[(2,1,4)]),(17,[(2,1,4)]),(6,[(2,1,4)]),(42,[(2,0,2),(2,1,4)]),(2,[(2,1,4)]),(22,[(2,1,4)]),(17,[(2,1,4),(1,3,27)]),(0,[(2,1,4),(1,3,27)]),(2,[(2,1,4),(1,3,27)]),(27,[(2,0,2),(1,3,27)]),(27,[(1,3,27)]),(42,[(2,1,4),(1,3,27)]),(4,[(2,1,4),(1,3,27)]),(42,[(2,1,4)]),(4,[(2,1,4)]),(0,[(2,1,4),(1,12,27)]),(17,[(2,1,4),(1,12,27)]),(27,[(2,0,2),(1,12,27)]),(42,[(2,0,2),(2,1,4),(1,12,27)]),(39,[(2,0,2),(1,12,27)]),(0,[(1,1,5)]),(6,[(1,1,5)]),(17,[(1,1,5)]),(27,[(2,0,2),(1,1,5)]),(2,[(1,1,5)]),(22,[(1,1,5)]),(50,[]),(27,[(1,1,5)]),(0,[(2,1,5)]),(17,[(2,1,5)]),(6,[(2,1,5)]),(27,[(2,0,2),(2,1,5)]),(2,[(2,1,5)]),(22,[(2,1,5)]),(17,[(2,1,5),(1,3,29)]),(0,[(2,1,5),(1,3,29)]),(2,[(2,1,5),(1,3,29)]),(42,[(2,0,2),(1,3,29)]),(27,[(2,1,5),(1,3,29)]),(42,[(1,3,29)]),(27,[(2,1,5)]),(0,[(2,1,5),(1,12,29)]),(17,[(2,1,5),(1,12,29)]),(42,[(2,0,2),(1,12,29)]),(27,[(2,0,2),(2,1,5),(1,12,29)]),(54,[(2,0,2),(1,12,29)]),(48,[(2,0,21)]),(40,[]),(55,[]),(11,[(1,4,5),(2,0,21)]),(0,[(1,4,5),(3,1,2)]),(17,[(1,4,5),(1,1,105)]),(11,[(3,4,5),(2,0,21)]),(0,[(3,4,5),(3,1,2)]),(17,[(3,4,5),(1,1,105)]),(13,[(3,4,5)]),(0,[(0,1,157)]),(28,[(0,1,157)]),(43,[(0,1,157)]),(39,[(2,0,2),(3,12,23)]),(6,[(1,3,4)]),(0,[(1,3,4)]),(17,[(1,3,4)]),(42,[(2,0,2),(1,3,4)]),(2,[(1,3,4)]),(11,[(1,3,4)]),(42,[(1,3,4)]),(4,[(1,3,4)]),(39,[]),(6,[(2,3,4)]),(0,[(2,3,4)]),(17,[(2,3,4)]),(42,[(2,0,2),(2,3,4)]),(2,[(2,3,4)]),(11,[(2,3,4)]),(17,[(2,3,4),(1,1,47)]),(0,[(2,3,4),(1,1,47)]),(27,[(2,0,2),(1,1,47)]),(3,[(1,1,47)]),(17,[(1,4,5),(2,3,4),(1,1,47)]),(0,[(1,4,5),(2,3,4),(1,1,47)]),(11,[(1,4,5),(2,3,4)]),(3,[(1,4,5),(1,1,47)]),(4,[(2,3,4),(1,1,47)]),(27,[(1,1,47)]),(42,[(2,3,4),(1,1,47)]),(6,[(2,3,4),(1,4,5)]),(0,[(2,3,4),(1,4,5)]),(17,[(2,3,4),(1,4,5)]),(4,[(2,0,2),(2,3,4)]),(2,[(2,3,4),(1,4,5)]),(11,[(2,3,4),(1,4,5)]),(6,[(1,4,5),(2,3,4)]),(0,[(1,4,5),(2,3,4),(1,12,47)]),(17,[(1,4,5),(2,3,4),(1,12,47)]),(27,[(2,0,2),(1,12,47)]),(4,[(2,0,2),(2,3,4),(1,12,47)]),(2,[(1,4,5),(2,3,4)]),(4,[(2,3,4)]),(42,[(2,3,4)]),(0,[(2,3,4),(1,12,47)]),(17,[(2,3,4),(1,12,47)]),(42,[(2,0,2),(2,3,4),(1,12,47)]),(6,[(1,3,5)]),(0,[(1,3,5)]),(17,[(1,3,5)]),(27,[(2,0,2),(1,3,5)]),(2,[(1,3,5)]),(11,[(1,3,5)]),(27,[(1,3,5)]),(54,[]),(6,[(2,3,5)]),(0,[(2,3,5)]),(17,[(2,3,5)]),(27,[(2,0,2),(2,3,5)]),(2,[(2,3,5)]),(11,[(2,3,5)]),(17,[(2,3,5),(1,1,49)]),(0,[(2,3,5),(1,1,49)]),(2,[(2,3,5),(1,1,49)]),(42,[(2,0,2),(1,1,49)]),(3,[(1,1,49)]),(27,[(2,3,5),(1,1,49)]),(42,[(1,1,49)]),(27,[(2,3,5)]),(0,[(2,3,5),(1,12,49)]),(17,[(2,3,5),(1,12,49)]),(42,[(2,0,2),(1,12,49)]),(27,[(2,0,2),(2,3,5),(1,12,49)]),(48,[(2,0,2),(1,12,49)]),(22,[(2,0,2),(3,1,191)]),(39,[(2,0,2),(3,1,191)]),(27,[(3,1,50)]),(0,[(3,4,5),(1,3,12)]),(17,[(3,4,5),(1,3,12)]),(22,[(3,4,5),(2,0,2)]),(0,[(2,3,12)]),(17,[(2,3,12)]),(27,[(2,0,2),(2,3,12)]),(42,[(2,0,2),(2,3,12)]),(17,[(2,0,31)]),(22,[(2,0,31)]),(27,[(1,2,3),(2,0,31)]),(42,[(1,2,3),(2,0,31)]),(11,[(3,2,7),(3,3,96)]),(0,[(3,3,96),(1,1,107)]),(28,[(3,3,96),(1,1,107)]),(48,[(3,2,7),(3,3,96)]),(43,[(3,3,96),(1,1,107)]),(17,[(2,0,31),(1,4,5)]),(22,[(2,0,31),(1,4,5)]),(4,[(1,2,3),(2,0,31)]),(17,[(2,0,31),(3,4,5)]),(22,[(2,0,31),(3,4,5)]),(17,[(1,4,5),(0,1,50)]),(27,[(2,0,2),(0,1,50)]),(22,[(1,4,5),(0,1,50)]),(27,[(0,1,50)]),(42,[(2,0,2),(0,1,50)]),(17,[(1,4,5),(3,1,50)]),(27,[(2,0,2),(3,1,50)]),(22,[(1,4,5),(3,1,50)]),(42,[(2,0,2),(3,1,50)]),(27,[(2,0,2),(3,2,50)]),(39,[(2,0,2),(3,2,50)]),(42,[(2,0,2),(3,2,50)]),(17,[(1,4,5),(3,3,50)]),(0,[(1,4,5),(3,3,50)]),(6,[(1,4,5),(3,3,50)]),(27,[(2,0,2),(3,3,50)]),(11,[(1,4,5),(3,3,50)]),(27,[(3,3,50)]),(42,[(2,0,2),(3,3,50)]),(26,[]),(0,[(1,4,5),(1,4,12)]),(17,[(1,4,5),(1,4,12)]),(4,[(2,0,2),(1,4,12)]),(42,[(2,0,2),(1,4,12)]),(17,[(1,4,5),(0,0,71)]),(4,[(0,0,71)]),(27,[(3,2,50),(0,0,71)]),(39,[(3,2,50),(0,0,71)]),(5,[(0,0,71)]),(42,[(3,2,50),(0,0,71)]),(0,[(1,4,5),(3,12,50)]),(39,[(2,0,2),(3,12,50)]),(42,[(3,1,50)]),(42,[(3,3,50)]),(48,[(2,0,2),(3,12,50)]),(0,[(1,4,12)]),(17,[(1,4,12)]),(0,[(1,5,12)]),(17,[(1,5,12)]),(27,[(2,0,2),(1,5,12)]),(27,[(3,0,2)]),(42,[(3,0,2)]),(27,[(3,0,2),(0,1,3)]),(42,[(3,0,2),(0,1,3)]),(11,[(3,0,2)]),(22,[(3,0,2)]),(0,[(1,2,3),(0,1,31),(1,2,35)]),(28,[(1,2,3),(0,1,31),(1,2,35)]),(43,[(1,2,3),(0,1,31),(1,2,35)]),(5,[(3,0,2)]),(4,[(3,0,2)]),(27,[(3,0,2),(0,1,3),(1,13,22)]),(42,[(3,0,2),(0,1,3),(1,13,22)]),(27,[(3,0,2),(1,1,3)]),(42,[(3,0,2),(1,1,3)]),(11,[(3,0,2),(0,0,23)]),(17,[(1,1,3),(0,0,23)]),(22,[(3,0,2),(0,0,23)]),(27,[(3,0,2),(1,1,3),(0,0,23)]),(42,[(3,0,2),(1,1,3),(0,0,23)]),(3,[(3,0,2)]),(27,[(3,0,2),(1,1,3),(3,13,23)]),(42,[(3,0,2),(1,1,3),(3,13,23)]),(11,[(3,0,2),(3,13,23)]),(22,[(3,0,2),(3,13,23)]),(27,[(3,0,2),(2,1,3)]),(42,[(3,0,2),(2,1,3)]),(27,[(3,0,2),(2,1,3),(1,13,24)]),(42,[(3,0,2),(2,1,3),(1,13,24)]),(22,[(3,0,2),(1,13,24)]),(27,[(3,0,2),(3,1,3)]),(42,[(3,0,2),(3,1,3)]),(27,[(3,1,3),(3,0,2),(1,3,13)]),(42,[(3,1,3),(3,0,2),(1,3,13)]),(11,[(3,0,2),(1,3,13)]),(27,[(3,0,2),(1,3,13)]),(27,[(3,0,2),(3,1,3),(1,13,25)]),(42,[(3,0,2),(3,1,3),(1,13,25)]),(11,[(3,0,2),(1,13,25)]),(11,[(3,8,19)]),(42,[(3,0,2),(1,3,13)]),(17,[(3,1,138)]),(35,[(3,1,138)]),(51,[(3,1,138)]),(42,[(1,0,4)]),(42,[(1,0,4),(1,1,2)]),(11,[(1,0,4)]),(17,[(1,0,4)]),(39,[(1,1,2)]),(27,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(1,2,3)]),(29,[(1,2,3)]),(2,[(1,0,4)]),(3,[(1,1,2)]),(22,[(1,0,4)]),(5,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(1,2,3),(1,4,5)]),(1,[(1,2,3),(1,4,5)]),(17,[(1,0,4),(1,4,5)]),(11,[(1,0,4),(1,4,5)]),(2,[(1,0,4),(1,4,5)]),(22,[(1,1,2),(1,4,5)]),(22,[(1,0,4),(1,4,5)]),(5,[(1,2,3),(1,1,2)]),(0,[(1,2,3),(1,4,5),(1,1,2)]),(39,[(1,1,2),(0,14,19)]),(11,[(1,4,5),(1,0,4),(0,14,19)]),(2,[(1,4,5),(1,0,4)]),(17,[(1,4,5),(1,0,4),(0,14,19)]),(23,[(1,4,5)]),(11,[(1,0,4),(1,4,5),(0,14,19)]),(42,[(1,1,2),(1,2,3)]),(4,[(1,1,2),(1,2,3)]),(27,[(1,2,3),(1,1,2),(0,14,19)]),(0,[(1,2,3),(1,1,2)]),(11,[(1,0,4),(0,14,19)]),(17,[(1,0,4),(0,14,19)]),(6,[(3,3,14)]),(11,[(1,0,4),(3,3,14)]),(17,[(1,0,4),(3,3,14)]),(2,[(1,0,4),(3,3,14)]),(27,[(1,1,2),(3,3,14)]),(42,[(1,1,2),(1,0,4),(3,3,14)]),(27,[(3,3,14)]),(42,[(1,0,4),(3,3,14)]),(4,[(1,0,4),(3,3,14)]),(27,[(1,2,3),(1,1,31)]),(0,[(1,2,3),(1,1,31)]),(17,[(1,1,31)]),(22,[(1,1,31)]),(3,[(1,0,4)]),(0,[(1,2,3),(1,1,31),(1,4,5)]),(5,[(1,2,3),(1,1,31)]),(17,[(1,1,31),(1,4,5)]),(22,[(1,1,31),(1,4,5)]),(3,[(1,0,4),(1,4,5)]),(0,[(1,4,5),(1,2,3),(1,1,31)]),(27,[(1,2,3),(1,1,31),(0,14,36)]),(42,[(1,2,3),(1,1,31)]),(4,[(1,0,4)]),(4,[(1,2,3),(1,1,31)]),(0,[(1,1,2),(3,3,19)]),(27,[(1,1,2),(3,3,19)]),(11,[(3,3,19)]),(17,[(3,3,19)]),(0,[(1,4,5),(1,1,2),(3,3,19)]),(5,[(1,1,2),(3,3,19)]),(17,[(1,4,5),(3,3,19)]),(22,[(1,4,5),(1,1,2)]),(42,[(1,1,2),(3,3,19)]),(4,[(1,1,2),(3,3,19)]),(0,[(1,1,2),(1,4,5)]),(4,[(1,0,4),(1,1,2)]),(0,[(1,4,5),(1,1,2)]),(27,[(1,1,2),(0,14,19)]),(4,[(1,0,4),(1,1,2),(0,14,19)]),(35,[(0,14,19)]),(42,[(1,0,4),(1,1,2),(0,14,19)]),(27,[(1,1,2),(0,14,19),(2,14,217)]),(0,[(2,1,2)]),(27,[(2,1,2)]),(42,[(1,0,4),(2,1,2)]),(5,[(2,1,2)]),(22,[(2,1,2)]),(27,[(1,1,3),(3,2,23),(1,3,165)]),(22,[(3,2,23)]),(17,[(1,4,5),(1,1,3)]),(22,[(1,4,5),(3,2,23)]),(42,[(1,1,3),(3,2,23),(1,3,165)]),(48,[(1,0,4)]),(0,[(2,1,2),(1,4,5)]),(4,[(1,0,4),(2,1,2)]),(22,[(2,1,2),(1,4,5)]),(0,[(1,4,5),(2,1,2)]),(27,[(2,1,2),(2,14,20)]),(11,[(1,4,5),(1,0,4)]),(4,[(1,0,4),(2,1,2),(2,14,20)]),(17,[(1,4,5),(1,0,4),(2,14,20)]),(39,[(2,1,2),(2,14,20)]),(42,[(2,1,2)]),(4,[(2,1,2)]),(42,[(1,0,4),(2,1,2),(2,14,20)]),(17,[(1,0,4),(2,14,20)]),(6,[(3,1,52)]),(27,[(1,2,3),(2,0,1)]),(35,[(0,1,31),(2,0,1)]),(6,[(1,4,5),(3,1,52)]),(4,[(2,0,1),(1,4,8),(3,1,52)]),(35,[(2,0,1),(2,31,151)]),(42,[(2,0,1),(1,4,8),(3,1,52)]),(42,[(1,0,4),(1,2,3)]),(35,[(0,1,31),(2,0,35)]),(0,[(1,4,5),(1,2,3),(0,1,31)]),(22,[(0,1,31)]),(17,[(0,1,31),(1,4,5)]),(22,[(0,1,31),(1,4,5)]),(0,[(1,4,5),(1,2,3)]),(3,[(1,4,5),(1,0,4)]),(35,[(0,1,31),(0,14,31)]),(22,[(1,4,5),(1,0,4),(0,14,31)]),(0,[(1,2,3),(0,1,31),(1,4,5)]),(17,[(1,4,5),(1,0,4),(0,14,31)]),(35,[(0,1,31),(2,14,35)]),(22,[(1,0,4),(0,14,31)]),(17,[(1,0,4),(0,14,31)]),(27,[(1,2,3),(0,14,31)]),(27,[(1,2,3),(3,1,31)]),(17,[(3,1,31)]),(22,[(3,1,31)]),(5,[(1,2,3),(3,1,31)]),(17,[(3,1,31),(1,4,5)]),(22,[(3,1,31),(1,4,5)]),(42,[(1,2,3),(3,1,31)]),(4,[(1,2,3),(3,1,31)]),(35,[(3,1,31)]),(4,[(1,0,4),(1,2,3)]),(4,[(1,0,4),(1,2,3),(0,14,31)]),(42,[(1,0,4),(1,2,3),(0,14,31)]),(35,[(0,14,31)]),(39,[(0,14,31)]),(27,[(1,2,3),(2,14,31)]),(42,[(1,0,4),(1,2,3),(2,14,31)]),(0,[(1,1,2),(1,1,223)]),(28,[(1,1,2),(1,1,223)]),(5,[(1,1,2),(1,1,223)]),(43,[(1,1,2),(1,1,223)]),(42,[(2,0,4)]),(11,[(2,0,4)]),(17,[(2,0,4)]),(2,[(2,0,4)]),(42,[(2,0,4),(1,1,2)]),(28,[(1,1,2),(1,2,3)]),(22,[(2,0,4)]),(28,[(1,2,3),(1,1,31)]),(3,[(2,0,4)]),(4,[(2,0,4)]),(6,[(1,1,2),(3,3,19)]),(28,[(1,1,2),(3,3,19)]),(6,[(2,1,2)]),(42,[(2,0,4),(2,1,2)]),(28,[(2,1,2)]),(42,[(2,0,4),(1,2,3)]),(27,[(1,2,3),(0,1,31)]),(5,[(1,2,3),(0,1,31)]),(28,[(1,2,3),(0,1,31)]),(27,[(1,0,5)]),(27,[(1,0,5),(1,1,2)]),(11,[(1,0,5)]),(17,[(1,0,5)]),(2,[(1,0,5)]),(22,[(1,0,5)]),(6,[(3,3,16)]),(11,[(1,0,5),(3,3,16)]),(17,[(1,0,5),(3,3,16)]),(27,[(1,1,2),(1,0,5),(3,3,16)]),(42,[(1,1,2),(3,3,16)]),(54,[(1,1,2)]),(27,[(1,0,5),(3,3,16)]),(42,[(3,3,16)]),(3,[(1,0,5)]),(47,[]),(48,[(3,3,19)]),(27,[(1,0,5),(1,1,2),(0,16,19)]),(42,[(1,1,2),(0,16,19)]),(11,[(1,0,5),(0,16,19)]),(17,[(1,0,5),(0,16,19)]),(48,[(0,16,19)]),(54,[(1,1,2),(0,16,19)]),(51,[(0,16,19)]),(6,[(3,1,54)]),(42,[(1,2,3),(2,0,1)]),(27,[(2,0,1),(1,5,8),(3,1,54)]),(27,[(1,0,5),(1,2,3)]),(27,[(1,0,5),(1,2,3),(0,16,31)]),(42,[(1,2,3),(0,16,31)]),(17,[(1,0,5),(0,16,31)]),(22,[(1,0,5),(0,16,31)]),(48,[(1,2,3),(0,16,31)]),(51,[(0,16,31)]),(54,[(0,16,31)]),(0,[(1,1,209)]),(42,[(2,0,2),(1,1,209)]),(17,[(1,5,12),(1,1,209)]),(5,[(1,1,209)]),(54,[(2,0,2),(1,1,209)]),(4,[(1,1,209)]),(27,[(2,0,5)]),(11,[(2,0,5)]),(17,[(2,0,5)]),(2,[(2,0,5)]),(27,[(2,0,5),(1,1,2)]),(43,[(1,1,2),(1,2,3)]),(22,[(2,0,5)]),(43,[(1,2,3),(1,1,31)]),(3,[(2,0,5)]),(43,[(1,1,2),(3,3,19)]),(27,[(2,0,5),(1,2,3)]),(43,[(1,2,3),(3,1,31)]),(27,[(0,1,2)]),(42,[(0,1,2)]),(28,[(2,2,8)]),(43,[(2,2,8)]),(17,[(0,0,138)]),(35,[(0,0,138)]),(51,[(0,0,138)]),(2,[(1,3,35)]),(22,[(1,1,2),(0,1,31)]),(22,[(1,1,2),(0,31,59)]),(11,[(0,0,23)]),(27,[(1,2,3),(0,1,31),(1,3,35)]),(42,[(1,2,3),(0,1,31),(1,3,35)]),(11,[(3,0,133)]),(0,[(1,2,3),(0,1,31),(1,3,35)]),(17,[(3,0,133)]),(28,[(1,2,3),(0,1,31),(1,3,35)]),(43,[(1,2,3),(0,1,31),(1,3,35)]),(35,[(3,0,133)]),(27,[(0,1,2),(2,3,18)]),(42,[(0,1,2),(2,3,18)]),(27,[(0,0,1),(1,2,6),(0,0,62)]),(42,[(0,0,1),(1,2,6),(0,0,62)]),(22,[(0,0,1),(1,2,6),(0,0,62)]),(17,[(3,1,3),(0,0,1)]),(11,[(1,4,5),(0,0,62)]),(11,[(3,4,5),(0,0,62)]),(0,[(3,4,5),(1,2,6)]),(17,[(3,4,5),(0,0,1)]),(1,[(2,2,3)]),(0,[(1,1,2),(2,2,3)]),(28,[(2,2,3),(1,2,6)]),(27,[(1,1,2),(2,2,3)]),(5,[(1,1,2),(2,2,3)]),(42,[(1,1,2),(2,2,3)]),(4,[(1,1,2),(2,2,3)]),(11,[(0,2,3),(0,0,62)]),(17,[(0,3,59),(0,0,1)]),(17,[(0,3,59)]),(2,[(1,3,85)]),(11,[(0,2,3),(0,0,62),(1,3,85)]),(17,[(0,3,59),(0,0,1),(1,3,85)]),(3,[(1,1,30)]),(27,[(0,2,3),(1,1,30),(0,3,59)]),(42,[(0,2,3),(1,1,30),(0,3,59)]),(0,[(1,2,6),(1,3,85)]),(11,[(0,0,62),(1,3,85)]),(17,[(0,0,1),(1,3,85)]),(28,[(1,2,6),(1,3,85)]),(43,[(1,2,6),(1,3,85)]),(2,[(1,4,5),(1,4,85)]),(0,[(1,4,5),(1,2,6),(1,4,85)]),(27,[(1,1,2),(0,19,50)]),(28,[(1,2,6),(0,50,85)]),(28,[(1,2,6),(2,50,85)]),(42,[(1,1,2),(0,19,50)]),(43,[(1,2,6),(2,50,85)]),(24,[(3,4,5)]),(0,[(1,1,2),(3,4,5)]),(22,[(1,1,2),(3,4,5)]),(2,[(1,4,85)]),(0,[(1,2,6),(1,4,85)]),(2,[(1,5,85)]),(0,[(1,2,6),(1,5,85)]),(27,[(1,1,2),(3,0,19)]),(42,[(1,1,2),(3,0,19)]),(17,[(3,0,19)]),(11,[(3,0,19)]),(22,[(1,1,2),(3,0,19)]),(5,[(1,1,2),(3,0,19)]),(4,[(1,1,2),(3,0,19)]),(28,[(1,1,2),(2,2,3)]),(35,[(3,0,19)]),(51,[(3,0,19)]),(2,[(1,3,101)]),(11,[(3,0,19),(1,3,101)]),(17,[(3,0,19),(1,3,101)]),(27,[(1,1,2),(3,0,19),(1,3,101)]),(42,[(1,1,2),(3,0,19),(1,3,101)]),(0,[(1,1,2),(3,4,19)]),(17,[(3,4,19)]),(11,[(3,4,19)]),(22,[(1,1,2),(3,4,19)]),(42,[(1,1,2),(3,4,19)]),(4,[(1,1,2),(3,4,19)]),(0,[(1,1,2),(3,5,19)]),(17,[(3,5,19)]),(11,[(3,5,19)]),(22,[(1,1,2),(3,5,19)]),(27,[(1,1,2),(3,5,19)]),(27,[(1,1,2),(1,1,3)]),(42,[(1,1,2),(1,1,3)]),(27,[(1,1,2),(1,1,3),(1,2,3)]),(42,[(1,1,2),(1,1,3),(1,2,3)]),(27,[(1,1,2),(3,1,3)]),(42,[(1,1,2),(3,1,3)]),(11,[(2,0,25)]),(17,[(3,1,3),(2,0,25)]),(3,[(2,0,25)]),(27,[(3,1,3),(2,0,25)]),(5,[(3,1,3),(2,0,25)]),(42,[(3,1,3),(2,0,25)]),(4,[(3,1,3),(2,0,25)]),(27,[(1,1,2),(3,1,3),(1,2,3)]),(42,[(1,1,2),(3,1,3),(1,2,3)]),(17,[(3,1,3),(3,3,19)]),(27,[(3,1,3),(1,1,2),(3,3,19)]),(42,[(3,1,3),(1,1,2),(3,3,19)]),(42,[(1,1,2),(1,1,4)]),(0,[(1,1,2),(1,1,4)]),(11,[(0,0,26)]),(27,[(1,1,2),(0,0,26)]),(17,[(1,1,4),(0,0,26)]),(35,[(0,0,26)]),(22,[(1,1,4),(0,0,26)]),(27,[(0,0,26)]),(42,[(1,1,4),(0,0,26)]),(4,[(1,1,4),(0,0,26)]),(4,[(1,1,2),(1,1,4)]),(11,[(1,4,5),(0,19,50)]),(0,[(1,4,5),(1,1,2),(0,19,50)]),(4,[(1,1,4),(1,1,2)]),(17,[(1,1,4),(1,4,5),(0,19,50)]),(17,[(1,4,5),(0,19,50)]),(22,[(1,4,5),(1,1,2),(0,19,50)]),(42,[(1,1,4),(1,1,2),(0,19,50)]),(3,[(1,1,2),(1,4,5)]),(11,[(1,4,5),(0,0,50)]),(22,[(1,4,5),(0,0,50)]),(3,[(1,1,2),(3,4,5)]),(11,[(2,2,3),(2,19,38)]),(22,[(1,1,2),(2,19,38)]),(27,[(1,1,2),(2,2,3),(2,19,38)]),(42,[(1,1,2),(2,2,3),(2,19,38)]),(48,[(2,2,3),(2,19,38)]),(42,[(1,1,2),(1,3,4)]),(42,[(1,1,2),(2,3,4)]),(27,[(1,1,2),(2,0,47)]),(11,[(2,3,4),(2,0,47)]),(17,[(2,3,4),(2,0,47)]),(3,[(2,0,47)]),(27,[(2,0,47)]),(42,[(2,3,4),(2,0,47)]),(4,[(2,3,4),(2,0,47)]),(4,[(1,1,2),(2,3,4)]),(11,[(1,4,5),(2,3,4),(2,19,47)]),(28,[(1,1,2),(2,19,47)]),(17,[(1,4,5),(2,3,4),(2,19,47)]),(4,[(1,1,2),(2,3,4),(2,19,47)]),(27,[(1,1,2),(2,19,47)]),(31,[]),(4,[(2,3,4),(1,1,2)]),(22,[(1,1,2),(1,4,5),(0,19,50)]),(42,[(2,3,4),(1,1,2),(0,19,50)]),(11,[(2,3,4),(2,19,47)]),(17,[(2,3,4),(2,19,47)]),(42,[(1,1,2),(2,3,4),(2,19,47)]),(27,[(1,1,2),(1,3,5)]),(27,[(1,1,2),(2,3,5)]),(42,[(1,1,2),(2,0,49)]),(11,[(2,3,5),(2,0,49)]),(17,[(2,3,5),(2,0,49)]),(3,[(2,0,49)]),(27,[(2,3,5),(2,0,49)]),(42,[(2,0,49)]),(27,[(1,1,2),(2,3,5),(1,1,49)]),(42,[(1,1,2),(1,1,49)]),(43,[(1,1,2),(1,1,49)]),(51,[(1,1,49)]),(11,[(2,3,5),(2,19,49)]),(43,[(1,1,2),(2,19,49)]),(48,[(2,19,49)]),(17,[(2,3,5),(2,19,49)]),(27,[(1,1,2),(2,3,5),(2,19,49)]),(42,[(1,1,2),(2,19,49)]),(35,[(0,3,59)]),(2,[(2,0,64)]),(11,[(0,2,3),(2,0,64)]),(17,[(0,3,59),(2,0,64)]),(35,[(0,3,59),(2,0,64)]),(48,[(0,2,3),(2,0,64)]),(11,[(1,2,3),(0,0,36)]),(17,[(1,1,31),(0,0,36)]),(22,[(1,1,31),(0,0,36)]),(27,[(1,2,3),(1,1,31),(0,0,36)]),(42,[(1,2,3),(1,1,31),(0,0,36)]),(48,[(1,2,3),(0,0,36)]),(11,[(1,4,5),(1,2,3),(0,0,36)]),(17,[(1,4,5),(1,1,31),(0,0,36)]),(22,[(1,4,5),(1,1,31),(0,0,36)]),(4,[(1,2,3),(1,1,31),(0,0,36)]),(11,[(3,4,5),(1,2,3),(0,0,36)]),(17,[(3,4,5),(1,1,31),(0,0,36)]),(22,[(3,4,5),(1,1,31),(0,0,36)]),(27,[(0,0,50)]),(5,[(1,2,3),(1,1,31),(2,36,70)]),(11,[(1,2,3),(1,4,5),(0,36,50)]),(28,[(1,2,3),(1,1,31),(0,36,50)]),(17,[(1,1,31),(1,4,5),(0,36,50)]),(22,[(1,1,31),(1,4,5),(0,36,50)]),(27,[(1,2,3),(1,1,31),(0,36,50)]),(42,[(1,2,3),(1,1,31),(0,36,50)]),(17,[(1,1,31),(3,4,5)]),(22,[(1,1,31),(3,4,5)]),(11,[(1,2,3),(3,4,5),(2,36,51)]),(28,[(1,2,3),(1,1,31),(2,36,51)]),(17,[(1,1,31),(3,4,5),(2,36,51)]),(22,[(1,1,31),(3,4,5),(2,36,51)]),(27,[(1,2,3),(1,1,31),(2,36,51)]),(11,[(1,4,5),(3,3,19)]),(11,[(3,4,5),(3,3,19)]),(17,[(3,4,5),(3,3,19)]),(22,[(3,4,5),(1,1,2)]),(27,[(1,1,2),(0,0,50)]),(17,[(1,4,5),(0,0,50)]),(17,[(1,0,4),(1,4,5),(0,0,71)]),(11,[(1,0,4),(1,4,5),(0,0,73)]),(17,[(1,0,4),(1,4,5),(0,0,50)]),(5,[(1,1,2),(2,1,70)]),(35,[(0,0,50),(2,1,70)]),(27,[(1,1,2),(0,0,50),(2,1,70)]),(35,[(0,0,50)]),(11,[(1,0,4),(1,4,5),(0,0,50)]),(35,[(0,0,71)]),(42,[(1,1,2),(0,0,50)]),(28,[(1,1,2),(0,19,50)]),(27,[(0,0,50),(1,1,2),(0,19,50)]),(5,[(1,1,2),(1,19,70)]),(5,[(1,1,2),(1,19,70),(3,3,261)]),(28,[(1,1,2),(1,19,70),(3,3,261)]),(27,[(1,1,2),(0,0,50),(1,19,70)]),(0,[(1,4,5),(1,1,2),(2,19,70)]),(27,[(1,1,2),(0,0,50),(2,19,70)]),(5,[(1,1,2),(2,19,70)]),(35,[(0,0,50),(2,19,70)]),(17,[(1,4,5),(0,0,50),(2,19,70)]),(42,[(1,1,2),(0,0,50),(2,19,70)]),(27,[(1,1,2),(3,3,50)]),(22,[(1,4,5),(2,0,72)]),(27,[(3,3,50),(2,0,72)]),(5,[(2,0,72)]),(42,[(1,1,2),(3,3,50)]),(11,[(1,4,5),(3,4,19)]),(17,[(1,4,5),(3,4,19)]),(0,[(1,4,5),(1,1,2),(3,4,19)]),(11,[(1,4,5),(3,4,19),(0,19,50)]),(17,[(1,4,5),(3,4,19),(0,19,50)]),(22,[(1,4,5),(1,1,2),(3,4,19)]),(39,[(1,1,2),(0,19,50)]),(27,[(1,1,2),(0,19,50),(2,0,224)]),(5,[(1,1,2),(2,0,224)]),(35,[(0,19,50)]),(11,[(1,4,5),(3,2,77)]),(28,[(3,1,50),(3,2,77)]),(39,[(3,1,50),(3,2,77)]),(27,[(3,1,50),(3,2,77)]),(5,[(3,2,77)]),(4,[(3,2,77)]),(42,[(3,1,50),(3,2,77)]),(42,[(0,0,50)]),(48,[(0,19,50)]),(28,[(1,2,8)]),(43,[(1,2,8)]),(0,[(1,4,5),(1,2,8)]),(27,[(2,0,1),(1,2,8),(0,0,43)]),(3,[(2,1,2)]),(42,[(2,1,2),(1,3,4)]),(39,[(2,1,2)]),(42,[(2,1,2),(2,3,4)]),(27,[(2,1,2),(2,0,47)]),(35,[(2,0,47)]),(4,[(2,1,2),(2,3,4)]),(17,[(1,4,5),(2,3,4),(1,20,47)]),(22,[(1,4,5),(2,1,2)]),(4,[(2,1,2),(2,3,4),(1,20,47)]),(28,[(2,1,2),(1,20,47)]),(27,[(2,1,2),(1,20,47)]),(17,[(2,3,4),(1,20,47)]),(42,[(2,1,2),(2,3,4),(1,20,47)]),(27,[(2,1,2),(0,0,50)]),(48,[(0,0,73)]),(42,[(2,1,2),(0,0,50)]),(5,[(2,1,2),(1,20,70)]),(27,[(2,1,2),(0,0,50),(1,20,70)]),(27,[(2,1,2),(3,3,50)]),(35,[(3,3,50)]),(42,[(2,1,2),(3,3,50)]),(17,[(1,4,5),(3,20,50)]),(39,[(2,1,2),(3,20,50)]),(28,[(2,1,2),(3,20,50)]),(27,[(2,1,2),(3,20,50)]),(42,[(2,1,2),(3,20,50)]),(27,[(3,1,2),(2,0,21)]),(42,[(3,1,2),(2,0,21)]),(22,[(3,1,2),(2,0,21)]),(2,[(2,0,21)]),(5,[(3,1,2),(2,0,21)]),(4,[(3,1,2),(2,0,21)]),(27,[(3,1,2),(3,1,3)]),(42,[(3,1,2),(3,1,3)]),(27,[(3,1,2),(3,1,3),(1,2,3)]),(42,[(3,1,2),(3,1,3),(1,2,3)]),(27,[(3,1,2),(1,2,3)]),(42,[(3,1,2),(1,2,3)]),(17,[(0,0,31)]),(0,[(3,1,2),(1,2,3)]),(35,[(0,0,31)]),(5,[(3,1,2),(1,2,3)]),(4,[(3,1,2),(1,2,3)]),(11,[(1,2,3),(0,0,31),(3,21,31)]),(11,[(1,2,3),(3,0,31)]),(17,[(3,0,31)]),(22,[(3,0,31)]),(28,[(3,1,2),(1,2,3)]),(35,[(3,0,31)]),(51,[(3,0,31)]),(11,[(1,2,3),(3,21,31)]),(22,[(3,1,2),(3,21,31)]),(27,[(1,2,3),(3,1,2),(3,21,31)]),(42,[(1,2,3),(3,1,2),(3,21,31)]),(48,[(1,2,3),(3,21,31)]),(39,[(0,0,26)]),(27,[(1,2,3),(0,0,26)]),(27,[(1,2,3),(0,0,26),(2,31,124)]),(42,[(1,1,4),(1,2,3)]),(11,[(1,4,5),(1,2,3),(0,26,31)]),(35,[(0,0,31),(0,26,31)]),(5,[(1,2,3),(0,0,31)]),(35,[(0,0,31),(2,26,32)]),(11,[(1,2,3),(0,26,31)]),(27,[(1,2,3),(0,26,31)]),(4,[(1,1,4),(1,2,3)]),(28,[(1,2,3),(0,26,31)]),(17,[(1,4,5),(1,1,4),(0,26,31)]),(22,[(1,4,5),(1,1,4),(0,26,31)]),(3,[(1,4,5),(1,1,4)]),(4,[(1,1,4),(1,2,3),(0,26,31)]),(35,[(0,26,31)]),(39,[(0,26,31)]),(0,[(1,4,5),(1,2,3),(0,31,50)]),(27,[(1,2,3),(0,31,50)]),(11,[(1,2,3),(1,4,5),(0,31,50)]),(17,[(1,4,5),(0,31,50)]),(22,[(1,4,5),(0,31,50)]),(42,[(1,2,3),(0,31,50)]),(0,[(1,4,5),(1,2,3),(3,31,50)]),(27,[(1,2,3),(3,31,50)]),(17,[(1,4,5),(3,31,50)]),(22,[(1,4,5),(3,31,50)]),(42,[(1,2,3),(3,31,50)]),(17,[(1,1,4),(0,26,31)]),(22,[(1,1,4),(0,26,31)]),(42,[(1,1,4),(1,2,3),(0,26,31)]),(11,[(3,2,26)]),(28,[(3,2,26)]),(39,[(3,2,26)]),(27,[(3,2,26)]),(42,[(1,1,4),(3,2,26)]),(42,[(2,0,1),(1,4,8),(0,0,52)]),(3,[(2,1,4)]),(42,[(2,1,4),(1,2,3)]),(17,[(2,1,4),(3,27,31)]),(22,[(2,1,4),(3,27,31)]),(27,[(1,2,3),(3,27,31)]),(42,[(2,1,4),(1,2,3),(3,27,31)]),(28,[(1,2,3),(3,27,31)]),(39,[(1,2,27)]),(28,[(1,2,27)]),(27,[(1,2,27)]),(42,[(2,1,4),(1,2,27)]),(3,[(1,1,5)]),(27,[(1,1,5),(1,2,3)]),(27,[(2,0,1),(1,5,8),(0,0,54)]),(3,[(2,1,5)]),(27,[(2,1,5),(1,2,3)]),(17,[(2,1,5),(3,29,31)]),(22,[(2,1,5),(3,29,31)]),(27,[(2,1,5),(1,2,3),(3,29,31)]),(42,[(1,2,3),(3,29,31)]),(43,[(1,2,3),(3,29,31)]),(54,[(1,2,29)]),(43,[(1,2,29)]),(27,[(2,1,5),(1,2,29)]),(42,[(1,2,29)]),(27,[(0,2,3),(2,0,30)]),(42,[(0,2,3),(2,0,30)]),(0,[(0,2,3),(1,1,114)]),(35,[(1,0,1)]),(28,[(0,2,3),(1,1,114)]),(48,[(0,2,3),(2,7,30)]),(43,[(0,2,3),(1,1,114)]),(51,[(1,0,1)]),(17,[(0,0,59)]),(22,[(0,0,59)]),(35,[(0,0,59)]),(42,[(0,2,3),(1,1,30),(0,0,59)]),(11,[(1,2,3),(0,0,31),(0,2,3)]),(27,[(1,2,3),(0,2,3),(1,1,30)]),(4,[(1,2,3),(0,2,3),(1,1,30)]),(17,[(0,31,59)]),(11,[(0,2,3),(0,0,59)]),(27,[(0,2,3),(1,1,30),(0,0,59)]),(51,[(0,0,59)]),(17,[(3,0,59)]),(22,[(3,0,59)]),(42,[(0,2,3),(1,1,30),(3,0,59)]),(35,[(3,0,59)]),(51,[(3,0,59)]),(11,[(0,2,3),(3,0,59)]),(27,[(0,2,3),(1,1,30),(3,0,59)]),(35,[(0,0,31),(0,31,59)]),(11,[(1,2,3),(3,0,31),(0,2,3)]),(51,[(3,1,31)]),(35,[(0,31,59)]),(11,[(1,2,3),(0,2,3),(2,31,59)]),(35,[(2,31,59)]),(48,[(1,2,3),(0,2,3),(2,31,59)]),(51,[(2,31,59)]),(17,[(2,31,59)]),(27,[(0,2,3),(1,2,3),(0,0,31)]),(42,[(0,2,3),(1,2,3),(0,0,31)]),(51,[(0,0,31)]),(11,[(0,2,3),(1,2,3),(0,0,31)]),(17,[(0,0,31),(0,1,31)]),(35,[(0,0,31),(0,1,31)]),(17,[(0,1,31),(0,0,31)]),(17,[(0,0,31),(0,31,59)]),(2,[(1,0,1),(3,5,115)]),(17,[(0,0,66)]),(27,[(0,2,3),(1,2,3),(3,0,31)]),(42,[(0,2,3),(1,2,3),(3,0,31)]),(27,[(0,2,3),(1,2,3),(0,1,31)]),(42,[(0,2,3),(1,2,3),(0,1,31)]),(2,[(2,0,35)]),(17,[(0,1,31),(2,0,35)]),(27,[(0,2,3),(1,2,3),(3,1,31)]),(42,[(0,2,3),(1,2,3),(3,1,31)]),(35,[(0,0,66)]),(35,[(3,0,66)]),(51,[(3,0,66)]),(17,[(3,0,66)]),(27,[(0,2,3),(1,2,3),(3,30,31)]),(35,[(1,1,66)]),(48,[(1,2,3),(0,2,3),(3,30,31)]),(51,[(1,1,66)]),(2,[(1,1,66)]),(17,[(1,1,66)]),(11,[(0,2,3),(1,2,3),(3,30,31)]),(27,[(1,2,3),(0,0,31)]),(42,[(1,2,3),(0,0,31)]),(0,[(1,2,3),(1,1,108)]),(28,[(1,2,3),(1,1,108)]),(48,[(1,2,3),(0,7,31)]),(43,[(1,2,3),(1,1,108)]),(17,[(0,0,31),(1,4,5)]),(22,[(0,0,31),(1,4,5)]),(4,[(1,2,3),(0,0,31)]),(17,[(0,0,31),(3,4,5)]),(22,[(0,0,31),(3,4,5)]),(22,[(0,0,31),(0,1,31)]),(11,[(1,2,3),(0,0,31),(1,4,5)]),(48,[(1,2,3),(0,0,31)]),(42,[(1,2,3),(0,1,31)]),(4,[(1,2,3),(0,1,31)]),(0,[(1,2,3),(1,1,108),(3,5,115)]),(35,[(0,0,31),(0,0,50)]),(27,[(1,2,3),(0,0,31),(0,0,50)]),(35,[(0,0,31),(0,0,50),(0,31,50)]),(2,[(1,4,5),(1,4,32)]),(0,[(1,4,5),(1,2,3),(1,4,32)]),(35,[(0,0,31),(0,31,50)]),(35,[(0,0,50),(0,31,70)]),(27,[(1,2,3),(0,0,50),(0,31,70)]),(5,[(1,2,3),(0,31,70)]),(35,[(0,0,31),(3,32,50)]),(27,[(1,2,3),(0,0,31),(3,32,50)]),(42,[(1,2,3),(0,0,31),(3,32,50)]),(2,[(1,4,32)]),(0,[(1,2,3),(1,4,32)]),(2,[(1,5,32)]),(0,[(1,2,3),(1,5,32)]),(27,[(1,2,3),(3,0,31)]),(42,[(1,2,3),(3,0,31)]),(4,[(1,2,3),(3,0,31)]),(5,[(1,2,3),(3,0,31)]),(0,[(1,2,3),(3,4,31)]),(11,[(1,2,3),(3,4,31)]),(22,[(3,4,31)]),(17,[(3,4,31)]),(42,[(1,2,3),(3,4,31)]),(4,[(1,2,3),(3,4,31)]),(0,[(1,2,3),(3,5,31)]),(11,[(1,2,3),(3,5,31)]),(22,[(3,5,31)]),(17,[(3,5,31)]),(27,[(1,2,3),(3,5,31)]),(22,[(0,1,31),(2,0,35)]),(27,[(1,2,3),(0,1,31),(2,0,35)]),(42,[(1,2,3),(0,1,31),(2,0,35)]),(35,[(0,1,31),(3,1,50)]),(27,[(1,2,3),(0,1,31),(3,1,50)]),(35,[(0,1,31),(0,31,50)]),(35,[(0,1,31),(3,35,50)]),(27,[(1,2,3),(0,1,31),(3,35,50)]),(42,[(1,2,3),(3,1,31),(0,1,50)]),(27,[(1,2,3),(3,1,31),(0,1,50)]),(17,[(3,1,31),(1,4,5),(0,1,50)]),(22,[(3,1,31),(1,4,5),(0,1,50)]),(17,[(3,1,31),(3,4,5)]),(22,[(3,1,31),(3,4,5)]),(0,[(1,4,5),(1,2,3),(3,4,31)]),(17,[(1,4,5),(3,4,31)]),(22,[(1,4,5),(3,4,31)]),(11,[(1,4,5),(1,2,3),(3,4,31)]),(27,[(1,2,3),(0,0,50)]),(39,[(0,0,50)]),(35,[(0,0,50),(0,1,50)]),(27,[(0,0,50),(0,1,50)]),(42,[(1,2,3),(0,1,50)]),(42,[(1,2,3),(0,0,50)]),(42,[(1,2,3),(0,0,50),(2,31,70)]),(5,[(1,2,3),(2,31,76)]),(42,[(1,2,3),(0,1,50),(2,31,76)]),(22,[(1,0,4),(1,4,5),(0,0,50)]),(28,[(1,2,3),(0,31,50)]),(35,[(0,0,50),(0,31,50)]),(27,[(0,0,50),(1,2,3),(0,31,50)]),(5,[(1,2,3),(1,31,70)]),(5,[(1,2,3),(1,31,70),(3,1,267)]),(28,[(1,2,3),(1,31,70),(3,1,267)]),(27,[(1,2,3),(0,0,50),(1,31,70)]),(0,[(1,4,5),(1,2,3),(2,31,70)]),(27,[(1,2,3),(0,0,50),(2,31,70)]),(35,[(0,0,50),(2,31,70)]),(39,[(0,0,50),(2,31,70)]),(5,[(1,2,3),(2,31,70)]),(4,[(1,2,3),(2,31,70)]),(17,[(1,4,5),(0,0,50),(2,31,70)]),(22,[(1,4,5),(0,0,50),(2,31,70)]),(27,[(1,2,3),(0,1,50)]),(35,[(0,1,50),(2,0,76)]),(27,[(0,1,50),(2,0,76)]),(5,[(2,0,76)]),(4,[(2,0,76)]),(35,[(0,1,50)]),(27,[(1,2,3),(0,1,50),(2,31,76)]),(4,[(1,2,3),(2,31,76)]),(17,[(1,4,5),(0,1,50),(2,31,76)]),(22,[(1,4,5),(0,1,50),(2,31,76)]),(27,[(1,2,3),(3,1,50)]),(11,[(1,4,5),(2,0,73)]),(27,[(0,0,1),(3,6,50),(2,0,73)]),(35,[(3,1,50)]),(39,[(3,1,50)]),(42,[(1,2,3),(3,1,50)]),(35,[(3,1,50),(2,31,77)]),(27,[(1,2,3),(3,1,50),(2,31,77)]),(5,[(1,2,3),(2,31,77)]),(17,[(1,4,5),(3,4,31),(0,31,50)]),(22,[(1,4,5),(3,4,31),(0,31,50)]),(35,[(0,31,50),(2,0,80)]),(27,[(1,2,3),(0,31,50),(2,0,80)]),(5,[(1,2,3),(2,0,80)]),(35,[(0,31,50)]),(39,[(0,31,50)]),(28,[(1,2,3),(3,31,50)]),(48,[(1,2,3),(0,31,50)]),(22,[(2,0,38)]),(27,[(2,2,3),(2,0,38)]),(42,[(2,2,3),(2,0,38)]),(0,[(2,2,3),(1,1,119)]),(28,[(2,2,3),(1,1,119)]),(48,[(2,2,3),(2,7,38)]),(43,[(2,2,3),(1,1,119)]),(22,[(1,1,38)]),(27,[(2,2,3),(1,1,38)]),(42,[(2,2,3),(1,1,38)]),(27,[(2,0,40)]),(42,[(2,2,4),(2,0,40)]),(39,[(2,0,40)]),(11,[(2,2,4),(2,0,40)]),(0,[(2,2,4),(1,1,87)]),(17,[(1,1,87)]),(27,[(2,0,40),(1,1,87)]),(42,[(2,2,4),(2,0,40),(1,1,87)]),(5,[(1,1,87)]),(39,[(2,0,40),(1,1,87)]),(28,[(1,1,40)]),(39,[(1,1,40)]),(27,[(1,1,40)]),(42,[(2,2,4),(1,1,40)]),(4,[(2,2,4),(1,1,40)]),(28,[(1,3,40)]),(28,[(1,3,40),(3,1,89)]),(17,[(3,1,89)]),(22,[(2,2,4),(3,1,89)]),(27,[(1,3,40),(3,1,89)]),(42,[(2,2,4),(1,3,40),(3,1,89)]),(5,[(3,1,89)]),(42,[(2,0,42)]),(27,[(2,2,5),(2,0,42)]),(48,[(2,0,42)]),(54,[(2,0,42)]),(11,[(2,2,5),(2,0,42)]),(0,[(2,2,5),(1,1,142)]),(17,[(1,1,142)]),(42,[(2,0,42),(1,1,142)]),(27,[(2,2,5),(2,0,42),(1,1,142)]),(5,[(1,1,142)]),(4,[(1,1,142)]),(54,[(2,0,42),(1,1,142)]),(43,[(1,1,42)]),(54,[(1,1,42)]),(27,[(2,2,5),(1,1,42)]),(42,[(1,1,42)]),(43,[(1,3,42)]),(43,[(1,3,42),(3,1,144)]),(17,[(3,1,144)]),(22,[(2,2,5),(3,1,144)]),(27,[(2,2,5),(1,3,42),(3,1,144)]),(5,[(3,1,144)]),(42,[(1,3,42),(3,1,144)]),(4,[(3,1,144)]),(28,[(0,1,50),(3,6,50),(1,1,74)]),(39,[(0,0,50),(0,1,50)]),(42,[(0,1,50)]),(28,[(0,1,50)]),(28,[(3,6,50),(1,1,74)]),(0,[(1,4,5),(3,6,50),(1,1,74)]),(0,[(1,4,5),(3,2,50),(1,2,91)]),(5,[(0,0,71),(1,2,91)]),(27,[(3,2,50),(0,0,71),(1,2,91)]),(28,[(3,2,50),(1,2,91)]),(48,[(0,0,50)]),(17,[(1,4,5),(1,0,4),(0,14,50)]),(22,[(1,4,5),(1,0,4),(0,14,50)]),(46,[]),(27,[(0,14,50)]),(11,[(1,4,5),(1,0,4),(0,14,50)]),(5,[(2,1,70)]),(0,[(1,4,5),(2,1,70)]),(27,[(0,0,50),(2,1,70)]),(4,[(2,1,70)]),(39,[(0,0,50),(2,1,70)]),(42,[(0,0,50),(2,1,70)]),(42,[(3,2,50),(0,0,71),(1,2,91)]),(17,[(1,4,5),(1,0,4),(0,0,71)]),(4,[(0,0,71),(1,2,91)]),(51,[(0,0,71)]),(35,[(0,0,71),(3,1,208)]),(27,[(0,0,50),(1,3,70)]),(5,[(1,3,70)]),(35,[(0,0,71),(3,3,208)]),(51,[(0,0,50)]),(39,[(0,1,50)]),(39,[(0,1,50),(2,0,76)]),(42,[(0,1,50),(2,0,76)]),(28,[(0,1,50),(1,2,76)]),(39,[(0,1,50),(1,2,76)]),(27,[(0,1,50),(1,2,76)]),(5,[(1,2,76)]),(4,[(1,2,76)]),(42,[(0,1,50),(1,2,76)]),(11,[(1,4,5),(1,2,77)]),(28,[(3,1,50),(1,2,77)]),(39,[(3,1,50),(1,2,77)]),(27,[(3,1,50),(1,2,77)]),(5,[(1,2,77)]),(4,[(1,2,77)]),(42,[(3,1,50),(1,2,77)]),(39,[(3,2,50)]),(4,[(2,0,71)]),(27,[(3,2,50),(2,0,71)]),(17,[(1,4,5),(2,0,71)]),(39,[(3,2,50),(2,0,71)]),(5,[(2,0,71)]),(42,[(3,2,50),(2,0,71)]),(28,[(3,2,50),(1,1,71)]),(17,[(1,4,5),(1,1,71)]),(39,[(3,2,50),(1,1,71)]),(27,[(3,2,50),(1,1,71)]),(5,[(1,1,71)]),(4,[(1,1,71)]),(42,[(3,2,50),(1,1,71)]),(28,[(3,2,50),(1,3,71)]),(17,[(1,4,5),(1,3,71)]),(4,[(1,3,71)]),(42,[(3,2,50),(1,3,71)]),(43,[(3,6,50),(1,1,74)]),(48,[(3,2,50)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 11 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice58 : Slice v0R v0G (subcubeFast 48 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice57 : Slice v0R v0G (subcubeFast 48 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice56 : Slice v0R v0G (subcubeFast 40 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice55 : Slice v0R v0G (subcubeFast 40 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice54 : Slice v0R v0G (subcubeFast 40 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice53 : Slice v0R v0G (subcubeFast 36 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice52 : Slice v0R v0G (subcubeFast 36 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice51 : Slice v0R v0G (subcubeFast 36 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice50 : Slice v0R v0G (subcubeFast 34 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice49 : Slice v0R v0G (subcubeFast 34 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice48 : Slice v0R v0G (subcubeFast 34 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice47 : Slice v0R v0G (subcubeFast 33 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice46 : Slice v0R v0G (subcubeFast 32 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice45 : Slice v0R v0G (subcubeFast 32 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice44 : Slice v0R v0G (subcubeFast 32 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice43 : Slice v0R v0G (subcubeFast 32 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice42 : Slice v0R v0G (subcubeFast 32 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice41 : Slice v0R v0G (subcubeFast 24 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice40 : Slice v0R v0G (subcubeFast 24 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice39 : Slice v0R v0G (subcubeFast 24 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice38 : Slice v0R v0G (subcubeFast 20 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice37 : Slice v0R v0G (subcubeFast 20 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice36 : Slice v0R v0G (subcubeFast 20 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice35 : Slice v0R v0G (subcubeFast 20 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice34 : Slice v0R v0G (subcubeFast 18 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice33 : Slice v0R v0G (subcubeFast 18 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice32 : Slice v0R v0G (subcubeFast 16 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice31 : Slice v0R v0G (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice30 : Slice v0R v0G (subcubeFast 16 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice29 : Slice v0R v0G (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice28 : Slice v0R v0G (subcubeFast 16 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice27 : Slice v0R v0G (subcubeFast 16 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v36R) (qGoal := v36G) (by decide +kernel) v36Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice26 : Slice v0R v0G (subcubeFast 8 48) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice25 : Slice v0R v0G (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice24 : Slice v0R v0G (subcubeFast 8 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v38R) (qGoal := v38G) (by decide +kernel) v38Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice23 : Slice v0R v0G (subcubeFast 8 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice22 : Slice v0R v0G (subcubeFast 8 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v40R) (qGoal := v40G) (by decide +kernel) v40Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 4 48) 4 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 4 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 4 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v41R) (qGoal := v41G) (by decide +kernel) v41Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 4 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v42R) (qGoal := v42G) (by decide +kernel) v42Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 4 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v43R) (qGoal := v43G) (by decide +kernel) v43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 2 48) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 2 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v44R) (qGoal := v44G) (by decide +kernel) v44Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 2 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v45R) (qGoal := v45G) (by decide +kernel) v45Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 2 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v46R) (qGoal := v46G) (by decide +kernel) v46Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 2 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v47R) (qGoal := v47G) (by decide +kernel) v47Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 2 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v48R) (qGoal := v48G) (by decide +kernel) v48Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 1 48) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v49R) (qGoal := v49G) (by decide +kernel) v49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 1 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v50R) (qGoal := v50G) (by decide +kernel) v50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 1 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v52R) (qGoal := v52G) (by decide +kernel) v52Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 0 48) 7 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 32) 8 := slice_fast_direct (zDead := 0) (qRoots := v53R) (qGoal := v53G) (by decide +kernel) v53Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 8) 7 := slice_fast_direct (zDead := 0) (qRoots := v54R) (qGoal := v54G) (by decide +kernel) v54Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v55R) (qGoal := v55G) (by decide +kernel) v55Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v56R) (qGoal := v56G) (by decide +kernel) v56Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 1) 8 := slice_fast_direct (zDead := 0) (qRoots := v57R) (qGoal := v57G) (by decide +kernel) v57Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (forall_cons (fun _ h => by cases h; exact v0Slice14) (forall_cons (fun _ h => by cases h; exact v0Slice15) (forall_cons (fun _ h => by cases h; exact v0Slice16) (forall_cons (fun _ h => by cases h; exact v0Slice17) (forall_cons (fun _ h => by cases h; exact v0Slice18) (forall_cons (fun _ h => by cases h; exact v0Slice19) (forall_cons (fun _ h => by cases h; exact v0Slice20) (forall_cons (fun _ h => by cases h; exact v0Slice21) (forall_cons (fun _ h => by cases h; exact v0Slice22) (forall_cons (fun _ h => by cases h; exact v0Slice23) (forall_cons (fun _ h => by cases h; exact v0Slice24) (forall_cons (fun _ h => by cases h; exact v0Slice25) (forall_cons (fun _ h => by cases h; exact v0Slice26) (forall_cons (fun _ h => by cases h; exact v0Slice27) (forall_cons (fun _ h => by cases h; exact v0Slice28) (forall_cons (fun _ h => by cases h; exact v0Slice29) (forall_cons (fun _ h => by cases h; exact v0Slice30) (forall_cons (fun _ h => by cases h; exact v0Slice31) (forall_cons (fun _ h => by cases h; exact v0Slice32) (forall_cons (fun _ h => by cases h; exact v0Slice33) (forall_cons (fun _ h => by cases h; exact v0Slice34) (forall_cons (fun _ h => by cases h; exact v0Slice35) (forall_cons (fun _ h => by cases h; exact v0Slice36) (forall_cons (fun _ h => by cases h; exact v0Slice37) (forall_cons (fun _ h => by cases h; exact v0Slice38) (forall_cons (fun _ h => by cases h; exact v0Slice39) (forall_cons (fun _ h => by cases h; exact v0Slice40) (forall_cons (fun _ h => by cases h; exact v0Slice41) (forall_cons (fun _ h => by cases h; exact v0Slice42) (forall_cons (fun _ h => by cases h; exact v0Slice43) (forall_cons (fun _ h => by cases h; exact v0Slice44) (forall_cons (fun _ h => by cases h; exact v0Slice45) (forall_cons (fun _ h => by cases h; exact v0Slice46) (forall_cons (fun _ h => by cases h; exact v0Slice47) (forall_cons (fun _ h => by cases h; exact v0Slice48) (forall_cons (fun _ h => by cases h; exact v0Slice49) (forall_cons (fun _ h => by cases h; exact v0Slice50) (forall_cons (fun _ h => by cases h; exact v0Slice51) (forall_cons (fun _ h => by cases h; exact v0Slice52) (forall_cons (fun _ h => by cases h; exact v0Slice53) (forall_cons (fun _ h => by cases h; exact v0Slice54) (forall_cons (fun _ h => by cases h; exact v0Slice55) (forall_cons (fun _ h => by cases h; exact v0Slice56) (forall_cons (fun _ h => by cases h; exact v0Slice57) (forall_cons (fun _ h => by cases h; exact v0Slice58) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (4 - 1) xs.toFinset) v0Empty := trivial
def v0Block4_0 : List NodeSpec := [([1,50,208,220,260],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test4_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Block4_0 = true := by decide +kernel
def v0Nodes4 : List NodeSpec := v0Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Nodes4 = true := v0Test4_0
def v0Bucket4 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 4 xs.toFinset) v0Bucket4 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0EmptyOk v0Check4
def v0Block5_0 : List NodeSpec := [([0,1,31,50,217,219],[108],[0]),([1,2,3,50,128,220],[],[0]),([0,1,2,3,220,238],[],[0]),([0,1,2,3,220,239],[87],[0]),([0,2,3,4,5,240],[],[0]),([1,4,5,85,109,148],[781],[0]),([3,14,19,50,152,208],[1538,1539],[0]),([2,3,50,70,152,217],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_0 = true := by decide +kernel
def v0Block5_1 : List NodeSpec := [([1,3,50,70,208,217],[],[0]),([1,4,5,32,60,109],[26,781],[0]),([0,1,4,5,109,288],[],[0]),([1,4,5,32,61,109],[273],[0]),([0,1,4,5,109,291],[273],[0]),([0,4,5,32,109,115],[],[0]),([1,4,5,32,109,249],[1719],[0]),([1,4,5,32,109,250],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_1 = true := by decide +kernel
def v0Block5_2 : List NodeSpec := [([0,1,5,31,109,251],[],[0]),([0,1,4,31,109,252],[],[0]),([0,1,5,31,109,293],[],[0]),([0,1,4,31,109,294],[],[0]),([0,1,4,5,109,295],[],[0]),([0,1,4,5,109,111],[273],[0]),([1,14,31,50,208,260],[791,1538,1846],[0]),([1,3,50,70,208,220],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_2 = true := by decide +kernel
def v0Block5_3 : List NodeSpec := [([1,2,14,50,70,277],[],[0]),([2,3,14,50,70,297],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_3 = true := by decide +kernel
def v0Nodes5 : List NodeSpec := v0Block5_0 ++ v0Block5_1 ++ v0Block5_2 ++ v0Block5_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Nodes5 = true := by
  unfold v0Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨v0Test5_0,v0Test5_1⟩,v0Test5_2⟩,v0Test5_3⟩
def v0Bucket5 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 5 xs.toFinset) v0Bucket5 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket4Ok v0Check5
def v0Block6_0 : List NodeSpec := [([0,2,3,4,37,50,73],[],[0]),([0,2,3,4,50,67,77],[28],[0]),([0,4,5,31,59,108],[272,273,274,275,277,279,280,281,282],[0]),([0,1,4,31,66,99],[235,273,293,294,295],[0]),([0,1,4,5,31,66,116],[295,302],[0]),([0,1,4,5,31,66,131],[38],[0]),([0,2,3,4,8,50,137],[],[0]),([0,1,2,3,50,53,57],[27,28],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [([0,4,5,31,59,156],[26,59,272,273,274,275,277],[0]),([0,1,3,31,50,217],[107,108,1116,1128,1129,1130,1131,1132,1133,1134],[0]),([0,1,3,14,31,50,217],[1127,1129,1135],[0]),([0,1,4,5,31,217,219],[15],[0]),([0,1,2,3,50,226],[27,87,88,549,1157,1161,1162],[0]),([0,1,2,3,14,50,226],[27,1125,1162],[0]),([0,1,2,3,50,217,218],[108,1132,1178],[0]),([0,1,2,3,50,217,219],[108],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [([0,1,2,3,50,217],[27,88,107,108,549,1179],[0]),([0,2,3,31,35,50,151],[87,1210],[0]),([0,1,2,3,31,50,233],[87,107,108,1213],[0]),([1,2,3,14,31,50,128],[1216,1217],[0]),([1,2,3,4,5,128,220],[],[0]),([0,1,2,3,35,50,220],[87,360,791,1132,1221,1222,1223,1224,1225,1226],[0]),([0,1,2,3,31,50,236],[87,107,108,401,1227],[0]),([0,1,2,3,14,50,237],[87],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Block6_3 : List NodeSpec := [([0,1,2,3,37,50,220],[87,88],[0]),([0,1,2,3,50,220,234],[87,1224,1226,1230,1241],[0]),([0,1,2,3,50,220,227],[87,1132,1221,1222,1241],[0]),([0,1,2,3,50,220,235],[87],[0]),([0,1,2,3,50,220,228],[87],[0]),([0,1,2,3,50,220],[27,87,88,866,1230],[0]),([0,2,3,4,5,227,234],[],[0]),([0,2,3,4,5,228,235],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_3 = true := by decide +kernel
def v0Block6_4 : List NodeSpec := [([1,4,5,19,85,133,148],[273,1330],[0]),([0,4,5,19,133,148,212],[1],[0]),([0,1,4,5,19,109,148],[25,781,1332],[0]),([0,1,4,5,19,133,246],[1,13,104,155,160,182],[0]),([0,1,4,5,19,133,248],[1,13],[0]),([1,2,3,4,70,85,224],[218,228,236],[0]),([0,1,2,3,4,50,262],[27,28],[0]),([0,1,3,4,31,50,262],[108],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_4 = true := by decide +kernel
def v0Block6_5 : List NodeSpec := [([0,1,3,4,19,50,268],[99],[0]),([0,1,2,3,4,50,271],[27,28,30,88,1518],[0]),([2,3,14,19,50,70,152],[98,115,1540],[0]),([0,3,4,19,50,152,208],[534,1049],[0]),([1,3,14,19,50,70,208],[98,115,1545],[0]),([0,1,2,4,50,70,277],[1551,1552],[0]),([0,1,2,3,32,50,282],[88,96,360,791,1648,1649],[0]),([0,1,2,3,31,50,284],[88,791,1651],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_5 = true := by decide +kernel
def v0Block6_6 : List NodeSpec := [([1,4,5,31,32,59,60],[272,273,781,1719],[0]),([1,4,5,31,34,59,60],[272],[0]),([0,4,5,31,35,59,60],[272],[0]),([0,1,4,5,31,60,109],[26,59,273,1722],[0]),([0,1,4,5,31,59,246],[59,272,275,277,1720,1721],[0]),([0,1,4,5,31,59,288],[272,273],[0]),([1,4,5,31,32,59,61],[272,273],[0]),([0,4,5,31,35,59,61],[272],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_6 = true := by decide +kernel
def v0Block6_7 : List NodeSpec := [([0,1,4,5,31,61,109],[26,59],[0]),([0,1,4,5,31,59,291],[59,273],[0]),([0,4,5,31,32,59,115],[59,272,278,281],[0]),([0,1,4,5,32,109],[273,781,1719,1733],[0]),([0,1,4,5,32,59,109],[46,272,273,1719],[0]),([0,1,4,5,31,59,289],[59,272],[0]),([0,1,4,5,31,59,290],[272],[0]),([0,1,4,5,31,109,246],[59,65,1722,1736],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_7 = true := by decide +kernel
def v0Block6_8 : List NodeSpec := [([0,1,4,5,31,109,249],[59,65,273,781,1736],[0]),([0,1,4,5,31,109,250],[273,781],[0]),([0,1,4,5,31,109,247],[],[0]),([0,1,4,5,31,59,250],[26,59,273],[0]),([0,4,5,30,32,35,115],[1745],[0]),([0,1,4,5,30,35,295],[38,46,1748],[0]),([0,1,4,5,30,35,111],[38,46],[0]),([0,1,4,5,30,32,109],[38,46,47,1749],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_8 = true := by decide +kernel
def v0Block6_9 : List NodeSpec := [([0,1,4,30,31,32,292],[1750],[0]),([0,1,4,5,30,31,296],[],[0]),([0,1,4,5,31,110,111],[26,273,1737],[0]),([0,1,4,5,31,110,112],[26,273],[0]),([0,1,4,5,66,295],[295,1627,1764],[0]),([0,1,4,5,66,109],[59,1722,1764,1770],[0]),([1,2,3,4,32,70,80],[19,22,97,1790],[0]),([0,1,2,3,4,50,268],[27,28],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_9 = true := by decide +kernel
def v0Block6_10 : List NodeSpec := [([0,2,3,4,37,70,76],[87,1234,1827],[0]),([0,2,3,4,37,50,135],[],[0]),([0,1,2,3,4,76,268],[28,87,1843],[0]),([0,1,2,3,4,70,137],[28,88,1844,1845],[0]),([1,3,14,31,50,70,208],[98,115,1846],[0]),([0,1,4,31,50,208,260],[208,1049,1451],[0]),([0,2,3,4,50,70,297],[1851,1852],[0]),([1,2,3,14,50,152,208],[115,401,1538,1539,1952],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_10 = true := by decide +kernel
def v0Block6_11 : List NodeSpec := [([1,2,3,14,50,70,261],[88,502,1164,1846],[0]),([1,2,3,14,50,70,275],[],[0]),([0,1,2,3,50,151,208],[87,401,1049],[0]),([0,1,2,3,50,274],[27,87,88,108,1132,1952,1969],[0]),([1,2,3,14,50,70,276],[401,1164],[0]),([1,2,3,14,50,208,260],[791,1538,1846],[0]),([1,2,3,14,50,70,267],[88,502,1164,1545],[0]),([1,2,3,14,50,70,273],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_11 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0 ++ v0Block6_1 ++ v0Block6_2 ++ v0Block6_3 ++ v0Block6_4 ++ v0Block6_5 ++ v0Block6_6 ++ v0Block6_7 ++ v0Block6_8 ++ v0Block6_9 ++ v0Block6_10 ++ v0Block6_11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := by
  unfold v0Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test6_0,v0Test6_1⟩,v0Test6_2⟩,v0Test6_3⟩,v0Test6_4⟩,v0Test6_5⟩,v0Test6_6⟩,v0Test6_7⟩,v0Test6_8⟩,v0Test6_9⟩,v0Test6_10⟩,v0Test6_11⟩
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [([0,1,4,5,31,65],[13,26,33,53,59,60,61,62,63,64,65],[0]),([0,1,4,5,30,31,65],[26,33,47,48,50,54,55,56,57,59,60,66],[0]),([0,2,3,4,6,37,50],[81,83,84,85,86,87,88,89,90,91,92,93,94],[0]),([0,2,3,4,6,31,50,77],[19,42,94,99,100,101,102,103,104],[0]),([0,1,2,3,4,50,67],[27,28,30,88,90,93,98,99,107,108,109,110,111,112,113,114,115],[0]),([0,1,2,3,4,31,50,73],[18,21,42,45,90,93,98,99,115,116,117,118,119],[0]),([0,1,3,40,50,62],[90,115,135,161,163,164,165,166,167,168,169],[0]),([0,1,2,3,50,90],[27,42,88,107,108,167,169,176,177,178,179,180,181,182],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([0,4,5,7,31,59],[13,46,59,272,273,274,275,276,277,278],[0]),([0,1,4,30,31,99],[47,55,57,235,237,273,290,291,292],[0]),([0,1,4,5,30,108],[38,46,47,273,282,288,289,296],[0]),([0,1,4,5,30,31,108],[26,46,47,48,50,54,55,56,57,220,273,282,288,289,296],[0]),([0,1,4,5,7,31,66],[14,26,170,222,273,293,294,295,297,298,299,300,301],[0]),([0,1,2,3,4,5,108],[0,1,2,9,13,14,15,27,28,29,30,321],[0]),([0,1,2,3,4,31,99],[0,9,11,28,30,232,234,235,237,239,240],[0]),([0,4,5,8,30,31,35],[10,14,26,38,47,48,372,373,374],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([0,1,4,5,30,31,57],[10,13,26,38,47,48,50,54,55,56,57,273,376,377,378],[0]),([0,1,4,5,8,31,66],[7,10,14,26,38,170,273,293,294,297,298,300,301,349],[0]),([0,2,3,4,8,31,35,50],[87,90,160,373,389],[0]),([0,2,3,4,8,31,50,76],[19,20,22,23,99,398,399,400,401,402],[0]),([0,1,2,3,8,31,50,53],[5,19,90,160,169,183,349,396],[0]),([0,1,2,3,4,31,50,57],[18,19,98,378,404],[0]),([0,1,2,3,4,31,50,127],[18,20,21,23,90,94,115,119,401,405,406,407],[0]),([0,1,2,3,4,5,31,127],[14,18,20,23,25,94,119,405,406,407,408],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([0,1,2,3,4,5,53,57],[18,27,28,155],[0]),([0,1,2,3,50,141],[20,27,88,108,179,360,401,453,454,455,456,457,458],[0]),([0,1,2,3,4,8,50,94],[5,20,92,98,401,527,528],[0]),([0,4,5,9,31,59],[26,59,272,273,274,275,277,278,557],[0]),([0,2,3,4,5,59,156],[13,15,32,39,43,283,284,559,560],[0]),([0,1,2,3,4,5,156],[0,1,2,13,15,27,28,29,30,32,39],[0]),([0,1,4,5,31,158],[13,26,59,566,567,568,569],[0]),([0,1,2,3,4,5,183],[0,1,13,14,15,16,27,28,29,30,601,732],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Block7_4 : List NodeSpec := [([0,1,2,3,4,23,50,187],[90,92,115,119,606,608,609,611,791,793,794],[0]),([0,1,2,3,4,5,23,187],[16,46,90,119,606,608,611,793,794,795],[0]),([0,1,2,3,4,24,50,187],[99,119,608,669,671,791,794],[0]),([0,1,2,3,26,50,166],[28,87,99,115,193,205,357,358,361,366,837,838,841,842,843,844,845,846,847],[0]),([0,1,2,3,50,193],[27,88,107,108,360,608,791,858,859,860,861,862,863,864,865,866],[0]),([0,1,2,3,12,50,201],[87,88,107,108,183,193,360,597,608,789,791,950,951,952,953,954],[0]),([0,1,2,3,50,202],[27,87,88,107,193,608,791,845,963,964,965,966,967,968],[0]),([0,1,2,3,4,50,77,166],[28,87,92,104,837,838,846,1003],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_4 = true := by decide +kernel
def v0Block7_5 : List NodeSpec := [([0,1,3,14,19,31,50],[169,1113,1114,1116,1120,1121,1122,1123,1124,1125,1126,1127,1136],[0]),([0,1,3,4,5,31,217],[13,15,756,1116,1117,1128,1130,1138,1139,1140,1141],[0]),([0,1,3,4,5,14,31,217],[14,1119,1139,1140],[0]),([0,1,2,3,14,36,50],[87,88,94,98,115,120,1125,1151,1156,1157,1158,1159,1160,1163,1164],[0]),([0,1,2,3,4,5,226],[0,11,14,16,27,28,29,30,1152,1157,1162],[0]),([0,1,2,3,4,5,14,226],[14,27,28,1117,1152,1162],[0]),([0,1,2,3,14,50,102],[87,88,98,115,364,918,1113,1123,1124,1125,1160,1164,1167,1170,1171,1172,1173,1174],[0]),([0,1,2,3,50,217],[27,88,94,107,108,115,228,549,1130,1131,1132,1133,1178,1179,1180,1181],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_5 = true := by decide +kernel
def v0Block7_6 : List NodeSpec := [([0,1,2,3,14,50,217],[27,88,98,115,1123,1124,1125,1127,1160,1164,1178,1179,1182],[0]),([0,1,2,3,19,50,217],[88,107,227,228,918,1126,1130,1131,1132,1133,1176,1178,1179,1180,1181],[0]),([0,1,2,3,14,50,223],[27,98,115,401,1125,1127,1160,1164,1178,1183],[0]),([0,1,2,3,4,5,217,218],[15,16,213,228,1117,1130,1179],[0]),([0,1,2,3,4,5,217,219],[15,16,1130],[0]),([0,1,2,3,4,5,217],[0,1,13,14,15,16,27,28,29,30,1179],[0]),([0,1,2,3,14,50,173],[88,98,115,160,182,193,401,641,1123,1124,1125,1160,1164,1189,1191,1192,1193],[0]),([0,1,2,3,50,231],[27,88,108,182,401,1132,1187,1198,1199,1200,1201,1202,1203],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_6 = true := by decide +kernel
def v0Block7_7 : List NodeSpec := [([0,2,3,4,5,31,35,151],[11,14,16,1210],[0]),([0,1,2,3,31,50,151],[18,19,87,88,96,107,108,120,349,354,360,401,530,1122,1211,1212],[0]),([0,1,2,3,4,5,31,233],[11,13,15,1213],[0]),([1,2,3,4,5,14,31,128],[387,1216],[0]),([0,1,2,3,14,31,35,50],[94,96,619,1123,1124,1125,1127,1160,1219,1220,1225],[0]),([0,1,2,3,4,5,35,220],[0,1,9,11,19,38,46,387,1117,1155,1223,1228,1229,1230],[0]),([0,1,2,3,4,5,31,236],[0,11,13,14,15,16,25,1227],[0]),([0,1,2,3,14,37,50],[84,87,88,94,98,115,1123,1124,1125,1127,1160,1164,1231,1234,1235,1236,1237],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_7 = true := by decide +kernel
def v0Block7_8 : List NodeSpec := [([0,1,2,3,4,5,14,237],[11,79],[0]),([0,1,2,3,14,31,37,50],[84,96,360,1123,1124,1125,1127,1160,1235,1236,1239],[0]),([0,1,2,3,4,5,37,220],[0,1,8,11,26],[0]),([0,1,2,3,50,220],[19,27,87,88,115,866,1132,1221,1222,1224,1226,1230,1241],[0]),([0,1,2,3,14,50,220],[27,88,94,98,115,1123,1124,1125,1127,1164,1221,1230,1242],[0]),([0,1,2,3,31,50,220],[18,19,88,96,360,1132,1221,1222,1224,1226,1230,1241,1243,1244],[0]),([0,1,2,3,14,50,221],[27,94,98,115,791,1124,1125,1160,1164,1221,1245,1246],[0]),([0,1,2,3,4,5,220,234],[1,11,19,1228,1229,1230,1242],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_8 = true := by decide +kernel
def v0Block7_9 : List NodeSpec := [([0,1,2,3,4,5,220,227],[1,9,11,19,1117,1155,1230,1242],[0]),([0,1,2,3,4,5,220,235],[1,11],[0]),([0,1,2,3,4,5,220,228],[1,11],[0]),([0,1,2,3,4,5,220],[0,1,11,13,14,15,27,28,29,30,1230],[0]),([0,1,4,5,19,133,148],[1,25,104,155,160,182,273,1118,1327,1328,1329,1330,1331],[0]),([0,1,2,4,5,133,148,212],[1,1333],[0]),([0,1,2,3,4,5,85,254],[14,15,188],[0]),([0,1,3,4,5,85,257],[13,14,38,53,221,1118,1352],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_9 = true := by decide +kernel
def v0Block7_10 : List NodeSpec := [([0,1,2,4,5,64,97],[2,11,14,119,129,151,183,221,1346,1362,1363,1364,1365],[0]),([0,1,2,4,5,64,85,97],[2,14,15,16],[0]),([1,2,3,4,19,50,70,85],[87,88,90,119,183,218,228,236],[0]),([0,1,2,3,19,50,85,98],[192,227,1373,1374],[0]),([0,1,2,3,4,50,85,224],[30,88,98,104,115,192,228,236,1344,1345,1375],[0]),([0,1,2,3,4,19,50,255],[99,107,151,183,227,230,1126,1376],[0]),([0,1,2,3,4,19,50,256],[30,88,90,115,119,183,227,230,1377],[0]),([0,1,2,3,4,5,85,224],[0,2,25,30,188,228,236,1344,1375,1378],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_10 = true := by decide +kernel
def v0Block7_11 : List NodeSpec := [([0,1,2,3,4,5,19,256],[0,14,30,119,183,227,1377,1379],[0]),([0,1,2,3,4,5,97,101],[0,14,1368],[0]),([0,1,2,3,26,50,224],[29,87,99,228,357,358,361,363,366,367,841,843,847,1375,1378,1442,1443,1444,1445,1446,1447,1448],[0]),([0,1,3,4,19,31,50,70],[86,90,364,1114,1120,1126,1136,1449,1450,1451],[0]),([0,1,2,3,50,269],[27,88,107,228,364,968,1173,1468,1469,1470,1471,1472,1473],[0]),([0,1,2,3,47,50,224],[29,92,108,228,364,957,958,959,961,962,969,970,1375,1378,1443,1446,1447,1473,1474,1475,1476],[0]),([1,2,3,4,50,225],[87,90,92,98,1507,1508,1510,1511,1512,1513],[0]),([1,2,3,4,51,225],[411,418,420,1507,1508,1514,1515,1516],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_11 = true := by decide +kernel
def v0Block7_12 : List NodeSpec := [([0,1,2,3,4,36,50,70],[28,30,86,87,88,90,92,98,115,1151,1157,1158,1159,1163,1517],[0]),([0,1,2,3,4,229],[29,87,90,92,115,120,1165,1519,1520,1521,1522,1523,1524],[0]),([0,1,2,3,4,272],[30,95,418,420,502,1163,1527,1528,1529,1530,1531],[0]),([0,1,2,3,4,50,70,102],[28,90,92,98,364,1167,1171,1172,1173,1174,1517,1532],[0]),([0,2,3,4,19,50,70,152],[94,98,99,115,360,549,1537],[0]),([0,2,3,4,19,50,70,259],[87,93,98,115,1541,1542,1543],[0]),([0,1,3,4,19,50,70,208],[90,93,98,107,115,866,1450,1546],[0]),([0,1,2,3,4,19,70,224],[30,87,90,223,228,1378,1548,1549],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_12 = true := by decide +kernel
def v0Block7_13 : List NodeSpec := [([0,1,2,3,4,50,70,261],[28,30,88,1451,1517,1550,1553],[0]),([0,1,2,3,4,50,262],[27,28,30,88,92,99,107,108,1554,1555,1556,1557,1558,1559],[0]),([0,1,2,3,4,19,50,262],[98,99,107,227,228,1555,1556],[0]),([0,1,2,3,4,50,70,262],[28,30,88,90,1517,1555,1556],[0]),([0,1,2,3,4,19,50,206],[90,92,98,120,227,228,1038,1561,1562,1563],[0]),([0,1,2,3,50,103,224],[27,29,90,151,183,227,228,1375,1378,1406,1407,1443,1446,1447,1565,1566,1567,1568,1569,1570],[0]),([0,1,2,3,4,19,50,263],[30,88,90,98,104,227,228,1548,1572,1573],[0]),([0,1,2,3,4,5,262],[0,1,13,15,16,27,28,29,30,391,1555,1557],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_13 = true := by decide +kernel
def v0Block7_14 : List NodeSpec := [([0,1,2,3,50,278],[27,88,107,108,182,360,952,968,1187,1595,1596,1597,1598,1599],[0]),([0,1,2,3,4,50,70,173],[28,92,98,99,160,182,193,360,1189,1192,1517],[0]),([0,2,3,4,20,50,70,152],[98,99,160,401,534,1603],[0]),([0,1,2,3,4,50,70,279],[28,99,1517,1605,1606],[0]),([0,1,2,3,4,20,50,206],[98,99,360,1185,1187,1562,1563],[0]),([0,1,3,4,5,32,280],[13,14,26,254,273,1627,1629,1632],[0]),([0,1,2,3,4,5,281],[0,11,13,15,27,28,29,30,1646],[0]),([0,1,2,3,26,31,32,50],[19,86,96,357,360,843,1629,1650],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_14 = true := by decide +kernel
def v0Block7_15 : List NodeSpec := [([0,1,2,3,4,5,32,282],[0,2,9,19,28,38,46,1649,1652,1653],[0]),([0,1,2,3,4,5,31,284],[0,14,46,1651],[0]),([0,1,2,3,50,282],[19,27,88,107,108,360,364,847,864,866,1648,1653,1655,1656,1657,1658,1659,1660,1661],[0]),([0,1,2,3,31,50,282],[18,19,28,93,96,107,108,864,1648,1653,1655,1656,1657,1658,1659,1660,1661],[0]),([0,1,2,3,26,50,80],[19,29,87,93,99,357,358,361,363,366,367,841,843,847,1654,1662,1663,1664,1665,1666,1667],[0]),([0,1,2,3,26,50,81],[19,28,87,99,115,357,358,367,841,843,847,1654,1668,1669,1670,1671,1672],[0]),([0,1,4,5,31,59,60],[13,59,272,273,274,275,277,278,1715,1717,1720,1721],[0]),([0,1,4,5,31,59,61],[13,46,59,272,273,274,275,277,278,1720,1721,1726,1729,1730],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_15 = true := by decide +kernel
def v0Block7_16 : List NodeSpec := [([0,1,4,5,31,32,59],[26,59,272,273,275,277,278,781,1627,1629,1719,1720,1721],[0]),([0,1,4,5,31,34,59],[26,46,59,272,273,274,275,277,278,781,1634,1720,1721,1734],[0]),([0,4,5,31,35,59],[26,59,65,170,272,273,275,277,619,781],[0]),([0,4,5,31,37,59],[13,38,59,65,272,273,275,277,781,1232,1239,1720,1735],[0]),([0,1,4,5,31,109],[13,59,65,273,781,1736],[0]),([0,1,4,5,31,59,109],[13,59,65,272,273,275,277,781,1720,1721,1722,1736],[0]),([0,1,4,5,31,110],[26,38,273,781,1737,1738,1739,1740,1741],[0]),([0,1,4,5,30,32,35],[14,26,38,46,47,372,1745,1746,1747],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_16 = true := by decide +kernel
def v0Block7_17 : List NodeSpec := [([0,1,4,5,30,31,32,115],[14,47,48,50,220,1743,1745],[0]),([0,1,4,5,30,31,295],[38,47,48,50,54,55,56,57,1627],[0]),([0,1,4,5,30,31,111],[38,47,48,50,54,55,56,57,295,297,1751],[0]),([0,1,4,5,30,31,128],[13,26,47,48,50,54,55,56,57,58,1216,1756,1757],[0]),([0,1,4,5,30,31,109],[26,47,48,50,54,55,56,57,59,1722],[0]),([0,1,4,5,31,66,111],[38,46,170,293,294,297,298,299,300,301,1751,1760],[0]),([0,1,4,5,31,66,112],[38,46,170,293,294,295,297,298,299,300,301,1761,1762,1763],[0]),([0,1,4,5,31,113],[13,273,298,1765,1766,1767,1768,1769],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_17 = true := by decide +kernel
def v0Block7_18 : List NodeSpec := [([0,1,4,5,31,66,110],[26,38,170,273,293,294,297,298,300,301,391,1737,1738,1739,1740,1741],[0]),([0,2,3,4,5,35,115],[2,14,16,26,38,183,220,314,320,396,1775],[0]),([0,2,3,4,5,32,35,115],[1,2,320,574],[0]),([0,1,2,3,4,32,35,50],[88,90,92,96,98,99,396,792,1267,1268,1650,1747,1771,1777,1778,1783],[0]),([0,2,3,4,5,32,37,115],[2,8,14,320,1771],[0]),([0,1,2,3,4,32,37,50],[86,87,88,93,96,98,99,1231,1234,1650,1771],[0]),([0,1,2,3,4,31,32,292],[1750,1787],[0]),([1,2,3,4,31,32,50,70],[19,22,88,90,92,1650,1779,1788,1789],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_18 = true := by decide +kernel
def v0Block7_19 : List NodeSpec := [([0,1,2,3,31,32,50,160],[18,96,1629,1771,1791,1792],[0]),([0,1,2,3,4,32,50,80],[19,22,30,88,96,98,115,208,1663,1771,1772,1793],[0]),([0,1,2,3,4,31,50,266],[18,21,86,107,108,396,1794,1795,1796],[0]),([0,1,2,3,4,31,50,283],[18,21,30,88,90,115,119,1650,1779,1797,1798],[0]),([0,1,2,3,4,5,32,80],[0,2,9,19,22,30,46,1663,1667,1771,1793],[0]),([0,1,2,3,4,5,31,283],[0,14,18,30,119,1650,1779,1797,1798,1799],[0]),([0,1,2,3,4,5,34,115],[0,14,1773,1805,1806],[0]),([0,1,2,3,4,31,50,128],[18,19,88,90,98,183,401,1216,1269,1820],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_19 = true := by decide +kernel
def v0Block7_20 : List NodeSpec := [([0,2,3,4,31,35,50,77],[19,87,90,1268,1822,1823],[0]),([0,1,2,3,4,35,50,80],[19,22,30,87,90,92,99,115,208,396,1267,1663,1664,1665,1666,1785,1824],[0]),([0,1,2,3,4,31,50,134],[18,21,30,87,90,104,115,1268,1786,1825,1826],[0]),([0,1,2,3,4,37,50,70],[28,30,86,87,90,92,93,98,115,1231,1234,1235,1236,1237,1517],[0]),([0,2,3,4,37,50,76],[28,30,86,87,90,92,93,95,400,1234,1238,1827,1828,1829,1830],[0]),([0,1,2,3,4,5,37,70],[2,8,11,14,16,26,30,82,1231,1232,1233,1234,1237,1582],[0]),([0,1,2,3,37,50,53],[18,27,28,84,87,90,92,93,183,396,1231,1234,1237,1813,1833,1834,1835,1836],[0]),([0,1,2,3,4,37,50,80],[19,22,30,86,87,93,99,1231,1237,1663],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_20 = true := by decide +kernel
def v0Block7_21 : List NodeSpec := [([0,1,2,3,4,31,70,76],[19,28,96,97,396,400,519,1450,1839,1840,1841,1842],[0]),([0,1,3,4,31,50,70,208],[90,98,107,115,193,866,1451,1546],[0]),([0,1,2,3,4,31,70,80],[19,30,90,92,97,1667,1847,1848,1849],[0]),([0,1,2,3,4,50,70,267],[28,30,88,1450,1517,1850,1853],[0]),([0,1,2,3,4,50,268],[27,28,30,87,88,99,107,108,1843,1854,1855,1856,1857,1858,1859,1860,1861],[0,1]),([0,1,2,3,4,31,50,268],[18,19,98,107,108,1855,1856,1858],[0]),([0,1,2,3,4,50,70,268],[28,30,88,90,1517,1855,1858],[0]),([0,1,2,3,4,31,50,135],[18,19,90,98,99,115,401,519,1863,1864,1865,1866],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_21 = true := by decide +kernel
def v0Block7_22 : List NodeSpec := [([0,1,2,3,4,50,137],[27,28,30,87,88,90,93,98,99,107,108,111,1844,1845,1868,1869,1870,1871],[0]),([0,1,2,3,4,31,50,75],[18,19,42,90,94,98,116,120,396,1873,1874],[0]),([0,1,2,3,4,31,50,82],[18,19,87,1878,1879,1880],[0]),([0,1,2,3,50,53,80],[18,19,27,29,90,92,183,396,1662,1663,1667,1812,1813,1833,1834,1835,1836,1881,1882],[0]),([0,1,2,3,4,31,50,285],[18,19,30,88,90,98,208,1847,1883,1884,1885],[0]),([0,1,2,3,4,5,268],[0,1,11,13,15,27,28,29,30,391,777,1843,1855,1856,1857,1859],[0]),([0,2,3,4,76,152],[28,30,87,94,119,360,364,396,400,401,534,1603,1946],[0]),([0,1,2,3,14,50,152],[87,88,94,98,119,150,360,364,401,1123,1125,1127,1160,1164,1539,1951],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_22 = true := by decide +kernel
def v0Block7_23 : List NodeSpec := [([1,2,3,14,50,70,152],[88,98,115,119,160,183,502,1164,1539,1540,1545,1846,1951],[0,1]),([0,1,2,3,4,50,152,208],[87,90,99,104,107,115,183,534,1049,1950,1953,1954,1955],[0]),([0,1,2,3,4,50,70,275],[28,90,94,99,104,107,360,866,1517],[0]),([0,1,2,3,50,152,222],[27,28,87,88,98,119,360,364,549,866,1164,1603,1951,1957,1958,1959,1960,1961],[0]),([0,1,2,3,4,50,70,264],[28,30,88,90,98,107,160,182,791,1517,1557],[0]),([0,1,2,3,14,50,208],[88,94,98,193,791,1049,1124,1125,1127,1160,1164,1538,1546,1952,1953,1954,1968],[0]),([0,1,2,3,26,50,208],[28,87,99,193,357,358,363,366,841,843,847,1049,1546,1952,1953,1954,1968,1971],[0]),([1,2,3,14,50,70,208],[88,98,115,502,1164,1538,1540,1544,1545,1846,1952,1953],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_23 = true := by decide +kernel
def v0Block7_24 : List NodeSpec := [([0,1,2,3,4,50,70,276],[28,30,87,93,98,99,107,401,549,1517,1972],[0]),([0,1,2,3,4,50,208,260],[90,92,107,108,208,1049,1451,1953,1954,1973,1974],[0]),([0,1,2,3,4,50,70,273],[28,92,107,108,193,1517,1959,1975],[0]),([0,1,2,3,50,208,222],[28,88,98,107,115,193,549,866,1049,1164,1546,1952,1953,1954,1957,1958,1959,1960,1961,1968],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_24 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3 ++ v0Block7_4 ++ v0Block7_5 ++ v0Block7_6 ++ v0Block7_7 ++ v0Block7_8 ++ v0Block7_9 ++ v0Block7_10 ++ v0Block7_11 ++ v0Block7_12 ++ v0Block7_13 ++ v0Block7_14 ++ v0Block7_15 ++ v0Block7_16 ++ v0Block7_17 ++ v0Block7_18 ++ v0Block7_19 ++ v0Block7_20 ++ v0Block7_21 ++ v0Block7_22 ++ v0Block7_23 ++ v0Block7_24
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩,v0Test7_4⟩,v0Test7_5⟩,v0Test7_6⟩,v0Test7_7⟩,v0Test7_8⟩,v0Test7_9⟩,v0Test7_10⟩,v0Test7_11⟩,v0Test7_12⟩,v0Test7_13⟩,v0Test7_14⟩,v0Test7_15⟩,v0Test7_16⟩,v0Test7_17⟩,v0Test7_18⟩,v0Test7_19⟩,v0Test7_20⟩,v0Test7_21⟩,v0Test7_22⟩,v0Test7_23⟩,v0Test7_24⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,1,2,3,4,5,8,31],[0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[0]),([0,1,2,3,4,5,6,59],[0,1,2,3,4,26,32,33,34,39,40,41,42,43,44,45,46],[0]),([0,1,4,5,6,30,31],[13,14,26,33,38,47,48,49,50,51,52,53,54,55,56,57,58],[0]),([0,1,2,3,4,5,65],[0,1,2,13,15,27,28,29,30,32,33,34,36,53,71,72,73,74],[0]),([0,1,2,3,4,5,6,65],[0,1,2,3,4,13,32,33,34,42,45,71,72,73],[0]),([0,1,2,3,4,5,30,65],[1,13,15,31,32,33,36,67,68,69,70,71,72,73],[0]),([0,2,3,4,5,6,37],[0,8,11,14,16,26,52,75,78,79,80,81,82,83,95],[0]),([0,1,2,3,4,6,31,50],[3,18,19,22,42,45,53,76,77,86,88,90,92,93,96,97,98,99,105,106,107,108,120],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([0,1,2,3,4,5,67],[0,1,2,8,13,14,15,24,26,27,28,29,30,52,75,95,110,114,121,122,123],[0]),([0,1,3,4,5,38,62],[1,2,14,15,33,53,125,127,129,130,131,132,133,134,135,136],[0]),([0,1,2,3,4,5,86],[0,1,2,13,14,27,28,29,30,33,53,75,125,127,141,142,143,144,145],[0]),([0,1,3,4,5,40,62],[1,2,14,27,33,129,135,136,157,158,161,162,163,169],[0]),([0,1,2,3,6,40,50],[3,4,42,88,90,105,106,107,150,159,160,165,166,169,172,173,174,175,183,184],[0]),([0,1,2,3,4,5,90],[0,1,2,13,14,15,16,27,29,30,33,42,157,158,169,176,181,186,187],[0]),([0,1,2,3,4,50,62],[27,28,30,53,88,90,92,98,99,108,115,136,161,167,189,190,192,193,194],[0]),([0,2,3,4,6,50,77],[28,30,42,45,88,99,100,101,102,103,104,195,196,197],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([0,1,2,3,4,6,50,71],[3,4,28,30,42,45,88,90,93,98,99,105,106,107,115,119,151,199,200,201,202,203,204,205,206,207,208],[0]),([0,1,2,3,4,50,73],[27,29,30,42,45,88,90,92,98,99,107,108,115,116,117,118,119,209,210],[0]),([1,2,3,4,5,7,85],[0,2,11,14,188,216,217,218,219,220,221],[0]),([0,1,2,3,4,19,99],[0,11,28,30,38,213,221,228,231,232,233,234,235,236,237,238,239,240],[0]),([1,2,3,4,5,7,105],[0,2,11,13,222,242,245,246,247,248,249],[0]),([0,1,3,4,5,21,96],[0,1,11,14,222,242,248,249,250,251,252,253,254,255],[0]),([0,1,2,3,4,21,99],[0,28,30,221,232,234,235,238,239,240,242,258,260,261,262],[0]),([0,1,2,3,4,5,106],[0,1,11,13,14,15,16,27,28,29,30,242,245,248,249,263,264,265],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([0,2,3,4,5,7,59],[2,11,13,15,32,39,43,222,226,270,271,283,284,285],[0]),([0,1,4,5,7,30,31],[13,14,26,38,46,47,48,54,55,56,57,220,222,273,286,287,288,289],[0]),([0,1,3,4,5,30,96],[0,11,14,16,31,46,222,253,255,268,269,303,304,305],[0]),([0,1,2,3,4,30,99],[0,11,28,30,31,68,70,232,234,235,238,239,240,306,307,308],[0]),([0,1,2,3,4,5,114],[0,1,2,13,15,27,28,29,30,31,46,222,226,268,269,309,310,311],[0]),([0,1,2,3,4,31,99],[0,9,11,19,22,28,30,38,221,232,234,235,237,238,239,240,292,316,317,318,319],[0]),([0,1,2,3,4,5,108],[0,1,2,9,13,14,15,27,28,29,30,38,97,220,221,296,314,315,320,321,322,323],[0]),([0,1,2,3,4,5,7,108],[0,1,2,9,14,211,212,220,222,226,229,241,321,322],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([0,1,2,3,4,5,31,108],[0,8,9,13,15,18,19,21,22,24,26,97,220,296,314,315,320,321,322,323],[0]),([0,1,2,3,4,5,7,107],[0,1,2,46,211,212,220,229,241,314,324,325,326],[0]),([0,1,2,3,4,5,7,31],[0,1,2,9,11,14,18,21,46,211,212,220,222,229,241,312,313],[0]),([0,1,2,3,4,38,99],[0,11,28,30,38,124,138,140,232,234,235,238,239,240,319,331,332,333],[0]),([0,1,2,3,4,5,119],[0,1,2,13,14,27,28,29,30,38,46,124,222,314,329,330,334,335,336,337],[0]),([0,1,3,4,5,21,43],[1,2,7,11,14,254,342,345,346,347,348,349,350],[0]),([0,1,2,3,8,26,50],[5,6,20,27,28,87,88,99,183,349,353,354,357,358,359,360,361,362,363,364,365,366],[0]),([0,1,4,5,8,30,31],[7,10,13,14,26,38,47,48,50,54,55,56,57,58,273,349,370,371,375],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([0,1,2,3,4,5,129],[0,1,7,12,13,14,15,16,27,28,29,30,36,349,375,379,380,381,382,383],[0]),([0,2,3,4,5,8,31,35],[8,9,10,11,14,16,25,26,95,104,160,374,386,387,388,389,390,391],[0]),([0,2,3,4,5,8,37],[0,8,10,11,14,16,79,82,94,384,392,393,394,395],[0]),([0,2,3,4,5,8,31,37],[1,8,9,10,14,16,26,38,79,82,273,392,393,394,395,396,397],[0]),([0,1,2,3,4,8,31,50],[5,17,18,19,20,22,23,86,87,88,90,92,94,96,98,99,107,108,120,349,354,360,362,364,365,385,396,401,403],[0]),([0,1,2,3,4,5,8,31,50],[5,6,8,10,18,19,20,21,22,23,24,38,90,94,98,99,120,349,385,403],[0]),([0,1,2,3,4,8,31,51],[5,6,17,18,19,20,21,94,95,315,349,354,375,385,396,397,403,409,410,411,412,413,414,415,416,417,418,419,420,421],[0]),([0,1,2,3,4,5,8,31,53],[5,10,14,17,18,19,24,160,169,183,349,396],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Block8_6 : List NodeSpec := [([0,1,2,3,4,5,31,56],[2,10,11,13,15,18,19,21,22,24,25,26,38,119,183,273,384,396,423,424,425,426,427,428],[0]),([0,1,2,3,4,5,57],[0,1,10,13,15,24,25,27,28,29,30,377,384,403,404,429,430,431,432,433],[0]),([0,1,2,3,4,5,31,57],[2,8,9,10,13,15,18,19,21,22,24,26,377,384,397,404,429,430,431,432],[0]),([0,1,2,3,4,5,139],[0,1,7,13,14,15,25,27,28,29,30,127,349,375,384,436,437,438,439,440,441],[0]),([0,1,2,3,4,5,8,89],[0,1,2,5,6,7,10,11,13,16,20,23,25,28,129,171,354,384,444,445,446,447,448,449,450,451],[0]),([0,1,2,3,8,40,50],[5,6,20,87,88,90,107,165,166,172,174,175,183,184,354,360,362,365,401,443,452],[0]),([0,1,2,3,4,5,141],[0,1,7,14,15,16,20,25,27,29,30,158,455,458,459,460,461],[0]),([0,1,2,3,4,5,8,144],[0,1,2,5,6,7,11,13,16,20,23,25,28,30,119,129,384,475,476,477,478,479,480,481,482],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_6 = true := by decide +kernel
def v0Block8_7 : List NodeSpec := [([0,1,2,3,4,5,146],[0,1,7,14,15,16,20,23,27,28,29,30,119,473,484,485,486,487,488,489],[0]),([0,1,2,3,4,43,50],[27,28,30,88,90,92,98,99,108,115,190,193,349,360,362,491,492,494,495,496,497],[0]),([0,1,2,3,4,5,43,50],[2,7,14,27,28,29,30,38,88,90,92,98,99,108,119,190,345,349,350,362,490,491,492,495,496,498,499],[0]),([0,1,2,3,4,43,51],[27,28,29,349,350,411,412,413,415,418,419,420,491,492,497,500,501,502],[0]),([0,1,2,3,4,5,8,138],[0,1,2,5,6,7,10,11,12,13,14,15,16,20,23,24,25,155,273,349,384,431,470],[0]),([0,1,2,3,4,45,50],[27,28,30,87,90,92,94,98,108,119,362,364,510,511,513,514,515,516],[0]),([0,1,2,3,4,45,51],[27,28,29,94,411,415,418,419,420,502,510,511,512,516,517,518],[0]),([0,2,3,4,8,50,76],[20,23,28,30,88,99,119,182,398,399,400,519,520,521],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_7 = true := by decide +kernel
def v0Block8_8 : List NodeSpec := [([0,2,3,4,8,50,77],[20,23,28,30,87,88,99,100,101,104,119,195,396,522,523,524,525],[0]),([0,1,2,3,4,8,50,71],[5,6,20,23,28,30,87,88,90,98,99,107,119,120,151,199,200,201,204,206,208,362,365,526,529],[0]),([0,1,2,3,8,50,52],[5,6,20,27,87,88,98,119,349,354,362,365,396,401,530,531,532,533],[0]),([0,1,2,3,4,50,74],[27,29,87,90,92,94,98,107,108,116,119,360,364,396,534,535,536,537,538,539],[0]),([0,1,2,3,4,50,127],[20,23,27,29,30,88,90,92,94,98,99,107,108,119,405,406,407,408,540,541],[0]),([0,2,3,4,5,8,77],[0,11,20,23,28,30,38,99,100,101,195,522,523,524,525],[0]),([0,1,2,3,4,5,8,71],[0,1,2,5,6,10,11,12,14,23,25,26,28,30,107,119,151,199,200,201,204,206,362,384,526,529,542],[0]),([0,1,2,3,4,5,127],[0,1,13,14,15,16,20,23,27,29,30,98,119,405,406,407,408,540,541,543],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_8 = true := by decide +kernel
def v0Block8_9 : List NodeSpec := [([0,2,3,4,5,9,59],[2,13,15,32,39,43,46,283,284,285,554,555,556,558],[0]),([0,1,2,3,4,5,9,59],[0,1,2,26,32,39,41,43,44,550,551,554,555,556,558,561,562],[0]),([0,1,4,5,9,30,31],[13,14,26,46,47,48,54,55,56,57,288,289,554,563,564,565],[0]),([0,1,2,3,4,5,158],[0,1,13,15,27,28,29,30,31,32,268,269,554,558,570,571],[0]),([1,2,3,4,5,9,32],[2,9,11,14,16,26,97,565,574,575,576,577,578,579],[0]),([0,1,2,3,4,5,155],[0,1,8,9,13,14,15,27,28,29,30,97,315,565,579,580,581,582,583],[0]),([0,1,3,4,5,38,157],[0,1,14,15,124,125,129,329,554,586,587,588,589],[0]),([0,1,2,3,4,5,163],[0,1,13,14,27,28,29,30,124,125,329,330,554,579,590,591,592],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_9 = true := by decide +kernel
def v0Block8_10 : List NodeSpec := [([0,1,2,3,4,5,12,23],[0,1,2,11,13,14,15,16,26,38,46,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611],[0]),([0,1,3,4,5,10,132],[0,1,14,15,25,221,612,615,619,620,621,622,623,624,625],[0]),([0,1,2,3,4,5,172],[0,1,13,14,15,27,28,29,30,612,614,615,617,620,626,633,634,635],[0]),([0,1,2,3,4,5,10,172],[0,1,13,14,595,596,612,614,615,629,632,633,634,635],[0]),([0,1,2,3,4,5,22,172],[1,13,15,612,613,614,617,627,628,630,631,633,634,635,636],[0]),([0,2,3,4,5,23,95],[2,11,13,15,94,119,216,600,637,641,642,643,644,645],[0]),([0,1,3,4,5,10,165],[0,11,14,16,38,600,638,641,646,647,648,649,650,651,652],[0]),([0,1,2,3,4,5,174],[0,1,13,14,15,27,28,29,30,600,637,638,641,645,653,654,655,656,657,658],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_10 = true := by decide +kernel
def v0Block8_11 : List NodeSpec := [([0,2,3,4,5,24,95],[2,11,13,15,170,216,221,660,662,664,665,666,667,668],[0]),([0,1,2,3,4,5,175],[0,1,13,14,16,27,28,29,30,612,620,638,660,662,666,673,674,675,676],[0]),([0,1,2,4,5,25,159],[1,2,13,16,129,678,679,682,683,684,685,686,687,688,689],[0]),([0,1,2,3,4,5,178],[0,1,13,14,15,16,27,28,29,30,129,615,678,679,682,687,694,695,696,697,698],[0]),([0,1,2,3,4,5,177],[0,1,2,13,15,16,27,28,29,30,699,700,701,702,703,704,705,706],[0]),([0,2,3,4,5,22,123],[0,11,14,16,25,345,613,636,713,714,715,716],[0]),([0,1,2,4,5,22,180],[0,11,14,16,25,613,636,712,715,717,718,719,720],[0]),([0,1,2,3,4,5,182],[0,1,14,15,25,27,28,29,30,613,636,711,712,715,716,723,724,725],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_11 = true := by decide +kernel
def v0Block8_12 : List NodeSpec := [([0,1,2,3,4,5,183],[0,1,13,14,15,16,27,28,29,30,601,604,728,729,730,731,732,733,734,735],[0]),([0,1,2,3,4,5,11,183],[0,2,13,14,16,601,707,708,711,712,721,722,730,732,733],[0]),([0,1,2,3,4,5,23,183],[0,1,15,600,601,604,606,607,609,610,728,729,730,731,732,733,734,735],[0]),([0,1,2,3,4,5,11,179],[0,2,13,14,25,707,708,721,722,730,736],[0]),([0,1,2,3,4,5,11,23],[0,2,13,14,16,25,601,606,609,707,708,711,721,722,726,730],[0]),([0,1,2,3,4,5,184],[0,1,14,16,27,28,29,30,659,711,730,739,740,741,742,743,744,745],[0]),([0,2,3,4,5,25,123],[0,11,14,16,345,677,714,748,749,750,751],[0]),([0,1,2,3,4,5,185],[0,1,13,14,15,16,27,28,29,30,129,677,712,748,749,750,752,753,754,755],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_12 = true := by decide +kernel
def v0Block8_13 : List NodeSpec := [([0,1,2,3,4,5,181],[0,1,13,14,15,16,27,28,29,30,719,760,761,762,763,764,765,766,767],[0]),([0,1,2,3,4,5,186],[0,1,13,14,15,27,28,29,30,599,603,617,636,770,771,772,773,774,775],[0]),([0,1,3,4,5,12,23,63],[11,14,16,46,155,208,600,601,602,604,641,777,778,779,780,781],[0]),([0,1,3,4,5,12,23,165],[11,13,14,16,26,396,397,600,601,602,604,647,648,782,783,784,785],[0]),([0,1,2,3,4,12,23,50],[87,88,90,92,98,99,107,108,120,190,360,396,597,605,606,607,608,610,611,641,776,786,787,788,789,790,791,792],[0]),([0,1,2,3,4,5,12,23,50],[90,92,107,120,597,598,600,602,604,606,607,608,609,610,611,776,792],[0]),([0,1,2,3,4,12,23,51],[396,411,412,413,414,417,418,419,420,597,598,605,606,607,608,609,641,729,771,776,792,796,797,798,799,800,801],[0]),([0,1,2,3,4,5,23,170],[1,2,14,15,26,38,46,119,183,396,602,604,606,607,609,610,637,802,803,804,805,806,807],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_13 = true := by decide +kernel
def v0Block8_14 : List NodeSpec := [([0,1,2,3,4,5,171],[0,1,13,15,27,28,29,30,38,46,602,604,637,792,808,809,810,811,812,813,814],[0]),([0,1,2,3,4,5,23,171],[1,14,15,396,422,600,601,602,604,606,607,609,610,637,808,809,810,811,812,813],[0]),([0,1,2,3,4,12,24,50],[88,90,92,93,98,99,107,108,120,597,608,611,666,669,670,672,770,788,789,792,815,816,817,818],[0]),([0,1,2,3,4,5,190],[0,1,13,14,15,16,26,27,28,29,30,599,602,662,739,771,792,819,820,821,822,823],[0]),([0,1,2,3,4,5,191],[0,1,13,14,16,27,28,29,30,129,603,678,748,770,826,827,828,829,830,831,832],[0]),([0,1,2,3,4,5,26,166],[1,2,11,14,16,27,28,129,191,351,352,355,366,367,603,834,835,836,837,838,839,840,846,847,848],[0]),([0,1,2,3,4,5,12,126],[0,2,11,13,14,16,28,46,170,356,597,598,599,602,611,770,849,850,851,852,853,854,855,856],[0]),([0,1,2,3,12,26,50],[28,87,88,93,99,107,183,357,358,360,361,363,366,597,598,608,770,788,789,791,833,843,847,857],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_14 = true := by decide +kernel
def v0Block8_15 : List NodeSpec := [([0,1,2,3,4,5,193],[0,1,13,15,16,27,29,30,38,46,352,608,834,862,865,867,868,869,870],[0]),([0,1,2,3,4,5,12,195],[0,1,2,13,14,16,26,28,46,170,597,598,599,602,608,611,876,877,878,879,880,881,882,883],[0]),([0,1,2,3,4,5,196],[0,1,13,14,15,16,26,27,28,29,30,599,608,873,875,886,887,888,889,890],[0]),([0,1,2,3,4,5,12,198],[0,1,2,13,14,16,26,28,30,46,119,170,597,598,599,602,608,611,904,905,906,907,908,909,910],[0]),([0,1,2,3,4,5,199],[0,13,14,15,16,27,28,29,30,119,599,608,611,901,903,912,913,914,915,916],[0]),([0,1,2,3,4,50,106],[27,28,30,87,88,90,92,93,94,98,99,107,108,115,119,248,249,263,364,918,920,921,922],[0]),([0,1,2,3,4,5,50,106],[2,11,14,26,27,28,29,30,87,88,90,92,98,99,107,108,119,221,242,245,248,249,263,264,265,364,917,918,920,921,922],[0]),([0,1,2,3,4,51,106],[27,28,29,94,248,249,263,264,411,412,413,414,417,418,419,420,502,917,923,924,925,926],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_15 = true := by decide +kernel
def v0Block8_16 : List NodeSpec := [([0,1,2,3,4,5,12,189],[0,1,2,13,14,15,16,26,46,104,182,597,598,599,602,603,604,608,611,637,771,792,811,930],[0]),([0,1,2,3,4,5,12,201],[0,2,11,13,14,15,28,38,46,597,598,599,602,603,608,611,945,946,947,948,949,954,955,956],[0]),([0,1,2,3,12,47,50],[88,92,107,108,183,193,364,597,598,608,789,791,943,957,958,959,960,961,962,969],[0]),([0,1,2,3,4,5,202],[0,1,11,13,14,16,27,29,30,46,603,608,940,944,966,971,972,973],[0]),([0,1,2,3,4,5,12,204],[0,2,11,13,14,15,28,30,104,119,597,598,599,603,608,611,987,988,989,990,991,992,993,994],[0]),([0,1,2,3,4,5,205],[0,1,11,13,14,27,28,29,30,119,603,608,611,982,986,996,997,998,999,1000],[0]),([0,1,2,3,4,5,192],[0,1,2,11,13,14,16,27,28,29,30,46,94,129,678,748,827,832,1001,1002],[0]),([0,1,2,3,4,50,166],[27,28,30,88,90,92,94,98,99,107,115,205,838,842,844,845,846,848],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_16 = true := by decide +kernel
def v0Block8_17 : List NodeSpec := [([0,1,2,3,4,5,50,166],[2,14,16,27,28,29,30,88,90,92,94,98,99,107,119,191,603,836,837,838,839,840,842,844,845,846,848,897],[0]),([0,1,2,3,4,51,166],[27,28,29,94,411,412,413,417,418,420,502,838,846,1004,1005,1006],[0]),([0,1,2,3,4,5,12,188],[0,1,2,11,13,14,15,16,26,46,597,598,599,602,603,604,608,611,637,770,808,814,939],[0]),([0,1,2,3,4,5,118],[0,1,2,11,14,16,27,28,29,30,94,119,1015,1016,1017,1018,1019],[0]),([0,1,2,3,4,33,50],[27,28,30,90,92,94,96,98,99,119,183,1013,1014,1020,1021,1022],[0]),([0,1,2,3,4,33,51],[27,28,29,94,410,411,413,418,420,502,1013,1014,1023,1024],[0]),([0,1,2,3,4,12,50,76],[28,30,88,90,93,98,99,107,119,151,205,400,519,597,598,608,611,771,788,789,792,1025,1026,1027,1028,1029],[0]),([0,1,2,3,4,12,50,77],[28,30,87,88,90,94,98,99,100,101,104,107,119,151,396,597,598,608,611,788,789,1003,1030,1031,1032,1033],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_17 = true := by decide +kernel
def v0Block8_18 : List NodeSpec := [([0,1,3,4,12,50,71],[28,30,88,90,93,107,119,190,199,201,608,611,1034,1035,1036],[0]),([0,1,2,3,4,12,50,72],[28,30,88,90,92,98,107,108,119,396,597,598,608,611,788,789,918,1037,1038,1039,1040,1041,1042,1043,1044],[0]),([0,1,2,3,12,50,168],[27,90,93,98,119,169,190,597,598,608,770,789,791,1045,1046,1047,1048],[0]),([0,1,2,3,4,50,91],[27,29,90,92,93,94,98,99,108,119,190,199,1049,1050,1051,1052,1053,1054],[0]),([0,1,2,3,4,50,187],[27,29,30,88,90,92,94,98,99,107,108,119,608,611,793,794,795,1055,1056],[0]),([0,1,2,3,4,5,12,77],[0,2,11,13,14,28,30,99,100,101,104,119,597,598,602,603,611,897,1003,1030,1031,1032,1033,1057],[0]),([0,1,2,3,4,5,12,72],[0,2,13,14,16,28,30,38,46,108,119,170,597,598,599,602,611,789,918,1037,1038,1039,1040,1041,1042,1043,1058],[0]),([0,1,2,3,4,5,187],[0,1,11,13,15,16,27,29,30,90,98,119,611,793,794,795,1055,1056,1059],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_18 = true := by decide +kernel
def v0Block8_19 : List NodeSpec := [([0,1,3,4,5,13,132],[1,2,14,15,25,619,621,622,623,624,625,1069,1070,1071,1072,1073],[0]),([0,1,2,3,4,5,211],[0,1,13,15,27,28,29,30,613,614,715,716,1069,1070,1076,1077],[0]),([1,2,3,4,5,13,164],[2,11,14,16,38,601,728,729,1080,1081,1082,1083,1084,1085],[0]),([0,1,2,3,4,5,213],[0,1,13,14,15,16,27,28,29,30,600,601,728,729,1085,1086,1087,1088,1089],[0]),([0,1,2,3,4,5,214],[0,1,13,16,27,28,29,30,659,660,740,745,1069,1085,1092,1093,1094],[0]),([0,1,2,4,5,25,210],[0,1,13,16,25,677,679,749,750,1070,1097,1098,1099,1100],[0]),([0,1,2,3,4,5,215],[0,1,13,15,16,27,28,29,30,129,677,679,749,750,1070,1101,1102,1103],[0]),([0,1,2,3,4,5,149],[0,1,11,13,15,16,27,28,29,30,129,1106,1107,1108],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_19 = true := by decide +kernel
def v0Block8_20 : List NodeSpec := [([0,1,3,4,5,14,19,31],[8,14,169,225,273,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1136,1137],[0]),([0,1,2,3,4,5,19,216],[0,1,11,13,14,16,28,129,213,227,228,230,236,756,918,1113,1118,1119,1142,1143,1144,1145,1146,1147,1148,1149,1150],[0]),([0,1,2,3,4,5,14,36],[0,2,8,11,14,16,27,28,94,1109,1117,1151,1152,1153,1154,1155,1157,1163,1164,1165],[0]),([0,1,2,3,4,5,14,102],[0,2,11,14,16,27,28,221,225,918,1109,1111,1112,1113,1117,1155,1164,1166,1167,1168,1169,1171,1174,1175],[0]),([0,1,2,3,14,19,50],[87,88,94,98,107,120,155,227,228,230,918,1110,1113,1123,1124,1125,1126,1127,1164,1176,1177],[0]),([0,1,2,3,4,5,217],[0,1,13,14,15,16,27,28,29,30,94,213,228,1117,1130,1140,1141,1179,1181,1182],[0]),([0,1,2,3,4,5,14,217],[0,2,14,27,28,213,1109,1111,1112,1117,1119,1155,1164,1179,1182],[0]),([0,1,2,3,4,5,19,217],[0,1,13,213,225,227,228,230,236,918,1117,1118,1130,1140,1141,1179,1181,1182],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_20 = true := by decide +kernel
def v0Block8_21 : List NodeSpec := [([0,1,2,3,4,5,14,223],[2,25,27,28,213,1109,1117,1119,1155,1164,1183],[0]),([0,1,2,3,4,5,14,173],[0,1,2,14,16,25,27,28,104,191,600,641,1109,1111,1112,1117,1155,1164,1189,1190,1193,1194],[0]),([0,1,2,3,14,20,50],[88,98,107,155,160,401,1123,1124,1125,1127,1164,1185,1186,1187,1195,1196,1197,1204],[0]),([0,1,2,3,4,5,231],[0,1,14,15,16,25,27,28,29,30,1111,1117,1184,1187,1199,1203,1206,1207],[0]),([0,1,2,3,4,5,31,151],[0,5,9,11,13,14,15,16,18,19,21,22,25,28,38,273,349,354,544,1208,1209,1214],[0]),([0,1,2,3,50,151],[5,27,28,87,88,107,108,349,354,401,530],[0]),([0,1,2,3,4,5,14,31,35],[8,9,14,16,18,19,94,387,619,621,1111,1112,1117,1119,1155,1218],[0]),([0,1,2,3,4,5,14,37],[0,2,8,11,14,16,26,27,28,79,94,1109,1111,1112,1117,1119,1155,1164,1231,1232,1233,1234,1237,1238],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_21 = true := by decide +kernel
def v0Block8_22 : List NodeSpec := [([0,1,2,3,4,5,14,31,37],[8,9,14,16,26,38,79,1111,1112,1117,1119,1155,1232,1233,1239],[0]),([0,1,2,3,14,31,50],[18,19,21,88,96,98,107,108,120,155,939,1123,1124,1125,1127,1160,1164,1215,1240],[0,1]),([0,1,2,3,4,5,220],[0,1,9,11,13,14,15,19,27,28,29,30,1117,1155,1228,1229,1230,1242],[0]),([0,1,2,3,4,5,14,220],[0,2,9,14,27,28,94,1109,1111,1112,1117,1119,1164,1230,1242],[0]),([0,1,2,3,4,5,31,220],[0,8,9,13,15,18,19,21,22,38,1117,1155,1228,1229,1230,1242,1243,1244],[0]),([0,1,2,3,4,5,14,221],[2,9,27,28,46,94,1109,1111,1117,1155,1164,1245,1246],[0]),([0,1,2,3,4,5,230],[0,1,11,13,14,15,16,27,28,29,30,46,94,1247,1248,1249,1250],[0]),([0,1,3,4,5,15,19,31],[8,14,225,1113,1114,1115,1116,1118,1120,1136,1137,1252,1253,1254,1256,1257],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_22 = true := by decide +kernel
def v0Block8_23 : List NodeSpec := [([0,1,2,3,4,5,15,36],[0,2,8,14,16,27,28,94,150,1151,1152,1153,1154,1157,1163,1165,1251,1254,1258,1259,1260],[0]),([0,1,2,3,4,5,15,102],[0,2,14,16,27,28,150,225,1113,1166,1167,1168,1169,1171,1174,1175,1251,1252,1253,1254,1259,1260,1261,1262],[0]),([0,1,2,3,4,5,15,173],[0,1,2,14,16,25,27,28,38,104,150,191,600,641,1189,1190,1193,1251,1252,1253,1254,1259,1260],[0]),([0,1,2,3,4,5,15,31,35],[8,9,14,19,24,94,97,619,1252,1253,1254,1257,1259,1267,1268,1269],[0]),([0,1,2,3,4,5,15,37],[0,2,8,14,16,27,28,79,82,85,150,1231,1232,1233,1234,1237,1238,1251,1252,1253,1254,1257,1259,1260],[0]),([0,1,2,3,4,5,15,31,37],[14,19,85,97,1231,1234,1239,1252,1253,1254,1257,1259],[0]),([0,1,3,4,5,16,19,31],[8,14,95,225,866,1114,1115,1118,1120,1136,1137,1272,1273,1274,1275],[0]),([0,1,2,3,4,5,19,241],[0,1,11,13,14,16,28,30,129,213,227,228,230,236,756,919,1118,1275,1276,1277,1278,1279,1280,1281,1282,1283],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_23 = true := by decide +kernel
def v0Block8_24 : List NodeSpec := [([0,1,2,3,4,5,16,36],[0,2,8,14,16,28,29,30,95,549,1151,1152,1153,1154,1157,1163,1165,1270,1274,1284,1285],[0]),([0,1,2,3,4,5,16,102],[0,2,14,16,28,29,30,221,225,1166,1167,1168,1169,1171,1174,1175,1270,1272,1273,1274,1284,1285,1286],[0]),([0,1,2,3,4,5,242],[0,1,13,14,15,16,27,28,29,30,213,228,236,1274,1285,1287,1288,1289,1290,1291,1292],[0]),([0,1,2,3,4,5,19,242],[0,1,13,213,225,227,228,230,236,919,1118,1274,1287,1288,1289,1290,1292,1293],[0]),([0,1,2,3,4,5,31,154],[0,6,9,11,13,14,15,16,18,19,21,22,25,28,30,38,95,375,397,468,546,1294,1295,1296],[0]),([0,1,2,3,4,5,16,37],[0,2,8,11,14,16,26,28,29,30,79,95,549,1231,1232,1233,1234,1237,1238,1270,1272,1273,1274,1275,1284,1285],[0]),([0,1,2,3,4,5,243],[0,1,9,11,13,14,15,19,22,27,28,29,30,1274,1284,1285,1298,1299,1300,1301,1302],[0]),([0,1,2,3,4,5,31,243],[0,8,9,13,15,18,19,21,22,38,397,1274,1284,1298,1299,1300,1301,1302,1303,1304],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_24 = true := by decide +kernel
def v0Block8_25 : List NodeSpec := [([0,1,2,3,4,5,244],[0,1,11,13,14,15,16,27,28,29,30,771,1305,1306,1307,1308,1309,1310],[0]),([0,1,3,4,5,17,19,31],[8,14,95,225,1114,1115,1118,1120,1136,1137,1312,1313,1314,1316,1317],[0]),([0,1,2,3,4,5,17,36],[0,2,8,14,16,28,29,30,240,549,1151,1152,1153,1154,1157,1163,1165,1311,1314,1318,1319],[0]),([0,1,2,3,4,5,17,102],[0,2,14,16,28,29,30,225,240,1166,1167,1168,1169,1171,1174,1175,1261,1286,1311,1312,1313,1314,1319,1320],[0]),([0,1,2,3,4,5,17,37],[0,2,8,14,16,28,29,30,79,82,240,1231,1232,1233,1234,1237,1238,1311,1312,1313,1314,1317,1319,1322],[0]),([0,1,2,4,5,133,148],[1,13,16,25,38,104,160,777,1218,1327,1328,1329,1330,1334,1335],[0]),([0,1,2,4,5,133,245],[1,13,16,25,104,160,1218,1330,1334,1335,1336,1337,1338,1339,1340,1341],[0]),([0,1,2,3,4,5,23,85],[1,2,11,13,14,15,16,33,94,188,216,221,600,601,604,606,607,609,610,637,642,668,756,777,1344,1345],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_25 = true := by decide +kernel
def v0Block8_26 : List NodeSpec := [([0,1,2,3,4,5,25,85],[1,2,11,13,14,15,16,33,94,129,188,216,668,677,678,679,690,691,692,693,748,1344,1345,1346,1347],[0]),([0,1,2,3,4,50,85],[27,28,30,88,90,92,94,98,99,107,108,119,167,183,192,218,219,1344,1348],[0]),([0,1,2,3,4,51,85],[27,28,29,218,219,411,412,413,417,418,419,420,502,668,1344,1345,1349,1350,1351],[0]),([0,1,3,4,5,19,38,85],[13,14,33,38,53,125,130,216,221,225,1118,1352,1353,1354,1355,1356,1357,1358],[0]),([0,1,2,3,4,5,64,85],[0,2,11,14,15,16,32,33,119,183,188,216,221,391,918,1044,1344,1345,1346,1359,1360,1361,1365,1366,1367],[0,1]),([0,1,2,3,4,5,85,102],[0,2,11,14,15,16,33,119,188,216,221,225,777,918,1166,1167,1168,1169,1171,1174,1175,1261,1344,1345],[0]),([0,1,2,3,4,5,19,97],[0,2,11,14,15,16,119,129,151,183,213,221,225,227,228,230,236,339,1118,1362,1368,1369,1370,1371,1372],[0,1]),([0,1,2,3,4,5,19,85,97],[14,188,213,225,339,777,1118,1362,1368],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_26 = true := by decide +kernel
def v0Block8_27 : List NodeSpec := [([0,1,2,3,4,19,50,85],[53,87,88,90,99,107,119,151,167,183,192,218,223,224,227,228,236,364,918,1126,1176,1344,1348],[0]),([0,1,2,3,4,5,19,50,85],[14,88,90,119,183,213,218,219,224,227,228,230,236,339],[0]),([0,1,2,3,4,19,51,85],[53,151,218,219,223,224,227,228,230,412,413,417,418,668,918,1344,1345,1349,1350,1351,1380,1381,1382],[0]),([0,1,2,3,4,5,19,85,98],[14,183,188,218,227,228,339,1344,1383,1384],[0]),([0,1,2,3,4,5,19,85,100],[14,119,188,219,230,236,339,1345,1385,1386],[0]),([0,1,2,3,4,5,85,101],[0,1,14,188,339,1344,1345,1387,1388,1389,1390,1391,1392,1393],[0]),([0,1,3,4,5,19,38,101],[13,14,46,125,225,1118,1352,1353,1355,1356,1357,1358,1389,1390,1391,1394,1395,1396],[0]),([0,1,2,3,4,5,101,102],[0,11,14,16,221,225,339,1166,1167,1168,1169,1171,1174,1175,1262,1387,1388,1389,1390,1391,1392,1393],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_27 = true := by decide +kernel
def v0Block8_28 : List NodeSpec := [([0,1,2,3,4,5,19,265],[0,1,11,13,14,15,16,129,151,213,221,223,225,227,228,230,236,391,756,897,1118,1391,1397,1398,1399,1400,1401],[0]),([0,1,2,3,4,5,101,103],[0,14,27,28,94,155,223,227,339,1387,1388,1389,1390,1391,1392,1393,1402,1403,1404,1405,1406,1407],[0]),([0,1,2,3,4,5,101,104],[0,14,28,29,30,182,224,230,339,549,1387,1388,1391,1392,1393,1408,1409,1410,1411,1412],[0]),([0,1,4,5,19,23,31],[1,8,13,15,95,225,273,600,604,1116,1118,1415,1416],[0]),([0,1,2,3,4,5,19,176],[1,2,11,13,14,15,46,129,213,225,227,228,230,236,339,677,1113,1118,1419,1420,1421,1422,1423,1424,1425],[0]),([0,1,4,5,19,25,31],[1,8,13,15,26,95,225,679,748,1113,1426,1427],[0]),([0,1,2,4,5,25,102],[1,11,14,16,129,225,748,1113,1168,1286,1428,1429,1430],[0]),([0,1,2,3,4,5,19,124],[1,2,11,13,14,27,28,46,213,221,225,227,228,230,236,339,351,847,1118,1432,1433,1434,1435,1436,1437,1438,1439,1440],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_28 = true := by decide +kernel
def v0Block8_29 : List NodeSpec := [([0,1,2,3,19,26,50],[27,28,87,99,107,155,183,223,227,228,230,357,361,363,364,366,843,1113,1126,1176,1431,1441],[0]),([0,1,3,4,19,31,50],[86,90,99,107,108,364,1113,1114,1116,1126,1136,1137,1256,1449],[0]),([0,1,3,4,5,19,31,50],[8,14,90,95,99,107,108,169,225,391,1113,1114,1115,1118,1120,1126,1136,1137],[0]),([0,1,3,4,19,31,51],[95,409,413,417,418,419,1113,1114,1136,1256,1382,1452],[0]),([0,1,3,4,5,19,257],[1,13,14,38,155,470,1118,1352,1453,1454,1455,1456,1457],[0]),([0,1,2,3,4,5,19,200],[1,2,11,13,14,15,28,213,221,225,227,228,230,236,339,756,941,1118,1460,1461,1462,1463,1464,1465,1466],[0]),([0,1,2,3,19,47,50],[87,92,107,108,183,223,227,228,230,364,958,959,961,962,969,1126,1176,1459,1467],[0]),([0,1,2,3,4,5,269],[0,1,2,13,14,16,27,29,30,221,225,228,944,1469,1472,1477,1478,1479],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_29 = true := by decide +kernel
def v0Block8_30 : List NodeSpec := [([0,1,2,3,4,5,19,203],[1,2,11,13,14,15,28,30,213,221,225,227,228,230,236,339,756,983,1482,1483,1484,1485,1486,1487],[0]),([0,2,3,4,5,19,204],[11,13,15,30,225,228,236,987,988,990,1488,1489,1490,1491],[0]),([0,1,2,3,4,5,270],[0,1,2,13,14,27,28,29,30,221,225,228,236,986,1492,1493,1494,1495,1496,1497],[0]),([0,1,2,3,4,5,19,258],[0,1,2,11,13,14,15,16,119,183,213,221,225,227,228,230,236,339,756,1113,1118,1499,1500,1501,1502,1503],[0]),([1,2,3,4,5,225],[2,11,14,16,119,1504,1505,1506,1507,1508,1509],[0]),([0,1,2,3,4,5,37],[0,1,2,8,11,13,14,15,27,28,29,30,79,1231,1232,1233,1237],[0]),([0,1,2,3,4,36,50],[27,28,30,86,87,88,90,92,94,98,115,1151,1158,1159,1163,1165,1258],[0]),([0,1,2,3,4,5,36,50],[8,14,16,27,28,29,30,88,90,92,94,95,98,115,119,391,1151,1152,1153,1154,1157,1158,1159,1163,1165],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_30 = true := by decide +kernel
def v0Block8_31 : List NodeSpec := [([0,1,2,3,4,36,51],[27,28,29,94,95,409,411,412,418,420,502,1151,1163,1258,1525,1526],[0]),([0,1,2,3,4,50,102],[27,28,30,88,90,92,98,99,107,115,364,1113,1167,1172,1173,1174,1175,1262,1532],[0]),([0,1,2,3,4,5,50,102],[14,16,27,28,29,30,88,90,92,98,99,107,115,221,225,777,1113,1166,1167,1168,1169,1171,1172,1173,1174,1175,1286],[0]),([0,1,2,3,4,51,102],[27,28,29,411,412,413,417,418,420,502,1113,1167,1174,1262,1286,1533,1534,1535],[0]),([0,1,2,3,4,19,50,70],[28,30,87,88,90,94,98,99,107,115,151,223,227,228,230,236,1126,1176,1450,1451,1517,1536,1537,1544,1547],[0]),([0,1,2,3,4,19,50,72],[28,30,87,90,92,99,107,108,115,119,151,227,228,230,236,918,1037,1038,1041,1042,1044,1113,1126,1176,1449,1560,1564],[0]),([0,1,2,3,19,50,103],[27,87,90,107,155,183,223,227,228,230,918,1113,1126,1176,1406,1407,1565,1566],[0]),([0,1,2,3,4,50,224],[27,29,30,88,90,92,94,98,99,107,108,115,120,228,236,1375,1378,1442,1446,1548,1571],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_31 = true := by decide +kernel
def v0Block8_32 : List NodeSpec := [([0,1,2,3,4,19,50,224],[30,87,90,99,107,151,227,228,230,236,918,1126,1176,1375,1378,1442,1446,1548,1571,1574],[0]),([0,1,2,3,4,50,79],[27,29,87,88,90,92,94,98,108,115,918,1030,1575,1576,1577,1578,1579,1580,1581],[0]),([0,1,2,3,4,5,19,70],[1,2,11,13,14,28,30,88,223,225,227,228,230,236,339,391,777,1118,1176,1450,1451,1517,1536,1537,1544,1547,1582],[0]),([0,1,2,3,4,5,19,72],[1,11,13,14,16,28,30,108,119,129,213,227,230,236,339,918,1037,1038,1041,1042,1044,1058,1113,1118,1126,1560,1564],[0]),([0,1,2,3,4,5,224],[0,1,2,13,15,16,27,29,30,90,115,120,228,236,1375,1378,1442,1446,1548,1571,1583],[0]),([0,1,2,3,4,5,19,224],[1,13,30,90,213,225,227,228,230,236,339,918,1118,1375,1378,1442,1446,1548,1571,1574],[0]),([0,1,2,3,4,50,122],[27,28,30,88,90,92,98,99,108,119,183,456,1584,1585,1586,1587],[0]),([0,1,2,3,4,5,20,200],[1,2,11,13,14,15,28,38,756,941,1184,1185,1187,1188,1204,1205,1263,1461,1462,1463,1464,1465,1466,1588,1592,1593],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_32 = true := by decide +kernel
def v0Block8_33 : List NodeSpec := [([0,1,2,3,20,47,50],[92,107,108,155,160,183,193,360,958,959,961,962,969,1185,1187,1195,1197,1204,1591,1594],[0]),([0,1,2,3,4,5,278],[0,1,2,13,14,15,16,27,29,30,38,944,945,1187,1188,1598,1599,1600,1601],[0]),([0,1,2,3,4,50,173],[27,28,30,88,90,92,98,99,104,107,115,182,403,641,1189,1191,1192],[0]),([0,1,2,3,4,20,50,70],[28,30,88,90,98,99,104,107,205,396,1185,1187,1195,1197,1204,1205,1450,1451,1517,1537,1544,1602,1604],[0]),([0,1,2,3,4,20,50,72],[28,30,90,92,99,104,107,108,119,205,1037,1038,1041,1042,1044,1185,1187,1195,1197,1204,1205,1590,1607,1608,1609],[0]),([0,1,2,3,4,50,232],[27,29,30,88,90,92,98,99,104,108,120,1187,1205,1610,1611,1612,1613,1614],[0]),([0,1,2,3,4,5,25,105],[1,2,11,13,15,16,26,129,242,245,677,678,679,682,690,691,692,693,748,1615,1616,1617,1618,1619,1620],[0]),([0,1,4,5,21,25,31],[1,8,13,15,26,95,256,273,679,682,748,1623,1624],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_33 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_33 = true := by decide +kernel
def v0Block8_34 : List NodeSpec := [([0,1,3,4,5,21,68],[1,8,11,13,14,15,95,256,1232,1239],[0]),([0,1,3,4,5,21,31,32],[8,13,14,26,254,256,273,574,684,1625,1626,1627,1628,1629,1630,1631],[0]),([0,1,3,4,5,21,31,34],[8,13,14,26,46,254,256,273,1625,1626,1628,1630,1631,1633,1634,1635,1636,1637,1638],[0]),([0,1,3,4,5,31,280],[8,13,14,15,26,155,254,470,1639,1640,1641,1642,1643],[0]),([0,1,2,3,4,5,31,124],[2,8,9,11,13,14,15,16,18,19,21,22,24,28,38,97,221,351,391,1433,1435,1436,1437,1438,1439,1440,1644,1645],[0]),([0,1,2,3,4,5,26,31,32],[8,9,14,18,19,24,38,351,834,1629,1650],[0]),([0,1,2,3,26,31,50],[18,19,21,28,86,87,93,96,97,99,107,108,155,183,357,360,361,363,364,366,841,843,847,939,1647,1654],[0]),([0,1,2,3,4,5,282],[0,1,2,13,15,19,27,29,30,38,221,834,835,847,1652,1653,1655,1660,1661,1673,1674,1675],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_34 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_34 = true := by decide +kernel
def v0Block8_35 : List NodeSpec := [([0,1,2,3,4,5,31,282],[8,9,13,15,18,19,21,22,24,26,28,834,835,1652,1653,1655,1660,1661,1673,1674,1675],[0]),([0,1,2,3,4,5,31,150],[1,2,5,8,9,13,14,15,16,18,19,21,22,24,25,26,28,349,354,545,1209,1681],[0]),([0,1,2,3,4,5,286],[0,1,2,8,13,14,15,19,26,27,28,29,30,875,1682,1684,1685,1686,1687,1688],[0]),([0,1,2,3,4,5,31,153],[1,2,6,8,9,13,14,15,16,18,19,21,22,24,25,26,28,30,375,468,547,1295,1695],[0]),([0,1,2,3,4,5,287],[0,2,8,13,14,15,19,22,26,27,28,29,30,903,1696,1698,1699,1700,1701,1702],[0]),([0,1,2,3,4,5,117],[0,2,11,13,15,27,28,29,30,222,226,311,1709,1710,1711,1712,1713,1714],[0]),([0,1,2,3,4,5,59,60],[0,2,11,13,15,32,39,41,43,44,284,1715,1716,1717,1718,1723,1724,1725],[0]),([0,1,2,3,4,5,59,61],[0,2,11,13,15,32,39,41,43,44,46,283,284,1726,1727,1728,1729,1730,1731,1732],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_35 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_35 = true := by decide +kernel
def v0Block8_36 : List NodeSpec := [([0,1,4,5,31,59],[13,59,65,155,273,277,470,781,1720],[0]),([0,1,4,5,30,31,32],[13,14,26,38,47,48,50,54,55,56,57,1627,1629,1742,1743,1744],[0]),([0,1,4,5,30,31,34],[13,14,26,38,46,47,48,54,55,56,57,288,289,1634,1752,1753],[0]),([0,1,4,5,30,31,35],[13,14,26,47,48,54,55,56,57,58,619,621,1754,1755],[0]),([0,1,4,5,30,31,37],[13,14,26,38,47,48,54,55,56,57,58,273,1232,1239,1735,1758,1759],[0]),([0,1,4,5,31,66],[13,14,26,155,170,300,301,470],[0]),([0,1,2,3,4,5,115],[0,2,11,14,16,27,28,29,30,38,94,119,220,221,314,320,1773,1774,1775,1776],[0]),([0,1,2,3,4,32,50],[27,28,30,88,90,92,94,96,97,98,99,107,108,119,183,1771,1772,1777,1778,1779],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_36 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_36 = true := by decide +kernel
def v0Block8_37 : List NodeSpec := [([0,1,2,3,4,32,51],[27,28,29,94,97,410,411,412,413,417,418,419,420,502,1771,1772,1780,1781],[0]),([0,1,2,3,4,5,32,35],[0,1,2,9,14,16,26,386,387,574,621,684,1218,1267,1268,1627,1650,1746,1771,1772,1779,1782,1784,1785,1786],[0]),([0,1,2,3,4,5,32,37],[0,1,2,8,9,11,14,16,26,79,82,397,574,684,1231,1232,1233,1234,1237,1238,1627,1650,1771,1772,1779],[0]),([0,1,2,3,4,5,31,115],[0,1,2,8,9,11,14,16,18,19,21,22,24,26,38,119,183,220,273,314,320,396,1773,1774,1776],[0]),([0,1,2,3,4,5,31,32,115],[8,9,14,24,220,574,1772,1773],[0]),([0,1,2,3,4,31,32,50],[18,19,22,86,88,90,92,93,96,97,107,108,183,396,688,1629,1771,1772,1777,1778,1779],[0]),([0,1,2,3,4,5,31,32,50],[9,14,18,19,21,22,24,88,90,1629,1650,1771,1772,1779],[0]),([0,1,2,3,4,31,32,51],[18,19,21,97,315,396,397,409,410,412,417,418,419,420,688,1629,1771,1772,1780,1781,1784],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_37 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_37 = true := by decide +kernel
def v0Block8_38 : List NodeSpec := [([0,1,2,3,4,5,31,32,160],[9,14,16,18,19,1629,1650,1771,1800,1801],[0]),([0,1,2,3,4,5,31,32,161],[9,21,22,1744,1772,1779,1802,1803],[0]),([0,1,2,3,4,5,32,34],[0,9,13,14,24,1633,1634,1635,1771,1772,1804,1805,1806,1807],[0]),([0,1,2,3,4,5,34,37],[0,2,8,11,14,16,24,26,79,85,1231,1232,1233,1234,1237,1238,1633,1634,1635,1804,1805,1806,1807],[0]),([0,1,2,3,4,5,31,130],[0,1,2,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,38,97,150,240,273,384,391,396,397,429],[0]),([0,1,2,3,4,5,34,53],[0,14,16,18,24,27,28,97,155,169,1633,1634,1635,1804,1805,1806,1807,1808,1809,1810,1811,1812,1813],[0]),([0,1,2,3,4,5,34,55],[0,14,16,21,24,28,29,30,315,470,866,1633,1804,1805,1806,1807,1814,1815,1816,1817,1818],[0]),([0,1,2,3,4,5,31,128],[0,1,2,8,9,13,14,15,16,18,19,21,22,24,25,26,95,119,183,387,1756,1757,1819,1820,1821],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_38 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_38 = true := by decide +kernel
def v0Block8_39 : List NodeSpec := [([0,1,2,3,4,31,35,50],[18,19,22,86,90,92,93,94,96,99,107,108,160,619,1219,1220,1267,1269,1785,1786],[0]),([0,1,2,3,4,37,50],[27,28,30,85,86,87,88,90,92,93,94,98,99,107,108,115,1231,1235,1236,1237,1238],[0]),([0,1,2,3,4,5,37,50],[8,11,14,16,26,27,28,29,30,79,88,90,92,94,95,98,99,107,108,115,1231,1232,1233,1234,1235,1236,1237,1238],[0]),([0,1,2,3,4,37,51],[27,28,29,85,94,95,409,411,412,413,414,417,418,419,420,502,926,1231,1237,1831,1832],[0]),([0,1,2,3,4,31,37,50],[18,19,22,85,86,90,92,93,96,99,107,108,396,1231,1235,1236,1237,1238,1239],[0]),([0,1,2,3,4,5,37,53],[1,8,11,14,16,18,26,27,28,79,155,169,183,396,1231,1232,1233,1234,1237,1238,1808,1809,1810,1811,1812,1813],[0]),([0,1,2,3,4,31,50,70],[18,19,21,22,28,30,86,88,90,92,96,97,98,107,108,115,396,1450,1451,1517,1537,1544,1837,1838,1842],[0,1]),([0,1,2,3,4,31,50,76],[18,19,21,22,28,30,86,90,92,93,95,96,99,107,108,115,119,397,519,1025,1027,1028,1841,1862,1867],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_39 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_39 = true := by decide +kernel
def v0Block8_40 : List NodeSpec := [([0,1,2,3,4,31,50,77],[18,19,21,22,28,30,86,87,90,92,94,96,99,101,104,107,108,115,119,360,364,396,1003,1030,1032,1872,1875,1876,1877],[0]),([0,1,2,3,31,50,53],[18,19,21,27,90,92,93,96,97,155,160,169,183,939,1812,1813,1834,1835],[0]),([0,1,2,3,4,50,80],[19,22,27,29,30,88,90,92,94,98,99,107,108,115,120,1663,1665,1666,1667,1847],[0]),([0,1,2,3,4,31,50,80],[18,19,21,22,30,86,90,92,93,96,107,108,396,1663,1665,1666,1667,1847,1886,1887],[0]),([0,1,2,3,4,50,81],[19,22,27,29,88,90,92,93,94,98,99,115,120,169,1669,1670,1671,1672,1888],[0]),([0,1,2,3,4,5,31,70],[2,8,13,14,15,16,18,19,21,22,24,28,30,38,88,96,97,391,777,1450,1451,1517,1537,1544,1582,1837,1838,1842],[0]),([0,1,2,3,4,5,31,77],[9,11,13,14,15,16,18,21,22,24,28,30,38,95,99,101,104,119,397,1003,1030,1032,1057,1872,1875,1876,1877],[0]),([0,1,2,3,4,5,80],[0,1,2,11,13,15,22,27,29,30,90,92,115,120,1663,1665,1666,1667,1847,1889],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_40 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_40 = true := by decide +kernel
def v0Block8_41 : List NodeSpec := [([0,1,2,3,4,5,31,80],[8,9,13,15,18,21,22,24,30,38,90,92,397,1663,1665,1666,1667,1847,1886,1887,1889],[0]),([0,1,2,3,4,5,120],[0,2,11,13,16,27,28,29,30,222,314,336,1710,1714,1893,1894,1895,1896],[0]),([0,1,2,3,4,5,298],[0,2,11,13,15,16,27,28,29,30,1903,1904,1905,1906,1907,1908,1909],[0]),([0,1,2,3,50,88],[27,28,87,88,107,108,160,178,364,1910,1911,1912,1914],[0,1]),([0,1,2,3,4,5,140],[0,1,2,11,13,15,16,27,28,29,30,444,1916,1917,1918,1919,1920,1921],[0]),([0,1,2,3,4,5,299],[0,2,11,13,15,16,27,28,29,30,1924,1926,1927,1928,1929,1930,1931,1932,1933],[0]),([0,1,2,3,4,5,145],[0,1,2,11,13,15,16,27,28,29,30,476,478,1939,1940,1941,1942,1943,1944,1945],[0]),([0,1,2,3,4,70,76],[28,30,88,94,115,150,400,519,1450,1582,1839,1840,1947,1948,1949],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_41 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_41 = true := by decide +kernel
def v0Block8_42 : List NodeSpec := [([0,1,2,3,4,50,152],[27,28,30,87,88,90,92,94,98,107,108,115,119,150,360,364,396,534,918,1603,1950],[0]),([0,1,2,3,4,50,70,152],[28,30,88,94,98,99,115,119,183,360,364,534,1450,1451,1517,1537,1950,1956],[0,1]),([0,1,2,3,4,50,70,259],[28,30,88,93,94,98,99,104,205,1450,1451,1517,1537,1542,1962,1963,1964,1965,1966,1967],[0,1]),([0,1,2,3,4,50,208],[27,28,30,88,90,92,93,94,98,99,108,115,190,193,1049,1546,1953,1954,1955,1970,1971],[0]),([0,1,2,3,4,50,70,208],[28,30,88,90,93,98,107,115,119,183,193,1049,1450,1451,1517,1537,1544,1546,1953,1954,1955,1970,1976],[0]),([0,1,2,3,4,50,135],[27,28,30,88,90,92,98,99,107,108,119,519,1863,1864,1865,1866,1949,1978,1979],[0]),([0,1,2,3,4,50,136],[27,28,30,88,90,92,98,99,108,115,190,1025,1867,1980,1981,1982,1983,1984,1985],[0]),([0,1,2,3,4,50,75],[27,28,30,42,45,88,90,92,98,99,104,107,108,116,396,538,918,1873,1874],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_42 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_42 = true := by decide +kernel
def v0Block8_43 : List NodeSpec := [([0,1,2,3,4,50,78],[27,28,30,88,90,92,98,99,104,108,190,1030,1875,1986,1987,1988,1989,1990,1991,1992],[0]),([0,1,2,3,4,50,92],[27,28,30,88,90,92,94,98,99,107,108,199,1994,1995,1996,1997,1998,1999],[0,1]),([0,1,2,3,4,50,93],[27,28,30,87,88,90,92,93,98,99,107,108,200,918,2000,2001,2002,2003,2004,2005,2006],[0]),([0,1,2,3,4,50,94],[27,28,30,88,90,92,94,98,99,107,204,205,527,528,2007,2008,2009,2010],[0]),([0,1,2,3,4,5,152],[0,2,11,13,14,15,16,27,28,29,30,38,94,221,534,1603,1950,2011],[0]),([0,1,2,3,4,5,93],[0,1,2,11,14,15,16,27,28,29,30,200,221,2000,2001,2002,2003,2005,2006,2012],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_43 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_43 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0 ++ v0Block8_1 ++ v0Block8_2 ++ v0Block8_3 ++ v0Block8_4 ++ v0Block8_5 ++ v0Block8_6 ++ v0Block8_7 ++ v0Block8_8 ++ v0Block8_9 ++ v0Block8_10 ++ v0Block8_11 ++ v0Block8_12 ++ v0Block8_13 ++ v0Block8_14 ++ v0Block8_15 ++ v0Block8_16 ++ v0Block8_17 ++ v0Block8_18 ++ v0Block8_19 ++ v0Block8_20 ++ v0Block8_21 ++ v0Block8_22 ++ v0Block8_23 ++ v0Block8_24 ++ v0Block8_25 ++ v0Block8_26 ++ v0Block8_27 ++ v0Block8_28 ++ v0Block8_29 ++ v0Block8_30 ++ v0Block8_31 ++ v0Block8_32 ++ v0Block8_33 ++ v0Block8_34 ++ v0Block8_35 ++ v0Block8_36 ++ v0Block8_37 ++ v0Block8_38 ++ v0Block8_39 ++ v0Block8_40 ++ v0Block8_41 ++ v0Block8_42 ++ v0Block8_43
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := by
  unfold v0Nodes8 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test8_0,v0Test8_1⟩,v0Test8_2⟩,v0Test8_3⟩,v0Test8_4⟩,v0Test8_5⟩,v0Test8_6⟩,v0Test8_7⟩,v0Test8_8⟩,v0Test8_9⟩,v0Test8_10⟩,v0Test8_11⟩,v0Test8_12⟩,v0Test8_13⟩,v0Test8_14⟩,v0Test8_15⟩,v0Test8_16⟩,v0Test8_17⟩,v0Test8_18⟩,v0Test8_19⟩,v0Test8_20⟩,v0Test8_21⟩,v0Test8_22⟩,v0Test8_23⟩,v0Test8_24⟩,v0Test8_25⟩,v0Test8_26⟩,v0Test8_27⟩,v0Test8_28⟩,v0Test8_29⟩,v0Test8_30⟩,v0Test8_31⟩,v0Test8_32⟩,v0Test8_33⟩,v0Test8_34⟩,v0Test8_35⟩,v0Test8_36⟩,v0Test8_37⟩,v0Test8_38⟩,v0Test8_39⟩,v0Test8_40⟩,v0Test8_41⟩,v0Test8_42⟩,v0Test8_43⟩
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5,8],[0,1,2,5,6,7,12,13,14,15,16,27,28,29,30],[0]),([0,1,2,3,4,5,6,30],[0,1,2,3,4,13,14,15,16,31,32,33,34,35,36,37,38,42,45,53,67,68,69,70],[0]),([0,1,2,3,4,5,6,31],[0,1,2,3,4,8,9,13,14,15,16,18,19,21,22,24,26,33,34,42,45,52,75,76,77,95],[0]),([0,1,2,3,4,5,6,38],[0,1,2,3,4,13,14,15,16,26,33,34,38,42,45,53,75,124,125,126,127,128,129,137,138,139,140],[0]),([0,1,2,3,4,5,6,39],[0,1,2,3,4,13,14,27,28,33,34,42,45,52,53,146,147,148,149,150,151,152,153,154,155],[0]),([0,1,2,3,4,5,6,40],[0,1,2,3,4,13,14,27,28,33,34,42,45,129,150,156,157,158,159,160,169,170,171,183,184,185],[0]),([0,1,2,3,4,5,62],[0,1,2,14,15,16,27,28,29,30,33,161,182,188,189,190,191],[0]),([0,1,2,3,4,6,50],[3,4,27,28,30,45,53,88,98,99,107,108,150,198],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,2,3,4,5,7,19],[0,1,2,11,13,14,38,211,212,213,214,215,220,221,222,223,224,225,226,227,228,229,230,236,241],[0]),([0,1,2,3,4,5,7,21],[0,1,2,11,13,14,170,211,212,221,222,226,229,241,242,243,244,248,249,256,257,258,259,262],[0]),([0,1,2,3,4,5,7,30],[0,1,2,11,13,14,15,16,31,32,38,46,67,68,69,70,211,212,222,226,229,241,266,267,268,269],[0,1]),([0,1,2,3,4,5,7,31],[0,1,2,8,9,11,13,14,15,16,18,19,21,22,26,38,97,211,212,220,221,222,226,229,241,312,313,314,315],[0]),([0,1,2,3,4,5,7,38],[0,1,2,11,13,14,15,16,38,46,124,125,137,138,139,140,211,212,222,226,229,241,314,327,328,329,330],[0]),([0,1,2,3,4,5,96],[0,1,14,15,16,27,28,29,30,38,150,222,240,252,255,338],[0]),([0,1,2,3,4,99],[0,28,30,212,234,239],[0,1]),([0,1,2,3,4,5,8,19],[0,1,2,5,6,7,10,11,12,13,14,20,23,38,94,182,213,221,225,227,228,230,236,339,340,341],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Block9_2 : List NodeSpec := [([0,1,2,3,4,5,8,21],[0,1,2,5,6,7,11,12,13,14,20,23,170,182,221,242,256,257,258,259,262,342,343,344,349],[0]),([0,1,2,3,4,5,8,26],[0,1,2,5,6,7,11,12,20,23,27,28,38,221,349,351,352,353,354,355,356,366,367],[0]),([0,1,2,3,4,5,8,30],[0,1,2,5,6,7,11,12,13,14,15,16,20,23,25,31,32,36,38,67,68,69,70,74,349,368,369,375],[0]),([0,1,2,3,4,5,8,31],[0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,38,95,221,384,385,391,396,397,422],[0]),([0,1,2,3,4,5,8,38],[0,1,2,5,6,7,11,12,13,14,15,16,20,23,25,38,124,125,127,137,138,139,140,145,349,375,384,434,435],[0]),([0,1,2,3,4,5,8,39],[0,1,2,5,6,7,10,12,13,14,20,23,27,28,38,146,147,148,151,152,153,154,155,183,349,354,442],[0]),([0,1,2,3,4,5,8,40],[0,1,2,5,6,7,11,12,13,14,20,23,25,27,28,38,156,157,158,170,171,184,185,354,443],[0]),([0,1,2,3,4,5,8,41],[0,1,2,5,6,7,10,12,13,14,20,23,28,29,30,119,182,375,462,463,464,465,466,467,468,469,470],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_2 = true := by decide +kernel
def v0Block9_3 : List NodeSpec := [([0,1,2,3,4,5,8,42],[0,1,2,5,6,7,12,13,14,20,23,28,29,30,119,170,182,468,471,472,473,474,475,483],[0]),([0,1,2,3,4,5,43],[0,1,2,7,14,15,16,27,28,29,30,38,190,191,345,350,490,491,492,493],[0]),([0,1,2,3,4,5,8,43],[0,1,2,5,6,7,10,11,12,13,14,20,23,25,38,119,183,221,345,350,403,490,491,492],[0]),([0,1,2,3,4,5,8,44],[0,1,2,5,6,7,11,12,13,14,20,23,25,349,375,503,504,505,506,507],[0]),([0,1,2,3,4,5,45],[2,7,11,14,15,16,27,28,29,30,119,183,221,508,509,510,511,512],[0]),([0,1,2,3,4,8,50],[5,6,23,27,28,30,88,94,98,99,107,108,119,349,354,403],[0,1]),([0,1,2,3,4,5,8,50],[0,1,2,5,6,7,12,20,23,27,28,29,30,88,98,99,107,108,119,182,349,354],[0,1]),([0,1,2,3,4,8,51],[5,6,27,28,29,182,240,349,354,403,411,412,413,417,419],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_3 = true := by decide +kernel
def v0Block9_4 : List NodeSpec := [([0,1,2,3,4,5,8,52],[0,1,2,5,6,7,11,12,20,23,25,27,28,94,349,354,396,533,544,545],[0]),([0,1,2,3,4,5,8,54],[0,2,5,6,7,12,20,23,25,28,29,30,182,375,422,468,546,547,548,549],[0]),([0,1,2,3,4,5,9,30],[0,1,2,13,14,15,16,31,32,46,67,68,69,70,268,550,551,552,553,554,558,561,562],[0]),([0,1,2,3,4,5,9,31],[0,1,2,8,9,13,14,15,16,18,19,21,22,26,97,315,550,551,554,558,561,562,565,572,573,579],[0]),([0,1,2,3,4,5,9,38],[0,1,2,13,14,15,16,26,124,125,129,137,138,139,140,329,550,551,554,558,561,562,579,584,585],[0]),([0,1,2,3,4,5,157],[0,1,14,15,16,27,28,29,30,150,240,554,593,594],[0]),([0,1,2,3,4,5,12],[0,1,13,14,15,16,27,28,29,30,597,598,599,603],[0]),([0,1,2,3,4,5,10,22],[0,1,2,13,14,15,16,26,221,595,596,612,613,614,615,616,617,618,626,627,628,629,630,631,632],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_4 = true := by decide +kernel
def v0Block9_5 : List NodeSpec := [([0,1,2,3,4,5,10,23],[0,1,2,11,13,14,15,16,38,595,596,600,601,606,607,609,610,612,615,620,629,632,637,638,639,640,641,645],[0]),([0,1,2,3,4,5,10,24],[0,1,2,13,14,15,16,26,38,170,221,595,596,612,615,629,632,638,659,660,661,662,663,666,669,670,671,672],[0]),([0,1,2,3,4,5,10,25],[0,1,2,11,13,14,15,16,38,129,191,595,596,612,615,620,629,632,677,678,679,680,681,682,690,691,692,693],[0]),([0,1,2,3,4,5,95],[0,1,2,11,13,14,15,16,27,28,29,30,155,188,216,218,219,221,470,668],[0]),([0,1,2,3,4,5,159],[0,1,2,9,13,14,16,27,28,29,30,97,155,315,470,684],[0]),([0,1,2,3,4,5,11,22],[0,1,2,13,14,15,16,25,26,613,614,627,628,630,631,636,707,708,709,710,711,712,715,721,722],[0]),([0,1,2,3,4,5,11,23],[0,1,2,11,13,14,15,16,600,601,604,606,607,609,610,707,708,711,712,721,722,726,727,728,729,730],[0]),([0,1,2,3,4,5,11,24],[0,1,2,13,14,15,16,25,26,659,660,669,670,671,672,707,708,711,712,721,722,730,737,738,739,740],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_5 = true := by decide +kernel
def v0Block9_6 : List NodeSpec := [([0,1,2,3,4,5,11,25],[0,1,2,11,13,14,15,16,129,191,677,679,690,691,692,693,707,708,711,712,721,722,746,747,748,749,750,756],[0]),([0,1,2,3,4,5,123],[0,1,7,11,14,15,16,25,27,28,29,30,150,240,345],[0]),([0,1,2,3,4,5,180],[0,1,13,14,16,27,28,29,30,150,240,712,757,758,759],[0]),([0,1,2,3,4,5,12,22],[0,1,2,13,14,15,16,26,597,598,599,603,608,611,613,614,617,627,628,630,631,636,768,769,770,771],[0]),([0,1,2,3,4,5,12,23],[0,1,2,11,13,14,15,16,26,38,46,190,396,397,422,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,637,771,776,777],[0]),([0,1,2,3,4,5,12,24],[0,1,2,13,14,15,16,26,597,598,599,602,603,608,611,659,660,662,669,670,671,672,739,771,815,816],[0]),([0,1,2,3,4,5,12,25],[0,1,2,11,13,14,15,16,26,46,129,597,598,599,603,608,611,677,678,679,690,691,692,693,748,770,771,824,825,826],[0]),([0,1,2,3,4,5,12,26],[0,1,2,11,13,14,26,27,28,38,46,183,351,352,355,356,366,367,597,598,599,603,608,611,770,833,834,847],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_6 = true := by decide +kernel
def v0Block9_7 : List NodeSpec := [([0,1,2,3,4,5,12,27],[0,1,2,13,14,26,27,28,129,597,598,599,603,608,611,770,871,872,873,874,875,876,884,885],[0]),([0,1,2,3,4,5,12,28],[0,1,2,11,13,14,28,29,30,119,182,597,598,599,603,608,611,771,826,891,892,893,894,895,896,897,898],[0]),([0,1,2,3,4,5,12,29],[0,1,2,13,14,26,28,29,30,119,129,597,598,599,603,608,611,826,899,900,901,902,903,904,911],[0]),([0,1,2,3,4,5,106],[0,1,2,11,13,14,15,16,26,27,28,29,30,221,242,245,248,249,265,917,918,919],[0]),([0,1,2,3,4,5,12,106],[0,1,2,13,14,26,46,119,183,191,242,245,248,249,265,597,598,599,603,608,611,771,792],[0]),([0,1,2,3,4,5,12,162],[0,1,2,13,14,26,46,104,129,183,191,554,597,598,599,603,608,611,771,792,927,928,929],[0]),([0,1,2,3,4,5,12,46],[0,2,13,14,15,16,27,28,183,597,598,599,602,603,608,611,770,918,931,932,933,934,935,936,937,938,939],[0]),([0,1,2,3,4,5,12,47],[0,2,13,14,15,16,27,28,46,191,221,597,598,599,603,608,611,940,941,942,943,944,945,969,970],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_7 = true := by decide +kernel
def v0Block9_8 : List NodeSpec := [([0,1,2,3,4,5,12,48],[0,2,13,14,15,16,28,29,30,119,597,598,599,602,603,608,611,771,826,919,974,975,976,977,978,979,980,981],[0]),([0,1,2,3,4,5,12,49],[0,2,13,14,15,16,28,29,30,119,221,597,598,599,603,608,611,771,982,983,984,985,986,987,995],[0]),([0,1,2,3,4,5,166],[0,1,2,13,14,16,27,28,29,30,129,603,836,838,840,846,897],[0]),([0,1,2,3,4,5,12,166],[0,2,13,14,15,26,46,119,129,183,191,597,598,599,602,603,608,611,792,836,838,840,846],[0]),([0,1,2,3,4,5,12,167],[0,2,13,14,15,16,46,597,598,599,603,608,611,770,826,1007,1008,1009,1010],[0]),([0,1,2,3,4,5,33],[1,2,9,14,16,26,27,28,29,30,119,183,1011,1012,1013,1014],[0]),([0,1,2,3,4,12,50],[27,28,30,88,90,98,99,107,108,119,155,597,598,611,770,792],[0]),([0,1,2,3,4,5,12,50],[0,2,13,14,27,28,29,30,88,90,98,99,107,108,119,597,598,599,603,608,611,770,771],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_8 = true := by decide +kernel
def v0Block9_9 : List NodeSpec := [([0,1,2,3,4,12,51],[27,28,29,240,411,412,413,417,418,419,597,598,770,771,792],[0]),([0,1,2,3,4,5,12,168],[0,2,13,14,26,27,28,46,169,190,597,598,599,603,608,611,770,1048,1060,1061],[0]),([0,1,2,3,4,5,12,169],[0,2,14,28,29,30,46,397,597,598,599,603,608,611,771,826,866,1062,1063,1064],[0]),([0,1,2,3,4,5,13,22],[0,1,2,13,14,15,16,25,613,614,627,628,630,631,715,1065,1066,1067,1068,1069,1070,1074,1075],[0]),([0,1,2,3,4,5,13,23],[0,1,2,11,13,14,15,16,38,600,601,606,607,609,610,728,729,1065,1066,1069,1070,1074,1075,1078,1079,1085],[0]),([0,1,2,3,4,5,13,24],[0,1,2,13,14,15,16,25,38,659,660,669,670,671,672,740,1065,1066,1069,1070,1074,1075,1085,1090,1091],[0]),([0,1,2,3,4,5,13,25],[0,1,2,11,13,14,15,16,38,129,677,679,690,691,692,693,749,750,1065,1066,1069,1070,1074,1075,1095,1096],[0]),([0,1,2,3,4,5,121],[0,1,11,13,15,16,25,27,28,29,30,150,240,1104],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_9 = true := by decide +kernel
def v0Block9_10 : List NodeSpec := [([0,1,2,3,4,5,210],[0,1,13,16,27,28,29,30,150,240,1070,1100,1105],[0]),([0,1,2,3,4,5,14,19],[0,1,2,11,13,14,27,28,94,155,213,225,227,228,230,236,918,1109,1110,1111,1112,1113,1117,1119,1164],[0]),([0,1,2,3,4,5,14,20],[0,1,2,13,14,25,27,28,129,155,1109,1111,1112,1117,1119,1164,1184,1185,1186,1187,1188,1204,1205],[0]),([0,1,2,3,4,5,151],[0,5,11,13,14,15,16,25,27,28,29,30,349,354,544],[0]),([0,1,2,3,4,5,14,31],[0,2,8,9,13,14,15,16,18,19,21,22,27,28,155,939,1109,1111,1112,1117,1119,1155,1164,1215],[0,1]),([0,1,2,3,4,5,207],[0,1,14,15,16,26,27,28,29,30,155,597,770,1061],[0,1]),([0,1,2,3,14,50],[27,28,29,88,107,108,155,939,1109,1164],[0,1]),([0,1,2,3,4,5,15,19],[0,1,2,13,14,27,28,94,150,155,213,223,225,227,228,230,236,339,918,1113,1251,1252,1253,1254,1255,1257,1260],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_10 = true := by decide +kernel
def v0Block9_11 : List NodeSpec := [([0,1,2,3,4,5,15,20],[0,1,2,13,14,27,28,150,155,1184,1185,1187,1188,1204,1205,1251,1252,1253,1254,1257,1260,1263,1264,1265],[0]),([0,1,2,3,4,5,15,31],[0,2,8,9,13,14,15,16,18,19,21,22,24,27,28,97,150,155,939,1251,1252,1253,1254,1257,1259,1260,1266],[0,1]),([0,1,2,3,4,5,16,19],[0,1,2,13,14,28,29,30,182,213,225,227,228,230,236,470,919,1270,1271,1272,1273,1274,1275,1281,1285],[0]),([0,1,2,3,4,5,154],[0,6,11,13,14,15,16,25,27,28,29,30,182,375,468,546],[0]),([0,1,2,3,4,5,16,31],[0,2,8,9,13,14,15,16,18,19,21,22,28,29,30,95,397,470,981,1270,1272,1273,1274,1275,1284,1285,1297],[0,1]),([0,1,2,3,4,5,209],[0,1,14,15,16,27,28,29,30,598,771,826,1063],[0,1]),([0,1,2,3,4,5,17,19],[0,1,2,13,14,28,29,30,182,213,224,225,227,228,230,236,240,339,470,919,1281,1311,1312,1313,1314,1315,1317],[0]),([0,1,2,3,4,5,17,31],[0,2,8,9,13,14,15,16,18,19,21,22,24,28,29,30,95,240,315,397,470,981,1311,1312,1313,1314,1317,1319,1321],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_11 = true := by decide +kernel
def v0Block9_12 : List NodeSpec := [([0,1,2,3,4,5,147],[0,1,2,13,15,16,27,28,29,30,155,182,504,1325,1326],[0]),([0,1,2,4,5,133],[1,13,16,155,182],[0]),([0,1,2,3,4,5,133],[0,1,2,13,16,27,28,29,30,155,182,1218],[0,1]),([0,1,2,4,5,253],[1,13,15,155,182,1342,1343],[0]),([0,1,2,3,4,5,85],[0,1,2,13,14,15,16,27,28,29,30,33,119,183,188,216,218,219,668],[0,1]),([0,1,2,3,4,5,19,85],[0,1,11,13,14,33,119,183,188,213,216,218,219,221,223,224,225,227,228,230,236,339,668,918,919],[0,1]),([0,1,2,3,4,5,19,101],[0,1,2,11,13,14,213,221,223,224,225,227,228,230,236,756,1387,1388,1389,1390],[0]),([0,1,2,3,4,5,19,23],[1,11,13,14,15,16,94,182,213,225,227,228,230,236,600,601,604,606,607,609,610,1118,1413,1414],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_12 = true := by decide +kernel
def v0Block9_13 : List NodeSpec := [([0,1,2,3,4,5,19,25],[1,11,13,14,15,16,182,213,225,227,228,230,236,677,679,690,691,692,693,748,1113,1417,1418],[0]),([0,1,2,3,4,5,19,26],[1,11,13,14,27,28,155,183,213,221,223,225,227,228,230,236,351,355,356,366,367,834,1113,1431],[0]),([0,1,3,4,5,19,31],[1,8,13,14,15,95,221,225,1114,1118,1136],[0]),([0,1,3,4,5,19,38],[1,13,14,15,38,125,145,155,225,470,1118,1355,1357],[0]),([0,1,2,3,4,5,19,46],[1,13,14,15,16,27,28,183,213,221,223,225,227,228,230,236,918,932,933,935,936,937,938,939,1113,1118,1458],[0]),([0,1,2,3,4,5,19,47],[1,11,13,14,15,16,27,28,183,213,221,223,225,227,228,230,236,941,942,944,945,969,970,1459],[0]),([0,1,2,3,4,5,19,48],[1,13,14,15,16,28,29,30,119,182,213,224,225,227,228,230,236,919,975,976,978,979,980,981,1118,1281,1480],[0]),([0,1,2,3,4,5,19,49],[1,13,14,15,16,28,29,30,119,182,213,221,224,225,227,228,230,236,983,984,986,987,995,1481],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_13 = true := by decide +kernel
def v0Block9_14 : List NodeSpec := [([0,1,2,3,4,5,19,64],[1,11,13,14,15,16,32,74,213,221,225,227,228,230,236,756,1044,1113,1281,1361,1498],[0,1]),([0,1,2,3,4,5,36],[0,2,8,11,14,16,27,28,29,30,95,1151,1153,1154,1163],[0]),([0,1,2,3,4,5,102],[0,1,2,13,14,16,27,28,29,30,221,225,1167,1168,1169,1174,1286],[0,1]),([0,1,2,3,4,5,19,102],[1,11,13,14,15,213,221,225,227,228,230,236,918,919,1118,1167,1168,1169,1174,1286],[0,1]),([0,1,2,3,4,19,50],[27,28,30,88,90,94,99,107,108,155,223,227,230,236,918,1113],[0,1]),([0,1,2,3,4,5,19,50],[1,13,14,27,28,29,30,88,90,99,107,108,115,119,155,182,213,223,225,227,228,230,236,918,1113],[0,1]),([0,1,2,3,4,19,51],[27,28,29,155,182,223,227,230,412,413,417,418,419,918,1113],[0,1]),([0,1,2,3,4,5,19,103],[1,11,13,14,27,28,94,155,183,213,223,225,227,228,230,236,918,1113,1403,1404,1406],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_14 = true := by decide +kernel
def v0Block9_15 : List NodeSpec := [([0,1,2,3,4,5,19,104],[14,28,29,30,119,182,213,224,225,227,228,230,236,470,549,919,1281,1409,1410,1412],[0]),([0,1,2,3,4,5,122],[0,1,2,7,14,15,16,27,28,29,30,182,183,490,1584,1585],[0]),([0,1,2,3,4,5,19],[0,1,2,13,14,15,16,27,28,29,30,213,225,227,230],[0,1]),([0,1,2,3,4,5,20,46],[1,13,14,15,16,27,28,155,183,932,933,935,936,937,938,939,1184,1185,1187,1188,1204,1205,1588,1589,1590],[0]),([0,1,2,3,4,5,20,47],[1,13,14,15,16,27,28,38,155,183,191,941,942,944,945,969,970,1184,1185,1187,1188,1204,1205,1591],[0]),([0,1,2,3,4,5,173],[0,1,2,13,14,16,27,28,29,30,182,600,641,1190],[0]),([0,1,2,3,4,20,50],[27,28,30,88,90,99,107,108,155,1185,1204,1205,1265,1590],[0,1]),([0,1,2,3,4,5,105],[0,1,2,13,14,15,16,27,28,29,30,155,242,245,470,917,1615,1616],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_15 = true := by decide +kernel
def v0Block9_16 : List NodeSpec := [([0,1,2,3,4,5,21,25],[1,11,13,14,15,16,182,242,256,257,258,259,262,677,679,682,690,691,692,693,1621,1622],[0,1]),([0,1,3,4,5,21,31],[1,8,13,14,15,26,95,155,221,254,256,470,1625,1626],[0,1]),([0,1,2,3,4,5,69],[0,1,2,8,13,14,16,27,28,29,30,95,155,221,470,1233],[0,1]),([0,1,2,3,4,5,124],[0,1,2,13,14,15,16,27,28,29,30,150,351,1433,1436,1438,1439,1644],[0,1]),([0,1,2,3,4,5,26,31],[1,8,9,11,13,14,15,16,18,19,21,22,26,27,28,38,97,155,183,221,351,355,356,366,367,834,835,847,939,1647],[0]),([0,1,2,3,4,5,125],[0,1,2,14,15,16,27,28,29,30,38,155,355,1676,1677,1678,1679,1680],[0,1]),([0,1,2,3,26,50],[27,28,29,88,99,107,108,150,155,366,367,939],[0,1]),([0,1,2,3,4,5,150],[0,1,2,5,13,14,15,16,27,28,29,30,349,354,545],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_16 = true := by decide +kernel
def v0Block9_17 : List NodeSpec := [([0,1,2,3,4,5,27,31],[1,8,9,13,14,15,16,18,19,21,22,26,27,28,97,155,183,871,872,875,876,884,885,1682,1683],[0]),([0,1,2,3,4,5,194],[0,1,2,14,15,16,27,28,29,30,155,872,1689,1690,1691,1692],[0,1]),([0,1,2,3,4,5,28,31],[1,8,9,11,13,14,15,16,18,19,21,22,28,29,30,95,119,182,315,397,470,891,893,895,896,898,1693,1694],[0]),([0,1,2,3,4,5,153],[0,1,2,6,13,14,15,16,27,28,29,30,375,468,547],[0]),([0,1,2,3,4,5,29,31],[1,8,9,13,14,15,16,18,19,21,22,26,28,29,30,119,315,470,899,900,903,904,911,1696,1697],[0]),([0,1,2,3,4,5,197],[0,1,2,14,15,16,27,28,29,30,470,900,1703,1704,1705,1706],[0,1]),([0,1,2,3,4,5,58],[0,1,2,13,15,27,28,29,30,31,155,470,1707,1708],[0]),([0,1,2,3,4,5,59],[0,1,2,11,13,15,27,28,29,30,32,41,43,74,155,470],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_17 = true := by decide +kernel
def v0Block9_18 : List NodeSpec := [([0,1,4,5,30,31],[13,14,54,56,155,470],[0]),([0,1,2,3,4,5,32],[0,1,2,9,13,14,15,16,27,28,29,30,119,183,684,1627,1771,1772],[0]),([0,1,2,3,4,5,31,32],[0,8,9,13,14,15,16,18,19,21,22,24,26,119,183,397,684,1627,1771,1772],[0,1]),([0,1,2,3,4,5,31,34],[0,2,8,9,13,14,15,16,18,19,21,22,25,26,97,315,1634,1635,1804,1805],[0,1]),([0,1,2,3,4,5,31,35],[1,8,9,13,14,15,16,18,19,21,22,25,26,95,104,160,621,1218,1267,1785],[0]),([0,1,2,3,4,5,37],[0,1,2,8,11,13,14,15,16,26,27,28,29,30,95,1231,1232,1233,1237],[0]),([0,1,2,3,4,5,31,37],[1,8,9,13,14,15,16,18,19,21,22,26,95,397,1231,1232,1233,1237],[0]),([0,1,2,3,4,31,50],[18,21,22,27,28,30,88,90,92,97,99,107,108,155,939],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_18 = true := by decide +kernel
def v0Block9_19 : List NodeSpec := [([0,1,2,3,4,5,31,50],[8,9,13,14,15,16,18,19,21,22,27,28,29,30,88,90,92,95,97,99,107,108,115,119,155,397,939],[0,1]),([0,1,2,3,4,31,51],[18,21,27,28,29,95,97,155,397,412,413,417,418,419,420,470,939],[0,1]),([0,1,2,3,4,5,31,53],[8,9,13,14,15,16,18,19,21,22,26,27,28,97,155,160,169,183,939,1810,1811,1812],[0]),([0,1,2,3,4,5,31,55],[8,9,14,16,18,19,21,22,28,29,30,95,119,315,397,470,866,981,1816,1817,1818],[0]),([0,1,2,3,4,5,83],[0,1,2,13,14,16,27,28,29,30,124,155,470,1890,1891,1892],[0]),([0,1,2,3,4,5,84],[0,1,2,11,13,14,16,27,28,29,30,125,129,145,155,470,1897,1898,1899],[0]),([0,1,2,3,4,5,31],[0,1,2,8,9,13,14,15,16,18,21,27,28,29,30],[0]),([0,1,2,3,4,5,87],[0,1,2,13,14,15,16,27,28,29,30,156,1900,1901,1902],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_19 = true := by decide +kernel
def v0Block9_20 : List NodeSpec := [([0,1,2,3,4,5,88],[0,1,2,11,13,14,15,16,27,28,29,30,157,160,221,1910,1911,1912,1913],[0,1]),([0,1,2,3,4,5,89],[0,1,2,13,14,16,27,28,29,30,129,171,449,450,939,1915],[0]),([0,1,2,3,40,50],[27,28,29,88,107,108,150,184,185,939],[0,1]),([0,1,2,3,4,5,142],[0,1,2,13,15,16,27,28,29,30,472,1922,1923,1924,1925],[0,1]),([0,1,2,3,4,5,143],[0,1,2,11,13,15,16,27,28,29,30,104,182,471,1934,1935,1936,1937],[0,1]),([0,1,2,3,4,5,144],[0,1,2,13,16,27,28,29,30,475,478,481,482,981,1938],[0]),([0,1,2,3,4,50,70],[27,28,29,30,88,98,99,107,108,1517,1544,1582,1838],[0,1]),([0,1,2,3,4,50,76],[27,28,29,30,88,99,107,108,182,1028,1867,1948,1949,1977],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_20 = true := by decide +kernel
def v0Block9_21 : List NodeSpec := [([0,1,2,3,4,50,77],[27,28,29,30,88,94,99,104,107,108,195,1003,1057,1875,1876],[0,1]),([0,1,2,3,4,50,71],[27,28,29,30,88,90,99,107,108,155,203,206,208,542,1993],[0,1]),([0,1,2,3,4,5,70],[1,2,13,14,15,16,27,28,29,30,88,1517,1544,1582,1838,1956],[0,1]),([0,1,2,3,4,5,77],[0,2,11,13,14,15,16,27,29,30,99,104,182,195,1003,1057,1875,1876],[0,1]),([0,1,2,3,4,5,71],[0,1,2,14,15,16,27,29,30,107,155,203,206,542,1993,2012],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_21 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0 ++ v0Block9_1 ++ v0Block9_2 ++ v0Block9_3 ++ v0Block9_4 ++ v0Block9_5 ++ v0Block9_6 ++ v0Block9_7 ++ v0Block9_8 ++ v0Block9_9 ++ v0Block9_10 ++ v0Block9_11 ++ v0Block9_12 ++ v0Block9_13 ++ v0Block9_14 ++ v0Block9_15 ++ v0Block9_16 ++ v0Block9_17 ++ v0Block9_18 ++ v0Block9_19 ++ v0Block9_20 ++ v0Block9_21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := by
  unfold v0Nodes9 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test9_0,v0Test9_1⟩,v0Test9_2⟩,v0Test9_3⟩,v0Test9_4⟩,v0Test9_5⟩,v0Test9_6⟩,v0Test9_7⟩,v0Test9_8⟩,v0Test9_9⟩,v0Test9_10⟩,v0Test9_11⟩,v0Test9_12⟩,v0Test9_13⟩,v0Test9_14⟩,v0Test9_15⟩,v0Test9_16⟩,v0Test9_17⟩,v0Test9_18⟩,v0Test9_19⟩,v0Test9_20⟩,v0Test9_21⟩
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,13,15,27,28,29,30,182],[0,1]),([0,1,2,3,4,5,7],[0,1,13,15,27,28,29,30,150,211,212,240],[0,1]),([0,1,2,3,4,5,8],[0,1,2,5,6,13,15,27,28,29,30,182],[0,1]),([0,1,2,3,4,5,9],[0,1,13,15,27,28,29,30,150,240,550,551],[0,1]),([0,1,2,3,4,5,10],[0,1,2,13,15,27,28,29,30,155,470,595,596],[0]),([0,1,2,3,4,5,11],[0,1,13,14,15,27,28,29,30,150,240,707,708],[0]),([0,1,2,3,4,5,12],[0,1,2,13,14,15,27,28,29,30,597,598],[0]),([0,1,2,3,4,5,13],[0,1,13,15,27,28,29,30,150,240,1065,1066],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_0 = true := by decide +kernel
def v0Block10_1 : List NodeSpec := [([0,1,2,3,4,5,14],[0,1,13,15,27,28,29,30,155,939,1109],[0,1]),([0,1,2,3,4,5,15],[0,1,2,13,15,27,28,29,30,150,155,939,1251],[0,1]),([0,1,2,3,4,5,16],[0,1,13,15,27,28,29,30,182,470,981,1270],[0,1]),([0,1,2,3,4,5,17],[0,1,2,13,15,27,28,29,30,182,240,470,981,1311],[0,1]),([0,1,2,3,4,5,18],[0,1,13,15,27,28,29,30,155,182,1323,1324],[0,1]),([0,1,2,3,4,5,19],[0,1,13,14,15,27,28,29,30,182,227,230],[0,1]),([0,1,2,3,4,5,20],[0,1,13,14,15,27,28,29,30,182,1185,1204],[0,1]),([0,1,2,3,4,5,21],[0,1,13,15,27,28,29,30,155,182,257,259,470],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_1 = true := by decide +kernel
def v0Block10_2 : List NodeSpec := [([0,1,2,3,4,5,26],[0,1,13,15,27,28,29,30,150,155,367,939],[0,1]),([0,1,2,3,4,5,27],[0,1,13,15,27,28,29,30,150,155,884,939],[0,1]),([0,1,2,3,4,5,28],[0,1,13,15,27,28,29,30,182,240,470,898,981],[0,1]),([0,1,2,3,4,5,29],[0,1,13,15,27,28,29,30,240,470,911,981],[0,1]),([0,1,2,3,4,5,30],[0,1,13,15,27,28,29,30,67,69,155,470],[0]),([0,1,2,3,4,5,31],[0,1,13,14,15,16,18,21,27,28,29,30],[0,1]),([0,1,2,3,4,5,38],[0,1,13,15,16,27,28,29,30,137,139,155,470],[0]),([0,1,2,3,4,5,39],[0,1,13,14,15,27,28,29,30,150,153,155,939],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_2 = true := by decide +kernel
def v0Block10_3 : List NodeSpec := [([0,1,2,3,4,5,40],[0,1,13,15,27,28,29,30,150,185,939],[0,1]),([0,1,2,3,4,5,41],[0,1,13,14,15,27,28,29,30,182,240,469,470,981],[0,1]),([0,1,2,3,4,5,42],[0,1,13,15,27,28,29,30,182,240,483,981],[0,1]),([0,1,2,3,4,50],[27,29,30,150,155,939],[0,1]),([0,1,2,3,4,5,50],[0,1,13,15,27,28,29,30,150,155,182,939],[0,1]),([0,1,2,3,4,51],[27,29,150,155,182,939],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_3 = true := by decide +kernel
def v0Nodes10 : List NodeSpec := v0Block10_0 ++ v0Block10_1 ++ v0Block10_2 ++ v0Block10_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Nodes10 = true := by
  unfold v0Nodes10 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨v0Test10_0,v0Test10_1⟩,v0Test10_2⟩,v0Test10_3⟩
def v0Bucket10 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 10 xs.toFinset) v0Bucket10 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket9Ok v0Check10
def v0Block11_0 : List NodeSpec := [([0,1,2,3,4,5],[27,29],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test11_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket10 11 v0Block11_0 = true := by decide +kernel
def v0Nodes11 : List NodeSpec := v0Block11_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket10 11 v0Nodes11 = true := v0Test11_0
def v0Bucket11 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket11Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 11 xs.toFinset) v0Bucket11 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket10Ok v0Check11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bound : Lower v0R v0G 12 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 4,3,19),(VAR 5,3,35)]) (by decide +kernel) v0Bucket11Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn (x : Fin 6 → Bool) := (18368193764707051648 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.or, [4,5]⟩, ⟨.or, [3,2]⟩, ⟨.and, [1,7]⟩, ⟨.or, [7,1]⟩, ⟨.and, [0,9]⟩, ⟨.or, [8,10]⟩, ⟨.and, [6,11]⟩, ⟨.or, [0,4]⟩, ⟨.and, [2,3]⟩, ⟨.or, [8,14]⟩, ⟨.and, [13,15]⟩, ⟨.or, [12,16]⟩], 17⟩
theorem upper : HasCircuitSize 6 fn 12 :=
  ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

theorem lower (s : Nat) (has : HasCircuitSize 6 fn s) : 12 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  have cnt := circuit_lower_on_samples (f:=fn) v0R v0G false (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 12 ≤ C.gates.countP isBin at cnt
  change C.gates.length ≤ s at sz
  exact cnt.trans (List.countP_le_length.trans sz)
end GraphWideHeader
end PEqualNP.Outside.V_meta_79853__k12_aux
theorem PEqualNP.Outside.V_meta_79853__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764707051648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764707051648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := ⟨PEqualNP.Outside.V_meta_79853__k12_aux.GraphWideHeader.upper, PEqualNP.Outside.V_meta_79853__k12_aux.GraphWideHeader.lower⟩
