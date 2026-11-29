import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75742__k11_aux


namespace Value71286
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256:Nat:=2 ^ 256 - 1
def negD (d w:Nat):Nat:=(w^^^mask256)&&&d
def andD (d a b:Nat):Nat:=(a&&&b)&&&d
def orD (d a b:Nat):Nat:=(a|||b)&&&d
def opD (d:Nat) (op:Nat) (a b:Nat):Nat :=
  if op==0 then andD d a b
  else if op==1 then orD d a b
  else if op==2 then andD d a (negD d b)
  else andD d (negD d a) b
def allowedB (u:Bool) (op:Nat):Bool :=
  decide (op < 2)||(u&&decide (op < 4))
def flipOp (op:Nat):Nat :=
  if op==2 then 3 else if op==3 then 2 else op
def nrmD (u:Bool) (d w:Nat):Nat :=
  if u&&w.testBit 0 then negD d w else w&&&d
def kept {α : Type} (b:Bool) (x : α) (xs:List α):List α :=
  if b then x :: xs else xs
def RunD (u:Bool) (d y:Nat) (t : ℕ) (ws:List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop,P 0 [y] →
    (∀ {s xs zs},List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a b r} (op:Nat) (ka kb:Bool),
      allowedB u op = true →
      opD d op a b ≠ 0 →
      opD d op a b ≠ d →
      opD d op a b ∉ (a :: b :: r) →
      P s (opD d op a b :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {u:Bool} {d y:Nat}
theorem Run.done : RunD u d y 0 [y]:=fun _ dn _ _=>dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD u d y s xs) :
    RunD u d y s zs:=fun P dn q b=>q p (h P dn q b)
theorem Run.two {s a b r} (op:Nat) (ka kb:Bool)
    (hop : allowedB u op = true)
    (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
    (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))) :
    RunD u d y (s + 1) (a :: b :: r):=fun P dn q v=>v op ka kb hop h0 hd hm (h P dn q v)
theorem Run.fold {P : ∀ t ws,RunD u d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD u d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (two : ∀ {s a b r} (op:Nat) (ka kb:Bool)
      (hop : allowedB u op = true)
      (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
      (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two op ka kb hop h0 hd hm h))
    {t ws} (h : RunD u d y t ws) : P t ws h:=by
  have hex:=h (fun s xs=>∃ h' : RunD u d y s xs,P s xs h')
    ⟨Run.done,done⟩
    (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
    (fun op ka kb hop h0 hd hm ⟨h',ih⟩=>⟨Run.two op ka kb hop h0 hd hm h',two op ka kb hop h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp=>hp
end
theorem allowed_cases {u:Bool} {op:Nat} (h : allowedB u op = true) :
    op = 0 ∨ op = 1 ∨ (u = true ∧ op = 2) ∨ (u = true ∧ op = 3):=by
  simp only [allowedB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,h⟩
  · omega
  · have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu,rfl⟩))
theorem opD_comm {u:Bool} (d:Nat) {op:Nat} (hop : allowedB u op = true) (a b:Nat) :
    opD d op a b = opD d (flipOp op) b a:=by
  rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [opD,flipOp,andD,orD,Nat.and_comm,Nat.or_comm]
theorem flipOp_allowed {u:Bool} {op:Nat} (hop : allowedB u op = true) :
    allowedB u (flipOp op) = true:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [allowedB,flipOp]
theorem kept_map {α β : Type} (e : α → β) (b:Bool) (x : α) (xs:List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e):=by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b:Bool) (x a : α) (xs:List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs:=by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b:Bool) (x : α) (xs:List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup:=by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys:List α} (p : xs.Perm ys) (b:Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys):=by cases b <;> simpa [kept] using p
theorem run_len {u d y s xs} (h : RunD u d y s xs) :
    xs.length ≤ s + 1:=by
  induction h using Run.fold with
  | done=>simp
  | perm hp _ ih=>rwa [← hp.length_eq]
  | two _ ka kb _ _ _ _ _ ih=>cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {u d y t ws} (h : RunD u d y t ws) :
    t = 0 → ws = [y]:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | two=>simp
def IsConst (d w:Nat) : Prop:=(w&&&d) = 0 ∨ (w&&&d) = d
def isConstB (d w:Nat):Bool:=(w&&&d==0)||(w&&&d==d)
theorem isConstB_iff (d w:Nat) : isConstB d w = true ↔ IsConst d w:=by
  simp [isConstB,IsConst]
def Avail (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) : Prop :=
  IsConst d w ∨ (∃ v ∈ bank,(v&&&d) = (w&&&d)) ∨ (u = true ∧ ∃ v ∈ bank,(v&&&d) = negD d w)
def availB (u:Bool) (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  m==0||m==d||bank.any (fun v=>(v&&&d)==m) ||
    (u&&bank.any (fun v=>(v&&&d)==negD d w))
theorem availB_iff (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) :
    availB u d bank w = true ↔ Avail u d bank w:=by
  simp [availB,Avail,IsConst,or_assoc]
def NatReach (u:Bool) (d:Nat) (roots:List Nat):Nat → List Nat → Prop
  | 0,bank=>bank = roots
  | p + 1,bank =>
    ∃ b a c op,allowedB u op = true ∧ bank = opD d op a c :: b ∧
      NatReach u d roots p b ∧ Avail u d b a ∧ Avail u d b c
def Lower (u:Bool) (d:Nat) (roots:List Nat) (T:Nat) (L:Nat) : Prop :=
  ∀ p bank,NatReach u d roots p bank → Avail u d bank T → L ≤ p
theorem avail_mono {d:Nat} {bank:List Nat} {w:Nat} (h : Avail false d bank w) :
    Avail true d bank w:=by
  rcases h with h | h | ⟨h,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · contradiction
theorem reach_up {d:Nat} {roots:List Nat} {p bank} (h:NatReach false d roots p bank) :
    NatReach true d roots p bank:=by
  induction p generalizing bank with
  | zero=>exact h
  | succ p ih =>
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=h
    have hop' : allowedB true op = true:=by
      rcases allowed_cases hop with rfl | rfl | ⟨hc,_⟩ | ⟨hc,_⟩ <;> first | decide | contradiction
    exact ⟨b,a,c,op,hop',rfl,ih hrb,avail_mono ha,avail_mono hc⟩
theorem lower_down {d:Nat} {roots:List Nat} {T L:Nat} (h : Lower true d roots T L) :
    Lower false d roots T L:=fun p bank hr ha=>h p bank (reach_up hr) (avail_mono ha)
theorem mask256_bit (i:Nat) : mask256.testBit i = decide (i < 256):=by
  rw [mask256,Nat.testBit_two_pow_sub_one]
theorem opD_and_sub {d d1:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d) (op a b:Nat) :
    opD d1 op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  have h2:=congrArg (fun v=>v.testBit i) hsub
  unfold opD
  split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at * <;>
    cases hi : d.testBit i <;> simp_all
theorem negD_invol {d:Nat} (hd : d&&&mask256 = d) (a:Nat) :
    negD d (negD d a) = a&&&d:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at *
  cases hi : d.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem negD_mask (d a:Nat) : negD d (a&&&d) = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD,Nat.testBit_and,Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b:Nat) : andD d (a&&&d) (b&&&d) = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD,Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b:Nat) : orD d (a&&&d) (b&&&d) = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD,Nat.testBit_and,Nat.testBit_or]
  cases d.testBit i <;> simp
theorem opD_mask_self (d op a b:Nat) : opD d op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  unfold opD; split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] <;>
    cases d.testBit i <;> simp
theorem negD_const {d:Nat} (hd : d&&&mask256 = d) {a:Nat} (hc : IsConst d a) :
    IsConst d (negD d a):=by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i:=congrArg (fun v=>v.testBit i) h0
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i:=congrArg (fun v=>v.testBit i) h1
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem avail_cons {u:Bool} {d:Nat} {bank:List Nat} (z w:Nat) (h : Avail u d bank w) :
    Avail u d (z :: bank) w:=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨hu,v,hv,he⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨v,List.mem_cons_of_mem _ hv,he⟩)
  · exact Or.inr (Or.inr ⟨hu,v,List.mem_cons_of_mem _ hv,he⟩)
theorem avail_of_eq {u:Bool} {d:Nat} {bank:List Nat} {v w:Nat}
    (he : v&&&d = w&&&d) (h : Avail u d bank v) : Avail u d bank w:=by
  rcases h with (h0 | h1) | ⟨x,hx,hxe⟩ | ⟨hu,x,hx,hxe⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr (Or.inl ⟨x,hx,hxe.trans he⟩)
  · exact Or.inr (Or.inr ⟨hu,x,hx,hxe.trans (by rw [← negD_mask,he,negD_mask])⟩)
theorem avail_neg {d:Nat} (hd : d&&&mask256 = d) {bank:List Nat} {w:Nat}
    (h : Avail true d bank w) : Avail true d bank (negD d w):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨_,v,hv,he⟩
  · exact Or.inl (negD_const hd hc)
  · refine Or.inr (Or.inr ⟨rfl,v,hv,?_⟩)
    rw [negD_invol hd,he]
  · refine Or.inr (Or.inl ⟨v,hv,?_⟩)
    rw [he]; simp [negD,Nat.and_assoc,Nat.and_self]
theorem opD_const_left {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {op:Nat}
    (hop : allowedB u op = true) {a b:Nat} (hc : IsConst d a) :
    (opD d op a b&&&d = 0) ∨ (opD d op a b&&&d = d) ∨
      (opD d op a b&&&d = b&&&d) ∨ (u = true ∧ opD d op a b&&&d = negD d b):=by
  rcases allowed_cases hop with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,Nat.testBit_and,Nat.zero_testBit,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,andD,Nat.testBit_and,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; right; refine ⟨hu,?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
theorem countP_kept_ge {α : Type} (p : α → Bool) (b:Bool) (a : α) (xs:List α) :
    xs.countP p ≤ (kept b a xs).countP p:=by
  cases b <;> simp [kept,List.countP_cons] <;> split <;> omega
theorem contraction {u:Bool} {d d1 T:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD u d1 T s ws) {roots p bank}
    (hp:NatReach u d roots p bank) (hs : ∀ w ∈ ws,Avail u d bank w) :
    ∃ q next,NatReach u d roots q next ∧ Avail u d next T ∧
      q + ws.countP (isConstB d) ≤ p + s:=by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false:=by
      cases hc : isConstB d T with
      | false=>rfl
      | true=>exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p,bank,hp,hs T (by simp),by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q,next,hq,ht,hle⟩:=ih hp (fun w hw=>hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q,next,hq,ht,hle⟩
  | @two s a b r op ka kb hop _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    have hb:=hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1:=opD d1 op a b
    set z0:=opD d op a b
    have hz_eq : z1&&&d = z0&&&d:=by
      rw [opD_and_sub hd hsub,opD_mask_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail u d bank z1:=by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd hb)
        · dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd ha)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0):=by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true:=(isConstB_iff _ _).2 hca
          rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1,hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b:=by simp only [isConstB,hz_eq.trans he]
            simp [ha1,hzb]
          · have hzb : isConstB d z1 = isConstB d b:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d b&&&d = negD d b:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hnb : IsConst d (negD d b):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq.symm.trans h1)))
                have h2:=negD_const hd hnb
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro hb'; have hnb:=negD_const hd hb'
                rcases hnb with h0 | h1
                · exact Or.inl (hz_eq.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq.trans (hn.trans (hnm.symm.trans h1)))
            simp [ha1,hzb]
        · have hb1 : isConstB d b = true:=(isConstB_iff _ _).2 hcb
          have hz_eq' : z1&&&d = opD d (flipOp op) b a&&&d:=by rw [hz_eq]; dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1,hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a:=by simp only [isConstB,hz_eq'.trans he]
            simp [hb1,hza]
          · have hza : isConstB d z1 = isConstB d a:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d a&&&d = negD d a:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hna : IsConst d (negD d a):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h1)))
                have h2:=negD_const hd hna
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro ha'; have hna:=negD_const hd ha'
                rcases hna with h0 | h1
                · exact Or.inl (hz_eq'.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq'.trans (hn.trans (hnm.symm.trans h1)))
            simp [hb1,hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hna : isConstB d a = false:=by
        cases h : isConstB d a with | false=>rfl | true=>exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false:=by
        cases h : isConstB d b with | false=>rfl | true=>exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach':NatReach u d roots (p + 1) (z0 :: bank):=⟨bank,a,b,op,hop,rfl,hp,ha,hb⟩
      have hz_av : Avail u d (z0 :: bank) z1:=Or.inr (Or.inl ⟨z0,List.mem_cons_self,hz_eq.symm⟩)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d (z0 :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons,hna,hnb,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
theorem nrmD_mask (u:Bool) (d w:Nat) : nrmD u d w&&&d = nrmD u d w:=by
  unfold nrmD; split <;> simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_of_bit0_false (u:Bool) (d w:Nat) (hw : w.testBit 0 = false) :
    nrmD u d w = w&&&d:=by
  simp [nrmD,hw]
theorem nrmD_and_d {d:Nat} (hd0 : d.testBit 0 = true) (u:Bool) (w:Nat) :
    nrmD u d (w&&&d) = nrmD u d w:=by
  unfold nrmD
  rw [Nat.testBit_and,hd0,Bool.and_true,negD_mask,Nat.and_assoc,Nat.and_self]
theorem nrmD_neg {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true) (w:Nat) :
    nrmD true d (negD d w) = nrmD true d w:=by
  have hm0 : mask256.testBit 0 = true:=by decide
  unfold nrmD
  have hnb : (negD d w).testBit 0 = !w.testBit 0:=by
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,hd0,hm0,Bool.and_true,Bool.xor_true]
  rw [hnb]
  cases hw : w.testBit 0
  · simp [negD_invol hd]
  · simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_const_iff {d:Nat} (hd : d&&&mask256 = d) (u:Bool) (w:Nat) :
    (nrmD u d w ≠ 0 ∧ nrmD u d w ≠ d) ↔ ¬ IsConst d w:=by
  unfold nrmD
  have hnm : negD d w&&&d = negD d w:=by simp [negD,Nat.and_assoc,Nat.and_self]
  split
  · constructor
    · rintro ⟨h0,h1⟩ hc
      rcases negD_const hd hc with hn0 | hn1
      · exact h0 (hnm.symm.trans hn0)
      · exact h1 (hnm.symm.trans hn1)
    · intro hnc; refine ⟨fun h0=>?_,fun h1=>?_⟩
      · have:=negD_const hd (a:=negD d w) (Or.inl (hnm.trans h0))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
      · have:=negD_const hd (a:=negD d w) (Or.inr (hnm.trans h1))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
  · simp [IsConst,not_or]
theorem opD_bit {d:Nat} (hd : d&&&mask256 = d) (op a b i:Nat) (hdi : d.testBit i = true) :
    (opD d op a b).testBit i =
      if op==0 then a.testBit i&&b.testBit i
      else if op==1 then a.testBit i||b.testBit i
      else if op==2 then a.testBit i&&!(b.testBit i)
      else !(a.testBit i)&&b.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold opD; split_ifs <;>
    simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_bit {d:Nat} (hd : d&&&mask256 = d) (w i:Nat) (hdi : d.testBit i = true) :
    (nrmD true d w).testBit i = if w.testBit 0 then !(w.testBit i) else w.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold nrmD
  cases hw0 : w.testBit 0 <;>
    simp only [hw0,Bool.true_and,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,
      negD,Nat.testBit_and,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_opD {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (u:Bool) (op:Nat) (hop : allowedB u op = true) (a b:Nat) :
    ∃ op',allowedB u op' = true ∧
      nrmD u d (opD d op a b) = opD d op' (nrmD u d a) (nrmD u d b):=by
  cases u with
  | false =>
    rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨0,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,andD,Bool.false_and,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,Nat.testBit_and]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,orD,Bool.false_and,Bool.false_eq_true,ite_false]
        simp only [show (1==0) = false from rfl,show (1==1) = true from rfl,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · contradiction
    · contradiction
  | true =>
    have h4 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by
      rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    have hbit : ∀ (e:Nat),
        (∀ i,d.testBit i = true →
          (nrmD true d (opD d op a b)).testBit i =
          (opD d e (nrmD true d a) (nrmD true d b)).testBit i) →
        nrmD true d (opD d op a b) = opD d e (nrmD true d a) (nrmD true d b):=by
      intro e h; apply Nat.eq_of_testBit_eq; intro i
      by_cases hdi : d.testBit i = true
      · exact h i hdi
      · have hf : d.testBit i = false:=Bool.eq_false_iff.2 hdi
        have h1:=congrArg (fun v=>v.testBit i) (nrmD_mask true d (opD d op a b))
        have h2:=congrArg (fun v=>v.testBit i) (opD_mask_self d e (nrmD true d a) (nrmD true d b))
        simp only [Nat.testBit_and,hf,Bool.and_false] at h1 h2; exact h1.symm.trans h2
    rcases h4 with rfl | rfl | rfl | rfl <;>
      cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
theorem avail_nrm_mem {u:Bool} {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    {b:List Nat} {w:Nat} (h : Avail u d b w) (hnc : ¬ IsConst d w) :
    nrmD u d w ∈ b.map (nrmD u d):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact absurd hc hnc
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_and_d hd0]
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_neg hd hd0]
theorem pull_two {u:Bool} {d Y k ws} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD u d Y k ws)
    {b:List Nat} {a c:Nat} (op:Nat) (hop : allowedB u op = true)
    (ha : Avail u d b a) (hc : Avail u d b c)
    (hsub : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  set z:=nrmD u d (opD d op a c)
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmD u d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      obtain ⟨op',hop',hez⟩:=nrmD_opD hd hd0 u op hop a c
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        rcases opD_const_left hd hop hca with e0 | e1 | ec | ⟨rfl,en⟩
        · exact hznc (Or.inl e0)
        · exact hznc (Or.inr e1)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by rcases hcc with e | e <;> [exact Or.inl (ec.trans e); exact Or.inr (ec.trans e)])
          have hz_eq : z = nrmD u d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),ec,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by
            rcases negD_const hd hcc with e | e
            · exact Or.inl (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e))
            · exact Or.inr (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e)))
          have hz_eq : z = nrmD true d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        have hcm : opD d op a c = opD d (flipOp op) c a:=opD_comm d hop a c
        rcases opD_const_left hd (flipOp_allowed hop) hcc with e0 | e1 | ea | ⟨rfl,en⟩
        · exact hznc (Or.inl (hcm.symm ▸ e0))
        · exact hznc (Or.inr (hcm.symm ▸ e1))
        · have hz_eq : z = nrmD u d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),hcm,ea,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
        · have hz_eq : z = nrmD true d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),hcm,en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
      set a':=nrmD u d a
      set c':=nrmD u d c
      have ha'_mem : a' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=(nrmD_const_iff hd u a).2 ha_nc
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=(nrmD_const_iff hd u c).2 hc_nc
      have hne_ac : a' ≠ c':=by
        intro heq
        have hz_eq : opD d op' a' a' = a' ∨ opD d op' a' a' = 0:=by
          rcases allowed_cases hop' with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,andD,Nat.testBit_and] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,orD,Nat.testBit_and,Nat.testBit_or] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
        have hez' : z = opD d op' a' a':=by
          have : z = opD d op' a' c':=hez
          rw [← heq] at this; exact this
        rcases hz_eq with e | e
        · exact hzb ((hez'.trans e).symm ▸ ha'_mem)
        · exact hzp.1 (hez'.trans e)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (nrmD u d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have h1 : RunD u d Y k (opD d op' a' c' :: rest):=by
        rw [← hez]; exact Run.perm hp1 h
      set ka:=decide (a' ∈ rest)
      set kb:=decide (c' ∈ rest)
      set tail:=(rest.erase a').erase c'
      have htail_nd : tail.Nodup:=(hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail:=by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail:=(hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail:=by
        rw [mem_kept]; rintro (⟨_,h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)):=by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept,mem_kept,(hrest_nd.erase a').mem_erase_iff,hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka,kb]
      have h2:=Run.perm (hrest_perm.cons _) h1
      have hne0 : opD d op' a' c' ≠ 0:=fun h0=>hzp.1 (hez.trans h0)
      have hned : opD d op' a' c' ≠ d:=fun h1=>hzp.2 (hez.trans h1)
      have hnm : opD d op' a' c' ∉ (a' :: c' :: tail):=by
        rw [← hez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (by simpa [z,e] using ha'_mem)
        · exact hzb (by simpa [z,e] using hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD u d Y (k + 1) (a' :: c' :: tail):=Run.two op' ka kb hop' hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac,hna_tail],List.nodup_cons.2 ⟨hnc_tail,htail_nd⟩⟩
      refine ⟨k + 1,a' :: c' :: tail,le_rfl,hnd3,?_,?_,h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm,h⟩
theorem reach_to_run_aux {u:Bool} {d:Nat} {roots:List Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hr:NatReach u d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (nrmD u d)) → RunD u d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    have hsub' : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d):=by
      intro w hw; simpa [List.map_cons] using hsub w hw
    obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two hd hd0 hnd hprop hrun op hop ha hc hsub'
    obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem reach_to_run {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : ¬ IsConst d T) (hr:NatReach u d roots p bank) (ha : Avail u d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD u d (T&&&d) s ws:=by
  have hTmem : T&&&d ∈ bank.map (nrmD u d):=by
    have:=avail_nrm_mem hd hd0 ha hnc
    rwa [nrmD_of_bit0_false u d T hT0] at this
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (nrmD u d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hTmem
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux hd hd0 hr (List.nodup_singleton _) hprop hsub Run.done
  have hrmap : roots.map (nrmD u d) = roots.map (·&&&d):=by
    apply List.map_congr_left
    intro r hr_m
    have h0:=List.all_eq_true.1 hR0 r hr_m
    simp only [Bool.not_eq_true'] at h0
    exact nrmD_of_bit0_false u d r h0
  rw [hrmap] at hsub'
  exact ⟨s,ws,by omega,hnd,hsub',hrun⟩
theorem runD_bits {u d y s ws} (hd : d&&&mask256 = d) (h : RunD u d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i = w.testBit j) : y.testBit i = y.testBit j:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hi] at this; exact this
  have hmj : mask256.testBit j = true:=by
    have:=congrArg (fun v=>v.testBit j) hd; simp [Nat.testBit_and,hj] at this; exact this
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [opD,andD,orD,negD,ha,hb,hi,hj,hmi,hmj]
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem runD_bits_le_mono {d y s ws} (h : RunD false d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j:=by
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [opD,andD,beq_self_eq_true,ite_true,Nat.testBit_and,hi,hj,Bool.and_true]; grind
      · simp only [opD,orD,beq_self_eq_true,ite_true,ite_false,Nat.testBit_and,Nat.testBit_or,hi,hj,Bool.and_true]; grind
      · contradiction
      · contradiction
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem lower_base {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} (h : availB u d roots T = false) :
    Lower u d roots T 1:=by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht:=(availB_iff u d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p=>omega
def moveBits (tag d w:Nat):Nat :=
  ((w&&&tag) <<< d)|||((w >>> d)&&&tag) |||
    (w^^^((w&&&tag)|||(w&&&(tag <<< d))))
theorem moved (tag d i w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i):=by
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  simp only [moveBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind
theorem move_hom (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) (a b:Nat) :
    moveBits tag d (a&&&b) = (moveBits tag d a&&&moveBits tag d b) ∧
    moveBits tag d (a|||b) = (moveBits tag d a|||moveBits tag d b) ∧
    moveBits tag d (a^^^b) = (moveBits tag d a^^^moveBits tag d b):=by
  refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,moved tag d i _ h] <;>
    split_ifs <;> simp
theorem move_zero (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) : moveBits tag d 0 = 0:=by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp
def applyMoves (ms:List (Nat × Nat)) (w:Nat):Nat :=
  ms.foldl (fun acc p=>moveBits p.1 p.2 acc) w
def moveOK256 (p:Nat × Nat):Bool :=
  (p.1&&&(p.1 <<< p.2)==0)&&(moveBits p.1 p.2 mask256==mask256)
theorem applyMoves_hom (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b,applyMoves ms (a&&&b) = applyMoves ms a&&&applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a|||b) = applyMoves ms a|||applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a^^^b) = applyMoves ms a^^^applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256:=by
  induction ms with
  | nil=>exact ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    obtain ⟨⟨hz,hm⟩,hps⟩:=hok
    obtain ⟨hand,hor,hxor,h0,h256⟩:=ih hps
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves,List.foldl_cons,move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves,List.foldl_cons,hm]; exact h256
theorem move_invol (tag d w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w:=by
  apply Nat.eq_of_testBit_eq; intro i
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1,ite_true,moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false:=by
      have htd:=congrArg (fun v:Nat=>v.testBit (d + i)) h
      simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at htd
      have hge : d ≤ d + i:=Nat.le_add_right d i
      have hsub : d + i - d = i:=Nat.add_sub_cancel_left d i
      simp [hge,hsub,h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true:=by
      simp [Nat.testBit_shiftLeft,Nat.le_add_right,Nat.add_sub_cancel_left,h1]
    simp [h2,h3,Nat.add_sub_cancel_left]
  · simp only [h1,ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2,ite_true,moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h2
      simp [h2.2,Nat.add_sub_of_le h2.1]
    · simp [h1,h2,moved tag d i w h]
theorem applyMoves_inj (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms):=by
  induction ms with
  | nil=>intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves,List.foldl_cons] at h
    have h1:=ih hok.2 h
    have:=congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1,move_invol p.1 p.2 b hok.1.1] at this
theorem applyMoves_opD (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd : applyMoves ms d2 = d1) (op a b:Nat) :
    applyMoves ms (opD d2 op a b) = opD d1 op (applyMoves ms a) (applyMoves ms b):=by
  obtain ⟨hand,hor,hxor,_,h256⟩:=applyMoves_hom ms hok
  unfold opD; split_ifs <;> simp only [andD,orD,negD,hand,hor,hxor,h256,hd]
theorem applyMoves_runD {u d Y s} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD u d Y s ws) :
    RunD u d Y s (ws.map (applyMoves ms)):=by
  obtain ⟨_,_,_,h0,_⟩:=applyMoves_hom ms hok
  have hinj:=applyMoves_inj ms hok
  rw [← hY]
  induction h using Run.fold with
  | done=>exact Run.done
  | perm hp _ ih=>exact Run.perm (hp.map _) ih
  | @two s a b r op ka kb hop hne0 hned hnm _ ih =>
    have eop:=applyMoves_opD ms hok hd op a b
    have e1 : (opD d op a b :: kept ka a (kept kb b r)).map (applyMoves ms) =
        opD d op (applyMoves ms a) (applyMoves ms b) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))):=by
      simp [kept_map,eop]
    rw [e1] at ih
    refine Run.two op ka kb hop ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop,← List.map_cons,← List.map_cons,List.mem_map]; rintro ⟨x,hx,he⟩; exact hnm (hinj he ▸ hx)
theorem reach_map_moves {u:Bool} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1)
    {roots1 roots2:List Nat} (hroots : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r)) :
    ∀ {p bank},NatReach u d2 roots2 p bank →
      ∃ bank',NatReach u d1 roots1 p bank' ∧ ∀ v ∈ bank,Avail u d1 bank' (applyMoves ms v):=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hav : ∀ {b b' w},(∀ v ∈ b,Avail u d1 b' (applyMoves ms v)) →
      Avail u d2 b w → Avail u d1 b' (applyMoves ms w):=by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
    · exact Or.inl (Or.inl (by rw [← hd,← hand,hz,h0]))
    · exact Or.inl (Or.inr (by rw [← hd,← hand,h1]))
    · have hve : applyMoves ms v&&&d1 = applyMoves ms w&&&d1:=by rw [← hd,← hand,← hand,he]
      exact avail_of_eq hve (hbb v hv)
    · have hve : applyMoves ms v&&&d1 = negD d1 (applyMoves ms w)&&&d1:=by
        rw [← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
      have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
      exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1,rfl,hroots⟩
  | succ p ih =>
    intro bank hr
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    obtain ⟨b',hrb',hbb⟩:=ih hrb
    have ha':=hav hbb ha; have hc':=hav hbb hc
    refine ⟨opD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
      ⟨b',applyMoves ms a,applyMoves ms c,op,hop,rfl,hrb',ha',hc'⟩,?_⟩
    intro v hv; rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inr (Or.inl ⟨opD d1 op (applyMoves ms a) (applyMoves ms c),List.mem_cons_self,by
        rw [applyMoves_opD ms hok hd]⟩)
    · exact avail_cons _ _ (hbb v hv)
theorem lower_iso {u:Bool} {d1 d2 T1 T2 L:Nat} {roots1 roots2:List Nat}
    (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r=>availB u d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower u d1 roots1 T1 L) : Lower u d2 roots2 T2 L:=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r):=fun r hr =>
    (availB_iff u _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank',hrb',hbb⟩:=reach_map_moves ms hok hd1 hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl (Or.inl (by rw [← hT,← hd,← hand,hz,h0]))
  · exact Or.inl (Or.inr (by rw [← hT,← hd,← hand,ho]))
  · have hve : applyMoves ms v&&&d1 = T1&&&d1:=by rw [← hT,← hd,← hand,← hand,he]
    exact avail_of_eq hve (hbb v hv)
  · have hve : applyMoves ms v&&&d1 = negD d1 T1&&&d1:=by
      rw [← hT,← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
    have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
    exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
def pairOK (d T:Nat) (p:Nat × Nat):Bool :=
  d.testBit p.1&&d.testBit p.2&&(T.testBit p.1 != T.testBit p.2)
def essOK (d T:Nat) (roots:List Nat) (a:Nat) (p:Nat × Nat):Bool :=
  pairOK d T p&&roots.all (fun v=>(v==a)||(v.testBit p.1==v.testBit p.2))
theorem countP_ge_sublist (p:Nat → Bool) {xs ys:List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs,a ∈ ys) (hall : ∀ a ∈ xs,p a = true) :
    xs.length ≤ ys.countP p:=by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih =>
    have ⟨hna,hnd'⟩:=List.nodup_cons.1 hnd
    have ham : a ∈ ys:=hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a):=List.perm_cons_erase ham
    rw [hperm.countP_eq,List.countP_cons,hall a List.mem_cons_self]
    have ih':=ih hnd' (fun x hx=>by
      have hne : x ≠ a:=fun e=>hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx=>hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true,List.length_cons]
    omega
theorem lower_slice {u:Bool} {d dSub T TSub L:Nat} {roots rootsSub:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB u dSub rootsSub) = true)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>isConstB dSub e.1&&essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true)
    (hprior : Lower u dSub rootsSub TSub L) :
    Lower u d roots T (L + singles.length):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T&&&d):=by
    intro h
    have e : (T&&&d)&&&dSub = TSub&&&dSub:=by
      rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hws_av : ∀ w ∈ ws,Avail u dSub rootsSub w:=by
    intro w hw
    obtain ⟨r,hr_m,rfl⟩:=List.mem_map.1 (hws_sub w hw)
    have hav:=(availB_iff u _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub]) hav
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hncSub' hrun (p:=0) (bank:=rootsSub) rfl hws_av
  have hTSub_av : Avail u dSub next TSub:=avail_of_eq (by
    rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht
  have hL : L ≤ q:=hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [Bool.and_eq_true,essOK,pairOK,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨_,⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst,isConstB dSub a = true:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt:=countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega
theorem lower_ess_count {u:Bool} {d T:Nat} {roots:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : isConstB d T = false)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true) :
    Lower u d roots T (singles.length - 1):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,_,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [essOK,pairOK,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hcnt:=countP_ge_sublist (fun _=>true) hs_nd hsin_mem (fun _ _=>rfl)
  simp only [List.length_map,List.countP_true] at hcnt
  have hlen:=run_len hrun
  omega
def stepOp (u:Bool) (d:Nat) (st:Nat × List Nat) (g:Nat × Nat × Nat):Nat × List Nat :=
  if allowedB u g.1 then
    let om:=opD d g.1 g.2.1 g.2.2
    if availB u d st.2 om then st
    else if availB u d st.2 g.2.1&&availB u d st.2 g.2.2 then (st.1 + 1,om :: st.2)
    else st
  else st
def runOps (u:Bool) (d:Nat) (st:Nat × List Nat) (ops:List (Nat × Nat × Nat)):Nat × List Nat :=
  ops.foldl (stepOp u d) st
theorem getD_mem {xs:List Nat} {i:Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi
theorem avail_of_availB_pool {u:Bool} {d:Nat} (hd : d&&&mask256 = d)
    {bank pool:List Nat} (hsup : ∀ v ∈ pool,Avail u d bank v) {w:Nat}
    (hb : availB u d pool w = true) : Avail u d bank w:=by
  rcases (availB_iff u d pool w).1 hb with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl hc
  · exact avail_of_eq he (hsup v hv)
  · have hneg:=avail_neg hd (hsup v hv)
    have he' : negD d v&&&d = w&&&d:=by
      rw [← negD_mask,he,negD_invol hd,Nat.and_assoc,Nat.and_self]
    exact avail_of_eq he' hneg
theorem stepOp_sound {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {roots bank:List Nat}
    (st:Nat × List Nat) (g:Nat × Nat × Nat)
    (hr:NatReach u d roots st.1 bank) (hsup : ∀ v ∈ st.2,Avail u d bank v) :
    ∃ bank',NatReach u d roots (stepOp u d st g).1 bank' ∧ ∀ v ∈ (stepOp u d st g).2,Avail u d bank' v:=by
  unfold stepOp; dsimp only
  split
  · rename_i hop
    split
    · exact ⟨bank,hr,hsup⟩
    · split
      · rename_i hab
        simp only [Bool.and_eq_true] at hab
        have ha:=avail_of_availB_pool hd hsup hab.1
        have hb:=avail_of_availB_pool hd hsup hab.2
        refine ⟨opD d g.1 g.2.1 g.2.2 :: bank,⟨bank,g.2.1,g.2.2,g.1,hop,rfl,hr,ha,hb⟩,?_⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inr (Or.inl ⟨_,List.mem_cons_self,rfl⟩)
        · exact avail_cons _ _ (hsup v hv)
      · exact ⟨bank,hr,hsup⟩
  · exact ⟨bank,hr,hsup⟩
theorem runOps_sound {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {roots:List Nat}
    (ops:List (Nat × Nat × Nat)) :
    ∀ (st:Nat × List Nat) (bank:List Nat),
      NatReach u d roots st.1 bank → (∀ v ∈ st.2,Avail u d bank v) →
      ∃ bank',NatReach u d roots (runOps u d st ops).1 bank' ∧ ∀ v ∈ (runOps u d st ops).2,Avail u d bank' v:=by
  induction ops with
  | nil=>intro st bank hr hsup; exact ⟨bank,hr,hsup⟩
  | cons g ops ih =>
    intro st bank hr hsup
    obtain ⟨bank1,hr1,hsup1⟩:=stepOp_sound hd st g hr hsup
    exact ih (stepOp u d st g) bank1 hr1 hsup1
def checkPool (u:Bool) (dSub LSub s:Nat) (st:Nat × List Nat) (ws:List Nat):Bool :=
  decide (s + st.1 < LSub + ws.countP (isConstB dSub))&&ws.all (availB u dSub st.2)
theorem checkPool_sound {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (st:Nat × List Nat) (bank:List Nat)
    (hrb:NatReach u dSub rootsSub st.1 bank) (hsb : ∀ v ∈ st.2,Avail u dSub bank v)
    (hchk : checkPool u dSub LSub s st ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  intro hrun
  simp only [checkPool,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨hineq,hall⟩:=hchk
  have hws_av : ∀ w ∈ ws,Avail u dSub bank w:=fun w hw =>
    avail_of_availB_pool hdSub hsb (List.all_eq_true.1 hall w hw)
  have hnc' : ¬ IsConst dSub (T&&&d):=by
    intro h; have e : (T&&&d)&&&dSub = TSub&&&dSub:=by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hnc' hrun hrb hws_av
  have hL:=hprior q next hq (avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht)
  omega
def subValidB (d dSub T TSub:Nat):Bool :=
  (dSub&&&mask256==dSub)&&(dSub&&&d==dSub)&&(T&&&dSub==TSub&&&dSub)&&!(isConstB dSub TSub)
theorem cpcs {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (ops:List (Nat × Nat × Nat)) (g:Nat × Nat × Nat)
    (hchk : checkPool u dSub LSub s (stepOp u dSub (runOps u dSub (0,rootsSub) ops) g) ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  have hsup0 : ∀ v ∈ rootsSub,Avail u dSub rootsSub v:=fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)
  obtain ⟨bank1,hr1,hsup1⟩:=runOps_sound hv.1.1.1 ops (0,rootsSub) rootsSub rfl hsup0
  obtain ⟨bank2,hr2,hsup2⟩:=stepOp_sound hv.1.1.1 _ g hr1 hsup1
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior _ bank2 hr2 hsup2 hchk
theorem checkRootSub_sound {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (hchk : checkPool u dSub LSub s (0,rootsSub) ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior (0,rootsSub) rootsSub rfl (fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)) hchk
def coversP (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  if !u then
    pairs.all (fun p=>ws.any (fun w=>!w.testBit p.1&&w.testBit p.2))
  else
    pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : coversP u pairs ws = true:=by
  cases u with
  | false =>
    simp only [coversP,Bool.not_false,ite_true,List.all_eq_true,List.any_eq_true]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have hle:=runD_bits_le_mono h v1 u1 hp.1.1.2 hp.1.1.1 (fun w hw=>by
      have hbad:=hall w hw
      cases hu : w.testBit u1 <;> cases hv : w.testBit v1 <;> simp_all)
    rw [hp.1.2,hp.2] at hle; contradiction
  | true =>
    simp only [coversP,Bool.not_true,Bool.false_eq_true,ite_false,List.all_eq_true,List.any_eq_true,bne_iff_ne]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2,hp.2] at heq; contradiction
def unorientedCov (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem unorientedCov_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : unorientedCov pairs ws = true:=by
  simp only [unorientedCov,List.all_eq_true,List.any_eq_true,bne_iff_ne]
  intro ⟨u1,v1⟩ hm
  have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
  by_contra! hall
  have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2,hp.2] at heq; contradiction
def maskP (m:Nat):Nat:=2 ^ m - 1
def projBit (rs:List Nat) (w:Nat):Nat :=
  rs.foldr (fun r acc=>(acc <<< 1)|||(if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs:List Nat) (w:Nat) (i:Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false:=by
  induction rs generalizing i with
  | nil=>simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false:=by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1,Bool.or_false]; exact ih i
def opP (mp op:Nat) (pa pb:Nat):Nat :=
  if op==0 then pa&&&pb
  else if op==1 then pa|||pb
  else if op==2 then pa&&&(pb^^^mp)
  else (pa^^^mp)&&&pb
theorem projBit_opD {dm:Nat} (hd : dm&&&mask256 = dm) {rs:List Nat}
    (hrs : ∀ r ∈ rs,dm.testBit r = true) (op a b:Nat) :
    projBit rs (opD dm op a b) = opP (maskP rs.length) op (projBit rs a) (projBit rs b):=by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < rs.length
  · have hdr:=hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true:=by
      have:=congrArg (fun v=>v.testBit rs[i]) hd; simp [Nat.testBit_and,hdr] at this; exact this
    unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_true,andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_true,hdr,hmr,Bool.and_true,Bool.xor_true] <;>
      (cases a.testBit rs[i] <;> cases b.testBit rs[i] <;> rfl)
  · unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_false,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_false,Bool.false_and,Bool.and_false,Bool.false_or,Bool.xor_false]
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs:List α) (acc i:Nat) :
    (xs.foldl (fun a x=>a|||g x) acc).testBit i = (acc.testBit i||xs.any (fun x=>(g x).testBit i)):=by
  induction xs generalizing acc with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def colB (mp:Nat) (oriented:Bool) (p:Nat × Nat):Nat :=
  if oriented then (p.1^^^mp)&&&p.2 else p.1^^^p.2
def coversD (u:Bool) (mp:Nat) (dws:List (Nat × Nat × Nat)):Bool :=
  dws.foldl (fun acc d=>acc|||colB mp (!u) d.2) 0==mp
theorem coversD_eq (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat) :
    coversD u (maskP pairs.length) (ws.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) =
      coversP u pairs ws:=by
  set r1s:=pairs.map Prod.fst
  set r2s:=pairs.map Prod.snd
  set mp:=maskP pairs.length
  have hr1 : r1s.length = pairs.length:=List.length_map _
  have hr2 : r2s.length = pairs.length:=List.length_map _
  unfold coversD coversP
  cases u with
  | false =>
    simp only [Bool.not_false,colB,ite_true]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
        Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
            Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true,r1s,r2s,List.getElem_map]
          exact hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Nat.testBit_two_pow_sub_one,decide_false,Bool.xor_false,Bool.and_false,not_false_eq_true,Bool.false_eq_true]
  | true =>
    simp only [Bool.not_true,colB,Bool.false_eq_true,ite_false]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s,bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,r1s,r2s,List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Bool.xor_false,Bool.false_eq_true,not_false_eq_true]
theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs:List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x==f a) = false:=beq_false_of_ne (fun e=>h (hinj e))
      have hx : (x==a) = false:=beq_false_of_ne h
      simp [hf,hx,ih]
def value6 (a b c d e f:Bool):Nat :=
  let x:=b.toNat + c.toNat
  let y:=(!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)
theorem value6_and : ∀ a b c d e f g h i j l m:Bool,
    value6 (a&&g) (b&&h) (c&&i) (d&&j) (e&&l) (f&&m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem value6_or : ∀ a b c d e f g h i j l m:Bool,
    value6 (a||g) (b||h) (c||i) (d||j) (e||l) (f||m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem score_bound {d y s ws} (h : RunD false d y s ws) (hl : ws.length = s + 1)
    (v:Nat → Nat) (hand : ∀ a b,v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b,v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | two op ka kb hop _ _ _ h ih =>
    have hh:=run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih':=ih (by simp [kept]; omega)
    rcases allowed_cases hop with rfl | rfl | ⟨hc,_⟩ | ⟨hc,_⟩
    · simp only [opD,beq_self_eq_true,ite_true,kept,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons] at ih' ⊢
      grw [← Nat.add_assoc,← hand]; exact ih'
    · simp only [opD,beq_self_eq_true,ite_true,ite_false,kept,Bool.false_eq_true,List.map_cons,List.sum_cons] at ih' ⊢
      grw [← Nat.add_assoc,← hor]; exact ih'
    · contradiction
    · contradiction
def eval6 (a b c d e f v:Nat):=value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)
theorem eval6_bound {dm y s ws} (h : RunD false dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f:Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum:=by
  apply score_bound h hl
  · intro v w
    simpa only [eval6,andD,Nat.testBit_and,ha,hb,hc,hd,he,hf,Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6,orD,Nat.testBit_and,Nat.testBit_or,ha,hb,hc,hd,he,hf,Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
def sumBelow (v:Nat → Nat):List Nat → Nat → Bool
  | [],n=>n != 0
  | w :: ws,n=>decide (v w < n)&&sumBelow v ws (n - v w)
theorem sumBelow_iff (v:Nat → Nat) (ws:List Nat) (n:Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n:=by
  induction ws generalizing n with
  | nil=>simp [sumBelow]
  | cons w ws ih=>rw [sumBelow,Bool.and_eq_true,decide_eq_true_eq,ih,List.map_cons,List.sum_cons]; omega
def scoreCheck (dm y s:Nat) (ws:List Nat) (code:Nat):Bool :=
  let a:=code&&&255
  let b:=(code >>> 8)&&&255
  let c:=(code >>> 16)&&&255
  let d:=(code >>> 24)&&&255
  let e:=(code >>> 32)&&&255
  let f:=(code >>> 40)&&&255
  dm.testBit a&&dm.testBit b&&dm.testBit c&&dm.testBit d&&dm.testBit e&&dm.testBit f &&
    ws.length==s + 1&&sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)
theorem scoreCheck_no {dm y s ws} (h : RunD false dm y s ws) (code:Nat) :
    scoreCheck dm y s ws code = false:=by
  unfold scoreCheck
  by_cases hok : dm.testBit (code&&&255) = true ∧ dm.testBit ((code >>> 8)&&&255) = true ∧
      dm.testBit ((code >>> 16)&&&255) = true ∧ dm.testBit ((code >>> 24)&&&255) = true ∧
      dm.testBit ((code >>> 32)&&&255) = true ∧ dm.testBit ((code >>> 40)&&&255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha,hb,hc,hd,he,hf,hl⟩:=hok
    simp only [ha,hb,hc,hd,he,hf,hl,beq_self_eq_true,Bool.true_and]
    by_contra hbad
    have hsum:=(sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht:=Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true,beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1,ht.1.1.1.1.1.1.2,ht.1.1.1.1.1.2,ht.1.1.1.1.2,ht.1.1.1.2,ht.1.1.2,ht.1.2⟩
def scr (u:Bool) (dm y s:Nat) (pool:List Nat) (zs:List Nat):Bool :=
  !u&&zs.length==s + 1&&pool.any (scoreCheck dm y s zs)
theorem scr_no {u:Bool} {dm y s:Nat} (pool:List Nat) {zs:List Nat}
    (h : RunD u dm y s zs) : scr u dm y s pool zs = false:=by
  cases u with
  | true=>simp [scr]
  | false =>
    unfold scr; simp only [Bool.not_false,Bool.true_and]
    rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
    intro x _; rw [scoreCheck_no h x]; simp
def opsOf (u:Bool):List Nat:=if u then [0,1,2,3] else [0,1]
theorem mem_opsOf {u:Bool} {op:Nat} (hop : allowedB u op = true) : op ∈ opsOf u:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> decide
  · cases u <;> decide
  · decide
  · decide
def nextD (u:Bool) (dm:Nat) (slack:Nat) (ws:List Nat) (f : (Nat × Nat × Nat) → List Nat → Bool):Bool :=
  ws.any fun a =>
    let ra:=ws.erase a
    ra.any fun b =>
      a ≤ b&&(let r:=ra.erase b
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(ws.contains w) &&
            (f g (w :: r)||(slack ≥ 1&&(f g (w :: a :: r)||f g (w :: b :: r))) ||
              (slack ≥ 2&&f g (w :: a :: b :: r))))
theorem nextD_two_sorted {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pp:=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hb:=pp.mem_iff.1 List.mem_cons_self
  have pr:=(pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (opD dm op a b) = false:=by
    cases h : ws.contains (opD dm op a b) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (opD dm op a b != 0) = true:=bne_iff_ne.2 h0
  have hdb : (opD dm op a b != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨op,mem_opsOf hop,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf (op,a,b) _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht,Bool.true_or,Bool.or_true,Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hop hab p h0 hd hnm h f hf
  · have he : opD dm op a b = opD dm (flipOp op) b a:=opD_comm dm hop a b
    have hnm' : opD dm (flipOp op) b a ∉ (b :: a :: rest):=by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (op:=flipOp op) (ka:=kb) (kb:=ka) (flipOp_allowed hop) hba
      ((List.Perm.swap _ _ _).trans p) (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {u:Bool} {dm y t ws} (h : RunD u dm y t ws) :
    ∀ s,t = s + 1 → ∀ zs,ws.Perm zs → ∀ f : (Nat × Nat × Nat) → List Nat → Bool,
      (∀ g ys,RunD u dm y s ys → f g ys = true) →
      nextD u dm (s + 2 - zs.length) zs f = true:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro s he zs q; exact ih s he zs (p.trans q)
  | two op ka kb hop h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_two hop p h0 hd hnm h f hf
def span (f:Nat → Bool):Nat → Nat → Bool
  | 0,_=>true
  | n + 1,i=>f i&&span f n (i + 1)
theorem span_ok {f n o} (h : span f n o = true) : ∀ i,o ≤ i → i < o + n → f i = true:=by
  induction n generalizing o with
  | zero=>omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem range_split {P:Nat → Prop} {lo mid hi:Nat}
    (h1 : ∀ i,lo ≤ i → i < mid → P i) (h2 : ∀ i,mid ≤ i → i < hi → P i) :
    ∀ i,lo ≤ i → i < hi → P i:=fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def fld (T w i:Nat):Nat :=
  (T >>> (w * i))&&&(if w==32 then 4294967295 else if w==52 then 4503599627370495 else if w==256 then mask256 else 2 ^ w - 1)
def bsr (read:Nat → Nat) (h:Nat):Nat → Nat → Nat → Nat
  | 0,lo,_=>lo
  | f + 1,lo,hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w:Nat):Nat :=
  let x:=(((w&&&4294967295)^^^seed) * 2654435761 +
            (((w >>> 32)&&&4294967295)^^^seed) * 2246822519 +
            (((w >>> 64)&&&4294967295)^^^seed) * 3266489917 +
            (((w >>> 96)&&&4294967295)^^^seed) * 668265263 +
            (((w >>> 128)&&&4294967295)^^^seed) * 374761393 +
            (((w >>> 160)&&&4294967295)^^^seed) * 1274126177 +
            (((w >>> 192)&&&4294967295)^^^seed) * 2869860233 +
            (((w >>> 224)&&&4294967295)^^^seed) * 1640531527)&&&4294967295
  let y:=((x^^^(x >>> 16)) * 2246822519)&&&4294967295
  ((y^^^(y >>> 13)) * 3266489917)&&&4294967295
def hz (seed:Nat):List Nat → Nat
  | []=>0
  | w :: t=>hw256 seed w + hz seed t
def hk (seed:Nat) (zs:List Nat):Nat:=hz seed zs&&&4294967295
def found (S:Nat → Nat → List Nat) (N:Nat → Nat) (idx:Nat → List Nat → Nat)
    (s:Nat) (zs:List Nat):Bool :=
  decide (idx s zs < N s)&&zs.isPerm (S s (idx s zs))
def foundH (S:Nat → Nat → List Nat) (N:Nat → Nat) (htAt:Nat → Nat → Nat)
    (idxH:Nat → Nat → Nat) (s h:Nat) (zs:List Nat):Bool :=
  let i:=idxH s h
  decide (i < N s)&&(htAt s i==h)&&zs.isPerm (S s i)
def nextD_decor (u:Bool) (dm mp:Nat) (slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  dws.any fun da =>
    let a:=da.1
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b&&(let r:=ra.erase db
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
            let dw:=(w,opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
            (f g (dw :: r)||(slack ≥ 1&&(f g (dw :: da :: r)||f g (dw :: db :: r))) ||
              (slack ≥ 2&&f g (dw :: da :: db :: r))))
theorem nextD_decor_gen (u:Bool) (dm mp:Nat) (dec:Nat → Nat × Nat × Nat)
    (hfst : ∀ w,(dec w).1 = w)
    (hop : ∀ op a b,(opD dm op a b,opP mp op (dec a).2.1 (dec b).2.1,opP mp op (dec a).2.2 (dec b).2.2) = dec (opD dm op a b))
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_decor u dm mp slack (ws.map dec) g = nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  have hinj : Function.Injective dec:=fun x y h=>by rw [← hfst x,← hfst y,h]
  have herase : ∀ (l:List Nat) x,(l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x=>erase_map_inj dec hinj l x
  have hcont : ∀ (l:List Nat) w,(l.map dec).any (fun x=>x.1==w) = l.contains w:=by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map,Function.comp_def,hfst,herase,hcont,hop,List.map_cons]
theorem nextD_decor_eq (u:Bool) {dm:Nat} (hd : dm&&&mask256 = dm)
    (pairs:List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true)
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    let dec:=fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)
    nextD_decor u dm (maskP pairs.length) slack (ws.map dec) g =
      nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro op a b
    simp only [dec,projBit_opD hd hr1,projBit_opD hd hr2,List.length_map]
def addC (x:Nat) (c:Nat × Nat × Nat):Nat × Nat × Nat :=
  (c.1|||x,c.2.1|||(c.1&&&x),c.2.2|||(c.2.1&&&x))
def cov3 (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)):Nat × Nat × Nat :=
  dws.foldl (fun c dw=>addC (colB mp d dw.2) c) (0,0,0)
def takeOne (c:Nat × Nat × Nat) (x:Nat):Nat:=(c.1^^^x)|||c.2.1
def takeTwo (c:Nat × Nat × Nat) (x y:Nat):Nat :=
  (c.1^^^(x|||y))|||(c.2.1&&&(x^^^y))|||c.2.2
theorem cov3_bit (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)) (i:Nat) :
    let k:=dws.countP (fun dw=>(colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k):=by
  have hgen : ∀ (xs:List (Nat × Nat × Nat)) (c:Nat × Nat × Nat) (k0:Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k:=k0 + xs.countP (fun dw=>(colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k):=by
    intro xs
    induction xs with
    | nil=>intro c k0 ⟨h1,h2,h3⟩; simp [h1,h2,h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1,h2,h3⟩
      simp only [List.foldl_cons,List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)):=by
        simp only [addC,Nat.testBit_or,Nat.testBit_and,h1,h2,h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb,Nat.le_add_left]
      have ih':=ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb,↓reduceIte,Bool.false_eq_true,Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih'
  simpa only [cov3,Nat.zero_testBit,Nat.zero_add] using hgen dws (0,0,0) 0 (by simp)
theorem cov3_perm (mp:Nat) (d:Bool) {xs ys:List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys:=by
  have heq : ∀ i,(cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i:=by
    intro i
    obtain ⟨a1,a2,a3⟩:=cov3_bit mp d xs i
    obtain ⟨b1,b2,b3⟩:=cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm,a2.trans b2.symm,a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i=>(heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.2)
theorem takeOne_eq (mp:Nat) (d:Bool) (a:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,_⟩:=cov3_bit mp d (a :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeOne,Nat.testBit_or,Nat.testBit_xor,h1,h2,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,decide_true,Bool.xor_false,Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 1 ≤ k + 3 by omega,
      decide_true,Bool.xor_true,Bool.or_true,Bool.or_false]
theorem takeTwo_eq (mp:Nat) (d:Bool) (a b:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,h3⟩:=cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeTwo,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h1,h2,h3,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha,hb,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega,show 2 ≤ k + 3 + 1 + 1 by omega,show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true,Bool.xor_true,Bool.xor_false,Bool.or_true,Bool.or_false,Bool.and_true,Bool.and_false])
theorem cov3_coversD (u:Bool) (mp:Nat) (dw:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2==mp) = coversD u mp (dw :: rest):=by
  have e : ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2) =
      (dw :: rest).foldl (fun acc x=>acc|||colB mp (!u) x.2) 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1,_,_⟩:=cov3_bit mp (!u) rest i
    rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,Nat.testBit_or,h1,List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw=>(colB mp (!u) dw.2).testBit i)) =
        rest.any (fun x=>(colB mp (!u) x.2).testBit i):=by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.succ_le_iff,List.countP_pos_iff,List.any_eq_true]
    rw [hp,Bool.or_comm]
  unfold coversD; exact congrArg (·==mp) e
def nextD_cov (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  let ori:=!u
  let cov:=cov3 mp ori dws
  dws.any fun da =>
    let a:=da.1
    let ca:=colB mp ori da.2
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b &&
        (let cb:=colB mp ori db.2
         let base0:=takeTwo cov ca cb
         let base1a:=takeOne cov cb
         let base1b:=takeOne cov ca
         let r:=ra.erase db
         (opsOf u).any fun op =>
           let pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
           let cz:=colB mp ori pz
           let ok0:=(base0|||cz)==mp
           let ok1a:=slack ≥ 1&&((base1a|||cz)==mp)
           let ok1b:=slack ≥ 1&&((base1b|||cz)==mp)
           let ok2:=slack ≥ 2&&((cov.1|||cz)==mp)
           (ok0||ok1a||ok1b||ok2) &&
           (let w:=opD dm op a b
            let g:=(op,a,b)
            w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
              let dw:=(w,pz)
              ((ok0&&f g (dw :: r))||(ok1a&&f g (dw :: da :: r)) ||
               (ok1b&&f g (dw :: db :: r))||(ok2&&f g (dw :: da :: db :: r)))))
theorem nextD_cov_eq (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_cov u dm mp slack dws g =
      nextD_decor u dm mp slack dws (fun opab dzs=>coversD u mp dzs&&g opab dzs):=by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨da,hda,db,hdb,hab,op,hop,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with ((⟨hu0,hf0⟩ | ⟨⟨hsl1,hu1a⟩,hf1a⟩) | ⟨⟨hsl1,hu1b⟩,hf1b⟩) | ⟨⟨hsl2,hu2⟩,hf2⟩
    · left; left; exact ⟨hcov0 ▸ hu0,hf0⟩
    · left; right; exact ⟨hsl1,Or.inl ⟨hcov1a ▸ hu1a,hf1a⟩⟩
    · left; right; exact ⟨hsl1,Or.inr ⟨hcov1b ▸ hu1b,hf1b⟩⟩
    · right; exact ⟨hsl2,hcov2 ▸ hu2,hf2⟩
  · rintro ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with (⟨hc0,hg0⟩ | ⟨hsl1,⟨hc1a,hg1a⟩ | ⟨hc1b,hg1b⟩⟩) | ⟨hsl2,hc2',hg2⟩
    · have u0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov0.symm ▸ hc0
      exact ⟨Or.inl (Or.inl (Or.inl u0)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inl ⟨u0,hg0⟩))⟩
    · have u1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov1a.symm ▸ hc1a
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1,u1a⟩)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inr ⟨⟨hsl1,u1a⟩,hg1a⟩))⟩
    · have u1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) = true:=hcov1b.symm ▸ hc1b
      exact ⟨Or.inl (Or.inr ⟨hsl1,u1b⟩),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inr ⟨⟨hsl1,u1b⟩,hg1b⟩)⟩
    · have u2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) = true:=hcov2.symm ▸ hc2'
      exact ⟨Or.inr ⟨hsl2,u2⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,u2⟩,hg2⟩⟩
def bar (u:Bool) (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat) (pool:List Nat)
    (mkCut:Nat → Nat → (Nat × Nat × Nat) → List Nat → Bool):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    !(nextD_cov u dm mp (s + 2 - dws.length) dws fun g dzs =>
        let zs:=dzs.map Prod.fst
        !(scr u dm Y s pool zs)&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz)))
def barP (u:Bool) (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat) (pool:List Nat)
    (mkPools:Nat → Nat → List (Nat × Nat × (Nat × List Nat))):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    match mkPools (s + 1) i with
    | [] =>
      !(nextD_cov u dm mp (s + 2 - dws.length) dws fun _ dzs =>
          let zs:=dzs.map Prod.fst
          !(scr u dm Y s pool zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
    | p :: ps =>
      !(nextD_cov u dm mp (s + 2 - dws.length) dws fun g dzs =>
          let zs:=dzs.map Prod.fst
          !(scr u dm Y s pool zs) &&
          !((p :: ps).any fun e=>checkPool u e.1 e.2.1 s (stepOp u e.1 e.2.2 g) zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
theorem lower_of_search {u:Bool} {d T L:Nat} {roots:List Nat} {pairs:List (Nat × Nat)}
    (hinit : (d&&&mask256==d)&&d.testBit 0&&!(T.testBit 0)&&roots.all (fun r=>!r.testBit 0) &&
             !(isConstB d T)&&(roots.map (·&&&d)).Nodup &&
             pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    (hpf : ∀ zs ∈ (roots.map (·&&&d)).sublists,zs ≠ roots.map (·&&&d) → unorientedCov pairs zs = false)
    (hno : ∀ s ≤ L - 1,RunD u d (T&&&d) s (roots.map (·&&&d)) → False) :
    Lower u d roots T L:=by
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hinit
  obtain ⟨⟨⟨⟨⟨⟨hd,hd0⟩,hT0⟩,hR0⟩,hncb⟩,hnd_xs⟩,hpairs⟩:=hinit
  have hnd_xs' : (roots.map (·&&&d)).Nodup:=by simpa using hnd_xs
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hncb; contradiction
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc hr ha
  have hperm_sub : ∃ zs,zs.Sublist (roots.map (·&&&d)) ∧ ws.Perm zs:=by
    refine ⟨(roots.map (·&&&d)).filter (fun x=>decide (x ∈ ws)),List.filter_sublist,?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnd_xs')).2 ?_
    intro x; simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx=>⟨hws_sub x hx,hx⟩,fun h=>h.2⟩
  obtain ⟨zs,hsub,hpz⟩:=hperm_sub
  have hrun':=Run.perm hpz hrun
  by_cases heq : zs = roots.map (·&&&d)
  · subst heq; exact hno s (by omega) hrun'
  · have hcov:=unorientedCov_ok hd pairs hpairs hrun'
    rw [hpf zs (List.mem_sublists.2 hsub) heq] at hcov; contradiction
theorem barP_eq (u:Bool) (dm Y mp:Nat) (SD S N htAt idxH ori seed pool mkPools s i) :
    barP u dm Y mp SD S N htAt idxH ori seed pool mkPools s i =
      bar u dm Y mp SD S N htAt idxH ori seed pool
        (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool u e.1 e.2.1 (s' - 1) (stepOp u e.1 e.2.2 g) zs) s i:=by
  cases s with
  | zero=>rfl
  | succ s =>
    unfold barP bar; dsimp only
    cases mkPools (s + 1) i with
    | nil=>simp
    | cons p ps=>rfl
theorem bar_all {u:Bool} {dm T:Nat} {pairs:List (Nat × Nat)} {r1s r2s mp SD S N htAt idxH ori seed pool mkCut cap}
    (hd : dm&&&mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j,SD s j = (S s j).map (fun w=>(w,projBit r1s w,projBit r2s w)))
    (hpairs : pairs.all (fun p=>dm.testBit p.1&&dm.testBit p.2&&!(T&&&dm).testBit p.1&&(T&&&dm).testBit p.2) = true)
    (hr : ∀ {v ys},RunD u dm (T&&&dm) v ys → RunD u dm (T&&&dm) v (ori ys))
    (hcut : ∀ {s i g ys},mkCut (s + 1) i g ys = true → ¬ RunD u dm (T&&&dm) s ys)
    (hc : ∀ s ≤ cap,∀ i < N s,bar u dm (T&&&dm) mp SD S N htAt idxH ori seed pool mkCut s i = true) :
    ∀ s ≤ cap,∀ i < N s,¬ RunD u dm (T&&&dm) s (S s i):=by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb:=hc s hs i hi
    cases s with
    | zero=>simp [bar,zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (g:Nat × Nat × Nat) (zs:List Nat) :=
        coversP u pairs zs&&!(scr u dm (T&&&dm) s pool zs)&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz))
      have hF (g zs) (hz : RunD u dm (T&&&dm) s zs) : F g zs = true:=by
        have hcz:=hr hz
        have hcutf : mkCut (s + 1) i g zs = false:=by
          cases h : mkCut (s + 1) i g zs with
          | false=>rfl
          | true=>exact absurd hz (hcut h)
        simp only [F,coversP_ok hd pairs hpairs hz,scr_no pool hz,hcutf,Bool.not_false,Bool.true_and,foundH]
        simp only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
        rintro ⟨hj,_⟩
        by_contra! hp
        have p:=List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN:=nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD,List.length_map,nextD_cov_eq,nextD_decor_eq u hd pairs hr1 hr2] at hb
      have hFeq : (fun g zs=>coversD u (maskP pairs.length) (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) &&
          (let zs':=(zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr u dm (T&&&dm) s pool zs')&&!(mkCut (s + 1) i g zs') &&
           (let cz:=ori zs'
            let h:=hk seed cz
            !(foundH S N htAt idxH s h cz)))) = F:=by
        funext g zs
        have hfst : (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst = zs:=by
          simp [List.map_map,Function.comp_def]
        rw [coversD_eq,hfst]
        simp only [F,Bool.and_assoc]
      rw [hFeq,hN] at hb
      contradiction
def pickMin (seed:Nat) (orig:List Nat):List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [],best,_=>best
  | ms :: rest,best,bestH =>
    let img:=orig.map (applyMoves ms)
    let h:=hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH
theorem pickMin_runD {u:Bool} {dm Y v} (seed:Nat) (orig:List Nat) (h0 : RunD u dm Y v orig) :
    ∀ (syms:List (List (Nat × Nat))) (best:List Nat) (bestH:Nat),
      syms.all (fun ms=>ms.all moveOK256&&(applyMoves ms dm==dm)&&(applyMoves ms Y==Y)) = true →
      RunD u dm Y v best →
      RunD u dm Y v (pickMin seed orig syms best bestH)
  | [],_,_,_,hb=>hb
  | ms :: rest,best,bestH,hok,hb=>by
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb
def gvN (w:List Nat) (g : Gate):Nat :=
  match g.op with
  | .and=>g.inputs.foldr (fun i acc=>andD mask256 (w.getD i 0) acc) mask256
  | .or =>g.inputs.foldr (fun i acc=>orD mask256 (w.getD i 0) acc) 0
  | .not=>match g.inputs with | []=>mask256 | i :: _=>negD mask256 (w.getD i 0)
  | _=>0
def execN (gs:List Gate) (w:List Nat):List Nat :=
  gs.foldl (fun l g=>l ++ [gvN l g]) w
theorem gvN_bit (w:List Nat) (g : Gate) (r:Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i=>(w.map (·.testBit r)).getD i false):=by
  have hm : mask256.testBit r = true:=by simp [mask256_bit,hr]
  have hgd : ∀ i,(w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r:=by
    intro i; simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases w[i]? with | none=>simp | some v=>rfl
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.all_cons,id_eq,andD,Nat.testBit_and,Nat.testBit_and,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.any_cons,id_eq,orD,Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    cases g.inputs with
    | nil=>simp [hm]
    | cons i l=>simp only [List.map_cons,List.headD_cons,negD,Nat.testBit_and,Nat.testBit_xor,hm,Bool.and_true,Bool.xor_true,hgd]
theorem execN_bit (gs:List Gate) (w:List Nat) (r:Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g=>l ++ [g.op.eval (g.inputs.map fun i=>l.getD i false)]) (w.map (·.testBit r)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    simp only [execN,List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]
def isNotGate (g : Gate):Bool:=match g.op with | .not=>true | _=>false
theorem execN_reach (u:Bool) (gs:List Gate) (roots:List Nat)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hmono : u = false → ∀ g ∈ gs,isNotGate g = false) :
    ∀ (p:Nat) (w bank:List Nat),NatReach u mask256 roots p bank →
      (∀ v ∈ w,Avail u mask256 bank v) →
      ∃ p' bank',p' ≤ p + gs.countP (fun g=>!isNotGate g) ∧ NatReach u mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w,Avail u mask256 bank' v:=by
  have hm256 : mask256&&&mask256 = mask256:=Nat.and_self _
  induction gs with
  | nil=>intro p w bank hr hsup; exact ⟨p,bank,by simp,hr,hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i,Avail u mask256 bank (w.getD i 0):=by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1,p1 ≤ p + (if !isNotGate g then 1 else 0) ∧ NatReach u mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g],Avail u mask256 bank1 v):=by
      have hg:=hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      obtain ⟨hop,hlen⟩:=hg
      have hand_m : ∀ a,andD mask256 a mask256&&&mask256 = a&&&mask256:=fun a=>by
        simp [andD,Nat.and_assoc,Nat.and_self]
      have hor_0 : ∀ a,orD mask256 a 0&&&mask256 = a&&&mask256:=fun a=>by
        simp [orD,Nat.and_assoc,Nat.and_self]
      have lift_w : ∀ z,(∀ v ∈ w,Avail u mask256 (z :: bank) v):=fun z v hv=>avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 0 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,0,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by simp [opD,andD,Nat.and_assoc,Nat.and_self]⟩)
        · rw [hgi] at hlen; simp at hlen
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 1 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,1,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by apply Nat.eq_of_testBit_eq; intro r; simp [opD,orD]; cases mask256.testBit r <;> simp⟩)
        · rw [hgi] at hlen; simp at hlen
      · cases u with
        | false =>
          have hbad:=hmono rfl g List.mem_cons_self
          simp [isNotGate,h] at hbad
        | true =>
          have hn : (!isNotGate g) = false:=by simp [isNotGate,h]
          rw [hn]; simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
          rcases hgi : g.inputs with _ | ⟨i,l⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi]
                exact avail_neg hm256 (hav_gd i)⟩
    obtain ⟨p1,bank1,hp1,hr1,hsup1⟩:=hstep
    obtain ⟨p2,bank2,hp2,hr2,hsup2⟩:=ih (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))
      (fun hu g' hg'=>hmono hu g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    rw [List.countP_cons]
    cases hb : !isNotGate g <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] at hp1 ⊢ <;>
      exact ⟨p2,bank2,by omega,hr2,hsup2⟩
theorem countP_not_lt {gs:List Gate} {g : Gate} (hg : g ∈ gs) (hn : isNotGate g = true) :
    gs.countP (fun x=>!isNotGate x) + 1 ≤ gs.length:=by
  induction gs with
  | nil=>simp at hg
  | cons x xs ih =>
    rw [List.countP_cons,List.length_cons]
    rcases List.mem_cons.1 hg with rfl | hxs
    · simp only [hn,Bool.not_true,Bool.false_eq_true,ite_false]
      have:=List.countP_le_length (p:=fun y=>!isNotGate y) (l:=xs); omega
    · have:=ih hxs; cases hb : !isNotGate x <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] <;> omega

end Value71286


namespace Value71286

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem projected_avail {u : Bool} {d : Nat} (hd : d &&& mask256 = d)
    {bank : List Nat} {w : Nat} (hav : Avail u mask256 bank w) :
    Avail u d (bank.map (· &&& d)) w := by
  have restrict (v : Nat) : v &&& mask256 &&& d = v &&& d := by
    rw [Nat.and_assoc, Nat.and_comm mask256 d, hd]
  have mask (v : Nat) : v &&& d &&& d = v &&& d := by
    rw [Nat.and_assoc, Nat.and_self]
  rcases hav with (empty | full) | ⟨v, inBank, eq⟩ | ⟨signed, v, inBank, eq⟩
  · exact Or.inl (Or.inl (by rw [← restrict, empty, Nat.zero_and]))
  · exact Or.inl (Or.inr (by rw [← restrict, full, Nat.and_comm, hd]))
  · refine Or.inr (Or.inl ⟨v &&& d, List.mem_map.mpr ⟨v, inBank, rfl⟩, ?_⟩)
    rw [mask, ← restrict v, eq, restrict]
  · refine Or.inr (Or.inr ⟨signed, v &&& d, List.mem_map.mpr ⟨v, inBank, rfl⟩, ?_⟩)
    rw [mask, ← restrict v, eq, negD, Nat.and_assoc, Nat.and_comm mask256 d, hd]
    rfl

theorem projected_reach {u : Bool} {d : Nat} (hd : d &&& mask256 = d)
    {roots : List Nat} {p : Nat} {bank : List Nat} (reach : NatReach u mask256 roots p bank) :
    NatReach u d (roots.map (· &&& d)) p (bank.map (· &&& d)) := by
  induction p generalizing bank with
  | zero =>
    have eq : bank = roots := reach
    subst bank
    rfl
  | succ p ih =>
    obtain ⟨old, a, b, op, allowed, rfl, rec, ha, hb⟩ := reach
    refine ⟨old.map (· &&& d), a, b, op, allowed, ?_, ih rec,
      projected_avail hd ha, projected_avail hd hb⟩
    rw [List.map_cons, opD_and_sub hd hd]

theorem projected_circuit {u : Bool} {d : Nat} (hd : d &&& mask256 = d)
    {n k : Nat} {A : (Fin n → Bool) → Bool} {sample : Fin k → Fin n → Bool}
    (kfinite : k ≤ 256) {raw : List Nat} {want : Nat}
    (inside : ∀ i, d.testBit i = true ↔ i < k)
    (raw_rows : ∀ i : Fin k, raw.map (·.testBit i.val) = List.ofFn (sample i))
    (truth_rows : ∀ i : Fin k, want.testBit i.val = A (sample i))
    (want_mask : want &&& d = want) {C : Circuit} (fan : FanInTwo C) (rep : ∀ x, C.eval (List.ofFn x) = A x)
    (noNot : u = false → ∀ g ∈ C.gates, isNotGate g = false) :
    ∃ p bank, p ≤ C.gates.countP (fun g => !isNotGate g) ∧
      NatReach u d (raw.map (· &&& d)) p bank ∧ Avail u d bank want := by
  have start : ∀ v ∈ raw, Avail u mask256 raw v := fun v hv => Or.inr (Or.inl ⟨v, hv, rfl⟩)
  obtain ⟨p, bank, cost, reach, supply⟩ :=
    execN_reach u C.gates raw fan noNot 0 raw raw rfl start
  let out := (execN C.gates raw).getD C.output 0
  have out_eq : out &&& d = want := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < k
    · rw [(inside _).2 hi, Bool.and_true]
      have he := execN_bit C.gates raw i (by omega) (fun g hg => (fan g hg).1)
      have read := congrArg (fun w => w.getD C.output false) he
      rw [raw_rows ⟨i, hi⟩] at read
      have get_eq : ((execN C.gates raw).map (·.testBit i)).getD C.output false = out.testBit i := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates raw)[C.output]? with
        | none => simp
        | some v => rfl
      rw [get_eq] at read
      exact read.trans ((rep (sample ⟨i, hi⟩)).trans (truth_rows ⟨i, hi⟩).symm)
    · have outside : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((inside _).1 e)).elim
      have off := congrArg (fun x : Nat => x.testBit i) want_mask
      simpa only [Nat.testBit_and, outside, Bool.and_false] using off
  have available : Avail u mask256 bank out := by
    by_cases valid : C.output < (execN C.gates raw).length
    · exact supply _ (getD_mem valid)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]
      exact Or.inl (Or.inl (by simp))
  exact ⟨p, bank.map (· &&& d), by simpa using cost, projected_reach hd reach,
    avail_of_eq (out_eq.trans want_mask.symm) (projected_avail hd available)⟩

theorem normalized_run {u : Bool} {d : Nat} (hd : d &&& mask256 = d) (hd0 : d.testBit 0 = true)
    {raw : List Nat} {p : Nat} {bank : List Nat} {want : Nat}
    (nc : ¬ IsConst d want) (reach : NatReach u d raw p bank) (avail : Avail u d bank want) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws, w ∈ raw.map (nrmD u d)) ∧ RunD u d (nrmD u d want) s ws := by
  have start := avail_nrm_mem hd hd0 avail nc
  have nontrivial : ∀ w ∈ [nrmD u d want], w ≠ 0 ∧ w ≠ d := by
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact (nrmD_const_iff hd u want).mpr nc
  obtain ⟨s, ws, hcost, unique, nt, members, run⟩ := reach_to_run_aux hd hd0 reach
    (List.nodup_singleton _) nontrivial (fun w hw => List.mem_singleton.mp hw ▸ start) Run.done
  exact ⟨s, ws, by omega, unique, nt, members, run⟩

theorem subset_perm_sublist {roots ws : List Nat} (root_unique : roots.Nodup)
    (unique : ws.Nodup) (sub : ∀ w ∈ ws, w ∈ roots) :
    ∃ zs ∈ roots.sublists, ws.Perm zs := by
  let zs := roots.filter (fun x => decide (x ∈ ws))
  refine ⟨zs, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  refine (List.perm_ext_iff_of_nodup unique (root_unique.filter _)).mpr ?_
  intro x
  simp only [zs, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hx => ⟨sub x hx, hx⟩, fun h => h.2⟩

end Value71286

namespace Value71286

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

end Value71286


namespace OneInvert
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def AO (g : Gate) := g.op = .and ∨ g.op = .or

def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Below (w z : List Bool) := ∀ i, w.getD i false = true → z.getD i false = true

lemma append_below {w z : List Bool} {x y : Bool} (len : w.length = z.length)
    (ord : Below w z) (xy : x = true → y = true) : Below (w ++ [x]) (z ++ [y]) := by
  intro i yes
  by_cases small : i < w.length
  · rw [List.getD_append _ _ _ _ small] at yes
    rw [List.getD_append _ _ _ _ (len ▸ small)]
    exact ord _ yes
  · rw [List.getD_append_right _ _ _ _ (by omega)] at yes ⊢
    rw [← len]
    by_cases e : i = w.length
    · simpa [e] using xy (by simpa [e] using yes)
    · have h : 1 ≤ i-w.length := by omega
      rw [List.getD_eq_default _ _ (by simpa using h)] at yes
      contradiction

lemma scan_len (gs : List Gate) (w : List Bool) : (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma scan_below (gs : List Gate) (ao : ∀ g ∈ gs, AO g) {w z : List Bool}
    (len : w.length = z.length) (ord : Below w z) : Below (gs.foldl step w) (gs.foldl step z) := by
  induction gs generalizing w z with
  | nil => exact ord
  | cons g tail ih =>
    apply ih (fun h hh => ao h (List.mem_cons_of_mem g hh))
    · simp [step,len]
    apply append_below len ord
    rcases ao g List.mem_cons_self with op|op
    · simp only [op,GateOp.eval,List.all_eq_true,List.mem_map]
      intro h _ ⟨i,hi,ei⟩
      exact ei ▸ ord i (h _ ⟨i,hi,rfl⟩)
    · simp only [op,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨_,⟨i,hi,rfl⟩,h⟩
      exact ⟨_,⟨i,hi,rfl⟩,ord i h⟩

lemma ofFn_below {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i = true → y i = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hn : i<n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hn] using
      h ⟨i,hn⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hn] using hi)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hn)] at hi
    contradiction

theorem reversed_prefix {n : ℕ} (pre post : List Gate) (g : Gate) (out : ℕ)
    (op : g.op = .not) (pAO : ∀ h ∈ pre, AO h) (sAO : ∀ h ∈ post, AO h)
    (f : (Fin n → Bool) → Bool) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false)
    (eval : ∀ x, (Circuit.mk (pre ++ g :: post) out).eval (List.ofFn x) = f x) :
    ∃ i : ℕ, ∀ x, (Circuit.mk pre i).eval (List.ofFn x) = !(f x) := by
  let W (x : Fin n → Bool) := pre.foldl step (List.ofFn x)
  let Z (x : Fin n → Bool) := !((g.inputs.map fun j => (W x).getD j false).headD false)
  let F (x : Fin n → Bool) (z : Bool) := (post.foldl step (W x ++ [z])).getD out false
  have orig (x) : F x (Z x) = f x := by
    have e := eval x
    change ((pre ++ g :: post).foldl step (List.ofFn x)).getD out false = f x at e
    simpa only [F,Z,W,List.foldl_append,List.foldl_cons,step,op,GateOp.eval] using e
  have comp {x y : Fin n → Bool} {u v : Bool} (xy : ∀ j, x j = true → y j = true)
      (uv : u=true → v=true) : F x u = true → F y v = true := by
    have len : (W x).length = (W y).length := by simp [W,scan_len]
    apply scan_below post sAO (by simp [len]) (append_below len
      (scan_below pre pAO (by simp) (ofFn_below xy)) uv) out
  have atLo : F (fun _ => false) true = true := comp (fun _ h => h) (fun _ => rfl) ((orig _).trans low)
  have atHi : F (fun _ => true) false = false := by
    cases hh : F (fun _ => true) false
    · rfl
    · have bad := comp (x:=fun _ => true) (y:=fun _ => true) (u:=false) (v:=Z (fun _ => true))
          (fun _ h => h) (fun h => Bool.noConfusion h) hh
      rw [orig,high] at bad
      contradiction
  have same (x : Fin n → Bool) (z : Bool) : F x z = z := by
    cases z with
    | true => exact comp (fun _ h => Bool.noConfusion h) (fun h => h) atLo
    | false =>
      cases he : F x false
      · rfl
      · have bad := comp (y:=fun _ => true) (v:=false) (fun _ _ => rfl) (fun h => h) he
        rw [atHi] at bad
        contradiction
  have eq (x) : Z x = f x := (same x _).symm.trans (orig x)
  cases gi : g.inputs with
  | nil =>
    have bad := eq (fun _ => true)
    simp [Z,gi,high] at bad
  | cons i rest =>
    refine ⟨i,fun x => ?_⟩
    have h := congrArg Bool.not (eq x)
    change (W x).getD i false = !(f x)
    simpa [Z,gi] using h
def isNeg (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
lemma isNeg_iff (g : Gate) : isNeg g = true ↔ g.op = .not := by
  cases g with | mk op ins => cases op <;> simp [isNeg]
lemma split_one (gs : List Gate) (cnt : gs.countP isNeg = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ g.op = .not ∧
      (∀ h ∈ pre, h.op ≠ .not) ∧ ∀ h ∈ post, h.op ≠ .not := by
  induction gs with
  | nil => simp at cnt
  | cons h tail ih =>
    have hh := cnt
    rw [List.countP_cons] at hh
    by_cases hn : h.op = .not
    · have z : tail.countP isNeg = 0 := by simpa [isNeg_iff,hn] using hh
      refine ⟨[],h,tail,rfl,hn,by simp,?_⟩
      intro x hx hxop
      have lt : 0 < tail.countP isNeg := List.countP_pos_iff.mpr ⟨x,hx,(isNeg_iff x).mpr hxop⟩
      omega
    · obtain ⟨pre,g,post,rfl,op,before,after⟩ := ih (by simpa [isNeg_iff,hn] using hh)
      exact ⟨h::pre,g,post,rfl,op,List.forall_mem_cons.mpr ⟨hn,before⟩,after⟩

theorem one_not_reduce {n : ℕ} (D : Circuit) (fan : FanInTwo D) (cnt : D.gates.countP isNeg = 1)
    (f : (Fin n → Bool) → Bool) (low : f (fun _ => false) = true) (high : f (fun _ => true) = false)
    (ev : ∀ x, D.eval (List.ofFn x) = f x) :
    ∃ Q : Circuit, Q.size + 1 ≤ D.size ∧ (∀ g ∈ Q.gates, AO g ∧ g.inputs.length ≤ 2) ∧
      ∀ x, Q.eval (List.ofFn x) = !(f x) := by
  obtain ⟨gs,out⟩ := D
  obtain ⟨pre,g,post,rfl,op,before,after⟩ := split_one gs cnt
  have legal (h : Gate) (hm : h ∈ pre ++ g :: post) (hn : h.op ≠ .not) : AO h ∧ h.inputs.length ≤ 2 := by
    obtain ⟨ops,arity⟩ := fan h hm
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
    exact ⟨ops.elim Or.inl (fun hh => hh.elim Or.inr (fun e => (hn e).elim)),arity⟩
  have lp (h : Gate) (m : h ∈ pre) := legal h (List.mem_append_left _ m) (before _ m)
  have lr (h : Gate) (m : h ∈ post) := legal h (List.mem_append_right _ (List.mem_cons_of_mem g m)) (after _ m)
  obtain ⟨i,hi⟩ := reversed_prefix pre post g out op (fun h m => (lp h m).1)
    (fun h m => (lr h m).1) f low high ev
  refine ⟨⟨pre,i⟩,?_,lp,hi⟩
  simp [Circuit.size]
end OneInvert

namespace Value71286.Free
private def wordBlock : Nat → Nat
  | 0 => 0x3300330000000000303030300000000022222222000000000f0f0000000000000f000f00000000000c0c0c0c000000000a0a0a0a0000000000ff00000000000000f000f00000000000cc00cc0000000000aa00aa000000000000ff00000000000000f0f0000000000000cccc000000000000aaaa0000000000000000
  | 1 => 0xf000f00000000000eeeeeeee00000000cccccccc00000000cccc000000000000cc00cc0000000000c0c0c0c000000000aaaaaaaa00000000aaaa000000000000aa00aa0000000000a0a0a0a0000000008888888800000000555500000000000055005500000000005050505000000000444444440000000033330000
  | 2 => 0xfffffff000000000ffffffaa00000000ffffff0000000000fffff0f000000000ffffcccc00000000ffffaaaa00000000ffff000000000000fff0fff000000000ffccffcc00000000ffaaffaa00000000ff00ff0000000000ff00000000000000fcfcfcfc00000000fafafafa00000000f0f0f0f000000000f0f00000
  | 3 => 0x3333000000000000330000003300000030300000303000002222aaaaaaaa000022220000222200000f0f0000000000000f0000000f0000000c0c00000c0c00000a0a00000a0a000000ff00000000000000f0f0f0f0f0000000f0000000f0000000cccccccccc000000cc000000cc000000aaaaaaaaaa000000aa000000aa
  | 4 => 0xc0c00000c0c00000aaaaaaaaaaaa0000aaaaaa00aaaa0000aaaa8888aaaa0000aaaa0a0aaaaa0000aaaa0000aaaa0000aaaa000000000000aa000000aa000000a0a0aaaaaaaa0000a0a00000a0a0000088880000888800005555000000000000550000005500000050500000505000004444cccccccc0000444400004444
  | 5 => 0xfcfc0000fcfc0000fafa0000fafa0000f0ff0000f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f0000000000000f0000000f0000000eeee0000eeee0000cccccccccccc0000cccccc00cccc0000cccc8888cccc0000cccc0c0ccccc0000cccc0000cccc0000cccc000000000000cc000000cc000000c0c0cccccccc
  | 6 => 0xffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff000030300000ffff000000000000fff00000fff00000ffcc0000ffcc0000ffaa0000ffaa0000ff00ff00ff000000ff00cc00ff000000ff00aa00ff000000ff000f00ff000000ff000000ff000000ff0000000000
  | 7 => 0x55000000550000005000500050005000440044cccccccc004400440044004400330033000000000033000000330000003000300030003000220022aaaaaaaa0022002200220022000f000f00000000000f0000000f0000000c000c000c000c000a000a000a000a0000ffffffff00000000ffff0000fff00000ffff0000ff00
  | 8 => 0xcc000000cc000000c000c0cccccccc00c000c000c000c000aaaaaaaaaaaaaa00aaaaaa00aaaaaa00aa00ff00aa00aa00aa00aaaaaaaaaa00aa00aa88aa88aa00aa00aa0aaa0aaa00aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a000a0aaaaaaaa00a000a000a000a000880088008800880055005500000000
  | 9 => 0xff00000000000000fc00fc00fc00fc00fa00fa00fa00fa00f0f0f0f0f0f0f000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000f000f00000000000f0000000f0000000ee00ee00ee00ee00cccccccccccccc00cccccc00cccccc00cc00ff00cc00cc00cc00cccccccccc00cc00cc00cc00cc00cc00cc00000000
  | 10 => 0xff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0088008800ff00ff000c000c00ff00ff000a000a00ff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff000000ff0000f0ff000000ff000033ff000000ff000000ff0000
  | 11 => 0x8080808080808080505050500000000050500000505000005000500050005000404040404040404030303030000000003030000030300000300030003000300020202020202020200ffffff0000000000ffff0000ffff0000ff00ffff00ff0000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc
  | 12 => 0xa2a0a2a0a2a0a2a0a0aaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a2a2a0a0a2a2a0a0a0aaa0a0a0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a00ff000a00ff000a00aaaa0a00aaaa0a000a000a000a0008aa08aa08aa08aa0808cccc0808cccc0808aaaa0808aaaa
  | 13 => 0xccccccc0ccccccc0ccc0ccccccccccc0ccc0ccc0ccc0ccc0c0ccccccccccccc0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c00ff000c00ff000c00cccc0c00cccc0c000c000c000c000aaaaaaa0aaaaaaa0aaa0aaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a
  | 14 => 0xf0f0a0a0f0f0a0a0f0f0000ffff00000f0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff000f00ff000f00ff000f00ff000f000f000f005f000f005f000f003f000f003f000f000f00ff00ff000f000f000f000f000f000f00000000000f0000000f0000000e0e0e0e0e0e0e0e
  | 15 => 0xfff0000ffff00000fff00000fff00000ff00ff00ff00ff00f0fffff000000000f0ff0f00f0ff0f00f0f3f3f000000000f0f0f0ff0f0f0f00f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c
  | 16 => 0x22222222aaaaaaaa22222222aa22aa22222222222a2a2a2a222222222222222222222222000000002222000022220000220022002200220020202020aaaaaaaa20202020202020201f001f001f001f0011111111000000001111000011110000110011001100110010101010101010100fffffff000000000fff0fff00000000
  | 17 => 0x303030303232323230303030303030303030303000000000303000003030000030003000300030002aaa2aaa2aaa2aaa2a2aaaaa2a2aaaaa2a2a2a2aaaaaaaaa2a2a2a2a2a2a2a2a2a2a2a2a0a0a0a0a2a222a222a222a2222aa22aaaaaaaaaa22aa22aa22aa22aa2222aaaaaaaaaaaa2222aaaa2222aaaa2222323222223232
  | 18 => 0x3300ff00ff00ff003300ff003300ff00330033303300333033003300ff00ff003300330033003300330033000000000033000000330000003232323232323232323032303230323030ff000030ff000030f030f0f0f0f0f030f030f030f030f03030f0f0f0f0f0f03030f0f03030f0f030303030f0f0f0f03030303033303330
  | 19 => 0x333333333300330033333333323232323333333330303030333333332222222233333333000000003333333033333330333333003333330033333232333332323333303033333030333322223333222233330000ffff000033330000333300003333000000000000333233323332333233303330333033303322332233223322
  | 20 => 0x3f00ff003f00ff003f003f00ff00ff003f003f003f003f003f003f000f000f003c3c3c3c3c3c3c3c33ff33ff0000000033ff0000ffff000033ff000033ff000033ff00003333000033cc33cc33cc33cc333f0000333f00003333ffff000000003333cccc3333cccc33333333cccccccc33333333333300003333333333303330
  | 21 => 0x4444555544444444444454544444545444444444cccccccc444444444444444444444444000000004444000044440000440044004400440040404040cccccccc40404040404040403fff3fff000000003fff00003fff00003f3fffff000000003f3f3f3f000000003f3f0000ffff00003f3f00003f3f00003f3f000033330000
  | 22 => 0x5050505055505550505050505454545450505050505050505050505000000000505000005050000050005000500050004c4ccccc4c4ccccc4c4c4c4ccccccccc4c4c4c4c4c4c4c4c44ee44ee44ee44ee44cc44cccccccccc44cc44cc44cc44cc445544554444444444544454445444544444cccccccccccc4444cccc4444cccc
  | 23 => 0x5500ff005500ff005500555555005500550055505500555055005500ff00ff0055005500550055005500550000000000550000005500000054545454545454545454545444444444545054505450545050f050f0f0f0f0f050f050f050f050f05050f0f0f0f0f0f05050f0f05050f0f050505050fafafafa50505050f0f0f0f0
  | 24 => 0x55555555000000005555555055555550555555005555550055555454555554545555505055555050555544445555444455550000ffff0000555500005555000055550000000000005554555455545554555055505550555055505550550055005544554455445544551155115500550055105510551055105500ff00ff00ff00
  | 25 => 0x55aa55aa55aa55aa5555ffff000000005555aaaa5555aaaa55555555aaaaaaaa555555555555550055555555555544445555555555550000555555555550555055555555554455445555555555005500555555555454545455555555505050505555555544444444555555554400440055555555050005005555555504040404
  | 26 => 0x70f070f070f070f0707070707070707066666666666666665f5fffff000000005f5f5f5f0a0a0a0a5f5f5f5f000000005f5f0000ffff00005f5f00005f5f00005f00ff005f00ff005f005f00ff00ff005f005f005f005f005f005f000f000f005a5a5a5a5a5a5a5a55ff55ff0000000055ff0000ffff000055ff000055ff0000
  | 27 => 0x888888880000000088880000888800008800ff008800ff008800cccc8800cccc8800aaaa8800aaaa880088008800880080808080808080807f7f7f7f000000007f7f00007f7f00007f007f007f007f0077ff77ff0000000077ff000077ff00007777777700000000777700007777000077227722772277227700770077007700
  | 28 => 0x88aaaaaa88aaaaaa88aa88aaaaaaaaaa88aa88aa88aa88aa88aa88aa8888888888a888a888a888a88888cccccccccccc8888cccc8888cccc8888c8c88888c8c88888aaaaaaaaaaaa8888aaaa8888aaaa8888aaaa888888888888a8a88888a8a8888888aa888888aa88888888cccccccc88888888aaaaaaaa8888888888888888
  | 29 => 0xa0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaa0a0a0a0aaa0aaa0a0a0a0a0a8a8a8a8a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a0008c8ccccc8c8ccccc8c8c8c8c8c8c8c8c8aaa8aaa8aaa8aaa8a8aaaaa8a8aaaaa8a8a8a8a8a8a8a8a88cccccc88cccccc88cc88cccccccccc88cc88cc88cc88cc
  | 30 => 0xa8aaa8aaa8aaa8aaa8a8aaaaa8a8aaaaa8a8a8a8aaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a888888888a8a0a8a0a8a0a8a0a2a2a2a2aaaaaaaaa2a2a2a2a2a2a2a2a0f0a0f0f0f0f0f0a0f0a0f0a0f0a0f0a0aaa0aaaaaaaaaaa0aaa0aaa0aaa0aaa0a0f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaaaaaa0a0aaaaa0a0aaaa
  | 31 => 0xaa20aa20aa20aa20aa0aaaaaaa0aaaaaaa0aaa0aaa0aaa0aaa00ff00ff00ff00aa00ff00aa00ff00aa00ff00aa00aa00aa00aaaaaaaaaaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aaa0aa00aaa0aa00aa22aa00aa22aa00aa00ff00ff00aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000
  | 32 => 0xaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa2aaa2aaa2aaa2aaa0aaaaaaa0aaaaaaa0aaa0aaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa88aaaaaa88aaaaaa88aa88aa88aa88aa2aaa2aaa2aaa2aaa22aaaaaa22aaaaaa22aa22aaaaaaaaaa22aa22aa22aa22aa22aa22aa00aa00
  | 33 => 0xaaaaaaa0aaaaaaa0aaaaaa22aaaaaa22aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaaaaaaaaaa0a0aaaaa0a0aaaa88aaaaaa88aaaaaa8888aaaa8888aaaa2a2aaaaa2a2aaaaa2222aaaaaaaaaaaa2222aaaa2222aaaa0aaaaaaa0aaaaaaa0a0aaaaa0a0aaaaa00aaaaaaaaaaaaaa00aaaaaa00aaaaaa0000ffff0000
  | 34 => 0xaaaaaaaaa0a0a0a0aaaaaaaa8a8a8a8aaaaaaaaa88aa88aaaaaaaaaa8888aaaaaaaaaaaa88888888aaaaaaaa88008800aaaaaaaa2a2a2a2aaaaaaaaa22222222aaaaaaaa0aaa0aaaaaaaaaaa0a0aaaaaaaaaaaaa0a0a0a0aaaaaaaaa0a000a00aaaaaaaa08080808aaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000
  | 35 => 0xaaaaaaaaaaffaaaaaaaaaaaaaafaaafaaaaaaaaaaaeeaaeeaaaaaaaaaaaafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaaa0a0aaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa22aa22aaaaaaaaaa0aaa0aaaaaaaaaaa00aaaaaaaaaaaaaa00aa00aaaaaaaaa8a8a8a8
  | 36 => 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeaeaaaaaeaeaaaaabbaaaaaabbaaaaaaafafaaaaaaaaaaaaaaeeaaaaaaeeaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaafafaaaaaaaaaaaaafaaafaaaaaaaaaaaeeeeeeeeaaaaaaaaeaeaeaeaaaaaaaaabbbbaaaaaaaaaaaabbaabbaaaaaaaaaababababa
  | 37 => 0xaafaaafaaafaaafaaafaaaaaaafaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaeaaaeaaaeaaaeaaabbaaaaaabbaaaaaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaaeaaaeaaaeaaaeaaaaffffaaaaaaaaaaaaffff00000000aaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaafafaaaaafafaaaaafaaaaaaafaaa
  | 38 => 0xafaaafaaafaaafaaafaaafaaaaaaaaaaaf00ff00af00ff00af00af00af00af00aeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaababababaaaaaaaaababaaaaababaaaaabaaabaaabaaabaaaaffaaffaaaaaaaaaaffaaff00000000aaffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaff0000ffff0000aaff0000aaff0000
  | 39 => 0xbbbb0000bbbb0000bbaabbaabbaabbaabbaabbaaaaaaaaaabbaaaaaabbaaaaaabb00ff00bb00ff00bb00bb00bb00bb00babababababababababaaaaababaaaaabaaabaaabaaabaaab0b0b0b0b0b0b0b0afafffff00000000afafafafaaaaaaaaafafafaf00000000afafaaaaafafaaaaafafaaaaaaaaaaaaafaf0000afaf0000
  | 40 => 0xc0c0c0c0ccc0ccc0c0c0c0c0c8c8c8c8c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bfbfbfbf00000000bfbf0000bfbf0000bf00bf00bf00bf00bbffaaaabbffaaaabbff0000bbff0000bbbbbbbbaaaaaaaabbbbbbbb00000000bbbbbbaabbbbbbaabbbbaaaabbbbaaaabbbbaaaaaaaaaaaa
  | 41 => 0xc8c8ccccc8c8ccccc8c8c8c8ccccccccc8c8c8c8c8c8c8c8c8c0c8c0c8c0c8c0c4c4c4c4ccccccccc4c4c4c4c4c4c4c4c0f0c0f0f0f0f0f0c0f0c0f0c0f0c0f0c0ccc0ccccccccccc0ccc0ccc0ccc0ccc0c0f0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0ccccccccccccc0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0cccccccc
  | 42 => 0xcc44cc44cccccccccc44cc44cc44cc44cc0ccccccc0ccccccc0ccc0ccc0ccc0ccc00ff00ff00ff00cc00ff00cc00ff00cc00ff00cc00cc00cc00cccccccccccccc00cccccc00cccccc00ccc0cc00ccc0cc00cc00ff00ff00cc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8ccc8ccc8ccc8cc
  | 43 => 0xcccc4444cccc4444cccc0c0ccccc0c0ccccc00cccccccccccccc00cccccc00cccccc0000ffff0000cccc0000cccccccccccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc4ccc4ccc4ccc4ccc0ccccccc0ccccccc0ccc0ccccccccccc0ccc0ccc0ccc0cc88cccccc88cccccc88cc88cc88cc88cc44cccccc44cccc
  | 44 => 0xccccccccc0c0c0c0cccccccc8888cccccccccccc88888888cccccccc44444444cccccccc0c0ccccccccccccc0c0c0c0ccccccccc00cc00cccccccccc0000cccccccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccccccccccc0c0ccccc0c0cccc8888cccc8888cccc4444cccccccc
  | 45 => 0xcccceeeecccceeeecccceeeecccccccccccccfcfccccccccccccccccffffccccccccccccffccffccccccccccfcfcfcfcccccccccfcfccccccccccccceeeeeeeeccccccccddddccccccccccccccffcccccccccccccccccccccccccccccccc0000ccccccccccc0ccc0cccccccccc00cccccccccccccc00cc00ccccccccc8c8c8c8
  | 46 => 0xccff0000ffff0000ccff0000ccff0000ccfcccfcccfcccfcccfcccccccfccccccceecceecceecceecceecceecccccccccceecccccceeccccccddccccccddcccccccfcccfcccccccccccfcccccccfccccccceccceccceccceccccffffccccccccccccffff00000000ccccffccccccffccccccffccccccccccccccfcfcccccfcfc
  | 47 => 0xcfcfcccccfcfcccccfcfcccccccccccccfcf0000cfcf0000cfcccfcccfcccfcccfcccfcccccccccccf00ff00cf00ff00cf00cf00cf00cf00cececececececececececececccccccccdcdcdcdcccccccccdcdcccccdcdcccccdcccdcccdcccdccccffccffccccccccccffccff00000000ccffccccccffccccccffcccccccccccc
  | 48 => 0xdddddddd00000000ddddccccddddccccddddccccccccccccdddd0000dddd0000ddccddccddccddccddccddccccccccccddccccccddccccccdd00ff00dd00ff00dd00dd00dd00dd00dcdcdcdcdcdcdcdcdcdcccccdcdcccccd8d8d8d8d8d8d8d8d0d0d0d0d0d0d0d0cfcfffff00000000cfcfcfcfcccccccccfcfcfcf00000000
  | 49 => 0xececececccccccccececccccececcccceaeeeaeeeaeeeaeeeaeaeaeafafafafaeaeaeaeaeaeaeaeaeaeaeaeac8c8c8c8eaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae4e4e4e4e4e4e4e4e0e0e0e0f0f0f0f0e0e0e0e0e0e0e0e0df00df00df00df00ddffccccddffccccddddddddccccccccdddddddd88888888
  | 50 => 0xeeeeeeeeaaeeaaeeeeeeeeeeaaaaaaaaeeeeeeee44444444eeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ff00ee00ff00ee00ee00ee00ee00ecececececececec
  | 51 => 0xf050f050f050f050f030f030f030f030f000ff00ff00ff00f000ff00f000ff00f000f0f0f0f0f0f0f000f0f0f000f0f0f000f000ff00ff00f000f000f0f0f0f0f000f000f000f000f000f00000000000f0000000f0000000efefefefccccccccefefefefaaaaaaaaeeeeeeeeeeeeeeeeeeeeeeeeeaeaeaeaeeeeeeeecccccccc
  | 52 => 0xf0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0f0f0f0c0f0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f050f0f0f050f0f0f05050f0f05050f0f03030f0f03030f0f000f0f0f0f0f0f0f000f0f0f000f0f0f00000ffff0000f0f00000f0f0f0f0f0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0
  | 53 => 0xf0f0f3f0f0f0f3f0f0f0f0f0fffff0f0f0f0f0f0fff0fff0f0f0f0f0fcfcfcfcf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f050505050f0f0f0f030303030f0f0f0f000f000f0f0f0f0f00000f0f0f0f0f0f000000000
  | 54 => 0xf0fff0fff0f0f0f0f0fff0ff00000000f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0ff0000ffff0000f0ff0000f0ff0000f0ff0000f0f00000f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0fffff0f0f0f0f0f0ffff00000000f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0faf0f0f0faf0
  | 55 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f0f0f0f0f5a0f5a0f5a0f5a0f500f500f500f500f4f4f4f4f4f4f4f4f3ff0000f3ff0000f3f3f3f3f0f0f0f0f3f3f3f300000000f3f3f0f0f3f3f0f0f3f3f0f0f0f0f0f0f3f30000f3f30000f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0f0f300f300f300f300f2f2f2f2f2f2f2f2f1f1f1f1f0f0f0f0
  | 56 => 0xfaeafaeafaeafaeafaaafaaafafafafafaaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa50fa50fa50fa50fa00ff00fa00ff00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f5ff0000f5ff0000f5f5f5f5f0f0f0f0f5f5f5f500000000f5f5f0f0f5f5f0f0f5f5f0f0f0f0f0f0f5f50000f5f50000
  | 57 => 0xfaffaaaafaffaaaafaff0000faff0000fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafafafafafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0
  | 58 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00ff00fc00ff00fc00fc00fc00fc00fbfbaaaafbfbaaaafbaafbaafbaafbaa
  | 59 => 0xff00aa00ff00aa00ff005f00ff005f00ff005500ff005500ff003f00ff003f00ff003300ff003300ff000f00ff000f00ff000000ffff0000ff000000ff00ff00ff000000ff000000ff00000000000000fefefefefefefefefdfdccccfdfdccccfcffccccfcffccccfcff0000fcff0000fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0
  | 60 => 0xff00ff00af00af00ff00ff00aa00ff00ff00ff00aa00aa00ff00ff0088008800ff00ff005f005f00ff00ff0055005500ff00ff003f003f00ff00ff0033003300ff00ff000f00ff00ff00ff000f000f00ff00ff000c000c00ff00ff000a000a00ff00ff000000ff00ff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00
  | 61 => 0xff00ff00ff22ff22ff00ff00ff00fff0ff00ff00ff00ff00ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000f00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00dd00dd00ff00ff00cf00cf00ff00ff00cc00ff00ff00ff00cc00cc00ff00ff00bb00bb00
  | 62 => 0xff00ffccff00ffccff00ffc0ff00ffc0ff00ffaaff00ffaaff00ffa0ff00ffa0ff00ff00ffffff00ff00ff00fff0fff0ff00ff00fff0ff00ff00ff00ffccffccff00ff00ffc0ffc0ff00ff00ffaaffaaff00ff00ffa0ffa0ff00ff00ff55ff00ff00ff00ff50ff50ff00ff00ff44ff44ff00ff00ff33ff00ff00ff00ff30ff30
  | 63 => 0xff22ff00ff22ff00ff20ff20ff20ff20ff11ff00ff11ff00ff0fffff00000000ff0fff0fff00ff00ff0fff0f00000000ff0fff00ff0fff00ff0fff00ff00ff00ff0f0000ff0f0000ff0cff0cff0cff0cff0aff0aff0aff0aff05ff00ff05ff00ff03ff00ff03ff00ff00ffffff00ff00ff00ffff00000000ff00fff0ff00fff0
  | 64 => 0xff550000ff550000ff50ff50ff50ff50ff50ff00ff50ff00ff44ff44ff44ff44ff44ff00ff44ff00ff40ff40ff40ff40ff3fff3f00000000ff3f0000ff3f0000ff33ff33ff00ff00ff33ff3300000000ff33ff00ff33ff00ff33ff00ff00ff00ff330000ff330000ff30ff30ff30ff30ff30ff00ff30ff00ff22ff22ff22ff22
  | 65 => 0xffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0fff0fff0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ffa0aaa0aaa0ffa0ff00ffa0ff00ff88ff88ff88ff88ff80ff80ff80ff80ff77ff00ff77ff00ff55ff55ff00ff00ff55ff55aa00aa00ff55ff5500000000ff55ff00ff55ff00ff55ff00ff00ff00
  | 66 => 0xffc0ffc0fff0fff0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ffc0ccc0ccc0ffc0ff00ffc0ff00ffafffafaaaaaaaaffafffaf00000000ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaafaaafaaaffaaffaabbaabbaaffaaffaaaaaaaaaaffaaffaa55005500ffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 67 => 0xfff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeccccccccffeeffeeaaaaaaaaffe0ffe0ffe0ffe0ffcfffcfccccccccffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000
  | 68 => 0xffff000000ff0000ffff000000000000fffcfffcfffcfffcfffafffafffafffafff5ff00fff5ff00fff3ff00fff3ff00fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ffc0fff0ffc0fff0ffa0fff0ffa0fff0ff00fff0fff0fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 69 => 0xffff0000fcfc0000ffff0000fafa0000ffff0000f5f50000ffff0000f3f30000ffff0000f0ff0000ffff0000f0f00000ffff0000cccc0000ffff0000bbbb0000ffff0000aaaa0000ffff000077770000ffff000055550000ffff00003f3f0000ffff000033ff0000ffff000033330000ffff000030300000ffff00000f0f0000
  | 70 => 0xffff0000ffffff00ffff0000fffff0f0ffff0000ffffccccffff0000ffffcc00ffff0000ffffc0c0ffff0000ffffaaaaffff0000ffff8888ffff0000ffff4444ffff0000ffff0f00ffff0000ffff0c0cffff0000ffff0a0affff0000ffff00ccffff0000ffff0000ffff0000fff00000ffff0000ff330000ffff0000ff000000
  | 71 => 0xffff0f0fffff0000ffff0f0f00000000ffff0f00ffff0f00ffff0f00ffff0000ffff0c0cffff0c0cffff0c00ffff0c00ffff0a0affff0a0affff0a00ffff0a00ffff0500ffff0500ffff0300ffff0300ffff00ffffff0000ffff00ff00000000ffff00f0ffff00f0ffff00ccffff00ccffff00c0ffff00c0ffff00aaffff00aa
  | 72 => 0xffff777700000000ffff5555ffff0000ffff555500000000ffff5500ffff5500ffff5500ffff0000ffff5050ffff5050ffff4444ffff4444ffff4400ffff4400ffff4040ffff4040ffff3f3f00000000ffff3333ffff0000ffff333300000000ffff3300ffff3300ffff3300ffff0000ffff3030ffff3030ffff2222ffff2222
  | 73 => 0xffffc000ffffc000ffffafafaaaaaaaaffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaabbbbaaaaffffaaaaaaffaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8800ffff8800ffff8080ffff8080
  | 74 => 0xffffcfcfccccccccffffcf00ffffcf00ffffccccffffccccffffccccffff0000ffffccccfcfcccccffffccccddddccccffffccccccffccccffffccccccccccccffffcccc00000000ffffccc0ffffccc0ffffcc00ffffccccffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffccccffffc0c0ffffc0c0ffffc0c0ffff0000
  | 75 => 0xffffff00fff0ff00ffffff00ff55ff00ffffff00ff33ff00ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeccccccccffffeeeeaaaaaaaa
  | 76 => 0xffffffff00008888ffffffff000000ccffffffff00000000fffffff0fffffff0fffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccccccccccffffffaaffffffaaffffffaaaaaaaaaaffffffaa00000000ffffff3300000000ffffff00ffffff00ffffff00ffffcc00ffffff00ffff0f00ffffff00ffff0000
  | 77 => 0xffffffff0f0f0000ffffffff0f000f00ffffffff0c0c0c0cffffffff0a0a0a0affffffff00ff0000ffffffff00f000f0ffffffff00f00000ffffffff00cc00ccffffffff00c000c0ffffffff00aa00aaffffffff00500050ffffffff0000ff00ffffffff0000f0f0ffffffff0000ccccffffffff0000c0c0ffffffff0000aaaa
  | 78 => 0xffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff88008800ffffffff80808080ffffffff55550000ffffffff55005500ffffffff50505050ffffffff50500000ffffffff44444444ffffffff40404040ffffffff33330000ffffffff33003300ffffffff30303030ffffffff30300000ffffffff22222222
  | 79 => 0xfffffffffafafafafffffffff0f0f0f0fffffffff0f0c0c0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00
  | 80 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfc
  | _ => 0
private def wire (j : Nat) := (wordBlock (j / 16) >>> ((j % 16) * 64)) &&& 18446744073709551615
private def states : Nat → Nat → Nat
  | 4, 0 => 0x99b285e8b5a47733631c2c6b48ee7e4bf6b4b551dccd942f75ad1ec99b2fe55b5a4773366035a5668ee66c637bad698d4cd978eadad23b99b301ad2d540333650bdd6b473666c63836d694eccd8c7065ad2d599b18de6b5a6613366035a5aa82266cc06b4b5518ccd96d2adeea3b
  | 4, 1 => 0x4cd942f75ad22b
  | 5, 0 => 0x99b295eeb5a5aa8ee66c637bad695b23b99b18df0b5a5aa8ee66c637bad691d85499b1adeeb5a5aa8ee66cbc8c6d696a84e99b18deeb5a45614e66c637bad696aa3399af75ad2d547654666cb695af756aa3b99b18deeb5a632b5666c637bad69822d599b18deeb5a56a8ee66ca67bad696aa3b9f8f75ad2d54761a666bdd6b4b551d950
  | 5, 1 => 0x99b18de6b5a5aa43266c637bad6973a3b8c6f75ad29047654e66c9b8c6f75ad2d59eb18deeb5a5aa8ee66c636b4b551d8c599b18deeb5a38c14e31bdd756d691d8fc9f118deeb5a47654e66c637bad696aa5299b18e0db5a5aa57266c637bad696a91699b30e31b5a5aa80666cbc8c6b551d85c99b18deead54765d666cb68c6f756a84e
  | 5, 2 => 0x99b2da544637ba8ee66c637a4d696aa3b99b1a1eeb5a5aa8ee66c636b4c216aa3b99b2f256b5a5aa8ee66c637bad1d6aa3b99b18deeb5a5aa11e66c637bad696aa3199b18deeba06b4b5666c957bad696aa3b99b18deeb5a664a7666c637bad698d81d99b18dad2d547651a66c637bad696a97d99b18e1b35a47624666c63850f75ad29d
  | 5, 3 => 0x99b18e09bdd6b4b5666c637baced6aa3b8c6f75ad2d547655a66c637bad696aa4d99b281eeb5a5aa8ee66c637bad698e2d599b18dad2d55548ee66c637bad696a9cb99af75b4b5a5aa8ee66c637bad696ca3b99b18deeb5a5aa8d666c637bad696a90f99b18deeb5a5aa88e66c636b4b551d8e899b2f1ad3435aa8ee66c63892d696aa7e
  | 5, 4 => 0x99b18d6aa3b0ca17266c637bad699823b99b18deeb5a5aa82a66c637bad697523b99b18e1735a5aa45e66cbc93118dad2d599b18deeb5a5aa85a66c637bad691d92099b18deeb5a5aa7b266c637bad691d9d299b18deeb5a58c8ee7aca17bad696aa3b99b18dad23b1d036e2d3dd6b4b551d86999b18deeb5a5aa9c666c63893091ad2d5
  | 5, 5 => 0x99b26a31bdd6b4b5666c636b4b55008a799b18e2135a47636e6ac637bad696aa3b9f118deeb5a5208ee66c637bad696a99d99af75ad2d550c52266cc07bad691d89299b18dca35a5aa3a266c637bad695323b99b1e1eeb5a5aa8ee66c637bad6970a3b8c6f75ad2d547667273c637bad696aa3b99b18deead54760d666c637bad696aa58
  | 5, 6 => 0x99b18dad2d547653e66c63848f35ad2d599b18deeb5a5aa90e66ca17bad696aa3b99b18e17b5a5aa8ee66c637bad696a9cc99b18deeb5a5aa80e66c9b8b4f75ad2d599b2b5eeb5a47652266ca27bad696aa3b99b18e1735a4764ae66c63836d696a81999b1f1eeb5a5aa8ee66c637bad698c2d599b18dad2d550e8ee31bdd6b48ec7e0db
  | 5, 7 => 0x99b18e1cbdd6b48ee66c637baeadad23b99b18deeb5a5608ee66bdd6b4b551d9a999b18deeb905aa8ee66c637bad684908999b18deeb5a47615a66c636b4b550406199b18deeb5a5aa85266c637bad696a91999b18deeb5a5aa9de66c637e6d696aa3b99b18deeb8b6b4b5666c937bad696aa3b99b26231b5a5aa19666bdd70ad696aa3b
  | 5, 8 => 0x99b18dad2d54762ae66bdd6b4b5530a3b99b18dad2d54762a666cad8c6f75ad1ec99b185eeb5a5aa8ee66cbc95118dad23b99d18deeb5a5aa8ee66cab8b4f75ad23b99b18deeb5a5aa33a66c636b4b551d8b590d18deeb5a5aa8ee66c637bad696a88799af75ad2d547654a66c637bad699815c99b18e20b5a5aa8ee66c637bad686d8cd
  | 5, 9 => 0x99b302123dd6b4b5666c637bab551d89a99b18deeb5a5aa61a66c637bad691d8d599b3021b3dd6b48ee66c637bad699523b99b18deeb5a5aa58a66c637bad691d9ca99af75ad2d547617666cb08c6f75ad2d599b18e133dd6b4b5666c637bab551d85c99b27631bcd6b4b5666c637bad696a9c59d918deeb5a5aa8ee66c637bad699817b
  | 5, 10 => 0x9f918deeb946b4b5666c637bad696aa8699b18deeb5a30a4c666c637a2d691d89199b18deeb5a5aa8267e4636b4b551d8e899ada9ad2d54763a266c637bad691d92899b18e19b5a5aa8ee66bdd73cd696aa3b99b18dad3135aa8ee66c637bad691d85099b18deeb5a65eb5666c637baea9ad23b99b18deeb5a66070231bdd6b4b551d8fa
  | 5, 11 => 0x99b18deeb5a5aa34a66c637bad691d94099b18deeb5a5aa77a66cbe8c6d696aa3b99b021eeb5a5aa8ee66ca17bad691d8d999b18deeb5a47650e66c637bad696aa6499b18de32d547626a66c637badb16aa3b99b18dad2d54021867ac637bad698dad599b18deeb5a65ab5666c63886d696aa3b99b241eeb5a5aa8ee66c637bad696a90d
  | 5, 12 => 0x99b18deeb5a646b5666c637bad696aa2c99b18deeb5a5aa71266cbc6b4b551d8298c6f75ad2d547655266c637bad696223b99b18deeb5a5aa33266c637bad696a9dc99af75d935a5aa8ee66c63846f75ad2d599b18deeb5a5209d266c697bad696aa3b99b1f5eeb5a5aa8ee66c637bad696a99599b18deeb5a5aa99e66c637bad696aa7c
  | 5, 13 => 0x99b2ae31bdd6b48ee66c637bad696a91a99b18deeb5f5aa8ee66c637bad69972d599b18deeb5a6688ee31bdd6b4c096aa3b99b18df1b5a5aa8ee66c637d4d696aa4799b18deeb5a5aa8c266c637a2d6946a3b9af18deeb5a5aa8ee66c63784d696aa3199b18e0db5a5aa32266c6c7bad696aa3b99b18deeb5a5aa9a266cc27a2d696aa3b
  | 5, 14 => 0x99b18deeb5a4104c666c637bad694ea3b8c6f75ad2d54763f266c636b4b551d9a699b18dee35a5aa8ee66c637bad696a88999b18deeb5a47623a66c567bad696aa3b99b2a231bdd6b413a66c637bad696aa3e99b18dad2d546229e66c63884e51ad2d599b18deeb5a5aa92a66c637bad696aa0c99b18e2135a5aa8ee66c637bad696a914
  | 5, 15 => 0x99b18deeb5a5aa31266c827bad696aa3b99b18de335a5aa91e66c637aed696aa3b99b30e31b5a54e8ee66ca17bad691d9c099b18deeb5a5408ee66c637a2d696aa2b99b18de835a5aa8ee66c6379ad696aa2099b289eeb5a5208ee66c637bad691595c99b171eeb5a5aa8ee66cad7bad691d8578c6f75ad2d54763e666c637bad696a9eb
  | 5, 16 => 0x99af75ad2d54761b666c637d8d696aa3b99b27631bdd6b472666c637badf5ad2d59f930deeb5a5aa8ee66c636b4b5554a3b99b18deeb5a5aa12e66c63848f75ad2d599af75ad2d54763ee66c63838d696aa3b99b18deeb5a53a88266c63856d696aa3b99b18de6b5a5aa76e66c637bad6959a0899af756aa3b14626a66c9d8c6f75ad29d
  | 5, 17 => 0x99b26231bdd6b4b5666c637bad696aa3299b18deeb5a5aa67266c637bad696a9bb99b301ad2d547609666c637bad697f23b99b18deeb5a53a12a66c636b4b551d94d99b18deeb5a4764c666c637bad696a99099b18deeb5a5aa81e66c637bad696aa4e99b18dad2d53f612a66bdd6b4c6d6a95199b18deeb5a5aa98e66c637bad696aa57
  | 5, 18 => 0x99b18deeb5a5aa9427e463884d696aa3b99b27deeb5a5aa8ee66c637bad6998ad599b18deead552a8ee66c63778d696aa3b99b18deeb5a4764e266c637bad696a99399b18dfc35a5aa8ee66c637bad696a9d499af75ad2d54761c666c637bad698ead599af75ad2d537652266c637bad696a9ab99b18deeb5a5aa66a66c637bad696a9dd
  | 5, 19 => 0x99b18deeb5a5aa73a7e4637bad696aa3b99b18deeb5a5aa78666c6379cd696aa3b99b18deeb5a5aa7e666c636b4c6d6a94d99b18deeb5a47659666c637bad696a97e99b18dad2d529a45e66bdd6b4b551d94399b18dad2d547669e66bdd6b4b551d94799b149eeb5a5aa13266c6386cf75ad23b99b18deeb5a5aa7b666c637bad6984a3b
  | 5, 20 => 0x99b18deeb5a52e8ee66c63784d6959a3b99b18deeb5a5aa7be66b5a5aaaa91d94899b18deeb5a5808ee66c637bad697823b99b18deeb5a5aa9d266c6379ad696a88699b30dad2d55548ee66c637bac556aa3b99af75ad2d547667666c637bad696a9ea99b2d9eead54764d266c637bad696aa0899b18dad2d5476602774637bad696aa3b
  | 5, 21 => 0x99b18e0ab5a5aa8ee66bdd6d4d696aa3b99b18deeb5a5aa71e66c637bad696aa0b99b18deeb5a5e298e66c637bad694e8868c6d696aa3b1f83a266c637bab551d8f999b30e56b5a5468ee814cd980d696aa3b99b18deeb5a5aa5e266cc36b4b551d94899b2f1ad2d54764d266c637a6d696aa3b99b18dad2d54762aa66c637bad696a997
  | 5, 22 => 0x99b2b631bd16b48ee66c636b4b551d86299b18deeb635aa8ee66c636b4b551d86399b18deeb5a5868ee66c637bad698dad599b18de8b5a5aa8ee66c637b0d696aa3b99b18deeb5a5aa96666c636b4acd1d86199b18e23c247bab5666c637bad696aa7899b18deead547649666c637bad691d96199b18deeb5a5d08ee7c4cd942f75ad23b
  | 5, 23 => 0x99b18deeb5a47610666cc38c6d696a9f899b18deeb5a5aa98a66c247bad696a8a399b18df735a5aa8ee66c637bad696aa7d99b18deeb5a54e8ee66c6388ef756aa3b99b18dad2d547639a66c636b4b551d92f99b18deeb5a45647a66c637bad696aa5d99b18deeb5a5aa90266c637bae4dad2d599b18e2535a5aa8ee66c637badd96aa3b
  | 5, 24 => 0x99b18deeb5a5aa20e66c637bad691d92d99b18dc4b5a5aa8ee66c63746d696aa3b99b18deeb5a5aa8b666c63876f75ad2d59f918deead547616e66cb68c6b551d86599b145eeb5a5aa8ee66c6388ad696aa3b99b18e0535a5aa8ee66c637bad69469ec99b18e18bdd6b48ee66bdd6b4b554423b99b18dea35a5aa8ee66c637bad696a878
  | 5, 25 => 0x99b18deeb5a51a8ae31bdd6b4b551d9ac99b18dad2d54766f666c637bad696ba3b8c6f75ad2d54760be66c637bad696aa4199b18df035a5aa8ee66c637a2d691d91e99b18df535a5aa8ee66c637bad695923b99b18deeb5a5aa92e66c6d7bad696aa3b99b18dff35a5aa8ee66c636b4b54fc06199b18deeb5a53e8ee66c636b4b551d94e
  | 5, 26 => 0x99b18de6b5a5aa8ee654637bad696aa3b99b18deeb705aa8ee66c988c6f756a85c8c6f75ad2d51f833666c637bad696a9f699b18deeb5a5aa84a66c637bad696923b99b18e06b5a5aa8ee66c6380ad696a9c699b18dad2d54762d266c636b48ec3285799af75ad2d547628666c6386cf45ad23b99b18e0835a5aa8ee66c63836d696a97b
  | 5, 27 => 0x99b18deeb5a4764ea66c63888d696aa3b8c6f75ad2d547650a66c6385cd698dad599b18e23bdd47624a66c637bae75ad3309a318deeb5a5aa8ee66c63874d696aa3b99b26a293dd6b4b5666c367bad691d8a399b245eeb5a5aa8ee66c637bab551d8f199b18e0d35a5aa8ee66c637bad691d8de99b18deeb5a47675e66c637bad691d927
  | 5, 28 => 0x8c6f75ad2d54762d266c5a7bad696a84b9f133631c2e6b48ee66c637bad696aa8199b18deeb4d5aa8ee66c637bad696aa3a99b18deeb5a53a5b666c637bad696a8c299b18dad2d54da8ee66c637baeadca35a99b18dad2d54765327ac636b4b551d94d99b18deeb5a5aa73e66c637bad6947a3b99b18e1235a5aa38e66cb68c6f751d857
  | 5, 29 => 0x99b18deeb5a4766b666c637bad696a9779c318deeb5a5aa8ee66c988c6f75ad05799b18de635a5aa8ee66bdd6b4b545188999b18dc6b5a5aa38e66c637bad6980a7499b18e1735a47607666c637baecdad23b99b18deeb5a39a47a66c637bae91ad23b8c6f75ad2d54761ca66ca17bad691d81d99b18dad2b34764ae66c637bad694e9db
  | 5, 30 => 0x99b18deeb946b436e66c636b4b54c98ac99b2f25b4635aa8ee66c637bad696a98c8c70b9ad2d547654e66cbf8c6d696aa3b99b18deeb5a4760ce5b4637bab551d86999b18deeb5a5aa8e266c637bad698723b99b18deeb5a5aa5be66c637bad69980c899af75ad2d54761aa31bdd728d696a8fc99b301ad2d547638e31bdd6b4b5544a3b
  | 5, 31 => 0x99b18deeb5a5968ee66c637bad696a9ff99b18deeb5a5aa42266c6388ef756a88999b18deeb5a6608ae66c637bad6978a3b99b2d9eead547616e66cc07bad696a88999ad696aa3b2a253666c637bad691d9bc99b18deeb5a5aa45666c637bab551d8f899b18deeb8e6b4b5666c636b4b551d8b09eb18e1735a5aa8ee66c637bad696aa1b
  | 5, 32 => 0x99b18deead547648e66c637ba8ec2e05799af75ad2d547655666c527bad696aa3b99b18deeb5a5aa64a66bdd6b4b551d8b599b18dad2d54762b666cc0892d696aa3b99b18deeb5a5aa8da50bdd6b4b551d95399b18de8b5a5aa64e66c637bad696a91899b18deeb946b4b5666c638930d9ad23b99b18deeb5a4765a266c637bad69539f8
  | 5, 33 => 0x99b17deeb5a5aa8ee66c637bad68f611e99b30223bdd5aa8ee66c6379ad696a98f99b18de3b5a5aa8ee66c637bad691d87d99b18e123dd5aa26a66c637bad694e23b99b32231bdd6b48ee66c637bab551d9e799b18deeb5a6028ee66c637bad696a98e99b18deea3b13424a66c637bad6956a3b9e718deeb5a5aa8ee66c637bad691d969
  | 5, 34 => 0x99b18deeb5a47637e66bdd6b4a411d95099b18df2b5a5aa8ee66c637bab544d08999b2b6293dd6b48ee66ca88c6d691d86599af75ad2d54763fe66c637bad696a88c99b18deeb5a5aa7de66c63884d696a8cd99b18deeb605aa8ee66c63822d691d9c999b18dad2d55568ee66c637bae59ad2d599b18deeb5a4767267e4b88c6f756aa3b
  | 5, 35 => 0x99b18deeb5a5aa60a66bdd6f4d696aa3b99b18dad2d50ca13a66bdd6b4b551d86f99b18def35a5aa8ee31bdd6b4b551d9b899b18deeb5a5aa8aa66cbf8b4d696aa3b99b18dad2d54767ea66c637bad699801999b18deeb5a5aa91631c426b4b551d8fc99b301ad2d54767ca834cd978d696aa3b9e533631bdd6b4cc266c637bad696aa00
  | 5, 36 => 0x99b18deeb5a5aa13266ca17bad698dad599b18df235a5aa8ee66c637bad696aa1e99b18e123dd6b424a66c63884eadad23b99b18deeb5a5aa73666bd16b4b551d8a199b18deeb956b4b5666cbc8c6d691d85799b18dad2d547669666c637bad68f605399b18deeb5a5aa70e66c637bad691d9c88c6d696aa3b2a653666bdd756d691d8ed
  | 5, 37 => 0x99b30e31b5a5668ee66c637aad696aa3b99af75d9b6a6b48ee66c637bad698fa3b99b18deeb5a5aa44a66ca17bad691d90c99b18deeb5a5aa65a66c6377cd696aa3b99b18deeb5a47652e66c63816d696aa3b99b18dad2d547641a66cb693118deead599b18deeb5a47637266bdd756d691d8a099b18dad2d547622a66c637bad691d855
  | 5, 38 => 0x99b221eeb5a5aa8ee66c637bad696aa5b99b18dad2d54762ca7e4637bad691d8db99b2da31bdd5aa8ee66cb68b4f756aa3b99b18deeb5a5ca8ee66c637bad691d91f99b18deeb8d6b4b5666c637bad696aa4699b18dfa35a5aa8ee66c63808d696aa3b99b18deeba16b4b5666cad8c6f75ad1cd99b18deeb5a59c8ee66c637bad696a9ad
  | 5, 39 => 0x99b18deeb5a47625666c637bad696a9919f918deebab6b48ee66c63784d696aa0899b18deeb5a5aa86666bdd73eda9ad2d599b18e0c35a5aa8ee66c637baeb16aa3b8c6f75ad2d54760ba66c637ced696aa3b99b18deeb5a47657666cc38c6d696aa0899b299eeb5a5668ee66c636b4b551d99f99b18dad2d54762b27abdd6b4b551d951
  | 5, 40 => 0x8c6ff1eeb5a5aa8ee66c63892b551d89a99af75ad2d547628e66c637bad696f23b99b18dd5b5a4763a266bdd6b4b54a891799b18dad2d54766da66bdd6b4b551d8a28c6f75ad2d54ea8ee7e4637bad696a8cd99b18deeb5a5aa9ba66c637bad696a95f99b18deeb5a60a8ee66bdd6d4d696a8c49b318deeb5a5aa8ee66c637bad696a8ca
  | 5, 41 => 0x99b18deeb5a4764fa66c637bad696aa4c99b18e1fbdd5aa8ee66c547bad696aa3b99b285eeb5a5aa45e66c637bad695423b9eb18deeb5a5aa45e67c637bad696aa3b99b18dad2d54f68ee66c526b4b551d86499b18defb5a5aa8ee66c637bae056aa3b99b2f631b5a5aa8ee66c637bad696aa0199b18dad2d54762be66cc178cd696aa3b
  | 5, 42 => 0x99af19ad2d547628a66c637bad696a84e9f133631bdd6b4c6e66c637bad698da9d99b30db535a5aa8ee66c637bad696a8d399b18dad2d54763a666c637bad691d93299b18dad2d54767f266cbc6b4b551d85b99b18e1b3dd47626a66cae7bad696aa3b99b18deeb5a5aa89666bdd6b4a9d1d9488c6f75ad2d52a645e66ca37bad696aa3b
  | 5, 43 => 0x99b18dad2d547624e66c637bad696aa2999b18e16b5a5aa8ee66c637bad696aa2499af75ad2d547651666c637b6d696aa3b99b18deeb5a5cc8ee66c637bad696a97199b18deeb5a5d28ee66cbc8c6d696aa3b99b18deeb5a51a73631bdd6b4b551d95399b18deeb5a5aa95a66c6388f0d9eea3b99b18de6b5a5aa12a66c6386cd691d8e3
  | 5, 44 => 0x99b18deeb5a5aa32e66c637bad696aa6999b18df135a5aa8ee66bdd6b4b551d94999b18e0db9d6b4b5666c637bad696a8c099b18deead54763f666c767bad696aa3b99b18e1735a5668ee624637bad696aa3b99b18deeb5a5aa68e66c637bad698923b99b18dad2d51d03367e45a7bad696aa3b99b18deeb5a5668ee66c63788d696aa3b
  | 5, 45 => 0x99b18deeb5a5aa58e66c637bad696ea3b99b18deeb5a5a68ee66c637bab551d89c99b18e24b8d6b4b5666c637bad296aa3b99b18deeb4e5aa8ee66c637bab551d9e399b18deeb5a620b5666c6380ad696aa3b99af75ad2d547652266c637bab551d97399af75d5b5a4761a666c637bae95ad23b99b18dfeb5a5aa8ee66c6384af75ad2d5
  | 5, 46 => 0x99af75ad2d54766de66c637bad698b2d599b18deeb5a5aa8f666c637bad696aa4299b18deeb5a54e98e66c637bad697aa3b99b189eeb5a5aa8ee66bdd6b4b551d9a199b285eeb5a4764ae66bdd6d4d691d8d599b18deeb5a5aa8f266c636b4b551886199b18deeb5a64a8ee66c6378cd696aa3b99b18deeb5a5aa33e66c636b4a9d1d861
  | 5, 47 => 0x99b18deeb5a5aa9aa66c637bad698d90c99b18deeb5a55e8ee66c637bad694e90c99b18deeb5a5688ee7d4637bad696aa3b99b18deeb5a5aa8d266c637bad696aa5e99b18ded35a5aa8ee66c9e8c6f75ad2d59f133631bdd6b4cba66c637bad691d94299b18e1e3dd6b48ee66c637bad696823b9d718deeb5a5aa8ee66c5e7bad696aa3b
  | 5, 48 => 0x99b18deeb5a5aa34666bdd6b4b551d9b499b18deeb5a5aa6c666c636b4acd1d8a799b18deeb5a5aa81a66c637bab542e04e99b18deebb46b48ee66c637bad696a9f899b18deeb5a650b5666cad8c6d695523b99b18dad2aa47614e66c637bae65ad2d599b149eeb5a47615e834b68c6f756aa3b99b18e25b5a5aa8ee66c637bad697ba3b
  | 5, 49 => 0x99b27631b5a5aa7ee66c777bad696aa3b99b18deeb5a5aa8ba66c637bae196aa3b99b18dad2d54562b266c637bad682b84e99b18e0db5a5aa7ca66cc07bab551d89a99b18deeb5a5aa5ba66c637bad698523b99b31a31bdd6b4b5666c637bad656aa3b99b2a231bdd47617266c63840d696aa3b99b18deeb5a5aa60666c63836d696aa3b
  | 5, 50 => 0x99b18dad2d547619666c667bad696aa3b91f18deeb5a5aa8ee66c637bad6949a3b99b18e1b3dd6b422666c637bad691d95899b18deeb5a5aa71a66c637bad691d8c199b2a24c4637bad6a66ca98c6f75ad23b99b18dad2d54762a266bdd6b4acd1d94599af75ad2d550a8ee66c636b4c391d9fb99b285eebb16b48ee66c636b4b551d864
  | 5, 51 => 0x99b16deeb5a5aa8ee66c637bad696a83c99b18e1235a5aa21a66c63822d698723b99af75ad2d54761ca7ec637bad696aa3b99b18deeb5a5aa9fa66cc37baeadad23b99b18deeb5a5aa43a66c637bad68e484a9cb18deeb5a5aa8ee66c636b4b551d9fb99b18de6b5a5aa5b666c636b4c896aa3b99b18deeb5a47636e66c63802d696aa3b
  | 5, 52 => 0x99b18deeb5a5aa5da7e3dd6b4b551d8a099b175eeb5a5aa8ee794cd8c706dad2d599b169eead547616e66c637bab551d9af99b18deeb5a57a8ee66c637d2d696aa3b99b18deeb5a5aa7fa66c637bad696a99899b0b9ad2d547654666c637bae3dad2d59fcf756aa3b0d216e66c63796d696aa3b99b18deeb5a5aaa0a66c637fed696aa3b
  | 5, 53 => 0x98b18deeb5a5aa8ee66c637bad696aa8099b18deebab6b433666c637bad691d94699b18deeb8c6b4b5666c637bad696a8d099b2b631bdd6b471a66c6380ad696aa8199b305eeb5a5aa8ee66cc36b4b551d8e899b18deeb5a52077a66c637bad696aa5c99b18de135a5aa80631bdd6b4b551d90199b2aa31bdd6b48ee66bdd6b4bbd6aa3b
  | 5, 54 => 0x99b18deeb5a65c07666c537bad696aa3b99b18e143cd6b4b5666c637bad696aa0299b18deeb5a666b5666c636b4cf56aa3b99b18deeb975aa8ee66c717bad696aa3b99b18e0f3dd6b4b5666c5a7bad696aa3b99b161eeb5a5aa8ee66c636b4b55040a799b18deeb5a47674666bdd6b48ec5189299b301eeb5a5aa8ee66c63892f196aa3b
  | 5, 55 => 0x99b18dad2d54763f666c637bad696a88899b18e08b5a5aa8ee31bdd6b4c6d6a95399b18deeb5a62eb5666c637bad696a99b99b18deeb5a5aa0c666c637bad696a98499b18deeb5a5aa8fe66ca47bad696aa3b99b18deeb5a5aa87e66c637bab551d94b99b18e1735a5aa8ee66c637bad696aa2799b18deeb5a5aa67e66cb87baeadad23b
  | 5, 56 => 0x99b2cdeeb5a5aa8ee66c637bad696a9ee99b18deeb5a56661666ca17bad6951a3b8c6f75ad2d54766d666c636b4b550417b99b18e153dd6b4b5666cad7bad6953a3b99b18de2b5a5aa8ee66c637bad696aa1c99b18e0b35a5aa8ee66c637bad694e98f99b2f62935a5aa8ee66c637bad696a9e599b18deeb5a5368ee66c637bad6986a3b
  | 5, 57 => 0x99b169eeb5a47615266ca185cd696aa3b99b18deeb5a5aa33631c097bad696aa3b99b18deeb8a6b4b5666c637bad692e81d99af75ad2d547649a66c4e7baeadad23b99b26631bdd6b4b5666c637bad696aa0499b301ad2d547624666ca16b4b551d94d99b301ad2d547621a66c6379ed696aa3b99b18deeb5a53c8ee66c637bad697a23b
  | 5, 58 => 0x99b18dad2d547639666c637bab554ca3b99b32e31bdd5aa8ee66c637bae7dad2d599b18dad2d5554a0666c6379ad69992d599b18deeb5a39a14e66c7a7bad696aa3b99b18e0db5a5aa70266c6386d091eeb5a9e918deeb5a5aa8ee66c637bad696aa3999b18deeb5a5aa89a66c637badcd6aa3b99b18deeb5a5aa96a66cc27bad696aa3b
  | 5, 59 => 0x99b195eeb5a5aa8ee66c637bad696a91799b18de335a5aa89666c637bad696b23b99b2c631bdd6b48ee66c647bad696aa3b99b18deeb5a51c8ee66c637badf96aa3b99b18deeb5a5aa7d666c636b4b551d8d699b2a231bdd6b48ee66c637bad696aa2b99b18de4b5a5aa8ee66c637bad696aa4799b18deeb5a5d88ee66caf8c6f75ad23b
  | 5, 60 => 0x99b18deeb5a5aa59a31c297bad696aa3b99b18deeb5a5f68ee66c637bad691d9107bad696aa3b2a654666c637bad697b23b99b18deeb5a47615e66c5a6b4b551d86299b30e31b5a5aa8c666c637bad696a9e999b18dad2fa5aa8ee66c637d4d696aa2599b18deead54763ee66c636b4b553f0e399b18deead547668e66c636b4b55551c6
  | 5, 61 => 0x99b18deeba75aa8ee66c636b4b551d8b399af75b5b5a5aa8ee66c637a2d691d85399b18deeb5a5aa8ee66c637bad696a95e99b11deead547628e66c637bad696aa1799b2b631bdd6b48ae66c637bad694823b99b18dad2d547669266c637bad696a9d599b18deeb5a47624a66c636b4b551d8e799b18deeb5a5aa13666bdd6b4b551d86e
  | 5, 62 => 0x266c637bad69981f299b18e0db5a5aa82266c637bad696a98599b18deeb5a5e27e266c637bad69809de99b18deeb5a63c8ee66c677bad696aa3b99b21deeb5a5aa8ee66c637bad695ba3b99b301ad2d55468ee7c4cd8c6f75ad25d99b22deeb5a5aa8ee66c636b48ecfd9c9
  | 6, 0 => 0x99af75ad2d54763b42dccd8c6f75dab5a5aa8ee66c637bad696a9c010d33631bdd6b4b551da1d99b18deeb5a5aa8ec2bccd8c6f75ad3325aa8ee66c637bab5546a3b23d33631bdd6b4b551d80799b18deebb16b4b551dccd8c6f75ad2d547631e66c637bad696aa3b16d33631bdd5aa8ec79821001336523dd6b4b551dccd8c6f75ad2d55088ec004cd8c6f75c6b5a5ab335eeb5a5aa8ecc404a
  | 6, 1 => 0x99b18deeb5a5aa8ec0bccd8c6f75ad2d54762f8004cd8c6f75ad2d509d33631bdd6b4b555123b99af75b535a5aa8ec718009f918deeb5a5aa8ee66c63892d696aa3b13333631bdd762b5546a3b99b18deeb5a600b551dccd8c6f75ad2d547677a66c63884d69a1ad547733631bdd6b4b551d8d799b18deeb5a696b551dccd8c6f75ad2d55068ee66c63860f75ad2d547733631bdd6b4b551d843
  | 6, 2 => 0x9fd33631bdd6b4b551dccd8c6f75ad3415aa8ee66cb68c6f75ad2d547733631bdd6b4b551d8bf9cd33631bdd6b4b551dccd98718deeb5a5aa8ee66c637bad696aa3b3b7336604637bad696aa3b99b18e143dd6b4b54e04cd8c6f75e0b5a5aa8ee66c637bad79ad2d547733631bdd6b4b551d83f99b18deeb616b4b551dd0799b18deeb5a5aa8ee66c637bad695ca3b0a733631bdd6b4b551d985
  | 6, 3 => 0x99b18deead547626410ccd8c6f75ad2d54de8ee66c9d8c6f75ad2d519135a66c637bad696aa3b99b18deebb66b4b551dccd8c6f75ad2d547647a66c637bad696aac247733631c007bad696aa3b99b18e1435a5aa8ec71ccd8c6f75ad3325aa702794cd8c6f75ad2d52db33631bdd6b4b5527a3b99b18e1f3dd6b4b551dccd8c7119eeb5a5aa8ee66c637bad696aa3b01133631bdd6b4b551d96d
  | 6, 4 => 0x99b1d231bdd6b4b551dcf299b18deeb5a5aa12a66c9d8c6f75ad2d52f733631bdd6b4b551da1a99b18deeb5a5aa8ecdcccd8c6f75ad2d54ca8ee66c637bad696aa3b13f33631bdd6b4b5550a3b99b18deeb5a5aa8ec82ccd8c6f75ad2d54760b266c637bad69992d52b933631be67bad696aa3b8c6f75ad2d54761a414ccd8c6f75ad2d547656e66c637bad696dad547733631bdd71ad699bad5
  | 6, 5 => 0x99b18e03bdd6b4b551dccd8c6f75ad2d547607a66c637bad698723b31133631bdd6b4b5551a3b99b18deeb5a5aa8ed1bccd97918e2735a5aa8ec004cd8c6f75ad32e5ab18deeb5a686b551d8fc99b18deeb5a5aa620254cd8c70e1eeb5a4764ae66c637bada9ad2d547733631bdd6b4b551d98a99b18deeb5a5aa8ec36ccd8c6f75ad2d547681666c637bad69a42d547733631bdd6b4b5552a3b
  | 6, 6 => 0x99b18deeb5a5aa8ec8eccd8c6f75b7b5a5aa8ee66c8e8c6f75ad2d54773365c4637bad696aa3b99b18deeb5a5aa8ecf150999b18deeb5a5aa8ee66c638b2f75ad2d547733631bdd6b4b551da2899b18e113dd6b4b551dccd8c7125eeb5a5aa82266c898c6f75ad2d547733631c4e7bad696a84e00133631bdd6b4b5518ccd8c6f75ad3525aa8ee66c637bad696aa3b1e800266c637bad696a9de
  | 6, 7 => 0x99b18deeb9d5aa8ecedccd8c6f75ad2d54a68ee80ccd8c6f75ad2d54773363ebdd6b4b551d8e399b18dad2d547629c12ccd8c6f75ad2d54767ce684cd8c6f75ad2d547733631bdd6b4b552423b99b18deeb5a5aa8ec0fccd8c6f75ad3065aa8ee66c637bada1ad2d54773e266cad8c6f75ad23b99b18deeb5a5aa8ec504cd8c6f75ad33a5aa8ee66c637bad696aa3b2f933631bdd6b4b551d9ae
  | 6, 8 => 0x133631bdd5aa8ec4d4cd8c6f75ad2d558a8ec004cd7bad696aa3b0db33631bdd6b4b551da2200133631bdd6b48ec2bccd8c6f75ad2d53e463e794cd8c6f75ad2d53b7335eebb76b4b551d8a099b18deeb5a664b54f94fc8c6f75ad3435aa8ee66c637bab551d91e1b333631bdd6b48ec9a05399b18deeb726b4b551d80099b18deeb5a6028ee66c637bad91ad2d547733656c637bad691d9c0
  | 6, 9 => 0x99b18deeb5a5aa8ec32ccd96518deeb5a5aa8ee66cc78c6f75ad2d547733631bdd6b4b5559a3b99b18deeb5a5aa8ec9eccd8c6f75ceb5a4764a266c637bad696a8c809533631bdd6b4b551da0199b18deeb5a5aa8ed0c4cd8c6f75ad2d54761a67c4cd8c6f75ad28d47733631bdd6b4b551d99399b18deeb5a68ab551dccd8c6f75ad2d547620a66c637bad696aa3b12d336464637bad696aa3b
  | 6, 10 => 0x99b18deeb9d6b4b54edccd8c6f75ad2d547629e66c637bad69972d547733631bdd6b4b551d8ae99b26231c4e7bad696accd8c705deeb5a5aa8ee66c637bad696aa3b45733631bdd6b4bc56aa3b99b1b631bdd6b4b551dccd8c6f75ad2d54763226f4cd8c6f75ad2d547733631bdd6f2d696aa3b99b18deead54765b4644cd8c6f75ad2d538043271ccd8c6f75ad2d547733631b5a5aaaa91d934
  | 6, 11 => 0x99b18deeb5a5aa8ec22ccd8c6f75ad2d548e8ec004cd8c6f75ad2d53f133631bdd6ced696aa3b99b18deeb5a5aa8ec0cd0699af75ad2d547628266c637f2f75ad2d547733631b5a686b551d8e899b18deeb5a5aa8ec4dccd8c6f75ad2d547608666c637bad69772d547733631bdd6b4b716aa3b99b18e1ebdd6b4b551dccd98718dad2d547624666c637bad696aa3b04b33631bdd6b4b551da31
  | 6, 12 => 0x99b18e283dd6b4b551dccd96918deeb5a5aa8ee66c63784d696aa3b04b3e266c637bad691d95c99b18deeb5a5aaae11dccd8c6d696aa3b2f638e66c637bad696a9c62693e266c637bad699923b99b18deeb5a5aa8ec89ccd8c6f75ad2d54760f666c637baebdad2d547733661cad7bad696aa3b99b18deeb5a5aaa291dccd8c6f75ad2d547621266c63880f75ad2d547733631bdd6b4a351d81d
  | 6, 13 => 0x99b18deeb5a5aa8ece14cd8c6f75ad2d54e88ee66c637bad696aaaa47733631bdd6b4c456aa3b99b18deeb5a5aa8ec68ccd8c6f75dfb5a5aa8ee7b4cd8c6f75ad2d547733631b5a5aa8eced9a500133631bc66b4b551dccd8c6f75bbb5a5aa8ee66c637bad696aa3b2c133631c286b4b551d9f299b18deeb5a5468ec29ccd8c6f75ad23b38047a834cd986f75ad2d547733631bdd6b4b551d810
  | 6, 14 => 0x99b2b5eeb5a5aa8ec76ccd8c6f75ad2d55788ee66c637bae35ad2d547733639c637bad696aa3b9f733631bdd6b4b551dccd8c6f75ad3545aa8ee66c637bad696aa3b13b3ca66c637bad696a90c00133631c247bad696accd8c6f75ad2d54767ca66c637bad696aab947733631b5a5aa8ecfd9889d133631bdd6b4b551dccd8c6f75ad2d55188ee7c4637bad696aa3b1e733631c497bad696aa3b
  | 6, 15 => 0xa0533631b5a5aa8ec30ccd8c6f75ad30f5aa8ee66c637bad696aa3b0b533656c637baec5ad23b00133631bdd6b4b5444ccd8c6f75ad2d54761fa77ccd8c6f75ad2d5477335eeb5a686b551d8ed99b18deeb5a5aa8ec7100099af75ad2d547652266c637bad696aa3b31333631bdd6b4b551d81599b2b631bdd6b48ec6cccd8c6f75ad2d547683e66c637bad696aa3b39b33650c637bad696aa3b
  | 6, 16 => 0xa0d336273dd6b4b551dccd8c6f75ad3515aa8ee7f4f88c6f75ad2d547733631bdd6b4b551d84099b18deeb5a476478864cd8dd18deeb5a5aa8ee714cd8c6f75ad2d547733631bc26b4b5551a3b99b18deeb5a5aa9f91dccd93af75ad2d547683a66c637bad696aa9847733631bdd6b4b55100c89fd18deeb5a5aa8ec9dccd8c6f75ad2d54888ee66c637bad696aa3b32933631bdd73ad694ea3b
  | 6, 17 => 0x99b18deeb5a5aa8ecbd4cd8c6f75ad2d54760ee66c637bad696aa3b0ef40a66c63784d696aa3b99b18deeb5a47636429ccd8c6f75ad2d54767e266c9d8c6f75ad2d547733631bdd762d696a97899b18deeb5a5aa8ec99ccd8c6f75ad2d547667a66c637bad696aa3b35133656bdd6b4b551d86999af75ad2d54762802dccd8c6f75ad2d53e45b666bdd6b4b551d9340a733631bdd6b4b551d828
  | 6, 18 => 0x99b18deeb5a5aa8eca0ccd8c6f75ad2d54762f666c637bad696a98f19133631c387bad691d81d99b18deeb5a5aa8ecef80099b18deeb5a5aaa0666c637bacdd6aa3b13200266ca17bad696aa3b001335eeb6a6b4b551dccd8c6f75ad2d547626266c637bad696aa3b2f33e231bdd6b4b551d81d99b18deeba96b4b551dd0399b18deeb5a5aa8ee66c637bad696aa3b3e933631bdd6b4b550704a
  | 6, 19 => 0x99b18deebd16b4b551dccd8c6f75ad2d547654666c637bad696aa3b3e333631c497bad696a98599b18deeb5a5aa8ec254cd8c6f75ad2d54761ae66c637bae51ad3435ab33631bdd6b4b551d84299b18deeb5a5aa8ec1cccd8c6f75ad2e05aa8ec004cd8c6f75ad2d519b33631bdd5aa8ec7685b99b18deeb5a5aa8ec8bccd8c6f75dbb5a5aa8ee66c9d8c6f75ad2d538133631bdd6b48ec8f0d9
  | 6, 20 => 0x99b18deeb5a5aa8ec3cd0599b18deeb5a5aa8ee66c636b4b551d8e30c333631bdd6b4ca56aa3b99b18deeb5a5468ec8f4cd98718dad2d54767ca66c637baf0dad2d547733631bdd6b4b551d85100133631c426b4b551dccd8c6f75eb35a5aa8ee66c637bad696aa3b41d33631bdd6b4b551d8c999b18deeb5a5aa8ec524cd8c6f75ad23b38014e66c637bad696aa3b1d533631bdd6b4b5486019
  | 6, 21 => 0x133631bdd6b4b551dccd8c70a1eeb5a5aa7ca66c637bad696aa8147733631bdd6b4cb16aa3b99b30deeb5a5aa8ec14ccd942f75ad2d551a8ee794cd8c6f75ad2d547733631bdd6b4b551d8c699b18deeb5a6028ec79ccd7bad696aa3b41c62266c6389cd696aa3b0cb33631bdd6b4b551d8d899b27231bdd6b4b551dccd93118deeb5a5aa8ee66c637bad696aa3b36133631bdd762b551d8d9
  | 6, 22 => 0x99b18deeb5a5aa8ec9dccd8c6f75ad3355aa8ee66c637bad696aa3b0d133631bdd6b4b551d9b20013d631bdd6b4b551dccd8c6f75d835a5aa8ee7f4cd8c6f756aa3b0b733631bdd6b4a8d1d89199b18de135a5aa8ec434cd8c6f75ad2d547642a66c637bad696aa7047733631bdd6b4d0d6a8cd99b18deeb5a5aa8ecf44cd8c6f75ad2d547684666c637bad6983ad547733631bdd6b4b551d911
  | 6, 23 => 0x99b18deeb5a5aa7e05000099af75ad2d547654666c638aef75ad2d547733631bdd6b4b551d98d99b18deeb5a5aa8ec964cd8c70a1ad2d547621a784cd8c6f75ad2d547600266c637bad696aa478c6f75ad2d547629c12ccd8c6f75ad2d54767ee66c637bad69a9ad547733661c63892d696aa3b99b18deeb5a51a8ece04cd8c6f75ad2d5476110004cd8c6f75ca35a5ab33631bdd6b4b551d970
  | 6, 24 => 0x99b18deeb5a5aa8ec6cccd8c6f75ddb5a5aa8ee66c637bad696aa7a47733631bdd6b4b554d23b99b18e1abdd6b4b551dccd8c6f75ceb5a5aa12a7c4cd8c70e1eeb5a4773363fc637bad696aa3b00133631bdd6b48ece4ccd8c6f75ad2d547625266cad8c6f75ad23b2193b666c637bad696aa3b99b18deeb5a5aa8ec7f4cd8c6f75d335a5aa8ee66c637bad691d9c02b933631bdd6b4b551d8fc
  | 6, 25 => 0x9f133631bdd6b48ec48ccd948f75ad2d55468ee66c637bad696aa3b03933631bdd6b4b551d96a99b18e24b5a5aa8ec30ccd8c6f75ad2d547616666c637bad696a9f23b733631bdd6b4be16aa3b99b18deeb5a5aa8ece34cd8c7015ad2d54764d266c637bad696aa3b0f733631bdd77ad696aa3b9ef33631bdd6b4b551dccd8c6f75ad2d54763a266c637bad696aa3b25133631bdd6b4b551da21
  | 6, 26 => 0x9fd335eeb5a5aa8ec36ccd8c6f75ad2d558e8ee66c636b4b5551a3b14e00266c637bad691d89299b18deeb5a640b551dccd8c70e1ad2d547638e66c637bad69a12d547733631bdd6b4b555fa3b99b18deeb5a5aa8ec15ccd8c6f75ad2d547638266c637bad696aa3b04733631c4e7bab551d85c99b30e31b5a5aa8ec12ccd8c7139eeb5a47615e31bdd6b4b5563a3b27733661c636b4b5551a3b
  | 6, 27 => 0x99b18df43dd6b4b551d80099b18deeb5a4764a266c637bad696aa3b3ad3fa66c637bad416aa3ba0d33631bdd6b4b551dccd8c6f75ad2d54765e266c637bad696aa3b2a733631c367baf09ad23b99b18deeb716b4b551dccd8c6f75ad2d547640266c637bad99ad2d547718deeb5a5aa8ec9d8f399b18deeb5a5aa3204300099b18deeb5a5aa65a66cb98c6f75ad2d547733631bdd756d696aa3b
  | 6, 28 => 0x99b18deeb9d6b4b54b6ccd8c6f75ad3555aa8ee66c637bad696aa3b0bd33631bdd6b4b551d8a500133631bdd6b4a751dccd8c6f75ad23b2b807666c708c6f75ad2d54773d631bdd6b4b5546a3b99b18deeb5a648b551dccd8c6f75ad3445aa8ee66c637bad696aa3b2b533631bdd6b4b551d95999b18deeb5a6a0b551dccd8c6f75ad2d55168ee7c4cd8c6f75ad23b27733631bdd6b4b551d88d
  | 6, 29 => 0x99b1ca31bdd6b4b551dccd8c6f75ad2d5476368004637bad696aa3b1f933631bdd6b4b551d82299b18deebc26b4b551dd028c6f75ad2d547609666c637bad696aa3b3673ca66c637bad696aa2099b18deeb5a5aaae91dccd8c6f75ad2d547639266c637bad696aaa447733631bdd728d696aa3b99b18deeb5a5aaaed1d80099b301eeb5a5aa8ee8346389cf75ad2d547733631bdd6b4b551d957
  | 6, 30 => 0x99b18deeb5a5aa98c504cd8c6fadeeb5a5aa8ee66cc37bad696aa3b0c333631bdd6b4ce16aa3b9e533631b5a5aa8ec5580099b18dad2d547619666c637bad696aa3b14d33631bfb7bad696aa3b99b18deeb5a6648ec0e80099b18deeb5a4764c674ccd8c6f75ad2d547733631bdd6b4b551d89a00133631b5a5aa8ecd2ccd8c6f75e135a5aa22666cb88c6f756aa3b1da00266c636b4b555523b
  | 6, 31 => 0x9b533631bdd6b4b551dccd8c6f75ad2d559a8ee66c637bad696aa3b09d33631bf67bad696aa3b99b18deeb5a5aa8ecba4cd8c6f75ad2d547607666c637bad699bad547733631bdd6b4b551d8f799b18deeb5a5aa8ec194cd8c6f75ad2d547648a66cad8c6f75ad2d547735266c637bad696aa3b99b18deeb5a5aa8ec954cd8c6f75ad2d547633666c637bad696aa3b0b1335eeb5a5aa8ec34829
  | 6, 32 => 0x99b18deeb5a5aa8ec234cd8c6f75ad34347636e814cd8c6f75ad2d546333631bdd6b4b54ae04a99b18deeb826b4b551dccd8c6f75d135a5aa8ee724cd8c6f75ad2d54773363cc637bad696aa3b99b18deeb5a5aa8ec9800099b18dad2d54762b266c637bad696aa3b09333631bdd6b4b551d801a0533631bdd6b4b551d80099b18dad2d547653666c637bad69a02d547600266c6385cd696aa3b
  | 6, 33 => 0x99b18deeb5a5b0b551dccd7bad69a1ad54762827c4cd8c6f75ad2d5457335eeb5a5aaae51d9349eb33631bdd6b4b551dccd8c6fb5eeb5a5aa8ee66c63850f75ad2d52f733631bdd780d696aa3b99b18deeb5a5aa8ece4ccd8c6f75ad2d54760b666c63806f75ad2d547733631b5a5aaa351d94d99b18deeb5a5aa8ec3b4cd8c6f75ad31b5aa8ee66c637bad696aa3b00933631bdd6b4b54ae086
  | 6, 34 => 0x13365e4636b4b551dccd8c6f75ad2d547627a66bdd6b4b551d93414133631bdd73ad696a90c99b18e08b5a5aa8ecc44cd8c6f75ad2d547603a7f4637bad696aa3b0d333631c247baf09ad2d599b18deeb5a5aa8ec124cd8c6f75ad2d54762f266c6378cd696aa3b043336454637bad696aa3b99b18deebc25aa8ec4d50099b18deeb5a5aa8ee66c637bad696aa3b21933631c387bad696aa3b
  | 6, 35 => 0x99b18deeb5a5aa880bdccd8c6f75ad2d54763b266c637bad696aa3b0d933631bdd6b4b55101c0a0d3fa31bdd6b4b551dccd8c6f75c235a5aa8ee66c637bad699923b21933631bdd6b48ece498800133631bdd6b4b54c9ccd8c6f75ad2d54d68ee66c637bad696aa92477336404637bad696aa3b99b18deeb5a5f2b551dccd8c6f75ad2d547617266c637bad69a4ad547733631bdd6b4b5531a3b
  | 6, 36 => 0x99b18ddbb5a5aa8ec30ccd8c6d696aa3b0c209666c63892f759bad547733631bdd6b4b551d8ef99b18deeb5a5aa5ec254cd8c6f75ad2d547657266c637bad696aa3b20933631bdd70ed696aa3b99b18deeb5a5aa880f900099b18e02b5a5aa8ee66bdd784d696aa3b14733631bdd6b4b5528a3b99b18deeb5a5aa8ec9200099b149eeb5a5aa8ee66c637bad696aa202b933631bdd6b4a351d90c
  | 6, 37 => 0x133631bdd6b4b5487ccd8c6fbdeeb5a5aa8ee66c637baee9ad2d5477336354637bad696aa3b9f133631bdd6b4b1d1dcfe99b169eeb5a5aa8ec004cd8c6d696aa3b15733631bdd6b4b551d9c099b18deeb5a5aa8ec794cd8c6f75ad2d5476688004cd95118deeb5a4773ca31bdd6b4b551da2099b18e173dd6b4b551dccd8c6f75ad2d547617e66c637d4f75ad2d547733631c49784d696aa3b
  | 6, 38 => 0x99b18deeb5a5aa8ec4ccf899b18dad2d54762b266c637bad696aa3b27f33631bdd6b48ec9589199b18de135a5aa8ec48ccd8c6f75ad2d547669666c637bad696aa9147733664c637bad696aa3b99b18deeb5a5aa8ec29ccd8c6f75ad2f25aa8ee7f4637bad69a82d547733631bdd6b4cc96a97b99b18deeb5a5aa8ec40ccd95b18deeb5a5728ee66c636b4b551d8910c333631bdd6b4b551d867
  | 6, 39 => 0x99b24a31bdd6b4b551dccd8c6f75ad2da5aa8ee66c637eef75ad2d547600266c636b4b551d9fb99b18deeb5a5aa8ec55ccd8c6f75ad32e5aab1e66c637bad696aa3b0e9336603dd784d696aa3b00133631c477bab551dccd8c6f75b6b5a5aa8ee66c637bad696aac147733631bdd6b4b54f904a99b18deeb5a5aa8ecf34cd8c6f75ad2d54ba24666c63836f75ad2d547733631bdd6b4b551d907
  | 6, 40 => 0x99b18deeb5a5aa8ecbfccd90718deeb5a5aa8ee704cd8c6f75ad2d547733631bdd6b4b551d9d099b18deeb5a5aa700b6ccd95af75ad2d547628266c637bad696aa3b12f33631bdd6b4b551d8b899b18deeb5a5aa8ec434cd8c6f75ad2d547662e66c636b4b551d9f22f600266c637bad696a97899b18deeb5a5aa8ecb580099b18deeb5a5668ec004cd8c6f75ad33047733631bdd6f6d696aa3b
  | 6, 41 => 0x9b733631bdd6b4b551d80099b18deeb5a5aa61666c637bad696aa3b2373363ac637bad696aa3b99b18deeb5a5c4b551dccd8c6f75cdb5a5aa8ee66c637bad699cad547733631bdd762d691d85399b18deeb5a546a351dccd8c6f75ad2d547674e66c637bad696aa7947733631b5a5aa8ecbd88699b30deebb76b4b551dccd8c6fe9eeb5a5aa8ee66c637bae01ad2d547733631bdd6b4b551d829
  | 6, 42 => 0x99b1be31bdd6b4b551dccd8c6f75ad2d552c8ee66c636b4b5551a3b0c200266c637baeadad23b99b18deeb5a5aa8ec054df99b18deeb5a5aa8ee66c637badb9ad2d547733631bdd6b4b551d87a99b18deeb5a5feb551d80099b18deeb5a5aa73666c637baf09ad23b12533631bdd6f8d696aa3b99b18deeb9c6b4b551dcf899b18de8b5a5aa8ee66c637bad696a97b21933631c527bad696aa3b
  | 6, 43 => 0x99b18deeb5a5aa8ec79ccd8c7031eeb5a5aa8ee66c637bad696aa3b0cd33631bdd6b4cfd6aa3b99b18e24b5a5aa8ec95ccd8c7049eeb5a5aa8ee66c637bad696a84a03333631bdd6b4b551d8c399b18dad2d547621830ccd8c6f75ad33c5aa8ee66cc37bad696aa3b0b733631bdd6b4b551d9be99b18e24b5a66eb551dccd8c6f75ad2d547684e66c637bad6946a3b1b333631bdd6b4b551d8d4
  | 6, 44 => 0x99b18deeb5a69eb551dccd8c7125eead547638e66ccc8c6f75ad2d547733631bdd6b4b551d82699b18deeb5a686b551dccd8c6f75ad2d547682266c637e2f75ad2d547733631bdd722d696aa3b99b30deeb5a686b551dccd8c6f75ad2d547612266c637baf21ad2d547733631c477bad696aa3b99b18de135a5aa8ecf94cd8c6f75ad2d547606a794cd93b18deeb5a5ab3364ec637bad696a819
  | 6, 45 => 0x99b2e1eeb5a686b551dccd8c6f75ad2d547688266cad8c6f75ad23b25733631bdd6b4b556390f99b27631bdd6b4b54c44cd8c6f75ad2fd5aa8ee66c637bae75ad3325ab33631bdd6b4b1d1d81d99b18deeb5a5aa8ec5bccd8c6f756aa3b0b6086834cd7bad696aa3b0d333636bdd6b4b551d81d99b18deeb505aa8ec10ccd8c6f75ad2d547603266c637bad696aa3b06133631bf07bad696aa3b
  | 6, 46 => 0x99b18deeb5a5aa8ec0b4cd8c6f75ba35a5aa8ee66ca78c6f75ad2d547733631bdd6b4b55128219fd18deeb5a5aa8ec10ccd8c6d696aa3b1c626666c637bad696aa3b10133631bdd73ad696a8869d533631bdd6b4b551dccd8c6f75ad2d54fe8ee66c637bad696aa3b21f33631bdd6b4b551d86199b18deeb5a5aa8ec8100099b18deeb5a5aa98e66c637bae756aa3b19133631bdd6b4c396aa3b
  | 6, 47 => 0x99b18deeb5a5aa8ec9accd8c6f75ad3215aa8ec004cd8c6f75ad2d51a333631bdd6b4b555623b99b18deead547676cb6ccd8c6f75ad2d544006666c637bad696a98f03200231bdd6b4b551d95399b20631bdd6b4b551dccd8c6d699bad547638e66c637baec5ad28d4773365c3dd6b4b551d85b99af75ad2d54764d076ccd8c70d1eeb5a5aa8ee66c637bad696aa3b0e133631bdd6b4b551d8b9
  | 6, 48 => 0x99b18deeb5a5aa8ec7b4cd8c6f75ad2d54763b666c637bad696aab1477336544637bad696aa3b9fd33631bdd5aa8ec79ccd8c6f75ad2d547685666c637baeb5ad2d547733631bdd6f0d696aa3b8c6f75ad2d547663c0cccd8c70ddeeb5a5aa8ee66c636b4b551d9f214f18deeb5a5aa8ec9d81d99b30e31b5a5aa8ec71ccd8c6f75ad2d54764d266c637bad696aa6c4773ca66c63850f75ad2d5
  | 6, 49 => 0x9ff33631bdd6b4b551dccd8c6f75ad23b0a60767e4cd8c6f75ad2d547733631bdd6b4b551d82700133631bdd6b4a411dccd93af75ad2d547612a66c637bad699823b44133631bdd6b4b551d88599b18deeb5a5aa8ec7accd970f75ad2d54764d27c4cd8c6f75ad2d532733631c4e7bad696aa3b00133631c1b6b4b551dc637bad696aa8d47654e66c637bad696aa3b3b133631bdd6b48ec8f01d
  | 6, 50 => 0x99b18e143dd6b4b540c80099b18deeb5a5aa820004cd93118deeb5a5ab33631bdd6b4b554ea3b99b18e13bdd6b4b551dccd8c6f75ad2d538012a66c637bad696aa3b1e133631bdd6b4b551d96c99b18deeb5a5aa9d079ccd8c6f75ad3375aa34666c637bad69992d519000266c637bad696a9c699b18deeb5a5aa430644cd8c6d696aa3b140184004cd8c7045ad2d547718deeb5a6a0b551d8f3
  | 6, 51 => 0x99b1fa31bdd6b4b551dccd8c6f75ad2d53e421a66c63892f75ad23b26333631bdd6b4bb56aa3b99b18deeb5a5aa8ec1a4cd8c6f75ad2d54766aa794cd8c6f75ad3325ab335eeb5a686b551d86999b18deeb5a5aa8ecb24cd8c6f75ad2d55a88ee66c637bad696aa4704342266c637bad696aa3b99b18deeb5a664b540cccd8c6f75ad2e35aa8ee66c637bad696aa3b41b33631bdd6b4b551d8a3
  | 6, 52 => 0x99b18deeb5a5aa73495ccd94918deeb5a5aa8ee6c4cd8c6f75ad2d547733631bdd6b4b551d9a099b18deeb5a5aa9551dcf28c6f75ad2d547606666c637bad6995ad547733631bdd6b4b551d9ba8c6f75ad2d54763cc10ccd8c7009eeb5a5aa8ee66c636b4b5551a3b25733631bdd6b4b551d80999b18deeb5a5aa8ec02ccd95b18deeb5a4764d266cb68c7139eead547733631bdd6b4b551d889
  | 6, 53 => 0x99b18deeb5a5aa8ec09ccd8c6fa9ad2d547608666c637baf35ad2d547733631bdd6b4b551d98799b18deeb5a4762440eccd95118e273dd6b48ee66c637bad696a9c031f33631bdd6b4a411d8f399b18e0a3dd6b4b551dccd96f18deeb5a5aa8ee66c637bad696aad147733631bdd6b4b551d81499b18e02bdd6b4b551dccd8c6d696aa3b25638e78ccd8c6f75ad2d547733631bdd73ad696aa3b
  | 6, 54 => 0x99b18deeb5a5aa9751d80099b18df535a5aa8ee31bdd6b4b551d8f30d33364ec637bad696a9f299b18deeb5a5aa8ecc44cd8c6f75ad2d54764da66c637bad696aa8d47733631bdd6b4cc91d9c099b18e24b5a5aa8ec53ccd8c6f75ad2d54761ce66c527bad696aa3b03b33631bdd6b4b551d90999b18deeb5a5aa8ec95ccd8c6f75ad2d547638e66c637bad6953a3b14133631bdd6b4b551d818
  | 6, 55 => 0x99b18deeb5a5aa8ec9e4cd8c6f75ad2d547618266c637bad696aa8d22f3fa66c63892f756aa3b99b18e033dd6b4b551dccd93b18deeb9d6b4b5666c637bad6981ad54773e266c637bad691d85399b18deeb5a5aa9f89580099b18deeb5a5aa89666c4e7bad696aa3b05333631bdd6b48ec9591e99b2b631bdd6b48ec0eccd8c6f75b135a5aa8ee66c63892f756aa3b0433364ec637bad696aa0e
  | 6, 56 => 0x99b25a31bdd6b4b551dccd8c71261c35a5aa8ee66c636b4b551d9f20c333631bdd6b4b54c797b99b18deeb5a5aa8ec014cd8c6f75ad2d55908ee66c637bad696aa3b30600266c6379ad696aa3b99b18deeb5a5aa9cd1dccd8c70e1eeb5a5468ee66c637bad69abad547733631bdd6b4d316aa3b99b18e08bdd6b4b551dccd8c6f75ad2d53b657266c637bad696aa6647733631bdd5aa8ec71899
  | 6, 57 => 0x99b18deeb5a5aa76ce04cd8c6f75ad2d547676a66cc38c6d696aa3b10d33631bdd6b4b555723ba0533631bdd6b4b54cb4cd8c6f75ad2d547653666c636b4b551d8a710d33631b5a5aa8ec9589199b18deeb5a5aa8ec7080099b18e1b3dd6b48ee66c637bad696a96d19133631bdd6b4b551d89099b18deeb5a5aa9c91dcd299b18deeb5a5aa8ee66c637bad696aa3b25d33656bdd6b4b555ca3b
  | 6, 58 => 0x99b18deeb5a5aa8ed17ccd8c70e1ad2d547624666c637bad696aa3b32d3364a4637bad696aa3b99b18deebb86b4b551dcf999b18deeb5a5aa8ee66c637bad696aa3b11733631bdd6b4b554093499b18deeb435aa8ec2dccd8c6f75ad2d547600e66c637bad696aa3b3fb33631bdd6b4b553b23b99b2ea31bdd6b4b551dccd8c6f75e335a5aa8ee66c637bae21ad2d547733661bdd6b4b551d934
  | 6, 59 => 0x99b18deeb5a51a8ec95ccd8c6f75ad2d54765ee66c637bad696aa3b07118e273dd6b4b551d86999b18deeb5a5aa76c0cccd8c6f75ad2d54761fe66c637bad696aa3b3b333631bdd772d696aa3b99b18deeb5a5aa8ec47ccd98718dad2d5476280004cd8c6f756aa3b0b800266c637bad691d95d99af75ad2d547628014ccd8c6f75ad23b25614e66c637bad696aabe47733631bdd6b4b551d891
  | 6, 60 => 0x99b18deeb5a5aa8ec3accd8c6f75ad2d53e443266c637bad69722d547733631bdd6b4b551d9f099b18deeb5a5e6b551dccd8c6f75ad2d547604666c637bad696aa3b07d3e266c637bad696aa3b99b18deeb5a5aa8ecf24cd8c6f75ad2d547648666c637bad696aa4947733631b5a5aa8ec718a799b18e1b3dd6b4b551d80099b2da31bdd5aa8ee66c63850f75ad2d5191335eeb5a5aaa351d951
  | 6, 61 => 0x133631bdd6b4a9d1dccd8c6f75ad2d54766fe66c4e7bad69a1ad547733631c2e6b4b5546a3b99b18deeb5a616b551dccd8c7125eeb5a5668ee66c637bad696aa3b0f9335eeb5a5aaa8d1d94899af75ad2d547628030ccd8c6f75ad2d55928ee66c637bad696aa3b06f18deebc26b4b551d8a799b18deeb5a5aab311dccd8c6f75ad2d54763ae66c637bad696aaa747733631bdd734d696aa3b
  | 6, 62 => 0x99b2f231bdd6b4b551dccd8c6f75ad2df5aa8ee814cd98718dad2d547733631bdd6b4c056aa3b00133631bdd6b4b553a4cd8c6f75ad3265aa8ec004cd7bad696aa3b14600266c637bad696aa2b99b18deeb9d6b4b55104cd8c6f75ad2eb5aa8ee66c637bad696aa3b1dd33656c637bad6951a3b99b18deeb5a5aa76cbd80099b18deeb5a5aa8067c4637bad696aac747600266c5a7bad696aa3b
  | 6, 63 => 0x99b18deeb5a5aa8ec27ccd8c6f75ad2d54764de66c637baec5ad2d53d933631bdd6b4b54bd96d9a733631bdd6b4b551dccd8c6f75adb5a5aa8ee7f4cd97118deead547600266c637bad696aa7e99b18e213dd6b4b551dccd8c6f75ad2d547616e66c637baeadad34347733631bdd6b4b551d90399b18deeb5a66cb551dccd8c6f75ad2d54be8ee66c637bad696a95c21933631bdd6b48ec9d81d
  | 6, 64 => 0x99b18deeb5a5aa8ec6dccd8c6f75ad2d559e8ee66c637bae75ad2d531f33631b5a5aa8ec5389199b18deeb5a5f8b551dccd8c6f75ad2d540224666c63842f75ad2d547733631bdd6b4b551d8b199b18deeb5a618b551dccd8c6f75ad2d547651266c7b8c6f75ad2d547733631bdd6b4b551d80f99b18deeb5a5e28ec504cd92f18deeb5a5aa8ee66cac8c6f75ad2d547733631c327bad696aa3b
  | 6, 65 => 0x99b18deeb5d6b4b551dccd8c6f75ad2d547624a66c637baf65ad2d547733631bdd6b4b552a23b99b18deeb5a5aa8ec034f299b18deeb5a5aa63e66c637bad696aa3b2bb33631c477baf096aa3b99b18deeb5a5aa8ec8e4cd8c6f75d435a5aa8ee794cd8c6f75ad2d510d33631bdd75cd696aa3b99b18deeb5a5aa8ecc7ccd8c6f75c1b5a5aa8ee66c8d8c6f75ad2d547733631bdd6b4b551d852
  | 6, 66 => 0x99b18e07bdd6b4b551dccd8c6f75ad2d54760aa66c637bad95ad2d547733631bdd6b4b54bd88699b18e0fbdd6b4b551dccd8c6f75d8b5a47647a66c637bad696aa3b07533656c4e7bad696aa3b00133631b5a5aa8ec744cd8c7155eeb5a5aa8ee66c637bad696aaca4773365ac637bad696aa3ba0518deebc26b4b551dccd8c7125ad2d54765ee66c637bae49ad2d547733631bdd6b4d196aa3b
  | 6, 67 => 0x99b18e0db5a5aa8ecedccd8c6f75ad2d547652a66c63870d696aaa347733631bdd6b4b554823b99b18e143dd73ad696accd8c6f75ad3565aa8ee66c637bad696aa9447733631bdd6b4b553023b99b18deeb5a6b0b551dccd8c6f75ad2d547604a66c637bad696aa3b27333631c4d7bad696aa3b99b18deeb5a476570864cd8c6f75ad23b21814e66c858c6f75ad2d547733631bdd6b4b551d9c1
  | 6, 68 => 0x99b18deeb5a5aa8ec564cd8c6f75ad3305aa8ee66c6389ef75ad2d547600266c637bad696a9eca1533631bdd6b4b551dcdd99b18deeb5a5aa8ee66bdd6b4b551d9340d200266c637bad696a91799b18deeb5a5aa8ec0dccd8c6f75ad2d547666666c637baf29ad2d547733631c607bad696aa3b00133636bdd6b4b551dccd8c6f75ad3275aa8ee66c63850f75ad2d547733631bc26b4b551d8e3
  | 6, 69 => 0x99b18df93dd6b4b551dccd8c7121eeb5a5aa8ee66c637bad691da202bb3e266c637bad691d91e99b18deeb5a5aa8eca44cd89cf75ad2d547616e834637bad696aa3b1e733631bdd6b4b551d8ba99b18e073dd6b4b551dccd8c7075eeb5a5aa8ee66c637bad696aa3b3d933631bdd6b4b551d8bb99b18deeb5a636b5546ccd8c7091eeb5a5aa8ec004cd8c6f75ad2d54bb3365dc637bad696aa3b
  | 6, 70 => 0x99b30e31bb76b4b551dccd8c6f75ad2d547602e66c9d8c6f75ad2d52b933631bdd6b4b551d90b99af75ad2d54761a42dccd8c6f75ad2d547659e66c637bad696aa3b26337266c637bad696aa3b99b18dfabdd6b4b551dccd8c6f75ad2d547684266c637badfdad2d54773ca66c6379ad696aa3b99b18e2d3dd6b4b551d80099b18de8b5a5aa8ee66c637bad696a98f2b9336424637bad696aa3b
  | 6, 71 => 0x99b18deeb5a5aa77879ccd8c70a1eeb5a5aa570004cd8c6f75ad30e47733631bdd6b4b551d9e099b18deeb5a5aa2180c80099b18deeb5a47636e66c637bad71ad2d547733631bdd6b4b551da2599b18e24c286b4b551d80099b18deeb5a636b5666cb88c6f756aa3b04340a66c636b4b551d8a799b18deeb5a5aa76c644cd95af75ad2d547614e824cd8c6f75ad2d5477336273dd6b4b551d934
  | 6, 72 => 0x13363ebdd6b4b551dccd8c6f75bab5a5aa8ee66c637bae61ad2d547600266c637bad6978a3b9fd33631bdd5aa8ec4cccd8c6f75ad2d54760da66c63898f75ad2d54773365c4ad7bad696aa3b99b18deeb5a628b551dccd8c6f75ad2d52da06666c7d8c6f75ad2d547733631bdd6b4b551d97299b2e231bdd686b551dc637bad696aa3b44063e66c637bad699f2d547733631bdd6b4b551d8dd
  | 6, 73 => 0x133631bdd6b4b551d82099b18deeb5a5aa8ec06ccd8c6f75ad2d52da572834637bad696aa3b05333631bdd6b4b551d929
  | 7, 0 => 0x133631bdd6b4b551d84a00133631bdd6b4b551d8a00013fa66c637bad696aa3b00133631bdd6b4b551d8f300000266c637bad696aa3b0013ca66c637bad696aa3b00133631bdd6b4b5546a3b00133631bdd76ed696aa3b00133631bdd6b4b551d8a70013364ec637bad696aa3b00133631bdd6b4b551d96d00133631bdd6b4b551da2000133631bdd6b4b551d93b00133631bdd6b4b551d82900133631bdd762d696aa3b00133631bdd73ad696aa3b
  | 7, 1 => 0x141a66c637bad696aa3b00133631bdd6b4b5551a3b00133631bdd6b4b551d9f200133631bdd6b4b551d90c00133631bdd6b4b551d92b00133631bdd6b4b555ca3b00133661c637bad696aa3b00133631bdd6b4b551d81d00133631bdd6b4b551d95c00133631c387bad696aa3b00133631bdd6b4d0d6aa3b00133631bdd6b4d416aa3b00133631bdd6b4b551d86100133631bdd6b4b551d8e300133631bdd6b4b551d88600133631bdd6b4b551d8d9
  | 7, 2 => 0x133631bdd6b4b551d8190013365c4637bad696aa3b00133631bdd6b4b551d91e00133631c4e7bad696aa3b00133631bdd6b4b551d85300133631bdd6b4b551d8ed00133631c497bad696aa3b00133631bdd6b4b551d9db00133631bdd6b4b551d85b00140a66c637bad696aa3b00133631bdd6b4b551d89900133631bdd6b4b551d8c800133631bdd6b4b551d98f00133631bdd6b4b551d97b00133631bdd6b4b5563a3b00133631bdd6b4b551d825
  | 7, 3 => 0x133631c287bad696aa3b00133631bdd6b4b551d89100133631bdd6b4cdd6aa3b00133656c637bad696aa3b00133631bdd6b4b551d86900133631bdd6b4b551da0e00133631bdd6b4b551d98800133631bdd6b4b551d82100133631bdd6b4cc96aa3b0013e266c637bad696aa3b00133631bdd784d696aa3b00133631bdd6b4b551d93400133631bdd6b4b551d9c0
  | 8, 0 => 0x266c637bad696aa3b
  | _, _ => 0
private def shifts : Nat → Nat → Nat
  | 4, 0 => 0x2001a00301601201000e000000000008000000001000004000000007
  | 5, 0 => 0x2e02800000000102600002202001e00001601400000e00100500b00000100301300c005000001001006000000005
  | 5, 1 => 0x5400100700005204e04800004400004200100000000503e00100000003c000038034000000032000003001005000
  | 5, 2 => 0x9609400000000100000009200300000100700108600000307e00100000307c00007600000006000005c001058056000
  | 5, 3 => 0x50da0d80010050000000010050d60d40000d20030d00000c40c00000000000000000000be0b40050a800009c098
  | 5, 4 => 0x30001000000000000000000010000000fc0f80050f20f00000000030ee0010010000ec0030e00000000dc
  | 5, 5 => 0x114600014413813600000000513413012e12c00012a12400011c00000100300011400000111210a000106102
  | 5, 6 => 0x100017c00000316a00000116800000016616015a00100000000100300115200000000000500300100000100114a
  | 5, 7 => 0x11bc1ba0011b800100b1b618e18c00018818200000000000000000100900000b000000001000001180001
  | 5, 8 => 0x21821621200100000100000020e00000100320c0010002082042000000000011fe1fa1f00011e01da1d81d61d41c8003
  | 5, 9 => 0x28428200100000000027c00100127200000100000300026e26400025200024e00000024000123823423022c
  | 5, 10 => 0x10012be0010002bc2ba0000000010000002b40012b00000000002a80002a42a200000000d000000000003298292286
  | 5, 11 => 0x2e80000000090010012e60000030000030000012e22e02dc2da0002d42d00090000000030000002ce0000070000002c6
  | 5, 12 => 0x33a33600000032800032000331c3163120000190000000012fc0000002fa2f60050000002f40000002ea00101f000000
  | 5, 13 => 0x37000000300000000000000000000936e00000036c00036a36836200035e00034600900934200034033e00d33c000003
  | 5, 14 => 0x39800500100000039600100000900100139439200000000138e001378000000000003003376015000000000000372000
  | 5, 15 => 0x1100d3f40093f23e40000000013da0030000000000013d00030033c40050000013c20000003c03b80003a839e39a
  | 5, 16 => 0x43000042e00041e00000041641400300700100000f00000040e00000000f4080004060000050074040014023fc3fa000
  | 5, 17 => 0x46045c00045a45800000045400344c44a00500100100300044600100043a000000000438000000436000000003000000
  | 5, 18 => 0x49048c00048a00000900000500000f48800348047c00000047a00000047447247046e00f00046c46a46800d462000000
  | 5, 19 => 0x4c80000004c60000004c40054c04be0014b20030000014aa0000000004a60010000000010010000094a449e000496494
  | 5, 20 => 0x1500900100000053653200053000052e00352c00000000000000000000352a00100052852452200150c00050a4f84ea
  | 5, 21 => 0x58400500500300000158001157c00056a00056800000700b00000000000000756400000056055a55800000000053a
  | 5, 22 => 0x900f5fc5ee0070000000010000035e80005e65e45e25e05d800000500000301d5c60005be0000005aa5a85a6000
  | 5, 23 => 0x163a00063400162c00061a61801f00061661461060e60c60a00100000300000060600000300760400060200b
  | 5, 24 => 0x500000001567601900000067466800000b00365a00100065600300000300001565064e648005644000000000000007
  | 5, 25 => 0x6a80050000006a60010006a20010000000000006a000069e00000703300069c00069067e00f00100700300000500367c
  | 5, 26 => 0x30000010006c06be6bc0030006ba00300000100000b0006b80006b60016b26b00230006ac00000d6aa007007001000
  | 5, 27 => 0x6e00010000000000070010006de6dc0090036da0006d80006d60000000050176d46d20006d06ca0000006c2001000
  | 5, 28 => 0xd73600000000d00000000173472c00372a71e6fe6fc0000006f86f60000000000000010006f46f20000150006f06e6
  | 5, 29 => 0x79679279078800178678477e76c76876600000b00000175800100000175074e74c00174873e73c73a000000001738003
  | 5, 30 => 0x7c67c003f7be0090000270000057b80010000007b60000000007b47b00017ac0007aa00000500000d00700079e000
  | 5, 31 => 0x7d40110000007ce0000000010010000010050210007ca007000
  | 6, 0 => 0x3600000102800001c00001600001000000c000003006000002000000000001000001000000000000000000000001003
  | 6, 1 => 0x505600100300500000005200100000100000000100305004e00100104c00100000100004a04600304203e03c003000
  | 6, 2 => 0x8e08000000000000000006a06800306600106000100000100700000005e00500000000005c00000100005a058
  | 6, 3 => 0x10000010010000ee0000ea0010000e60010010010d80000d40000010d20bc0000a000009e001096000000094092090
  | 6, 4 => 0x12412200300000312000000011800110c0001000030030000fc0000000000f60000010000030f40000000000f20000f0
  | 6, 5 => 0x300119000000018a00017e00000117c17617417217000016c00000116a00100013e00100013400000012e12c128126
  | 6, 6 => 0x1ae0000030000010000000011ac0010010000090011a80010010011a4000000000001196000000000007194000192
  | 6, 7 => 0x1f00031e80010000000000011e41e20001de1dc1da1d800b1d60010001d01c01be0001ba1b80010030010001b61b2001
  | 6, 8 => 0xb00027227026a00000000100026826626225e00000100325825600022e00100000d00000000000021a00120c204001
  | 6, 9 => 0x2b22b00002ae2ac0030010032a60002a229800029600329428c28a000286282000000000000000000278274000000000
  | 6, 10 => 0x2ee2ec0012ea2e82e40000012e00000002da2d20000032ca0000002c42be0050072ba2b80000002b60010012b4001001
  | 6, 11 => 0x32a32000000031a31800100131630e0030070113083000002fe0050000000050002fa0000002f82f2003000000000000
  | 6, 12 => 0x38a00738800300000037c00000037a372000001000000000001370001000000000001356000348346000344332330001
  | 6, 13 => 0x10000000003bc3b63b20000000000000003ac0013aa0000000003a83a63a43a20053a039e39839200139038e
  | 6, 14 => 0x14024000033fe3f200000b3e20000000003e03da3d80000010010000000000000000000170013d40000000133be00f
  | 6, 15 => 0x343443200142000100000941c00000300041a00341800000141641400300000141200140c406003000000000001404
  | 6, 16 => 0x45645400000000145245000000100900144c00000000344a00144444200001100000044043a00000043843600b001
  | 6, 17 => 0xd00549400001148a47e00000347c00147800000100100047447200300146c464462460000003000009000000458
  | 6, 18 => 0x10050030000000030010010000000010000050000034be4bc4ba0034b64b20004b000100b0004ae4aa4a849e00b000
  | 6, 19 => 0x30004f60014f44f24f00000014ea0000010004e600f0004e44e04de00f4dc4d60004d44c24c000d000000000
  | 6, 20 => 0x1754854654000353600053052651e00151400051200051000000050a0000010005085060000000000004fe0014f8003
  | 6, 21 => 0x58400058000000157c57a57800056e00000000056a01556800d00500356000000000000955e55c554001000552550000
  | 6, 22 => 0x5a000f01100000000000000000000059e59a00059800100059659200000159058e00000058a000586000000
  | 6, 23 => 0x6005ea0015e85d40005cc0000000010005c25be0000015ba0000005b400000b5b20000000005ac5aa0000005a6001000
  | 6, 24 => 0x64c00064263a00063662e00b62c62861a00900300361800561460e00000d00300b00060c60a60200100000b000
  | 6, 25 => 0x36a46a20000000006a069e69c00169869669400068000000166800500066666466200f00700766000000000100165e
  | 6, 26 => 0x6b60000000006b40000000000050000000000000000016b26b06ae0030036ac00900101100000f0000000006a8000003
  | 6, 27 => 0x6fe6fc00f0030056fa01f0006f80000006f20000070030000250016f06ee6ec0006ca0000000070006be6b8000
  | 6, 28 => 0x76200000175e00100000000075a00000000075475000074c74073c73a73800101f001000726001003712000000009
  | 6, 29 => 0x500000078877e77c00077800100000001500000101d00000000000377676e00500101176c00000100076a005001001
  | 6, 30 => 0x7da7d80050010007d20000070050000017cc0000007ca00b0070017c27b07ae00d7a200079a79078e00000300778a
  | 6, 31 => 0x500783483082e00082c82600082482281e8188168140058060000007f80007f07ee0000250000000137e27e0001000
  | 6, 32 => 0x86a86001900000003100000585600000085400b00000001100b00085284a84600000000b84400f001000000001003842
  | 6, 33 => 0x88c00000000000088a88600000100088400300500000000300b88200088087e00087a01300000000187800087200086e
  | 6, 34 => 0x300100d8c08be8bc0018b80008b60008b48b20008ac0008aa8a80000000170008a089a000005003894892021000
  | 6, 35 => 0x50010008fa0000008f60008f40008e600b0008de0000000018dc0008da8d48d200100d8cc8c88c40110008c2
  | 6, 36 => 0x992001100100000000000000000000002d91c001000007000918906900000
  | 7, 0 => 0x2500000c00000000001f00000900000100000300000800000200000000000100000100000000003b000015000
  | 7, 1 => 0x1900000500000000002d00007400005400004800000b00001300000100004400000300000b00003e000001000
  | 8, 0 => 0x0
  | _, _ => 0
private def bucketMod : Nat → Nat
  | 4 => 19
  | 5 => 1009
  | 6 => 1173
  | 7 => 62
  | 8 => 1
  | _ => 0
private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v =>
    let i := v &&& 2047
    if i = 0 then [] else wire i :: unpack k (v >>> 11)
private def readState (d i : Nat) : List Nat :=
  unpack (d+1) (states d (i / 16) >>> ((i % 16) * (d+1) * 11))
end Value71286.Free

namespace Value71286.Free

open Value71286

private def insertOrdered (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrdered x ys

private def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => insertOrdered x (ordered xs)

private def key (ws : List Nat) : Nat :=
  ws.foldl (fun h w => ((h * 11400714819323198485) ^^^ w) &&& 18446744073709551615) 1

private def count : Nat → Nat
  | 4 => 17
  | 5 => 1005
  | 6 => 1173
  | 7 => 61
  | 8 => 1
  | _ => 0

private def lookup (d : Nat) (ws : List Nat) : Nat :=
  let h := key (ordered ws)
  let j := h % bucketMod d
  let tag := (shifts d (j / 32) >>> ((j % 32) * 12)) &&& 4095
  if tag % 2 = 0 then tag / 2 else ((h ^^^ (h >>> 23)) + tag / 2) % count d

private def tracked (d : Nat) (ws : List Nat) : Bool :=
  let i := lookup d ws
  decide (i < count d) && (readState d i == ordered ws)

private theorem tracked_index {d : Nat} {ws : List Nat} (yes : tracked d ws = true) :
    ∃ i < count d, readState d i = ordered ws := by
  simp only [tracked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at yes
  exact ⟨lookup d ws, yes.1, yes.2⟩

def domain : Nat := 18446744073709551615
def rawTarget : Nat := 133262423871
def goal : Nat := 18446743940447127744
def rawRoots : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def mode : Bool := true
def cap : Nat := 8

def seedRoots : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

private def fullPairs : List (Nat × Nat) := [(0, 20), (0, 48), (1, 11), (1, 37), (2, 7), (2, 11), (2, 14), (3, 7), (3, 11), (3, 27), (3, 43), (4, 6), (4, 20), (4, 28), (4, 37), (4, 38), (4, 52), (5, 6), (5, 7), (5, 21), (5, 37), (8, 11), (8, 42), (9, 11), (9, 15), (9, 27), (9, 41), (10, 6), (10, 11), (10, 14), (10, 27), (10, 40), (10, 42), (10, 43), (12, 6), (12, 14), (12, 20), (12, 28), (12, 40), (12, 44), (13, 11), (13, 14), (13, 15), (13, 29), (13, 44), (13, 45), (16, 20), (16, 48), (18, 6), (18, 50), (19, 11), (19, 23), (19, 27), (19, 50), (19, 51), (24, 28), (24, 29), (24, 40), (25, 11), (25, 27), (25, 28), (25, 29), (25, 57), (26, 11), (26, 27), (26, 30), (26, 58), (32, 37), (32, 40), (32, 44), (32, 48), (32, 50), (32, 52), (33, 37), (33, 40), (33, 41), (33, 49), (34, 6), (34, 38), (34, 40), (34, 42), (34, 48), (34, 50), (35, 11), (35, 38), (35, 39), (35, 42), (35, 43), (35, 51), (36, 6), (36, 20), (36, 37), (36, 38), (36, 39), (36, 40), (36, 44), (36, 45), (36, 46), (36, 48), (36, 52)]


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pair_first : ∀ r ∈ fullPairs.map Prod.fst, domain.testBit r = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pair_second : ∀ r ∈ fullPairs.map Prod.snd, domain.testBit r = true := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pairs_valid : fullPairs.all (fun p => domain.testBit p.1 && domain.testBit p.2 &&
    !goal.testBit p.1 && goal.testBit p.2) = true := by decide

private def decorate (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (fullPairs.map Prod.fst) w, projBit (fullPairs.map Prod.snd) w)

private def flaggedNext (s : Nat) (ws : List Nat) : Bool :=
  nextD_cov mode domain (maskP fullPairs.length) (s + 2 - ws.length) (ws.map decorate)
    (fun _ child => !(tracked s (child.map Prod.fst)))

private theorem flagged_eq (s : Nat) (ws : List Nat) :
    flaggedNext s ws =
      nextD mode domain (s + 2 - ws.length) ws
        (fun _ child => coversP mode fullPairs child && !(tracked s child)) := by
  unfold flaggedNext decorate
  rw [nextD_cov_eq]
  rw [nextD_decor_eq mode (by decide) fullPairs pair_first pair_second]
  simp only [coversD_eq, List.map_map, Function.comp_def, show (fun x : Nat => x) = id from rfl, List.map_id]

private def blocks (s : Nat) (ws : List Nat) : Bool :=
  match s with
  | 0 => !(ws == [goal])
  | r + 1 => !(flaggedNext r ws)

private theorem insert_perm (x : Nat) (ws : List Nat) : (insertOrdered x ws).Perm (x :: ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertOrdered
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem ordered_perm (ws : List Nat) : ws.Perm (ordered ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons y ys ih => exact (List.Perm.cons y ih).trans (insert_perm y (ordered ys)).symm

private theorem no_run_table
    (certificate : ∀ d i, i < count d → blocks d (readState d i) = true) :
    ∀ d i, i < count d → RunD mode domain goal d (readState d i) → False := by
  intro d
  induction d with
  | zero =>
    intro i hi run
    have equal := zero_done run rfl
    have checked := certificate 0 i hi
    simp [blocks, equal] at checked
  | succ d ih =>
    intro i hi run
    have checked := certificate (d + 1) i hi
    simp only [blocks, Bool.not_eq_true', flagged_eq] at checked
    have step := nextD_complete run d rfl (readState (d + 1) i) (List.Perm.refl _)
      (fun _ child => coversP mode fullPairs child && !(tracked d child)) (by
        intro _ child hchild
        have covers := coversP_ok (u := mode) (d := domain) (T := goal)
          (by decide) fullPairs (by simpa only [(by decide : goal &&& domain = goal)] using pairs_valid)
          (show RunD mode domain (goal &&& domain) d child from by
            simpa only [(by decide : goal &&& domain = goal)] using hchild)
        have noTrack : tracked d child = false := by
          cases hb : tracked d child
          · rfl
          · obtain ⟨j, hj, eq⟩ := tracked_index hb
            have formed := Run.perm (ordered_perm child) hchild
            exact (ih j hj (eq.symm ▸ formed)).elim
        simp [covers, noTrack])
    exact Bool.noConfusion (step.symm.trans checked)

end Value71286.Free

namespace Value71286.Free

open Value71286
private def spanClaim (d lo n : Nat) := ∀ k, lo ≤ k → k < lo+n → blocks d (readState d k) = true
private def chunk (d lo len : Nat) := span (fun k => blocks d (readState d k)) len lo
private theorem chunk_ok (d lo len : Nat) (yes : chunk d lo len = true) : ∀ k, lo ≤ k → k < lo + len → blocks d (readState d k) = true := span_ok yes

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_0 : spanClaim 4 0 16 := chunk_ok 4 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_16 : spanClaim 4 16 1 := chunk_ok 4 16 1 (by decide +kernel)

private theorem all_4 :
    ∀ k, 0 ≤ k → k < 17 → blocks 4 (readState 4 k) = true :=
  range_split span_4_0 (span_4_16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_0 : spanClaim 5 0 16 := chunk_ok 5 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_16 : spanClaim 5 16 16 := chunk_ok 5 16 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_32 : spanClaim 5 32 16 := chunk_ok 5 32 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_48 : spanClaim 5 48 16 := chunk_ok 5 48 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_64 : spanClaim 5 64 16 := chunk_ok 5 64 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_80 : spanClaim 5 80 16 := chunk_ok 5 80 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_96 : spanClaim 5 96 16 := chunk_ok 5 96 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_112 : spanClaim 5 112 16 := chunk_ok 5 112 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_128 : spanClaim 5 128 16 := chunk_ok 5 128 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_144 : spanClaim 5 144 16 := chunk_ok 5 144 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_160 : spanClaim 5 160 16 := chunk_ok 5 160 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_176 : spanClaim 5 176 16 := chunk_ok 5 176 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_192 : spanClaim 5 192 16 := chunk_ok 5 192 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_208 : spanClaim 5 208 16 := chunk_ok 5 208 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_224 : spanClaim 5 224 16 := chunk_ok 5 224 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_240 : spanClaim 5 240 16 := chunk_ok 5 240 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_256 : spanClaim 5 256 16 := chunk_ok 5 256 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_272 : spanClaim 5 272 16 := chunk_ok 5 272 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_288 : spanClaim 5 288 16 := chunk_ok 5 288 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_304 : spanClaim 5 304 16 := chunk_ok 5 304 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_320 : spanClaim 5 320 16 := chunk_ok 5 320 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_336 : spanClaim 5 336 16 := chunk_ok 5 336 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_352 : spanClaim 5 352 16 := chunk_ok 5 352 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_368 : spanClaim 5 368 16 := chunk_ok 5 368 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_384 : spanClaim 5 384 16 := chunk_ok 5 384 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_400 : spanClaim 5 400 16 := chunk_ok 5 400 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_416 : spanClaim 5 416 16 := chunk_ok 5 416 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_432 : spanClaim 5 432 16 := chunk_ok 5 432 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_448 : spanClaim 5 448 16 := chunk_ok 5 448 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_464 : spanClaim 5 464 16 := chunk_ok 5 464 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_480 : spanClaim 5 480 16 := chunk_ok 5 480 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_496 : spanClaim 5 496 16 := chunk_ok 5 496 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_512 : spanClaim 5 512 16 := chunk_ok 5 512 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_528 : spanClaim 5 528 16 := chunk_ok 5 528 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_544 : spanClaim 5 544 16 := chunk_ok 5 544 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_560 : spanClaim 5 560 16 := chunk_ok 5 560 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_576 : spanClaim 5 576 16 := chunk_ok 5 576 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_592 : spanClaim 5 592 16 := chunk_ok 5 592 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_608 : spanClaim 5 608 16 := chunk_ok 5 608 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_624 : spanClaim 5 624 16 := chunk_ok 5 624 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_640 : spanClaim 5 640 16 := chunk_ok 5 640 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_656 : spanClaim 5 656 16 := chunk_ok 5 656 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_672 : spanClaim 5 672 16 := chunk_ok 5 672 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_688 : spanClaim 5 688 16 := chunk_ok 5 688 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_704 : spanClaim 5 704 16 := chunk_ok 5 704 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_720 : spanClaim 5 720 16 := chunk_ok 5 720 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_736 : spanClaim 5 736 16 := chunk_ok 5 736 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_752 : spanClaim 5 752 16 := chunk_ok 5 752 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_768 : spanClaim 5 768 16 := chunk_ok 5 768 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_784 : spanClaim 5 784 16 := chunk_ok 5 784 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_800 : spanClaim 5 800 16 := chunk_ok 5 800 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_816 : spanClaim 5 816 16 := chunk_ok 5 816 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_832 : spanClaim 5 832 16 := chunk_ok 5 832 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_848 : spanClaim 5 848 16 := chunk_ok 5 848 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_864 : spanClaim 5 864 16 := chunk_ok 5 864 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_880 : spanClaim 5 880 16 := chunk_ok 5 880 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_896 : spanClaim 5 896 16 := chunk_ok 5 896 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_912 : spanClaim 5 912 16 := chunk_ok 5 912 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_928 : spanClaim 5 928 16 := chunk_ok 5 928 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_944 : spanClaim 5 944 16 := chunk_ok 5 944 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_960 : spanClaim 5 960 16 := chunk_ok 5 960 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_976 : spanClaim 5 976 16 := chunk_ok 5 976 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_992 : spanClaim 5 992 13 := chunk_ok 5 992 13 (by decide +kernel)

private theorem all_5 :
    ∀ k, 0 ≤ k → k < 1005 → blocks 5 (readState 5 k) = true :=
  range_split span_5_0 (range_split span_5_16 (range_split span_5_32 (range_split span_5_48 (range_split span_5_64 (range_split span_5_80 (range_split span_5_96 (range_split span_5_112 (range_split span_5_128 (range_split span_5_144 (range_split span_5_160 (range_split span_5_176 (range_split span_5_192 (range_split span_5_208 (range_split span_5_224 (range_split span_5_240 (range_split span_5_256 (range_split span_5_272 (range_split span_5_288 (range_split span_5_304 (range_split span_5_320 (range_split span_5_336 (range_split span_5_352 (range_split span_5_368 (range_split span_5_384 (range_split span_5_400 (range_split span_5_416 (range_split span_5_432 (range_split span_5_448 (range_split span_5_464 (range_split span_5_480 (range_split span_5_496 (range_split span_5_512 (range_split span_5_528 (range_split span_5_544 (range_split span_5_560 (range_split span_5_576 (range_split span_5_592 (range_split span_5_608 (range_split span_5_624 (range_split span_5_640 (range_split span_5_656 (range_split span_5_672 (range_split span_5_688 (range_split span_5_704 (range_split span_5_720 (range_split span_5_736 (range_split span_5_752 (range_split span_5_768 (range_split span_5_784 (range_split span_5_800 (range_split span_5_816 (range_split span_5_832 (range_split span_5_848 (range_split span_5_864 (range_split span_5_880 (range_split span_5_896 (range_split span_5_912 (range_split span_5_928 (range_split span_5_944 (range_split span_5_960 (range_split span_5_976 (span_5_992))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_0 : spanClaim 6 0 16 := chunk_ok 6 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_16 : spanClaim 6 16 16 := chunk_ok 6 16 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_32 : spanClaim 6 32 16 := chunk_ok 6 32 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_48 : spanClaim 6 48 16 := chunk_ok 6 48 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_64 : spanClaim 6 64 16 := chunk_ok 6 64 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_80 : spanClaim 6 80 16 := chunk_ok 6 80 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_96 : spanClaim 6 96 16 := chunk_ok 6 96 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_112 : spanClaim 6 112 16 := chunk_ok 6 112 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_128 : spanClaim 6 128 16 := chunk_ok 6 128 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_144 : spanClaim 6 144 16 := chunk_ok 6 144 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_160 : spanClaim 6 160 16 := chunk_ok 6 160 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_176 : spanClaim 6 176 16 := chunk_ok 6 176 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_192 : spanClaim 6 192 16 := chunk_ok 6 192 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_208 : spanClaim 6 208 16 := chunk_ok 6 208 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_224 : spanClaim 6 224 16 := chunk_ok 6 224 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_240 : spanClaim 6 240 16 := chunk_ok 6 240 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_256 : spanClaim 6 256 16 := chunk_ok 6 256 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_272 : spanClaim 6 272 16 := chunk_ok 6 272 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_288 : spanClaim 6 288 16 := chunk_ok 6 288 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_304 : spanClaim 6 304 16 := chunk_ok 6 304 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_320 : spanClaim 6 320 16 := chunk_ok 6 320 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_336 : spanClaim 6 336 16 := chunk_ok 6 336 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_352 : spanClaim 6 352 16 := chunk_ok 6 352 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_368 : spanClaim 6 368 16 := chunk_ok 6 368 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_384 : spanClaim 6 384 16 := chunk_ok 6 384 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_400 : spanClaim 6 400 16 := chunk_ok 6 400 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_416 : spanClaim 6 416 16 := chunk_ok 6 416 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_432 : spanClaim 6 432 16 := chunk_ok 6 432 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_448 : spanClaim 6 448 16 := chunk_ok 6 448 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_464 : spanClaim 6 464 16 := chunk_ok 6 464 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_480 : spanClaim 6 480 16 := chunk_ok 6 480 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_496 : spanClaim 6 496 16 := chunk_ok 6 496 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_512 : spanClaim 6 512 16 := chunk_ok 6 512 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_528 : spanClaim 6 528 16 := chunk_ok 6 528 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_544 : spanClaim 6 544 16 := chunk_ok 6 544 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_560 : spanClaim 6 560 16 := chunk_ok 6 560 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_576 : spanClaim 6 576 16 := chunk_ok 6 576 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_592 : spanClaim 6 592 16 := chunk_ok 6 592 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_608 : spanClaim 6 608 16 := chunk_ok 6 608 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_624 : spanClaim 6 624 16 := chunk_ok 6 624 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_640 : spanClaim 6 640 16 := chunk_ok 6 640 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_656 : spanClaim 6 656 16 := chunk_ok 6 656 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_672 : spanClaim 6 672 16 := chunk_ok 6 672 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_688 : spanClaim 6 688 16 := chunk_ok 6 688 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_704 : spanClaim 6 704 16 := chunk_ok 6 704 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_720 : spanClaim 6 720 16 := chunk_ok 6 720 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_736 : spanClaim 6 736 16 := chunk_ok 6 736 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_752 : spanClaim 6 752 16 := chunk_ok 6 752 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_768 : spanClaim 6 768 16 := chunk_ok 6 768 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_784 : spanClaim 6 784 16 := chunk_ok 6 784 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_800 : spanClaim 6 800 16 := chunk_ok 6 800 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_816 : spanClaim 6 816 16 := chunk_ok 6 816 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_832 : spanClaim 6 832 16 := chunk_ok 6 832 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_848 : spanClaim 6 848 16 := chunk_ok 6 848 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_864 : spanClaim 6 864 16 := chunk_ok 6 864 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_880 : spanClaim 6 880 16 := chunk_ok 6 880 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_896 : spanClaim 6 896 16 := chunk_ok 6 896 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_912 : spanClaim 6 912 16 := chunk_ok 6 912 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_928 : spanClaim 6 928 16 := chunk_ok 6 928 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_944 : spanClaim 6 944 16 := chunk_ok 6 944 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_960 : spanClaim 6 960 16 := chunk_ok 6 960 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_976 : spanClaim 6 976 16 := chunk_ok 6 976 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_992 : spanClaim 6 992 16 := chunk_ok 6 992 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1008 : spanClaim 6 1008 16 := chunk_ok 6 1008 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1024 : spanClaim 6 1024 16 := chunk_ok 6 1024 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1040 : spanClaim 6 1040 16 := chunk_ok 6 1040 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1056 : spanClaim 6 1056 16 := chunk_ok 6 1056 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1072 : spanClaim 6 1072 16 := chunk_ok 6 1072 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1088 : spanClaim 6 1088 16 := chunk_ok 6 1088 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1104 : spanClaim 6 1104 16 := chunk_ok 6 1104 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1120 : spanClaim 6 1120 16 := chunk_ok 6 1120 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1136 : spanClaim 6 1136 16 := chunk_ok 6 1136 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1152 : spanClaim 6 1152 16 := chunk_ok 6 1152 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1168 : spanClaim 6 1168 5 := chunk_ok 6 1168 5 (by decide +kernel)

private theorem all_6 :
    ∀ k, 0 ≤ k → k < 1173 → blocks 6 (readState 6 k) = true :=
  range_split span_6_0 (range_split span_6_16 (range_split span_6_32 (range_split span_6_48 (range_split span_6_64 (range_split span_6_80 (range_split span_6_96 (range_split span_6_112 (range_split span_6_128 (range_split span_6_144 (range_split span_6_160 (range_split span_6_176 (range_split span_6_192 (range_split span_6_208 (range_split span_6_224 (range_split span_6_240 (range_split span_6_256 (range_split span_6_272 (range_split span_6_288 (range_split span_6_304 (range_split span_6_320 (range_split span_6_336 (range_split span_6_352 (range_split span_6_368 (range_split span_6_384 (range_split span_6_400 (range_split span_6_416 (range_split span_6_432 (range_split span_6_448 (range_split span_6_464 (range_split span_6_480 (range_split span_6_496 (range_split span_6_512 (range_split span_6_528 (range_split span_6_544 (range_split span_6_560 (range_split span_6_576 (range_split span_6_592 (range_split span_6_608 (range_split span_6_624 (range_split span_6_640 (range_split span_6_656 (range_split span_6_672 (range_split span_6_688 (range_split span_6_704 (range_split span_6_720 (range_split span_6_736 (range_split span_6_752 (range_split span_6_768 (range_split span_6_784 (range_split span_6_800 (range_split span_6_816 (range_split span_6_832 (range_split span_6_848 (range_split span_6_864 (range_split span_6_880 (range_split span_6_896 (range_split span_6_912 (range_split span_6_928 (range_split span_6_944 (range_split span_6_960 (range_split span_6_976 (range_split span_6_992 (range_split span_6_1008 (range_split span_6_1024 (range_split span_6_1040 (range_split span_6_1056 (range_split span_6_1072 (range_split span_6_1088 (range_split span_6_1104 (range_split span_6_1120 (range_split span_6_1136 (range_split span_6_1152 (span_6_1168)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_0 : spanClaim 7 0 16 := chunk_ok 7 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_16 : spanClaim 7 16 16 := chunk_ok 7 16 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_32 : spanClaim 7 32 16 := chunk_ok 7 32 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_48 : spanClaim 7 48 13 := chunk_ok 7 48 13 (by decide +kernel)

private theorem all_7 :
    ∀ k, 0 ≤ k → k < 61 → blocks 7 (readState 7 k) = true :=
  range_split span_7_0 (range_split span_7_16 (range_split span_7_32 (span_7_48)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_8_0 : spanClaim 8 0 1 := chunk_ok 8 0 1 (by decide +kernel)

private theorem all_8 :
    ∀ k, 0 ≤ k → k < 1 → blocks 8 (readState 8 k) = true :=
  span_8_0

private theorem allStates : ∀ d i, i < count d → blocks d (readState d i) = true := by
  intro d i hi
  have bound : d < 9 := by
    by_contra! large
    have zero : count d = 0 := by
      have sum : d = (d - 9) + 9 := by omega
      rw [sum]
      rfl
    omega
  interval_cases d
  · simp [count] at hi
  · simp [count] at hi
  · simp [count] at hi
  · simp [count] at hi
  · exact all_4 i (Nat.zero_le i) hi
  · exact all_5 i (Nat.zero_le i) hi
  · exact all_6 i (Nat.zero_le i) hi
  · exact all_7 i (Nat.zero_le i) hi
  · exact all_8 i (Nat.zero_le i) hi

end Value71286.Free

namespace Value71286.Free

open Value71286

private def goodStart (s : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ s + 1) && coversP mode fullPairs xs

private theorem validRaw : ((rawRoots.map (· &&& domain)).map (nrmD mode domain)).all
    (fun w => w == 0 || w == domain || decide (w ∈ seedRoots)) = true := by decide +kernel

private theorem good_seeds : ((List.range (cap + 1)).all fun d =>
    seedRoots.sublists.all fun xs => !goodStart d xs || tracked d xs) = true := by decide +kernel

theorem excludes : Lower mode domain (rawRoots.map (· &&& domain)) rawTarget (cap + 1) := by
  intro p bank reach supply
  by_contra! small
  have dom : domain &&& mask256 = domain := by decide
  have dom0 : domain.testBit 0 = true := by decide
  have nc : ¬ IsConst domain rawTarget := by unfold IsConst; decide
  obtain ⟨s, ws, cost, unique, nontrivial, members, run⟩ := normalized_run dom dom0 nc reach supply
  have inside (w : Nat) (hw : w ∈ ws) : w ∈ seedRoots := by
    have code := List.all_eq_true.mp validRaw w (members _ hw)
    have nt := nontrivial _ hw
    simpa [nt.1, nt.2] using code
  obtain ⟨zs, sub, perm⟩ := subset_perm_sublist (by decide : seedRoots.Nodup) unique inside
  rw [show nrmD mode domain rawTarget = goal from by decide] at run
  have run' := Run.perm perm run
  have sz := run_len run'
  have cov := coversP_ok (u := mode) (T := goal) dom fullPairs
    (by simpa only [(by decide : goal &&& domain = goal)] using pairs_valid)
    (show RunD mode domain (goal &&& domain) s zs from by
      simpa only [(by decide : goal &&& domain = goal)] using run')
  have sLt : s < cap + 1 := by omega
  have course := List.all_eq_true.mp good_seeds s (List.mem_range.mpr sLt)
  have checked := List.all_eq_true.mp course zs sub
  have htrack : tracked s zs = true := by simpa [goodStart, sz, cov] using checked
  obtain ⟨i, hi, state⟩ := tracked_index htrack
  exact no_run_table allStates s i hi (state.symm ▸ Run.perm (ordered_perm zs) run')

end Value71286.Free


namespace Value71286.Mono
private def wordBlock : Nat → Nat
  | 0 => 0x1800a8050022010005802801200800300140080030010004000
  | 1 => 0x4102000f807003601800b805802a01480a004e0260120088040
  | 2 => 0x6103001780b0053029014009804b0250124090046022010c084
  | 3 => 0x88042020c10408104001e00e607003701b40d406803301900c4
  | 4 => 0xc806183081800bb05782b81540a8053026c134090047022c114
  | 5 => 0x20310108044000fb07783b81d60ea070037c1b60cf0658328192
  | 6 => 0x23611708b0450227113089042a214108884041c20c1030814408
  | 7 => 0x2881430a145082831410a0450027613689b04ce2641260918486
  | 8 => 0x2ae1560aa85502a71530a8854029e14d8a6852028f1470a2c514
  | 9 => 0x2e81730b805be2de16d8b3c59c2cb1640b0c5842bf15f0ad855e
  | 10 => 0x32618e8c5c62a3141888c4060a3041808c005fe2fe1778bb85d6
  | 11 => 0x3801be8ddc6ea3601af8d746ae3551a40d0867e33d19b8cd4650
  | 12 => 0x3cf1e58f1877e3be1de8ee076e3af1d70e9873e3951c70e2c714
  | 13 => 0x422210104080c40420190088024001ff8fbc7be3dd1ed8f607ae
  | 14 => 0x46723311908c446022991488904462219108880436214109c84c
  | 15 => 0x4e827393989b64cf26592b891648a24292008fc47723b11bc8dc
  | 16 => 0x6673331918c8664231b189cc4c6063021808c004ff27793b89d6
  | 17 => 0x6e83731b2cd946be3579ab8d4c68e3459a28d0868033b99d8cdc
  | 18 => 0x7773bb1dd4ee07673b31d5ce867373931c5ce2a70037f1bbcddc
  | 19 => 0x80840220050007ff3fb9fbcfdc7e63ef9f2cf7e7ae3ca9e00efe
  | 20 => 0x858429a1490a0848421a10908083841820a104c82040c2045020
  | 21 => 0x8cb455224511688a44021f90fa87c43da1e90f287843821a10c0
  | 22 => 0xa7d53e29e54f0a2650228011fe8fe47da3e91f28f8475a3891b6
  | 23 => 0xaef5772b99596aca55faaf955eaae5532a5151ca8b5452a014fc
  | 24 => 0xb795bc2dd56c8b5d5a4acf5658b155802bfd5fcafc57dabe95f0
  | 25 => 0xc106002ffd7fcbfd5fdafe17bebcb5dfaeb972ab805bfadf56f8
  | 26 => 0xc7c63db1e98f2c7863b31b98cec666293129886c426173099828
  | 27 => 0xe8073f39e1ccce2670033fd9fccfb67c33bd9ccccb64031fd8fc
  | 28 => 0xf7f7bf3df5ef0f777b33c55e00eff77f3be1ddcee6765baf9d5c
  | 29 => 0xfa07cfbe55f28f917c83e39f16f8a7c43e15f08f837c13e05f00
  | 30 => 0xfc87e33f0df84fc07dfbef9f7afb87dbbebdf5cfac7d53ea1f4c
  | 31 => 0xfeb7f43f9dfccfe47f13f81fbefdd7edbf61faefcf7e5bf29f92
  | 32 => 0x3ffdffcffd7fe3fedff4ff97fc3fddfecff57f83fbdfdc
  | _ => 0
private def wire (j : Nat) := (wordBlock (j / 16) >>> ((j % 16) * 13)) &&& 8191
private def states : Nat → Nat → Nat
  | 3, 0 => 0x775534308f
  | 4, 0 => 0x741ab420ac149da6c0ac228526fd533b8ac105d06c0ac23c2b74187598e523dd0725603b88f741b01a852031da6a8ac248526e9532b05204dd054cee2b086769aa2b08f149d054ce52b081741875dcee151d154ce62b08f76daa2b08f1499e600ac14813
  | 4, 1 => 0x5c553364ac149d06a979580ac74187598ee201d054d2442052741ab2b08f00dd061d663b882741a72b092151d0550ee2b081741a72b08f151d054cee1a041741ab2b09704dd054ce02b09774153398ac241d054d0f2b04174154394ac201da6a98723c52
  | 4, 2 => 0x74153368ac23dda6a8ac23c54741ab4908f085d06acac1a852741ab2b06a085f27755343c8f769b02c88f149d05510e2b040741ae2b08f085d0550e52b09074153490fa1a9d0558ee2b07a741a75dcac1519e598ee2b080741875e5603b9d069d662b082
  | 4, 3 => 0x74153424ac149d054d0e1000c7415341cac149dd54d284088f741ab398ac23dd054d163b8ac741533b8ac205d06b8e62b08f74153464e62b1d0550ef2b08074153398ac1a9d054d052b05274153430ac23dd06b4ac23c21769a72b08f151d06c0ac22854
  | 4, 4 => 0x741533b8ac17dd054d0e2b452775534bd1d23dda6a9792b05274154398ac23dda61d603b88f74153420ac085d06ed532b0527415349119085d06b4ac228527415338068149da6c0ac1a852741a3598ac23dd054cee19c03741ab2b08f085d054d0a2b052
  | 4, 5 => 0x749563b8ac23dd06f4ac1a85274d563b8ac23d9e54cac25c13745533bcac201d354cee2b0a26e9532b06a149d0550e52b08f75d87598ee23dd054cd92b097741ab3e8ac1a9d0558ee2b082741ad4948f149d06c1662b062741b02b06a151d06c0b223c54
  | 4, 6 => 0x741533b8ad25dd054d254805274156398ac23dd06a9875808f741ad2b062149d054cee2b07b741533bcac205d0691532b08f741ad2b48f149d154cee2b081749533b8ac25dd06b4e62b08f741aa2b08f151da6c0ac23c217416c3b8ac105d0558ee2b48f
  | 4, 7 => 0x741ac2b08f081d0698ac23c52741aa580ac23dd06acac18852741543b868101d06c1662b48f7416c380ac149d061d603b88f74153398ac23dd0550ee2b07a7415349519149d06b4ac1e8527417354cee2b1d054d083e8ac74153420ac149d054cee20066
  | 4, 8 => 0x741563b8ac201d0558ee2b062741ae394ac23dd354cef2b08f769875e4ee149d054d0e2b00374153444ac105d06c1662b07a769a72b092149d1550ee2b0807c9c9598ee23dd06b4ac1a852741543b8ac201bf54ce02b0527416e3b840031d054d253e88f
  | 4, 9 => 0x741ab464ac085d2550ee2b08f76db04bc8f149d061d77580ee7414e3b8ac23dd0558e52b08f75da7598ac23dd05b4ee2b080741a761d6023dd054d0e2b04174553394ac241d0550d92b08f741bd2b05204dd354cee2b090769aa580ac23dd069d662b080
  | 4, 10 => 0x74554394ac23dd054cea2b08f7417c54ce02b1d26c1662b08f741ab2b48f149bf6acac14813741ab4906a149d054ce62b08074153474e02b1d054d243988f741a7580ac23dd05b4ee2b040741a761c8f151d26b4ac23c5274953438ac149d054cee19840
  | 5, 0 => 0x741b0598b82b08f741533b8ac25c19741563bcac23c52741553b8ac22852741533b8ac21452741533b8ac20841741533bcce2b08f769533b8aa23c527415343cac23c2174153480ee2b003741a74f0ac23c5476953464ee2b052741533b8901a05274153438c62b052741533b8ac23c27741503b8ac23c54
  | 5, 1 => 0x7417754cef2b052741aa580ac23c5274153364ac1805274153380ac2845274191598ee2b0827c9e054cee2b0a2741543ccac23c5274153490e523c52741ab3b8ac200527416654ce52b08f74d533b8ac23c0374153380ac20852741533b8ac1f041741533b8ac2400374177550ee2b0527416654cee2b07a
  | 5, 2 => 0x6fd533b8ac14813741533b8ac1a8037417254cee2b0527f1d06c0ac23c54741533b8ac1e041741423b8ac23c5274166524ee2b08f721a754cac23c527415f54d193b8ac7c9d054cee2b093741473b8ac23c52741553b8ac23c21741533bcac1a852741a7598d42b08f7413c3b8ac24854741533bcac22852
  | 5, 3 => 0x7415635cac23c21741543b8ac22852741533b8ac200217418754cee23c41741b03b8aa23c52741a757cac23c0b741533b8ac25c8f741ab491193b852745533b8ac25c8f7696e3b8ac23c52741c66acac1481374153474ee330ac741c9701533b852741533b8ad23c41741543b8ac23c80741533b8cc1a052
  | 5, 4 => 0x741533c8ac24052741553bcac23c527416c3b8ac23c52745543b8ac23c20741533b8e02b097741ad598e52b08f749553b8ac23c5274153490ee208527496654cee2b08f001d054d0e2b041745553b8ac23c5274154394ac23c01741553b8ac1b852741b369d532b08f741a761d7754c527415f54cee2b06a
  | 5, 5 => 0x741ab3b8ac23c4174153490e723c52741533b8ac23c81741604f0ee2b08f74154490ee23c52769533b8ac25c8f74153474ee2b08f741534bd2031052741ab438ac23c52741533b8ac24c5474153438ac18041721663b8ac23c5274153394aa23c527415344ce02b052741543b8ac24040791d054d0f2b052
  | 5, 6 => 0x741ab3e8e52b08f74153438cc2b041741543b8ac1e04074153454ee2b052749533b8ad23c527c9d154cef2b08f741c654ce02b052769b03c8ac23c52741aa54cac23c52769403b8ac248527415339cac2085274153394ac23452741875dcee1480b741543bcac24052741533b8ac20c41741a754cac23c21
  | 5, 7 => 0x74953364ac23c5274179500ee2b052741533bcac25c8f749533b8ac20052741533b0ac200527457754cee2b052741533b8b223c5474153460e02b052741533b8ac1f8527418454cee2b452741a761c8f1480b741ab2b08f1a852741533b8ad23c52741ad4a4ac23c52769593b8ac23c52819dd6c12f23c52
  | 5, 8 => 0x7414d3b8ac23c52741533b8ac20041769b04bcac23c5274153474ee2b013741533b8ac1e44074191574ee23c52745533b8ac20052721ab3b8ac23c5274153364ac23c52741533b8ac20052001d054ce02b097741a72b08f15052741a761d4023c52741533b8ad28452741533b8ac25c80741ab490ee23c52
  | 5, 9 => 0x7415c54cee2b08f741ab464ac14813741ab35cac1a85274153360ac23c2074153438b22b052741533b8ac1804174153465082b052769b02b08f14820769533b8ac20052741533b8ac23c4574153490ee23c41769533c8ac23c54741533b8ac1a821769aa54cac23c52741533c8ac2485474153380ac26452
  | 5, 10 => 0x741543b8ac23c4174153438ac1484874153394ac1e85274153438ac23c41741ab2b08f14821741aa5e5402b0527419e54cac23c21741ab480ac14813741533b8ac2045274187598ee3508f741533c8ac23c21741543c8ac23c527415345cee2b05274153364ac2885274153478e02b05274153398e52b08f
  | 5, 11 => 0x741533b8aa23c547417154ce02b0527418254cee2b080741553b8ac1a852741b02b08f0dc2174187581403b88f7414b3b8ac23c54741533b8ac1b821741543bcac23c40741a75dd532b05274153438ac1a852741533bcac20001741ab3b8ac228527419e3b8ac23c54741543b8ac23c217417954cee2b052
  | 5, 12 => 0x741533e8e52b080741413b8ac23c5274140394ac23c52741a75995f2b08f741ab464e02b052745533b8ac23c54741ac3b8ac23c5274147380ac23c52741403b8ac20052741533b8ac1a84e74153380ac2885274153410ac14813741a7500ac23c52741ab2b06014813741533b8ac23c547415335cac1a852
  | 5, 13 => 0x7415f550ee2b08f741b0558ac23c2174187554ee23c52741875813c3b88f741533b8ad1a85276953394ac23c52741b0598ac22852741533b8ac18821791d054d0e2b052741533ccac23c2174153438c42b052741b76acac23c20741533b8ac1ac52791d05f1533b8ac7697954cee2b052741664f0ee2b082
  | 5, 14 => 0x741533b8ad28852741533e8f22b08f74187598ee23c52741593b8ac23c54741533c8ac23c417417754d243b85274153394ac23c25741b02b08f1502076d91598ee23c5274153444ac1a852741533b89723c66741523b8ac228525c55335cac14813769533b8ac23c547414f39cac23c5274153438ac14819
  | 5, 15 => 0x741543bcac23c21741875e5533b852741533b8ac2000c74553394ac23c52741ab5dcee2b052741543b88f1a0527c9d054cef2b090741a72b0921480b7415343ccc2b05274153464ee2b097741ad3b0ac23c52769533b8b223c52741ab35cac23c21741543b8e52b08f74153394ac23c5474153490fa23c13
  | 5, 16 => 0x745533b8ac23c4e74153490fa3b88f741533e8ee2b080741aa580ee2b08f74153394ac23c527418754cee1a8527417754ce52b052769b03b8ac23c5274153438ac1a821741533b8ac2408174153494d923c52749533b8ac284527418754cee2485274185550ee2b040721533b8ac23c2774953394ac23c52
  | 5, 17 => 0x75dd054d0e2b052741b0598ac23c2174153464d92b0527417c54cee2b08f74153438ac1b852741533b8ac208217c9d054ce52b0907417154cee2b0416fd533b8cc2b05274153380ac1f052741403b8a623c527b1d06c1662b08f74154394ac23c52741533bcac2485276987500ee23c5274953480ee2b052
  | 5, 18 => 0x741533acac23c21745533b8ac24040741ab3b8ac25c8f7413c3c8ac23c54741533b8ac2880374155464ee2b052741533c8ac22852741563b8ac23c21741ab3e8ac23c13741bc54cac23c52741533a4ac23c52741523b8ac1a852741b02b08f14838741b02c88f1480b741b1550ac23c20741c96acee23c52
  | 5, 19 => 0x74153464f22b05274153418ac148137a9d054d0e2b052741533c8ac25c8f74153394ac23c5874140438ac23c52741b36acee2b08f74187504ee23c52741ab380ac23c52741533bcac1a821741533b8c62b097761d054cee2b09074153484e02b05276db03b8ac23c5274155438ac23c5274153364ac1e052
  | 5, 20 => 0x7415343cac24052741553b8ac24052741b0598ac23c23741553b8ac20852741a72b08f1500b74153380ac23c54741533b8ac20054781d054d0e2b052741533e0ee2b08f749533b8ac23c0174153398ac23c21741533b8ad20852001d054d082b05274153394ac25c8f741ab61cee23c52741b0598ac23c02
  | 5, 21 => 0x7416c3b8ac1a852741403e8ee2b08f741b054cac188527699f3b8ac23c527415349119148137c9d0558ee2b08f6fd534bcac23c52741543b8ac24020741533e8ee2b082741c054d2f2b0527417c54cee330ac74153380ac24852701bf54cee2b0527418754cee20052745533bcac23c207418054cee2b041
  | 5, 22 => 0x7415f54cee2b092741533b8ac1e801001d054ce62b08f749533b8ac23c41741a154cac23c5274153474e52b08f769ab3b8ac23c52741a7548ac23c52745533b8ac23c417b5d0558ee2b08f741ad394ac23c5274153380ac19c5274153490ee23c54741ab3c8ac23c52741403bcac23c52741533b8ac25c82
  | 5, 23 => 0x741533ccac23c54741533b8ac20480741ab2b08f080017416c3b8c62b052741403b88f184527c9d054cef2b080741b354cee2b08f74153380ac20052741ab3b8ac23c547c9d061d663b88f741403b8ac23c41741533b8ac230417418754d193b852741533c0ac1a852741b0598ee2b0807416652ce52b08f
  | 5, 24 => 0x74153438ac24852749533b8ac23c52775d061d603b88f7415435cac23c206e9533b8ac23c52745ab3b8ac23c527c9dd645663b88f769533c8ac23c52741533b8b219c52741b1558ac23c21769533b8ac23c4174177500ee2b052741a75dd5f54cac741ab3b8ac23c217418754cee23c5474153438ac14840
  | 5, 25 => 0x7418757d533b88f741533b8ad1885274d533b8ac23c52741b03b8ac24854741533bce62b08f741b0550ac23c2074153380ac18452679532b07814813741a754cac1a852741a754cac23c54741b02b08a1480b7416654cee1a040741534488f1a0527418554cee2b04161d5348cee23c5274153490ee20052
  | 5, 26 => 0x7415336cac23c2174153438ac20052741534a1022b08f74153490ee248527417754cee2b0547416654ce72b08f741ad394ac20052741ad3e8e52b08f7415339cac23c527414f3b8ac20052741533b8ac1a841749533b8ac1a852745533b8ac23c52745533b8ac1a852741533b8ac1a852741a72b08f1482c
  | 5, 27 => 0x741543b8ac23c27775d06ad2f23c5274153438ac23c52775d054d2f3e88f74153464e02b0527417754d0e2b052741533b0aa23c5274553438ac23c52741ab4bcac23c21741ab2b08f14820741533b8ac25c027415344cee2b041745533bcac240527417a54cee2b052741533bcac2405274153464ee2b021
  | 5, 28 => 0x74153394ac23c3b741534bd192b02174179581403b8ac741563b8ac1a85274153440ac1481374153398d72b08f74153398ac23c01741543bcac23c20741533b8ac19052741b0598ee2b082741473b8ac2485274153370ac23c52741b04bcac23c54741b0598ac23c4d741533e8e52b08f769533b8ac1a852
  | 5, 29 => 0x741533b8b22b097741533b8ac20401769533e8ee2b08f741533b8ac23c0a741533bcac23c2174153380ad23c527c9dd54cef2b08f74153384ac23c52741b154cac23c2174155380ac23c5274153380ac23c217415343cac14840745533bcac23c21741533b86a1480c7c9d0550ee2b08074153380ac23052
  | 5, 30 => 0x74187500ee23c52741533b8c42b097741534bd1d2b08f775d054d2f46452741b054cac23c217418754cee24052741523c8ac23c52741c954cee23c52741533b8ac26441741a7550ac23c52745533b8ac248527f1da6c0ac23c52741543b8ac23c26741533e8ef2b08f741533b8ac24852741533b8cc2b081
  | 5, 31 => 0x745533b8ac28840741533b8ac25c6a741553b8ad23c5274153380ac1e05274153394ac24852769533b8ac20852741534388f1480c7415336cac1a85274153420d72b052741ad2b08f1482074153444ac24852741553b8ac248527415f500ee2b08f741533b8ac24854741c069d532b052741543b8ac24c52
  | 5, 32 => 0x769533b8ac248547418754cee23c2174553464ee2b052741533ccac24c527418454ce02b05274153420ac1a852741aa598ac23c52741553b8ac1885274153464ee2b052741533e8ee2b08f741a754cac23c41741534bd193e8ac741533b8ad20052741533bcac2005274153394ac1a85274153464e52b052
  | 5, 33 => 0x741533e8e72b08f769523b8ac23c52741533b8ac23c21741ab3b8ac23c52741534bd243e88f7418754cee2085276d533b8aa23c527498454cee2b05274153490ee1a852769b03b8ac24852745533b8ac208527416c3b8cc2b052741a758cac23c527415f54d243b88f741543b8ac20052741ad2b08f14813
  | 5, 34 => 0x741a7554ac23c52741c054cee2b052741533b8ac28441741533b86710001741543b8ac288406fd533b8ac14819741533b8ac2548f74153464ee2b041741533bcac23c27741534bcfa2b08f741b754ce52b08f741b354d2f2b08f74153438fa2b08f741533b8ac24821741a754cac248527418754d0e23c52
  | 5, 35 => 0x741b054cad23c52741534910e23c52769553b8ac23c5274153474ee2b040741ab3b8ac2405274153480d92b052741533b8ac18003741533b88f1a052741543b8ac23c54741534a8fa2b08f7417c54cee2b08074153438ac1000174153380ac1a8527c99e598ee2b08f74187550ee23c5274153468ee2b052
  | 5, 36 => 0x741aa581532b08f7416654d0e2b040741c06cd533b8ac7418757cee23c0b7418454cd92b052741a754cac20852741b0598ac1a852679803b8ac23c5274153464fa3b8ac77553474ee2b08f741533b88f1a054741533bcac24021725c854cee23c52741403b8ac24052741b03c8ac23c54741533b8ac24841
  | 5, 37 => 0x741534750e2b08f74153499202b052741553b8ac23c52741533c8ac20852741533b8ac1e85276953438ac23c5274153438ac18852741875995f3b88f749533b8ac1e852741533b8ac18441741533bcac23c54741523b8ac23c4e7418454cee2b00374140380ac23c527417754ce02b05274153380ac25c52
  | 5, 38 => 0x741533b8ad1805274153398ac23c52741a754cac2405277553394ac2005274153480e02b052741453b8ac23c54741c654cee2b041001d069cac23c5474153394ac25c80741875e5403b85274153464fa394ac7c9d054cee23c6874187580ee23c527c9d054cf32b08f74153438ac2405274153444ac23c52
  | 5, 39 => 0x741c96cd533b88f769473b8ac23c527415f54cee2b0807c9d054cee2b090741543b8aa23c5274153464ef2b0527418758cee23c527418754cf223c527415335cac23c03741b02b08f1482a741533b8ac1b827741ab464ac14820741553b8ac2345274153484ee2b041741533b8ac23c4174153438ac14849
  | 5, 40 => 0x741533b8ac25c13741533b8ac17041741ab54cac23c21741ab610ac1481374553394ac23c017419f3b8ac23c527416d3b8ac23c52769b02b08f14813741543b8ac1a852741c9500ee23c52761d054cee2b0a274187580ee2b08f741533b8ac19c41775d0645603b88f741ab4bcac23c52741a72b08f1480b
  | 5, 41 => 0x74153394ad23c52741ab2b0a2148137418751cee23c52741533b8ac25c8d74153380ac240527c9d0550ee2b0907c9d154cee2b0906fd7754cee2b052741533bcac208527696054cee2b08f741a761d5323c527c9d054ce02b0a2741553b8ac23c5474153394ac20052741534bd082b0527415339cac20052
  | 5, 42 => 0x741a72b08f1481c7416053cee2b08f709bf54cee2b08f7415f54cee2b08f7415335cac23c21749533b8ac23c21741ad3e8ee2b08f741403b8ac1a852741a754cac2285274153394ac23c41741533b8ac2005d819c954cee23c52769a72b08f1480b75d664f0ee2b08f7455f54cee2b08f721533b8ac1a852
  | 5, 43 => 0x76d403b8ac23c52741533b8ac25c48741be54cac1481372153490ee23c527695f54cee2b08f741664f0ee2b0807418054ce02b052741a757d532b08f741534bd202b0417416054cee2b08f741533f0ee2b08f741ad3b8ac200527415342cac23c5274153448ac23c52741ab4bd192b052745533b8ac23c21
  | 5, 44 => 0x769533b8ac23c21741b76b4e52b08f7755348cee23c217418753cee23c5261d5344cee23c527417454cee2b052741533bcac23c4e001d0550e52b08f741533bcac2404174153438ac1481374153370ac20852741b0600ac148137416c3b8ac1481374153438ac14802769403b8ac23c52741ab3bcac23c52
  | 5, 45 => 0x741533b8aa200527c9d069d662b08f7c9dd54cee23c617418254cee2b0407415f53cee2b08f74153474ee2b080741553e8ee2b08f811da6c0ac23c527694f3b8ac23c5274153438ac23c2175d403b8ac23c52741a7600ac23c527414f394ac23c52769aa2b08f1480b7c9c954cee23c527693c3b8ac23c54
  | 5, 46 => 0x741c9598ee23c52745533e8ee2b08f741ad3b8ac23c5274140490ee23c52741ab4bcac1a8527693c3c8ac23c52741563b8b82b08f74179581533b8ac74154438ac23c527417c5dd533b8ac7414039cac23c52741403b8ac20852741403b8ac23c5274153490f223c526fd53464ee2b052745403b8ac23c52
  | 5, 47 => 0x74153438ac22852749533b8ac288527416654cd92b08f74153380ac1805274187598ee23c2074153491193e8ee74153438ac14841741b054cac1a852741ab2b08f14802741b02b08f0840b7418754ce023c52741543b8ac20001741ab464ee2b052741aa2b08f1480b7417754cee2b052501233b8ac23c52
  | 5, 48 => 0x741533b8ac24c527415335cad23c52741a754d2423c527417751cee2b05274153464ee2b054741533b8ac23c70741ab54cac1a852791d054d082b052741533b8ad23c03749533b8ac180527415f54ce52b08f7414f3b8ac23c5274153490d71a852741533c8ac20052741ab598ac23c20741563b8ac1a821
  | 5, 49 => 0x741a75dd662b052741534bce62b08f741523b8ac23c217418754cef23c52741403b8ac23c217c9dd54d2f4088f741403c8ac23c52745533b8ac200017415f54cee2b08274191580ee2b08f769d06a8ac23c52741533b8ac20001741aa61d5323c52741aa61d4023c5274154480ee2b0407697754cee2b052
  | 5, 50 => 0x741534bd192b05276d533b8ac24c52741533b8ac17852741ab490fa3b88f741be54cac1a852741b0580ee2b08f775d054cee1a821741534bcfa2b06a741875dd533b852741533b8ac25c81741ab4bcfa2b08f74153394ac23c21741ab69cac23c52741533b8ac25c90741543b8ac23c4d791d054ce02b097
  | 5, 51 => 0x1d06a9602b08f741a854cac23c52745543b8ac23c4076960500ee2b08f741b054cac1a82174187600ee23c52741543b8ac23c40741ad364ac23c52775d054d0f23c52769403c8ac23c52741533b8ac22c52741533e8ee2b09074153434ac23c52741543b8ac18040741563b8ac23c02741533b8931a052
  | 5, 52 => 0x7415f54cee2b08a741533e8e02b08f74153494ee23c527416654cee2b062741b054cac1e85274153528ee2b08f6fda754cac23c5274153394ac24001819d06c0ac22852741533b8ac25c41741533b8ac1e821741403b8ac22852741533b8ac2284174153380ac23c03741553b8ac23c27741533c0ac22852
  | 5, 53 => 0x741533b8ac2345274153380ac1b452819dd6a8ac23c52741403b8b223c526e953438ac23c527c9d0550e52b08f769aa3b8ac23c52741533c8ac1a852741533b8ac1b441741543b8ac25c8f7417754cee2b04174153380ac25c8f741bd438ac23c52741533b8cc2b097001d06acac23c21769403b8ac23c54
  | 5, 54 => 0x741875dd5f54cee741573b8ac23c5474153464fa380ac74153394ac240527415343cac25c8f741b354ce52b08f7c9d054d0f2b08f7c9d054cee2b08174153420ee2b05274153380ac22852741ab4bd2423c527416654cee2b080741533b8ac228217b1d06b4ac23c527416654cee2b082741543b8ac23c02
  | 5, 55 => 0x74187548ee23c52741533b8ac204787418754cee22852501133b8ac23c527419e598ac23c207414f3b8ac20852741543e8ee2b08f741bd3b8ac23c5276953490ee23c5275d7154cee2b052741ab3b8ac2485274153394ac200017417c54cee2b04074155394ac23c52741563b8ac23c03741533b8ac23c52
  | 5, 56 => 0x741ab2e0ac23c527416b54cee2b052721533b8ac1b85276d534bcee23c5274191598ee2b080741a754cfa2b08f741a75dcac1480b741553b8ac200527418754cee25c8f741533b8ad1e0527416e3b8ac23c5474153394ac20852741563b8d42b08f6fd533b8ac23c5276979500ee2b052741533ccac23c52
  | 5, 57 => 0x741533b8ad23c2176d533ccac23c5274153380ac23c52741b054cac25c13741a761d6623c5274953380ac23c52741533b8ac20441745533c8ac23c5274153444ac14813741a7598ac23c52741534a4fa2b08f76d533b8ac23c52741533c8ac23c52741533b8e62b08f741b02b06a1480b769533b8ac23c52
  | 5, 58 => 0x775534bd1323c52721533b8ac23c21741533b8ac1a8277417854cee2b052819c96c0ee23c5274177554ee2b052769573b8ac23c52741563b8ac23c4074153444ac14840741533b8ac2003b741533b8ce2b090741a72b08f14837741533e8ec2b08f74553380ac23c527418754cfa3b88f74153364ac20052
  | 5, 59 => 0x7416c438ac23c52775534a0ee23c52791d054d1d3b8ac741553b8ac25c8f741543b8ac20852001da6a8ac23c527f1d06b4ac23c527218754cee23c52741533e8d92b08f76953380ac23c5275dd0550ee2b08f741b02b06a148377415343cac148137415f54ce02b08f741a73b8ac23c54741a72b08f1480c
  | 5, 60 => 0x741c06acee2b052741553c8ac23c5274153364ac23c417416652cee2b0807415349d202b05274155490ee23c52741543b8ac23c5174153438ac25c8f7419861d663b88f7415335cac188527417754cfa3b8ac741ab2b08f14832741534bd24464527415454cee2b080741533b88f19852741a754cac25c8f
  | 5, 61 => 0x741ab2b08f14830741a7598ac23c207416e54cee2b041745543b8ac23c527c9dd550ee2b08f74154380ac23c527416c3b8ac20052741543b8ac23c52769533b8a623c5274153480ee2b452741533bcac23c03741533b8ac20c5274153364ac23c01741533b8ac1e003741533b8ac24452001d061d603b88f
  | 5, 62 => 0x791d05b0ee2b052741874f0ee23c54741553b0ac23c527414f3b8ac23c547419e54cac1a852791d054cee1a0527c9d1550ee2b08f741a354cac23c5274153444cc2b0526fdab3b8ac23c52741774f0ee2b054741533b86814848741534911938052741a761d5f54c8f741ab57cee2b08f741533b8ac17440
  | 5, 63 => 0x7415f54cef2b08f741533e8e62b08f741ab2b078148137413c3b8ac23c54741533b8ac1a85476d543b8ac23c52741533c0ac23c21741c054ce02b05274153480ee2b041741463b8ac23c52741533b8921a052741ab3b8ac1a85274187598ee23c4074154464ee2b0527415f54cee2b09074153438e02b052
  | 5, 64 => 0x7418757d403b88f769533b8ac22852741ab464fa3b8ac001d06acac1a852741b054cac23c037415343cac23c5274153490ee22852741403b8ac23c4e741533b8ac23c4e741875dd663b852741b03b8ac23c54741533b8ac23c03741533b8ac25c49741533b8601000c741533b8ac1bc52741563bcac23c21
  | 5, 65 => 0x7415343cac1a8527418554ce02b052741aa581402b08f741533acac1a852741ab2b08f148136fd533b8ac14840741533e8ee2b092741c254cee2b08f741563b8ac23c20741ad2b08f1480274153420e02b052741a7594ac23c5274153438ac20852741533bcac23c41001d0550ee2b080819d06c0ac1a852
  | 5, 66 => 0x741543b8ac23c20749b054cac23c52819a03b8ac23c52745533b8ac22852791bf54cee2b05274153490d723c217416e3b88f1480c7416c3b8ac14840769b03b8ac23c5474153490ee25c8f769a754cac23c52741ab2b08f1482374153394ac22852741403b8ac25c8f741ab3b8ac20852741b02b08f15013
  | 5, 67 => 0x7417654cee2b05274153380ac23c417416654cee2b48f74153439082b052745543bcac23c52741c154cee2b052741533b8ac25c8a741533b8ac2405474153420ac23c52741543b8ac24852741543bcac23c527c9dd54cee2b090741533b8ac20025741543b8ac24041741533b8ac22852679533b8ac25c8f
  | 5, 68 => 0x741533b8ac24c41741533b8ac22452741553b8ac23c41741aa500ac23c5274153438cc2b052741875dd403b852741533b8ac240416fdb054cac14813745533b8ac24041745a754cac23c52741533b8ac23c2b741a754cac23c52745533b8ac24020679533b8ac20052741533b8ac20852741533b8ac20854
  | 5, 69 => 0x745543b8ac2405274153394ac23c01741ab4a8ac23c52741534912014813741533e8d72b06a741533b8ac1b852819d06c0ac23c217a9d054cee2b09774153438ee2b04177553394a623c5274153475193b8ac74153491193b852749533b8ac2285274153490ee2405274187581533b88f75da754cac23c52
  | 5, 70 => 0x741ab2c8ac23c52769533b8ac2485274184550ee2b040741563b8ac23c52741533b8ac22854741533b8aa23452819d06a8ac23c52745533b8ac24052741533b8ac24052781d054cee2b0977415f54d0e2b08f74153490e023c52741a754cac200527417754cee2b021741543b8ac240527c9d054ce62b08f
  | 5, 71 => 0x7415335cac25c13791d054d112b052741553b8ac1e852741533b86814840775d06a9602b08f741533c8ac24852741ad394ac23c017416c3b8ac25c8f741ab3b0ac23c52791d054cee2b0977415337cac23c52741b054cac23c4e74153394ac23c0c741534a9192b052741b04bc8f1480c721533b8ac23c52
  | 5, 72 => 0x741b02b08f0800c741533b8ac21c52769aa500ac23c5274140464ee2b05274160500ee2b08f741533b8ac28841741ab4908f148207415f554ee2b08f741ab394ac23c52769533b8ac24052741b0598ac23c20741b0598e52b08f74153490ef23c527417951cee2b052741543b8ce2b08f741534650e2b052
  | 5, 73 => 0x775da6a8ac23c5274153460ee2b0527415335cac1a82176d533b8ac23c547417757d533b8ac741aa548ac23c52741b054cac22852741a754d192b0527698754cee23c52769533c8ac2485274153490fa3948f741533b8ac2283d74153438ac23c54001d054cee2b081741403b8ac2485274187594ee23c52
  | 5, 74 => 0x7415f54cf22b08f741664f0e52b08f7b1d0550ee2b08f74153464d72b021741533b0ac234527415349d192b0527418754ce523c52741533b8c12b0a2749533b8ac1e052741533b86814813741533b8ac2688f741533b8ac20058741ab3e8ac23c20769533b88f184527415338cac23c527c9d0550ef2b08f
  | 5, 75 => 0x75dd054cee2b0977c9d0550ee2b08f741533e8ee2b06a74153380ac170527458754cee23c52741523b8ac23c527418754cee23c52741ad4bcac23c52741aa5e5532b052769543b8ac23c527416654ce52b08074153394ac18852741533bcac23c52745533bcac23c527c9d054cef2b08f7415454ce52b08f
  | 5, 76 => 0x741533b0ac23c527415346cee2b0527418454cee2b04174153491191482074153420ac18052741403b8ac23c5474553490ee23c52741533b8ac28040741533c8ac23c54741533b8ac2284e741533b8ac25c9275d8754cee23c5274153490ee23c2174153490ee23c527b5d054cef2b08f741533b8ac25c40
  | 5, 77 => 0x745533b8aa23c527416d3b8ac25c8f74153380ac25c78741533b8ac240217414c3b8ac23c527416e54ce02b052745533bcac23c40741533b8aa23c52769533bcac23c52741533b8ac2085874153410ac1a85274191598e52b08f741ab4908f148137417754cee2b0977417754cf22b0527416e598ee2b040
  | 5, 78 => 0x741a7598ac23c40741563b8ac23c277417c54cee2b0137693c3b8ac24852741473b8ac23c41741a5598ee2b08f741533b8ac18852741533e8ee2b08a76d9154cee23c52741c969d5323c5274153490fa23c20741533b8ac23c3d741ab3e8ee2b08f74153478ee2b041741533b8ac25c7a
  | 6, 0 => 0x741cb69d532b08f149d060d533b8ac23c52769d06c0ee2b08f149d061153394ac23c527415f54cee2b08f1e1f6741533b8ac23c54741ab4f0ee2b08f149d054d2f408ac1a852775d054cee2b080148007416054cee2b08f741533b8ac2005204dd7741533b8ac20052819dd645533b88f149f2741664f0ee2b08f7418554cee2b05204dd0615533b8ac23c52
  | 6, 1 => 0x741533b8ac23c5210dd054d2f438ac23c52741533b8ed2b08f149d054d243e8ee23c52741533b8cc2b092149d06c1533b8ac22852001d054cee2b06e149d0719533b8ac23c52741533b8a223c68149e4741533b8ac17052741b0598ac23c520c1da54cee2b0921480b7c9d054cef3b8ac23c00741a72b08f1480b741533b8ac24852011d054d1e3b8ac14813
  | 6, 2 => 0x741533b8ac23c52049d054cee380ac1e052741533b8ac23c5205dd06e1533b8ac23c5274153408ee338ac23dd06c1533b8ac200527c9dd54d023b8ac23dfc741533b8ac23c41741533b8ac2488f149f27417754cee2b052741533b8ac23c520bdd054cee380ac1805274153490ee23c52055d054cee320ac23c52741ab490ee35c8f149e4741533b8ac25c8f
  | 6, 3 => 0x7f1d054cef2b08f149d054cee2b0781484174153480ef2b08f149dd7417954cee2b052001d054cee2b093149d069d8754cee23c5274153438ac23c5204dd054cf22b08f1482e741534bd202b08f149d054d043b8ac23c527418754cee2888f149d054cee2b09720052741533b8ac24852005d054cee2b07814819769d054cf22b08f149d06c1664bcac23c52
  | 6, 4 => 0x741c654cee2b052065d061d534f0ee23c52741534bcee30c8f149d054cee2b0821483a741ab54cac23c5204c0074153394ac23c52819dd6c0ee2b08f14a06741b04bcac23c52741b03b8ac23c52071d054d203b8cc2b052001d054cf22b092149d054cee2b06a148247416754cee2b08f149d054cfa3b8d42b08f819d054cef2b08f149d054ce52b0a223c52
  | 6, 5 => 0x741a757d533b8ac23dda54cee2b08f14801001d054cee2a88f149d054cee340ac23c52741593b8ac23c5202dd054d34490ee23c527a9d054cee2b08f105d054cee2d4ac23c52741533b8ac23c520b5f27759154cee23c527415352ce52b08f149d054d3b3b8ac23c2174153394ac23c52011d054cee2b0a620052741533b8ac18052101f2741533bcac23c01
  | 6, 6 => 0x7415f54cee2b08f081e4741533b8ac20052741533b8b22b06a149d054cee2b0a2148417f1d054cf22b08f149d054d243b88f14820741533e8ee2b08f081d06c1552b08f148207417f54cee2b08f149d0554ee2b08f1480b741544f0ee2b08f149dd7419154cee23c52819d054cf22b08f149d05dd533b8ac18052001d054cee2b097101d054cee2b08f14839
  | 6, 7 => 0x74192554ee2b08f149d05dd534bcee2b052741ab3b8ac23c520e9d054cee2b08f14801769533b8ac2488f149d057d533b8cc2b08f721534bcee2b08f149e4741534bd202b052001d061d403b88f149dd54d133b8ac23c52741cc54cee2b08f149e4741533b8ac23c417418454cee2b040005d054d1d44cee2b08f741b03b8ac2485202df2741533b8ac23c41
  | 6, 8 => 0x741533b8ac22852041d054cee2b08f14834741533b8d72b08a149dd741ab3b8ac23c527c9d054cee2b08f085d054cee2b08f22852741533b8ac23c59149d054cee2b0921480d7e1d054cee2b080149f2741533bcac23c52811d054cf22b08f149f2741533b8ac200527415348cee2b08f085da54cee2b0a523c527c9d06c1663b8ac23dd054cf22b08f14801
  | 6, 9 => 0x741543b8cc2b08f149d054cee2b06014848001d069d8754c8f149d054d133b8ac23c52741533c8ac23c54149dd75d533b8ac23c52769533b8ac23c78149d054cee2b0901000174153490ee23c5204dd054cee2b09014824741533b8ac20852091d054cee2b08f08401741534f0ee2b08f085dd741533b8ac23c41741a954cee2b08f149d054cd72b08f14821
  | 6, 10 => 0x74153464d72b05204e09741533b8ac20052819d054cee2b08f085d054cee2b08f084047417754cee2b0a5149d054d203b8ac23c21791d054d213b8ac149d054cee350ac23c58741564bcee2b08f149d054cee2b08f1482e819d054cee2b080149fd741533bcac23c52745533b8ac2948f149ed741533b8ac23c21741533b8ac2948f1480074153380ac18052
  | 6, 11 => 0x7418454cee2b052009bf611533b8ac23c52741533b8ac24052005d069d532b08f14840741543b8ac23c5202dd06c15f54cee2b08f7c9dd54ce52b08f149d054cee310ac1e052001d054ce72b08f149d069d53408ac23c52741533e8ee2b08f1e1d054ce52b08f14802815d054cee2b08f085d054cee2d0ac23c52745533b8ac23c520b9d054d24464ee2b052
  | 6, 12 => 0x741533b8ac25c8f175d0701b054cee2b0527c9d054ce52b080149d154cef2b08f14801775d054cfa3b8ac23c007416654cee2b082745533b8ac23c520edd06c153478ac23c52741533b8a623c5202dd054ce52b08f1e052001d06acee2b08f149d054cef2b08f10001741533b8ac2405204dd054cee394ac23c01741b054cee2b092149d054d193b8ac18052
  | 6, 13 => 0x741533b8ac2888f151d06acee2b08f18052741533c8cc2b08f149d054cee2b0671484074191550ee2b08f149d054cee2b08f1483b761d054cee2b08f105d0611533b8ac208527418a54cee2b08f149d054d3c3b8ac1a852741533b8ac23c52105d054cee2b09823c52741533b8ac23c54031fc741533b8ac23c21741533b8ac23c4d005d054d213e8ee2b08f
  | 6, 14 => 0x741533c4ee2b08f149d05c1533b8ac1a85274153438ac23c52091d254cee2b08f14802741554f0ee2b08f149d05dd53514ee2b05274153380ac23c52009d054cee2b0a722852741533b8ac25c8f181d06c1532e0ac23c5274153464f53b8ac149fc741533e8ee2b08f741533b8b22b060149d054cee2b0a210001745533b8ac23c78149d054cfa3b8ac23c15
  | 6, 15 => 0x7755348cee2b08f149d054cee2b08f148237416654cee2b08f209d061153464ee2b052741533b8ac23c37085e4741ab3b8ac23c52775d054cee2b08f085d054cee2b078148407c9d054d193b8ac149d054d193b8ac1e052791d054cfa3b8ac23dd057d533b8ac23c2e769533c8ee2b08f149d054cee2b08f170527417754cee2b078149d054d0e410ac23c52
  | 6, 16 => 0x741533b8ac23c540e9d0599533b8ac2285274153464e035cac149d054cfa3b8ac23c40741533b8ac23c52099d054cee388ac23c527415343cee2b08f149d054d3b3b8ac1a852741a754cac23c5204dd054cee2b0921483a001d054ce02b078149d054cf22b08f148207418454ce02b08f149d06acee2b08f14820001d06acac23c5204dd06c1663b8ac23c40
  | 6, 17 => 0x74153490ee23c52011d054cee2b080148047418454cee2b05204ddd741543b8ac23c5274153438ee330ac149d054cfd3b8ac23c52775d06a9402b08f149da54cee2b08f1500b74153438ac23c520e9d054cee2b08f18452741534c0ee2b08f149d054cef330ac23c52741533b8ac23c54055d054cd72b0a2148137415335cac23c20005d06c1533b8ac23c41
  | 6, 18 => 0x741533b8ac23c5201dd054cee2b08f148307f1d06c0ac23c5202dd054d033b8ac23c52741534f0ee2b092149d0550ee2b08f18052001d054d243b88f149d054cee330ac288527f1d054d193b8ac149f2741b954cee2b08f825d054cec2b08f149d06acee2b08f14813775d0548ee2b08f14a06741533b0ac23c527416654cee2b08d14a06741533e8ee2b08f
  | 6, 19 => 0x741533b8ac2a08f149d054d193b8d42b052741534dcee2b08f149d054cee2b0a2208527a9d051cee2b08f149f27415454cee2b08f741533b8ac23c5402dd054d3c3b8ac25c8f7415b54cee2b08f149d054cf22b0a223c52741533b8ac2948f085d06c1533b8ac1a852741b054d0e2b08f149f2741ab3b8ac23c527418454cee2b080149d054d2435c8f14820
  | 6, 20 => 0x741533c8ac23c5402dd054cee2b08f09801741533b8cf2b08f149d054d2f3b8ac22852741533b8ac23c63149d054cfa3b8cc2b08f7c9d054cfa3b8ac23dd1741543b8ac23c52791d054cee2b08f085d06d55f54cee2b08f819d05b8ee2b08f149e474153464e02b052775d054cee23c61149d054cee2b0901482e741b154cef2b08f149d054d193b8ac1480b
  | 6, 21 => 0x7c9dd599533b8ac23dd05512f3b8ac23c527418754cee23c520920674153464ee2b052741533b8e02b0a2149d04f0ee2b08f1481c791d051cee2b08f149d064d533b8ac23c527415344cee330ac14a06741ab3b8ac23c527415344cee2b052101d0719534bcac23c527416154cee2b08f149d054cee2b08f2345274153394ac23c520b9d054cee330ac19c52
  | 6, 22 => 0x74153478ee2b09723dd06c0ee2b08f1482c741534bd1e2b08f149dd741473b8ac23c527418454cee2b052125d06acd72b08f148207419a54cee2b08f149d054cee2b0a023c52741533b8ac23c8e149d0611533b8b22b052741533b8ac23c52019d054cf23b8ac248527c9d054cee2b08f0edd0599533b8ac25c8f7418454d112b08f149d0599533b8ac18040
  | 6, 23 => 0x741c654cee330ac149d0645533e8ee2b08f741533b8d72b08f084007c9d0550ee2b08f741874f0ee23c5202dd054cee2b09b23c527418454cee2b092149d054cf63b8ac23c52741ab3b8d72b08f149da54d203b8ac23c52741533b8ac25c8f171d059953490ee23c52001d05e5533b8ac14800741533b8ac24854741533b8cc2b097149fc741ab3b8ac23c52
  | 6, 24 => 0x741cd6acee2b08f149ea741533b8ac23c527a5d054cee2b08f149e4741543b8ac23c52741533b8ac22860149d0639533b8ac23c52001d054d193e8ee2b1d054cf93b8ac23c527415353cee2b08f149d054cee2b0971e040741533c8ac23c60149f2741533b0ac23c52741ab54cfa3b8ac23dd054cfa35cac23c207415335cac1805204c00741533b8ac1e041
  | 6, 25 => 0x741533b8ac20852011d054cf33b8ac23c52741533b8ac20052055d0645533b8ac1b85274153464ee2b052011d054cd72b08f1483074153408ef2b08f149d054d0e2b08f1480174553480ee2b08f149d061d53480ee23c5274153480ee2b08f149d054cee2b08f16852001d059953394ac23dd054cee2b08a148207418454d0e2b08f149d054ce5330ac23c52
  | 6, 26 => 0x741b954d2f2b08f149ea74153480ee2b052745533b8ac23c52005e4741533b8ac23c5278dd054cee2b08f149d05fd7754cee2b052741ab3b8ac23c52011d06c1662b08f14813799d054cee2b08f149e1741533b8ac23c52789d054cee2b08f149d0554ee2b08f14813741533b8e72b08f149d054cf03b8ac23c527f1d054cee2b090149d054cee330ac1e052
  | 6, 27 => 0x775da500ee2b08f149da54cee2b08f14804781d054cee2b08f149d054cee2b08f1484b741534f1243b88f149e474153380ac28852791d054d193b8ac149d0609533b8ac25c8f741ab3b8d42b08f149d06115335cac14813741c654cee2b05204dd054ce52b0a523c527419154cee2b08f09ddf741533b8ac23c52741533b8ac2408f105e5741533b8ac23c52
  | 6, 28 => 0x745b054cee2b08f14a067f1d06c0ac23c527415343cac2888f149d154cee2b090148017416654cee2b09923dd054d0f2b08f18452001d057d533b8ac23c00741533b8ac2404174553408ee2b08f149d06c1533b8ac2405276953500ee2b08f149f2741543b8ac23c52741533b8ac23c54081d054d023b8ac23c5274153514ee2b08f14a06741533b8ac24052
  | 6, 29 => 0x7416e54cee330ac149dc741533b8ac23c52741533bcac23c21005dd741533b8ac23c52775d054ce02b08f149d054cee2b09723c24741b054cfa3b8ac23dd054cee2b08f1885274153480e02b08f149db741533b8ac23c52001e474153438ac149d069d532b0a223c5281dd0550ee2b08f149d06c1533b8ac23c52779d054cee2b08f149d054cee2b09423c52
  | 6, 30 => 0x7f1d0550ee2b08f149f2741534bd022b08f769b054cee2b08f149d054cee2b0971484074153394ac23c80149d6741533b8ac23c52781d054ce02b08f149d05dd533b8ac1483a761d054cee2b08f149d154cee2b08f14804741cf54cee2b08f149d061d7754d3c3b85276953408ee2b08f149d054cee2b0a21484074153500ee2b08f149f274153490ee23c52
  | 6, 31 => 0x741533b8ac23c52111d054cee2b06a1480274153491203b88f149d1741533b8ac23c527415335cac23c5204dd054d0e2b06a180527c9d054cee2b08f161d4741533b8ac23c525c5533b8d72b08f149d069d534bcac23c52741533b8ac2885204dd2741533b8ac23c52791d054d0e3b8ac149d9741533b8ac23c52741cf54cee2b06e14a06741533b8ac24852
  | 6, 32 => 0x1d054cee2b09704dd054cee330ac26452831d054cee2b08f14a07741533b8ac23c52829d054cee2b08f149d054cee2c0ac23c52741533b8cc2b0a2105d054cee2f4ac23c527416c3b8ac23c5c14a08741533b8ac23c52001d054cee2b08f085dd74153464ee2b052741a74f0ac23c5202dd054cee2b0a525c8f7699154cee2b08f14a06741533b8ac23c52
  | 6, 33 => 0x741533b8ac23c7514a06741543b8ac23c52001d06a9532b08f149d062d533b8ac23c5274153400ee2b08f149d054cef2b08f148207418754cee3508f149d057d533b8ac23c157419154cee2b08f149d069d6654cac23c527459154cee2b08f149d057d533b8ac2948f809d054cee2b08f149d0641533b8ac23c52741533b8ac23c52015d054cee2b06114840
  | 6, 34 => 0x741533b8d42b0821480074187598ee23c5274153438ac23c52055d054cee330ac23052815d054cee2b08f149d054cee2b0a114840741534bd20330ac14800741b0598ac23c2074153394ac23c52055d054cee318ac1805274153464fa3b8ac14800741533e8ee2b08f7416655cee2b08f149d5741533b8ac23c52741533b8ac23c1300dd069d532b08f1e052
  | 6, 35 => 0x741533b8ac208520b9d0554ee2b08f148207418454cee23c68149d05dd534f0ee2b0527415535cac23c52081d054cee2b09723c207edd054cee2b08f14a04741533b8ac23c52769d054cee2b092149d054cee2b09214840791d054cee2b08c149d054d023b8ac23c217c9d054ce02b08f148007416654cee2b0807e1d054ce52b08f14a00741533b8ac23c52
  | 6, 36 => 0x7417754cee2b052091d05993c3b8ac23c40001da54cee2b092149d054cee2b06a1480b741553b8ac23c52079d054d523b8ac23c527f1d054cee2b08f149d054ce52b08f14840775d054cee2988f149f6741533b8ac23c527418454cee2b08f151f274153394ac23c52741533b8ac2005201dd054cf23b8ac23c547f5d054cee2b08f149d054cee2b0a520852
  | 6, 37 => 0x7e5d054cee2b08f149d06ad193b8d72b052775d054cee2b092149d06acee2b08f1480b7415350cee2b08f149d054d023b8ac20852811da54cee2b08f14800741543bcac23c527b1d054ce52b08f149d054d203b8c62b052741534a4ee2b08f149d054cee330ac1b45274153480ee2b08f151d05dd5f54cee2b052741533b8ac2085208dd054cee2948f1480c
  | 6, 38 => 0x7416654cee2b08f14dd054cee2b08f0840b749533b8ac23c5204de9741533b8ac24852741533b8ac23c240860674153394ac23c527416654cee2b08f099d054d2f3b8ac23c27741ab3b8cc2b08f149d054d203b8ac14819741533b8ac23c5204e0974153394ac23c527416654cee2b080149fc74153490ee23c52001d054cee2b092149f4741533b8ac23c52
  | 6, 39 => 0x7415f54cee350ac23dd054cee2dcac23c52805d054ce02b08f149ee741533b8ac23c52741533bcac23c78149d054cee350ac20052801d054ce02b08f149d06c18e3b8ac23c527add054cee2b08f149d061d533b88f1480b745533b8ac23c5204df3741533b8ac23c5274153438ac18052101f2741533b8ac28840741533b8ac23c52061d054cee318ac1e052
  | 6, 40 => 0x7415f54cee2b08f101d06ad53464ee2b052741533b8ac2005202c00741533b8ac23c54791d054cee2b092149d054d243b8a523c52741533b8c52b08f149f6769533b8ac23c52741533b8a923c52005d054d283b8ac23c52741553b8ac23c20005d054cee2b08f14832819d054d243b88f149fc741403b8ac23c527b5d054cee2b08f149d057d534bcee2b08f
  | 6, 41 => 0x82dd054cee2b08f14800741533b8ac200527419d54cee2b082149d06618754cee23c52741534e4ee2b08f149d054ce02b08f14801831d054ce02b08f149f274153408e52b08f7417754cee2b05201205741403b8ac23c52741533b8ac2708f149ec741533b8ac23c52769533b8ac23c5204dd054d0e2b08f1482e805d054ce52b08f149e47418754cee23c52
  | 6, 42 => 0x7415335cb82b08f149f2775534bcee23c527415f54d023b8ac23dd069d532b08f1480b001d054d24464ee149d06c1533b8ac25c8f741775c5533b8ac149d057d533b8ac23c0b741533b8e02b08f149d054d263b8ac23c527415f54d3c3b8ac23dd054cee2b090184527416654cf22b08f149fc74153394ac23c52741533b8ac28852120007416c3b8ac23c52
  | 6, 43 => 0x74153490ee2b08f149d06c1403b8ac23c52791d054d1e3b8ac149d054cee344ac23c527416854cee2b08f149d054cee2b08214820741cf54cee2b08f09dd05dd533b8ac14820741a754cd72b08f149fa741533b8ac23c52741533b8ae2b08f149d0611533b8ac1a852741543b8ac23c5210209741533b8ac23c52741533b8ac2485402dd054cee2b0921482e
  | 6, 44 => 0x7c9d0645663b8ac23dc86c1533b8ac23c527415454cef2b08f149d06c1533c8ac23c52741533b8ac22852091fe741533b8ac23c52775d061d533b88f149f7741533b8ac23c52741a754cac23c520e9da54cee2b08f180527417754cee2b05204dd054cee2b08f1b8527a5da54cee2b08f149d054d023b8ac20052001d054cf32b08f149d054cee2b0821e052
  | 6, 45 => 0x1d054cee2b09723e01741533b8ac23c527419154cee2b06a149d0599533b8ac23c8074187619533b88f149ea741403b8ac23c52741534bcd72b08f149d054cee2b06a148047415f54d203b8ac23dd054d203b8ac100017c9d054cee2b092149d054cee2b0a214849741534f0ee2b082149d061d5f54cee23c52741b03b8ac23c5202dd7741533b8ac28852
  | 6, 46 => 0x741775993c3b8ac149d0554ee330ac23c52741533b8ac23c56149d054cee2b08f1043a7417754cee35cac149d054cfa3b8ac23c3a741a761d534f08f14a03741533b8ac23c52741533b8ac22878149d054d243b88f1483a819d061d533b88f149f2769533b8ac23c52741533b8ac23c60149e4769533b8ac23c527d5d054cee2b08f149d06c1534bcac1a852
  | 6, 47 => 0x741845dd533b8ac149d054d3c3b8ac23c547418454cf22b08f149d054cee2c88f1480b741533b8d72b09723dd06c0f22b08f1480b741533bcee2b09014a06741b02b08f14820741ab3b8ac23c52091d054d243b88f1e052791d0500ee2b08f149d0679532b08f14820741543b8ac2408f149f2791d054cee2b0a2745533b8ac23c60149d05f5533b8ac23c52
  | 6, 48 => 0x741b054cac23c20005d054cee2b08f20052741533bcac23c52091d054ce0330ac23c527418754cee23c52005da741403b8ac23c52781d054cee2b0a21480074153394ac23c01835d054cee2b08f149ea741533b8ac288527416654cee2a88f149dd741403b8ac23c5274153491193b88f149d054cee310ac28852741553b8ac23c52091d057d533b8ac23c13
  | 6, 49 => 0x74153408ee2b08f151d054cee350ac25c8f791d054cee2b0a2149d054cee32cac23c52741403b8ac23c60149fc7418754cee23c52775da54cee2b08f149d069d53540ac23c52741533b8bf2b082149f2741533e8e52b08f001d1550ee2b08f14800741543b8ac23c52741533b8cc2b0a114a06775534bcee23c52741533b8ac23c5211dd054cee2b08a14801
  | 6, 50 => 0x741533b8ac20852055e47418554cee2b052769d054cee2b08f149dd741404bcee23c52741533b8c42b08f149d054cee2b48f1480274153490d723c5204dd054cee2b0971481374153440ee2b08f149d06c1533b8ac20852741533b8ac23c5201000741c954cee23c52741ab3b8ac23c520b9d054cee2b0801805279dd054cee2b08f149d0599533e8ee2b08f
  | 6, 51 => 0x741533b8ac23c7f149d054cee2b08f0800c741533b8d72b08f151d054cee2b08f104207415340cee2b08f151d054d243b8d723c52001da54cee2b08f151d054cef2b08f14804741534850e2b08f149f0741533b8ac23c527415f4f0ee2b08f02dd054cee2b08f14848775d054d2f36c8f149d0559533b8ac23c52741564bcee2b08f085d054cee2b0901e052
  | 6, 52 => 0x741533b8ac24041005d154cee2b08f100017415335cb22b08f149d06c1ab3b8ac23c5274166550ee2b08f149d054cee2b08218052741553b8ac2888f149d0554ee2b08f18052741533b8ac23c25081f8741533b8ac23c52741533b8ac22852055d054d203b8ac240527c9d061d533b88f149d0550ee2b09014801741533b8ec2b08f149d054cee3acac23c52
  | 6, 53 => 0x7418c54cee2b08f149d0601533b8ac148407f1d054cee2b092149d064553380ac23c52741533b8ac18852081d054cee35cac23c41741b03b8ac23c5402dd0579533b8ac23c527418754cee23c52011d0599533b8e52b08f7c9d0500ee2b08f149d05f9533b8ac23c52741a754cac23c52055d06c1533b8ac23c54741533b8d62b082149d054d343b8ac23c52
  | 6, 54 => 0x7415335cac23c52009dd741533c8ac23c5274153380d72b08f14a0b741403b8ac23c52741533b8e52b080149d054cee2b08f1481d741533c8ee2b08f149d054cee2b08f14825741533b8c42b082149d054ce02b08f1482e741533b8ac23c40085d0719533b8ac14840741534bd022b08f08606741403b8ac23c527219154cee2b08f149d05a9533b8ac23c52
  | 6, 55 => 0x741a75dd532b08f148007417c54cee2b08f74166554ee2b08f149dd741533b8ac23c547417754cee2b05202dd054ce02b0a223c527416654cec2b08f149d0599533b8ac23c527417754cee2b0520b9e5741533b8ac24052741533b8ac18052065d054cee2b0921481c741533b8ac1a8520ddd054ceb2b08f14813001d0500ee2b08f149d0550ee2b08f14815
  | 6, 56 => 0x791d054ce02b060149d06c1663b8d42b08f741533b8ac20052005d069d7754d3c2b052741533b8ac23c40005d054cee2b09f23c52741b054cac2885204dd054cee2c8ac1e052741cb54cee2b08f149d061d53500ee23c527419e54d2f2b08f149d0615533b8ac14848741534bceb2b08f149d054cee2b0a225c8f7419854cee2b08f149d064553490ee23c52
  | 6, 57 => 0x7417c54cee2b08f149d054d0e330ac23c5274153438ac2888f149d06ad203b8ac23c52775d061d403b88f149d054cee35cac1a852001d06acac23c52081bf54d203b8ac23c52741ab3b8ac2888f149d054cee330ac240417c9d059953394ac23dd054cfa3b8ac23c24741a054cee2b08f14800741533c8ac23c54775d054ce52b08f149d054d1935cac14820
  | 6, 58 => 0x741875993c3b88f149d054d1d3b8ac23c52781d06c1532b08f149d073d533b8ac23c21791d054ce02b078149d05dd533b8d42b052741533b8ac23c58149f2741533c8ac23c52791d054ce52b08f149d054d24464ee35c52791d054cee2b061149d054cdb2b08f1482074153408fa3b8ac23dd054d2f480ac14813001d06cd533b8ac23dd0719b054cac14813
  | 6, 59 => 0x7418454cee330ac149d054d0e2b08f1705274185550ee2b08f149d054cee2b08f1484a741533b8ac23c2e085d054cee2b08f1484e741533b8ca2b08f149d054cee2b08f15052741534bcf02b08f149d054d2f394ac23c527419154d0e2b08f14800741533b8ac28841001d054d0e2b08f1480074153380ac23c52741b03b8ac23c52031dd741533b8b923c52
  | 6, 60 => 0x74153484ee2b09723dd054cee2b08a14804741ab598ee2b08f149d054d2f464d72b052769533b8ac2888f149d054ce52b0a623c52741a757d534f0ac23dd1611533b8ac23c52001d054cee2b06a149d06ad2f3b8ac23c52741533b8ac2888f105d054d2e3b8ac23c52741543b8ac23c20005d054d203b8ac25c8f741664f0ee350ac23dd0500ee2b08f1f052
  | 6, 61 => 0x741534bcee2b08f085d069d53330ac23c52741533b8ac23c3a085d054d2f3b8ac2005274191598ee2b08f081d0501203b8ac23c52775d054d243b88f149d054d203b8cc2b041769533b8ac23c54149d054cee2b06014813741533b8ac23c52071d0599533b8ac23c2074153380ac23c60149dd74191500ee23c527f1d054d0e2b08f149ec791533b8ac23c52
  | 6, 62 => 0x819da54cee2b08f149ec741533b8ac23c01741553b8ac23c52009f2745533b8ac23c017416654cee2b082149d054d193b8ac14801741534a9202b08f149d054cee2b0901483a741534a4e52b08f149d054d3b3b8ac23c527416654d203b8ac101d054cee304ac23c527417154cee2b08f149d059953394ac23c5274153394ac23c52091d0599533b8ac1e040
  | 6, 63 => 0x1d054cee2b07a148007417757d533b8ac7418554cee23c68149d05b0ee2b08f1e0527415654cee2b08f085d054cef35cac23c5274153464ee2b05205400769b03b8ac23c52741534bd192b08f149d054cee2fcac23c52741ab3b8ac23c78149d054cee2b06d1481374153408ee2b090149d06c1653b8ac23c5274153439022b08f149d054cee2b08014824
  | 6, 64 => 0x741533b8ac23c5404dd057d533b8ac23c3a7a9d054cee2b07c149d054cee2b08f14819741533b8ad23c5204dd0554ee2b08f14804741553b8ac23c52099d06dd533e8ee2b08f741534a8ee2b06a149d061d53408ee23c52791d054cee2b097149d054cee2b07a14820791d054d243b88f149d0645533b8ac20052741ad3b8e52b08f149d054d273b8ac23c52
  | 6, 65 => 0x741533b8cc2b08f105d06115f54cee2b08f741534c8ee2b08f149d0554ee2b08f14801791d054cee2b07c149d055d533b8ac23c527417754cee2b052101d069d5f54cac23c527419154cee23c52031d054d2f3b88f1480c7418754cee23c78149d054cee3a0ac23c52741533b8b82b062149d0725533b8ac23c52741533b8c62b08f149d054cee31cac23c52
  | 6, 66 => 0x74187599533b88f149fc741b054cac23c52741cb61d533b88f149d054d0e2b08f148207415954cee2b08f149d054cee320ac228527416654cee2b093149d05ed533b8ac23c5274153470ee2b08f14800741473b8ac23c52741b04bcac23c520ddd054cee2b0a224852741533b8ac23c40095d054d3b3b8ac23c41741533c8ac23c78149da54d3c3b8ac23c52
  | 6, 67 => 0x741533b8ac1a8520e9d0554ee2b08f14817751d054d0e2b08f149f2775533b8ac23c01741533b8ac2648f149d06c1532b08f148327416e54cee2b05204c007418757d533b88f745543b8ac23c52005d054cee2b08f148497415f54cee2b0a223dd054ce52b08f14813741533b8ac23c78105d06f953438ac23c52741533e8ee2b08f149db54cee2b08f1480c
  | 6, 68 => 0x741b054cb22b08f149dd74153438ac23c52741534bd202b08f085d069d534f0ac23c5274153408ee2b06a149d054d19380ac23c52741533b8b22b08f00dd05e5533b8ac23c52741b0598ac23c52081d066d533b8ac23c52775d054cee2c88f149d154d3c3b8ac23c52741533b8ac23c21009d0550ee2b0a523c52001d054d0e2b06a149d054d3c3b8ac23c52
  | 6, 69 => 0x741534d8ee2b08f14800741533b8ac22852741533b8ac1e05204dd054ce02b08f14824741b354cee2b08f149d06c1532b08f14821819d054d0e2b08f14800741ad3b8ac23c527418454cee2b08f085d754d3c3b8ac23c5274191598ee23c52030007415343cac23c527c9d054cee2b0a204e05741b054cac23c527c9d054cee2b0a2201d054cee2b08f1502c
  | 6, 70 => 0x7c9d054d0e2b08f149d054cee2b08f18041741a761d532b08f149d054ce52b08f1480b741533b8ac23c20005d05492f3b8ac23c52741c45dd533b8ac149f27414f3b8ac23c527419857d533b8ac23c00741aa500ac23c527b1d06c1532b08f149d054d203b8ac23c41741534fcee2b08f149d054d1e3b8ac22852741ab54d243b88f149d054cee2b09014820
  | 6, 71 => 0x74153484ee2b090149d054cee2b08f15c52741534f0ee2b090149d154cee2b08f08001741533b8ac23c520a1f2741533b8ac2888f741533b8ac1f05204dfc745533b8ac23c52741533b8ac23c51005d054d213bcac23c52741533b8ac1e052121d054ce02b08f148107c9d054cee2b08f14dd05993c3b8ac23c5274153484ee2b05204dd057d533b8ac23c52
  | 6, 72 => 0x741533b8ac1a852085d0599593b8ac23c527e1d053cee2b08f149d06c1533f4ac23c52741ab644ee2b08f149d054cee2b09018052001d054d2f3e8ac23dd054cee2b0a220052741ab3b8ac23c52055d054cee394ac23c5274184599533b8ac101d06c153380ac23c5274153408ee2b09723dd0554ee2b08f14840741533b8d42b08a149d054d023b8ac23c41
  | 6, 73 => 0x741534bd202b06a149d06cd9e54cee2b08f75dd0611533b8ac148007418454cee2b041741533b8cd2b08f149d0550ee2b08f1480c741533b8ad23c52081d054cee2b08f1b052741533b8ac24020005d054cee2b08f14822741534d4ee2b08f149d058d533b8ac23c52741c469d532b08f149d0599533b8ac23c54741ab408ee2b08f149d059953438ac23c52
  | 6, 74 => 0x7415a54cee2b08f149d054ce02b08f14815741533b8ac2405202dd054cee2ccac23c52791d054d0e2b08f149d06c18754cee23c527418454cee330ac105f2741533b8ac23c5a7416f54cee2b08f149d06c1a754cac23c52791d054cee2b0a1149da54cee2b08f1480b741533b8ac20078149d06c1532b08f148237416657d3c3b8ac23c00791d054cee2b097
  | 6, 75 => 0x1d0548ee2b08f149d054cee2b07814802741533b8ac23c77149d054d2f3b8ac1b852741533b8ac28890149e474153480e02b052741534811d3b8ac23dd0615533b8ac148407a9d0611533b8ac149d05995335cac23c20741534ecee2b082149d054cee2b08f220527419e54cee2b08f14a05741533b8ac23c4e741a754cee2b08f149d054d3c3bcac23c52
  | 6, 76 => 0x7416954cee2b08f149d0554ee2b0a523c527419154cee2b08f10400741533b8ac23c52781d0611533b8ac149d054cf22b08f14840001d254cee2b08f149d154cee2b08f1480b7416654cee2b08f101d054cee2b08f1480b74153490ee23c52091d054cef350ac23c52741804f0ee2b08f149d054cee330ac17052001d069d662b08f149d054ce7350ac23c52
  | 6, 77 => 0x74160500ee2b08f149d054d473b8ac23c5274153438ac23c5201000741a757d532b08f74153464ee2b0520b9ea741533b8ac18052741533b8ac2948a149e47418454cee2b052001d054d0e330ac149d054cee2b08f1484d7c9d454cee2b08f14800745533b8ac23c527f1d054cee2b08f139d054d223b8ac2485274153480ee2b05204e066c19e3b8ac23c52
  | 6, 78 => 0x769b03b8ac23c5202df27416654cee2b080001da54cee2b08f149d054cee358ac23c52741533b8ac23c520f1d054d2f3b8ac25c8f741533bcac23c52085d054cee2b08f14831791d054cee2b060149da54cee350ac23c52741533b8ac24867149f2741533b8cc2b0a2741c0679533b8ac149d054cee2b08c14840741533b8c32b08f149d0721533b8ac23c52
  | 6, 79 => 0x7419661d533b88f149d06455f54cee2b08f619533b8d72b08f149d04f0ee2b08f1482c741533b8e42b08f149d054cee2b0a423c54741533b8ac29092149e0741533b8ac1805274153438ee2b05204e06751533b8ac23c52741533b8ac25c8f005d054d0e2b08f180527413c3b8ac23c52031f2741533b8ac23c0c741533b8ac23c4100400769533c8ac23c52
  | 6, 80 => 0x1d054cf22b08f149d054d0e2b08f1a85274153464ee36cac149d054cfa3b8ac2888f741a754cd42b08f149d054cef2b08f14813001d06ad243b88f149d06c1532b07814813741533b8d42b08f149d04f0ee2b0921480b745533b8d42b08f149d054d27380ac23c52741875dd533b8ac149d0500ee2b08f14804741533b8ac25c8f055d054cee2b0901483b
  | 6, 81 => 0x1d061153380ac149d061d533b88f14820741b654cee2b08f149d05c5533b8cc2b052741533b8bc2b08f149d054cee2b0a51a852741a554cee2b08f149d0500ee35cac23c52001d054d243e8ee23dd054cee2b07814849741534f0e52b08f149dd7414f3b8ac23c527417754d203b8ac149d054cee2b0a223c217415335cac23c6a149d054cee2b08f14815
  | 6, 82 => 0x75dd054cee2b060149d054cee350ac24852001d06ad193b8ac149f2775533b8ac20052741533c8ac2948f149d054d203b8c42b052741533b8ac2485204dd054d0e3b8ac14840001f2741533bcac23dd054cee2b099148137c99e54cee2b08f149d06a9533b8ac23c5273dc854cee2b08f149d057d5352cee2b08f775d0581403b8ac23de47417154cee2b052
  | 6, 83 => 0x741533b8ac23c71149d0554ee2b08f148157416e54d0e2b08f149d05e553500ee2b052741b0598ee2b08f09800741533bcac240527419654cee2b08f149d054cee308ac23c5274153464ee330ac149d06b553394ac23c5274153394ac23c60149d07259e54cee23c527415d54cee2b08f14800741543b8ac24052741533b8dd2b08f149d054cee2b08f10413
  | 6, 84 => 0x741533b8ac18052009d054ce5350ac23c52741533b8c62b0a2149d054cee2b08f148167c9d054cee2b09923df2741533b8ac24001741534bcfd2b08f149d054cee2b08f14836741533b8ac23c6a149d0645533b8c323c52741534bcef2b08f085d054cd72b08f148328199e54cee2b08f149d054d20394ac23c527418054cee2b09723dd054cee2b08f1e852
  | 6, 85 => 0x7418254cee2b08f149d054d193e8ee35cac741533b8ac1a852081d054cee2b08f18054741b0611532b05204dd054d243b8d423c52741533b8ac18052125d06c0ac23c5204c0b741533b8d72b08f149d054cee2b06014841745533b8d72b08f149d054cee2b06d1484075dd054cee2b08f005d05dd533b8ac1480174153478ee2b052101d05e5403b8ac23c52
  | 6, 86 => 0x741533b8ac23c2105400741533b8ac23c4e741533e8e535cac23c00741a75dd532b05274187611533b88f149d054d113b8ac23c52741533b8ac23c6a085d054cfa3b8ac23c01741b02b08f1482002dd054d203b8ac14841741533fcee2b08f149d054cee2b09723c2e741533b8ac1a852055d054cef2b08f18052741533b8ac23c52131d054cee2b09723c40
  | 6, 87 => 0x741c554cee2b08f149d06c1533b8ac1b85274153540ee2b08f149f2781533b8ac23c5274153438d42b08f149d054cee2b0a123c52741533b8ac24052011d054cee2c4ac23c52741534e0ee2b08f149d054d3e3b8ac23c52741b054cac23c52081da54cee2b08f14815741534f0ee2b080149d054d2f3b8c423c52741533b8ac23c02005d0735533b8ac23c52
  | 6, 88 => 0x741553b8ac23c520b9d0500ee2b08f1483a741534bd193b8ac149d06117c54cee2b08f7416654d193b8ac149d0601533b8cc2b052741533b8ac23c69149da54cee35cac23c5274153484ee330ac149e47416e54cee2b052001d069d532b08f149d06acee2b08f14840791d061153380ac149d054cee2b08f20852001d05dd533b8ac149ec7416654cee2b08f
  | 6, 89 => 0x74153464fa3b8ac23ddd741533b8ac23c4e7419158cee2b08f149d054cee2b08f150047c9d05994b3b8ac23dd054cfa35cac23c137418754d2f3b88f149e474153380ac23c527418757d533b8ac23df2741533b8ac25c807e1d0599533b8ac23df27416654cee2b08f741533b8ac2085201dd054d243b88f18052741533b8ac23c3b081d054cef2b09023c52
  | 6, 90 => 0x74153464ee2b052101d054cee2b08f14c527419454cee2b08f149d0550ef3b8ac23c52741533b8cc2b078105d054d033c8ac23c52741a75993c2b08f149d05b8ee2b08f1480b741533b8ac23c5203dd061d403b8ac23c5274153485193b8ac149d054cd72b08f14823741533b8ac28852065ea74153380ac23c5274153490ee23c52005d054cee354ac23c52
  | 6, 91 => 0x7419e3b8ac23c5202dd061d7754cee23c52741573b8ac23c5202dd054cee35cac24852741533b8ac25c8f1e1d054cee2c8ac28852741b76acee2b08f149d054cee30cac25c8f74153480f22b08f149d054cee2b08a1483c001da500ee2b08f149d0615533b8ac240527419154cee2b092149fc741533b8ac1a852741533b8ac25c8f149d054cee2b0a723c52
  | 6, 92 => 0x741cd54d243b88f14a05741533b8ac1a852741533e8f53b8ac23c00721533b8ac23c52741a73b8ac23c5202dd0599533bcac23c52741ab54d2f2b08f149d0645533b8ac23c21775d054cee2e08f149d054cee2b09920852741533bcac23c5200606741573b8ac23c52741533b8d42b06a149dd741534bd0223c5274184554ee2b08f149d058153500ee2b08f
  | 6, 93 => 0x7415352cee2b08f149d054cee2b0971e013741c66acee2b08f149d054d3c3e8ee2b08f001d054cd92b08f149d054cee2b08f1042e741533b8ac23c520b1d054d0e2b09923c5274153464ee2b05204dd054ce02b08f1e052741ab54cac23c52081d054cee2b08f10402741533b8ac1a8520b9d0599553b8ac23c20741403b8d42b08f14a06741533b8ac1a852
  | 6, 94 => 0x819d054ce02b08f149da500ee2b08f1480b825d06c0ee2b08f149d054cee2b08c14813769533b8ac23c520b9d054d193b8e02b0527415348cee2b06a149d0589533b8ac23c52001db54cee2b08f149d054cee2b08014820741533b8ac1a85c149d061d663b8ac23c5274185599533b8ac101f2741533b8ac23c257f1d054ce02b08f149d069d532b08f14820
  | 6, 95 => 0x791d054d203b8ac149d069d9154cac23c52001d054cee2b06a085d054cfa3b8ac23c047416654cee2b08f145d054cfa3b8ac23c2e741533b8ac2488f151d0739533b8ac23c52741534d1193b8ac149d0601533b8ac23c52741533b8ac23c520f9d054cf73b8ac23c52775d054d2f3b86a149d054cee2b08f1481e781d054d203b8ac14800741533bcac23c21
  | 6, 96 => 0x741533b8ac2908f149d063d533b8ac23c527c9d054cee2b080005d0500ee2b08f1480b74153394ac23c520e9d054cee330b823c527419161d533b88f149d054cef2b08f14815741b569d532b08f149d06c0ee2b0a923c527c9d054cee2b08f015d0599503b8ac23c52741ab610ee2b08f149d054cee350ac23c41741533b8ac23c52141d054cee2b08f1040b
  | 6, 97 => 0x7fdd054cee2b08f149d06acee3acac23c52741534bcfa35cac23dd054cee2b0a323c52741533b8be2b08f149d054d3c3c8ac23c52741b554cee2b08f149d05b9533b8ac23c527c9dd54cee2b08f0edd774153364ac23c52741533b8ac23c520e9d069d532b08f14801741533b8db2b08f149d054d0e35cac23c527e1d054ce72b08f149d054d0e2b08f1e052
  | 6, 98 => 0x741533b8ac23c84149d77416654cee2b08f7417554cee2b08f149e0741533b8ac1a85274153480ee2b080149d054cfe3b8ac23c5274184550ee2b08f14800741533b8ac24052741534810e2b08f149d069d9e54cac23c527b1d054cee2b07a14800741533b8ac25c80001d04f0ee2b08f151d054cee2b09623c52741534ccee2b08f149d0605533b8ac23c52
  | 6, 99 => 0x7418454cee2b08f105d054cee330ac1f052741533b8ac1e06a149e4741533b8ac1a8527c9d054cee2b08f149f1741533b8ac23c527bdd054cee2b08f149d054d0e2b08f14840741533c8ac23c520e9d0645533bcac23c52741533b8ac25c801e1d054cd72b07814813001d154cee2b090149f2741533b8ac2408f75dd054d203b8ac149fc741b0598ac23c52
  | 6, 100 => 0x741534bcdb2b08f149dd7416054cee2b08f741533b8ac24860149534f1233b8ac23c52741534bcee2b06a085d054cee2b0a524852741533b8ac23c52045d054cee338ac23c5274153464ee35cac149d0551533b8ac23c20741563b8ac23c52085d06c1533b8ac23c217c9d054cee2b06a149d06acee2b0a523c52741533b8ac1f052101d0591533b8ac23c52
  | 6, 101 => 0x741533b8ac2005c149d069d663b8ac23c52741533b8ac2408f149d054cee330ac22852775d054d2f3b88f085d0625533b8ac23c52741543b8ac23c78149da54cee2b08f1483a74153480ee2b092149d057d533b8ac23c0474153394d72b08f149d154cee2b08f1483a741534bd2435c8f149d054cef2b0a223c527417754d023b8ac149d0645803b8ac23c52
  | 6, 102 => 0x7419154cee2b08f151d054cef2b08f148407f1da54cee2b08f149d073d663b8ac23c52781d054cee2b08a149d06c16654cac23c207a1d054cee2b08f149d054cee2ecac23c52741533b8ac23c41071d0645663b8ac23c5274153480ee2b082149d054cee2e4ac23c527418757d534f0ee23dd154cee2b09023c527419154cf22b08f149dd7415339cac23c52
  | 6, 103 => 0x769533b8ac23c52091d05dd533b8ac148157415454cee2b090149d054cee2b06a18052741533b8ac23c58081d054ce52b08f1481e741533b8ac19c5204dd061d533b8a523c52741533b8cc2b0971e1d054d013b8ac23c52001d054cee2b08d149d154cef3b8ac23c52765d054cee2b082149d05b9533b8ac14840741533b8c02b08f149d0619663b8ac23c52
  | 6, 104 => 0x74153488ee2b08f149d064553464ee2b052741533b8ac23c52009da54cf22b08f1480b7416654ce02b08f149d054cee310ac23c41775d05dd533b8ac149d054d2f404ac23c52741533b8ce2b080149d054cee310ac18052741533bcac23c20005d7741533b8ac23c52741533b8ac23c80005d054cee318ac1705274153490fa3b8ac23df2741543b8ac23c01
  | 6, 105 => 0x7418454cee2b090149d06ad9e3b8ac23c52775d054cee2b06a14800741ab3e8ee2b08f791d054d133b8ac149d051cee330ac23c52741ab3b8ac23c5200606775403b8ac23c527419d54cee2b08f105dd741cf54cee23c52741533b8ac25c8f04dd0599533b8b82b08f7417154cee2b052101d054d2448cee23c52741533b8ac23c52091d054cef2b08f1483a
  | 6, 106 => 0x741533bcee2b08f085d061d533b8cc23c52741533c8ac23c5202dd054d2f3bcac23c52741533c8ac2485202dd054d0e3b8ac23c52775d054cee2b082149d054cee2b08f08413741543b8d72b08f14800741b054cac23c2174153490fa3b8d723c0074179500ee2b052741533b8ac2ac8f149d054cee2b06a14813745533b8ac23c52091d054d2a35cac23c52
  | 6, 107 => 0x7c9d054cee2b08a149d054cee2b08f14835741534bd132b08f149d054ce02b08f14820741534bcee2b08214800741875dd533b852741533b8ac23c74149d054cee2d8ac23c52741ab54cee2b08f149d054ce02b08f14840741533b8ac22852135e47417754cee2b0527418454cee2b08a1499e54cee2b08f1e0527419154cee2b08a149e4741533b8ac20852
  | 6, 108 => 0x741533b8ac23c73149d054d3c3b8ac22852741533b8ac23c520fc006fd533b8ac23c52741533b8d72b080149d069d532b08f148047415f54cee35cac23dd0639663b8ac23c52741533c8ac23c52035d054d20464ee2b05274153480ee2b08a149d054cee350ac24052741533b8ac23c41055d054d243b88f1482e741b054cac23c5204dd0599533b8ac23c02
  | 6, 109 => 0x741533b8cc2b08f151d0550ee2b08f14820741534f1193b8ac149d054cee2b0a114802741b454cee2b08f149d7741533b8ac1e0527419554cee2b08f149d0501023b8ac23c527415336cac23c5204dd054d2f408ac23c52775d06c1534bc8f149e4741533b8ac22852741534bcee2b08f151d054cee2b08f14803741875013c3b88f149d054d2f3b8ac1a852
  | 6, 110 => 0x741533b8d82b08f149d054cee2b08f1e054741533b8ac23c520cdd054cee330ac1a8527f1d054cee2b08a149d0561533b8ac23c52001d06c0ee2b08f151d054d0e3b8ac1a8527c9d054ce72b08f149d054cee2b0a22285274153484ee2b08f149d054cee2b0a623c52741534bd212b08f149d06f9533b8ac23c52741543b8ac23c52091d0554ee2b0a123c52
  | 6, 111 => 0x741533b8af2b08f149d054cee23c6714801741543bcac23c52005d054d023c8ac23c52801d054cee2b08a149d054d023b8ac22852805d054cee2b08a149d0500ee2b08f14815819d06c0ac23c5204de1775533b8ac23c52741534bcfa3b8ac23c007415335cac1a8527c9dd500ee2b08f149f2741533b8ac20852741553b8d72b08f149fc741533b8ac20052
  | 6, 112 => 0x74153480ee2b052009f2775533b8a623c527e1d054cee2b082149d054cee2b08f14809741b054cac23c8a149d0635533b8ac23c52741b754cee2b08f149d054cee378ac23c52741533b88f18052031d054cfa3b8d72b08f741453b8ac23c5202dd054cee2b08f14846741533b8ac23c5209dd061d533b8d723c52741533b8ac22852101d054d3c380ac23c52
  | 6, 113 => 0x741403b8ac23c52081d054cee2b08f0841e741533b8ac23c540920c741533b8ac22852741533b8c92b08f149d054cee2b08f16c52775d0645663b88f149e4741533b8ac1e052819d054cee2b08a149d054cee2b08014802001d0701533b8ac149d054cee2b0a21a852001d054cfa394ac23dd0550ee2b08f14804741533b8ac2005210205741533b8ac22852
  | 6, 114 => 0x741403b8ac2948f1480074160500ee2b08f74184500ee2b08f14800741534bd192b052741533b8ac23c52039d054d112b08f19c527a9d054cee2b078148007418754cee23c52741533b8ac23c7c149d054d3d3b8ac23c527f1d054cf02b08f149d06c1633b8ac23c527416654cee2b06a149fc7417754cee2b052741a754cac23c52091d0550ee2b08f14801
  | 6, 115 => 0x7f1d054cee2b082149e5745533b8ac23c52741533b8ac23c5d1480074153394ac20052001d054cec2b08f149d054cee2b08a1482e741403b8cc2b08f149d06c0ee2b08f14837001d054cee2b48f1480074153380ac28852001d0558ee2b08f149d0500ee2b08f1483b791d154cee2b08f14800741ad394ac23c52741534a9022b08f149d054d223c8ac23c52
  | 6, 116 => 0x741533b8ac23c58101d06c1663b8ac23c527e5dd54cee2b08f149d054d0e330ac180527416654cee2b090149e0741533b8ac1e0527418654cee2b08f149d054d513b8ac23c52741534bd0e2b06a14a01741533b8ac200527417754cee330ac149d054ce02b08f14804741533b8ac1a852101d054d063b8ac23c52741533bcac23c5202dd0500ee2b08f1482e
  | 6, 117 => 0x741ca54cee2b08f14a067417754cee2b052741534a8ee2b08f149d054cef2b08f1482e775d054cee2b08a149d04f0ee2b08f1500b741533b8ac180400059e54cee2b0a523c52775d054cee2f08f14a08741553b8ac23c52741534b0ee2b08f149d05dd533b8ac28852819d054cee2b082148007414f3b8ac23c527419754cee2b08f149d054cf22b08f14824
  | 6, 118 => 0x775d154cee2b08f149dd74179500ee2b052741533e8ee2b08f181d054d19408ee2b052741553b8d42b08f149d054cee2b08f19c52001d0558ee2b08f085d054cee2b0a52005276d6654cee2b08f149f274153394ac2888f741533b8ac23c520ddd054cee2b090148057c9d054d023b8ac23dda599533b8ac23c52741b04bcac23c5202dd054cf53b8ac23c52
  | 6, 119 => 0x74154408ee2b08f149d054cee35cac2405274153464ee2b0a514800741533b8ac23c27741ab4bcd72b08f14a06775533b8ac23c5274153510ee2b08f149d054d3c3b8ac23c41741533c8ac23c52055d054cee2b09323c5274153491023b88f149d054cfa394ac23c52741533c8d42b08f14a09775533b8ac23c52741533bcee2b08f149d054cee2b08f1480c
  | 6, 120 => 0x741533b8ac23c52069d0671533b8ac23c5274153478ee330ac149d054cee2b08f14808741533b8ce2b0a223de47415f54cee2b08f741b054d193b8ac149d1599533b8ac23c527b1dd54cee2b08f149d052cee2b08f1480b741aa54d402b08f149d054d2f490ee23c527418754cee23c520b9d054cee330ac20852741533b8ac2085202dd054cee330ac18041
  | 6, 121 => 0x74153484ee2b052101d0611533b8e02b052001d054cee2b08f00dd054cee2b08f1f452741533c8ac23c5204dd054cee2b08f10424741543b8ac23c520ea06741593b8ac23c52741533c8d72b08f149d0599533b8d42b0827bddd54cee2b08f149fd745533b8ac23c527c9dd54cee2b08f149d0550ee2b08f14813791d054d0e2b0601480074153438ac14813
  | 6, 122 => 0x741533ccac23c52031f2741533b8ac234527c9d054d023b8ac201d061d533b88f1483a7416654cee310ac23df2741553b8ac23c52741533b8ac23c21081d0599533ccac23c527418754cee23c52055dd741534bcee23c5274153380ac23c5204dd054cee330ac240527418454cee2b052101d0554ee2b08f1e052741c754cee2b08f149d054d203b8e02b052
  | 6, 123 => 0x741b054cac23c52009d054d2f3b8ac23c417418754cee2b08f149d054cf22b08f148047b1d0554ee2b08f149d054cee2b09914840741533b8ac23c6d14a07745533b8ac23c52741533b8ac29490149d054cee2b08a1480b74153480ee2b06a149d054d2f35cac1a852741533b8ac23c4101dd054cee2b08f1d852741b0550ee2b08f149d0599533b8ac24852
  | 6, 124 => 0x741533b8ac1845204dd054cee2b08a14813741c96c1533b88f149d054d45380ac23c52741533b8ac23c55149d054cee2b08f1003b791d069d532b08f149d053cee350ac23c527415f54cee2b08f005d06acd72b08f14813741533b8ac24052055d054d2f3d4ac23c52741533b8d32b08f149d0551533b8ac23c40741543b8ac2888f14a06745533b8ac23c52
  | 6, 125 => 0x791d054cee2b0971e1e4741533b8ac2405274153380ac23c520e9fc741b054cac22852741533b8ac23c52109d05dd5f54cee2b08f741533b8ac23c5207df2775533b8ac2888f7c9d154cee2b08f149d054ce52b08f14820741664f0ee2b08f081d054cee35cac20852741533b8ac23c52085d054d2035cac14813741533b8ac2085204dd0500ee2b08f14824
  | 6, 126 => 0x741533b8cc2b060149f2741533b8aa23c52741b054cef2b08f149d0611533b8ac25c8f741533c8ac23c520ddd0500ee2b08f1e052001d06c1532b06a149d054ce02b08f1480b741403b8ac23c5204dc66fd533b8ac23c52741533b8cc2b080149d054cee350b223c527419154cee2b082149d06c1532b0601481374153380ac2948f149d05c5533b8ac14813
  | 6, 127 => 0x1d054cef2b08f149d054cee2b09d23c527698454cee2b08f149d0611533bcac23c52741533b8ac1a852041d054cd72b08f14820741b054cac23c520c1d071953464ee2b052741533b8ac20852101e4741553b8ac23c5274177599533b8ac149d06597754cee2b0527418454cee2b052121d0599533b8ac23c23775d069d532b08f149d054cee2b08f1481b
  | 6, 128 => 0x819d054cee2a88f149d04f0ee2b08f1505274153480fa3b8ac23e09741533b8ac23452825d054cee2a88f14a06741533b8ac23452775d057d533b8ac23dd0675533b8ac23c52745d054cee2b090149d069d532b0a523c52001f2741533b8ac241d054d2f35cac23c21791d0719533b8ac149d0645403b8ac23c52001d154cef2b08f149d054cf02b08f14813
  | 6, 129 => 0x741533b8ac1705210000741543b8ac23c407f1d057d533b8ac23dd054d243b8cc23c52741553b8b82b08f149d054cee330ac18452741534bd202b052101d06c1663b8ac23c20741533b8ad23c52101d054d2f380ac23c52775d0554ee2b08f149d054cee2b090148417416c54cee2b08f149d054d143b8ac23c527417754cee2b08f149d0645533b8ac24052
  | 6, 130 => 0x775d054cee2b0901480074153480e02b052001d054cd72b08f085d05b9663b8ac23c527419e54cac23c5204dd054cee330ac23c217418e610ee2b08f149d054cee2b08f10404001d054cee2b080005d0500ee2b08f14801741533b8ac23c52035d054cee2b09214815791d054cee2b0671480074153474ee2b08f7418454cee2b08f14a06741a754cac23c52
  | 6, 131 => 0x741ab3e8ee2b08f149d054d203b8ac1484974153464ee2b052091d054d243b8db23c52741533ecee2b08f149d061d533b88f14813741543b8d42b08f149f2741533b8ac23c017f1d069d532b08f149d054cee2b09215052741b954cee2b08f149d057d533b8ac23c60741533b8ac208520b1d054cee2b08f15040741ad54cee2b08f149dd54d2f48cee23c52
  | 6, 132 => 0x741533b8ac23c40031d054d243b88f1480b001d054cee2b062149d054ce52b08f14801775d054d2f35c8f149d0611533b8c42b0527c9d057d533b8ac23e067415f54cee2b08f741533b8ac24852091d054cf22b09223c5274153408e02b08f149d054cee2b09723c80741b0600ee2b08f149d061d533b88f18052741403b8ac2888f149d054cee2b08f1c852
  | 6, 133 => 0x741534bcee2b090149d06c153394ac23c52001d054d0e2b052101d0645653b8ac23c52769533b8cc2b08f149d05552f3b8ac23c5274153408ee2b092149d0599533b8ac28840741b1550ee2b08f149d054cee2b08f148147417054cee2b08f149d054cee330ac23c52741533b8ac25c8f011d061153490ee23c5274153480ee2b052121fc741553b8ac23c52
  | 6, 134 => 0x74153520ee2b08f149d054cee2b08214806741cf54cee2b06a149d05dd5f54d3c3b8ac74153464ee2b0a2149e47418054cee2b052741533b8ac24c52031d054cfa3b8ac2948f74153464ee2b052081f274153394ac23c0174153438ac2948f149d054cee2e8ac23c52741533b8ac23c520a9d054cee2b06a14801791d054cee2b06d149d1551533b8ac23c52
  | 6, 135 => 0x741533b8ac2888f14a05741523b8ac23c52745533b8ac2888f14800741543b8ac23c2074153408e52b08f149d054d1e3b8ac23c52741ab464ee2b08f149d06c17754cee2b0527c9d069d532b08f149534f1133b8ac23c52819d0554ee2b08f149d054ce02b0a723c52001d054d19380ac149d054cee2b08f14810741533b8ac28852009d064553394ac23c52
  | 6, 136 => 0x741b054d243b88f149d05995f54cee2b08f741533bcac23c52015d054cf02b08f148207416654cee23c681480074153444ac23c527415554cee2b08f149d058d3c3b8ac23c52741533b8ac200520b9d054cfa3b8ac23c13741b054d202b05204de4741533b8ac23c5474154480ee2b08f149d054d363e8ee2b08f741533b8ad2b08f149d054d493b8ac23c52
  | 6, 137 => 0x741533b8ac24878149fc741523b8ac23c52741403b8db2b08f149d054cee2b08f1484f741533b8bf2b08f105d054d2b3b8ac23c52741654f0ee2b08f149d0551533b8ac23c52741a754cac23c60149d254cee2b08f14840745533b8ac23c52101f2741533b8ac2405274153480ee2c8ac149d054d213b8ac1484974153438ac1805204dd069d7754cee2b052
  | 6, 138 => 0x741b054d2f2b08f085d054cf43b8ac23c52001d054cee2b060105d06c5533b8ac23c52001d054d193b8ac149d054cee2e0ac23c52741533b8ac23c520e1d04f0f22b08f1480b741b254cee2b08f149f2741533b8ac25c8f7418454cee318ac149d054cd92b08f148407418454cee2b052105d054cee2b08f1e4527418754cee23c52101d054d0e2b08f1480b
  | 6, 139 => 0x741534c4ee2b08f149d0611533e8ee2b08f741534bcfa2b08f149f2741533b8ac23c61001d054cee23c6814800741553b8ac23c527416c3b8ac23c60149d054cee364ac23c52769533b8ac23c5210000741533b8cc2b097745533b8cc2b08f149d054cee2b08f148407416654cee350ac23dda54d2f3b8ac23c52741533b8ac23c54005d06acfa3b8d72b08f
  | 6, 140 => 0x7418054cee2b05204dd054cfa3b8ac23c0b745534bcee2b08f149d0555023b8ac23c5274153380d42b08f149d054cee2b0aa23c5274155480ee2b08f149d054cee2b08f14851741553b8ac23c520c1da4f0ee2b08f1480b7415352cee2b080149d0550ee2b08f1482e745533b8ac23c5205606741533b8ac25c8f741c354cee2b08f149d0599533b8ac23c41
  | 6, 141 => 0x741533b8ac2948f105d054cee350ac23c217418854cee2b08f149d054cee2b09214820741a7611532b08f149d054d2f3b8ac248527418454cee2b052065d054cee2b08f194527416652cee2b08f149d0701533b8ac23c52741533b8ac23c8c149d0581533b8ac23c527c9d0615533b8ac23dd054d2f3b8ac23c52741533b8ac24052101d06c1534a8ac23c52
  | 6, 142 => 0x7415348cee2b08f149d054cee2b08f10440775d054cee2cc8f149d054d2f3c8ac23c52741533b8ac23c520a5d154cee2b0a623c527413c3b8ac23c5202dd05f17154cee2b08f775d054d2f4808f149d054d1f3b8ac23c52741543b8ac23c40005f8741403b8ac23c52741533b8ac1705204dd054cef2b09014801741ab490ee2b08f149d054d193b8ac23c52
  | 6, 143 => 0x741534d9243b88f149fc741533b8ac25c8f7415f54cee2b08f091f2741ad3b8ac23c52741533e8ee394ac23dd054cee2b0a114813001d06c1532b08a149d057d5a54cee2b08f741553b8ac23c520e9d0599533b8ac23c4d7c9d054d213b8ac23c00741533b8ac20852001d054d203b8ac105d04f0ee2b08f14837741533b8ac20852005d054cee358ac23c41
  | 6, 144 => 0x74166500ee2b08f149d054cee2e0ac23c21741533b8ac23c78085d054cee2b08f1a05274166514ee2b08f149d05fd5f54cee2b08f74153465133b8ac149d054cee338ac23c01741a754d202b08f149d0665533b8ac23c52741404bcee2b08f14a06741b03b8ac23c52741533b8ac2788f149da741533b8ac23c5474191598ee2b08f101d0599533b8ce2b08f
  | 6, 145 => 0x74191554ee2b08f149d054d193b8ac1483a7f1d054cee2b08f151dd741533b8ac25c8f741af54cee2b08f149d06fd533b8ac23c52741534b4ee2b08f149d054d203b8ac148407416554cee2b08f149d054cee2b08f1e052769533b8ac2a48f149d054cee2b08f1502e741533b8b22b08f149d06c1553b8ac23c52741533b8ac25c8f0e9d06457754cee2b052
  | 6, 146 => 0x741533b8ac23c52081bf6c1533b8ac23c52749533b8ac23c52081d054cee2b0a523c54775d06a9532b08f149d06c1532b08f1484d741b054cee2b08f09dd054cee310ac20052741533bcac2948f149dd741533bcac23c52741774f0ee2b05202df2741ad394ac23c52001d06ad2f2b08f149d054cee2b08f18021741533b8cc2b09723dd05dd5a54cee2b052
  | 6, 147 => 0x7418554cee330ac149d054cee23c611480b791d054cee2b099149d0679663b8ac23c52741b36c1533b8ac23dd05013c3b8ac23c52741533b8ac228520e9d054d503b8ac22852741533b8ac25c8f02dd06c1532b08f1a852791d054cef2b08f149d054cee2b0a923c52745533b8ac23c52081d054cee2b0801483a791d054cf22b08f14a06741533b8ac23c54
  | 6, 148 => 0x741534f10e2b08f149d054d2f3b8ac23c4e741533acac23c52081d0645533b8ac25c8f745d054cef2b08f149d06a9403b8ac23c52769533b8ac23c5208000741533b8ac23c41741a754cac23c520b9d0711533b8ac23c52741533b8d42b08f151d0540ee2b08f1480b741a254cee2b08f149d0605533b8ac20052819d054cee2b08f105fc75d533b8ac23c52
  | 6, 149 => 0x741533b8ac1e040005f2741533b8ac23c54741533b8d22b08f149d0645663b8d42b08f74153490ee23c52101d0649533b8ac23c52741534e8ee2b08f149d06c0ee2b08f150527415344cee2b05204dd0500ee2b08f148407416654cee2b08f085d0550ee2b08f14825741533b8ac2485202dd06c1534bcac23c5274153490ee2888f149d05b0ee2b0a523c52
  | 7, 0 => 0x791d054cee2b08f148047418454cee2b08f1483a74153480ee35cac23c527418454cee2b08f1484000000745533b8ac23c52741533b8c32b08f1483a791d054cee2b08f14824001d054cee2c8ac23c527418454cee2b08f1e052819d054cee2b0a223c527f1e4741533b8ac23c527416654cee2b08f14820741534f0ee2b08f14840745d054cee2b08f14801741533b8cc2b08f1480b741533b8d42b0a223c52
  | 7, 1 => 0x805d054d023b8ac23c52741534bcee2b08f1a852741534f0ee2b08f18052741533b8d42b08f14823791d054cee2b08f1483a7417754d3c3b8ac23c52001d054cee2e0ac23c52001d054cee2f0ac23c52001d054cee2e4ac23c52741533b8ac23c520e820741533b8d42b08f148137419154cee2b0a523c52741533b8cc2b0a523c52001d054cee2b08f14805741533b8ac2848f1482e001fc741b054cac23c52
  | 7, 2 => 0x7c9d054cee394ac23c52001d05dd534f0ee2b052791d054d203b8ac23c52001d054cee2b08f14841791d054cee2b0a223c52741533e8ee35cac23c527416654cee2b08f148307c9d054cee2b0a223c527418454cee2b08f14801819d0611533b8ac23c52001d0645533b8ac23c52775d054cee2b08f1480b741533b8ac23c520b81e7416654cee2b08f14848741534bcee2b08f14815741533b8bc2b08f1482e
  | 7, 3 => 0x741533b8ac23c5205413775d06c1533b8ac23c52001d054cfa3b8ac23c527f1d054cee2b0a523c527f1d054d503b8ac23c52001d054cee2b08f18452741533b8ac23c5209004741533b8ac23c78170527419154d2f3b8ac23c52001fc741533b8ac22852741534bcee2b08f14801741533b8d42b08f14824741533b8ac23c5210015741533b8d72b08f14820791d06c1533b8ac23c52741533b8d42b08f14801
  | 7, 4 => 0x791d054cee330ac23c52001d054cee2b08f148407418054cee2b08f1e052791d0599533b8ac23c52791d054cee2b08f148017419154cee2b08f148157419154cee2b08f14813001d054cee35cac23c52001d06e5533b8ac23c52819d054d3c3b8ac23c5274153485203b8ac23c52741533b8cc2b08f14840741533b8cc2b08f148047c9e4741533b8ac23c5200000741a754cac23c52741533b8ac23c601482e
  | 7, 5 => 0x741534bcee2b08f1482474153480ee2b08f1480b001d054d503b8ac23c52741533b8ac23c5a14813791d054cee2b08f14820741533b8ac2948f14801001d054d243b8ac23c5274153480ee2b08f14820815fc741533b8ac23c52775d054cee2b0a523c5200000741533b8ac20852001d06c1663b8ac23c52741533b8ac23c5205401001d054cee2b0a214813819d0599533b8ac23c52001d054cee2b08f14810
  | 7, 6 => 0x741533b8ac2948f148247a9d054cee330ac23c52741b054cee2b0a223c52001d0601533b8ac23c52001d054cee310ac23c52741b054cee2b08f14824741533b8ac23c5204c0b801fc741533b8ac23c52741533b8ac2948f14804805fc741533b8ac23c52741533b8d42b08f1480400000741533bcac23c52001d054cf53b8ac23c52001d054cee2b0a623c527415f54d3c3b8ac23c52741534f0ee2b08f1482e
  | 7, 7 => 0x791d054cee2b08f1480b741b054d2f3b8ac23c52001d054d0e2b08f18052775d054cee2b08f1483a001d06c1533b8ac23c52741534bcee2b0a523c52001d054cee30cac23c52001d057d534f0ee2b08f7a9dd741533b8ac23c52741533b8c42b08f14840741b054cee2b08f1483a001e4741533b8ac28852741533b8ac2848f14824001f2775533b8ac23c527416654cee2b08f1e0527f1d054d3c3b8ac23c52
  | 7, 8 => 0x819fc741533b8ac23c52741533b8ac2888f1483a001d0615533b8ac23c52001d054d2f3b8ac23c217416654cee330ac23c52775d0611533b8ac23c52001d054cee2b08f14823819d054cee2b0a923c52741533b8ac2948f14813741b954d023b8ac23c52741533b8ac23c6014840001d0595533b8ac23c52741533b8d42b0a523c527b1d054cee2b08f14820741b054cee35cac23c52001d054cee2b09023c52
  | 7, 9 => 0x741533b8ac23c520801300000741403b8ac23c52831fc741533b8ac23c52001d054cee2b08f148377416654cee2b08f1483a741b054cee2b08f14813741533b8ac23c5209015001f274153394ac23c527419d54cee350ac23c5200200741533b8ac23c527c9d054cee330ac23c52819d06c1533b8ac23c52741533b8ac23c5210001831d06c1533b8ac23c52741533b8ac23c60170527c9d054cee2b08f14820
  | 7, 10 => 0x74153408ee2b08f148157416654cee350ac23c52801d054d203b8ac23c52001d054cee2b08f17052001d054cee2b08f148077c9d054d3c3b8ac23c5200205741533b8ac23c52741b054cee2b08f1480b000007417754cee2b052001d054cee2b08f14804741533b8ac2888f14840825d0599533b8ac23c527f1d054cee2b08f1483a7f1d06c1533b8ac23c52001d054cee350ac20852741533b8ac23c781483a
  | 7, 11 => 0x741533b8ac2888f14824001d054cee2b09923c527f1d054d203b8ac23c52001d06c1532b08f14813741533b8d42b08f1482e7f1d0599533b8ac23c52819d054cee2b08f1483a819d054cee2b08f14820741533b8d42b08f14820001d054d3b3b8ac23c52741533b8ac23c5210007741b0611533b8ac23c52775d054cee2b08f14815741b054cee2b08f14804001d0719533b8ac23c5200209741533b8ac23c52
  | 7, 12 => 0x74153408ee2b08f148017f1d054cee330ac23c5200000741533b8ac20052001d054cee330ac1e052741533b8cc2b08f1483a001d154cee2b08f14801741534f0ee2b08f14801001ef741533b8ac23c52741533b8ac23c781482e741534a8ee2b0a523c52741b054cee2b08f14815741b054cee350ac23c52805d054cee2b0a223c527c9d0599533b8ac23c5274153408ee2b08f14849001d054cf22b08f1480b
  | 7, 13 => 0x1d054d453b8ac23c5274153490ee35cac23c52775d054cee2b08f14801001d054cee2b0a723c527416654cee2b0a223c52001d054d0e3b8ac23c52819d054d203b8ac23c52741533b8ac2888f1e052741534f0ee2b08f1e052741533c0ee2b08f14824000007418754cee23c527c9d054cee2b08f1483a791d0611533b8ac23c527c9d054cee2b08f148407419154cee2b08f1e052001d0599533b8ac23c52
  | 7, 14 => 0x791d054cee35cac23c52001d06c1534bcac23c5274153408ee2b08f1480b74153480ee2b08f148247416654cee2b08f148047f1d054cee2b08f14820741533b8cc2b08f148417416654cee2b08f14801741533b8ac23c5210002775d054d023b8ac23c52741534f0ee2b08f14815819d054cee2b08f23052741533b8d42b08f14840819d054cee2b08f1480b741534bcee2b08f1483774153408ee2b08f1483a
  | 7, 15 => 0x741533b8d42b08f1480b001d054cee2b08f1483b741533b8ac23c601480b741533b8ac23c520b801791d054cee2b08f148407c9d06c1533b8ac23c52001d054cee330ac23c41001d061d533b8ac23c52001d054cee2b08f1481c74153408ee2b08f148407c9d054cee2b08f200527416654cee2b08f1482e001d054cee2b08f18052001e0741533b8ac23c52001d054cee2b08f19c5274153464ee35cac23c52
  | 7, 16 => 0x775d054cee2b08f18052775d054cee2b08f1483b7418e54cee2b0a523c5274153480ee2b08f14813741533b8d72b08f14815819d054cee2b08f14813819f2741533b8ac23c527419154cee330ac23c52001d054cee2b08f14830775d054d3c3b8ac23c52791d054cee2b08f148157415554cee2b08f14820741533b8d72b08f14824001d061d534f0ee23c52001d054cee338ac23c52741533b8ac23c521003a
  | 7, 17 => 0x741533b8ac23c6014813741533f4ee2b08f1483a00206741b03b8ac23c52741b054d023b8ac23c52741b054d203b8ac23c52001d054cee2b09723c5274153480ee2b08f14815741534bcee350ac23c52001d054cee2b08f14c52001ea741533b8ac23c5274153480ee330ac23c52001d054cee2b07814840001dd7419154cee23c52001d1741533b8ac23c52001d054cee380ac23c52741533b8ac2948f1e052
  | 7, 18 => 0x1d054cee2b08f1481e741533b8cc2fcac23c527418454cee2b08f14832741533b8ac23c520b824769d054cee2b08f1480b001d054cee2b08f14849741533b8ac294a223c52741533b8ac25c8f1e0527f1d054cee2b08f14813001e1741533b8ac23c527416654cee2b08f14840001d054cee2fcac23c52001d7741533b8ac23c52001d054cee2b08f1482e741b054cee2b08f148017f1d054cee2b08f14801
  | 7, 19 => 0x741533b8d72b08f1e0527419154cee2b0a223c52741534f0ee2b08f14824791d054d023b8ac23c52001d054d193b8d72b052741534ed203b8ac23c527c9d054cee35cac23c527c9d054d4b3b8ac23c52741533b8ac23c5814815819d054cee330ac23c52741533b8ac2948f1483a741845c5533b8ac23c52001e4741533b8ac23c52741533b8ac23c520e8047c9d0611533b8ac23c527416654cee2b08f18052
  | 7, 20 => 0x1f2741533b8ac2005282606741533b8ac23c52001e4741533b8ac1e052001d054cee2b08f1b4527416654cee2b08f14815741533b8ac23c5204c1074184599533b8ac23c52741533b8cc2b08f180527419154cee2b08f1b4527419154d023b8ac23c527c9d054cee2b08f1481500000741533b8ac24852741534f0ee350ac23c52741533b8ac23c53148047419154cee2b08f1480b741533b8ac23c520540b
  | 7, 21 => 0x83206741533b8ac23c52001d06c0ee2b08f1480b7f1d054cee35cac23c527419154cee2b08f18052741534ed2f3b8ac23c52001d054cee318ac23c52001d054d203b8cc2b052831d0611533b8ac23c52741534bcee2b0a223c52001d06c1532b08f14820741533b8ac2948f17052751d054cee2b08f1805275dd054cee2b08f14840001d054cf23b8ac23c52741533c0ee2b08f14815791dd741533b8ac23c52
  | 7, 22 => 0x775d054cee330ac23c5274166569533b8ac23c527c9d054cee2b0a623c52741533b8d72b08f14840819d054cee2b08f148157f1d0611533b8ac23c527416654cee2b08f1480c741533b8ac23c7814804001da741533b8ac23c527419154cee2b08f14804001d054cee2b08f14824000007415f54cee2b08f741533b8d6330ac23c52741533b8ac23c5204c01741533b8ac23c520b820001dd741533b8ac23c52
  | 7, 23 => 0x741533b8d72b08f14801001d4741533b8ac23c52001d054d013b8ac23c52741533b8ac2408f14801805f2741533b8ac23c5274153478ee2b08f1e052741533b8ac2888f14815741533b8ac23c6014815741cf6c1533b8ac23c52775d054d403b8ac23c5274185599533b8ac23c52001d05993c3b8ac23c52001d054cee2b09014801741534f0ee2b08f148137c9d054d023b8ac23c52001d054cee2ccac23c52
  | 7, 24 => 0x819d054d023b8ac23c52741533b8ac23c52090207f1d054cee2b08f14815001d054cee2b08f1480d741533b8ac2948f14815741534ecee330ac23c527f1d054cee350ac23c52001d054cee2b08f1483a741533b8cc2b08f1e05200206741533b8ac23c52001d06ad533b8ac23c52001d054d2f480ac23c52741533b8ac2948f1480b7c9d054cee2b08f148247416e54cee2b08f18052741534bd023b8ac23c52
  | 7, 25 => 0x74153408ee2b08f14833791d054d3c3b8ac23c52001d054cee2b08f14826741c6611533b8ac23c520000074153438ac23c52741533b8d62b0a223c52001d05dd533b8ac23c52741533b8ac23c5204c04741534f0ee2b08f14804741533b8b92b08f14824741534bcee2b08f1480b7419154cee2b08f1483a741533b8ac23c520b8100020c741533b8ac23c52785d054cee2b08f148150020b741533b8ac23c52
  | 7, 26 => 0x7c9d054cee2b08f14813781d054cee2b08f14813001e4741533b8ac18052001d054cee2b08f14825001d054d1e3b8ac23c52741534bcee2b08f14840741534bcee35cac23c527419154cee2b08f1482e001d054cee330ac28852741533b8ac23c5202c04001d0599533b8d42b08f001d055d533b8ac23c527416654d3c3b8ac23c52741533b8cc2b08f14815741533b8ac23c541480b741b054cee2b08f18052
  | 7, 27 => 0x1d054cee330ac18052741533b8d72b08f14804741533b8ac23c520e8247c9d054d203b8ac23c5200000741533b8ac25c8f001d054cee2b08f1480274153484ee2b0a223c52001d0619533b8ac23c52001f9741533b8ac23c5274153485023b8ac23c52819e4741533b8ac23c5200201741533b8ac23c52791d054d2f3b8ac23c52741533b8ac23c520e813001d054cee2b08f22852001d0554ee2b08f14820
  | 7, 28 => 0x1d054cee394ac23c527418454cee2b08f14815741533b8c62b0a523c52801e4741533b8ac23c527f1d054d023b8ac23c52805e4741533b8ac23c52741b054cee2b08f1482074153408ee2b08f148247418454d023b8ac23c52741533b8ac23c521002e001d054cee36cac23c5200000741533b8ac23c21741533b8ac2888f18452001fc741533b8ac23c52001d054cee358ac23c52741534bcee330ac23c52
  | 7, 29 => 0x74153408ee35cac23c52741533b8ac23c7814815819d054cee2b08f1484f741533b8ac23c521000482e06741533b8ac23c527c9d054cee2b08f1480b741533b8d42b08f14815001d054cd72b08f14813001d054cee2b08f16852001d0599533b8ac23c20001f8741533b8ac23c527419154d203b8ac23c52741533b8cc2b08f14824001d054cee2b08f1484d001e474153480ee2b052001d054cee2b08f1482c
  | 7, 30 => 0x741534bcee2b08f1482100000741533b8ac23c52741b054cee2b08f1e052001f2741533b8ac23c5274153404ee2b08f14840741533b8d72b0a223c52741534f12f3b8ac23c52791d054cee380ac23c52791d054cee2b08f14813741533b8ac23c520b80b001da54cee2b08f1480b001d0551533b8ac23c527f1dd741533b8ac23c52741533b8b22b08f14813001d054d023b8ac23c52741533b8d42b08f20852
  | 7, 31 => 0x1d0611533b8ac148137416654d023b8ac23c52001d054d2a3b8ac23c52741534bcee2b08f18052001d054cee2b08f14831001ec741533b8ac23c5200000741543b8ac23c52741533b8ac23c5201001741534f0ee2b08f1483a001d054cee2b08f14815741533b8ac23c5208002741b054cee330ac23c52001f2741533b8ac2888f7416654cee2b08f148137418454cee2b08f14820741533b8d72b08f1482e
  | 7, 32 => 0x1d054cfa3b8d72b08f741533b8cc2b08f1482e741533b8d72b08f14813741b0645533b8ac23c52791d054cee2b0a723c52741533b8cc2b08f14813775d054cee2b08f14813741b054cee2b08f14840741533b8ac23c520b81374153480ee350ac23c52001d054d2f3b8ac1a8527f1d054cee2b08f1480b001d054cee2b08f14833741533b8ac23c7818052741533b8c32b08f1e052741533b8cc2b0a223c52
  | 7, 33 => 0x741534bcee2b08f1e052741533b8ac23c6014804741533b8ac23c520b815001d054cee2b08f1f0527419d599533b8ac23c52741533b8d42b08f1483a7418454cee2b08f1482e7416654cee2b0a523c52741534f0ee35cac23c52001d054cee2b08f10001741533b8cc2b08f1481c741533b8ac2948f1482e741533b8ac23c5205410001d05c5533b8ac23c52001d0675533b8ac23c52741533b8ac23c7814801
  | 7, 34 => 0x741533b8d42b08f18052741533b8ac2888f148017419d611533b8ac23c52001d054cee2b08f14848741cf645533b8ac23c527a9e4741533b8ac23c52741533b8ac23c5202c01741533b8ac23c5209013001d054d203b8ac148407419154d3c3b8ac23c52741533b8ac23c781481374153480ee2b08f14833819dd741533b8ac23c52741534f0ee330ac23c5274153408ee2b08f14805775d054cee36cac23c52
  | 7, 35 => 0x1d054cd72b08f14820815d054d2f3b8ac23c52741533b8ac23c5208001001d0645663b8ac23c5274153480ee2b08f1485174185611533b8ac23c52741533b8ac23c78148247415754cee2b08f14804001d054cee2b06014813001d057d533b8ac23c52819d054d2f3b8ac23c5274153408f53b8ac23c52741534ed023b8ac23c52741533b8ac2888f14813741533b8ac2848f148207418754d3c3b8ac23c52
  | 7, 36 => 0x741533b8ac23c520e82e7418554cee2b0a223c52741c66c1533b8ac23c52001d054cee2b08f1480c741534f1023b8ac23c52775d054d203b8ac23c52001d054d3c3b8ac23c527f1d054d2f3b8ac23c527c9dd741533b8ac23c52741533b8ac23c520800b001d054cee2b08f1e052741534ecee350ac23c5200000741533b8ac24052741534bd233b8ac23c52775d0645533b8ac23c52001d054cee2b08f14801
  | 7, 37 => 0x741533b8ac23c5204c0274153480ee2b0a223c52741533b8ac23c520900b001d069d534f0ac23c52001d054cee2b08f148327418454cee350ac23c527415954cee2b08f14813741533b8cc2b08f14801001d054cee2b060148407416354cee2b08f1483a741533b8d7330ac23c52741b96c1533b8ac23c52791d0645533b8ac23c52001d054cee2b08f1500b001d054d2f35cac23c52001d054cee2b08f14820
  | 7, 38 => 0x741ab3b8ac23c52741534bcee2b08f148207418454cee2b08f148517419d645533b8ac23c5200000741533c8ac23c527419154cee2b08f14820741534bd203b8ac23c527419154cee2b08f14825741533c8ee2b08f1480b7419154cee2b08f14824001e474153380ac23c52001d04f0ee2b08f1480b001d054cee2b08f14819741533b8cc2b08f14820741533b8ac23c5210020001d054cee2b08f14821
  | 7, 39 => 0x741533b8b82b08f14820819d054cee2b08f14840001d054cee2b08f1505274153408ee2b08f148207416554cee2b08f148407418454d3c3b8ac23c52001d054d2f3b8ac23c52001d054cef3b8ac23c52819d054cee2b08f1e052741534f0ee2b08f148200000074153394ac23c52001d054d193b8ac23c52819d054cee2b0a523c52741533b8ac23c5208004791d054cee350ac23c52741533b8ac23c7814820
  | 7, 40 => 0x775d054cee2b08f14804741533b8d7350ac23c52741533b8ac23c5208015001d054cee2b078148137418454cee2b0a223c527f1d054cee2b08f14840741533b8d4330ac23c52001d06acee35cac23c52741533b8ac23c5210024741534bcee2b08f1481374191599533b8ac23c5274153438ee2b08f180527c9d054d2f3b8ac23c5200000741533b8ac1a852741533b8ac2488f1480b74153408ee330ac23c52
  | 7, 41 => 0x741553b8ac23c52001d0611533b8cc2b052001d069d533b8ac23c52741534f1203b8ac23c527f1d054cee2b08f2285200000741533e8ee2b08f7416654cee2b08f14824741533b8ac23c521000b7f1d054cee2b08f1e052001f27416654cee2b08f7f1d054cee2b08f1482e001d054cee2b08f16052001d054cee2b08f08001741533b8ac2888f18052741533b8ac2888f1482e001d054cee2b0a123c52
  | 7, 42 => 0x74153408ee2b08f1e052751d054cee2b08f14804775d054d2f3b8ac23c52819d054cee2b08f1482e819d054cee3acac23c52001d054d403b8ac23c52001d054cef2b08f14801001d054cee2b08f20052741533b8d72b08f18052741b054cee2b0a523c5274153408ee2b08f14804775d054cee2b08f14840775d054cee350ac23c5274153408ee2b0a223c52741533b8d42b08f1482c001f2741533b8ac23c01
  | 7, 43 => 0x1d0565533b8ac23c52741533b8ac23c520901e741533b8ac23c5205404741534f0ee2b0a523c527418454d203b8ac23c527f1d054cee2b0a723c52001d054cee2b0921480b7418454cee2b08f148047419d54cee330ac23c5274191619533b8ac23c52741533b8ac2948f14820741533b8d72b08f1483a7419154cee2b08f14801001d058d533b8ac23c52001d054cee2b0a214840741533b8ac23c6014801
  | 7, 44 => 0x741534bcee2b08f1482e001d0569533b8ac23c5274153480ee2b08f1482e741533b8ac23c6014824741533b8ce2b0a523c5200000741533b8ac23c54001d0611533b8ac14840001d054cee2b08f1480b001d0679533b8ac23c52741533b8ac2888f14833001d054d233b8ac23c5274153480ee2b08f1e0527bdd054cee2b08f14824741533b8ac23c52090017416654d203b8ac23c52741533b8d42b08f1e052
  | 7, 45 => 0x1d054cee2b08f1484f7c9d0645533b8ac23c52741533b8ac23c520801e741533b8ac23c781480b741533b8ac23c6014820819d054cee350ac23c52741533b8b32b08f1481574153481133b8ac23c52819d054cee2b08f180527418454cee35cac23c52741b0679533b8ac23c5274153480ee2b08f14840001e47418454cee2b0527c9d054cee2b08f1e0527f1d054cee2b08f180520000074153380ac23c52
  | 7, 46 => 0x1d073d533b8ac23c52741533b8ac2948f14840741533b8ac23c521001374153480ee2b08f14801741ab54cee35cac23c52001d054cee2b08f23052741b054cee2b08f14826741533b8ac2648f180527f1d054cee2b08f14824741533b8ac23c601483a819d0645533b8ac23c52819d054cee2b08f14824001f274153408ee2b08f74153481023b8ac23c52001d054cf03b8ac23c52001d054cee2b0a223c52
  | 7, 47 => 0x741b054d3c3b8ac23c52001d0639533b8ac23c52741533b8ac23c520e8157418454cee2b0a523c52001d0611533b8ac23c527e1f2741533b8ac23c52001d054d2f408ac23c52741533b8ac2888f148327c9d054cee2b08f18052001d054d243b8d723c52001d054cee2b08f2085274191611533b8ac23c527f1d0645533b8ac23c52741533b8ac23c7814840001d054d203b8ac14813791d054cee2b08f1482e
  | 7, 48 => 0x1d0555533b8ac23c52001d054cee2b09223c52775d054cee2b08f1482400000741533b8ac22852791d054cee2b0a523c52001d054cee2b0a923c527418454d2f3b8ac23c52741533b8ac23c520e801791d054cee2b08f1e0527416654cee35cac23c52001d054d213b8ac23c527418454cee2b08f148247c9d054cee2b08f148017418454cee330ac23c527415454cee2b08f14801741a754d3c3b8ac23c52
  | 7, 49 => 0x1d054cee2b08f14813741533b8ac23c5209007819d054cee2b08f14801741533bcee2b08f14801741533b8ac2888f148207418454cee2b08f14813741534f0ee2b08f1480b001d054cee3acac23c527c9d054cee2b08f1482e82dd0645533b8ac23c52001d054cee2b08f1485174153408ee2b08f18052001d054cee350ac23c5274153408ee2b08f148137e1d054cee350ac23c52741b9599533b8ac23c52
  | 7, 50 => 0x741533b8ac2888f14804001d054cee2b0a523c52741b054cee2b08f14819001d054cfd3b8ac23c527419154cee350ac23c5200000741533b8ac23c41741b0599533b8ac23c52741533b8d6350ac23c527e1dd741533b8ac23c52001d05b9533b8ac23c520000074153490ee23c527f1f2741533b8ac23c5274153408ee350ac23c527c9d054cee2b08f148047418454cee2b08f1480b74153408ee2b08f1482e
  | 7, 51 => 0x825f2741533b8ac23c52741cf54d2f3b8ac23c52775d054cee2b08f1e05274153480ee2b08f1483a741533b8d72b0a523c52775d054cee2b0a223c52741533b8ac23c581482e001dd741403b8ac23c527c9d054cee350ac23c5200206775533b8ac23c527416654d2f3b8ac23c52001d0599533b8ac23c40741534bcee2b08f14804741533b8ac2948f180527418454cee2b08f1805274153480ee2b0a523c52
  | 7, 52 => 0x7f1d054cee2b08f1484d001dd741534bcee23c52001d054cee330ac23c52775d054cee35cac23c527418454cee2b08f19c52001d054cee2b08f1a852001d054cee2b09723c78791d054d453b8ac23c5274153480ee2b08f14804819d054cee2b08f14804741533b8d72b08f1480b775d0599533b8ac23c52741534f0ee2b0a223c52791d054cee2b08f18052741533b8ac23c520e80b7416654cee2b08f1480b
  | 7, 53 => 0x775d054cee2b08f14820001d054d133b8ac23c52001d054d4b3b8ac23c5274153408ee2b0a523c52001d0550ee2b08f14801741b054cee2b08f1482e7419154cee2b08f14840741534bcee2b08f1483a74153480ee2b08f18052741c654d203b8ac23c52815dd741533b8ac23c52775d054cee2b08f1482e775d054cee2b08f1f0527419154cee2b08f14831741533b8d42fcac23c527c9d054cee2b0a523c52
  | 7, 54 => 0x74153464ee2b05282ddd741533b8ac23c52741533b8ac23c52054077f1d054cee2b08f14804819d054cee35cac23c52001d054d203b8ac23c52831e4741533b8ac23c5200000769533b8ac23c52741b054cee2b08f1480d741533b8ac23c520b804741533b8ac2888f1480b7419154cee35cac23c527e5d054cee2b08f1482e7f1d054cee2b0a223c52
  | 8, 0 => 0x741b054cee2b08f14800001d054cee330ac23c5200000741533b8ac23c520e800001dd741533b8ac23c5200000741533b8ac23c5204c00001d054d2f3b8ac23c5200000741533b8ac23c5200400001d054cee2b08f18052000007416654cee2b08f14800001d054cee2b08f1481500000741533b8ac23c5201000001d054cee350ac23c5200000741533b8ac23c5210000001d054cee2b08f1482e000007419154cee2b08f14800001d054cee2b08f14820
  | 8, 1 => 0x1d0611533b8ac23c5200000741533b8ac2948f14800001d054cee2b08f1e05200000001d054cee2b08f14800001d054d203b8ac23c5200000741533b8ac23c5209000001d054d3c3b8ac23c5200000741533b8ac23c5202c00001f2741533b8ac23c5200000791d054cee2b08f14800001d054cee2b0a223c5200000819d054cee2b08f14800001d054cee35cac23c520000074153408ee2b08f14800001fc741533b8ac23c52
  | 9, 0 => 0x741533b8ac23c52
  | _, _ => 0
private def shifts : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x21000000004001f000400000001900c0000001017000000002c00000980000010008000034000000805000600e0000000000000
  | 4, 1 => 0xa07e00001f000600103c01c80d4003031001c00a00102e000000000002d000000000002b00000a40480230000000044
  | 4, 2 => 0x80001b400006c03501a40d000000000000000000320006000063000c18800706102b812c09400000040000000490230104080
  | 4, 3 => 0x44000010c0850418000104081000000000108003f01f400007c000c00000000183d01dc00100003a81c40e0003800000a000
  | 4, 4 => 0x4000003000051801a0000000508280000000000000013800c802c26c000002802426800009900040160010950498248000
  | 4, 5 => 0x57800200300000002b800100000142b4000000000001a1580ab05502a4000
  | 5, 0 => 0x280b800002c000800005400000080040500260000090000022000800004001e000000000000000000700340030090038002008
  | 5, 1 => 0x15800205000000000020010000128000000000810800200700000f8000000001800000003a01b00d00000320008004000001
  | 5, 2 => 0x500004000000000800000009e00000001380000490000114078000800000206c00001a80cc00003201780b80580038000000000
  | 5, 3 => 0x7803b80000ec0000338000003066000000000006400000000c60008004000001000000018400100002f81740b800002b8158001
  | 5, 4 => 0x8004002009001849023c0030008004000000000800400011c0000468000001089043821800008003f81f000007a000c006005
  | 5, 5 => 0x40000010bb05b82d800300005a000000000085602940000a004e8270001098000025c00309400000020000930004002001
  | 5, 6 => 0x600000006b00021a60d00004000005001800033c19c000000c3340000cc064000a17e000800001200300005f02f0000
  | 5, 7 => 0xe900043a01ce0e5000000e0000008720384009000070037c00000000000000000de000000000000006c83600000d70000002000
  | 5, 8 => 0x10c0024000003000800000200110b000c424210002883800000010600000061fc0fd07a83c800000007883ac0000018750002001
  | 5, 9 => 0x4000001000894800223c000000000023000080040000001150000444220000000c00000100188780000010000870000000
  | 5, 10 => 0x153002c0000001520a8800028e0000a10002000000800400228200089f800027400000044e4001137000c4d8005000899800225e
  | 5, 11 => 0x1c60c00018000345fc0011780bb85d00031700b78006005165001400000100280040022b200280000000000000ab800a000
  | 5, 12 => 0x38e100000001b30d906c40001ad0d5000a35200080000020001a80d1867c00119e0ce865c31c00280000003080000000000000
  | 5, 13 => 0x1fb00007e83e80038f987b80001ea00000003d00018f107783ba0000ee00023b61d50e9872839000000000000001c50e20000000
  | 5, 14 => 0x215000400e00021410988400000019060000000000002400640c000102000200020200040000001ff00000000001fe00040003f8
  | 5, 15 => 0x220000c878001000000400243a21c10d80000010000004864430000800400200000010b800a00321600000000000018000002001
  | 5, 16 => 0x2921090400000011f000000323811788ac454000112802a000001801c890000001800088c44400000000000000000000002001
  | 5, 17 => 0x800097c00100180000004b42540000934001000925892800100000000004920009240918000000800000048a002800401a000
  | 5, 18 => 0x27b00049e84e2000000400000700000009c04d6000001c0024d4267002400601526613289900000000000000001000001c98c000
  | 5, 19 => 0x1400051c0001468a2c00000094500000000000004a1c000000800000000d000000400050a0018024a0c0012820000a044f8
  | 5, 20 => 0x2ba002400200300000000000002b9000c0000092ae156000000000015580000150001528006005000000000054829e14e0a60000
  | 5, 21 => 0x16a00005962c8001c00658e0058000b180032c51620b08003000160000001d00000000000002be15e80000002bc0000000000
  | 5, 22 => 0x2f6001c0000130000000bcc0000001758ba80032e900000005d02e116d00005b0000800cb5c00000380000165ac0000000000000
  | 5, 23 => 0x3140000c4c6240008000002001311187000000030d1858000612306000000060a0000000c100000019818c040002fb0000be85ee
  | 5, 24 => 0x19998cc865a0000014006658000002ccac007000800000a652325192000000331d0000000638000004c0006360008000c6062a
  | 5, 25 => 0x34f1a70d306920008000000001000005c0000003471a200000003431a10000000000000c0000000000000d0067a00019c8000670
  | 5, 26 => 0x35c000001e00000080000166b635a0064d60000000800000001100080000000000028004d580000001aa0d480003500000000000
  | 5, 27 => 0x36d1b600026d6001800400000000000000000003691b38000000366000c0026c4361000c000000000000000a6c00008000d7c000
  | 5, 28 => 0x1c68e2c0000001c5000000038900000020000028000000708000800000070400b9c08df80010001be0de00033771b78db8000
  | 5, 29 => 0x2800001e77800000000127763ba00000167723b0002cebc0000000000ea4000398001ce4c0050001c900167220008000e3800f
  | 5, 30 => 0x50089e9801a0013d20000f4479c0009e68f300003cb1e50000000000000000a7920018000f200003c61e20f0c000
  | 5, 31 => 0x1800cfa40003e700000220053e600040000000039f28f88000000001401a0003e11ec80000003d60004f547a80000000000007
  | 5, 32 => 0x1a0000069fb8000000000000000a00000b9fb000e00100080000067e60069f800020003ee001c0000033ed0000fa8000
  | 5, 33 => 0x414000000200700000450480000000005028000000000403600d015800d02400d4062010ff87fa0008000ff00000029fd8fe0001
  | 5, 34 => 0x2800000200000000550f487800021d800086a000001400085e000215801e85200020f800e83c41a000c01a000002a0c8012011
  | 5, 35 => 0x23e91b88ba000800400000145522a001e000002a29001e000000800001600045100011300000000000032000009800001e000
  | 5, 36 => 0x4ad0000002956000252000094600000000000000002501270003001800000091c000001d234027000000523001148b23f91f8007
  | 5, 37 => 0x5800c00099a4cc0000000000000000132098a4c0000d2f89784b8000000a0004b625a800200000025a000e966016a590000000
  | 5, 38 => 0x13ac0004e800000000004e300000000034e00024022000000811400a003000a6e800a000002802536c9ae4ce004c002000
  | 5, 39 => 0xa40000004ee0000000000000000000200000000040029da
  | 6, 0 => 0x600000d800002a000001800003200000000000000000018000016000000000000000000f00000160000000000016000
  | 6, 1 => 0x8000002000002800000200003d000000a00003c000000a0000260000000000025000000200000000000680000150000002000
  | 6, 2 => 0x1800000200007f0000140000001800008e000000000000000004d00000060000000000110000040000000600003e0000002000
  | 6, 3 => 0x800002600000280002640000038000244000081000000200000480000020000800000012000017800000a000000000000e000
  | 6, 4 => 0x800000e0000e1000002600003580000060000058000016000003800001a0000d3000000a00000280002fc00000180002d4000
  | 6, 5 => 0x180000020000000000002000009800000e00000f8000002000001800000a000000000000600000e800002a0000e20000012000
  | 6, 6 => 0x1800001a00001580000020000098000440000000000002a000109000041c0000ff00003ec0000f700000000000000000002000
  | 6, 7 => 0x800000a0001230000478000001800002a000119000000e000000800000a000116000000a00000280004500000000000006000
  | 6, 8 => 0x14c000000e000143000000a000001800000e0000000000002000003800000200014200004e000000b8000490000002800001a000
  | 6, 9 => 0x580000020000108000016000000800000e000000800001a000003800054c000150000053c000000000000200000d8000538000
  | 6, 10 => 0x1780000d600017e00005f400017c00005e40000048000000000000000000e00017800005dc0001690000594000163000000a000
  | 6, 11 => 0x60000000000006000000000064400018f000062c0000028000620000018800001a00000a80000060000018000006000
  | 6, 12 => 0x80000220000000000002000000000000000019c000000a000000000001a000000000000600000b800001e000000000066c000
  | 6, 13 => 0x800001a0001bf00006d000000480000060001b300000020001ae000002e00000080006b40001a100000120000000000674000
  | 6, 14 => 0x1c600000260001c0000000a000002800000600000000000060000000000002000002800000200000a80000020000208000000000
  | 6, 15 => 0x8000da4000041800002e0000168000d5800022c000076800000000000060001cc00000020001cb000000a0000000000002000
  | 6, 16 => 0xd800000200000f8000022000005800000a000002800000200000a800000200036e0000db400000380000000000028000002000
  | 6, 17 => 0x800000a000006800000a0000058000dd80000000000dd40000078000dc400000000000060000018000012000370000000e000
  | 6, 18 => 0x80000000003850000022000008800003200037d0000016000003800000e00037c000000200037800000160000000000012000
  | 6, 19 => 0x1800001200038e000001e00000780000520000000000e300003890000016000000800000600000000000ae0000118000006000
  | 6, 20 => 0x8000e58000000000000e000395000001e000000000008e0000258000000000000000000200000480000120003910000002000
  | 6, 21 => 0x3a90000002000000000000e0003a80000e9c000000000000e00000000000020000000000e900003a20000e8400039b000001a000
  | 6, 22 => 0x3b70000ec80003b0000008a00001f800003a000000000000a0003ac00000220000000000eac0003aa0000002000000000005e000
  | 6, 23 => 0x38000f100003c30000032000000000001a00000000000a60003c1000003a0003b9000006a000008800000e0000000000002000
  | 6, 24 => 0x3cb00000060003ca00000be0003c8000001200000000000060003c60000006000000000003600000080000260000000000026000
  | 6, 25 => 0x18000006000000000000200000080000020003d2000002e0000088000f4400000080000020003cd000003a0003cc0000000000
  | 6, 26 => 0x3df00000060003d90000000000001800000600000000000420003d8000002e000000000000000000e800000e0000018000f4c000
  | 6, 27 => 0x200000000000000000008000006000001800001e0003e200000000000000000036000007800000e0000000000f84000
  | 6, 28 => 0x800000e0003ea000000e000000000000200000680000160000018000fa40003e800000520003e70000f940000000000026000
  | 6, 29 => 0x416000001a000001800000600041000010300000000000092000405000100c00040200010040003eb0000000000009800002e000
  | 6, 30 => 0x422000000e000000000108400041f000002e000000000004a00001a800107800041d00010680004180000000000417000001e000
  | 6, 31 => 0x2000000000000000000d8000012000446000000a000000800000200044200010f400000080010e00004370000016000
  | 6, 32 => 0x80011a400000b800000600045a0000000000014800116000044f000001200044e0000000000002800000600044700000f6000
  | 6, 33 => 0x48f00000a200048b000001600048800012140000228000002000001800000200047d000001600047800000260000000000022000
  | 6, 34 => 0x4a1000001200000f800002a00000080000020004970000042000004800124c000000000002a0004900000000000000000000e000
  | 6, 35 => 0xd800001200000280012d0000000800001600000080000ba0004a8000000a0000000000006000000000002e00000d8000002000
  | 6, 36 => 0x4e80013bc00000280000420004ec0000002000000000000e00000000013ac000010800001a0004ea000003e0004c200012d8000
  | 6, 37 => 0x18000006000011800146000001a800008e0000078000076000512000142400050300013ec00000080013dc0004f500013d0000
  | 6, 38 => 0x9800159c0005560000062000004800000200055200014d000052a000000a000000000004600000780014a40000000000002000
  | 6, 39 => 0x760000008000002000000800003600057c00000020000000000022000000800000200002280015d40000000000006000
  | 6, 40 => 0x5990001660000597000000e000596000000600058a000000600000000000020000000000046000000000000e0000000000006000
  | 6, 41 => 0x5a2000001e0005a1000008a0005a0000000000001480000060000108000006000002800000a00000000000660000000000002000
  | 6, 42 => 0x5aa000000a000000000169c000000000001e0005a6000000e0005a500000020000bd800000200000000000520000278000012000
  | 6, 43 => 0x5c6000002a000013800171400000680000260005b8000004200000a800002e00000c800008e0005ae00016b00005ab00000c6000
  | 6, 44 => 0x280000020000008000016000000000006e0005e2000000a000008800178400003d800000200000000000220000000000002000
  | 6, 45 => 0x880000020000000000022000000000000000000000017bc000000000012e0005ed00017ac0005e800017900000000000002000
  | 6, 46 => 0x8000002000000000000200000080017d00000000000000000044800000000001980000320005f300000000000078000092000
  | 6, 47 => 0x22000605000003600060400000260000000000036000003800180c0005fe000004a000000000000000000000017d4000
  | 6, 48 => 0x88000096000609000002e000001800000a00000000000220000a6800008600060800000000000048001818000000000000e000
  | 6, 49 => 0x61100000b600060d000004e0000da800000e00060a0000002000000800003a00000b800006200007e800044a00002d800000a000
  | 6, 50 => 0x61900000160000138000016000003800002e000006800009e000011800000e000005800000200000000000620006140000006000
  | 6, 51 => 0xb08000012000000000011200061f000000600001080002aa000003800003600061b0000006000006800020a00000000000be000
  | 6, 52 => 0xf98000006000095800000e0000ac800000a00000a800000200000d80000720000ce800000200000e8000006000630000000e000
  | 6, 53 => 0x68000002000000000000600063b00018e80000d480018e40000108000002000006800000200000b8000082000000000001e000
  | 6, 54 => 0xf8800000000007e800190400000080018fc0000000000286000002800001200063e0000000000002800003e000000000005e000
  | 6, 55 => 0x28000002000000000000e00003c8000006000650000001a00001e80000060000000000012000643000001e00004b800000a000
  | 6, 56 => 0x8000006000669000000200000000000be0006610000686000009800001e000010800000600065c00000000000000000002000
  | 6, 57 => 0x6800001a000021800000a0000018001a1000066f000002a00066e00019b40000288000002000008800000200000a800051e000
  | 6, 58 => 0x38000072000690000008e00001a80001f600000000000160000000001a34000002800001a00000b800002a0000048000576000
  | 6, 59 => 0x3f800003e00000000000000006b90001aa00006a7000000e0000000000000000699000001600069600000060000000001a4c000
  | 6, 60 => 0xb800000e00000580000020006de0001b000006be00000620006bb0000002000000000036a0000008000000000001800004e000
  | 6, 61 => 0x7540001d2c00000980000060007460001c64000063800000a000002800000a0007120001c140000000001bc00006e4000000a000
  | 6, 62 => 0x168001d7400075b0001d6800001c8000052000000000008600007a8000000000018800001200002080000060000000001d60000
  | 6, 63 => 0x18001df000077b0000002000000000005a0000af800001600077100000020007700001d940007630001d7c000000000002e000
  | 6, 64 => 0x800001e0000000001e68000000000000600079900000020000018001e6000078000000d6000010800000000077e000004e000
  | 6, 65 => 0x480000020007b70001ed80007b1000009600010c80000000007ad000016600079c00000000000288001e6c0000000000006000
  | 6, 66 => 0x2b80000020007c500003720000018000002000001800000000001980000000007c3000000600011c80000320000088000002000
  | 6, 67 => 0x3800000e0000348000006000013800049a000000000002e0000038000056000004800012e00000e80000020007c70000032000
  | 6, 68 => 0x78000242000000000000e00001b80020340007e40001f300000048000006000000000037600002a800013a0000098000002000
  | 6, 69 => 0x2800000200081b0000006000001800009600000000020680000008000002000010800013200000000000420000fc80004ee000
  | 6, 70 => 0x169800219c000862000021a000114800000200000000000560008580000112000000000067e000003800038e0008380000086000
  | 6, 71 => 0x4480023200008c3000000a0008b600001c600004f800002600000880022b8000022800002a00009780022940000108000232000
  | 6, 72 => 0x3d800245c000910000004e00003280000be00000000023980008e4000050a0008e100023540008d400000000008ca0002324000
  | 6, 73 => 0x94e000007a000000000047e00000780024a40009270000016000000000000e000020800000200000080000520000000000002000
  | 6, 74 => 0x508002570000958000004e0000000000002000000000055a000000000255800011a800000a00000000002a2000000000042a000
  | 7, 0 => 0x11007800200000c0000002001000801c0020010000004000000000000400200100b000400a01000080380000000000028010003
  | 7, 1 => 0x35000000000000001800b8001000015800e04e001800000604c0240000000001000811000204201f00b80540280000098000009
  | 7, 2 => 0x800000200506000001740b2055000000000700280001440a004f024010c084001820001207603a000000200100081b0000001
  | 7, 3 => 0x800c20800000080041fc0fc00080041e0001075000400000100080001b80d8065000c00200006400000000c20000000000007
  | 7, 4 => 0x42bc00100280042b01520a8053827c000000000000213a00004d000a13200004b800000100004b025411e0880428210106
  | 7, 5 => 0xce065000a000003864001200000006300001860c20000300001000000400000000005e00061680000004000001000800c2c8160
  | 7, 6 => 0x80003741b4000800435c0050000000000000000005c35800500000003541a6000800034800000000140021a2000868033c001
  | 7, 7 => 0x7c001200100000040001ea0f407900060000ee000000200b0ed00003a4000000801400000300487183881be00180140001bc
  | 7, 8 => 0x103002440800000080004001fe000002c0000000fb00000001f20000000002000000000c0000010000000000000
  | 7, 9 => 0x150091848400012008e800600000c800000222e0000004454001114089800622400088780000050008848000007001800042020c
  | 7, 10 => 0x1970cb00020000038c9864431200000000000010000c100002f617a000002a2ee0008b380002a81530000006001000000c0002a2
  | 7, 11 => 0xd886bc00300000006940010018004000003000000068c34419f00000020000000cf000000100080000000000028014664000
  | 7, 12 => 0x40023b2000007475c001007800000a0070000eb00003a80000e980003801be0de80000001bc00000000010000d98002001
  | 7, 13 => 0x8080001f9000400e00100280007ac0001e700007983c81e30f1078000100280000000001dd0ee0036000008800c0023b6
  | 7, 14 => 0x20012231108874011000000086c000000000400200521a0000002000214109800042201980148340030000004824000
  | 7, 15 => 0x600024a124800a000000000491c48c242000400047c00191d000000000011b88d800900011a800045a003800000e456
  | 7, 16 => 0x7802400a4ba00012e00004b0257000095400b24f000c00049c000000400049a000126092c00100000000000000000000000000
  | 7, 17 => 0x134000e4ce00a9330990000001800098c0030000004000000262001c032003000000000000000080140064c225f0004006000
  | 7, 18 => 0xa007000000000000029b14a8a4c0000039490a2c5102861420002000000000001e506273002c9c000900000140264dc
  | 7, 19 => 0x95d0ae40070009598002000002800000056400095600000010001550a9c0002a600000000012a5151000054029d0004000025
  | 7, 20 => 0x2dd0000b385980029658b28000000000000000000016400000012c6000002200000000000000002c015f8000000000002c000009
  | 7, 21 => 0x8800000600001a80000000000001760ba8000002800c0000002e316f80000000008000000000008800000200000016f0000000
  | 7, 22 => 0xc005fc0000000bf40002fc00000000000000000bd400000017a00065e62f100000060110001780bbc5dc00080140005da
  | 7, 23 => 0x18b00000000000014000000000989800000000080840000090000000c3c00030b1848c1400030400000000003010000000000
  | 7, 24 => 0x3450000d0c00000d9a00ce466c00019a800266232900000000003281930012000000192800000332118f000001d31b0000000634
  | 7, 25 => 0xd80000006a8000003401e6a6352000000069e0129a6800269834b001400000000d9a50d20000000000c0000000088000002000
  | 7, 26 => 0x1800000e0000079b30d9400000d80000006be35e00000006ba0000000d706b40001ac800200900000000000293580000d5800f
  | 7, 27 => 0x33000000000000000000000000000001b48da00033670000000001
  | 8, 0 => 0x201d0190000000013004800c000000008801c0000300000004006000000000000002a00000a00480000000000010007
  | 9, 0 => 0x0
  | _, _ => 0
private def bucketMod : Nat → Nat
  | 3 => 1
  | 4 => 179
  | 5 => 1263
  | 6 => 2400
  | 7 => 881
  | 8 => 31
  | 9 => 1
  | _ => 0
private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v =>
    let i := v &&& 1023
    if i = 0 then [] else wire i :: unpack k (v >>> 10)
private def readState (d i : Nat) : List Nat :=
  unpack (d+1) (states d (i / 16) >>> ((i % 16) * (d+1) * 10))
end Value71286.Mono

namespace Value71286.Mono

open Value71286

private def insertOrdered (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrdered x ys

private def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => insertOrdered x (ordered xs)

private def key (ws : List Nat) : Nat :=
  ws.foldl (fun h w => ((h * 11400714819323198485) ^^^ w) &&& 18446744073709551615) 1

private def count : Nat → Nat
  | 3 => 1
  | 4 => 176
  | 5 => 1263
  | 6 => 2400
  | 7 => 878
  | 8 => 31
  | 9 => 1
  | _ => 0

private def lookup (d : Nat) (ws : List Nat) : Nat :=
  let h := key (ordered ws)
  let j := h % bucketMod d
  let tag := (shifts d (j / 32) >>> ((j % 32) * 13)) &&& 8191
  if tag % 2 = 0 then tag / 2 else ((h ^^^ (h >>> 23)) + tag / 2) % count d

private def tracked (d : Nat) (ws : List Nat) : Bool :=
  let i := lookup d ws
  decide (i < count d) && (readState d i == ordered ws)

private theorem tracked_index {d : Nat} {ws : List Nat} (yes : tracked d ws = true) :
    ∃ i < count d, readState d i = ordered ws := by
  simp only [tracked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at yes
  exact ⟨lookup d ws, yes.1, yes.2⟩

def domain : Nat := 8191
def rawTarget : Nat := 7206
def goal : Nat := 7206
def rawRoots : List Nat := [1372, 406, 1578, 2252, 4336, 7936]
def mode : Bool := false
def cap : Nat := 9

def seedRoots : List Nat := [406, 1372, 1578, 2252, 4336, 7936]

private def fullPairs : List (Nat × Nat) := [(3, 1), (3, 2), (3, 5), (3, 10), (3, 11), (4, 1), (4, 2), (4, 5), (4, 12), (6, 2), (6, 5), (6, 11), (6, 12), (7, 1), (7, 2), (7, 5), (7, 11), (7, 12), (8, 1), (8, 2), (8, 10), (8, 11), (8, 12), (9, 1), (9, 5), (9, 10), (9, 11), (9, 12)]


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pair_first : ∀ r ∈ fullPairs.map Prod.fst, domain.testBit r = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pair_second : ∀ r ∈ fullPairs.map Prod.snd, domain.testBit r = true := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pairs_valid : fullPairs.all (fun p => domain.testBit p.1 && domain.testBit p.2 &&
    !goal.testBit p.1 && goal.testBit p.2) = true := by decide

private def decorate (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (fullPairs.map Prod.fst) w, projBit (fullPairs.map Prod.snd) w)

private def flaggedNext (s : Nat) (ws : List Nat) : Bool :=
  nextD_cov mode domain (maskP fullPairs.length) (s + 2 - ws.length) (ws.map decorate)
    (fun _ child => !(tracked s (child.map Prod.fst)))

private theorem flagged_eq (s : Nat) (ws : List Nat) :
    flaggedNext s ws =
      nextD mode domain (s + 2 - ws.length) ws
        (fun _ child => coversP mode fullPairs child && !(tracked s child)) := by
  unfold flaggedNext decorate
  rw [nextD_cov_eq]
  rw [nextD_decor_eq mode (by decide) fullPairs pair_first pair_second]
  simp only [coversD_eq, List.map_map, Function.comp_def, show (fun x : Nat => x) = id from rfl, List.map_id]

private def blocks (s : Nat) (ws : List Nat) : Bool :=
  match s with
  | 0 => !(ws == [goal])
  | r + 1 => !(flaggedNext r ws)

private theorem insert_perm (x : Nat) (ws : List Nat) : (insertOrdered x ws).Perm (x :: ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertOrdered
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem ordered_perm (ws : List Nat) : ws.Perm (ordered ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons y ys ih => exact (List.Perm.cons y ih).trans (insert_perm y (ordered ys)).symm

private theorem no_run_table
    (certificate : ∀ d i, i < count d → blocks d (readState d i) = true) :
    ∀ d i, i < count d → RunD mode domain goal d (readState d i) → False := by
  intro d
  induction d with
  | zero =>
    intro i hi run
    have equal := zero_done run rfl
    have checked := certificate 0 i hi
    simp [blocks, equal] at checked
  | succ d ih =>
    intro i hi run
    have checked := certificate (d + 1) i hi
    simp only [blocks, Bool.not_eq_true', flagged_eq] at checked
    have step := nextD_complete run d rfl (readState (d + 1) i) (List.Perm.refl _)
      (fun _ child => coversP mode fullPairs child && !(tracked d child)) (by
        intro _ child hchild
        have covers := coversP_ok (u := mode) (d := domain) (T := goal)
          (by decide) fullPairs (by simpa only [(by decide : goal &&& domain = goal)] using pairs_valid)
          (show RunD mode domain (goal &&& domain) d child from by
            simpa only [(by decide : goal &&& domain = goal)] using hchild)
        have noTrack : tracked d child = false := by
          cases hb : tracked d child
          · rfl
          · obtain ⟨j, hj, eq⟩ := tracked_index hb
            have formed := Run.perm (ordered_perm child) hchild
            exact (ih j hj (eq.symm ▸ formed)).elim
        simp [covers, noTrack])
    exact Bool.noConfusion (step.symm.trans checked)

end Value71286.Mono

namespace Value71286.Mono

open Value71286
private def spanClaim (d lo n : Nat) := ∀ k, lo ≤ k → k < lo+n → blocks d (readState d k) = true
private def chunk (d lo len : Nat) := span (fun k => blocks d (readState d k)) len lo
private theorem chunk_ok (d lo len : Nat) (yes : chunk d lo len = true) : ∀ k, lo ≤ k → k < lo + len → blocks d (readState d k) = true := span_ok yes

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_3_0 : spanClaim 3 0 1 := chunk_ok 3 0 1 (by decide +kernel)

private theorem all_3 :
    ∀ k, 0 ≤ k → k < 1 → blocks 3 (readState 3 k) = true :=
  span_3_0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_0 : spanClaim 4 0 16 := chunk_ok 4 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_16 : spanClaim 4 16 16 := chunk_ok 4 16 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_32 : spanClaim 4 32 16 := chunk_ok 4 32 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_48 : spanClaim 4 48 16 := chunk_ok 4 48 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_64 : spanClaim 4 64 16 := chunk_ok 4 64 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_80 : spanClaim 4 80 16 := chunk_ok 4 80 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_96 : spanClaim 4 96 16 := chunk_ok 4 96 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_112 : spanClaim 4 112 16 := chunk_ok 4 112 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_128 : spanClaim 4 128 16 := chunk_ok 4 128 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_144 : spanClaim 4 144 16 := chunk_ok 4 144 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_160 : spanClaim 4 160 16 := chunk_ok 4 160 16 (by decide +kernel)

private theorem all_4 :
    ∀ k, 0 ≤ k → k < 176 → blocks 4 (readState 4 k) = true :=
  range_split span_4_0 (range_split span_4_16 (range_split span_4_32 (range_split span_4_48 (range_split span_4_64 (range_split span_4_80 (range_split span_4_96 (range_split span_4_112 (range_split span_4_128 (range_split span_4_144 (span_4_160))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_0 : spanClaim 5 0 16 := chunk_ok 5 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_16 : spanClaim 5 16 16 := chunk_ok 5 16 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_32 : spanClaim 5 32 16 := chunk_ok 5 32 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_48 : spanClaim 5 48 16 := chunk_ok 5 48 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_64 : spanClaim 5 64 16 := chunk_ok 5 64 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_80 : spanClaim 5 80 16 := chunk_ok 5 80 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_96 : spanClaim 5 96 16 := chunk_ok 5 96 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_112 : spanClaim 5 112 16 := chunk_ok 5 112 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_128 : spanClaim 5 128 16 := chunk_ok 5 128 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_144 : spanClaim 5 144 16 := chunk_ok 5 144 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_160 : spanClaim 5 160 16 := chunk_ok 5 160 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_176 : spanClaim 5 176 16 := chunk_ok 5 176 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_192 : spanClaim 5 192 16 := chunk_ok 5 192 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_208 : spanClaim 5 208 16 := chunk_ok 5 208 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_224 : spanClaim 5 224 16 := chunk_ok 5 224 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_240 : spanClaim 5 240 16 := chunk_ok 5 240 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_256 : spanClaim 5 256 16 := chunk_ok 5 256 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_272 : spanClaim 5 272 16 := chunk_ok 5 272 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_288 : spanClaim 5 288 16 := chunk_ok 5 288 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_304 : spanClaim 5 304 16 := chunk_ok 5 304 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_320 : spanClaim 5 320 16 := chunk_ok 5 320 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_336 : spanClaim 5 336 16 := chunk_ok 5 336 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_352 : spanClaim 5 352 16 := chunk_ok 5 352 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_368 : spanClaim 5 368 16 := chunk_ok 5 368 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_384 : spanClaim 5 384 16 := chunk_ok 5 384 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_400 : spanClaim 5 400 16 := chunk_ok 5 400 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_416 : spanClaim 5 416 16 := chunk_ok 5 416 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_432 : spanClaim 5 432 16 := chunk_ok 5 432 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_448 : spanClaim 5 448 16 := chunk_ok 5 448 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_464 : spanClaim 5 464 16 := chunk_ok 5 464 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_480 : spanClaim 5 480 16 := chunk_ok 5 480 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_496 : spanClaim 5 496 16 := chunk_ok 5 496 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_512 : spanClaim 5 512 16 := chunk_ok 5 512 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_528 : spanClaim 5 528 16 := chunk_ok 5 528 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_544 : spanClaim 5 544 16 := chunk_ok 5 544 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_560 : spanClaim 5 560 16 := chunk_ok 5 560 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_576 : spanClaim 5 576 16 := chunk_ok 5 576 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_592 : spanClaim 5 592 16 := chunk_ok 5 592 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_608 : spanClaim 5 608 16 := chunk_ok 5 608 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_624 : spanClaim 5 624 16 := chunk_ok 5 624 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_640 : spanClaim 5 640 16 := chunk_ok 5 640 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_656 : spanClaim 5 656 16 := chunk_ok 5 656 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_672 : spanClaim 5 672 16 := chunk_ok 5 672 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_688 : spanClaim 5 688 16 := chunk_ok 5 688 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_704 : spanClaim 5 704 16 := chunk_ok 5 704 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_720 : spanClaim 5 720 16 := chunk_ok 5 720 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_736 : spanClaim 5 736 16 := chunk_ok 5 736 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_752 : spanClaim 5 752 16 := chunk_ok 5 752 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_768 : spanClaim 5 768 16 := chunk_ok 5 768 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_784 : spanClaim 5 784 16 := chunk_ok 5 784 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_800 : spanClaim 5 800 16 := chunk_ok 5 800 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_816 : spanClaim 5 816 16 := chunk_ok 5 816 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_832 : spanClaim 5 832 16 := chunk_ok 5 832 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_848 : spanClaim 5 848 16 := chunk_ok 5 848 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_864 : spanClaim 5 864 16 := chunk_ok 5 864 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_880 : spanClaim 5 880 16 := chunk_ok 5 880 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_896 : spanClaim 5 896 16 := chunk_ok 5 896 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_912 : spanClaim 5 912 16 := chunk_ok 5 912 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_928 : spanClaim 5 928 16 := chunk_ok 5 928 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_944 : spanClaim 5 944 16 := chunk_ok 5 944 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_960 : spanClaim 5 960 16 := chunk_ok 5 960 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_976 : spanClaim 5 976 16 := chunk_ok 5 976 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_992 : spanClaim 5 992 16 := chunk_ok 5 992 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1008 : spanClaim 5 1008 16 := chunk_ok 5 1008 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1024 : spanClaim 5 1024 16 := chunk_ok 5 1024 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1040 : spanClaim 5 1040 16 := chunk_ok 5 1040 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1056 : spanClaim 5 1056 16 := chunk_ok 5 1056 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1072 : spanClaim 5 1072 16 := chunk_ok 5 1072 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1088 : spanClaim 5 1088 16 := chunk_ok 5 1088 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1104 : spanClaim 5 1104 16 := chunk_ok 5 1104 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1120 : spanClaim 5 1120 16 := chunk_ok 5 1120 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1136 : spanClaim 5 1136 16 := chunk_ok 5 1136 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1152 : spanClaim 5 1152 16 := chunk_ok 5 1152 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1168 : spanClaim 5 1168 16 := chunk_ok 5 1168 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1184 : spanClaim 5 1184 16 := chunk_ok 5 1184 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1200 : spanClaim 5 1200 16 := chunk_ok 5 1200 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1216 : spanClaim 5 1216 16 := chunk_ok 5 1216 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1232 : spanClaim 5 1232 16 := chunk_ok 5 1232 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_1248 : spanClaim 5 1248 15 := chunk_ok 5 1248 15 (by decide +kernel)

private theorem all_5 :
    ∀ k, 0 ≤ k → k < 1263 → blocks 5 (readState 5 k) = true :=
  range_split span_5_0 (range_split span_5_16 (range_split span_5_32 (range_split span_5_48 (range_split span_5_64 (range_split span_5_80 (range_split span_5_96 (range_split span_5_112 (range_split span_5_128 (range_split span_5_144 (range_split span_5_160 (range_split span_5_176 (range_split span_5_192 (range_split span_5_208 (range_split span_5_224 (range_split span_5_240 (range_split span_5_256 (range_split span_5_272 (range_split span_5_288 (range_split span_5_304 (range_split span_5_320 (range_split span_5_336 (range_split span_5_352 (range_split span_5_368 (range_split span_5_384 (range_split span_5_400 (range_split span_5_416 (range_split span_5_432 (range_split span_5_448 (range_split span_5_464 (range_split span_5_480 (range_split span_5_496 (range_split span_5_512 (range_split span_5_528 (range_split span_5_544 (range_split span_5_560 (range_split span_5_576 (range_split span_5_592 (range_split span_5_608 (range_split span_5_624 (range_split span_5_640 (range_split span_5_656 (range_split span_5_672 (range_split span_5_688 (range_split span_5_704 (range_split span_5_720 (range_split span_5_736 (range_split span_5_752 (range_split span_5_768 (range_split span_5_784 (range_split span_5_800 (range_split span_5_816 (range_split span_5_832 (range_split span_5_848 (range_split span_5_864 (range_split span_5_880 (range_split span_5_896 (range_split span_5_912 (range_split span_5_928 (range_split span_5_944 (range_split span_5_960 (range_split span_5_976 (range_split span_5_992 (range_split span_5_1008 (range_split span_5_1024 (range_split span_5_1040 (range_split span_5_1056 (range_split span_5_1072 (range_split span_5_1088 (range_split span_5_1104 (range_split span_5_1120 (range_split span_5_1136 (range_split span_5_1152 (range_split span_5_1168 (range_split span_5_1184 (range_split span_5_1200 (range_split span_5_1216 (range_split span_5_1232 (span_5_1248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_0 : spanClaim 6 0 16 := chunk_ok 6 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_16 : spanClaim 6 16 16 := chunk_ok 6 16 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_32 : spanClaim 6 32 16 := chunk_ok 6 32 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_48 : spanClaim 6 48 16 := chunk_ok 6 48 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_64 : spanClaim 6 64 16 := chunk_ok 6 64 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_80 : spanClaim 6 80 16 := chunk_ok 6 80 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_96 : spanClaim 6 96 16 := chunk_ok 6 96 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_112 : spanClaim 6 112 16 := chunk_ok 6 112 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_128 : spanClaim 6 128 16 := chunk_ok 6 128 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_144 : spanClaim 6 144 16 := chunk_ok 6 144 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_160 : spanClaim 6 160 16 := chunk_ok 6 160 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_176 : spanClaim 6 176 16 := chunk_ok 6 176 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_192 : spanClaim 6 192 16 := chunk_ok 6 192 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_208 : spanClaim 6 208 16 := chunk_ok 6 208 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_224 : spanClaim 6 224 16 := chunk_ok 6 224 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_240 : spanClaim 6 240 16 := chunk_ok 6 240 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_256 : spanClaim 6 256 16 := chunk_ok 6 256 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_272 : spanClaim 6 272 16 := chunk_ok 6 272 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_288 : spanClaim 6 288 16 := chunk_ok 6 288 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_304 : spanClaim 6 304 16 := chunk_ok 6 304 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_320 : spanClaim 6 320 16 := chunk_ok 6 320 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_336 : spanClaim 6 336 16 := chunk_ok 6 336 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_352 : spanClaim 6 352 16 := chunk_ok 6 352 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_368 : spanClaim 6 368 16 := chunk_ok 6 368 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_384 : spanClaim 6 384 16 := chunk_ok 6 384 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_400 : spanClaim 6 400 16 := chunk_ok 6 400 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_416 : spanClaim 6 416 16 := chunk_ok 6 416 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_432 : spanClaim 6 432 16 := chunk_ok 6 432 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_448 : spanClaim 6 448 16 := chunk_ok 6 448 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_464 : spanClaim 6 464 16 := chunk_ok 6 464 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_480 : spanClaim 6 480 16 := chunk_ok 6 480 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_496 : spanClaim 6 496 16 := chunk_ok 6 496 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_512 : spanClaim 6 512 16 := chunk_ok 6 512 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_528 : spanClaim 6 528 16 := chunk_ok 6 528 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_544 : spanClaim 6 544 16 := chunk_ok 6 544 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_560 : spanClaim 6 560 16 := chunk_ok 6 560 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_576 : spanClaim 6 576 16 := chunk_ok 6 576 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_592 : spanClaim 6 592 16 := chunk_ok 6 592 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_608 : spanClaim 6 608 16 := chunk_ok 6 608 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_624 : spanClaim 6 624 16 := chunk_ok 6 624 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_640 : spanClaim 6 640 16 := chunk_ok 6 640 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_656 : spanClaim 6 656 16 := chunk_ok 6 656 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_672 : spanClaim 6 672 16 := chunk_ok 6 672 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_688 : spanClaim 6 688 16 := chunk_ok 6 688 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_704 : spanClaim 6 704 16 := chunk_ok 6 704 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_720 : spanClaim 6 720 16 := chunk_ok 6 720 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_736 : spanClaim 6 736 16 := chunk_ok 6 736 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_752 : spanClaim 6 752 16 := chunk_ok 6 752 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_768 : spanClaim 6 768 16 := chunk_ok 6 768 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_784 : spanClaim 6 784 16 := chunk_ok 6 784 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_800 : spanClaim 6 800 16 := chunk_ok 6 800 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_816 : spanClaim 6 816 16 := chunk_ok 6 816 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_832 : spanClaim 6 832 16 := chunk_ok 6 832 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_848 : spanClaim 6 848 16 := chunk_ok 6 848 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_864 : spanClaim 6 864 16 := chunk_ok 6 864 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_880 : spanClaim 6 880 16 := chunk_ok 6 880 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_896 : spanClaim 6 896 16 := chunk_ok 6 896 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_912 : spanClaim 6 912 16 := chunk_ok 6 912 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_928 : spanClaim 6 928 16 := chunk_ok 6 928 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_944 : spanClaim 6 944 16 := chunk_ok 6 944 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_960 : spanClaim 6 960 16 := chunk_ok 6 960 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_976 : spanClaim 6 976 16 := chunk_ok 6 976 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_992 : spanClaim 6 992 16 := chunk_ok 6 992 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1008 : spanClaim 6 1008 16 := chunk_ok 6 1008 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1024 : spanClaim 6 1024 16 := chunk_ok 6 1024 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1040 : spanClaim 6 1040 16 := chunk_ok 6 1040 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1056 : spanClaim 6 1056 16 := chunk_ok 6 1056 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1072 : spanClaim 6 1072 16 := chunk_ok 6 1072 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1088 : spanClaim 6 1088 16 := chunk_ok 6 1088 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1104 : spanClaim 6 1104 16 := chunk_ok 6 1104 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1120 : spanClaim 6 1120 16 := chunk_ok 6 1120 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1136 : spanClaim 6 1136 16 := chunk_ok 6 1136 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1152 : spanClaim 6 1152 16 := chunk_ok 6 1152 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1168 : spanClaim 6 1168 16 := chunk_ok 6 1168 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1184 : spanClaim 6 1184 16 := chunk_ok 6 1184 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1200 : spanClaim 6 1200 16 := chunk_ok 6 1200 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1216 : spanClaim 6 1216 16 := chunk_ok 6 1216 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1232 : spanClaim 6 1232 16 := chunk_ok 6 1232 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1248 : spanClaim 6 1248 16 := chunk_ok 6 1248 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1264 : spanClaim 6 1264 16 := chunk_ok 6 1264 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1280 : spanClaim 6 1280 16 := chunk_ok 6 1280 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1296 : spanClaim 6 1296 16 := chunk_ok 6 1296 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1312 : spanClaim 6 1312 16 := chunk_ok 6 1312 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1328 : spanClaim 6 1328 16 := chunk_ok 6 1328 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1344 : spanClaim 6 1344 16 := chunk_ok 6 1344 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1360 : spanClaim 6 1360 16 := chunk_ok 6 1360 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1376 : spanClaim 6 1376 16 := chunk_ok 6 1376 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1392 : spanClaim 6 1392 16 := chunk_ok 6 1392 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1408 : spanClaim 6 1408 16 := chunk_ok 6 1408 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1424 : spanClaim 6 1424 16 := chunk_ok 6 1424 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1440 : spanClaim 6 1440 16 := chunk_ok 6 1440 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1456 : spanClaim 6 1456 16 := chunk_ok 6 1456 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1472 : spanClaim 6 1472 16 := chunk_ok 6 1472 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1488 : spanClaim 6 1488 16 := chunk_ok 6 1488 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1504 : spanClaim 6 1504 16 := chunk_ok 6 1504 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1520 : spanClaim 6 1520 16 := chunk_ok 6 1520 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1536 : spanClaim 6 1536 16 := chunk_ok 6 1536 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1552 : spanClaim 6 1552 16 := chunk_ok 6 1552 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1568 : spanClaim 6 1568 16 := chunk_ok 6 1568 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1584 : spanClaim 6 1584 16 := chunk_ok 6 1584 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1600 : spanClaim 6 1600 16 := chunk_ok 6 1600 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1616 : spanClaim 6 1616 16 := chunk_ok 6 1616 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1632 : spanClaim 6 1632 16 := chunk_ok 6 1632 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1648 : spanClaim 6 1648 16 := chunk_ok 6 1648 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1664 : spanClaim 6 1664 16 := chunk_ok 6 1664 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1680 : spanClaim 6 1680 16 := chunk_ok 6 1680 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1696 : spanClaim 6 1696 16 := chunk_ok 6 1696 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1712 : spanClaim 6 1712 16 := chunk_ok 6 1712 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1728 : spanClaim 6 1728 16 := chunk_ok 6 1728 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1744 : spanClaim 6 1744 16 := chunk_ok 6 1744 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1760 : spanClaim 6 1760 16 := chunk_ok 6 1760 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1776 : spanClaim 6 1776 16 := chunk_ok 6 1776 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1792 : spanClaim 6 1792 16 := chunk_ok 6 1792 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1808 : spanClaim 6 1808 16 := chunk_ok 6 1808 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1824 : spanClaim 6 1824 16 := chunk_ok 6 1824 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1840 : spanClaim 6 1840 16 := chunk_ok 6 1840 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1856 : spanClaim 6 1856 16 := chunk_ok 6 1856 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1872 : spanClaim 6 1872 16 := chunk_ok 6 1872 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1888 : spanClaim 6 1888 16 := chunk_ok 6 1888 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1904 : spanClaim 6 1904 16 := chunk_ok 6 1904 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1920 : spanClaim 6 1920 16 := chunk_ok 6 1920 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1936 : spanClaim 6 1936 16 := chunk_ok 6 1936 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1952 : spanClaim 6 1952 16 := chunk_ok 6 1952 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1968 : spanClaim 6 1968 16 := chunk_ok 6 1968 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_1984 : spanClaim 6 1984 16 := chunk_ok 6 1984 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2000 : spanClaim 6 2000 16 := chunk_ok 6 2000 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2016 : spanClaim 6 2016 16 := chunk_ok 6 2016 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2032 : spanClaim 6 2032 16 := chunk_ok 6 2032 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2048 : spanClaim 6 2048 16 := chunk_ok 6 2048 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2064 : spanClaim 6 2064 16 := chunk_ok 6 2064 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2080 : spanClaim 6 2080 16 := chunk_ok 6 2080 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2096 : spanClaim 6 2096 16 := chunk_ok 6 2096 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2112 : spanClaim 6 2112 16 := chunk_ok 6 2112 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2128 : spanClaim 6 2128 16 := chunk_ok 6 2128 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2144 : spanClaim 6 2144 16 := chunk_ok 6 2144 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2160 : spanClaim 6 2160 16 := chunk_ok 6 2160 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2176 : spanClaim 6 2176 16 := chunk_ok 6 2176 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2192 : spanClaim 6 2192 16 := chunk_ok 6 2192 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2208 : spanClaim 6 2208 16 := chunk_ok 6 2208 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2224 : spanClaim 6 2224 16 := chunk_ok 6 2224 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2240 : spanClaim 6 2240 16 := chunk_ok 6 2240 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2256 : spanClaim 6 2256 16 := chunk_ok 6 2256 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2272 : spanClaim 6 2272 16 := chunk_ok 6 2272 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2288 : spanClaim 6 2288 16 := chunk_ok 6 2288 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2304 : spanClaim 6 2304 16 := chunk_ok 6 2304 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2320 : spanClaim 6 2320 16 := chunk_ok 6 2320 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2336 : spanClaim 6 2336 16 := chunk_ok 6 2336 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2352 : spanClaim 6 2352 16 := chunk_ok 6 2352 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2368 : spanClaim 6 2368 16 := chunk_ok 6 2368 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_2384 : spanClaim 6 2384 16 := chunk_ok 6 2384 16 (by decide +kernel)

private theorem all_6 :
    ∀ k, 0 ≤ k → k < 2400 → blocks 6 (readState 6 k) = true :=
  range_split span_6_0 (range_split span_6_16 (range_split span_6_32 (range_split span_6_48 (range_split span_6_64 (range_split span_6_80 (range_split span_6_96 (range_split span_6_112 (range_split span_6_128 (range_split span_6_144 (range_split span_6_160 (range_split span_6_176 (range_split span_6_192 (range_split span_6_208 (range_split span_6_224 (range_split span_6_240 (range_split span_6_256 (range_split span_6_272 (range_split span_6_288 (range_split span_6_304 (range_split span_6_320 (range_split span_6_336 (range_split span_6_352 (range_split span_6_368 (range_split span_6_384 (range_split span_6_400 (range_split span_6_416 (range_split span_6_432 (range_split span_6_448 (range_split span_6_464 (range_split span_6_480 (range_split span_6_496 (range_split span_6_512 (range_split span_6_528 (range_split span_6_544 (range_split span_6_560 (range_split span_6_576 (range_split span_6_592 (range_split span_6_608 (range_split span_6_624 (range_split span_6_640 (range_split span_6_656 (range_split span_6_672 (range_split span_6_688 (range_split span_6_704 (range_split span_6_720 (range_split span_6_736 (range_split span_6_752 (range_split span_6_768 (range_split span_6_784 (range_split span_6_800 (range_split span_6_816 (range_split span_6_832 (range_split span_6_848 (range_split span_6_864 (range_split span_6_880 (range_split span_6_896 (range_split span_6_912 (range_split span_6_928 (range_split span_6_944 (range_split span_6_960 (range_split span_6_976 (range_split span_6_992 (range_split span_6_1008 (range_split span_6_1024 (range_split span_6_1040 (range_split span_6_1056 (range_split span_6_1072 (range_split span_6_1088 (range_split span_6_1104 (range_split span_6_1120 (range_split span_6_1136 (range_split span_6_1152 (range_split span_6_1168 (range_split span_6_1184 (range_split span_6_1200 (range_split span_6_1216 (range_split span_6_1232 (range_split span_6_1248 (range_split span_6_1264 (range_split span_6_1280 (range_split span_6_1296 (range_split span_6_1312 (range_split span_6_1328 (range_split span_6_1344 (range_split span_6_1360 (range_split span_6_1376 (range_split span_6_1392 (range_split span_6_1408 (range_split span_6_1424 (range_split span_6_1440 (range_split span_6_1456 (range_split span_6_1472 (range_split span_6_1488 (range_split span_6_1504 (range_split span_6_1520 (range_split span_6_1536 (range_split span_6_1552 (range_split span_6_1568 (range_split span_6_1584 (range_split span_6_1600 (range_split span_6_1616 (range_split span_6_1632 (range_split span_6_1648 (range_split span_6_1664 (range_split span_6_1680 (range_split span_6_1696 (range_split span_6_1712 (range_split span_6_1728 (range_split span_6_1744 (range_split span_6_1760 (range_split span_6_1776 (range_split span_6_1792 (range_split span_6_1808 (range_split span_6_1824 (range_split span_6_1840 (range_split span_6_1856 (range_split span_6_1872 (range_split span_6_1888 (range_split span_6_1904 (range_split span_6_1920 (range_split span_6_1936 (range_split span_6_1952 (range_split span_6_1968 (range_split span_6_1984 (range_split span_6_2000 (range_split span_6_2016 (range_split span_6_2032 (range_split span_6_2048 (range_split span_6_2064 (range_split span_6_2080 (range_split span_6_2096 (range_split span_6_2112 (range_split span_6_2128 (range_split span_6_2144 (range_split span_6_2160 (range_split span_6_2176 (range_split span_6_2192 (range_split span_6_2208 (range_split span_6_2224 (range_split span_6_2240 (range_split span_6_2256 (range_split span_6_2272 (range_split span_6_2288 (range_split span_6_2304 (range_split span_6_2320 (range_split span_6_2336 (range_split span_6_2352 (range_split span_6_2368 (span_6_2384)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_0 : spanClaim 7 0 16 := chunk_ok 7 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_16 : spanClaim 7 16 16 := chunk_ok 7 16 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_32 : spanClaim 7 32 16 := chunk_ok 7 32 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_48 : spanClaim 7 48 16 := chunk_ok 7 48 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_64 : spanClaim 7 64 16 := chunk_ok 7 64 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_80 : spanClaim 7 80 16 := chunk_ok 7 80 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_96 : spanClaim 7 96 16 := chunk_ok 7 96 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_112 : spanClaim 7 112 16 := chunk_ok 7 112 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_128 : spanClaim 7 128 16 := chunk_ok 7 128 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_144 : spanClaim 7 144 16 := chunk_ok 7 144 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_160 : spanClaim 7 160 16 := chunk_ok 7 160 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_176 : spanClaim 7 176 16 := chunk_ok 7 176 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_192 : spanClaim 7 192 16 := chunk_ok 7 192 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_208 : spanClaim 7 208 16 := chunk_ok 7 208 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_224 : spanClaim 7 224 16 := chunk_ok 7 224 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_240 : spanClaim 7 240 16 := chunk_ok 7 240 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_256 : spanClaim 7 256 16 := chunk_ok 7 256 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_272 : spanClaim 7 272 16 := chunk_ok 7 272 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_288 : spanClaim 7 288 16 := chunk_ok 7 288 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_304 : spanClaim 7 304 16 := chunk_ok 7 304 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_320 : spanClaim 7 320 16 := chunk_ok 7 320 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_336 : spanClaim 7 336 16 := chunk_ok 7 336 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_352 : spanClaim 7 352 16 := chunk_ok 7 352 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_368 : spanClaim 7 368 16 := chunk_ok 7 368 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_384 : spanClaim 7 384 16 := chunk_ok 7 384 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_400 : spanClaim 7 400 16 := chunk_ok 7 400 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_416 : spanClaim 7 416 16 := chunk_ok 7 416 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_432 : spanClaim 7 432 16 := chunk_ok 7 432 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_448 : spanClaim 7 448 16 := chunk_ok 7 448 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_464 : spanClaim 7 464 16 := chunk_ok 7 464 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_480 : spanClaim 7 480 16 := chunk_ok 7 480 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_496 : spanClaim 7 496 16 := chunk_ok 7 496 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_512 : spanClaim 7 512 16 := chunk_ok 7 512 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_528 : spanClaim 7 528 16 := chunk_ok 7 528 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_544 : spanClaim 7 544 16 := chunk_ok 7 544 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_560 : spanClaim 7 560 16 := chunk_ok 7 560 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_576 : spanClaim 7 576 16 := chunk_ok 7 576 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_592 : spanClaim 7 592 16 := chunk_ok 7 592 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_608 : spanClaim 7 608 16 := chunk_ok 7 608 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_624 : spanClaim 7 624 16 := chunk_ok 7 624 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_640 : spanClaim 7 640 16 := chunk_ok 7 640 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_656 : spanClaim 7 656 16 := chunk_ok 7 656 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_672 : spanClaim 7 672 16 := chunk_ok 7 672 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_688 : spanClaim 7 688 16 := chunk_ok 7 688 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_704 : spanClaim 7 704 16 := chunk_ok 7 704 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_720 : spanClaim 7 720 16 := chunk_ok 7 720 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_736 : spanClaim 7 736 16 := chunk_ok 7 736 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_752 : spanClaim 7 752 16 := chunk_ok 7 752 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_768 : spanClaim 7 768 16 := chunk_ok 7 768 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_784 : spanClaim 7 784 16 := chunk_ok 7 784 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_800 : spanClaim 7 800 16 := chunk_ok 7 800 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_816 : spanClaim 7 816 16 := chunk_ok 7 816 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_832 : spanClaim 7 832 16 := chunk_ok 7 832 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_848 : spanClaim 7 848 16 := chunk_ok 7 848 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_864 : spanClaim 7 864 14 := chunk_ok 7 864 14 (by decide +kernel)

private theorem all_7 :
    ∀ k, 0 ≤ k → k < 878 → blocks 7 (readState 7 k) = true :=
  range_split span_7_0 (range_split span_7_16 (range_split span_7_32 (range_split span_7_48 (range_split span_7_64 (range_split span_7_80 (range_split span_7_96 (range_split span_7_112 (range_split span_7_128 (range_split span_7_144 (range_split span_7_160 (range_split span_7_176 (range_split span_7_192 (range_split span_7_208 (range_split span_7_224 (range_split span_7_240 (range_split span_7_256 (range_split span_7_272 (range_split span_7_288 (range_split span_7_304 (range_split span_7_320 (range_split span_7_336 (range_split span_7_352 (range_split span_7_368 (range_split span_7_384 (range_split span_7_400 (range_split span_7_416 (range_split span_7_432 (range_split span_7_448 (range_split span_7_464 (range_split span_7_480 (range_split span_7_496 (range_split span_7_512 (range_split span_7_528 (range_split span_7_544 (range_split span_7_560 (range_split span_7_576 (range_split span_7_592 (range_split span_7_608 (range_split span_7_624 (range_split span_7_640 (range_split span_7_656 (range_split span_7_672 (range_split span_7_688 (range_split span_7_704 (range_split span_7_720 (range_split span_7_736 (range_split span_7_752 (range_split span_7_768 (range_split span_7_784 (range_split span_7_800 (range_split span_7_816 (range_split span_7_832 (range_split span_7_848 (span_7_864))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_8_0 : spanClaim 8 0 16 := chunk_ok 8 0 16 (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_8_16 : spanClaim 8 16 15 := chunk_ok 8 16 15 (by decide +kernel)

private theorem all_8 :
    ∀ k, 0 ≤ k → k < 31 → blocks 8 (readState 8 k) = true :=
  range_split span_8_0 (span_8_16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_9_0 : spanClaim 9 0 1 := chunk_ok 9 0 1 (by decide +kernel)

private theorem all_9 :
    ∀ k, 0 ≤ k → k < 1 → blocks 9 (readState 9 k) = true :=
  span_9_0

private theorem allStates : ∀ d i, i < count d → blocks d (readState d i) = true := by
  intro d i hi
  have bound : d < 10 := by
    by_contra! large
    have zero : count d = 0 := by
      have sum : d = (d - 10) + 10 := by omega
      rw [sum]
      rfl
    omega
  interval_cases d
  · simp [count] at hi
  · simp [count] at hi
  · simp [count] at hi
  · exact all_3 i (Nat.zero_le i) hi
  · exact all_4 i (Nat.zero_le i) hi
  · exact all_5 i (Nat.zero_le i) hi
  · exact all_6 i (Nat.zero_le i) hi
  · exact all_7 i (Nat.zero_le i) hi
  · exact all_8 i (Nat.zero_le i) hi
  · exact all_9 i (Nat.zero_le i) hi

end Value71286.Mono

namespace Value71286.Mono

open Value71286

private def goodStart (s : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ s + 1) && coversP mode fullPairs xs

private theorem validRaw : ((rawRoots.map (· &&& domain)).map (nrmD mode domain)).all
    (fun w => w == 0 || w == domain || decide (w ∈ seedRoots)) = true := by decide +kernel

private theorem good_seeds : ((List.range (cap + 1)).all fun d =>
    seedRoots.sublists.all fun xs => !goodStart d xs || tracked d xs) = true := by decide +kernel

theorem excludes : Lower mode domain (rawRoots.map (· &&& domain)) rawTarget (cap + 1) := by
  intro p bank reach supply
  by_contra! small
  have dom : domain &&& mask256 = domain := by decide
  have dom0 : domain.testBit 0 = true := by decide
  have nc : ¬ IsConst domain rawTarget := by unfold IsConst; decide
  obtain ⟨s, ws, cost, unique, nontrivial, members, run⟩ := normalized_run dom dom0 nc reach supply
  have inside (w : Nat) (hw : w ∈ ws) : w ∈ seedRoots := by
    have code := List.all_eq_true.mp validRaw w (members _ hw)
    have nt := nontrivial _ hw
    simpa [nt.1, nt.2] using code
  obtain ⟨zs, sub, perm⟩ := subset_perm_sublist (by decide : seedRoots.Nodup) unique inside
  rw [show nrmD mode domain rawTarget = goal from by decide] at run
  have run' := Run.perm perm run
  have sz := run_len run'
  have cov := coversP_ok (u := mode) (T := goal) dom fullPairs
    (by simpa only [(by decide : goal &&& domain = goal)] using pairs_valid)
    (show RunD mode domain (goal &&& domain) s zs from by
      simpa only [(by decide : goal &&& domain = goal)] using run')
  have sLt : s < cap + 1 := by omega
  have course := List.all_eq_true.mp good_seeds s (List.mem_range.mpr sLt)
  have checked := List.all_eq_true.mp course zs sub
  have htrack : tracked s zs = true := by simpa [goodStart, sz, cov] using checked
  obtain ⟨i, hi, state⟩ := tracked_index htrack
  exact no_run_table allStates s i hi (state.symm ▸ Run.perm (ordered_perm zs) run')

end Value71286.Mono


namespace Value71286
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fn (x : Fin 6 → Bool) : Bool := (133262423871 : Nat).testBit (tableIndex x)

namespace Free
def row (i : Fin 64) (j : Fin 6) := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] : List Nat).getD i.val 0 |>.testBit j.val
set_option maxRecDepth 12000 in
lemma rows : ∀ i : Fin 64, rawRoots.map (·.testBit i.val) = List.ofFn (row i) := by decide +kernel
set_option maxRecDepth 12000 in
lemma truth : ∀ i : Fin 64, rawTarget.testBit i.val = fn (row i) := by decide +kernel
lemma inside (i : ℕ) : domain.testBit i = true ↔ i < 64 := by
  by_cases h : i < 64
  · exact iff_of_true ((by decide +kernel : ∀ j : Fin 64, domain.testBit j.val = true) ⟨i,h⟩) h
  · have hz : domain.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : domain < 2^64) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    simp [h,hz]
theorem lower (C : Circuit) (fan : FanInTwo C) (ev : ∀ x, C.eval (List.ofFn x) = fn x)
    (nn : mode = false → ∀ g ∈ C.gates, isNotGate g = false) :
    9 ≤ C.gates.countP (fun g => !isNotGate g) := by
  obtain ⟨p,bank,cost,reach,av⟩ := projected_circuit (u:=mode) (by decide : domain &&& mask256 = domain) (by decide)
    inside rows truth (by decide) fan ev nn
  exact le_trans (excludes p bank reach av) cost
end Free

namespace Mono
def row (i : Fin 13) (j : Fin 6) := ([0, 6, 11, 13, 19, 20, 25, 26, 35, 36, 37, 40, 48] : List Nat).getD i.val 0 |>.testBit j.val
set_option maxRecDepth 12000 in
lemma rows : ∀ i : Fin 13, rawRoots.map (·.testBit i.val) = List.ofFn (row i) := by decide +kernel
set_option maxRecDepth 12000 in
lemma truth : ∀ i : Fin 13, rawTarget.testBit i.val = (fun x => !(fn x)) (row i) := by decide +kernel
lemma inside (i : ℕ) : domain.testBit i = true ↔ i < 13 := by
  by_cases h : i < 13
  · exact iff_of_true ((by decide +kernel : ∀ j : Fin 13, domain.testBit j.val = true) ⟨i,h⟩) h
  · have hz : domain.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : domain < 2^13) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    simp [h,hz]
theorem lower (C : Circuit) (fan : FanInTwo C) (ev : ∀ x, C.eval (List.ofFn x) = (fun x => !(fn x)) x)
    (nn : mode = false → ∀ g ∈ C.gates, isNotGate g = false) :
    10 ≤ C.gates.countP (fun g => !isNotGate g) := by
  obtain ⟨p,bank,cost,reach,av⟩ := projected_circuit (u:=mode) (by decide : domain &&& mask256 = domain) (by decide)
    inside rows truth (by decide) fan ev nn
  exact le_trans (excludes p bank reach av) cost
end Mono

lemma length_sum (gs : List Gate) : gs.countP isNotGate + gs.countP (fun g => !isNotGate g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases hn : isNotGate g <;> simp [List.countP_cons,hn] <;> omega
lemma same_inv : OneInvert.isNeg = isNotGate := by
  funext g
  cases g with | mk op inputs => cases op <;> rfl
theorem lower (s : Nat) (h : HasCircuitSize 6 fn s) : 11 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := h
  have nnpos : 0 < C.gates.countP isNotGate := by
    by_contra! no
    have none := List.countP_eq_zero.mp (show C.gates.countP isNotGate = 0 by omega)
    have ao (g : Gate) (hg : g ∈ C.gates) : OneInvert.AO g := by
      obtain ⟨ops,_⟩ := fan g hg
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
      rcases ops with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact (none g hg (by simp [isNotGate,e])).elim
    have comp := OneInvert.scan_below C.gates ao (by simp)
      (OneInvert.ofFn_below (x:=fun _ : Fin 6 => false) (y:=fun _ => true) (fun _ _ => rfl)) C.output
    change C.eval (List.ofFn (fun _ : Fin 6 => false)) = true → C.eval (List.ofFn (fun _ : Fin 6 => true)) = true at comp
    have bad := comp ((ev _).trans (by decide : fn (fun _ => false) = true))
    rw [ev, (by decide : fn (fun _ => true) = false)] at bad
    contradiction
  by_cases one : C.gates.countP isNotGate = 1
  · obtain ⟨Q,cost,ao,eval⟩ := OneInvert.one_not_reduce C fan (by rw [same_inv]; exact one) fn (by decide) (by decide) ev
    have qfan : FanInTwo Q := by
      intro g hg
      obtain ⟨ops,len⟩ := ao g hg
      exact ⟨by rcases ops with e|e <;> simp [e],len⟩
    have m := Mono.lower Q qfan eval (fun _ g hg => by
      rcases (ao g hg).1 with e|e <;> simp [isNotGate,e])
    have l := List.countP_le_length (p:=fun g => !isNotGate g) (l:=Q.gates)
    change Q.gates.length+1 ≤ C.gates.length at cost
    change C.gates.length ≤ s at sz
    omega
  · have l := Free.lower C fan ev (fun h => Bool.noConfusion h)
    have total := length_sum C.gates
    change C.gates.length ≤ s at sz
    omega

def witness : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.and, [0,2]⟩, ⟨.and, [1,2]⟩, ⟨.or, [2,5]⟩, ⟨.or, [3,7]⟩, ⟨.or, [4,8]⟩, ⟨.or, [5,6]⟩, ⟨.and, [9,11]⟩, ⟨.and, [12,10]⟩, ⟨.or, [13,14]⟩, ⟨.not, [15]⟩], 16⟩
lemma upper : HasCircuitSize 6 fn 11 := ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩
end Value71286
end PEqualNP.Outside.V_meta_75742__k11_aux

theorem PEqualNP.Outside.V_meta_75742__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (133262423871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (133262423871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨PEqualNP.Outside.V_meta_75742__k11_aux.Value71286.upper, PEqualNP.Outside.V_meta_75742__k11_aux.Value71286.lower⟩
