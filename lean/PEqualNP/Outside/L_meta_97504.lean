import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_97504_aux
namespace MonoFront64141

abbrev W := BitVec 25
abbrev Row := Fin 25
abbrev Wire := Row → Bool
def obs (w : W) : Wire := fun r => w.getLsbD r.val
def word (op : Bool) (a b : W) := if op then a ||| b else a &&& b
def meetW (op : Bool) (a b : Wire) : Wire := if op then fun r => a r || b r else fun r => a r && b r
def better (T a z : W) : Bool :=
  ((z &&& ~~~a &&& T) == 0) && ((a &&& ~~~z &&& ~~~T) == 0)
def Toward (T a b : Wire) := ∀ r, a r=T r → b r=T r
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem toward_refl (T a : Wire) : Toward T a a := fun _ h => h
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem toward_trans {T a b c} (h : Toward T a b) (g : Toward T b c) : Toward T a c := fun i e => g i (h i e)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem toward_comb {T a b c d} (e : Toward T a c) (f : Toward T b d) (o : Bool) :
    Toward T (meetW o a b) (meetW o c d) := by
  intro r hold
  have es:=e r; have fs:=f r
  cases o <;> cases va : a r <;> cases vb : b r <;> cases vc : c r <;> cases vd : d r <;> cases vt : T r <;> simp_all [meetW]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem obs_word (o : Bool) (a b : W) : obs (word o a b)=meetW o (obs a) (obs b) := by
  funext r; cases o <;> simp [word,obs,meetW]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem better_sound {T a z : W} (h : better T a z=true) : Toward (obs T) (obs z) (obs a) := by
  simp [better] at h
  intro r h0
  have h1 := congrArg (fun v : W => v.getLsbD r.val) h.1
  have h2 := congrArg (fun v : W => v.getLsbD r.val) h.2
  simp [obs,BitVec.getLsbD_not, r.isLt] at h1 h2 h0 ⊢
  cases ha : a[r.val] <;> cases hz : z[r.val] <;> cases ht : T[r.val] <;> simp_all
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem obs_inj {a b : W} (h : obs a=obs b) : a=b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact congrFun h ⟨i,hi⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem better_self (T w : W) : better T w w=true := by simp [better,BitVec.and_assoc,BitVec.and_not_self]

def stock (roots av : Finset W) : Finset W := insert 0 (insert (BitVec.allOnes 25) (roots ∪ av))
def Fresh (T : W) (roots av : Finset W) (z : W) := ∀ x∈stock roots av, better T x z=false
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem fresh_mono {T roots av bv z} (h : Fresh T roots av z) (sub : bv⊆av) : Fresh T roots bv z := by
  intro x hx
  apply h x
  simp only [stock,Finset.mem_insert,Finset.mem_union] at hx ⊢
  exact hx.imp_right (fun v => v.imp_right (fun w => w.imp_right (fun m => sub m)))

inductive Front (T : W) (roots : Finset W) : Nat → Finset W → Prop
  | start : Front T roots 0 roots
  | add {p av a b o} (prev : Front T roots p av) (ha : a∈av) (hb : b∈av) (ne : a≠b)
      (fresh : Fresh T roots av (word o a b)) : Front T roots (p+1) (insert (word o a b) av)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem front_root {T roots p av} (f : Front T roots p av) : roots⊆av := by
  induction f with
  | start => exact fun _ h => h
  | add _ _ _ _ _ ih => exact fun _ h => Finset.mem_insert_of_mem (ih h)

inductive Live (T : W) (roots : Finset W) : Nat → Finset W → Prop
  | done : Live T roots 0 {T}
  | join {s rest a b o} (ne : a≠b) (fresh : Fresh T roots (insert a (insert b rest)) (word o a b))
      (tail : Live T roots s (insert (word o a b) rest)) :
      Live T roots (s+1) (insert a (insert b rest))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem front_back {T roots k av} (h : Front T roots k av) {t S}
    (sub : S ⊆ av) (tail : Live T roots t S) :
    ∃ j ≤ k+t, ∃ start ⊆ roots, Live T roots j start := by
  induction h generalizing S t with
  | start => exact ⟨t,by omega,S,sub,tail⟩
  | @add k av a b o prev ha hb ne fresh ih =>
    by_cases z : word o a b ∈ S
    · let R := S.erase (word o a b)
      have inR : R⊆av := by
        intro x hx
        obtain ⟨nz,hs⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (sub hs)).resolve_left nz
      have inp : insert a (insert b R) ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb inR)
      have prevTail := Live.join ne (fresh_mono fresh inp) (rest:=R) (by simpa [R,z] using tail)
      obtain ⟨j,hj,st,hs,live⟩ := ih inp prevTail
      exact ⟨j,by omega,st,hs,live⟩
    · have sub' : S⊆av := by
        intro x hx
        rcases Finset.mem_insert.mp (sub hx) with rfl|h
        · exact (z hx).elim
        · exact h
      obtain ⟨j,hj,st,hs,live⟩ := ih sub' tail
      exact ⟨j,by omega,st,hs,live⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem live_width {T roots t S} (l : Live T roots t S) : S.card≤t+1 := by
  induction l with
  | done => simp
  | @join s R a b o ne fresh tail ih =>
    have zz : word o a b ∉ R := by
      intro h
      have bad := fresh (word o a b) (by simp [stock,h])
      simp [better_self] at bad
    rw [Finset.card_insert_of_notMem zz] at ih
    have x:=Finset.card_insert_le a (insert b R)
    have y:=Finset.card_insert_le b R
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem live_sep {T roots t S} (l : Live T roots t S) {p n : Row} (hp : obs T p=true) (hn : obs T n=false) :
    ∃ w∈S, obs w p=true ∧ obs w n=false := by
  induction l with
  | done => exact ⟨T,by simp,hp,hn⟩
  | @join s R a b o ne fresh tail ih =>
    obtain ⟨w,hw,h1,h2⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl|hw
    · rw [obs_word] at h1 h2
      by_cases ha : obs a p=true ∧ obs a n=false
      · exact ⟨a,by simp,ha⟩
      · refine ⟨b,by simp,?_⟩
        cases o <;> cases av : obs a p <;> cases an : obs a n <;>
          cases bv : obs b p <;> cases bn : obs b n <;> simp_all [meetW]
    · exact ⟨w,by simp [hw],h1,h2⟩
end MonoFront64141

namespace MonoFront64141
def Covers (T : W) (roots av : Finset W) (f : Wire) :=
  ∃ w∈stock roots av, Toward (obs T) f (obs w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem in_stock {roots av : Finset W} {x} (hx : x∈av) : x∈stock roots av := by simp [stock,hx]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem covered_approx {T roots av f} {w} (h : w∈stock roots av) (eq : f=obs w) : Covers T roots av f :=
  ⟨w,h,eq ▸ toward_refl _ _⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem covers_mono {T roots av bv f} (sub : av⊆bv) (h : Covers T roots av f) : Covers T roots bv f := by
  obtain ⟨w,hw,ok⟩ := h
  refine ⟨w,?_,ok⟩
  simp only [stock,Finset.mem_insert,Finset.mem_union] at hw ⊢
  exact hw.imp_right (fun e => e.imp_right (fun m => m.imp_right (fun z => sub z)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem covers_const (T : W) (roots av : Finset W) (v : Bool) : Covers T roots av (fun _ => v) := by
  cases v
  · apply covered_approx (w:=0) (by simp [stock]); funext r; simp [obs]
  · apply covered_approx (w:=BitVec.allOnes 25) (by simp [stock]); funext r; simp only [obs,BitVec.getLsbD_allOnes,decide_eq_true r.isLt]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem word_idem (o : Bool) (a : W) : word o a a = a := by cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem word_const_left (o : Bool) (a b : W) (h : a=0 ∨ a=BitVec.allOnes 25) :
    word o a b = a ∨ word o a b = b := by rcases h with rfl|rfl <;> cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem word_const_right (o : Bool) (a b : W) (h : b=0 ∨ b=BitVec.allOnes 25) :
    word o a b = a ∨ word o a b = b := by rcases h with rfl|rfl <;> cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem prev_or_const {T roots p av} (front : Front T roots p av) {a} (h : a∈stock roots av) :
    a∈av ∨ (a=0 ∨ a=BitVec.allOnes 25) := by
  simp only [stock,Finset.mem_insert,Finset.mem_union] at h
  rcases h with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (front_root front h)
  · exact Or.inl h

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem cover_gate {T roots p av a b} (front : Front T roots p av)
    (ca : Covers T roots av a) (cb : Covers T roots av b) (o : Bool) :
    ∃ j ≤ p+1, ∃ next, Front T roots j next ∧ av⊆next ∧ Covers T roots next (meetW o a b) := by
  obtain ⟨x,hx,ex⟩ := ca
  obtain ⟨y,hy,ey⟩ := cb
  have ok : Toward (obs T) (meetW o a b) (obs (word o x y)) := by
    rw [obs_word]; exact toward_comb ex ey o
  by_cases f : Fresh T roots av (word o x y)
  · have old : word o x y ∉ stock roots av := fun h => by simpa [better_self] using f _ h
    have forbid : ¬(word o x y = x ∨ word o x y = y) := fun h => by rcases h with e|e <;> apply old <;> simp_all
    have ax : x∈av := (prev_or_const front hx).resolve_right (fun h => forbid (word_const_left o x y h))
    have ay : y∈av := (prev_or_const front hy).resolve_right (fun h => forbid (word_const_right o x y h))
    have ne : x≠y := by rintro rfl; exact forbid (Or.inl (word_idem o x))
    exact ⟨_,Nat.le_refl _,_,Front.add front ax ay ne f,Finset.subset_insert _ _,
      _,in_stock (Finset.mem_insert_self _ _),ok⟩
  · unfold Fresh at f
    push_neg at f
    obtain ⟨w,hw,hit⟩ := f
    exact ⟨p,by omega,av,front,Finset.Subset.refl _,w,hw,toward_trans ok (better_sound (by cases h : better T w (word o x y) <;> simp_all))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem finish_front {T roots p av} (front : Front T roots p av) (last : Covers T roots av (obs T))
    (nz : T≠0) (no : T≠BitVec.allOnes 25) : ∃ j ≤ p, ∃ st⊆roots, Live T roots j st := by
  obtain ⟨w,hw,ok⟩ := last
  have e : w=T := obs_inj (funext fun r => ok r rfl)
  subst w
  have mem := (prev_or_const front hw).resolve_right (fun h => h.elim nz no)
  simpa using front_back front (Finset.singleton_subset_iff.mpr mem) (Live.done (T:=T) (roots:=roots))
end MonoFront64141


namespace MonoContract64141

abbrev Row := Fin 25
abbrev Wire := Row → Bool

def comb (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r

def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def wcost (a : Wire) : Nat := by
  classical
  exact if Constant a then 1 else 0

noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum

def Avail (bank : List Wire) (a : Wire) : Prop := a ∈ bank ∨ Constant a

def Supply (bank xs : List Wire) : Prop := ∀ a ∈ xs, Avail bank a

def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, bank => bank = roots
  | p + 1, next => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ next = comb op a b :: bank

def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α :=
  if save then x :: xs else xs

def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op ka kb : Bool) (a b : Wire) (rest : List Wire),
      (a :: b :: rest).Perm zs ∧ Run goal s (comb op a b :: kept ka a (kept kb b rest))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) :
    Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr ⟨false, funext fun _ => by simp [comb]⟩
  · simpa [comb] using hb
  · simpa [comb] using hb
  · exact Or.inr ⟨true, funext fun _ => by simp [comb]⟩
  · exact Or.inr ⟨false, funext fun _ => by simp [comb]⟩
  · simpa [comb] using ha
  · simpa [comb] using ha
  · exact Or.inr ⟨true, funext fun _ => by simp [comb]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb op a b) := by
  obtain ⟨v, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  cases op <;> exact ⟨_, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma extend_comb (roots : List Wire) {p bank a b} (op : Bool)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb op a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧
      q + wcost a + wcost b ≤ p + 1 + wcost (comb op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_const op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [wcost, ca, cb, both_const op ca cb]
    · simp [wcost, ca, cb]
    · simp [wcost, ca, cb]
    · exact (c.elim ca cb).elim
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, a, b, hp, ha, hb, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, ca, cb]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) :
    wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem contraction {goal : Wire} (nc : ¬Constant goal) {s ws}
    (h : Run goal s ws) (roots : List Wire) {p bank}
    (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have he := (h.map wcost).sum_eq
      simpa [wmass] using he.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hp hsa hsb
    have ht : Supply T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc
        apply hs
        apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have he := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using he.symm
    have hcons : wmass (comb op a b :: kept ka a (kept kb b rest)) =
        wcost (comb op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩

def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma kept_map {α β : Type} (f : α → β) (k : Bool) (x : α) (l : List α) :
    (kept k x l).map f = kept k (f x) (l.map f) := by
  cases k <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma restrict_comb (f : Row → Row) (op : Bool) (a b : Wire) :
    restrictW f (comb op a b) = comb op (restrictW f a) (restrictW f b) := by
  cases op <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    have ht := ih tail
    simp only [List.map_cons, kept_map, restrict_comb] at ht
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f),
      by simpa using perm.map (restrictW f), ht⟩


def Toward (goal a b : Wire) : Prop := ∀ r, a r = goal r → b r = goal r

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma toward_comb {goal a b a' b' : Wire} (op : Bool)
    (ha : Toward goal a a') (hb : Toward goal b b') :
    Toward goal (comb op a b) (comb op a' b') := by
  intro r
  have la := ha r
  have lb := hb r
  cases op <;> cases hg : goal r <;> cases h1 : a r <;> cases h2 : b r <;>
    simp_all [comb]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma toward_kept {goal a b : Wire} {xs ys : List Wire} (k : Bool)
    (h : Toward goal a b) (tail : List.Forall₂ (Toward goal) xs ys) :
    List.Forall₂ (Toward goal) (kept k a xs) (kept k b ys) := by
  cases k
  · exact tail
  · exact List.Forall₂.cons h tail


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem run_toward {goal : Wire} {s ws reps} (h : Run goal s ws)
    (rel : List.Forall₂ (Toward goal) ws reps) : Run goal s reps := by
  induction s generalizing ws reps with
  | zero =>
    obtain ⟨aligned, pairs, perm⟩ := List.perm_comp_forall₂ h rel
    obtain ⟨r, rest, hr, hrest, eq⟩ := List.forall₂_cons_left_iff.mp pairs
    have empty := List.forall₂_nil_left_iff.mp hrest
    have same : r = goal := funext fun i => hr i rfl
    simpa [Run, eq, empty, same] using perm
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    obtain ⟨aligned, pairs, hp⟩ := List.perm_comp_forall₂ perm rel
    obtain ⟨a', xs, ha, hx, rfl⟩ := List.forall₂_cons_left_iff.mp pairs
    obtain ⟨b', rest', hb, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    have rel' := List.Forall₂.cons (toward_comb op ha hb)
      (toward_kept ka ha (toward_kept kb hb hrest))
    exact ⟨op, ka, kb, a', b', rest', hp, ih tail rel'⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem contraction_projected (f : Row → Row) {goal : Wire}
    (nc : ¬Constant (restrictW f goal)) {s ws reps} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank)
    (rel : List.Forall₂ (Toward (restrictW f goal)) (ws.map (restrictW f)) reps)
    (hs : Supply bank reps) :
    ∃ q next, Reach roots q next ∧ Avail next (restrictW f goal) ∧ q + wmass reps ≤ p + s :=
  contraction nc (run_toward (restrict_run f h) rel) roots hp hs

def constantCheck (a : Wire) : Bool :=
  (List.finRange 25).all (fun r => a r == a 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma constantCheck_eq_true {a : Wire} : constantCheck a = true ↔ Constant a := by
  constructor
  · intro h
    refine ⟨a 0, funext (fun r => ?_)⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp h r (by simp))
  · rintro ⟨b, rfl⟩
    simp [constantCheck]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma nonconstant_of_check {a : Wire} (h : constantCheck a = false) : ¬Constant a := by
  intro hc
  rw [constantCheck_eq_true.mpr hc] at h
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma wmass_eq_count (xs : List Wire) : wmass xs = xs.countP constantCheck := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change wcost a + wmass xs = (a :: xs).countP constantCheck
    rw [ih, List.countP_cons]
    cases hc : constantCheck a
    · have hn := nonconstant_of_check hc
      simp [wcost, hn]
    · have ht := constantCheck_eq_true.mp hc
      simp [wcost, ht, Nat.add_comm]

def towardCheck (goal a b : Wire) : Bool :=
  (List.finRange 25).all (fun r => a r != goal r || b r == goal r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma toward_of_check {goal a b : Wire} (h : towardCheck goal a b = true) :
    Toward goal a b := by
  intro r hr
  have hi := List.all_eq_true.mp h r (by simp)
  simpa [hr] using hi

def towardListCheck (goal : Wire) : List Wire → List Wire → Bool
  | [], [] => true
  | a :: as, b :: bs => towardCheck goal a b && towardListCheck goal as bs
  | _, _ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma towardList_of_check {goal : Wire} {as bs : List Wire}
    (h : towardListCheck goal as bs = true) : List.Forall₂ (Toward goal) as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [towardListCheck]
  | cons a as ih =>
    cases bs with
    | nil => simp [towardListCheck] at h
    | cons b bs =>
      simp only [towardListCheck, Bool.and_eq_true] at h
      exact List.Forall₂.cons (toward_of_check h.1) (ih h.2)

end MonoContract64141

namespace MonoFront64141

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem reach_front {T : W} {raw : List W} {p bank} (hr : MonoContract64141.Reach (raw.map obs) p bank) :
    ∃ q≤p, ∃ av, Front T raw.toFinset q av ∧
      ∀ v, MonoContract64141.Avail bank v → Covers T raw.toFinset av v := by
  induction p generalizing bank with
  | zero =>
    change bank=raw.map obs at hr
    subst bank
    refine ⟨0,by omega,raw.toFinset,Front.start,?_⟩
    intro v own
    rcases own with hv|⟨b,rfl⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact covered_approx (w:=w) (in_stock (by simpa using hw)) rfl
    · exact covers_const _ _ _ _
  | succ p ih =>
    obtain ⟨o,prev,a,b,hr,ha,hb,rfl⟩ := hr
    obtain ⟨q,hq,av,front,covered⟩ := ih hr
    obtain ⟨j,hj,next,nf,sub,cover⟩ := cover_gate front (covered _ ha) (covered _ hb) o
    refine ⟨j,by omega,next,nf,?_⟩
    intro v hv
    rcases hv with hv|hc
    · rcases List.mem_cons.mp hv with rfl|hm
      · exact cover
      · exact covers_mono sub (covered _ (Or.inl hm))
    · exact covers_mono sub (covered _ (Or.inr hc))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem reach_live {T : W} {raw : List W} {p bank} (hr : MonoContract64141.Reach (raw.map obs) p bank)
    (last : MonoContract64141.Avail bank (obs T)) (nz : T≠0) (no : T≠BitVec.allOnes 25) :
    ∃ j ≤ p, ∃ st⊆raw.toFinset, Live T raw.toFinset j st := by
  obtain ⟨q,hq,av,front,ok⟩ := reach_front (T:=T) hr
  obtain ⟨j,hj,st,hs,l⟩ := finish_front front (ok _ last) nz no
  exact ⟨j,by omega,st,hs,l⟩

open PEqualNP.CircuitLowerBounds
def rd (ws : List Wire) (i : Nat) : Wire := ws.getD i (fun _ => false)
def gateWire (ws : List Wire) (g : Gate) : Wire :=
  fun r => g.op.eval (g.inputs.map fun j => rd ws j r)
def wireStep (ws : List Wire) (g : Gate) := ws ++ [gateWire ws g]
def boolStep (ws : List Bool) (g : Gate) := ws ++ [g.op.eval (g.inputs.map fun j => ws.getD j false)]
def legal (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length≤2

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem rd_available {ws bank : List Wire} (carry : ∀ w∈ws, MonoContract64141.Avail bank w) (i : Nat) :
    MonoContract64141.Avail bank (rd ws i) := by
  unfold rd List.getD
  cases h : ws[i]? with
  | none => exact Or.inr ⟨false,rfl⟩
  | some v => exact carry _ (List.mem_of_getElem? h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem input_pair {ws : List Wire} {g : Gate} (leg : legal g) {bank} (carry : ∀ w∈ws, MonoContract64141.Avail bank w) :
    ∃ o a b, MonoContract64141.Avail bank a ∧ MonoContract64141.Avail bank b ∧
      gateWire ws g=MonoContract64141.comb o a b := by
  obtain ⟨op,args⟩ := g
  obtain ⟨ops,sz⟩ := leg
  rcases ops with rfl|rfl
  · cases args with
    | nil => exact ⟨false,fun _ => true,fun _ => true,Or.inr ⟨true,rfl⟩,Or.inr ⟨true,rfl⟩,rfl⟩
    | cons i rest =>
      cases rest with
      | nil => exact ⟨false,rd ws i,fun _ => true,rd_available carry _,Or.inr ⟨true,rfl⟩,rfl⟩
      | cons j rest =>
        have eq : rest=[] := by cases rest <;> simp_all
        subst rest
        exact ⟨false,rd ws i,rd ws j,rd_available carry _,rd_available carry _,by funext r; simp [gateWire,GateOp.eval,MonoContract64141.comb]⟩
  · cases args with
    | nil => exact ⟨true,fun _ => false,fun _ => false,Or.inr ⟨false,rfl⟩,Or.inr ⟨false,rfl⟩,rfl⟩
    | cons i rest =>
      cases rest with
      | nil => exact ⟨true,rd ws i,fun _ => false,rd_available carry _,Or.inr ⟨false,rfl⟩,rfl⟩
      | cons j rest =>
        have eq : rest=[] := by cases rest <;> simp_all
        subst rest
        exact ⟨true,rd ws i,rd ws j,rd_available carry _,rd_available carry _,by funext r; simp [gateWire,GateOp.eval,MonoContract64141.comb]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem circuit_reach_aux {roots p bank ws} (hr : MonoContract64141.Reach roots p bank)
    (carry : ∀ w∈ws, MonoContract64141.Avail bank w) (gs : List Gate) (lg : ∀ g∈gs,legal g) :
    ∃ st, MonoContract64141.Reach roots (p+gs.length) st ∧
      ∀ w∈gs.foldl wireStep ws, MonoContract64141.Avail st w := by
  induction gs generalizing p bank ws with
  | nil => exact ⟨bank,hr,carry⟩
  | cons g gs ih =>
    obtain ⟨o,a,b,ha,hb,eq⟩ := input_pair (lg g (by simp)) carry
    let st := gateWire ws g :: bank
    have ext : MonoContract64141.Reach roots (p+1) st := ⟨o,bank,a,b,hr,ha,hb,by rw [←eq]⟩
    have supplies : ∀ w∈wireStep ws g, MonoContract64141.Avail st w := by
      intro w hw
      rcases List.mem_append.mp hw with m|m
      · exact MonoContract64141.avail_cons _ (carry _ m)
      · obtain rfl := List.mem_singleton.mp m; exact Or.inl List.mem_cons_self
    obtain ⟨s,hs,ho⟩ := ih ext supplies (fun g h => lg g (List.mem_cons_of_mem _ h))
    exact ⟨s,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs,ho⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem eval_rd (ws : List Wire) (i : Nat) (r : Row) : (ws.map (fun v => v r)).getD i false=rd ws i r := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => cases i with | zero => rfl | succ i => exact ih _
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem eval_step (ws : List Wire) (g : Gate) (r : Row) :
    (wireStep ws g).map (fun v => v r)=boolStep (ws.map fun v => v r) g := by
  simp only [wireStep,boolStep,gateWire,List.map_append,List.map_cons,List.map_nil,eval_rd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem eval_scan (gs : List Gate) (ws : List Wire) (r : Row) :
    (gs.foldl wireStep ws).map (fun v => v r)=gs.foldl boolStep (ws.map fun v => v r) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons,ih,eval_step]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem circuit_reach {T : W} (raw : List W) (C : Circuit)
    (lg : ∀ g∈C.gates,legal g)
    (ev : ∀ r, C.eval (raw.map fun w => obs w r)=obs T r) :
    ∃ st, MonoContract64141.Reach (raw.map obs) C.gates.length st ∧ MonoContract64141.Avail st (obs T) := by
  obtain ⟨st,hs,ho⟩ := circuit_reach_aux (p:=0) (roots:=raw.map obs) (ws:=raw.map obs) rfl
    (fun w m => Or.inl m) C.gates lg
  have last := rd_available ho C.output
  have eq : rd (C.gates.foldl wireStep (raw.map obs)) C.output=obs T := by
    funext r; rw [←eval_rd,eval_scan]
    rw [List.map_map]
    exact ev r
  exact ⟨st,by simpa using hs,eq ▸ last⟩
end MonoFront64141

namespace MonoFront64141

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

def Dead (T : W) (raw : List W) (k : Nat) (ws : List W) :=
  ∀ t ≤ k, ¬Live T raw.toFinset t ws.toFinset
def canGate (T : W) (raw ws : List W) (z : W) :=
  !((0 :: BitVec.allOnes 25 :: raw ++ ws).any fun u => better T u z)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem gate_enabled {T raw ws z} (hf : Fresh T (List.toFinset raw) (List.toFinset ws) z) :
    canGate T raw ws z=true := by
  simp only [canGate,Bool.not_eq_true',List.any_eq_false]
  intro u hu
  simp [hf u (by simpa [stock] using hu)]

def nextOK (T : W) (raw : List W) (k : Nat) (ws : List W) (check : List W → Bool) :=
  !(ws.contains T) && (pairs ws).all fun (a,b,other) =>
    [false,true].all fun o =>
      let z := word o a b
      !(canGate T raw ws z) ||
        (keepChoices a b other).all fun r => decide (k+1 < r.length+1) || check (z::r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem word_comm (o : Bool) (a b : W) : word o a b=word o b a := by
  cases o <;> simp [word,BitVec.and_comm,BitVec.or_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem live_zero_shape {T roots S} (h : Live T roots 0 S) : S={T} := by cases h; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem live_succ_shape {T roots S t} (h : Live T roots (t+1) S) :
    ∃ (r : Finset W) (a b : W) (o : Bool), a≠b ∧ Fresh T roots S (word o a b) ∧
      Live T roots t (insert (word o a b) r) ∧ S=insert a (insert b r) := by
  cases h with | join e f c => exact ⟨_,_,_,_,e,f,c,rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem next_dead {T raw k ws check} (nd : ws.Nodup) (ok : nextOK T raw k ws check=true)
    (sound : ∀ s, s.Nodup → check s=true → Dead T raw k s) : Dead T raw (k+1) ws := by
  intro t ht h
  simp only [nextOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have out : T∉ws := by simpa using ok.1
  cases t with
  | zero =>
    have e : ws.toFinset={T} := live_zero_shape h
    apply out; exact List.mem_toFinset.mp (e ▸ Finset.mem_singleton_self T)
  | succ t =>
    obtain ⟨r,a,b,o,ne,hf,tail,hs⟩ := live_succ_shape h
    have ha : a∈ws := List.mem_toFinset.mp (by rw [hs]; simp)
    have hb : b∈ws := List.mem_toFinset.mp (by rw [hs]; simp)
    have act : ∀ (x y : W) (l : List W), (x,y,l)∈pairs ws →
        ws.Perm (x::y::l) → ws.toFinset=insert x (insert y r) →
        word o x y=word o a b → False := by
      intro x y l mem perm eq zw
      obtain ⟨rest,hrest,drest,hr⟩ := recover_kept perm nd eq
      have znot : word o a b∉rest := by
        intro hz
        have hw : word o a b∈ws.toFinset := by rw [eq]; simp [←hr,hz]
        have f := hf (word o a b) (in_stock hw)
        simp [better_self] at f
      have dn : (word o a b::rest).Nodup := List.nodup_cons.mpr ⟨znot,drest⟩
      have tail' : Live T raw.toFinset t (word o a b::rest).toFinset := by simpa [hr] using tail
      have width := live_width tail'
      rw [List.toFinset_card_of_nodup dn] at width
      have lean : ¬ k+1 < rest.length+1 := by simp at width; omega
      have gates := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ mem) o (by cases o <;> simp)
      rw [zw] at gates
      simp only [gate_enabled hf,Bool.not_true,Bool.false_or] at gates
      have hit := List.all_eq_true.mp gates _ hrest
      simp [lean] at hit
      exact sound _ dn hit t (by omega) tail'
    obtain ⟨l,mem,pm⟩ := pick_two ha hb ne
    rcases mem with m|m
    · exact act _ _ _ m pm hs rfl
    · exact act _ _ _ m (pm.trans (List.Perm.swap _ _ _)) (hs.trans (Finset.insert_comm _ _ _)) (word_comm _ _ _)

def counter (T : W) (p n : Row) (ws : List W) :=
  obs T p && !obs T n && !(ws.any fun w => obs w p && !obs w n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem counter_dead {T raw k p n ws} (hit : counter T p n ws=true) : Dead T raw k ws := by
  intro t ht h
  simp only [counter,Bool.and_eq_true,Bool.not_eq_true'] at hit
  obtain ⟨w,hw,ea,eb⟩ := live_sep h hit.1.1 hit.1.2
  have wh := List.any_eq_false.mp hit.2 w (List.mem_toFinset.mp hw)
  simp [ea,eb] at wh

def baseOK (T : W) (ws : List W) := !ws.contains T
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem base_dead {T raw ws} (ok : baseOK T ws=true) : Dead T raw 0 ws := by
  intro t ht h
  have e : t=0 := by omega
  subst t
  have he : ws.toFinset={T} := live_zero_shape h
  have hm : T∈ws := List.mem_toFinset.mp (he ▸ Finset.mem_singleton_self _)
  simp [baseOK,hm] at ok
end MonoFront64141


namespace MonoSlice64141

open MonoContract64141
open MonoFront64141 (W obs word obs_word Live Fresh stock better better_self better_sound obs_inj)

private lemma live_to_run_aux {T roots t S}
    (live : Live T roots t S) {ws : List W} (nd : ws.Nodup)
    (eqv : ws.toFinset = S) : Run (obs T) t (ws.map obs) := by
  induction live generalizing ws with
  | done =>
    have perm : [T].Perm ws :=
      List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact perm.map _
  | @join s rest a b op ne fresh tail ih =>
    let z := word op a b
    have zFresh : z ∉ insert a (insert b rest) := by
      intro hz
      have hzStock : z ∈ stock roots (insert a (insert b rest)) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
      have hf := fresh z hzStock
      rw [better_self] at hf
      contradiction
    let base := ((rest.erase a).erase b).toList
    let ka := decide (a ∈ rest)
    let kb := decide (b ∈ rest)
    let survivors := kept ka a (kept kb b base)
    have hBase : base.toFinset = (rest.erase a).erase b := by simp [base]
    have noA : a ∉ base := by simp [base]
    have noB : b ∉ base := by simp [base]
    have nBase : base.Nodup := Finset.nodup_toList _
    have nSurvivors : survivors.Nodup := by
      cases ha : ka <;> cases hb : kb <;> simp [survivors, kept, ha, hb, nBase, noA, noB, ne]
    have hSurvivors : survivors.toFinset = rest := by
      have keepSet (c : Bool) (x : W) (l : List W) :
          (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b base)).toFinset = rest
      rw [keepSet, keepSet, hBase]
      ext x
      by_cases ha : a ∈ rest <;> by_cases hb : b ∈ rest <;>
        by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all [ka, kb]
    have noZ : z ∉ survivors := by
      intro hz
      have hm : z ∈ rest := hSurvivors ▸ List.mem_toFinset.mpr hz
      exact zFresh (by simp [hm])
    have mapped := ih (ws := z :: survivors)
      (List.nodup_cons.mpr ⟨noZ, nSurvivors⟩) (by simp [z, hSurvivors])
    have perm : (a :: b :: base).Perm ws := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [ne, noA, noB, nBase]) nd
      rw [eqv]
      ext x
      by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all
    change Run (obs T) s ((z :: kept ka a (kept kb b base)).map obs) at mapped
    simp only [List.map_cons, kept_map, z, obs_word] at mapped
    exact ⟨op, ka, kb, obs a, obs b, base.map obs, perm.map _, mapped⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem live_to_run {T roots t} {ws : List W}
    (live : Live T roots t ws.toFinset) (nd : ws.Nodup) :
    Run (obs T) t (ws.map obs) :=
  live_to_run_aux live nd rfl


def pickRow (rows : List Nat) (i : Row) : Row :=
  ⟨rows.getD i.val 0 % 25, Nat.mod_lt _ (by decide)⟩

def projectWord (rows : List Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Row => obs w (pickRow rows i)))).cast (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma obs_projectWord (rows : List Nat) (w : W) :
    obs (projectWord rows w) = restrictW (pickRow rows) (obs w) := by
  funext r
  change (projectWord rows w).getLsbD r.val = obs w (pickRow rows r)
  unfold projectWord
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]

def ones : W := BitVec.allOnes 25

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma obs_zero : obs (0 : W) = (fun _ => false) := by
  funext r
  simp [obs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma obs_ones : obs ones = (fun _ => true) := by
  funext r
  simp only [obs, ones, BitVec.getLsbD_allOnes, r.isLt, decide_true]

def constWord (w : W) : Bool := w == 0 || w == ones

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma constWord_sound {w : W} (h : constWord w = true) : Constant (obs w) := by
  simp only [constWord, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact ⟨false, obs_zero⟩
  · exact ⟨true, obs_ones⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma constWord_complete {w : W} (h : Constant (obs w)) : constWord w = true := by
  obtain ⟨b, hb⟩ := h
  cases b
  · have eq := obs_inj (hb.trans obs_zero.symm)
    simp [constWord, eq]
  · have eq := obs_inj (hb.trans obs_ones.symm)
    simp [constWord, eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma nonconstant_of_word {w : W} (h : constWord w = false) : ¬Constant (obs w) := by
  intro hc
  rw [constWord_complete hc] at h
  contradiction

def constCount (ws : List W) : Nat := ws.countP constWord

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma wmass_obs (ws : List W) : wmass (ws.map obs) = constCount ws := by
  classical
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change wcost (obs w) + wmass (ws.map obs) = (w :: ws).countP constWord
    rw [ih, List.countP_cons]
    cases h : constWord w with
    | false => simp [wcost, constCount, nonconstant_of_word h]
    | true => simp [wcost, constCount, constWord_sound h, Nat.add_comm]

def numAvail (bank : List W) (w : W) : Bool := constWord w || bank.contains w

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma numAvail_sound {bank : List W} {w : W} (h : numAvail bank w = true) :
    Avail (bank.map obs) (obs w) := by
  simp only [numAvail, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hc | hm
  · exact Or.inr (constWord_sound hc)
  · exact Or.inl (List.mem_map_of_mem hm)

abbrev Prefix := List (Bool × Nat × Nat)

def prefixGate (bank : List W) (gate : Bool × Nat × Nat) : W :=
  word gate.1 (bank.getD gate.2.1 0) (bank.getD gate.2.2 0)

def prefixBank (bank : List W) : Prefix → List W
  | [] => bank
  | gate :: gates => prefixBank (prefixGate bank gate :: bank) gates

private lemma prefixGet_avail (bank : List W) (i : Nat) :
    Avail (bank.map obs) (obs (bank.getD i 0)) := by
  simp only [List.getD_eq_getElem?_getD]
  cases hi : bank[i]? with
  | none => exact Or.inr ⟨false, obs_zero⟩
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma prefix_reach_append (program : Prefix) (roots : List Wire) {p : Nat} {bank : List W}
    (reach : Reach roots p (bank.map obs)) :
    Reach roots (p + program.length) ((prefixBank bank program).map obs) := by
  induction program generalizing p bank with
  | nil => simpa [prefixBank] using reach
  | cons gate tail ih =>
    obtain ⟨op, i, j⟩ := gate
    have ext : Reach roots (p + 1) ((prefixGate bank (op,i,j) :: bank).map obs) := by
      refine ⟨op, _, _, _, reach, prefixGet_avail bank i, prefixGet_avail bank j, ?_⟩
      simp only [prefixGate, List.map_cons, obs_word]
      rfl
    simpa [prefixBank, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih ext

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem prefix_reach (roots : List W) (program : Prefix) :
    Reach (roots.map obs) program.length ((prefixBank roots program).map obs) := by
  simpa using prefix_reach_append program (roots.map obs) (p := 0) (bank := roots) rfl

def Lower (roots : List W) (goal : W) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs goal) → L ≤ p

def repsCheck (rows : List Nat) (goal : W) (bank : List W) : List W → List W → Bool
  | [], [] => true
  | w :: ws, r :: reps => better goal r (projectWord rows w) && numAvail bank r &&
      repsCheck rows goal bank ws reps
  | _, _ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma repsCheck_sound {rows : List Nat} {goal : W} {bank ws reps : List W}
    (check : repsCheck rows goal bank ws reps = true) :
    List.Forall₂ (Toward (obs goal)) ((ws.map obs).map (restrictW (pickRow rows))) (reps.map obs)
      ∧ Supply (bank.map obs) (reps.map obs) := by
  induction ws generalizing reps with
  | nil =>
    cases reps with
    | nil => exact ⟨List.Forall₂.nil, by simp [Supply]⟩
    | cons r rs => simp [repsCheck] at check
  | cons w ws ih =>
    cases reps with
    | nil => simp [repsCheck] at check
    | cons r rs =>
      simp only [repsCheck, Bool.and_eq_true] at check
      obtain ⟨⟨hbetter, havail⟩, htail⟩ := check
      obtain ⟨paired, supplied⟩ := ih htail
      have head : Toward (obs goal) (restrictW (pickRow rows) (obs w)) (obs r) := by
        rw [← obs_projectWord]
        exact better_sound hbetter
      refine ⟨List.Forall₂.cons head paired, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact numAvail_sound havail
      · exact supplied w hw

def sliceCheck (rows : List Nat) (parent child : W) (roots : List W)
    (program : Prefix) (ws reps : List W) (c : Nat) : Bool :=
  rows.length == 25 && projectWord rows parent == child && !constWord child &&
    repsCheck rows child (prefixBank roots program) ws reps && decide (c ≤ constCount reps)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem slice_bound_of_check {rows : List Nat} {parent child : W} {roots : List W}
    {program : Prefix} {ws reps : List W} {c L : Nat}
    (ok : sliceCheck rows parent child roots program ws reps c = true)
    (lower : Lower roots child L)
    {parentRoots t} (live : Live parent parentRoots t ws.toFinset) (nd : ws.Nodup) :
    L + c ≤ t + program.length := by
  simp only [sliceCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, hgoal⟩, hn⟩, hcheck⟩, hmass⟩ := ok
  have nchild : ¬Constant (obs child) := nonconstant_of_word (by simpa using hn)
  have goalEq := (obs_projectWord rows parent).symm.trans (congrArg obs hgoal)
  have nc : ¬Constant (restrictW (pickRow rows) (obs parent)) := by simpa only [goalEq] using nchild
  obtain ⟨paired, supplied⟩ := repsCheck_sound hcheck
  have related :
      List.Forall₂ (Toward (restrictW (pickRow rows) (obs parent)))
        ((ws.map obs).map (restrictW (pickRow rows))) (reps.map obs) := by
    simpa only [goalEq] using paired
  obtain ⟨q, next, hreach, havail, hbound⟩ :=
    contraction_projected (pickRow rows) nc (live_to_run live nd) (roots.map obs)
      (prefix_reach roots program) related supplied
  have lb := lower q next hreach (by simpa only [goalEq] using havail)
  rw [wmass_obs] at hbound
  omega


structure BoundPool where
  rows : List Nat
  target : W
  roots : List W
  program : Prefix
  bank : List W
  lower : Nat
  deriving Inhabited

def validPool (parent : W) (pool : BoundPool) : Bool :=
  pool.rows.length == 25 && projectWord pool.rows parent == pool.target &&
    !constWord pool.target && pool.bank == prefixBank pool.roots pool.program


def chooseRep (goal : W) (bank : List W) (wire : W) : Option W :=
  if better goal 0 wire then some 0
  else if better goal ones wire then some ones
  else bank.find? (fun r => better goal r wire)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma chooseRep_sound {goal wire : W} {bank : List W} {r : W}
    (found : chooseRep goal bank wire = some r) :
    better goal r wire = true ∧ numAvail bank r = true := by
  by_cases h0 : better goal 0 wire = true
  · rw [chooseRep, ite_eq_left h0] at found
    have hEq := Option.some.inj found
    subst r
    exact ⟨h0, by simp [numAvail, constWord]⟩
  · by_cases h1 : better goal ones wire = true
    · rw [chooseRep, ite_eq_right h0, ite_eq_left h1] at found
      have hEq := Option.some.inj found
      subst r
      exact ⟨h1, by simp [numAvail, constWord]⟩
    · rw [chooseRep, ite_eq_right h0, ite_eq_right h1] at found
      have hb := List.find?_some found
      have hmem := List.mem_of_find?_eq_some found
      exact ⟨hb, by simp [numAvail, hmem]⟩

def chooseReps (rows : List Nat) (goal : W) (bank : List W) : List W → Option (List W)
  | [] => some []
  | w :: ws => do
      let r ← chooseRep goal bank (projectWord rows w)
      let rs ← chooseReps rows goal bank ws
      pure (r :: rs)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma chooseReps_sound {rows : List Nat} {goal : W} {bank ws reps : List W}
    (found : chooseReps rows goal bank ws = some reps) :
    repsCheck rows goal bank ws reps = true := by
  induction ws generalizing reps with
  | nil =>
    simp [chooseReps] at found
    subst reps
    rfl
  | cons w ws ih =>
    cases h1 : chooseRep goal bank (projectWord rows w) with
    | none => simp [chooseReps, h1] at found
    | some r =>
      cases h2 : chooseReps rows goal bank ws with
      | none => simp [chooseReps, h1, h2] at found
      | some rs =>
        simp [chooseReps, h1, h2] at found
        subst reps
        have hr := chooseRep_sound h1
        simp [repsCheck, hr.1, hr.2, ih h2]


def poolCut (pool : BoundPool) (cap : Nat) (ws : List W) : Bool :=
  match chooseReps pool.rows pool.target pool.bank ws with
  | none => false
  | some reps => decide (cap + pool.program.length < pool.lower + constCount reps)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem poolCut_sound {parent : W} {pool : BoundPool} {cap : Nat} {ws : List W}
    (valid : validPool parent pool = true)
    (lower : Lower pool.roots pool.target pool.lower)
    (cut : poolCut pool cap ws = true)
    {parentRoots t} (live : Live parent parentRoots t ws.toFinset) (nd : ws.Nodup)
    (fits : t ≤ cap) : False := by
  cases h : chooseReps pool.rows pool.target pool.bank ws with
  | none => simp [poolCut, h] at cut
  | some reps =>
    have hlt : cap + pool.program.length < pool.lower + constCount reps := by
      simpa [poolCut, h] using cut
    have checked := chooseReps_sound h
    simp only [validPool, Bool.and_eq_true, beq_iff_eq] at valid
    obtain ⟨⟨⟨hlen, hgoal⟩, hnon⟩, hbank⟩ := valid
    have ok : sliceCheck pool.rows parent pool.target pool.roots pool.program ws reps
        (constCount reps) = true := by
      unfold sliceCheck
      rw [← hbank]
      simp [hlen, hgoal, hnon, checked]
    have bound := slice_bound_of_check ok lower live nd
    omega

end MonoSlice64141


namespace MonoDirect64141

open MonoContract64141 MonoSlice64141
open MonoFront64141 (W obs word obs_word Live better better_self better_sound obs_inj)

def betterOn (mask goal a z : W) : Bool :=
  better goal (a &&& mask) (z &&& mask)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma better_complete {T a z : W} (h : Toward (obs T) (obs z) (obs a)) :
    better T a z = true := by
  simp only [better, Bool.and_eq_true, beq_iff_eq]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have hv := h ⟨i,hi⟩ <;>
    cases ha : a.getLsbD i <;> cases hz : z.getLsbD i <;> cases ht : T.getLsbD i <;>
    simp_all [obs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma rows_in_mask {rows : List Nat} {mask : W}
    (covers : projectWord rows mask = ones) (r : Row) :
    obs mask (pickRow rows r) = true := by
  have eq := congrArg obs covers
  rw [obs_projectWord, obs_ones] at eq
  exact congrFun eq r

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma obs_mask {w mask : W} {r : Row} (cover : obs mask r = true) :
    obs (w &&& mask) r = obs w r := by
  change obs (word false w mask) r = obs w r
  rw [obs_word]
  simp [MonoFront64141.meetW, cover]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma betterOn_project {rows : List Nat} {mask goal child a z : W}
    (cover : projectWord rows mask = ones)
    (target : projectWord rows goal = child)
    (good : betterOn mask goal a z = true) :
    Toward (obs child) (obs (projectWord rows z)) (obs (projectWord rows a)) := by
  rw [obs_projectWord rows z, obs_projectWord rows a, ← target, obs_projectWord rows goal]
  intro r h
  have hMask := rows_in_mask cover r
  have hBetter := better_sound good (pickRow rows r)
  rw [obs_mask hMask, obs_mask hMask] at hBetter
  exact hBetter h

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma projectWord_zero (rows : List Nat) : projectWord rows (0 : W) = 0 := by
  apply obs_inj
  rw [obs_projectWord, obs_zero]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma projectWord_ones (rows : List Nat) : projectWord rows ones = ones := by
  apply obs_inj
  rw [obs_projectWord, obs_ones]
  rfl


structure DirectPool where
  data : BoundPool
  parent : W
  mask : W
  lifts : List (W × W)
  deriving Inhabited

def liftCheck (pool : DirectPool) (pair : W × W) : Bool :=
  numAvail pool.data.bank pair.1 &&
    better pool.data.target pair.1 (projectWord pool.data.rows pair.2)

def validDirectPool (parent : W) (pool : DirectPool) : Bool :=
  validPool parent pool.data && pool.parent == parent &&
    projectWord pool.data.rows pool.mask == ones && pool.lifts.all (liftCheck pool)


def chooseDirectRep (pool : DirectPool) (w : W) : Option W :=
  if betterOn pool.mask pool.parent 0 w then some 0
  else if betterOn pool.mask pool.parent ones w then some ones
  else (pool.lifts.find? (fun p => betterOn pool.mask pool.parent p.2 w)).map Prod.fst

private lemma chooseDirectRep_lift {pool : DirectPool} {w r : W}
    (lifted : pool.lifts.all (liftCheck pool) = true)
    (found : chooseDirectRep pool w = some r) :
    ∃ lift : W, betterOn pool.mask pool.parent lift w = true ∧
      numAvail pool.data.bank r = true ∧
      better pool.data.target r (projectWord pool.data.rows lift) = true := by
  by_cases h0 : betterOn pool.mask pool.parent 0 w = true
  · rw [chooseDirectRep, ite_eq_left h0] at found
    have eq := Option.some.inj found
    subst r
    exact ⟨0, h0, by simp [numAvail, constWord], by rw [projectWord_zero, better_self]⟩
  · by_cases h1 : betterOn pool.mask pool.parent ones w = true
    · rw [chooseDirectRep, ite_eq_right h0, ite_eq_left h1] at found
      have eq := Option.some.inj found
      subst r
      exact ⟨ones, h1, by simp [numAvail, constWord], by rw [projectWord_ones, better_self]⟩
    · rw [chooseDirectRep, ite_eq_right h0, ite_eq_right h1] at found
      cases hp : pool.lifts.find? (fun p => betterOn pool.mask pool.parent p.2 w) with
      | none => simp [hp] at found
      | some pair =>
        rw [hp] at found
        have eq : pair.1 = r := Option.some.inj found
        subst r
        have checked := List.all_eq_true.mp lifted pair (List.mem_of_find?_eq_some hp)
        simp only [liftCheck, Bool.and_eq_true] at checked
        have hit : betterOn pool.mask pool.parent pair.2 w = true :=
          List.find?_some (p := fun a : W × W => betterOn pool.mask pool.parent a.2 w) hp
        exact ⟨pair.2, hit, checked.1, checked.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma chooseDirectRep_sound {parent : W} {pool : DirectPool} {w r : W}
    (valid : validDirectPool parent pool = true) (found : chooseDirectRep pool w = some r) :
    better pool.data.target r (projectWord pool.data.rows w) = true ∧
      numAvail pool.data.bank r = true := by
  simp only [validDirectPool, Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨poolValid, parentEq⟩, covered⟩, lifted⟩ := valid
  simp only [validPool, Bool.and_eq_true, beq_iff_eq] at poolValid
  obtain ⟨⟨⟨_, target⟩, _⟩, _⟩ := poolValid
  obtain ⟨lift, direct, avail, agrees⟩ := chooseDirectRep_lift lifted found
  rw [parentEq] at direct
  have h := betterOn_project covered target direct
  exact ⟨better_complete (fun row hr => better_sound agrees row (h row hr)), avail⟩

def directReps (pool : DirectPool) : List W → Option (List W)
  | [] => some []
  | w :: ws => do
      let r ← chooseDirectRep pool w
      let rs ← directReps pool ws
      pure (r :: rs)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma directReps_sound {parent : W} {pool : DirectPool} {ws reps : List W}
    (valid : validDirectPool parent pool = true)
    (found : directReps pool ws = some reps) :
    repsCheck pool.data.rows pool.data.target pool.data.bank ws reps = true := by
  induction ws generalizing reps with
  | nil =>
    simp [directReps] at found
    subst reps
    rfl
  | cons w ws ih =>
    cases h1 : chooseDirectRep pool w with
    | none => simp [directReps, h1] at found
    | some r =>
      cases h2 : directReps pool ws with
      | none => simp [directReps, h1, h2] at found
      | some rs =>
        simp [directReps, h1, h2] at found
        subst reps
        have hr := chooseDirectRep_sound valid h1
        simp [repsCheck, hr.1, hr.2, ih h2]

def directPoolCut (pool : DirectPool) (cap : Nat) (ws : List W) : Bool :=
  match directReps pool ws with
  | none => false
  | some reps => decide (cap + pool.data.program.length < pool.data.lower + constCount reps)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem directPoolCut_sound {parent : W} {pool : DirectPool} {cap : Nat} {ws : List W}
    (valid : validDirectPool parent pool = true)
    (lower : Lower pool.data.roots pool.data.target pool.data.lower)
    (cut : directPoolCut pool cap ws = true)
    {parentRoots t} (live : Live parent parentRoots t ws.toFinset) (nd : ws.Nodup)
    (fits : t ≤ cap) : False := by
  cases h : directReps pool ws with
  | none => simp [directPoolCut, h] at cut
  | some reps =>
    have hlt : cap + pool.data.program.length < pool.data.lower + constCount reps := by
      simpa [directPoolCut, h] using cut
    have checked := directReps_sound valid h
    simp only [validDirectPool, Bool.and_eq_true, beq_iff_eq] at valid
    have poolValid := valid.1.1.1
    simp only [validPool, Bool.and_eq_true, beq_iff_eq] at poolValid
    obtain ⟨⟨⟨hlen, hgoal⟩, hnon⟩, hbank⟩ := poolValid
    have ok : sliceCheck pool.data.rows parent pool.data.target pool.data.roots
        pool.data.program ws reps (constCount reps) = true := by
      unfold sliceCheck
      rw [← hbank]
      simp [hlen, hgoal, hnon, checked]
    have bound := slice_bound_of_check ok lower live nd
    omega

end MonoDirect64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141
abbrev Judge := List W → Bool
def Valid (T : W) (raw : List W) (k : Nat) (f : Judge) :=
  ∀ ws, ws.Nodup → f ws=true → Dead T raw k ws
def failPair (T : W) (pairs : List (Row × Row)) (ws : List W) :=
  pairs.any fun (a,b) => counter T a b ws
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem failPair_sound {T raw k ps} : Valid T raw k (failPair T ps) := by
  intro ws nd hit
  obtain ⟨⟨a,b⟩,_,yes⟩ := List.any_eq_true.mp hit
  exact counter_dead yes
def widthTest (k : Nat) (ws : List W) := decide (k+1 < ws.length)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem width_valid {T raw k} : Valid T raw k (widthTest k) := by
  intro ws nd yes t ht h
  have w := live_width h
  rw [List.toFinset_card_of_nodup nd] at w
  have too : k+1 < ws.length := of_decide_eq_true yes
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem or_valid {T raw k f g} (hf : Valid T raw k f) (hg : Valid T raw k g) :
    Valid T raw k (fun ws => f ws || g ws) := by
  intro ws nd hit
  rcases Bool.or_eq_true_iff.mp hit with h|h
  · exact hf _ nd h
  · exact hg _ nd h

def rootCheck (raw : List W) (test : Judge) := raw.sublists.all test
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem root_lower {T raw L} (nd : raw.Nodup) (nz : T≠0) (no : T≠BitVec.allOnes 25)
    {test : Judge} (check : rootCheck raw test=true) (good : Valid T raw L test) :
    Lower raw T (L+1) := by
  intro p bank reach last
  by_contra! small
  obtain ⟨j,hj,S,sub,live⟩ := reach_live reach last nz no
  let ws := raw.filter (fun w => decide (w∈S))
  have n : ws.Nodup := nd.filter _
  have m : ws∈raw.sublists := List.mem_sublists.mpr List.filter_sublist
  have eq : ws.toFinset=S := by
    ext x
    constructor
    · intro hx; simpa [ws] using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    · intro hx; exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hx),by simp [hx]⟩)
  exact good _ n (List.all_eq_true.mp check _ m) j (by omega) (eq ▸ live)

def brute (T : W) (raw : List W) (ps : List (Row × Row)) : Nat → Judge
  | 0 => baseOK T
  | k+1 => fun ws => widthTest (k+1) ws || failPair T ps ws ||
    nextOK T raw k ws (brute T raw ps k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem brute_valid (T : W) (raw : List W) (ps : List (Row × Row)) (k : Nat) : Valid T raw k (brute T raw ps k) := by
  induction k with
  | zero => exact fun _ _ hit => base_dead hit
  | succ k ih =>
    apply or_valid (or_valid width_valid failPair_sound)
    exact fun _ nd ok => next_dead nd ok ih

def poolValid {T raw k} (p : DirectPool) (h : validDirectPool T p=true)
    (lb : Lower p.data.roots p.data.target p.data.lower) : Valid T raw k (directPoolCut p k) :=
  fun _ nd cut _ le live => directPoolCut_sound h lb cut live nd le
end MonoFront64141

namespace SortLeaf
open MonoFront64141 MonoSlice64141


def raw : List W := [2, 149, 299, 437, 588, 33553520, 33553998, 33554427]
def target : W := 127
def probes : List (Row × Row) := [(0, 7), (0, 8), (3, 9), (4, 7), (5, 8), (6, 9), (6, 10), (1, 8), (1, 9), (1, 10), (2, 7), (2, 9), (3, 8), (3, 10), (4, 8), (4, 10), (5, 7), (5, 10), (0, 9), (0, 10), (1, 7), (2, 8), (2, 10), (3, 7), (4, 9), (5, 9), (6, 7), (6, 8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem lower : Lower raw target 7 :=
  root_lower (L:=6) (test:=brute target raw probes 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (brute_valid _ _ _ _)
end SortLeaf

open PEqualNP.CircuitLowerBounds
open MonoFront64141
namespace SortCharge
abbrev Sig := Fin 128 → Bool
def read (ws : List Sig) (i : Nat) : Sig := ws.getD i (fun _ => false)
def gate (ws : List Sig) (g : Gate) : Sig := fun r => g.op.eval (g.inputs.map fun i => read ws i r)
def step (ws : List Sig) (g : Gate) := ws ++ [gate ws g]
def prj (rows : Row → Fin 128) (w : Sig) : Wire := fun r => w (rows r)
def Good (rows : Row → Fin 128) (T : W) (bank : List Wire) (w : Sig) :=
  ∃ z, MonoContract64141.Avail bank z ∧ Toward (obs T) (prj rows w) z

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem good_const {rows T bank} (b : Bool) : Good rows T bank (fun _ => b) :=
  ⟨fun _ => b, Or.inr ⟨b,rfl⟩, toward_refl _ _⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem good_cons {rows T bank w} (z : Wire) (h : Good rows T bank w) :
    Good rows T (z :: bank) w := by
  obtain ⟨a,ha,ht⟩ := h
  exact ⟨a, MonoContract64141.avail_cons _ ha, ht⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem good_read {rows T bank ws} (h : ∀ w∈ws, Good rows T bank w) (i : Nat) :
    Good rows T bank (read ws i) := by
  unfold read List.getD
  cases e : ws[i]? with
  | none => exact good_const false
  | some v => exact h _ (List.mem_of_getElem? e)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem good_gate {rows T bank roots p ws g} (reach : MonoContract64141.Reach roots p bank)
    (h : ∀ w∈ws, Good rows T bank w) (leg : legal g) :
    ∃ z, MonoContract64141.Reach roots (p+1) (z::bank) ∧ Good rows T (z::bank) (gate ws g) := by
  let projected := ws.map (prj rows)
  have rdproj (i : Nat) : prj rows (read ws i) = rd projected i := by
    unfold read rd projected List.getD
    rw [List.getElem?_map]
    cases e : ws[i]? <;> rfl
  have commute : prj rows (gate ws g) = gateWire projected g := by
    funext r
    simp only [prj,gate,gateWire]
    congr 1
    apply List.map_congr_left
    intro i _
    exact congrFun (rdproj i) r
  obtain ⟨o,a,b,ha,hb,eq⟩ := input_pair (ws:=projected) (bank:=projected) leg (fun w hw => Or.inl hw)
  have supply (v : Wire) (hv : MonoContract64141.Avail projected v) :
      ∃ w, MonoContract64141.Avail bank w ∧ Toward (obs T) v w := by
    rcases hv with mem | ⟨c,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      exact h _ hx
    · exact ⟨_,Or.inr ⟨c,rfl⟩,toward_refl _ _⟩
  obtain ⟨a',ha',aa⟩ := supply _ ha
  obtain ⟨b',hb',bb⟩ := supply _ hb
  refine ⟨MonoContract64141.comb o a' b',⟨o,bank,a',b',reach,ha',hb',rfl⟩,MonoContract64141.comb o a' b',Or.inl (by simp),?_⟩
  rw [commute,eq]
  exact toward_comb aa bb o

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem base_mem {roots bank p} (hr : MonoContract64141.Reach roots p bank) {w} (h : w ∈ roots) :
    w ∈ bank := by
  induction p generalizing bank with
  | zero => change bank=roots at hr; simpa [hr] using h
  | succ p ih =>
    obtain ⟨_,prev,_,_,hp,_,_,rfl⟩ := hr
    exact List.mem_cons_of_mem _ (ih hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem grow {m} (rows : Row → Fin 128) (T : W) (roots : List Wire) (labels : Fin m → Sig)
    (inj : Function.Injective labels) (donor : ∀ j, Good rows T roots (labels j))
    (gs : List Gate) (leg : ∀ g∈gs, legal g) (ws : List Sig) (p : Nat) (bank : List Wire)
    (hr : MonoContract64141.Reach roots p bank)
    (ok : ∀ w∈ws, Good rows T bank w) (used : Finset (Fin m))
    (marked : ∀ j, labels j ∈ ws → j ∈ used) :
    ∃ q next, ∃ seen : Finset (Fin m), MonoContract64141.Reach roots q next ∧
      (∀ w∈gs.foldl step ws, Good rows T next w) ∧
      (∀ j, labels j ∈ gs.foldl step ws → j ∈ seen) ∧
      q + seen.card ≤ p + used.card + gs.length := by
  classical
  induction gs generalizing ws p bank used with
  | nil => exact ⟨_,_,_,hr,ok,marked,by simp⟩
  | cons g gs ih =>
    have tail : ∀ a∈gs, legal a := fun a h => leg a (by simp [h])
    by_cases e : ∃ j, gate ws g = labels j
    · obtain ⟨j,hj⟩ := e
      obtain ⟨b,hb,prox⟩ := donor j
      have hb' : MonoContract64141.Avail bank b := hb.imp (base_mem hr) id
      have ok' : ∀ w∈step ws g, Good rows T bank w := by
        intro w hw
        simp only [step,List.mem_append,List.mem_singleton] at hw
        rcases hw with mem|rfl
        · exact ok _ mem
        · exact hj ▸ (show Good rows T bank (labels j) from ⟨b,hb',prox⟩)
      have mk : ∀ i, labels i ∈ step ws g → i ∈ insert j used := by
        intro i hi
        simp only [step,List.mem_append,List.mem_singleton] at hi
        rcases hi with mem|eq
        · exact Finset.mem_insert_of_mem (marked i mem)
        · exact Finset.mem_insert.mpr (Or.inl (inj (eq.trans hj)))
      obtain ⟨q,n,s,h1,h2,h3,h4⟩ := ih tail (step ws g) p bank hr ok' (insert j used) mk
      exact ⟨q,n,s,h1,h2,h3,by have h5 := Finset.card_insert_le j used; simp only [List.length_cons]; omega⟩
    · obtain ⟨z,hz,good⟩ := good_gate hr ok (leg g (by simp))
      have ok' : ∀ w∈step ws g, Good rows T (z::bank) w := by
        intro w hw
        simp only [step,List.mem_append,List.mem_singleton] at hw
        exact hw.elim (fun x => good_cons _ (ok _ x)) (fun eq => eq ▸ good)
      have mk : ∀ i, labels i ∈ step ws g → i ∈ used := by
        intro i hi
        simp only [step,List.mem_append,List.mem_singleton] at hi
        exact hi.elim (marked i) (fun eq => False.elim (e ⟨i,eq.symm⟩))
      obtain ⟨q,n,s,h1,h2,h3,h4⟩ := ih tail (step ws g) (p+1) (z::bank) hz ok' used mk
      exact ⟨q,n,s,h1,h2,h3,by simp only [List.length_cons]; omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem read_eval (ws : List Sig) (i : Nat) (r : Fin 128) :
    (ws.map (fun v => v r)).getD i false = read ws i r := by
  unfold read List.getD
  rw [List.getElem?_map]
  cases ws[i]? <;> rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem step_eval (ws : List Sig) (g : Gate) (r : Fin 128) :
    (step ws g).map (fun v => v r) = boolStep (ws.map fun v => v r) g := by
  simp only [step,boolStep,gate,List.map_append,List.map_cons,List.map_nil,read_eval]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem scan_eval (gs : List Gate) (ws : List Sig) (r : Fin 128) :
    (gs.foldl step ws).map (fun v => v r) = gs.foldl boolStep (ws.map fun v => v r) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons,ih,step_eval]
end SortCharge

open PEqualNP.CircuitLowerBounds
open MonoFront64141 SortCharge
namespace SortBound


def roots : List W := [2, 149, 299, 437, 588, 33553520, 33553998, 33554427]
def target : W := 127
def rows (r : Row) : Fin 128 := ([10, 12, 18, 24, 66, 72, 80, 3, 9, 17, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65] : List (Fin 128)).getD r.val 0
def tabs : List Nat := [226854911280625642296618575572039106560, 340282366920938463457225692740531694250, 319019586840962221640188233472310046720, 340204481279619869170981983351330635760, 340277174624079928654192539534171832320, 340282366920937254556001736876302991360, 212679724560641481081929431344260055040, 333194773560946382854877377700089098240, 272221739699263942923354031627337465856, 340281328461566756501538193852248935628, 340204481279619869164834476056452836000, 340282366920938463463373200035409494010, 170141183460469231731687303715884105728, 314760280799436192273596159255713415168, 333194773560945199127310167758161838080, 340282366920938438283568946818230251520, 340203443057936276578590170139806697600, 340282366683250349087782499768895074028, 309090292629915404923681486097266769920, 338864761730465986477224840916608483328, 340282366683250349087781092376831389416, 340282366920938463463374607427473178622, 338791052110858314210509164841768321024, 340277152677543948845305846214646859904, 340282366683250323926422175837002981376, 340282366920938463444927863358058659560, 309048105208036289130304947596971474944, 338833239532737430003885703342063616000, 340277152519085185895079246080856064000, 340282366841709086876648775970793777280, 340282366920938463444927863353763626728, 340282366920938463463374607431768211454, 340282366920938463408034375197754457280]
def label (i : Fin 32) (r : Fin 128) := (tabs.getD i.val 0).testBit r.val
def lastTab (r : Fin 128) := (tabs.getD 32 0).testBit r.val
def input (j : Fin 7) (r : Fin 128) := r.val.testBit j.val
def inrep (j : Fin 7) : W := ([2, 149, 2, 299, 588, 2, 33553520] : List W).getD j.val 0
def donorrep (j : Fin 32) : W := ([2, 33553520, 2, 299, 2, 588, 2, 2, 2, 149, 299, 33554427, 2, 2, 2, 33553998, 2, 437, 2, 2, 437, 33554431, 2, 2, 2, 33554431, 2, 2, 2, 2, 33554431, 33554431] : List W).getD j.val 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma representative {z : W} (h : z∈roots ∨ z=BitVec.allOnes 25) :
    MonoContract64141.Avail (roots.map obs) (obs z) := by
  rcases h with h|rfl
  · exact Or.inl (List.mem_map.mpr ⟨_,h,rfl⟩)
  · exact Or.inr ⟨true,funext fun r => by simp only [obs,BitVec.getLsbD_allOnes,decide_eq_true r.isLt]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma goodInputs (i : Fin 7) : Good rows target (roots.map obs) (input i) := by
  refine ⟨obs (inrep i),representative (?_ : inrep i∈roots ∨ inrep i=BitVec.allOnes 25),?_⟩
  · exact (show ∀ j : Fin 7, inrep j∈roots ∨ inrep j=BitVec.allOnes 25 by decide +kernel) i
  · exact (show ∀ (j : Fin 7) (r : Row), input j (rows r)=obs target r → obs (inrep j) r=obs target r by decide +kernel) i
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma goodDonors (i : Fin 32) : Good rows target (roots.map obs) (label i) := by
  refine ⟨obs (donorrep i),representative (?_ : donorrep i∈roots ∨ donorrep i=BitVec.allOnes 25),?_⟩
  · exact (show ∀ j : Fin 32, donorrep j∈roots ∨ donorrep j=BitVec.allOnes 25 by decide +kernel) i
  · exact (show ∀ (j : Fin 32) (r : Row), label j (rows r)=obs target r → obs (donorrep j) r=obs target r by decide +kernel) i
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma inj : Function.Injective label := by
  intro i j eq
  have h : ∀ a b : Fin 32, a=b ∨ ∃ r : Fin 128, label a r ≠ label b r := by decide +kernel
  exact (h i j).resolve_right (fun ⟨r,hr⟩ => hr (congrFun eq r))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma initial (j : Fin 32) : label j ∉ List.ofFn input := by
  intro mem
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp mem
  have h : ∀ (a : Fin 7) (b : Fin 32), ∃ r : Fin 128, input a r ≠ label b r := by decide +kernel
  obtain ⟨r,hr⟩ := h i j
  exact hr (congrFun hi r)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma label_read {ws : List Sig} {i : Nat} {j : Fin 32} (eq : SortCharge.read ws i=label j) : label j ∈ ws := by
  unfold SortCharge.read List.getD at eq
  cases e : ws[i]? with
  | none =>
    rw [e] at eq
    obtain ⟨r,hh⟩ := (show ∀ a : Fin 32, ∃ r : Fin 128, label a r = true by decide +kernel) j
    have bad := congrFun eq r
    change false = label j r at bad
    simp_all
  | some v =>
    rw [e] at eq
    change v = label j at eq
    exact eq ▸ List.mem_of_getElem? e
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma indexCode : ∀ r : Fin 128, (Finset.sum Finset.univ fun j : Fin 7 =>
    if input j r = true then 2 ^ j.val else 0) = r.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma lastProject : prj rows lastTab=obs target := by
  funext r
  exact (show ∀ r : Row, lastTab (rows r)=obs target r by decide +kernel) r
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem main (floor : MonoSlice64141.Lower roots target 7) : (∀ f : Fin 33 → (Fin 7 → Bool) → Bool, (∀ (j : Fin 33) (x : Fin 7 → Bool), f j x = Nat.testBit ([226854911280625642296618575572039106560, 340282366920938463457225692740531694250, 319019586840962221640188233472310046720, 340204481279619869170981983351330635760, 340277174624079928654192539534171832320, 340282366920937254556001736876302991360, 212679724560641481081929431344260055040, 333194773560946382854877377700089098240, 272221739699263942923354031627337465856, 340281328461566756501538193852248935628, 340204481279619869164834476056452836000, 340282366920938463463373200035409494010, 170141183460469231731687303715884105728, 314760280799436192273596159255713415168, 333194773560945199127310167758161838080, 340282366920938438283568946818230251520, 340203443057936276578590170139806697600, 340282366683250349087782499768895074028, 309090292629915404923681486097266769920, 338864761730465986477224840916608483328, 340282366683250349087781092376831389416, 340282366920938463463374607427473178622, 338791052110858314210509164841768321024, 340277152677543948845305846214646859904, 340282366683250323926422175837002981376, 340282366920938463444927863358058659560, 309048105208036289130304947596971474944, 338833239532737430003885703342063616000, 340277152519085185895079246080856064000, 340282366841709086876648775970793777280, 340282366920938463444927863353763626728, 340282366920938463463374607431768211454, 340282366920938463408034375197754457280].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 7 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 33 → ℕ), gates.length ≤ 38 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 33) (x : Fin 7 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x)) := by

  intro f hf ⟨gs,out,cap,leg,correct⟩
  let start := List.ofFn input
  let wires := gs.foldl step start
  have real (j : Fin 33) : SortCharge.read wires (out j) = fun r => (tabs.getD j.val 0).testBit r.val := by
    funext r
    rw [←read_eval,scan_eval]
    have mapStart : start.map (fun v => v r) = List.ofFn (fun i => input i r) := by
      simp [start,List.map_ofFn,Function.comp_def]
    rw [mapStart]
    have h := (correct j (fun i => input i r)).trans (hf j (fun i => input i r))
    rw [indexCode r] at h
    exact h
  obtain ⟨q,bank,seen,reach,good,marked,count⟩ :=
    grow rows target (roots.map obs) label inj goodDonors gs leg start 0 _ rfl
      (fun w hw => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact goodInputs i)
      ∅ (fun j h => (initial j h).elim)
  have allmem (j : Fin 32) : j ∈ seen := marked j (label_read (real j.castSucc))
  have allseen : seen = Finset.univ := Finset.eq_univ_of_forall allmem
  obtain ⟨z,hz,better⟩ := good_read good (out (Fin.last 32))
  have lastEq : SortCharge.read wires (out (Fin.last 32))=lastTab := real _
  change Toward (obs target) (prj rows (SortCharge.read wires (out (Fin.last 32)))) z at better
  rw [lastEq,lastProject] at better
  have eq : z=obs target := funext fun r => better r rfl
  have lower := floor q bank reach (eq ▸ hz)
  rw [allseen] at count
  simp at count
  omega
end SortBound
end PEqualNP.Outside.L_meta_97504_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem PEqualNP.Outside.L_meta_97504 : (∀ f : Fin 33 → (Fin 7 → Bool) → Bool, (∀ (j : Fin 33) (x : Fin 7 → Bool), f j x = Nat.testBit ([226854911280625642296618575572039106560, 340282366920938463457225692740531694250, 319019586840962221640188233472310046720, 340204481279619869170981983351330635760, 340277174624079928654192539534171832320, 340282366920937254556001736876302991360, 212679724560641481081929431344260055040, 333194773560946382854877377700089098240, 272221739699263942923354031627337465856, 340281328461566756501538193852248935628, 340204481279619869164834476056452836000, 340282366920938463463373200035409494010, 170141183460469231731687303715884105728, 314760280799436192273596159255713415168, 333194773560945199127310167758161838080, 340282366920938438283568946818230251520, 340203443057936276578590170139806697600, 340282366683250349087782499768895074028, 309090292629915404923681486097266769920, 338864761730465986477224840916608483328, 340282366683250349087781092376831389416, 340282366920938463463374607427473178622, 338791052110858314210509164841768321024, 340277152677543948845305846214646859904, 340282366683250323926422175837002981376, 340282366920938463444927863358058659560, 309048105208036289130304947596971474944, 338833239532737430003885703342063616000, 340277152519085185895079246080856064000, 340282366841709086876648775970793777280, 340282366920938463444927863353763626728, 340282366920938463463374607431768211454, 340282366920938463408034375197754457280].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 7 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 33 → ℕ), gates.length ≤ 38 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 33) (x : Fin 7 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x)) :=
  PEqualNP.Outside.L_meta_97504_aux.SortBound.main PEqualNP.Outside.L_meta_97504_aux.SortLeaf.lower
