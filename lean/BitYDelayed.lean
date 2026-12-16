module

public import BitYChoices

@[expose] public section

/-! Demand-driven course-of-values recursion. A predecessor table is a
closure. Its two operations ask for the predecessor result or its table.
Neither operation is performed by constructing a table. -/
namespace BitYDelayed
open BitXCode
universe u v
variable {A : Sort u} {B : Sort v}

def LazyPair (R : Rel A) (S : Rel B) : Rel (PProd A B) :=
  fun p v => (∃ x, Apply v .nil x ∧ R p.fst x) ∧
    (∃ y, Apply v (.bit true) y ∧ S p.snd y)

theorem first (R : Rel A) (S : Rel B) (ρ : T) :
    Realizes (Arrow (LazyPair R S) (fun _ => R)) (@PProd.fst A B)
      (.lam (.app .arg (.literal .nil))) ρ := by
  apply Realizes.lam
  intro a v hv
  obtain ⟨b,hb,r⟩ := hv.1
  exact ⟨b,hb.run .arg .literal,r⟩

theorem second (R : Rel A) (S : Rel B) (ρ : T) :
    Realizes (Arrow (LazyPair R S) (fun _ => S)) (@PProd.snd A B)
      (.lam (.app .arg (.literal (.bit true)))) ρ := by
  apply Realizes.lam
  intro a v hv
  obtain ⟨b,hb,r⟩ := hv.2
  exact ⟨b,hb.run .arg .literal,r⟩

theorem make (R : Rel A) (S : Rel B) (ρ : T) :
    Realizes (Arrow R (fun _ => Arrow S (fun _ => LazyPair R S))) (@PProd.mk A B)
      (.lam (.lam (.lam (.branch .arg (index 2) (index 1))))) ρ := by
  apply Realizes.lam
  intro a v hv
  apply Realizes.lam
  intro b w hw
  exact ⟨_,.lam,⟨v,⟨_,_,rfl,.no .arg (lookup_frame 2 v rfl)⟩,hv⟩,
    ⟨w,⟨_,_,rfl,.yes .arg (lookup_frame 1 w rfl)⟩,hw⟩⟩

def NumBelow {M : ℕ → Sort u} (Q : ∀ i, Rel (M i)) :
    (i : ℕ) → Rel (@Nat.below M i)
  | 0 => Erased _
  | i+1 => LazyPair (Q i) (NumBelow Q i)

def ListBelow {α : Type v} {M : List α → Sort u} (Q : ∀ xs, Rel (M xs)) :
    (xs : List α) → Rel (@List.below α M xs)
  | [] => Erased _
  | _::xs => LazyPair (Q xs) (ListBelow Q xs)

def prev (next : T) : T :=
  .branch (.fst .outer) (.literal .nil) (.app (.snd .outer) next)

def body (next : T) : T :=
  .branch .arg (.app (.app (index 2) (.fst .outer)) (prev next)) (prev next)

def delay (next x step cap : T) : T :=
  .pair (body next) (.pair x (.pair (.lam (body next)) (.pair step cap)))

def frame (next x step cap q : T) : T := .pair q (delay next x step cap)

def go (next : T) : T := .app (.lam (.lam (body next))) (.fst .outer)
def call (next : T) : T := .app (go next) (.literal .nil)
def smaller : T := .app predCode (.fst .outer)
def tail : T := .snd (.fst .outer)

variable {next x step cap : T}

theorem delayed {R : Rel A} {S : Rel B} (a : PProd A B) {t : T}
    (children : ∀ q, Eval (prev next) (frame next x step cap q) t)
    (ok : S a.snd t) {f y : T} (invoke : Apply step x f)
    (result : Apply f t y) (value : R a.fst y) :
    LazyPair R S a (delay next x step cap) := by
  refine ⟨⟨y,⟨_,_,rfl,.no .arg ?_⟩,value⟩,
    ⟨t,⟨_,_,rfl,.yes .arg (children _)⟩,ok⟩⟩
  exact result.run (invoke.run (lookup_frame 2 step rfl) (Eval.left .outer)) (children _)

theorem empty (next step cap q : T) :
    Eval (prev next) (frame next .nil step cap q) .nil :=
  .no (Eval.left .outer) .literal

theorem more {a b y q : T} (h : Eval next (frame next (.pair a b) step cap q) y) :
    Eval (prev next) (frame next (.pair a b) step cap q) (delay next y step cap) :=
  .yes (Eval.left .outer) (.app (Eval.right .outer) h .lam)

section Number
variable {M : ℕ → Sort u}
abbrev Handler (Q : ∀ i, Rel (M i)) :=
  Arrow RN (fun i => Arrow (NumBelow Q i) (fun _ => Q i))

theorem num_loop (Q : ∀ i, Rel (M i)) (i : ℕ) (f : ∀ i, @Nat.below M i → M i)
    (v cap : T) (hv : Handler Q f v) :
    LazyPair (Q i) (NumBelow Q i) (@Nat.brecOn.go M i f) (delay smaller (num i) v cap) := by
  induction i with
  | zero =>
    obtain ⟨_,ev,h⟩ := hv 0 (num 0) rfl
    obtain ⟨_,ew,r⟩ := h PUnit.unit .nil rfl
    exact delayed _ (fun q => by rw [num_zero]; exact empty _ _ _ _) rfl ev ew r
  | succ i ih =>
    obtain ⟨_,ev,h⟩ := hv (i+1) (num (i+1)) rfl
    obtain ⟨_,ew,r⟩ := h (@Nat.brecOn.go M i f) _ ih
    refine delayed _ (fun q => ?_) ih ev ew r
    have dec : Eval smaller (frame smaller (num (i+1)) v cap q) (num i) :=
      pred_eval (n:=i+1) (Eval.left .outer)
    rw [num_pos (Nat.succ_pos i)] at dec ⊢
    exact more dec

theorem num_brec (Q : ∀ i, Rel (M i)) (ρ : T) :
    Realizes (Arrow RN (fun i => Arrow (Handler Q) (fun _ => Q i))) (@Nat.brecOn M)
      (.lam (.lam (call smaller))) ρ := by
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro f v hv
  obtain ⟨y,ev,r⟩ := (num_loop Q i f v
    (.pair (call smaller) (.pair (num i) (.pair (.lam (call smaller)) ρ))) hv).1
  exact ⟨y,ev.run (.app .lam (Eval.left .outer) .lam) .literal,r⟩

theorem num_go (Q : ∀ i, Rel (M i)) (ρ : T) :
    Realizes (Arrow RN (fun i => Arrow (Handler Q) (fun _ => LazyPair (Q i) (NumBelow Q i))))
      (@Nat.brecOn.go M) (.lam (.lam (go smaller))) ρ := by
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro f v hv
  exact ⟨_,.app .lam (Eval.left .outer) .lam,num_loop Q i f v _ hv⟩

end Number

section Lists
variable {α : Type v} {M : List α → Sort u}
abbrev ListHandler (R : Rel α) (Q : ∀ i, Rel (M i)) :=
  Arrow (RL R) (fun i => Arrow (ListBelow Q i) (fun _ => Q i))

theorem list_loop (R : Rel α) (Q : ∀ i, Rel (M i)) (xs : List α) (x : T) (hx : RL R xs x)
    (f : ∀ i, @List.below α M i → M i) (v cap : T) (hv : ListHandler R Q f v) :
    LazyPair (Q xs) (ListBelow Q xs) (@List.brecOn.go α M xs f) (delay tail x v cap) := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨_,ev,h⟩ := hv [] x hx
    obtain ⟨_,ew,r⟩ := h PUnit.unit .nil rfl
    change x = .nil at hx
    subst x
    exact delayed _ (empty _ _ _) rfl ev ew r
  | cons a as ih =>
    obtain ⟨b,t,rfl,hb,ht⟩ := hx
    obtain ⟨_,ev,h⟩ := hv (a::as) (.pair b t) ⟨_,_,rfl,hb,ht⟩
    obtain ⟨_,ew,r⟩ := h (@List.brecOn.go α M as f) _ (ih t ht)
    exact delayed _ (fun _ => more (Eval.right (Eval.left .outer))) (ih t ht) ev ew r

theorem list_brec (R : Rel α) (Q : ∀ i, Rel (M i)) (ρ : T) :
    Realizes (Arrow (RL R) (fun i => Arrow (ListHandler R Q) (fun _ => Q i)))
      (@List.brecOn α M) (.lam (.lam (call tail))) ρ := by
  apply Realizes.lam
  intro i x hx
  apply Realizes.lam
  intro f v hv
  obtain ⟨y,ev,r⟩ := (list_loop R Q i x hx f v
    (.pair (call tail) (.pair x (.pair (.lam (call tail)) ρ))) hv).1
  exact ⟨y,ev.run (.app .lam (Eval.left .outer) .lam) .literal,r⟩

theorem list_go (R : Rel α) (Q : ∀ i, Rel (M i)) (ρ : T) :
    Realizes (Arrow (RL R) (fun i => Arrow (ListHandler R Q)
      (fun _ => LazyPair (Q i) (ListBelow Q i)))) (@List.brecOn.go α M)
      (.lam (.lam (go tail))) ρ := by
  apply Realizes.lam
  intro i x hx
  apply Realizes.lam
  intro f v hv
  exact ⟨_,.app .lam (Eval.left .outer) .lam,list_loop R Q i x hx f v _ hv⟩

end Lists
end BitYDelayed
#print axioms BitYDelayed.list_brec
#print axioms BitYDelayed.num_brec
