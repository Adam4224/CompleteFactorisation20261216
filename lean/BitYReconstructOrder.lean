module

public import BitYReconstructLists

@[expose] public section

/-! Charged coefficient addition and scaling. The allowance depends
on the width of the debit. Each coefficient operation retains its own
linear or asymmetric source price. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitPublicOrderClock (Run width addTicks mulTicks addRun scaleRun signedProduct signed_value)
open LiteralPublicOrder (Word)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

def itemWork (B : ℕ) := feeBook B+300
def wordWork (B : ℕ) := itemWork B+loopOver B+100

private theorem item_room {B w fee : ℕ} (fw : w≤fee) (pos : 0<fee) :
    10*fee+68*w+feeBook B+60 ≤ itemWork B*fee := by
  have h := Nat.le_mul_of_pos_right (feeBook B+60) pos
  calc
    _ ≤ 78*fee+(feeBook B+60)*fee := by omega
    _ = (78+(feeBook B+60))*fee := (Nat.add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold itemWork; omega)

theorem add_ticks_width (A : ℕ) (a b : ℤ) : width a+width b+1≤addTicks A a b :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem mul_ticks_width (A : ℕ) (a b : ℤ) : width a+width b+1≤mulTicks A a b := by
  have h : width a+width b+1≤(width a+1)*(width b+1) := by nlinarith
  unfold mulTicks
  rw [Nat.mul_assoc]
  exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem map_count_le {X : Type*} (f : X → ℕ) {xs : List X}
    (h : ∀ x∈xs,0<f x) : xs.length≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have v := h x List.mem_cons_self
    have w := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

def scaleHead : T :=
  .mk (mulInt (.snd .outer) .arg) (mulDebit (.fst .outer) (.snd .outer) .arg)

def scaleCode (M X P : T) :=
  meterMap (.mk (.literal scaleHead) (.mk M X)) (suc M) P

def scaleOne (A : ℕ) (a b : ℤ) : Run ℤ := (signedProduct a b,mulTicks A a b)

theorem scale_frame {A B : ℕ} {a b : ℤ} (fit : (mulTicks A a b).size≤B) :
    Call (.pair scaleHead (.pair (num A) (integer a))) (integer b)
      (runTree integer (scaleOne A a b)) (itemWork B*mulTicks A a b) := by
  let env := push (integer b) scaleHead (.pair (num A) (integer a))
  have m : Within (.fst .outer) env (num A) 4 := Within.outer.left
  have x : Within (.snd .outer) env (integer a) 4 := Within.outer.right
  have y : Within .arg env (integer b) 2 := Within.arg
  have f := Within.mk (signed_mul x y) (mul_debit m x y fit)
  have w := mul_ticks_width A a b
  have room := item_room (B:=B) (show width a+width b≤mulTicks A a b by omega)
    (show 0<mulTicks A a b by omega)
  have hw := int_mul_fee A a b
  exact Call.body (f.mono (by omega))

theorem scale_as_map (A : ℕ) (a : ℤ) (p : Word) :
    scaleRun A a p = (p.map (fun b => (scaleOne A a b).1),mapBill (scaleOne A a) (A+1) p) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [scaleRun,ih,List.map_cons,mapBill,List.foldr_cons,scaleOne]

theorem scale_counted {M X P ρ : T} {A B i j k : ℕ} {a : ℤ} {p : Word}
    (m : Within M ρ (num A) i) (x : Within X ρ (integer a) j) (q : Within P ρ (wordTree p) k)
    (fit : (scaleRun A a p).2.size≤B) :
    Within (scaleCode M X P) ρ (runTree wordTree (scaleRun A a p))
      (i+i+j+k+wordWork B*(scaleRun A a p).2) := by
  let f := scaleOne A a
  rw [scale_as_map] at fit ⊢
  have base : (A+1).size≤B := by
    apply le_trans _ fit
    rw [mapBill_sum]
    exact Nat.size_le_size (Nat.le_add_left _ _)
  have ad := (Nat.size_le_size (Nat.le_succ A)).trans base
  have good (b : ℤ) (h : b∈p) :
      Call (.pair scaleHead (.pair (num A) (integer a))) (integer b) (runTree integer (f b))
        (itemWork B*(f b).2) :=
    scale_frame ((Nat.size_le_size (mapBill_ge f (A+1) h)).trans fit)
  have out := meter_map_counted f integer integer p
    (Within.mk (Within.literal (y:=scaleHead)) (Within.mk m x)) (suc_small m ad) q fit good
  have count := map_count_le (fun b => (f b).2) (xs:=p) (fun b _ => by
    have h := mul_ticks_width A a b
    change 0<mulTicks A a b
    omega)
  have bound := Nat.mul_le_mul_right (loopOver B) count
  have e : 15*B+25≤wordWork B*(A+1) := by
    have l := Nat.le_mul_of_pos_right (wordWork B) (show 0<A+1 by omega)
    unfold wordWork loopOver at l ⊢
    omega
  have sums : (p.map (fun a => itemWork B*(f a).2)).sum+p.length*loopOver B≤
      wordWork B*(p.map (fun a => (f a).2)).sum := by
    rw [list_sum_scale]
    apply (Nat.add_le_add_left bound _).trans
    rw [Nat.mul_comm ((p.map (fun a => (f a).2)).sum),←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold wordWork; omega)
  refine out.mono ?_
  rw [mapBill_sum,Nat.mul_add]
  change _ ≤ i+i+j+k+
    (wordWork B*(p.map (fun a => (f a).2)).sum+wordWork B*(A+1))
  omega

def addLoop : T :=
  let l := T.fst .arg
  let r := T.snd .arg
  let x := T.fst l
  let y := T.fst r
  let head := T.mk (addInt x y) (addDebit .outer x y)
  let tail := T.app .self (.mk (.snd l) (.snd r))
  let base (p : T) := T.mk p (suc .outer)
  .branch l (base r) (.branch r (base l) (.app (.lam mapJoin) (.mk head tail)))

def addWord (M P Q : T) := T.app (.mk (.literal addLoop) M) (.mk P Q)

def addEnv (A : ℕ) (p q : Word) := push (.pair (wordTree p) (wordTree q)) addLoop (num A)

theorem add_loop_counted (A B : ℕ) (p q : Word) (fit : (addRun A p q).2.size≤B) :
    Within addLoop (addEnv A p q) (runTree wordTree (addRun A p q))
      (wordWork B*(addRun A p q).2) := by
  induction p generalizing q with
  | nil =>
    have ba : A.size≤B := (Nat.size_le_size (Nat.le_succ A)).trans fit
    let e := addEnv A [] q
    have hM : Within .outer e (num A) 3 := Within.outer
    have R : Within (.snd .arg) e (wordTree q) 3 := Within.arg.right
    have base := Nat.le_mul_of_pos_right (wordWork B) (show 0<A+1 by omega)
    refine (Within.no Within.arg.left (Within.mk R (suc_small hM ba))).mono ?_
    change _≤wordWork B*(A+1)
    unfold wordWork loopOver at base ⊢
    omega
  | cons a p ih =>
    cases q with
    | nil =>
      have ba : A.size≤B := (Nat.size_le_size (Nat.le_succ A)).trans fit
      let e := addEnv A (a::p) []
      have hM : Within .outer e (num A) 3 := Within.outer
      have L : Within (.fst .arg) e (wordTree (a::p)) 3 := Within.arg.left
      have base := Nat.le_mul_of_pos_right (wordWork B) (show 0<A+1 by omega)
      refine (Within.yes Within.arg.left
        (Within.no Within.arg.right (Within.mk L (suc_small hM ba)))).mono ?_
      change _≤wordWork B*(A+1)
      unfold wordWork loopOver at base ⊢
      omega
    | cons b q =>
      let env := addEnv A (a::p) (b::q)
      let pay := addTicks A a b
      let fee := (addRun A p q).2
      have af : (pay+fee).size≤B := fit
      have small₁ := (Nat.size_le_size (Nat.le_add_right pay fee)).trans af
      have small₂ := (Nat.size_le_size (Nat.le_add_left fee pay)).trans af
      have m : Within .outer env (num A) 3 := Within.outer
      have x : Within (.fst (.fst .arg)) env (integer a) 4 := Within.arg.left.left
      have y : Within (.fst (.snd .arg)) env (integer b) 4 := Within.arg.right.left
      have dx : Within (.snd (.fst .arg)) env (wordTree p) 4 := Within.arg.left.right
      have dy : Within (.snd (.snd .arg)) env (wordTree q) 4 := Within.arg.right.right
      have tail := Within.app Within.self (Within.mk dx dy) (ih q small₂)
      have raw := Within.mk (add_int x y) (add_debit m x y small₁)
      have w := add_ticks_width A a b
      have v := int_add_fee A a b
      have payPos : 0<pay := by change 0<addTicks A a b; omega
      have paid := item_room (B:=B) (show width a+width b≤addTicks A a b by omega) payPos
      have head := raw.mono (show _ ≤ itemWork B*pay from by dsimp [pay]; omega)
      have out := join_map_counted env (integer (a+b)) (wordTree (addRun A p q).1)
        small₁ small₂
      have all := Within.yes (a:=.mk (.snd .arg) (suc .outer)) Within.arg.left
        (Within.yes (a:=.mk (.fst .arg) (suc .outer)) Within.arg.right
        (Within.app (.lam (p:=mapJoin)) (Within.mk head tail) out))
      have rem := Nat.le_mul_of_pos_right (loopOver B+100) payPos
      refine all.mono ?_
      change _ ≤ wordWork B*(pay+fee)
      rw [Nat.mul_add]
      have payAdd : wordWork B*pay = itemWork B*pay+(loopOver B+100)*pay := by
        have e : wordWork B = itemWork B+(loopOver B+100) := by simp only [wordWork,Nat.add_assoc]
        rw [e,Nat.add_mul]
      rw [payAdd]
      dsimp only [fee] at *
      have rem' : 80*B+100 ≤ (loopOver B+100)*pay :=
        (show 80*B+100≤loopOver B+100 by unfold loopOver; omega).trans rem
      omega

theorem add_counted {M P Q ρ : T} {A B i j k : ℕ} {p q : Word}
    (m : Within M ρ (num A) i) (x : Within P ρ (wordTree p) j) (y : Within Q ρ (wordTree q) k)
    (fit : (addRun A p q).2.size≤B) :
    Within (addWord M P Q) ρ (runTree wordTree (addRun A p q))
      (i+j+k+wordWork B*(addRun A p q).2+5) :=
  (Within.app (Within.mk Within.literal m) (Within.mk x y) (add_loop_counted A B p q fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.scale_counted
#print axioms BitYReconstruct.add_counted
