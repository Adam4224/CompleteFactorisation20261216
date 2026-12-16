module

public import BitYReconstructDebit

@[expose] public section

/-! List operations used by reconstruction. The metered pass retains
one result and one binary debit for each reached suffix. -/
namespace BitYReconstruct
open BitXCode BitYCost

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

def listTree {X : Type*} (enc : X → T) (xs : List X) : T :=
  xs.foldr (fun x t => .pair (enc x) t) .nil

@[simp] theorem listTree_nil {X : Type*} (enc : X → T) : listTree enc []=.nil := rfl
@[simp] theorem listTree_cons {X : Type*} (enc : X → T) (x : X) (xs : List X) :
    listTree enc (x::xs) = .pair (enc x) (listTree enc xs) := rfl

theorem list_repr {X : Type*} {R : Rel X} {enc : X → T}
    (h : ∀ x, R x (enc x)) (xs : List X) : RL R xs (listTree enc xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ⟨_,_,rfl,h _,ih⟩

theorem list_rep_eq {X : Type*} {R : Rel X} {enc : X → T} {xs : List X} {t : T}
    (unique : ∀ x v, R x v → v=enc x) (h : RL R xs t) : t=listTree enc xs := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := h
    rw [unique _ _ ha,ih hb]
    rfl

abbrev wordTree (w : List ℤ) := listTree integer w
abbrev push (x body ρ : T) := T.pair x (.pair body ρ)

def runTree {X : Type*} (encode : X → T) (v : X×ℕ) : T :=
  .pair (encode v.1) (num v.2)

def mapJoin : T :=
  .mk (.mk (.fst (.fst .arg)) (.fst (.snd .arg))) (plus (.snd (.fst .arg)) (.snd (.snd .arg)))

theorem join_map_counted (ρ x tail : T) {paid debit B : ℕ} (hp : paid.size≤B) (hd : debit.size≤B) :
    Within mapJoin (push (.pair (.pair x (num paid)) (.pair tail (num debit))) mapJoin ρ)
      (.pair (.pair x tail) (num (paid+debit))) (80*B+50) := by
  let env := push (.pair (.pair x (num paid)) (.pair tail (num debit))) mapJoin ρ
  have p : Within (.snd (.fst .arg)) env (num paid) 4 := Within.arg.left.right
  have d : Within (.snd (.snd .arg)) env (num debit) 4 := Within.arg.right.right
  have q := plus_small p d hp hd
  exact (Within.mk (Within.mk Within.arg.left.left Within.arg.right.left) q).mono (by omega)

def meterMapLoop : T :=
  .branch .arg (.mk (.literal .nil) (.snd .outer))
    (.app (.lam mapJoin) (.mk (.app (.fst .outer) (.fst .arg)) (.app .self (.snd .arg))))

def mapBill {X Y : Type*} (f : X → Y×ℕ) (base : ℕ) (xs : List X) : ℕ :=
  xs.foldr (fun x fee => (f x).2+fee) base

def meterMap (step base xs : T) :=
  T.app (.mk (.literal meterMapLoop) (.mk step base)) xs

def loopOver (B : ℕ) := 80*B+100

theorem map_loop_counted {X Y : Type*} (f : X → Y×ℕ) (enc : X → T) (out : Y → T)
    (xs : List X) {base B : ℕ} {work : X → ℕ} (step : T)
    (fit : (mapBill f base xs).size≤B)
    (go : ∀ x∈xs, Call step (enc x) (runTree out (f x)) (work x)) :
    Within meterMapLoop (push (listTree enc xs) meterMapLoop (.pair step (num base)))
      (runTree (listTree out) (xs.map (fun x => (f x).1),mapBill f base xs))
      ((xs.map work).sum+xs.length*loopOver B+10) := by
  induction xs with
  | nil =>
    exact (Within.no Within.arg (Within.mk Within.literal Within.outer.right)).mono (by simp)
  | cons a xs ih =>
    let env := push (listTree enc (a::xs)) meterMapLoop (.pair step (num base))
    have fn : Within (.fst .outer) env step 4 := Within.outer.left
    have hd : Within (.fst .arg) env (enc a) 3 := Within.arg.left
    have tl : Within (.snd .arg) env (listTree enc xs) 3 := Within.arg.right
    have size₁ : (f a).2.size≤B := by
      apply le_trans _ fit
      exact Nat.size_le_size (Nat.le_add_right _ _)
    have size₂ : (mapBill f base xs).size≤B := by
      apply le_trans _ fit
      exact Nat.size_le_size (Nat.le_add_left _ _)
    have first := (go a List.mem_cons_self).run fn hd
    have tail := Within.app Within.self tl (ih size₂ (fun x h => go x (List.mem_cons_of_mem _ h)))
    have join := join_map_counted env (out (f a).1) (listTree out (xs.map fun x => (f x).1)) size₁ size₂
    have h := Within.yes (a:=.mk (.literal .nil) (.snd .outer)) Within.arg
      (Within.app (.lam (p:=mapJoin)) (Within.mk first tail) join)
    refine h.mono ?_
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    unfold loopOver
    omega

theorem meter_map_counted {X Y : Type*} (f : X → Y×ℕ) (enc : X → T) (out : Y → T)
    (xs : List X) {base B : ℕ} {work : X → ℕ} {S M P fn ρ : T} {i j k : ℕ}
    (hs : Within S ρ fn i) (hm : Within M ρ (num base) j) (hp : Within P ρ (listTree enc xs) k)
    (fit : (mapBill f base xs).size≤B)
    (go : ∀ x∈xs, Call fn (enc x) (runTree out (f x)) (work x)) :
    Within (meterMap S M P) ρ
      (runTree (listTree out) (xs.map (fun x => (f x).1),mapBill f base xs))
      (i+j+k+(xs.map work).sum+xs.length*loopOver B+16) := by
  have h := map_loop_counted f enc out xs fn fit go
  exact (Within.app (Within.mk Within.literal (Within.mk hs hm)) hp h).mono (by omega)

theorem mapBill_ge {X Y : Type*} (f : X → Y×ℕ) (base : ℕ) {xs : List X} {x : X}
    (h : x∈xs) : (f x).2≤mapBill f base xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · exact Nat.le_add_right _ _
    · exact (ih ht).trans (Nat.le_add_left _ _)

theorem mapBill_sum {X Y : Type*} (f : X → Y×ℕ) (base : ℕ) (xs : List X) :
    mapBill f base xs = (xs.map (fun x => (f x).2)).sum+base := by
  induction xs with
  | nil => simp [mapBill]
  | cons a xs ih =>
    simp only [mapBill,List.foldr_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem list_sum_scale {X : Type*} (f : X → ℕ) (c : ℕ) (xs : List X) :
    (xs.map (fun x => c*f x)).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem list_sum_le {X : Type*} {f g : X → ℕ} {xs : List X}
    (le : ∀ x∈xs,f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact Nat.add_le_add (le x List.mem_cons_self) (ih fun a h=>le a (List.mem_cons_of_mem _ h))

end BitYReconstruct

#print axioms BitYReconstruct.meter_map_counted
