module

public import BitYSparseWord
public import BitYArithmeticCompare
public import BitYSparseInterface

@[expose] public section

/-! Counted construction of the mounted sparse matrix. -/
namespace BitYSparseMount
open BitXCode BitYCost BitYSparseCode
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {α : Type} {m n i j w : ℕ} {x y ρ p q : T}

def vec (f : α→T) : List α→T
  | [] => .nil
  | a::xs => .pair (f a) (vec f xs)

def data (code : α→ℕ) := vec (num ∘ code)

theorem vec_map {β : Type} (g : β→T) (f : α→β) (xs : List α) :
    vec g (xs.map f)=vec (g ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,vec,ih,Function.comp_apply]

theorem represents {R : Rel α} (f : α→T) (xs : List α) (h : ∀ x,R x (f x)) :
    RL R xs (vec f xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ⟨_,_,rfl,h a,ih⟩

def lt (p q : T) := T.app (.app ltCode p) q
def eq (p q : T) := T.app (.app eqCode p) q

theorem lt_run (a : Within p ρ (num m) i) (b : Within q ρ (num n) j)
    (ok : min m.size n.size ≤ w) :
    Within (lt p q) ρ (.bit (decide (m<n))) (i+j+38*w+37) := by
  obtain ⟨_,l,r⟩ := a
  obtain ⟨_,s,t⟩ := b
  exact Within.mono (BitYArithmetic.lt_counted r t) (by omega)

theorem eq_run (a : Within p ρ (num m) i) (b : Within q ρ (num n) j)
    (ok : min m.size n.size ≤ w) :
    Within (eq p q) ρ (.bit (decide (m=n))) (i+j+76*w+100) := by
  obtain ⟨_,l,r⟩ := a
  obtain ⟨_,s,t⟩ := b
  exact Within.mono (BitYArithmetic.eq_counted r t) (by omega)

def put (code : α→ℕ) (a : α) : List α→List α
  | [] => [a]
  | b::bs => if code a < code b then a::b::bs
    else if code b < code a then b::put code a bs else b::bs

variable (code : α→ℕ)

theorem mem_put (inj : Function.Injective code) (a b : α) (xs : List α) :
    b∈put code a xs ↔ b=a ∨ b∈xs := by
  induction xs with
  | nil => simp [put]
  | cons c cs ih =>
    rw [put]
    split
    · exact List.mem_cons
    · split
      · simp only [List.mem_cons,ih]; tauto
      · have h : a=c := inj (by omega)
        simp only [h,List.mem_cons]; tauto

open SparseOrderedColumns

theorem next (inj : Function.Injective code) (a : α) (xs : List α) :
    ordered code (a::xs)=put code a (ordered code xs) := by
  let r := fun u v : α=>code u<code v
  let _ : Std.Irrefl r := ⟨fun u=>Nat.lt_irrefl _⟩
  let _ : Std.Antisymm r := ⟨fun _ _ l h=>False.elim (Nat.lt_asymm l h)⟩
  have ord (ys : List α) (h : ys.Pairwise r) : (put code a ys).Pairwise r := by
    induction ys with
    | nil => simp [put]
    | cons b bs ih =>
      obtain ⟨all,tail⟩ := List.pairwise_cons.mp h
      rw [put]
      split
      · rename_i lt
        refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨all,tail⟩⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact lt
        · exact Nat.lt_trans lt (all _ hc)
      · split
        · rename_i lt
          refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
          intro c hc
          rcases (mem_put code inj _ _ _).mp hc with rfl|hc
          · exact lt
          · exact all _ hc
        · exact List.pairwise_cons.mpr ⟨all,tail⟩
  have h : (ordered code (a::xs)).Pairwise r := sorted_ordered _ _
  apply h.eq_of_mem_iff (ord _ (sorted_ordered _ _))
  intro b
  rw [mem_put code inj,mem_ordered code inj,mem_ordered code inj,List.mem_cons]

def placeBody : T :=
  let a := T.fst .arg
  let l := T.snd .arg
  let b := T.fst l
  .branch l .arg (.branch (lt a b)
    (.branch (lt b a) l (.mk b (.app .self (.mk a (.snd l))))) .arg)

def unit (w : ℕ) := 76*w+140
theorem place (a : α) (h : (code a).size≤w) (xs : List α) (ρ : T) :
    Within placeBody (push (.pair (num (code a)) (data code xs)) placeBody ρ)
      (data code (put code a xs)) (xs.length*unit w+8) := by
  induction xs with
  | nil => exact (Within.no Within.arg.right Within.arg).mono (by simp)
  | cons b bs ih =>
    let e := push (.pair (num (code a)) (.pair (num (code b)) (data code bs))) placeBody ρ
    have va : Within (.fst .arg) e (num (code a)) 3 := Within.arg.left
    have vl : Within (.snd .arg) e (.pair (num (code b)) (data code bs)) 3 := Within.arg.right
    have u := lt_run va vl.left ((min_le_left _ _).trans h)
    have v := lt_run vl.left va ((min_le_right _ _).trans h)
    rw [put,List.length_cons,Nat.succ_mul]
    unfold unit at *
    split
    · rename_i l
      rw [decide_eq_true l] at u
      exact (vl.yes (u.yes Within.arg)).mono (by omega)
    · rename_i l
      rw [decide_eq_false l] at u
      split
      · rename_i k
        rw [decide_eq_true k] at v
        have z := Within.app Within.self (va.mk vl.right) ih
        exact (vl.yes (u.no (v.yes (vl.left.mk z)))).mono (by omega)
      · rename_i k
        rw [decide_eq_false k] at v
        exact (vl.yes (u.no (v.no vl))).mono (by omega)

def sortBody : T := .branch .arg .arg
  (.app (.lam placeBody) (.mk (.fst .arg) (.app .self (.snd .arg))))

def sortCost (s w : ℕ) := s*(s*unit w+32)+6

theorem order_run (inj : Function.Injective code) (xs : List α)
    (h : ∀ a∈xs,(code a).size≤w) (ρ : T) :
    Within sortBody (push (data code xs) sortBody ρ) (data code (ordered code xs))
      (sortCost xs.length w) := by
  have run (ys : List α) (le : ys.length≤xs.length) (ok : ∀ a∈ys,(code a).size≤w) :
      Within sortBody (push (data code ys) sortBody ρ) (data code (ordered code ys))
        (ys.length*(xs.length*unit w+32)+6) := by
    induction ys with
    | nil => simp [ordered]; exact (Within.no Within.arg Within.arg).mono (by decide)
    | cons a ys ih =>
      have len : (ordered code ys).length≤xs.length :=
        (List.Sublist.length_le (List.destutter_sublist _ _)).trans
          (by rw [List.length_mergeSort]; simp at le; omega)
      have step := ih (by simp at le; omega) (fun b hb=>ok b (List.mem_cons_of_mem _ hb))
      let e := push (.pair (num (code a)) (data code ys)) sortBody ρ
      have u : Within .arg e (.pair (num (code a)) (data code ys)) 2 := .arg
      have v := place code a (ok a List.mem_cons_self) (ordered code ys) e
      rw [next code inj,List.length_cons,Nat.succ_mul]
      exact (u.yes (Within.app .lam (u.left.mk (Within.app .self u.right step)) v)).mono
        (by have := Nat.mul_le_mul_right (unit w) len; omega)
  exact run xs le_rfl h

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.order_run
