module

public import BitTapePackOnce
public import BitTapeRank
public import BitTapeExpand
public import BitTapeOrderRegisters

@[expose] public section

/-! Physical two-register calls and destructive concatenation. Each
linked register names one fixed tape independently of the problem. -/
namespace BitTape.Packing
open BitXCode (T num)
open TreeIO (tape width)
open BitYBackend (Rate Cost)
open Order.Lift (Slot Mem put cp cp_run mv mv_run erase)
open Once (Port bank)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 56000
noncomputable section

namespace Wire

def dual (i j : Slot) (ne : i≠j) : Link Port Slot where
  toSlot
    | .x => some i
    | .out => some j
  fromSlot t := if t=i then some .x else if t=j then some .out else none
  forward := by
    intro u v e
    cases u <;> cases e <;> simp [ne.symm]
  backward := by intro u v e;split_ifs at e <;> cases e <;> subst u <;> rfl

def call (p : Block Port) (i j : Slot) : Block Slot :=
  if h : i≠j then (dual i j h).subcall p else Block.clear i

theorem run {p : Block Port} {x y x' y' : L} {n : ℕ}
    (r : p.Exec (bank x y) (bank x' y') n) (i j : Slot) (m : Mem)
    (h : i≠j := by decide) (a : m i=x := by rfl) (b : m j=y := by rfl) :
    (call p i j).Exec m (put (put m i x') j y') n := by
  rw [call,dite_eq_left h]
  apply (dual i j h).subrun r
  · intro t;cases t <;> simp only [bank,Link.get,dual,a,b]
  · intro t;cases t <;> simp [bank,Link.get,dual,put,h]
  · intro t e
    simp only [dual] at e
    split_ifs at e <;> try contradiction
    rename_i u v
    simp [put,u,v]

def walk (p : T) := Once.link.subcall (Walk.block p)

theorem walk_run {p h z : T} {x y : L} {n M : ℕ} (r : Walk.Rounds p M x h y z n) :
    (walk p).Exec (bank (tape h) x) (bank (tape z) y) (Walk.price p M n) :=
  Once.link.subrun r.exec (by intro t;cases t <;> rfl) (by intro t;cases t <;> rfl)
    (by intro t e;cases t <;> cases e)

def expandLink : Link Bool Port where
  toSlot
    | false => some .x
    | true => some .out
  fromSlot
    | .x => some false
    | .out => some true
  forward := by intro t u e;cases t <;> cases e <;> rfl
  backward := by intro t u e;cases t <;> cases e <;> rfl
def expand := expandLink.subcall Expand.block

theorem expand_run (n : ℕ) :
    expand.Exec (bank (Compact.bin n) []) (bank (Compact.bin n) (List.replicate n .mark))
      (Expand.price n.size n) :=
  expandLink.subrun (Expand.exec (Nat.lt_size_self n)) (by intro t;cases t <;> rfl)
    (by intro t;cases t <;> rfl) (by intro t e;cases t <;> cases e)

def rankLink : Link Rank.Port Port where
  toSlot
    | .count => some .x
    | .src => some .out
    | _ => none
  fromSlot
    | .x => some .count
    | .out => some .src
  forward := by intro t u e;cases t <;> cases e <;> rfl
  backward := by intro t u e;cases t <;> cases e <;> rfl

def rank := rankLink.subcall Rank.block

theorem rank_run {x y c d : L} {n : ℕ}
    (r : Rank.block.Exec (Rank.setup x [] c) (Rank.setup y [] d) n) :
    rank.Exec (bank c x) (bank d y) n :=
  rankLink.subrun r (by intro t;cases t <;> rfl) (by intro t;cases t <;> rfl)
    (by intro t e;cases t <;> cases e)

theorem seq {X : ℕ→Type} {a : ℝ} {p q : Cost X} (h : Rate a p) (j : Rate a q) :
    Rate a (fun N x=>p N x+1+q N x) :=
  (h.add ((Rate.c 1).widen h.sign)).add j

theorem clear_rate {X : ℕ→Type} {a : ℝ} {p : Cost X} (h : Rate a p) :
    Rate a (fun N x=>p N x+2) := h.add ((Rate.c 2).widen h.sign)

theorem cp_rate {X : ℕ→Type} {a : ℝ} {p : Cost X} (h : Rate a p) :
    Rate a (fun N x=>3*p N x+4) :=
  ((Rate.c 3).left h).add ((Rate.c 4).widen h.sign)

theorem mv_rate {X : ℕ→Type} {a : ℝ} {p : Cost X} (h : Rate a p) :
    Rate a (fun N x=>4*p N x+7) :=
  ((Rate.c 4).left h).add ((Rate.c 7).widen h.sign)

theorem cat_rate {X : ℕ→Type} {a : ℝ} {p : Cost X} (h : Rate a p) :
    Rate a (fun N x=>2*p N x+2) :=
  ((Rate.c 2).left h).add ((Rate.c 2).widen h.sign)


variable {p : Block Slot} {m s : Mem} {n : ℕ}
theorem thenCall {q : Block Port} {x y x' y' : L} {d : ℕ}
    (a : p.Exec m s n) (b : q.Exec (bank x y) (bank x' y') d) (i j : Slot)
    (ne : i≠j := by decide) (u : s i=x := by rfl) (v : s j=y := by rfl) :
    (p.seq (call q i j)).Exec m (put (put s i x') j y') (n+1+d) :=
  a.seq (run b i j s ne u v)

theorem thenErase (a : p.Exec m s n) (i : Slot) (v : L) {B : ℕ}
    (h : v.length ≤ B) (u : s i=v := by rfl) :
    (p.seq (Block.clear i)).Exec m (put s i []) (n+1+(B+2)) :=
  a.seq ((erase i s v u).mono (Nat.add_le_add_right h _))

theorem thenMove (a : p.Exec m s n) (i j : Slot) (v : L) {B : ℕ}
    (h : v.length ≤ B) (ne : i≠j := by decide) (u : s i=v := by rfl) (b : s j=[] := by rfl) :
    (p.seq (mv i j)).Exec m (put (put s i []) j v) (n+1+(4*B+7)) :=
  a.seq ((mv_run i j s v ne u b).mono (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) _))

theorem thenCopy (a : p.Exec m s n) (i j : Slot) (v : L) {B : ℕ}
    (h : v.length ≤ B) (ne : i≠j := by decide) (u : s i=v := by rfl) (b : s j=[] := by rfl) :
    (p.seq (cp i j)).Exec m (put s j v) (n+1+(3*B+4)) :=
  a.seq ((cp_run i j s v ne u b).mono (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) _))

theorem close {t : Mem} (a : p.Exec m s n) (e : ∀ i,s i=t i) : p.Exec m t n :=
  funext e ▸ a

namespace Cat
inductive Stack where | x | y | t
  deriving DecidableEq
instance : Fintype Stack := ⟨{.x,.y,.t}, by intro i;cases i <;> simp⟩
inductive State where | take | rewind | done
  deriving DecidableEq
instance : Fintype State := ⟨{.take,.rewind,.done}, by intro i;cases i <;> simp⟩
def mem {A : Type} (x y t : A) : Stack → A
  | .x => x
  | .y => y
  | .t => t

def rule : Rule Stack Cell State
  | .take,h => match h .x with
    | some c => (.take,mem .pop .stay (.push c))
    | none => (.rewind,fun _=>.stay)
  | .rewind,h => match h .t with
    | some c => (.rewind,mem .stay (.push c) .pop)
    | none => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem take (x y t : L) :
    Runs rule .take (mem x y t) .rewind (mem [] y (x.reverse++t)) (x.length+1) := by
  induction x generalizing t with
  | nil => exact Runs.one rfl (by intro j;cases j <;> rfl)
  | cons a xs ih =>
    have v : Runs rule .take (mem (a::xs) y t) .take (mem xs y (a::t)) 1 :=
      Runs.one rfl (by intro j;cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (v.trans (ih (a::t))).mono (by omega)

theorem rewind (y t : L) :
    Runs rule .rewind (mem [] y t) .done (mem [] (t.reverse++y) []) (t.length+1) := by
  induction t generalizing y with
  | nil => exact Runs.one rfl (by intro j;cases j <;> rfl)
  | cons a xs ih =>
    have v : Runs rule .rewind (mem [] y (a::xs)) .rewind (mem [] (a::y) xs) 1 :=
      Runs.one rfl (by intro j;cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (v.trans (ih (a::y))).mono (by omega)

def link : Link Stack Port where
  toSlot
    | .x => some .x
    | .y => some .out
    | .t => none
  fromSlot
    | .x => some .x
    | .out => some .y
  forward := by intro i j e;cases i <;> cases e <;> rfl
  backward := by intro i j e;cases i <;> cases e <;> rfl

def block := link.call rule .take .done (fun _=>rfl)
theorem exec (x y : L) :
    block.Exec (bank x y) (bank [] (x++y)) (2*x.length+2) := by
  have a := take x y []
  have b := rewind y x.reverse
  rw [List.append_nil] at a
  rw [List.reverse_reverse,List.length_reverse] at b
  apply link.invoke (fun _=>rfl) ((a.trans b).mono (show _ ≤ 2*x.length+2 by omega))
  · intro j;cases j <;> rfl
  · intro j;cases j <;> rfl
  · intro j h;cases j <;> cases h

end Cat
end Wire
end
end BitTape.Packing
#print axioms BitTape.Packing.Wire.run
#print axioms BitTape.Packing.Wire.Cat.exec
