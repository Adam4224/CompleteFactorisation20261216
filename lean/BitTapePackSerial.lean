module

public import BitTapePackFast
public import BitTapePackData
public import BitTapePickPayload

@[expose] public section

/-! The private and pivot tree encodings are read locally. In particular
the point and factor projections use the actual archive codec and omit
the parent and record label, as required by the backend. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open BitTape.Private
open Pick.Content (Code item together seq many coordinates summary coords factors atoms line bundle)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
variable {A B S : Type} {e : S → T} {w : S → ℕ}

theorem first {p q : S → T} (h : Fast e w (fun s=>T.pair (p s) (q s))) :
    Fast e w p := Fast.left h
theorem second {p q : S → T} (h : Fast e w (fun s=>T.pair (p s) (q s))) :
    Fast e w q := Fast.right h

theorem fitL {p q : S → T} (h : Small w (fun s=>width (.pair (p s) (q s)))) :
    Small w (fun s=>width (p s)) :=
  h.mono (fun s=>by rw [TreeIO.pair_width];omega)

theorem fitR {p q : S → T} (h : Small w (fun s=>width (.pair (p s) (q s)))) :
    Small w (fun s=>width (q s)) :=
  h.mono (fun s=>by rw [TreeIO.pair_width];omega)

def Serial (src : A → T) (f : A → List Bool) : Prop :=
  ∀ {S : Type} {e : S → T} {w : S → ℕ} (x : S → A) (t : S → L),
    Fast e w (fun s=>src (x s)) → Small w (fun s=>width (src (x s))) →
    Fast e w (fun s=>cells (t s)) → Fast e w (fun s=>cells (bits (f (x s)) ++ t s))

theorem list_eq (src : A → T) (xs : List A) :
    listTree src xs=BitYList.tree src xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (T.pair (src x)) ih

theorem list_width (src : A → T) (xs : List A) :
    xs.length ≤ width (listTree src xs) ∧ ∀ x∈xs,width (src x) ≤ width (listTree src xs) := by
  induction xs with
  | nil => simp [listTree]
  | cons x xs ih =>
    rw [show listTree src (x::xs)=.pair (src x) (listTree src xs) from rfl,
      TreeIO.pair_width,List.length_cons]
    constructor
    · omega
    intro y h
    rcases List.mem_cons.mp h with rfl|hy
    · omega
    have := ih.2 y hy
    omega

theorem many_serial {src : A → T} {C : Code B} {f : A → B}
    (p : Serial src (fun x=>C.put (f x))) :
    Serial (listTree src) (fun xs=>(many C).put (xs.map f)) := by
  intro S e w xs tail data fit h
  let step := fun (_ : S) (x : A) (v : L) => Cell.bit true :: (bits (C.put (f x)) ++ v)
  let start := fun s => Cell.bit false :: tail s
  have eq (s : S) (as : List A) :
      as.foldr (step s) (start s)=bits ((many C).put (as.map f)) ++ tail s := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.foldr_cons,ih]
      simp [step,many,seq,bits]
  apply BitYList.equal (x:=fun s=>cells ((xs s).foldr (step s) (start s))) _
    (fun s=>congrArg cells (eq s (xs s)))
  have len := fit.mono (g:=fun s=>(xs s).length) (fun s=>(list_width src (xs s)).1)
  simp only [list_eq] at data
  apply BitYList.fold (step:=step) (val:=fun _=>cells) (start:=start) len data (cons _ h)
  have b : Small (fun u : BitYList.Node xs=>w u.s) (fun u=>width (src u.x)) :=
    (fit.pull (fun u : BitYList.Node xs=>u.s)).mono fun u =>
      (list_width _ _).2 u.x (u.mem.subset List.mem_cons_self)
  apply cons
  exact p _ _ BitYList.front b BitYList.previous

theorem item_serial : Serial T.bit (fun b=>item.put b) := by
  intro S e w x t a _ b
  exact a.pair b

theorem nat_serial : Serial num Pick.Content.nat.put := by
  intro S e w x t a l b
  have rep := many_serial (src:=T.bit) (C:=item) (f:=id) item_serial
    (fun s=>BitXHeap.encode (x s).size (x s)) t a l b
  simpa only [List.map_id,Pick.Content.nat,Mod.Update.low_eq] using rep

theorem point_serial : Serial Log.pointTree coords.put := by
  intro S e w x t a l b
  simp only [Log.pointTree,BitYPrivate.pairTree] at a l
  simp only [coords,together,bits,List.map_append,List.append_assoc]
  exact nat_serial (fun s=>(x s).1) _ (first a) (fitL l)
    (nat_serial (fun s=>(x s).2) t (second a) (fitR l) b)

theorem factors_serial : Serial Log.factorsTree factors.put := by
  intro S e w x t a l b
  have h := many_serial (src:=Log.pointTree) (C:=coords) (f:=id) point_serial x t a l b
  simpa only [List.map_id,factors] using h

theorem atom_serial : Serial Log.atomTree (fun a=>atoms.put (coordinates a)) := by
  intro S e w x t a l b
  simp only [Log.atomTree] at a l
  have rem := second (second a)
  have r := fitR (fitR l)
  simp only [atoms,together,coordinates,bits,List.map_append,List.append_assoc]
  exact point_serial (fun s=>(x s).point) _ (first (second a)) (fitL (fitR l))
    (factors_serial (fun s=>(x s).algebraic) _ (first (second rem)) (fitL (fitR r))
      (factors_serial (fun s=>(x s).rational) t (first rem) (fitL r) b))

theorem word_serial :
    Serial Log.wordTree (fun w=>(many atoms).put (w.map coordinates)) :=
  many_serial (C:=atoms) (f:=coordinates) atom_serial

theorem record_serial : Serial Log.recordTree (fun r=>line.put (summary r)) := by
  intro S e w x t a l b
  simp only [Log.recordTree,Log.pointTree,BitYPrivate.pairTree] at a l
  simp only [line,together,summary,bits,List.map_append,List.append_assoc]
  exact nat_serial (fun s=>(x s).1.2) _ (second (first a)) (fitR (fitL l))
    (word_serial (fun s=>(x s).2) _ (second a) (fitR l) b)

theorem records_serial :
    Serial Log.recordsTree (fun w=>(many line).put (w.map summary)) :=
  many_serial (C:=line) (f:=summary) record_serial

end BitTape.Packing
#print axioms BitTape.Packing.records_serial
