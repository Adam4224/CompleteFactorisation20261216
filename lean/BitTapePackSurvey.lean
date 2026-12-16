module

public import BitTapePackArchive

@[expose] public section

/-! One local call can replace a long row of cells with a serialized
tree on the output tape, increasing only two running measurements. -/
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
noncomputable section
namespace Survey
variable {S : Type} {e t : S→T} {w : S→ℕ}

theorem packed (p : Fast e w t) (size : Small w (fun s=>width (t s))) :
    Fast e w (fun s=>num (TreeIO.token (t s))) := by
  obtain ⟨q,_,h,j⟩ := p
  refine ⟨.app (.lam TreeIO.write) (.mk q (.literal .nil)),_,
    (((Small.const 1).add ((h.add (.const 1)).add (.const 1))).add
      ((Small.const 40).mul size)).add (.const 1),?_⟩
  intro s c
  simp only [TreeIO.number]
  have b := TreeIO.writes (t s) [] (.pair (e s) c)
  rw [List.append_nil] at b
  exact Within.app .lam ((j s c).mk .literal) b

theorem length_fast (p : Fast e w t) (size : Small w (fun s=>width (t s))) :
    Num e w (fun s=>width (t s)) := by
  have a : Num e w (fun s=>TreeIO.token (t s)) := ⟨by simpa using size,packed p size⟩
  simpa only [TreeIO.size] using a.size

theorem segment_fast (p : Fast e w t) (size : Small w (fun s=>width (t s))) :
    Fast e w (fun s=>cells (segment (t s))) := by
  apply append (a:=fun s=>tape (t s)) (b:=fun _=>[.last]) _ _ (.const _)
  · simpa [tape,bits,TreeIO.width] using size
  simp only [tape,Walk.cells_bits,←TreeIO.number]
  exact packed p size

def state (ctx : T) (i d : ℕ) := T.pair (num i) (.pair (num d) ctx)
def numbered (i : ℕ) (xs : List ℕ) := T.pair (num i) (listTree num xs)
def next (d : ℕ) (xs : List ℕ) := max d (width (listTree num xs))

structure Job (p : T) where
  x : T
  ctx : T
  i : ℕ
  d : ℕ
  xs : List ℕ
  cost : ℕ
  run : Call p (.pair ctx x) (listTree num xs) cost

variable {p : T}
def Job.h (a : Job p) := state a.ctx a.i a.d
def Job.out (a : Job p) := segment (numbered a.i a.xs)
def Job.z (a : Job p) := state a.ctx (a.i+1) (next a.d a.xs)
def Job.size (a : Job p) := a.cost + width a.h + width (listTree num a.xs)

theorem solver (p : T) :
    Emits (Job.x (p:=p)) Job.h Job.size Job.out Job.z := by
  let r := fun s : Job p=>T.pair s.x s.h
  have a : Fast r Job.size (Job.h (p:=p)) := second (p:=Job.x) Fast.input
  have b : Small Job.size (fun s : Job p=>width s.h) :=
    Small.scale.mono (fun s=>by unfold Job.size;omega)
  simp only [Job.h,state] at a b
  have i := by_width (first a) (fitL b)
  have d := by_width (first (second a)) (fitL (fitR b))
  have c := second (second a)
  have result : Fast r Job.size (fun s=>listTree num s.xs) := by
    obtain ⟨q,_,h,j⟩ := c.pair (first (p:=Job.x) (q:=Job.h) Fast.input)
    have cost : Small Job.size (Job.cost (p:=p)) :=
      Small.scale.mono fun s=>by unfold Job.size;omega
    exact ⟨.app (.literal p) q,_,(((Small.const 1).add h).add cost).add (.const 1),
      fun s z=>s.run.run .literal (j s z)⟩
  have room : Small Job.size (fun s : Job p=>width (listTree num s.xs)) :=
    Small.scale.mono fun _=>Nat.le_add_left _ _
  have u := length_fast result room
  have m : Num r Job.size (fun s=>next s.d s.xs) := by
    have eq (s : Job p) : next s.d s.xs=s.d+(width (listTree num s.xs)-s.d) := by
      unfold next;omega
    simp only [eq]
    exact d.add (u.sub d)
  apply Fast.pair _ ((i.add (.const 1)).fast.pair (m.fast.pair c))
  exact segment_fast (t:=fun s : Job p=>T.pair (num s.i) (listTree num s.xs)) (i.fast.pair result) (by
    simp only [TreeIO.pair_width]
    exact ((fitL b).add room).add (.const 1))

end Survey
end
end BitTape.Packing
#print axioms BitTape.Packing.Survey.solver
