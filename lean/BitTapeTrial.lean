module

public import BitTapeSiteRun
public import BitTapeSolveRun
public import BitTapeLookup

@[expose] public section

/-! A complete deterministic trial from the four literal draws. Make a
copy of the initial vector before iteration. Retain the serialized edges
for another call. All physical data dependencies pass through the bank. -/
namespace BitTape.Trial
open SparseSupportTranspose (Table columns)
open SparseRecoveryCodec (Code)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseSequentialProducts (edges)
open BitTape.Pass (weight vector zeroRows)
open BitTape.Site (Layout initial finalLayout)
set_option maxHeartbeats 6800000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 100000
variable {m n k w : ℕ}

attribute [local instance] Site.eqSample Site.eqObserve Site.eqMask

abbrev L := List Cell
inductive Extra where
  | edge | x | query | binaryZero | status | ans
  deriving DecidableEq

instance : Fintype Extra :=
  ⟨{.edge,.x,.query,.binaryZero,.status,.ans},by intro i; cases i <;> simp⟩

abbrev Stack := Site.Stack ⊕ Extra

structure More where
  edge : L := []
  x : L := []
  query : L := []
  binaryZero : L := []
  status : L := []
  ans : L := []

def bank (v : Layout) (b : More) : Store Stack Cell
  | .inl j => Site.bank v j
  | .inr .edge => b.edge
  | .inr .x => b.x
  | .inr .query => b.query
  | .inr .binaryZero => b.binaryZero
  | .inr .status => b.status
  | .inr .ans => b.ans

def siteLink : Link Site.Stack Stack where
  toSlot j := some (.inl j)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

def site := siteLink.call Site.rule Site.start Site.done Site.stopped

def copyEdge := Block.copy (I:=Stack) (.inr .edge) (.inl .fwEdge) (by decide)
def copyVector := Block.copy (I:=Stack) (.inl .vector) (.inr .x) (by decide)
def observe := (copyEdge.seq copyVector).seq site

def live (w n i : ℕ) (a x : L) : More :=
  {edge := a, x, query := Merge.support w [(i,0)], binaryZero := zeroRows w 1 n}

def loaded (w n i : ℕ) (v : Layout) :=
  bank {v with fwEdge := []} (live w n i v.fwEdge [])

theorem copies (w n i : ℕ) (v : Layout) :
    (copyEdge.seq copyVector).Exec (loaded w n i v) (bank v (live w n i v.fwEdge v.vector))
      (3*v.fwEdge.length+4+1+(3*v.vector.length+4)) := by
  have a : copyEdge.Exec (loaded w n i v) (bank v (live w n i v.fwEdge []))
      (3*v.fwEdge.length+4) := by
    refine Block.copy_exec _ _ _ rfl rfl rfl ?_
    rintro (j|j) h <;> cases j <;> first | rfl | contradiction
  have b : copyVector.Exec (bank v (live w n i v.fwEdge []))
      (bank v (live w n i v.fwEdge v.vector)) (3*v.vector.length+4) := by
    refine Block.copy_exec _ _ _ rfl rfl rfl ?_
    rintro (j|j) h <;> cases j <;> first | rfl | contradiction
  exact a.seq b

def observePrice (i m n w k : ℕ) :=
  3*(i*(2*w+3))+4+1+(3*(m*(w+k+3))+4)+1+Site.ticks i m n w k (2*m)

variable (s : Seed k) (a : Table m (List (Fin n))) (i : Fin m)
variable (d : Table m (Code k)) (e : Table n (Code k)) (x u : Table m (Code k))

def matrix (w : ℕ) := Orient.raw w (edges a.get)

theorem matrix_length (w : ℕ) : (matrix a w).length=weight a*(2*w+3) :=
  Lookup.requests_length w (edges a.get)

noncomputable def input (w : ℕ) :=
  loaded w n i.val (initial s a d e u (2*m) x w)

noncomputable def observed (w : ℕ) :=
  bank (finalLayout s a d e u (2*m) x w) (live w n i.val (matrix a w) (vector w x))

theorem observe_run (hm : m≤2^w) (hn : n≤2^w) (nd : ∀ j,(a.get j).Nodup) :
    observe.Exec (input s a i d e x u w) (observed s a i d e x u w) (observePrice (weight a) m n w k) := by
  let v := initial s a d e u (2*m) x w
  have h := copies w n i.val v
  have g : site.Exec (bank v (live w n i.val v.fwEdge v.vector)) (observed s a i d e x u w)
      (Site.ticks (weight a) m n w k (2*m)) := by
    apply siteLink.invoke Site.stopped (Site.run s a d e u (2*m) x hm hn nd)
    · intro j; rfl
    · intro j; rfl
    · rintro (j|j) h
      · cases h
      · cases j <;> rfl
  have mat : v.fwEdge.length = weight a*(2*w+3) := matrix_length a w
  have vec : v.vector.length = m*(w+k+3) := by
    change (vector w x).length=_
    simp [vector,Sparse.output_length]
  rw [mat,vec] at h
  exact h.seq g

end BitTape.Trial
#print axioms BitTape.Trial.observe_run
