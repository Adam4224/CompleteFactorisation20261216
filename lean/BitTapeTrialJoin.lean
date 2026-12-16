module

public import BitTapeTrial

@[expose] public section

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

def solveLink : Link Solve.Stack Stack where
  toSlot
    | .fe => some (.inl .fwEdge)
    | .fz => some (.inl .fwZero)
    | .fd => some (.inl .fwMasks)
    | .be => some (.inl .bwEdge)
    | .bz => some (.inl .bwZero)
    | .bd => some (.inl .bwMasks)
    | .f => some (.inl .literal)
    | .binaryZero => some (.inr .binaryZero)
    | .query => some (.inr .query)
    | .x => some (.inr .x)
    | .reads => some (.inl .count)
    | .status => some (.inr .status)
    | .ans => some (.inr .ans)
    | _ => none
  fromSlot
    | .inl .fwEdge => some (.fe)
    | .inl .fwZero => some (.fz)
    | .inl .fwMasks => some (.fd)
    | .inl .bwEdge => some (.be)
    | .inl .bwZero => some (.bz)
    | .inl .bwMasks => some (.bd)
    | .inl .literal => some (.f)
    | .inr .binaryZero => some (.binaryZero)
    | .inr .query => some (.query)
    | .inr .x => some (.x)
    | .inl .count => some (.reads)
    | .inr .status => some (.status)
    | .inr .ans => some (.ans)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (j|j) i h <;> cases j <;> cases h <;> rfl

def solve := solveLink.subcall Solve.program
def compute := observe.seq solve

def computed (v : Layout) (b : More) (w : ℕ) (z : Solve.Answer) :=
  bank {v with count := []} {b with x := [], status := [.bit z.isSome], ans := Validate.binary w z}

variable (s : Seed k) (a : Table m (List (Fin n))) (i : Fin m)
variable (d : Table m (Code k)) (e : Table n (Code k)) (x u : Table m (Code k))

noncomputable def reply :=
  (BitSparseCost.trial (seedWord s) a (columns a.get) i d e x u).reply

noncomputable def finished (w : ℕ) :=
  computed (finalLayout s a d e u (2*m) x w)
    (live w n i.val (matrix a w) (vector w x)) w (reply s a i d e x u)

def ticks (b m n w k : ℕ) := observePrice b m n w k+1+Solve.bound b b m n w k

theorem solve_run (kp : 0<k) (hm : m≤2^w) (hn : n≤2^w) (nd : ∀ j,(a.get j).Nodup) :
    solve.Exec (observed s a i d e x u w) (finished s a i d e x u w)
      (Solve.bound (weight a) (weight a) m n w k) := by
  have h := Solve.actual s a (columns a.get) i d e kp hm hn x u
  dsimp only at h
  rw [Site.same_weight a hn nd] at h
  apply solveLink.subrun h
  · intro j
    cases j <;> try rfl
    change Field.poly _ = (Sample.samples s a (columns a.get) d e u (2*m) x).flatMap ScaleRun.maskRow
    simp only [Sample.samples,List.flatMap_map,Field.poly]
    rfl
  · intro j; cases j <;> rfl
  · rintro (j|j) eq <;> cases j <;> first | rfl | cases eq

theorem compute_run (kp : 0<k) (hm : m≤2^w) (hn : n≤2^w) (nd : ∀ j,(a.get j).Nodup) :
    compute.Exec (input s a i d e x u w) (finished s a i d e x u w)
      (ticks (weight a) m n w k) :=
  (observe_run s a i d e x u hm hn nd).seq (solve_run s a i d e x u kp hm hn nd)

end BitTape.Trial
#print axioms BitTape.Trial.compute_run
