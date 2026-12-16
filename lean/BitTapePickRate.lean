module

public import BitTapePickRun
public import BitTapePipelineRate

@[expose] public section

/-! Archive movement is linear in aggregate serialized payload.
Neither the scalar log nor the archive is traversed once per Krylov step. -/
namespace BitTape.Pick.Join
open NativeMixedLedger (Archive)
open BitTape.Pick.Stage (Log)
open SparseSolverField (Seed)
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds)
open BitSparseCost (front canonical)
open BitTape.Pass (weight)
open BitTape.Law (Input seeds)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 100000
variable {R C : Type} [Fintype R] [Fintype C] {M : Matrix R C (ZMod 2)}
variable {raw k N d w : ℕ}


open BitYBackend (Cost Rate)
open RetainedBitPreparation (orderedRows)
open SparseSolverField (width)
open BitTape.Site (keyWidth)
open _root_.Filter

def volume (A : Archive raw k) (f : A.Row → List Bool) := (bodies f (orderedRows A)).length

theorem archive_length {X : Type} (W : ℕ) (id : X → Option ℕ) (f : X → List Bool) (ys : List X) :
    (archive W id f ys).length ≤ ys.length*(W+1)+(bodies f ys).length := by
  induction ys with
  | nil => simp [archive,bodies]
  | cons x ys ih =>
    have z := header_len W (id x)
    simp only [archive,bodies,List.flatMap_cons,record,List.length_append,List.length_cons,
      Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

theorem source_length (W : ℕ) (A : Archive raw k) (f : A.Row → List Bool) :
    (source W A f).length ≤ count A*(W+1)+volume A f := by
  simpa only [count_eq,source,volume] using archive_length W (LiteralSelectedRows.privateID A) f (orderedRows A)

def cost (a m n r cap l cells b : ℕ) :=
  2*ticks a m n (keyWidth m n) (width m) (Chrono.Scalar.keyWidth r cap) r l cells b

variable {X : ℕ → Type} {a c : ℝ} {u m n r cap l cells b : Cost X}

theorem rate (inc : Rate a u) (rows : Rate a m) (cols : Rate a n)
    (req : Rate (2*a) r) (high : Rate c cap) (log : Rate (2*a) l)
    (metadata : Rate (2*a) cells) (bits : Rate 0 b) :
    Rate (2*a) (fun N z=>cost (u N z) (m N z) (n N z) (r N z) (cap N z)
      (l N z) (cells N z) (b N z)) := by
  have solver := Pipeline.rate inc rows cols
  have w := (rows.add cols).size
  have W := Chrono.Scalar.width_rate req high
  have picks := Chrono.scale_rate rows.double req w W 12
  have look := Chrono.Plain.price_rate req log W bits
  have hc := (Rate.c (X:=X) 2).widen req.sign
  have pre := (solver.add hc).add ((picks.add ((Rate.c 2).left ((Rate.c 5).left metadata))).add hc)
  exact (pre.add look).mono (Eventually.of_forall fun N z=>by
    simp only [cost,ticks,Stage.cost,Pick.price,Pipeline.cost,keyWidth,Nat.mul_add,Nat.mul_one,Nat.add_assoc,le_refl])

theorem source_rate {raws ks : Cost X}
    (A : ∀ N, ∀ x : X N, Archive (raws N x) (ks N x)) (f : ∀ N x, (A N x).Row → List Bool)
    (req : Rate a (fun N x=>count (A N x))) (high : Rate c raws)
    (body : Rate a (fun N x=>volume (A N x) (f N x))) :
    Rate a (fun N x=>(source (Stage.width (A N x)) (A N x) (f N x)).length) := by
  have W := Chrono.Scalar.width_rate req high
  exact ((req.right (W.add (Rate.c 1))).add body).mono
    (Eventually.of_forall fun _ _=>source_length _ _ _)

end BitTape.Pick.Join
#print axioms BitTape.Pick.Join.rate
#print axioms BitTape.Pick.Join.source_rate
