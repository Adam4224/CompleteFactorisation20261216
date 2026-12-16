module

public import BitMountPrepare
public import BitMountKeyCode
public import BitSparsePaidArchive

@[expose] public section

/-! Astra 6.2. The reached matrix width is discovered from the actual
flag rows. Carry that width through both orientations to the solver. -/
namespace BitMountArchive
open NativeMixedLedger NativeObservedArchive
open BitSparsePaidFold BitMountCompact
open BitSparseLiveReserve (Mounted fromSupports)
open BitSparseResidentLayout (archiveFlags archiveSupports)
open SparseSequentialProducts (edges)
set_option autoImplicit false
set_option maxHeartbeats 2100000

abbrev Matrix (m : ℕ) := Σ n,Mounted m n

def orient {m : ℕ} (shape : Shape m) : Matrix m := ⟨shape.1,BitMountPrepare.orient shape.2⟩
def bill {m : ℕ} (shape : Shape m) := 13*(edges shape.2.get).length+21*m+4*shape.1+10

def mount {m : ℕ} {shape : Shape m} {budget : ℕ} (p : Paid shape budget) :
    Paid (orient shape) (budget+bill shape) := by
  let q := BitMountPrepare.prepare p.value.2
  refine ⟨⟨p.value.1,q.value⟩,p.work+q.work,?_,?_⟩
  · exact (congrArg (fun x : Mounted m p.value.1=>(⟨p.value.1,x⟩ : Matrix m)) q.agrees).trans
      (congrArg orient p.agrees)
  · exact Nat.add_le_add p.fits (q.fits.trans_eq (congrArg bill p.agrees))

variable {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw) (pivots : PivotRows s)

def reached :=
  mount (compact (BitMountKeyCode.encode F.probeCount) (archiveFlags F rows pivots) (rows.length+pivots.length))

theorem reached_value : (reached F rows pivots).value=(⟨_,fromSupports (archiveSupports F rows pivots)⟩ : Matrix _) := by
  rw [(reached F rows pivots).agrees]
  exact congrArg (fun v=>(⟨_,v⟩ : Matrix _)) (BitMountPrepare.reference (archiveSupports F rows pivots))

def solve {m : ℕ} (M : Matrix m) (j left : ℕ) (bits : List Bool) := BitSparsePaidEnvelope.reserve M.2 j left bits

theorem reached_solve (j left : ℕ) (bits : List Bool) :
    solve (reached F rows pivots).value j left bits=
      BitSparseResidentLayout.reserve (fromSupports (archiveSupports F rows pivots)) j left bits := by
  rw [reached_value]; exact (BitSparsePaidEnvelope.reached _ j left bits).1

end BitMountArchive
set_option linter.hashCommand false in
#print axioms BitMountArchive.reached_solve
