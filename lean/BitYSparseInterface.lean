module

public import BitYSparseMatrix
public import BitSparsePaidMounted

@[expose] public section

/-! Captured supports and random packets shared by the mounted reader
and the field solver. -/
namespace BitYSparseCore
open BitXCode BitYCost BitYSparseCode
open BitSparseLiveReserve (Mounted)
open BitSparsePackedPacket (Packet Buffer)
open BitSparsePaidMounted (core)
open SparseSolverField (width)
set_option autoImplicit false

def RMount (m c : ℕ) : Rel (Mounted m c) := fun M=>
  more (RSupport m c M.forward) (more (RSupport c m M.backward)
    (more (RN M.visits) (more (Erased _ M.counted) (fun _=>True))))

abbrev RWords (w : ℕ) := RL (RP RN (RPacked w))

def RBuffer (w n : ℕ) : Rel (Buffer w n) := fun d=>
  more (RWords w d.data) (more (Erased _ d.length_eq) (fun _=>True))

def RPacket (m c w : ℕ) : Rel (Packet m c w) := fun p=>
  more (RN p.mark) (more (RBuffer w m p.left) (more (RBuffer w c p.right)
    (more (RBuffer w m p.vector) (more (RBuffer w m p.test) (fun _=>True)))))

def CoreSpec (coreBody : T) (coreCost : ℕ→ℕ→ℕ→ℕ) : Prop :=
  ∀ {m c : ℕ} (M : Mounted m c) (p : Packet m c (width m)) {x y : T},
    RMount m c M x → RPacket m c (width m) p y → ∀ ρ : T,
    ∃ t, Within coreBody (push (.pair (.pair (num m) (num c)) (.pair x y)) coreBody ρ)
      (paid t (core M p).work) (coreCost m c M.visits) ∧
      RO (RL (RP RN (RZ 2))) (core M p).value t

end BitYSparseCore
set_option linter.hashCommand false in
#print axioms BitYSparseCore.CoreSpec
