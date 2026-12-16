module

public import BitYSparseProject

@[expose] public section

/-! The three possible exits of paid validation. This description keeps
the exact work field in each branch, including both early returns. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparsePaidCheck (check Budget)
variable {v : Vector m w} {d : Fin w} {bw : Table c (List (Fin m))} {a : Fin m}

abbrev Reply := Option (List (ℕ×ZMod 2))

def finishCheck (bw : Table c (List (Fin m))) (a : Fin m) (v : Vector m w) (d : Fin w)
    (subtotal : ℕ) : Reply×ℕ :=
  let p := projected v d
  let b := binMatrix bw p.value
  let z := binZero b.value
  (if p.value.get a=1 ∧ z.value=true then some (keyed p.value) else none,
    subtotal+p.work+b.work+z.work+6*m+16)
def seekCheck (bw : Table c (List (Fin m))) (a : Fin m) (v : Vector m w)
    (subtotal : ℕ) : Reply×ℕ :=
  let hit := firstOne (v.get a) (List.finRange w)
  match hit.value with
  | none => (none,subtotal+hit.work+8)
  | some d => finishCheck bw a v d (subtotal+hit.work)
def checkFull (bw : Table c (List (Fin m))) (a : Fin m) (v : Vector m w) : Reply×ℕ :=
  let mat := matrix bw v
  let test := fieldZero mat.value
  let mark := zero (v.get a)
  let subtotal := mat.work+test.work+mark.work
  if test.value && !mark.value then seekCheck bw a v subtotal else (none,subtotal+4)

theorem check_model (bw : Table c (List (Fin m))) (a : Fin m) (v : Vector m w) :
    ((check bw a v).value,(check bw a v).work)=checkFull bw a v := by
  unfold check checkFull
  dsimp only
  split
  · unfold seekCheck firstOne
    dsimp only [BitSparseCorePrice.unpack]
    split
    · rename_i e
      conv => rhs; rw [e]
    · rename_i e
      conv => rhs; rw [e]
      rfl
  · rfl

structure Registered (bw : Table c (List (Fin m))) (a : Fin m) (v : Vector m w) (x : T) : Prop where
  hm : x.left.left.left=num m
  hc : x.left.left.right=num c
  hw : x.left.right.left=num w
  ha : x.left.right.right=num a.val
  hb : RSupport c m bw x.right.left
  hv : RVector m w v x.right.right

def argM (p : T) := T.fst (.fst (.fst p))
def argC (p : T) := T.snd (.fst (.fst p))
def argW (p : T) := T.fst (.snd (.fst p))
def argA (p : T) := T.snd (.snd (.fst p))
def argB (p : T) := T.fst (.snd p)
def argV (p : T) := T.snd (.snd p)

theorem Registered.em (h : Registered bw a v x) (ep : Within p ρ x i) :
    Within (argM p) ρ (num m) (i+3) :=
  h.hm ▸ ep.fst.fst.fst

theorem Registered.ec (h : Registered bw a v x) (ep : Within p ρ x i) :
    Within (argC p) ρ (num c) (i+3) :=
  h.hc ▸ ep.fst.fst.snd

theorem Registered.ew (h : Registered bw a v x) (ep : Within p ρ x i) :
    Within (argW p) ρ (num w) (i+3) :=
  h.hw ▸ ep.fst.snd.fst

theorem Registered.ea (h : Registered bw a v x) (ep : Within p ρ x i) :
    Within (argA p) ρ (num a.val) (i+3) :=
  h.ha ▸ ep.fst.snd.snd

def Checked (p ρ : T) (out : Reply×ℕ) (C : ℕ) : Prop :=
  ∃ r,Within p ρ (paid r out.2) C ∧ RO BinaryRows out.1 r

theorem Checked.mono {out : Reply×ℕ} (h : Checked p ρ out i) (le : i≤j) :
    Checked p ρ out j := by
  obtain ⟨_,ev,hv⟩ := h
  exact ⟨_,ev.mono le,hv⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.check_model
