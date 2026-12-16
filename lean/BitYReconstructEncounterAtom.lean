module

public import BitYReconstructEncounterLoop
public import BitYReconstructEntry

@[expose] public section

/-! The cached code and the signed exponent are both computed here.
Repeated prime occurrences retain their positions, including zeros. -/
noncomputable section
namespace BitYReconstructEncounter
open BitXCode BitYCost BitYPre
open BitYPublic (RRows RRecords RPair RWord)
open NativeMixedLedger (Archive FieldSlot slotID slotID_injective)
open BitYReconstructArchive
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitYPublic (RAtom)
open FifthSignedSourceWord (RationalKey correction)
open NativePhysicalExponents (entries)
open LiteralPublicRational (Entry code)
open BitYArithmetic (size_mul size_add)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
variable {raw k W K i j l n m : ℕ} {A : Archive raw k}
variable {x y z t f g u v ρ P Q : T}
variable {α : Type} {R : Rel α} {xs ys : List α}
open BitYReconstruct (listTree)
open BitYReconstruct (entryTree keyTree)
variable {d : ℕ} {a : Atom} {pe : ℕ×ℕ}

def single (m : ℕ) (pe : ℕ×ℕ) : List Entry := [(.prime pe.1,(m:ℤ)*(-(pe.2:ℤ)))]
def primeBody := T.mk
  ((pairCode (num 1).literal T.arg.fst).mk
    ((((T.tag 1).literal).mk T.arg.fst).mk (minusCode T.outer T.arg.snd))) T.nil.literal

def primePrice (W : ℕ) := 2*arith W+60

theorem prime_run (hw : m.size ≤ W) (hp : pe.1.size ≤ W) (he : pe.2.size ≤ W)
    (h : RPair pe t) :
    Call (.pair primeBody (num m)) t (listTree entryTree (single m pe)) (primePrice W) := by
  obtain ⟨p,e,rfl,hp',he'⟩ := h
  change p=num pe.1 at hp'
  change e=num pe.2 at he'
  subst p e
  have arg := Within.arg (x:=T.pair (num pe.1) (num pe.2)) (f:=.pair primeBody (num m))
  have co := pair_run (m:=1) (W:=W) .literal arg.left
    (by have : (1:ℕ).size = 1 := (by decide); omega) (by omega)
  have ex := minus_run Within.outer arg.right hw he
  exact Call.body ((Within.mk (Within.mk co
      (Within.mk (Within.mk .literal arg.left) ex)) .literal).mono (by unfold primePrice; omega))

def block (d m : ℕ) (a : Atom) : List Entry :=
  (correction d a).map fun z=>(z.1,(m:ℤ)*z.2)

theorem block_eq (d m : ℕ) (a : Atom) :
    block d m a = (.sign,(m:ℤ))::(.denominator d,(m:ℤ))::a.rational.flatMap (single m) := by
  simp only [block,correction,List.map_cons,mul_one]
  congr 2
  induction a.rational with
  | nil => rfl
  | cons pe ps ih => rw [List.map_cons,List.map_cons,List.flatMap_cons,ih]; rfl

def posCode := (T.bit false).literal.mk T.outer.snd
def startCode := (num (code .sign)).literal.mk ((keyTree .sign).literal.mk posCode)
def denomCode := (pairCode (num 2).literal T.outer.fst).mk
  (((T.tag 2).literal.mk T.outer.fst).mk posCode)
def atomBody := startCode.mk (denomCode.mk
  (gather (primeBody.literal.mk T.outer.snd) T.arg.snd.snd.fst))
def atomPrice (W : ℕ) := arith W + blockPrice (primePrice W) 1 W + 100

theorem block_mono {K M n l : ℕ} (h : n ≤ l) : blockPrice K M n ≤ blockPrice K M l :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem atom_run (hd : d.size ≤ W) (hw : m.size ≤ W) (ha : BitFlagRowData.Atoms a W W)
    (h : RAtom a t) : Call (.pair atomBody (.pair (num d) (num m))) t
      (listTree entryTree (block d m a)) (atomPrice W) := by
  have arg := Within.arg (x:=t) (f:=.pair atomBody (.pair (num d) (num m)))
  have ctx := Within.outer (x:=t) (f:=atomBody) (ρ:=.pair (num d) (num m))
  have co := pair_run (m:=2) (W:=W) .literal ctx.left
    (by have : (2:ℕ).size = 2 := (by decide); omega) (by omega)
  have pos := Within.mk (Within.literal (y:=T.bit false)) ctx.right
  have tail := gather_run (F:=single m) (M:=1) (enc:=entryTree) h.2.2.1
    (fun _ _=>le_rfl) (fun p hp _ r=>prime_run hw (ha.2.2 p hp).1 (ha.2.2 p hp).2 r)
    (Within.mk .literal ctx.right) arg.snd.snd.fst
  have f := block_mono (K:=primePrice W) (M:=1) ha.2.1
  rw [block_eq]
  exact Call.body ((Within.mk (Within.mk .literal (Within.mk .literal pos))
    (Within.mk (Within.mk co (Within.mk (Within.mk .literal ctx.left) pos)) tail)).mono
      (by unfold atomPrice; omega))

end BitYReconstructEncounter
#print axioms BitYReconstructEncounter.atom_run
