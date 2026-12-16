module

public import BitYBinarySupport

@[expose] public section

/-! Polynomial representation for the two initial seeds. The support
is cached with the coefficient closure. A query inspects at most the
length of the word plus the binary cost of its index at each step. -/
namespace BitYBinaryPoly
open BitXCode BitYCost BitYSparseCode BitYBinary
open SparseBitPolynomial (Word)
open BitOrderedBinarySeed (polynomial)
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

def lookup : T := .branch (.fst .arg) (.literal .nil)
  (.branch (.snd .arg) (.fst (.fst .arg))
    (.app .self (.mk (.snd (.fst .arg)) (.app predCode (.snd .arg)))))

theorem lookup_count (w : Word) (i B : ℕ) (le : i ≤ B) (ρ : T) :
    Within lookup (push (.pair (enc w) (num i)) lookup ρ) (residue 2 (w.getD i 0))
      (w.length*(tick B+40)+14) := by
  induction w generalizing i with
  | nil =>
    simp only [List.getD,List.getElem?_nil,Option.getD_none]
    exact (Within.no Within.arg.left .literal).mono (by simp)
  | cons b xs ih =>
    rw [List.length_cons,Nat.succ_mul]
    have a : Within .arg (push (.pair (enc (b::xs)) (num i)) lookup ρ)
        (.pair (.pair (residue 2 b) (enc xs)) (num i)) 2 := .arg
    cases i with
    | zero =>
      simp only [List.getD,List.getElem?_cons_zero,Option.getD_some]
      exact (a.left.yes (Within.no a.right a.left.left)).mono (by omega)
    | succ j =>
      change Within _ _ (residue 2 (xs.getD j 0)) _
      have t := Within.app .self (a.left.right.mk (predB a.right le)) (ih j (by omega))
      exact (a.left.yes (Within.positive a.right (Nat.succ_pos _) t)).mono (by omega)

def readAt : T := .app (.lam lookup) (.mk (.fst .outer) .arg)
def build : T := .mk (.mk (.app (.lam scan) (.mk .arg (.literal .nil)))
  (.mk (.lam readAt) (.literal .nil))) (.literal .nil)
def image (w : Word) (ρ : T) : T :=
  .pair (.pair (nums (nz w 0)) (.pair (.pair readAt (push (enc w) build ρ)) .nil)) .nil
def charge (n : ℕ) := n*(tick n+40)+25

theorem construct (w : Word) (ρ : T) :
    Within build (push (enc w) build ρ) (image w ρ) (charge w.length) := by
  have h := scan_count w 0 w.length (by omega) (push (enc w) build ρ)
  exact (((Within.app .lam (Within.arg.mk .literal) h).mk
    (Within.lam.mk .literal)).mk .literal).mono (by unfold charge; omega)

theorem compiled {p ρ : T} {i : ℕ} {w : Word} (t : Within p ρ (enc w) i) :
    Within (.app (.lam build) p) ρ (image w ρ) (i+charge w.length+2) :=
  (Within.app .lam t (construct w ρ)).mono (by omega)

def RPoly : Rel (Polynomial (ZMod 2)) := fun f =>
  more (more (RFinset RN f.1.1)
    (more (Arrow RN (fun _ => RZ 2) f.1.2)
      (more (Erased _ f.1.3) (fun _ => True)))) (fun _ => True)

theorem rule (ρ : T) : Realizes (Arrow RW fun _ => RPoly) polynomial (.lam build) ρ := by
  apply Realizes.lam
  intro w v h
  rw [canon h]
  refine ⟨_,(construct w ρ).value,⟨support w,?_,rfl,trivial⟩,trivial⟩
  rintro j _ rfl
  let γ := push (num j) readAt (push (enc w) build ρ)
  have u := lookup_count w j j le_rfl γ
  have e : Within readAt γ (residue 2 (w.getD j 0)) _ :=
    Within.app .lam (Within.outer.left.mk .arg) u
  exact ⟨_,⟨_,_,rfl,e.value⟩,rfl⟩

end BitYBinaryPoly

def YPrograms.code.BitOrderedBinarySeed.polynomial := BitXCode.T.lam BitYBinaryPoly.build

open BitXCode BitYSparseCode in
theorem YPrograms.correct.BitOrderedBinarySeed.polynomial (ρ : T) :
    Realizes (Arrow RW fun _ => BitYBinaryPoly.RPoly) BitOrderedBinarySeed.polynomial
      YPrograms.code.BitOrderedBinarySeed.polynomial ρ := BitYBinaryPoly.rule ρ

set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitOrderedBinarySeed.polynomial
