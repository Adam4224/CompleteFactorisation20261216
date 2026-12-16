module

public import BitYSparseWidth
public import BitFlagScanRate
public import BitYProbePoly

@[expose] public section

/-! Width of a row address enters the unit tariff only through
its binary length. Keep the polynomial in the local volume separate
from the number of pages in the archive. -/
namespace BitYSparse
open BitYProbe BitFlagEmitterProfile BitFlagScanRate
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

private abbrev Arg := ℕ × ℕ × ℕ
private def weight (i : Arg) := i.1+i.2.2+i.2.1.size

theorem quadratic_poly : ∃ K d : ℕ, ∀ A m n : ℕ,
    rate A m n + outputCount n n ≤ K * (A+n+m.size+1)^d := by
  let C := fun j => Poly.const (b:=weight) j
  have A : Poly weight (fun i => i.1) := (Poly.self _).mono fun i => by unfold weight; omega
  have n : Poly weight (fun i => i.2.2) := (Poly.self _).mono fun i => by unfold weight; omega
  have m : Poly weight (fun i => i.2.1.size) := (Poly.self _).mono fun i => by unfold weight; omega
  have out : Poly weight (fun i => outputCount i.2.2 i.2.2) := by
    have triple := n.mul (n.mul n)
    exact ((((n.mul (n.mul (n.add (C 2)))).add triple).add n).add triple).add (C 3)
  have addr : Poly weight (fun i => (i.2.1+i.2.1*outputCount i.2.2 i.2.2).size) := by
    refine ((m.add (m.add out.size)).add (C 1)).mono fun i => ?_
    exact (add_size _ _).trans (Nat.add_le_add_right (Nat.add_le_add_left (mul_size _ _) _) _)
  have price : Poly weight (fun i => rate i.1 i.2.1 i.2.2) := by
    let fb := BitFlagAtom.wordBill
    have word {x : Arg → ℕ} (u : Poly weight x) : Poly weight (fun i => fb i.1 (x i)) :=
      ((C 128).mul (A.add (C 1))).mul ((((C 2).mul u).add (C 3)).pow 2)
    have wp {x y : Arg → ℕ} (u : Poly weight x) (v : Poly weight y) :
        Poly weight (fun i => BitFlagEntryPrice.wordPrice i.2.2 (x i) (y i)) :=
      (n.mul ((v.add ((C 3).mul (u.add (C 1)))).add (C 4))).add (C 1)
    have wc {x : Arg → ℕ} (u : Poly weight x) :
        Poly weight (fun i => BitMountKeyCode.unit (x i)) := (C 64).mul ((u.add (C 1)).pow 2)
    have np := n.add (C 2)
    have ap := A.add (C 1)
    have sq := n.mul n
    have fac := ((((C 16).mul ap).mul np).mul np).add (C 4)
    have rational := (wp (n.mul np) (wp np ((((C 9).mul n).add (C 12)).add
      ((np.mul (fac.add (C 4))).add (C 1))))).add
        (((n.mul (n.mul np)).mul ((word (n.add n)).add (C 4))).add (C 1))
    have norm := (wp sq (wp n ((n.mul (fac.add (C 4))).add (C 1)))).add
      (((n.mul sq).mul ((word (n.add n)).add (C 4))).add (C 1))
    have pair := ((C 2).mul n).add (C 3)
    have suc := n.add (C 1)
    have inv := pair.mul (((C 64).mul ap).mul (suc.pow 4))
    have ic := (((((C 16).mul ap).mul (pair.pow 2)).add inv).add ((C 2).mul (word n))).add (C 7)
    have ideal := (n.mul ((((wp n ((n.mul ic).add (C 1))).add
      ((sq.mul ((word n).add (C 4))).add (C 1))).add ((C 3).mul (sq.add (C 1)))).add (C 4))).add (C 1)
    have power := (((C 3).mul n).add (C 1)).mul (((C 32).mul ap).mul (suc.pow 2))
    have atom := (power.add ((C 2).mul (word n))).add (C 5)
    have row := (n.mul ((((n.mul (atom.add (C 6))).add (C 1)).add (word n)).add (C 7))).add (C 1)
    have occ := (((C 3).mul n).add (word (n.size.max n))).add (C 8)
    have fee := (((n.mul ((suc.mul (((C 4).mul n).add (C 22))).add (C 7))).add
      (C 1)).add (word (n.size.max n))).add (C 6)
    have mag := ((n.size.add n.size).add n).add (C 1)
    have signCost := (((n.mul fee).add (C 1)).add ((C 8).mul ((n.add (n.mul suc)).add (C 1)))).mul
      (word (((((suc.size.add n).add sq).add (C 1)).add mag).add (n.mul suc).size |>.add (C 3)))
    have tail := ((((n.mul occ).add (C 1)).add signCost).add (word mag)).add (C 10)
    have cap := ((((((rational.add (ideal.add (((n.mul sq).mul (C (6+4))).add (C 1)))).add
      ((n.mul ((row.add (C 6)).add (C 4))).add (C 1))).add norm).add tail).add ((C 3).mul out))).add (C 36)
    have os := out.add (C 1)
    have sort := ((((os.mul os).mul (C (2*51+2+32))).add ((C 4).mul os)).add
      ((out.mul (C (2*51+12))).add (C 1))).add (((C 8).mul out).add (C 1))
    have T := ((C 16).mul n).add A
    have rc := cap.add (((sort.add ((C 6).mul out)).add (C 3)).mul (wc ((T.add out.size).add (C 2))))
    exact (ap.mul ((rc.add (C 7)).add (C 5))).add
      ((((C (4096*(51+1))).mul ((out.add (C 2)).pow 2)).add ((C 12).mul os)).mul
        (wc ((T.add addr).add (C 4))))
  obtain ⟨K,d,h⟩ := price.add out
  exact ⟨K,d,fun a b c => h (a,b,c)⟩

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.quadratic_poly
