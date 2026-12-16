module

public import LPPPrintedFibres
public import CantorSexticMark

@[expose] public section

/-! Astra 6.2. The two Frobenius point-count identities force the
required order on the actual raw affine normal form. An odd trace
also computes a rational Weierstrass mark on a sextic chart. -/
noncomputable section
namespace LPPTracePointCounts
open LPPWeilBox LPPActualPicard CantorPointCountField
open CantorPointCountFibres CantorRawQuinticFibre
open Polynomial
open scoped Polynomial
set_option maxHeartbeats 4000000
set_option maxRecDepth 11500

variable {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)]

def firstTrace (p : ℕ) (a : ℤ) : ℤ := (p:ℤ)+1-a

def secondTrace (p : ℕ) (a b : ℤ) : ℤ :=
  (p:ℤ)^2+1-(a^2-2*(b+2*(p:ℤ)))

def Chart (p : ℕ) [Fact p.Prime] [NeZero p] (f : (Base p)[X]) : Prop :=
  Squarefree f ∧ (f.natDegree=5 ∨ f.natDegree=6)

def countOne (f : (Base p)[X]) : ℕ :=
  if f.natDegree=5 then projectiveCountOne f else Nat.card (CantorSexticMark.EvenPoints f)

def countTwo (f : (Base p)[X]) : ℕ :=
  if f.natDegree=5 then projectiveCountTwo f else
    Nat.card (CantorSexticMark.EvenPoints (f.map (lift p)))

def traceCounts (a b : ℤ) (f : (Base p)[X]) : Prop :=
  (countOne f:ℤ)=firstTrace p a ∧ (countTwo f:ℤ)=secondTrace p a b

theorem order_of_counts {q r s : ℕ} {a b : ℤ}
    (c1 : (r:ℤ)=firstTrace p a) (c2 : (s:ℤ)=secondTrace p a b)
    (h : 2*q+2*p=r^2+s) : (q:ℤ)=(weilPolynomial p a b).eval 1 := by
  have e : (2:ℤ)*(q:ℤ)+2*(p:ℤ)=(r:ℤ)^2+(s:ℤ) := by exact_mod_cast h
  rw [c1,c2] at e
  rw [evalOne]
  unfold firstTrace secondTrace orderValue at *
  nlinarith only [e]

theorem odd_count {a : ℤ} (oddP : Odd p) (oddA : Odd a) {r : ℕ}
    (h : (r:ℤ)=firstTrace p a) : Odd r := by
  have hp' : Odd (p:ℤ) := by exact_mod_cast oddP
  obtain ⟨u,hu⟩ := hp'
  obtain ⟨v,hv⟩ := oddA
  apply Nat.odd_iff.mpr
  unfold firstTrace at h
  omega

def MarkedFrom (f g : (Base p)[X]) : Prop :=
  (f.natDegree=5 ∧ g=f) ∨
    (f.natDegree=6 ∧ ∃r : Base p,f.IsRoot r ∧ g=CantorSexticMark.mark f r)

theorem markedQuintic {a b : ℤ} {f : (Base p)[X]}
    (oddP : Odd p) (oddA : Odd a) (two : (2:Base p)≠0)
    (model : Chart p f) (counts : traceCounts a b f) :
    ∃ g : (Base p)[X], MarkedFrom f g ∧ g.natDegree=5 ∧ Squarefree g ∧
      (GuardedCantorPopulation.orderOf g:ℤ)=(weilPolynomial p a b).eval 1 := by
  obtain ⟨sq,degree⟩ := model
  obtain ⟨c1,c2⟩ := counts
  rcases degree with d|d
  · refine ⟨f,Or.inl ⟨d,rfl⟩,d,sq,?_⟩
    have first : (projectiveCountOne f:ℤ)=firstTrace p a := by simpa only [countOne,if_pos d] using c1
    have other : (projectiveCountTwo f:ℤ)=secondTrace p a b := by simpa only [countTwo,if_pos d] using c2
    exact order_of_counts first other (reduced_point_count_twice f two sq)
  · have not5 : f.natDegree≠5 := d ▸ (by decide : (6:ℕ)≠5)
    have first : (Nat.card (CantorSexticMark.EvenPoints f):ℤ)=firstTrace p a := by
      simpa only [countOne,if_neg not5] using c1
    have other : (Nat.card (CantorSexticMark.EvenPoints (f.map (lift p))):ℤ)=secondTrace p a b := by
      simpa only [countTwo,if_neg not5] using c2
    obtain ⟨r,root,fd,fs,ord⟩ := CantorSexticMark.actual d sq two (odd_count oddP oddA first)
    exact ⟨_,Or.inr ⟨d,r,root,rfl⟩,fd,fs,order_of_counts first other ord⟩

end LPPTracePointCounts

set_option linter.hashCommand false in
#print axioms LPPTracePointCounts.markedQuintic
