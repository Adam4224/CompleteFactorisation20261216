module

public import BitYProbeCountRead

@[expose] public section

/-! Explicit linear indices for the physical product tape. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible NativeProbeFairBits NativeProbePackedBits
open NativeProbeLiteralProposal (Tape)
open NativeProbeLazyRoots (Rank Address)

structure Layout where
  e : ℕ
  d : ℕ
  b : ℕ
  he : 0 < e
  hd : 2 ≤ d

namespace Layout

def span (l : Layout) := width l.e l.d
def cap (l : Layout) := bitCap l.e l.d l.b
def size (l : Layout) := l.e+l.d+l.b
def ctx (l : Layout) := T.pair (num l.e) (.pair (num l.d) (num l.b))
abbrev Addr (l : Layout) := Address l.d l.b l.d

def choice (l : Layout) (i : Fin (l.e-1)) : Fin l.cap :=
  Fin.castAdd ((l.d*(l.b*l.d))*(l.b*l.span)+l.b*l.span) i

def idx (l : Layout) (j : Fin l.b) (i : Fin l.span) : Fin l.cap :=
  Fin.natAdd (l.e-1) (Fin.natAdd ((l.d*(l.b*l.d))*(l.b*l.span)) (finProdFinEquiv (j,i)))

def root (l : Layout) (a : l.Addr) (j : Fin l.b) (i : Fin l.span) : Fin l.cap :=
  Fin.natAdd (l.e-1) (Fin.castAdd (l.b*l.span)
    (finProdFinEquiv (addresses l.d l.b l.hd a,finProdFinEquiv (j,i))))

theorem idx_val (l : Layout) (j : Fin l.b) (i : Fin l.span) :
    (l.idx j i).val = (l.e-1)+((l.d*(l.b*l.d))*(l.b*l.span)+(i.val+l.span*j.val)) := rfl

theorem root_val (l : Layout) (a : l.Addr) (j : Fin l.b) (i : Fin l.span) :
    (l.root a j i).val = (l.e-1)+((i.val+l.span*j.val)+(l.b*l.span)*
      (((rank l.d l.hd a.2.2).val+l.d*a.2.1.val)+(l.b*l.d)*a.1.val)) := rfl

def unpack (l : Layout) (f : Bits l.cap) : Tape (2^l.e) l.d l.b :=
  literal l.e l.d l.b l.he ((packed l.e l.d l.b l.hd).symm f)

theorem choice_eq (l : Layout) (f : Bits l.cap) :
    (l.unpack f).1.val = (decode (l.e-1) (fun i => f (l.choice i))).val := rfl

theorem idx_eq (l : Layout) (f : Bits l.cap) (j : Fin l.b) :
    ((l.unpack f).2.1 j).val = (decode l.span (fun i => f (l.idx j i))).val := rfl

theorem root_eq (l : Layout) (f : Bits l.cap) (a : l.Addr) (j : Fin l.b) :
    ((l.unpack f).2.2 a j).val = (decode l.span (fun i => f (l.root a j i))).val := rfl

end Layout

def rankTree {d : ℕ} : Rank d → T
  | .inl i => .pair (.bit false) (num i.val)
  | .inr b => .pair (.bit true) (.bit b)

def addrTree {d b : ℕ} (a : Address d b d) : T :=
  .pair (num a.1.val) (.pair (num a.2.1.val) (rankTree a.2.2))

abbrev RAddr (d b : ℕ) := RP (RF d) (RP (RF b) (RSum (RF (d-2)) RB))

theorem addr_eq {d b : ℕ} {a : Address d b d} {x : T} (h : RAddr d b a x) :
    x = addrTree a := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨_,_,rfl,rfl,_,_,rfl,rfl,h⟩ := h
  cases k <;> obtain ⟨_,rfl,rfl⟩ := h <;> rfl

theorem addr_rel {d b : ℕ} (a : Address d b d) : RAddr d b a (addrTree a) := by
  obtain ⟨i,j,k⟩ := a
  refine ⟨_,_,rfl,rfl,_,_,rfl,rfl,?_⟩
  cases k <;> exact ⟨_,rfl,rfl⟩

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.Layout.root_eq
