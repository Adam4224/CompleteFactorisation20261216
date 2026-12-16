module

public import BitYProbeCountLoad
public import BitProbePaidCursor

@[expose] public section

/-! Computation of the exact charge stored at every powered packet
read, including on exhaustion. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible

def billCtx (s : Spec × ℕ) := T.pair s.1.ctx (num s.2)
def billSize (s : Spec × ℕ) := s.1.size+s.2.size

theorem bill_fast :
    Num billCtx billSize (fun s => BitProbePaidCursor.packet s.2 s.1.N (s.1.n+2) s.1.prec) := by
  have sN : Small billSize (fun s => s.1.N.size) :=
    Small.scale.mono (by intro s; unfold billSize Spec.size; omega)
  have sn : Small billSize (fun s => s.1.n) :=
    Small.scale.mono (by intro s; unfold billSize Spec.size; omega)
  have sp : Small billSize (fun s => s.1.prec) :=
    Small.scale.mono (by intro s; unfold billSize Spec.size; omega)
  have sa : Small billSize (fun s => s.2.size) :=
    Small.scale.mono (by intro s; unfold billSize; omega)
  have h : Fast billCtx billSize (fun s => s.1.ctx) := Fast.left (y:=fun s => num s.2) Fast.input
  have a : Num billCtx billSize Prod.snd := ⟨sa,Fast.right (x:=fun s => s.1.ctx) Fast.input⟩
  unfold Spec.ctx at h
  have n : Num billCtx billSize (fun s => s.1.N) := ⟨sN,h.left⟩
  have ds : Dimensions billCtx billSize (fun s => s.1.layout) :=
    ⟨((sp.pow 8).add (sn.add (.const 2))).add (sN.pow 2),
      (Num.of_small sp h.right.right).power 8,
      (Num.of_small sn h.right.left).add (.const 2),n.size.power 2⟩
  have left := (Num.const 128).mul (ds.cap.add (.const 1))
  have right := (((a.add ds.cap.size).add ds.degree).add ds.exp).add (.const 2)
  exact left.mul (right.power 2)

noncomputable def billCode := Classical.choose bill_fast.fast
noncomputable def billExponent := Classical.choose
  (Classical.choose_spec (Classical.choose_spec bill_fast.fast)).1
noncomputable def billPrice (N n A t : ℕ) := (N.size+n+t+A.size+2)^billExponent

theorem bill_count (N n A t : ℕ) (pos : 0 < t^8) (c : T) :
    Within billCode (.pair (.pair (.pair (num N) (.pair (num n) (num t))) (num A)) c)
      (num (BitProbePaidCursor.packet A N (n+2) t)) (billPrice N n A t) := by
  let s : Spec × ℕ := (⟨N,n,t,pos⟩,A)
  have h := Classical.choose_spec (Classical.choose_spec bill_fast.fast)
  exact (h.2 s c).mono (Classical.choose_spec h.1 s)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.bill_count
