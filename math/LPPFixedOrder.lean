module

public import LPPActualPicard

@[expose] public section

/-! Astra 6.2. The fixed subring of the actual nonmaximal CM order is
exactly the embedded trace order. This is the integral R-plus
identification used in LPP II §7 and the conductor square. -/
noncomputable section
namespace LPPFixedOrder
open LPPQuadraticOrder LPPIntegralTrace LPPPolarizedInvolution
set_option maxRecDepth 11000
set_option maxHeartbeats 4200000

variable (p a b : ℤ)

def relativeBasis : Module.Basis (Fin 2) (RealOrder a b) (FullOrder p a b) :=
  LPPQuadraticOrder.basis (gen a b) (zMap a b p)

theorem coefficient_one (u v : RealOrder a b) :
    (relativeBasis p a b).repr (rMap p a b u+rMap p a b v*unitRoot p a b) 1=v := by
  exact (coordinateAffine (gen a b) (zMap a b p) u v (1 : Fin 2)).trans
    (ite_eq_right (show (1 : Fin 2) ≠ 0 by decide))

theorem decompose (x : FullOrder p a b) :
    x = rMap p a b ((relativeBasis p a b).repr x 0)+
      rMap p a b ((relativeBasis p a b).repr x 1)*unitRoot p a b :=
  (coordinateExpand (gen a b) (zMap a b p) x).symm

theorem conjugate_explicit (u v : RealOrder a b) :
    integralConj p a b (rMap p a b u+rMap p a b v*unitRoot p a b)=
      rMap p a b (u+v*traceRoot a b)+rMap p a b (-v)*unitRoot p a b := by
  rw [map_add,map_mul,AlgHom.commutes,AlgHom.commutes,integralConjRoot,
    LPPIntegralFrobenius.conjugateRoot,map_add,map_mul,map_neg]
  change rMap p a b u + rMap p a b v*(rMap p a b (traceRoot a b)-unitRoot p a b)=_
  ring

theorem real_no_two_torsion {v : RealOrder a b} (h : -v=v) : v=0 := by
  let B := LPPQuadraticOrder.basis a b
  apply B.repr.injective
  ext i
  have e := congrArg (fun z : RealOrder a b => B.repr z i) h
  simp only [map_neg,Finsupp.neg_apply,map_zero,Finsupp.zero_apply] at e ⊢
  omega

theorem fixed (x : FullOrder p a b) :
    integralConj p a b x=x ↔ ∃ u : RealOrder a b,rMap p a b u=x := by
  constructor
  · intro h
    let u := (relativeBasis p a b).repr x 0
    let v := (relativeBasis p a b).repr x 1
    have d : x=rMap p a b u+rMap p a b v*unitRoot p a b := decompose p a b x
    have e := h
    rw [d,conjugate_explicit] at e
    have e1 := congrArg (fun z : FullOrder p a b=>(relativeBasis p a b).repr z 1) e
    change (relativeBasis p a b).repr (rMap p a b (u+v*traceRoot a b)+rMap p a b (-v)*unitRoot p a b) 1=
      (relativeBasis p a b).repr (rMap p a b u+rMap p a b v*unitRoot p a b) 1 at e1
    rw [coefficient_one,coefficient_one] at e1
    have v0 := real_no_two_torsion a b e1
    exact ⟨u,by rw [d,v0,map_zero,zero_mul,add_zero]⟩
  · rintro ⟨u,rfl⟩
    exact AlgHom.commutes (integralConj p a b) u

end LPPFixedOrder

set_option linter.hashCommand false in
#print axioms LPPFixedOrder.fixed
