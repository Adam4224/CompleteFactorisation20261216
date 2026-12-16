module

public import EllipticGaussRootForms
public import EllipticGaussStabilizers

@[expose] public section

/-! Astra 6.2. Exact ordinary rank-two Frobenius models and their oriented
binary-form conjugacy. No ideal-class classification enters this bridge. -/

noncomputable section
namespace EllipticFrobeniusForms
open EllipticReducedKronecker EllipticGaussReduction EllipticGaussRootForms
open EllipticGaussStabilizers
set_option maxHeartbeats 3800000

@[ext] structure MatrixTwo where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def trace (M : MatrixTwo) : ℤ := M.a+M.d
def det (M : MatrixTwo) : ℤ := M.a*M.d-M.b*M.c

def fromBasis (B : Basis) : MatrixTwo := ⟨B.x,B.u,B.y,B.v⟩

def mul (M N : MatrixTwo) : MatrixTwo :=
  ⟨M.a*N.a+M.b*N.c,M.a*N.b+M.b*N.d,M.c*N.a+M.d*N.c,M.c*N.b+M.d*N.d⟩

def conj (M : MatrixTwo) (B : Basis) : MatrixTwo :=
  mul (fromBasis (inverse B)) (mul M (fromBasis B))

def associated (M : MatrixTwo) : Form := (M.c,M.d-M.a,-M.b)

theorem associatedDisc (M : MatrixTwo) : disc (associated M)=trace M^2-4*det M := by
  unfold disc associated trace det
  dsimp
  ring

theorem traceConj (M : MatrixTwo) (B : Basis) : trace (conj M B)=trace M := by
  calc
    _ = trace M*(B.x*B.v-B.y*B.u) := by unfold trace conj mul fromBasis inverse; dsimp; ring
    _ = _ := by rw [B.det,mul_one]

theorem detMul (M N : MatrixTwo) : det (mul M N)=det M*det N := by unfold det mul; dsimp; ring

theorem detBasis (B : Basis) : det (fromBasis B)=1 := by simpa [det,fromBasis,mul_comm] using B.det

theorem detConj (M : MatrixTwo) (B : Basis) : det (conj M B)=det M := by
  rw [conj,detMul,detMul,detBasis,detBasis,mul_one,one_mul]

theorem conjugateForm (M : MatrixTwo) (B : Basis) :
    associated (conj M B)=changeForm (associated M) B := by
  apply Prod.ext
  · unfold associated conj mul fromBasis inverse changeForm value; dsimp; ring
  apply Prod.ext
  · unfold associated conj mul fromBasis inverse changeForm cross; dsimp; ring
  · unfold associated conj mul fromBasis inverse changeForm value; dsimp; ring

theorem eqOfForm {M N : MatrixTwo} (h : trace M=trace N) (f : associated M=associated N) : M=N := by
  have hc := congrArg Prod.fst f
  have hd := congrArg (fun q : Form=>q.2.1) f
  have hb := congrArg (fun q : Form=>q.2.2) f
  change M.c=N.c at hc
  change M.d-M.a=N.d-N.a at hd
  change -M.b= -N.b at hb
  apply MatrixTwo.ext <;> unfold trace at h <;> omega

def orthogonalModel (t : ℤ) (q : Form) : MatrixTwo :=
  ⟨(t-q.2.1)/2,-q.2.2,q.1,(t+q.2.1)/2⟩

private theorem sqModTwo (a : ℤ) : a^2%2=a%2 := by
  rw [pow_two,Int.mul_emod]
  have lo := Int.emod_nonneg a (by decide : (2:ℤ)≠0)
  have hi := Int.emod_lt_of_pos a (by decide : (0:ℤ)<2)
  interval_cases a%2 <;> decide

theorem modelFormula {t p : ℤ} {q : Form} (h : disc q=t^2-4*p) :
    trace (orthogonalModel t q)=t ∧ det (orthogonalModel t q)=p ∧
      associated (orthogonalModel t q)=q := by
  rcases q with ⟨A,B,C⟩
  change B^2-4*A*C=t^2-4*p at h
  have parity : B^2%2=t^2%2 := by
    rw [show B^2=t^2+2*(2*(A*C-p)) by linarith only [h],Int.add_mul_emod_self_left]
  rw [sqModTwo,sqModTwo] at parity
  have dvdSub : (2:ℤ)∣t-B := by omega
  have dvdSum : (2:ℤ)∣t+B := by omega
  have e0 := Int.ediv_mul_cancel dvdSub
  have e1 := Int.ediv_mul_cancel dvdSum
  refine ⟨?_,?_,?_⟩
  · change (t-B)/2+(t+B)/2=t
    omega
  · change (t-B)/2*((t+B)/2)- -C*A=p
    have e : ((t-B)/2*2)*((t+B)/2*2)=(t-B)*(t+B) := by rw [e0,e1]
    nlinarith only [e,h]
  · change (A,(t+B)/2-(t-B)/2,-(-C))=(A,B,C)
    rw [show (t+B)/2-(t-B)/2=B by omega,neg_neg]

/-- The orientation of a rank-two real Frobenius module is chosen by
positivity of the alternating determinant det(v,Mv). -/
def Positive (p t : ℤ) := {M : MatrixTwo // trace M=t ∧ det M=p ∧ 0<M.c}

def positiveFormEquiv {p t : ℤ} :
    Positive p t ≃ {q : Form // disc q=t^2-4*p ∧ 0<q.1} where
  toFun M := ⟨associated M.1,by rw [associatedDisc,M.2.1,M.2.2.1],M.2.2.2⟩
  invFun q := ⟨orthogonalModel t q.1,(modelFormula q.2.1).1,
    (modelFormula q.2.1).2.1,q.2.2⟩
  left_inv M := Subtype.ext (eqOfForm ((modelFormula (p := p) (t := t) (associatedDisc M.1 |>.trans (by
      rw [M.2.1,M.2.2.1]))).1.trans M.2.1.symm)
    (modelFormula (p := p) (t := t) (associatedDisc M.1 |>.trans (by rw [M.2.1,M.2.2.1]))).2.2)
  right_inv q := Subtype.ext (modelFormula q.2.1).2.2

theorem conjugacyIff {p t : ℤ} (M N : Positive p t) (B : Basis) :
    conj M.1 B=N.1 ↔ changeForm (associated M.1) B=associated N.1 := by
  constructor
  · intro eq
    rw [←conjugateForm,eq]
  · intro eq
    exact eqOfForm ((traceConj _ _).trans (M.2.1.trans N.2.1.symm)) ((conjugateForm _ _).trans eq)

def MatrixAuto (M : MatrixTwo) := {B : Basis // conj M B=M}

def stabilizers {p t : ℤ} (M : Positive p t) : MatrixAuto M.1 ≃ Auto (associated M.1) where
  toFun a := ⟨a.1,(conjugacyIff M M a.1).mp a.2⟩
  invFun a := ⟨a.1,(conjugacyIff M M a.1).mpr a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Integral Verschiebung is automatic from the actual trace and
determinant, since V=t-M and MV=VM=p. -/
def verschiebung (t : ℤ) (M : MatrixTwo) : MatrixTwo := ⟨t-M.a,-M.b,-M.c,t-M.d⟩

def scalar (p : ℤ) : MatrixTwo := ⟨p,0,0,p⟩

theorem frobeniusV {p t : ℤ} (M : Positive p t) :
    mul M.1 (verschiebung t M.1)=scalar p ∧ mul (verschiebung t M.1) M.1=scalar p := by
  have step (A : MatrixTwo) (e : A.a+A.d=t) (dd : A.a*A.d-A.b*A.c=p) :
      mul A (verschiebung t A)=scalar p ∧ mul (verschiebung t A) A=scalar p := by
    rw [←e]
    constructor <;> apply MatrixTwo.ext <;> simp only [mul,verschiebung,scalar] <;>
      first | exact dd | (ring; done) | linear_combination dd
  exact step M.1 M.2.1 M.2.2.1

theorem orientation {p t : ℤ} (neg : t^2-4*p<0) (M N : Positive p t)
    (P : MatrixTwo) (unit : det P=1 ∨ det P= -1) (h : mul M.1 P=mul P N.1) :
    det P=1 := by
  have h1 := congrArg MatrixTwo.a h
  have h2 := congrArg MatrixTwo.c h
  change M.1.a*P.a+M.1.b*P.c=P.a*N.1.a+P.b*N.1.c at h1
  change M.1.c*P.a+M.1.d*P.c=P.c*N.1.a+P.d*N.1.c at h2
  have norm : value (associated M.1) P.a P.c=det P*N.1.c := calc
    _ = P.a*(M.1.c*P.a+M.1.d*P.c)-P.c*(M.1.a*P.a+M.1.b*P.c) := by
      unfold value associated
      dsimp
      ring
    _ = _ := by rw [h1,h2]; unfold det; ring
  have nz : P.a≠0 ∨ P.c≠0 := by
    by_contra! h0
    have dd : det P=0 := by simp [det,h0.1,h0.2]
    rw [dd] at unit
    omega
  have hdisc : disc (associated M.1)<0 := by rwa [associatedDisc,M.2.1,M.2.2.1]
  have v := value_pos (q:=associated M.1) M.2.2.2 hdisc nz
  rw [norm] at v
  rcases unit with yes|no
  · exact yes
  · rw [no,neg_one_mul] at v
    have pp : 0<N.1.c := N.2.2.2
    omega

end EllipticFrobeniusForms

#print axioms EllipticFrobeniusForms.conjugacyIff
#print axioms EllipticFrobeniusForms.positiveFormEquiv
#print axioms EllipticFrobeniusForms.stabilizers
#print axioms EllipticFrobeniusForms.frobeniusV
#print axioms EllipticFrobeniusForms.orientation
