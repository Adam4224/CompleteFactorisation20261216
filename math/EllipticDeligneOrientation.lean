module

public import EllipticDeligneObjects

@[expose] public section

/-! Astra 6.2. An unoriented integral rank-two Frobenius module has a
canonical choice of orientation. Integral intertwining isomorphisms then
become precisely the proper basis changes consumed by the class count. -/
noncomputable section
namespace EllipticDeligneOrientation
open EllipticFrobeniusForms EllipticGaussReduction EllipticGaussRootForms
open EllipticOrdinaryDeligne
open scoped Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 10500

abbrev Raw (p t : ℤ) := {A : MatrixTwo // trace A=t ∧ det A=p}

abbrev forget {p t : ℤ} (A : Positive p t) : Raw p t := ⟨A.1,A.2.1,A.2.2.1⟩

def reflectY (A : MatrixTwo) : MatrixTwo := ⟨A.a,-A.b,-A.c,A.d⟩

def mirror : MatrixTwo := ⟨1,0,0,-1⟩

def idTwo : MatrixTwo := ⟨1,0,0,1⟩

lemma left_id (A : MatrixTwo) : mul idTwo A=A := by ext <;> simp [mul,idTwo]
lemma right_id (A : MatrixTwo) : mul A idTwo=A := by ext <;> simp [mul,idTwo]
lemma assoc (A B C : MatrixTwo) : mul (mul A B) C=mul A (mul B C) := by
  ext <;> simp only [mul] <;> ring

lemma mirror_intertwines (A : MatrixTwo) : mul A mirror=mul mirror (reflectY A) := by
  ext <;> simp [mul,mirror,reflectY]

lemma lower_nonzero {p t : ℤ} (A : Raw p t) (neg : t^2-4*p<0) : A.1.c≠0 := by
  intro e
  have q : A.1.a+A.1.d=t := A.2.1
  have d : A.1.a*A.1.d-A.1.b*A.1.c=p := A.2.2
  rw [e,mul_zero,sub_zero] at d
  have e' : (A.1.a-A.1.d)^2=t^2-4*p := by
    calc
      _ = (A.1.a+A.1.d)^2-4*(A.1.a*A.1.d) := by ring
      _ = _ := by rw [q,d]
  exact (not_le_of_gt neg) (e' ▸ sq_nonneg _)

def positive {p t : ℤ} (A : Raw p t) (neg : t^2-4*p<0) : Positive p t :=
  if h : 0<A.1.c then ⟨A.1,A.2.1,A.2.2,h⟩ else
    ⟨reflectY A.1,A.2.1,by simpa only [det,reflectY,neg_mul_neg] using A.2.2,
      by change 0 < - A.1.c; have hn:=lower_nonzero A neg; omega⟩

/-- Actual integral conjugacies with arbitrary choice of bases. -/
def Iso (A B : MatrixTwo) :=
  {S : MatrixTwo // (det S=1 ∨ det S= -1) ∧ mul A S=mul S B}

def preferred {p t : ℤ} (A : Raw p t) (neg : t^2-4*p<0) : Iso A.1 (positive A neg).1 :=
  if h : 0<A.1.c then by
    have eq : positive A neg = (⟨A.1,A.2.1,A.2.2,h⟩ : Positive p t) := dif_pos h
    rw [eq]
    exact ⟨idTwo,Or.inl (by decide),by rw [left_id,right_id]⟩
  else by
    let reflected : Positive p t :=
      ⟨reflectY A.1,A.2.1,by simpa only [det,reflectY,neg_mul_neg] using A.2.2,
        by change 0 < -A.1.c; have hn := lower_nonzero A neg; omega⟩
    have eq : positive A neg = reflected := dif_neg h
    rw [eq]
    exact ⟨mirror,Or.inr (by decide),mirror_intertwines A.1⟩

def compose {A B C : MatrixTwo} (P : Iso A B) (Q : Iso B C) : Iso A C := by
  refine ⟨mul P.1 Q.1,?_ ,?_⟩
  · rw [detMul]
    rcases P.2.1 with p|p <;> rcases Q.2.1 with q|q <;> simp [p,q]
  · rw [←assoc,P.2.2,assoc,Q.2.2,←assoc]

def inverseRaw (P : MatrixTwo) : MatrixTwo :=
  ⟨det P*P.d,-det P*P.b,-det P*P.c,det P*P.a⟩

lemma inverse_det (P : MatrixTwo) (u : det P=1 ∨ det P= -1) :
    det (inverseRaw P)=det P := by
  have e : det (inverseRaw P)=(det P)^2*det P := by simp only [inverseRaw,det]; ring
  rw [e]
  rcases u with h|h <;> simp [h]

lemma inverse_left (P : MatrixTwo) (u : det P=1 ∨ det P= -1) : mul (inverseRaw P) P=idTwo := by
  have one : (det P)^2=1 := by rcases u with h|h <;> simp [h]
  ext <;> simp only [inverseRaw,mul,idTwo]
  · dsimp only [det] at one ⊢
    linear_combination one
  · ring
  · ring
  · dsimp only [det] at one ⊢
    linear_combination one

lemma inverse_right (P : MatrixTwo) (u : det P=1 ∨ det P= -1) : mul P (inverseRaw P)=idTwo := by
  have one : (det P)^2=1 := by rcases u with h|h <;> simp [h]
  ext <;> simp only [inverseRaw,mul,idTwo]
  · dsimp only [det] at one ⊢
    linear_combination one
  · ring
  · ring
  · dsimp only [det] at one ⊢
    linear_combination one

def reversed {A B : MatrixTwo} (P : Iso A B) : Iso B A := by
  refine ⟨inverseRaw P.1,by rw [inverse_det P.1 P.2.1]; exact P.2.1,?_⟩
  have left := inverse_left P.1 P.2.1
  have right := inverse_right P.1 P.2.1
  calc
    _ = mul (mul (inverseRaw P.1) P.1) (mul B (inverseRaw P.1)) := by rw [left,left_id]
    _ = mul (inverseRaw P.1) (mul (mul P.1 B) (inverseRaw P.1)) := by rw [assoc,assoc P.1]
    _ = mul (inverseRaw P.1) (mul A (mul P.1 (inverseRaw P.1))) := by rw [←P.2.2,assoc A]
    _ = _ := by rw [right,right_id]

lemma compose_assoc {A B C D : MatrixTwo} (P : Iso A B) (Q : Iso B C) (R : Iso C D) :
    compose (compose P Q) R=compose P (compose Q R) := Subtype.ext (assoc _ _ _)

def automorphismTransfer {A B : MatrixTwo} (P : Iso A B) : Iso A A ≃ Iso B B where
  toFun Q := compose (compose (reversed P) Q) P
  invFun Q := compose (compose P Q) (reversed P)
  left_inv Q := by
    apply Subtype.ext
    change mul (mul P.1 (mul (mul (inverseRaw P.1) Q.1) P.1)) (inverseRaw P.1)=Q.1
    rw [←assoc P.1,←assoc P.1, inverse_right P.1 P.2.1,left_id,assoc,
      inverse_right P.1 P.2.1,right_id]
  right_inv Q := by
    apply Subtype.ext
    change mul (mul (inverseRaw P.1) (mul (mul P.1 Q.1) (inverseRaw P.1))) P.1=Q.1
    rw [←assoc (inverseRaw P.1),←assoc (inverseRaw P.1),inverse_left P.1 P.2.1,left_id,assoc,
      inverse_left P.1 P.2.1,right_id]

lemma basis_products (B : Basis) :
    mul (fromBasis B) (fromBasis (inverse B))=idTwo ∧
    mul (fromBasis (inverse B)) (fromBasis B)=idTwo := by
  constructor <;> ext <;> simp only [mul,idTwo,fromBasis,inverse]
  all_goals first | exact B.det | (ring; done) | linear_combination B.det

lemma conjugate_iff {A C : MatrixTwo} (B : Basis) : conj A B=C ↔ mul A (fromBasis B)=mul (fromBasis B) C := by
  unfold conj
  obtain ⟨l,r⟩:=basis_products B
  constructor
  · intro e
    rw [←e,←assoc,l,left_id]
  · intro e
    rw [e,←assoc,r,left_id]

def proper {p t : ℤ} {A B : Positive p t} (neg : t^2-4*p<0) (S : Iso A.1 B.1) : Basis :=
  ⟨S.1.a,S.1.c,S.1.b,S.1.d,by
    have e := orientation neg A B S.1 S.2.1 S.2.2
    simpa only [det,mul_comm S.1.b S.1.c] using e⟩

/-- The proper relation and the literal GL₂ relation agree on the oriented
representatives. In particular, the full rational automorphism count is kept. -/
def properEquiv {p t : ℤ} {A B : Positive p t} (neg : t^2-4*p<0) :
    Iso A.1 B.1 ≃ {S : Basis // conj A.1 S=B.1} where
  toFun S := ⟨proper neg S,(conjugate_iff _).mpr S.2.2⟩
  invFun S := ⟨fromBasis S.1,Or.inl (detBasis S.1),(conjugate_iff S.1).mp S.2⟩
  left_inv S := Subtype.ext (by cases S; rfl)
  right_inv S := Subtype.ext (by cases S; rfl)

/-- The direct input of the un-oriented Deligne equivalence on the literal
curve fibre. Its target does not specify a symplectic or oriented basis. -/
structure UnorientedTransport (p m : ℕ) [Fact p.Prime] where
  lattice : Curves p m → Raw (p:ℤ) (EllipticTraceExceptions.trace p m)
  essential : ∀ M : Raw (p:ℤ) (EllipticTraceExceptions.trace p m),∃ c,Nonempty (Iso (lattice c).1 M.1)
  reflect : ∀ c d,Nonempty (Iso (lattice c).1 (lattice d).1) → c=d
  aut : ∀ c,Nonempty (FastEllipticShortOrbits.Auto c ≃ Iso (lattice c).1 (lattice c).1)

/-- Convert a literal unimodular lattice equivalence to the proper forms law,
accounting for both orientation choices and every automorphism. -/
def orientedTransport {p m : ℕ} [Fact p.Prime] (neg : EllipticTraceExceptions.discriminant p m<0)
    (D : UnorientedTransport p m) : Transport p m where
  lattice c := positive (D.lattice c) neg
  essential M := by
    obtain ⟨c,⟨P⟩⟩:=D.essential (forget M)
    let Q := (properEquiv neg) (compose (reversed (preferred (D.lattice c) neg)) P)
    exact ⟨c,Q.1,Q.2⟩
  reflect c d h := by
    obtain ⟨B,hB⟩:=h
    let Q := (properEquiv neg).symm ⟨B,hB⟩
    exact D.reflect c d ⟨compose (compose (preferred (D.lattice c) neg) Q)
      (reversed (preferred (D.lattice d) neg))⟩
  aut c := by
    obtain ⟨e⟩:=D.aut c
    let middle := automorphismTransfer (preferred (D.lattice c) neg)
    exact ⟨e.trans (middle.trans (properEquiv neg))⟩

end EllipticDeligneOrientation
set_option linter.hashCommand false in
#print axioms EllipticDeligneOrientation.properEquiv
set_option linter.hashCommand false in
#print axioms EllipticDeligneOrientation.orientedTransport
