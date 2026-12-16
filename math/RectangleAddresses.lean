module

public import KalaiDyadicProposal

@[expose] public section

/-! Astra 6.2. Exact finite numerical addresses contributing to a given
coefficient. The offset in this type is one based, as in the printed count. -/
noncomputable section
namespace RectangleAddresses
open KalaiDyadicProposal
open scoped BigOperators Classical

@[ext] structure Address where
  i : ℕ
  j : ℕ
  d : ℕ
  u : ℕ
  v : ℕ
  b : ℕ
  deriving DecidableEq

def value (z : Address) := z.d^2*z.u*z.v
def valid (K : ℕ) (z : Address) :=
  2*z.i+z.j≤K ∧ 2^z.i≤z.d ∧ z.d<2^(z.i+1) ∧ 2^z.j≤z.u ∧ z.u<2^(z.j+1) ∧
  0<z.v ∧ z.v≤2^(K-2*z.i-z.j) ∧ 0<z.b ∧ z.b≤z.d

def address {K a : ℕ} (x : Proposal K a) : Address := ⟨x.i,x.j,x.d,x.u,x.v,x.b⟩

theorem eligible {K a : ℕ} (x : Proposal K a) : valid K (address x) ∧ value (address x)=a :=
  ⟨⟨x.budget,x.d_lower,x.d_upper,x.u_lower,x.u_upper,x.hv,x.v_upper,x.hb,x.bd⟩,x.product⟩

def recover {K a : ℕ} (z : Address) (good : valid K z) (eq : value z=a) : Proposal K a :=
  ⟨⟨z.d,z.u,z.v,z.b,(Nat.pow_pos (by decide : 0<2)).trans_le good.2.1,
    (Nat.pow_pos (by decide : 0<2)).trans_le good.2.2.2.1,good.2.2.2.2.2.1,
    good.2.2.2.2.2.2.2.1,good.2.2.2.2.2.2.2.2,eq⟩,z.i,z.j,good.1,good.2.1,good.2.2.1,
    good.2.2.2.1,good.2.2.2.2.1,good.2.2.2.2.2.2.1⟩

theorem inject {K a : ℕ} : Function.Injective (@address K a) := by
  intro x y h
  have hi:=congrArg Address.i h
  have hj:=congrArg Address.j h
  have hd:=congrArg Address.d h
  have hu:=congrArg Address.u h
  have hv:=congrArg Address.v h
  have hb:=congrArg Address.b h
  cases x with | mk dx i j h1 h2 h3 h4 h5 h6 =>
    cases y with | mk dy k l g1 g2 g3 g4 g5 g6 =>
      cases dx;cases dy;congr

def finite {K a : ℕ} (lo : a≤2^K) : Fintype (Proposal K a) :=
  Fintype.ofEquiv (indexed a) (((proposed_decompositions K a lo).trans (decomposition_indices a)).symm)

def witnesses (K a : ℕ) (lo : a≤2^K) : Finset Address := by
  letI:=finite lo;exact Finset.univ.image (@address K a)

theorem counted (K a : ℕ) (lo : a≤2^K) : (witnesses K a lo).card=KalaiDyadicProposal.multiplicity a := by
  letI:=finite lo
  rw [witnesses,Finset.card_image_of_injective _ inject,Finset.card_univ,←Nat.card_eq_fintype_card,
    proposal_count K a lo]

theorem mem (K a : ℕ) (lo : a≤2^K) (z : Address) :
    z∈witnesses K a lo ↔ valid K z ∧ value z=a := by
  letI:=finite lo
  constructor
  · intro h;obtain ⟨v,_,hv⟩:=Finset.mem_image.mp h;exact hv ▸ eligible v
  · rintro ⟨good,eq⟩
    exact Finset.mem_image.mpr ⟨recover z good eq,Finset.mem_univ _,by cases z;rfl⟩

end RectangleAddresses
set_option linter.hashCommand false in
#print axioms RectangleAddresses.counted
