module

public import BitYProbeCountProgram
public import BitYProbeEntry

@[expose] public section

/-! One factorial factor suffices for the evaluator visits on an
actual field. All other factors are uniform polynomials in the input
width, provided report invocation also has a uniform polynomial bound. -/
namespace BitYProbeCount
open BitYProbe BitYProbe.Entry BitProbePaidCursor
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 10000

variable {C p : ℕ} {f g : Entry C p → ℕ}

abbrev PolyAt (f : Entry C p → ℕ) := Poly (fun i => i.N.size) f

def FactPoly (f : Entry C p → ℕ) : Prop :=
  ∃ g, PolyAt g ∧ ∀ i, f i ≤ g i*i.d.factorial

theorem FactPoly.lift (h : PolyAt f) : FactPoly f :=
  ⟨f,h,fun _ => Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)⟩

theorem FactPoly.add (a : FactPoly f) (b : FactPoly g) : FactPoly (fun i => f i+g i) := by
  obtain ⟨x,hx,ax⟩ := a
  obtain ⟨y,hy,by'⟩ := b
  exact ⟨_,hx.add hy,fun i => by rw [add_mul]; exact Nat.add_le_add (ax i) (by' i)⟩

theorem FactPoly.mul (a : FactPoly f) (b : PolyAt g) : FactPoly (fun i => f i*g i) := by
  obtain ⟨x,hx,ax⟩ := a
  exact ⟨_,hx.mul b,fun i => by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (ax i)⟩

theorem FactPoly.left (a : PolyAt f) (b : FactPoly g) : FactPoly (fun i => f i*g i) := by
  simp only [mul_comm (f _) (g _)]
  exact b.mul a

theorem FactPoly.size (a : FactPoly f) : PolyAt (fun i => (f i).size) := by
  obtain ⟨x,hx,ax⟩ := a
  have d := d_poly (C:=C) (p:=p)
  apply (hx.size.add ((d.mul d.size).add (.const 1))).mono
  intro i
  apply (Nat.size_le_size (ax i)).trans
  apply (BitYArithmetic.size_mul _ _).trans
  exact Nat.add_le_add_left
    ((Nat.size_le_size (Nat.factorial_le_pow i.d)).trans (BitYArithmetic.size_pow _ _)) _

theorem cap_fact : FactPoly (fun i : Entry C p => i.a.cap) := by
  refine ⟨_,short_poly,?_⟩
  intro i
  dsimp only
  rw [i.cap]
  unfold short NativeProbePrintedBudget.proposalCap
  exact le_of_eq (by ring)

noncomputable def budget (D q : ℕ) (i : Entry C p) := D*(i.N.size+1)^q

noncomputable def allFees (B D q : ℕ) (i : Entry C p) :=
  B + billPrice i.N (i.d-2) i.A i.a.precision +
    repeatPrice i.a.count i.a.cap (packet i.A i.N i.d i.a.precision)
      (rawFee i.N (i.d-2) i.a.precision + budget D q i)
      (proposalCap i.A i.N i.F i.a.precision) + 210

theorem fee_fact (C p B D q : ℕ) : FactPoly (allFees (C:=C) (p:=p) B D q) := by
  have N := Poly.self (fun i : Entry C p => i.N.size)
  have n := (d_poly (C:=C) (p:=p)).sub (fun _ => 2)
  have z := (N.add n).add t_poly
  have calls : PolyAt (fun i : Entry C p =>
      rawFee i.N (i.d-2) i.a.precision + budget D q i) :=
    (((z.add (.const 2)).pow rawExponent).add (.const 39)).add
      ((Poly.const D).mul ((N.add (.const 1)).pow q))
  have init : PolyAt (fun i : Entry C p => B+billPrice i.N (i.d-2) i.A i.a.precision) :=
    (Poly.const B).add (((z.add addr_poly.size).add (.const 2)).pow billExponent)
  have cnt := c_poly (C:=C) (p:=p)
  have cap := cap_fact (C:=C) (p:=p)
  have fee := packet_poly (C:=C) (p:=p)
  have prop := proposal_poly (C:=C) (p:=p)
  have step := (((Poly.const 2).mul calls).add
    ((Poly.const 200).mul (((cap.size.add fee.size).add prop.size).add (.const 1)))).add
      (.const 1100)
  have retry := ((cap.mul step).add (.lift (.const 16))).add (.lift (.const 26))
  have charge := ((cap.mul ((fee.add prop).add (.const 1))).add (.lift (.const 1))).size
  have accessP := cnt.mul (((Poly.const 15).mul cnt.size).add (.const 30))
  have cost := (((((FactPoly.lift (.const 1)).add retry).add (.lift accessP)).add
    (.lift ((Poly.const 100).mul cnt.size))).add (.lift ((Poly.const 100).mul charge))).add
      (.lift (.const 1100))
  exact (((FactPoly.lift init).add (((FactPoly.left cnt cost).add (.lift (.const 20))).add
    (.lift (.const 32)))).add (.lift (.const 210)))


theorem price_poly (C p B D q : ℕ) :
    ∃ K l : ℕ, ∀ {N n : ℕ} (P : Proposal N n) (w A : ℕ) (F : FieldIncidences.Form (n+2))
      (a : ProbeNumbers), A ≤ C*(N.size+1)^p → 64 ≤ N.size → 2*(n+2) ≤ N.size →
      (∀ i,(P.form i).natAbs ≤ N) → w ≤ 2^(2*N.size) → F=P.form → a=numbers P w →
      fieldPrice N n A F a B (D*(N.size+1)^q) ≤ K*(N.size+1)^l*(n+2).factorial := by
  obtain ⟨f,⟨K,l,bound⟩,h⟩ := fee_fact C p B D q
  refine ⟨K,l,?_⟩
  intro N n P w A F a addr big dh coeff ww same cert
  subst F a
  obtain ⟨_,_,_,t,c,_⟩ := RoughReachedSetupData.numbers_exact P w
  have ht := t.le.trans (PhysicalProbePrecisionBound.precisionBound P w big dh coeff ww)
  have hc := c.le.trans (PhysicalProbeSourceLaw.singleCap P big dh coeff)
  let i : Entry C p := ⟨N,n+2,A,P.form,numbers P w,addr,by omega,width_le _ big coeff,ht,hc,rfl⟩
  have le := (h i).trans (Nat.mul_le_mul_right _ (bound i))
  simp only [i,allFees,budget,Nat.add_sub_cancel] at le
  exact le

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.price_poly
