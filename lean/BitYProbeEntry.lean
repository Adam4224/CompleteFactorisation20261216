module

public import BitYProbePacket
public import PhysicalProbeSourceLaw
public import PhysicalProbePrecisionBound

@[expose] public section

/-! The sole superpolynomial factor of the field quote is the factorial
in the printed retry limit. The other factors have one polynomial bound
across all admissible entries of any field family. -/
namespace BitYProbe
open BitProbePaidCursor
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

structure Entry (C p : ℕ) where
  N : ℕ
  d : ℕ
  A : ℕ
  F : FieldIncidences.Form d
  a : ProbeNumbers
  address : A ≤ C*(N.size+1)^p
  degree : d ≤ N.size
  width : BitProbeDensePaid.width F ≤ N.size
  prec : a.precision ≤ N.size^7
  count : a.count ≤ N.size^8
  cap : a.cap = NativeProbePrintedBudget.proposalCap N.size d a.precision a.count

namespace Entry
variable {C p : ℕ}

def short (i : Entry C p) :=
  i.N.size^2*i.d*i.a.precision^8*(1+ProbeClassAllowance.bits (64*i.a.count))

def fee (i : Entry C p) :=
  packet i.A i.N i.d i.a.precision + proposalCap i.A i.N i.F i.a.precision + 1

def coarse (i : Entry C p) := i.a.count*(i.short*i.fee + 1 + 1) + 1

section
set_option maxHeartbeats 180000

theorem addr_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>i.A) := ⟨C,p,fun i=>i.address⟩
theorem d_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>i.d) := (Poly.self (fun i : Entry C p=>i.N.size)).mono fun i=>i.degree
theorem w_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>BitProbeDensePaid.width i.F) := (Poly.self (fun i : Entry C p=>i.N.size)).mono fun i=>i.width
theorem t_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>i.a.precision) := ((Poly.self (fun i : Entry C p=>i.N.size)).pow 7).mono fun i=>i.prec
theorem c_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>i.a.count) := ((Poly.self (fun i : Entry C p=>i.N.size)).pow 8).mono fun i=>i.count

theorem short_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>short i) := by
  simp only [short,ProbeClassAllowance.bits]
  exact ((((Poly.self (fun i : Entry C p=>i.N.size)).pow 2).mul d_poly).mul (t_poly.pow 8)).mul
    ((Poly.const 1).add (((Poly.const 64).mul c_poly).log.add (Poly.const 1)))

theorem packet_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>packet i.A i.N i.d i.a.precision) :=
  by
    simp only [packet,NativeProbeLiteralField.cycles]
    have h := t_poly.bitCap d_poly ((Poly.self (fun i : Entry C p=>i.N.size)).pow 2)
    exact ((Poly.const 128).mul (h.add (Poly.const 1))).mul
      (((((addr_poly.add h.size).add d_poly).add (t_poly.pow 8)).add (Poly.const 2)).pow 2)

theorem proposal_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>proposalCap i.A i.N i.F i.a.precision) := by
  simp only [proposalCap,NativeProbeLiteralField.cycles]
  exact addr_poly.trial d_poly w_poly t_poly ((Poly.self (fun i : Entry C p=>i.N.size)).pow 2)

theorem fee_poly : Poly (fun i : Entry C p=>i.N.size) (fun i=>fee i) := by
  simp only [fee]
  exact (packet_poly.add proposal_poly).add (Poly.const 1)

theorem coarse_poly (C p : ℕ) : Poly (fun i : Entry C p=>i.N.size) (fun i=>coarse i) := by
  simp only [coarse]
  exact (c_poly.mul (((short_poly.mul fee_poly).add (Poly.const 1)).add (Poly.const 1))).add (Poly.const 1)
end

theorem field_le (i : Entry C p) :
    fieldCap i.A i.N i.F i.a ≤ i.coarse*i.d.factorial := by
  have h : i.a.cap = i.short*i.d.factorial := by
    rw [i.cap]
    unfold short NativeProbePrintedBudget.proposalCap
    ring
  change i.a.count*(i.a.cap*i.fee+1+1)+1 ≤ _
  rw [h]
  calc
    _ = i.a.count*((i.short*i.fee)*i.d.factorial+1+1)+1 := by ring
    _ ≤ i.a.count*((i.short*i.fee)*i.d.factorial+i.d.factorial+i.d.factorial)+i.d.factorial := by
      gcongr <;> exact Nat.factorial_pos _
    _ = _ := by unfold coarse; ring
end Entry

private theorem fold_max (l : List ℕ) (m b : ℕ) (h : ∀ i ∈ l,i ≤ b) (hm : m ≤ b) :
    l.foldl max m ≤ b := by
  induction l generalizing m with
  | nil => exact hm
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    exact ih _ h.2 (max_le hm h.1)

theorem width_le {N d : ℕ} (F : FieldIncidences.Form d) (big : 64≤N.size)
    (coeff : ∀ i,(F i).natAbs ≤ N) : BitProbeDensePaid.width F ≤ N.size := by
  refine fold_max _ _ _ ?_ (by omega)
  intro x mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact Nat.size_le_size (coeff i)

theorem field_poly (C p : ℕ) :
    ∃ K q : ℕ, ∀ {N n : ℕ} (P : Proposal N n) (w A : ℕ) (F : FieldIncidences.Form (n+2))
      (a : ProbeNumbers), A ≤ C*(N.size+1)^p → 64 ≤ N.size → 2*(n+2) ≤ N.size →
      (∀ i,(P.form i).natAbs ≤ N) → w ≤ 2^(2*N.size) → F=P.form → a=numbers P w →
      fieldCap A N F a ≤ K*(N.size+1)^q*(n+2).factorial := by
  obtain ⟨K,q,bound⟩ := Entry.coarse_poly C p
  refine ⟨K,q,?_⟩
  intro N n P w A F a addr big dh coeff ww same cert
  subst F a
  obtain ⟨_,_,_,t,c,_⟩ := RoughReachedSetupData.numbers_exact P w
  have ht := t.le.trans (PhysicalProbePrecisionBound.precisionBound P w big dh coeff ww)
  have hc := c.le.trans (PhysicalProbeSourceLaw.singleCap P big dh coeff)
  let i : Entry C p := ⟨N,n+2,A,P.form,numbers P w,addr,by omega,width_le _ big coeff,ht,hc,rfl⟩
  exact i.field_le.trans (Nat.mul_le_mul_right _ (bound i))

end BitYProbe
set_option linter.hashCommand false in
#print axioms BitYProbe.field_poly
