module

public import AuxiliaryActualBudget

@[expose] public section

/-! Astra 6.2. The original rational field is averaged before any deletion;
nonunit prospective slopes cannot contain physical tagged points. -/
noncomputable section
namespace AuxiliaryOriginalMoment
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedPoints
open AuxiliaryTaggedEnergy AuxiliaryFieldGeometry AuxiliaryActualBudget
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500

def avg (q M : ℕ) [NeZero q] (g : ℕ→(ℕ×ZMod q)→ℝ) :=
  (∑Q∈fieldPrimes M,∑t∈labels q M Q,g Q t)/(envSize M*(q:ℝ))

theorem avgMono {q M : ℕ} [NeZero q] {f g : ℕ→(ℕ×ZMod q)→ℝ}
    (b : ∀Q∈fieldPrimes M,∀t∈labels q M Q,f Q t≤g Q t) : avg q M f≤avg q M g := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun Q hQ=>sum_le_sum (b Q hQ)))
    (mul_nonneg (by unfold envSize;positivity) (Nat.cast_nonneg _))

theorem avgAdd (q M : ℕ) [NeZero q] (f g : ℕ→(ℕ×ZMod q)→ℝ) :
    avg q M (fun Q t=>f Q t+g Q t)=avg q M f+avg q M g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avgScale (q M : ℕ) [NeZero q] (c : ℝ) (f : ℕ→(ℕ×ZMod q)→ℝ) :
    avg q M (fun Q t=>c*f Q t)=c*avg q M f := by
  simp only [avg,←mul_sum];ring

theorem avgConst {q M : ℕ} [NeZero q] {c : ℝ} (c0 : 0≤c) (env : 0<envSize M) :
    avg q M (fun _ _=>c)≤c := by
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  apply (div_le_iff₀ (mul_pos env q0)).mpr
  have per (Q : ℕ) : (∑_t∈labels q M Q,c)≤(offsets M).card*(q:ℝ)*c := by
    have sub : labels q M Q⊆((offsets M) ×ˢ (univ : Finset (ZMod q))) := filter_subset _ _
    have b := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>c0)
    simpa only [labels,sum_const,card_product,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul] using b
  have h := sum_le_sum (s:=fieldPrimes M) (fun Q _=>per Q)
  simp only [sum_const,nsmul_eq_mul] at h
  simp only [sum_const,nsmul_eq_mul]
  apply h.trans_eq
  unfold envSize
  ring

def count (q p y M V Q : ℕ) (t : ℕ×ZMod q) : ℝ := (points q p y M V Q t.1 t.2).card

theorem supported {q p y M V Q : ℕ} [NeZero q] (pc : p.Coprime q) {t : ℕ×ZMod q}
    (hr : t.1∈offsets M) (empty : t∉labels q M Q) : count q p y M V Q t=0 := by
  suffices s : points q p y M V Q t.1 t.2=∅ by simp [count,s]
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨_,k,eqn,slope⟩ := mem_filter.mp hv
  let n := PhysicalRationalHistogram.numerator Q t.1 p v
  have eq' : Q*v.1+p*n=t.1*v.2 := eqn
  have eqz := congrArg (fun j : ℕ=>(j:ZMod q)) eq'
  simp only [Nat.cast_add,Nat.cast_mul] at eqz
  have eqb : ((t.1:ZMod q)-(Q:ZMod q)*t.2)*(v.2:ZMod q)=(p:ZMod q)*(n:ZMod q) := by
    rw [sub_mul,mul_assoc,←slope,←eqz];ring
  have nunit : IsUnit (n:ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp k).2.2
  have both := ((ZMod.isUnit_iff_coprime p q).mpr pc).mul nunit
  rw [←eqb] at both
  exact empty (mem_filter.mpr ⟨mem_product.mpr ⟨hr,mem_univ _⟩,isUnit_of_mul_isUnit_left both⟩)

theorem fullMoment {q p y M V : ℕ} [NeZero q] (pc : p.Coprime q) :
    originalMean M (fun Q r=>∑s : ZMod q,(count q p y M V Q (r,s))^2)/(q:ℝ)=
      avg q M (fun Q t=>(count q p y M V Q t)^2) := by
  simp only [originalMean,avg,div_div]
  congr 1
  apply sum_congr rfl; intro Q _
  rw [labels,sum_filter,sum_product]
  apply sum_congr rfl; intro r hr
  apply sum_congr rfl; intro s _
  split
  · rfl
  · rename_i h
    have no : (r,s)∉labels q M Q := fun mem=>h (mem_filter.mp mem).2
    rw [supported (q:=q) (p:=p) (M:=M) (V:=V) (y:=y) (Q:=Q) (t:=(r,s)) pc hr no];norm_num

theorem principal {q M Q : ℕ} [NeZero q] (qkind : q=1 ∨ q.Prime) (M32 : 32≤M) (hQ : Q∈fieldPrimes M)
    (S T : Finset ℕ) :
    let m := (S.card:ℝ)*T.card/((q:ℝ)*M)
    m≤OriginalSmoothRationalGrid.reference Q q S T ∧ OriginalSmoothRationalGrid.reference Q q S T≤4*m := by
  intro m
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have q0 : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have Q0 : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
  have loQ : M≤2*Q.totient := by rw [Nat.totient_prime (fieldPrimeData hQ).1]; have l := (fieldPrimeData hQ).2.1;omega
  have loq : q≤2*q.totient := by
    rcases qkind with rfl|pr
    · decide
    · rw [Nat.totient_prime pr];have a := pr.two_le;omega
  have hi : (q.totient:ℝ)*Q.totient≤(q:ℝ)*M := by exact_mod_cast Nat.mul_le_mul (Nat.totient_le q) ((Nat.totient_le Q).trans (fieldPrimeData hQ).2.2)
  have lo : (q:ℝ)*M≤4*((q.totient:ℝ)*Q.totient) := by
    have l : (q:ℝ)*M≤(2*(q.totient:ℝ))*(2*(Q.totient:ℝ)) := by exact_mod_cast Nat.mul_le_mul loq loQ
    exact l.trans_eq (by ring)
  have nz := mul_nonneg (Nat.cast_nonneg S.card : (0:ℝ)≤S.card) (Nat.cast_nonneg T.card)
  unfold OriginalSmoothRationalGrid.reference
  rw [div_div]
  refine ⟨div_le_div_of_nonneg_left nz (mul_pos q0 Q0) hi,?_⟩
  change _≤4*((S.card:ℝ)*T.card/((q:ℝ)*M))
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos q0 Q0) (mul_pos qp mp)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left lo nz]

end AuxiliaryOriginalMoment
#print axioms AuxiliaryOriginalMoment.fullMoment
#print axioms AuxiliaryOriginalMoment.principal
