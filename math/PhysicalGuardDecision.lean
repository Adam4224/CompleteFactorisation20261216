module

public import PhysicalGuardArithmetic
public import PhysicalGuardUnion

@[expose] public section

/-! Astra 6.2. For a completed polynomial proposal with a unit rational
denominator, the union of the two indicated residue tests over the
prime divisors of the input is exactly the failure to return a field.
This includes proposals that first expose a proper divisor. -/
noncomputable section
namespace PhysicalGuardDecision
open Finset Polynomial PhysicalFieldSetup PhysicalGuardArithmetic PhysicalGuardUnion
open FieldIncidences (Form evaluation)
open GuardedPublicDependency (guardUnit guardUnit_ok gcd_eq_one_iff)
open MainInternalChildLoop (Outcome)
open VectorCoefficientLaw (listed)
open PhysicalPublicPolynomial (polynomial)
open PublicAnchorGuards (point)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
abbrev Divisor (N : ℕ) := {l : ℕ // l∈N.primeFactors}
variable {N : ℕ} [NeZero N]
instance prime (l : Divisor N) : Fact l.val.Prime := ⟨Nat.prime_of_mem_primeFactors l.property⟩
theorem inN (l : Divisor N) : l.val∣N := Nat.dvd_of_mem_primeFactors l.property

def reduce (l : Divisor N) : ZMod N →+* ZMod l.val := ZMod.castHom (inN l) (ZMod l.val)

theorem unit (z : ZMod N) : IsUnit z ↔ ∀l : Divisor N,reduce l z≠0 := by
  constructor
  · intro h l;exact (h.map (reduce l)).ne_zero
  · intro h;rw [←gcd_eq_one_iff];by_contra ng
    obtain ⟨p,hp,pd⟩:=Nat.exists_prime_and_dvd ng
    have pn := pd.trans (Nat.gcd_dvd_right z.val N)
    let l : Divisor N := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pn,NeZero.ne N⟩⟩
    apply h l
    rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
    exact pd.trans (Nat.gcd_dvd_left z.val N)

private theorem primitive {n : ℕ} (G : Form (n+2)) (Q r : ℕ)
    (anchor : evaluation G (r,Q)=(N:ℤ)) (hu : IsUnit (G (Fin.last (n+2)):ZMod N)) : PhysicalFieldSetup.content G=1 := by
  by_contra absent
  obtain ⟨p,hp,pc⟩:=Nat.exists_prime_and_dvd absent
  let l : Divisor N := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pc.trans (contentInput G anchor),NeZero.ne N⟩⟩
  apply (unit _).mp hu l
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using pc.trans (contentEntry G (Fin.last (n+2))))

theorem returned_iff {n : ℕ} (Q r : ℕ) (f : Form (n+2)) (x : Fin (n+2)→ℤ)
    (qU : IsUnit (Q:ZMod N)) (anchor : evaluation (built Q r f x) (r,Q)=(N:ℤ)) :
    run (N:=N) Q r f (listed x)=.row (built Q r f x) ↔
    IsUnit (built Q r f x (Fin.last (n+2)):ZMod N) ∧
    IsUnit (aeval (point N r Q) (derivative (polynomial (built Q r f x)))) := by
  constructor
  · intro h
    have k:=PhysicalFieldSetup.returned Q r f (listed x) _ h
    exact ⟨k.leadUnit,k.derivativeUnit⟩
  · rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := guardUnit_ok qU
    obtain ⟨v,hv⟩ := guardUnit_ok a
    obtain ⟨s,hs⟩ := guardUnit_ok b
    have prim:=primitive (built Q r f x) Q r anchor a
    have full : none∉listed x := by simp [listed,List.mem_ofFn]
    change guardUnit (MainParentChildIncidences.tapeForm Q r f (listed x) (Fin.last (n+2)):ZMod N)=_ at hv
    unfold built at prim hs ⊢
    simp [run,hu,full,prim,hv,hs]

def tests {n : ℕ} (Q r : ℕ) (f : Form (n+2)) : Tests (Divisor N × Bool) (n+1) where
  prime i:=i.1.val
  pos i:=(prime i.1).out.pos
  coordinate i:=if i.2 then Equiv.swap 0 (Fin.last (n+1)) else Equiv.refl _
  cut i:=if i.2 then fun _=> -(f (Fin.last (n+2)):ZMod i.1.val)/(2*(Q:ZMod i.1.val))
    else dcut ((reduce i.1) (aeval (point N r Q) (derivative (polynomial f))))
      ((reduce i.1) (point N r Q)) (2*(Q:ZMod i.1.val))

theorem exact_event {n : ℕ} (Q r : ℕ) (f : Form (n+2)) (x : Fin (n+2)→ℤ)
    (qU : IsUnit (Q:ZMod N)) (two : IsUnit (2:ZMod N))
    (anchor : evaluation (built Q r f x) (r,Q)=(N:ℤ)) :
    any (tests (N:=N) Q r f) x=1 ↔ run (N:=N) Q r f (listed x)≠.row (built Q r f x) := by
  rw [ne_eq,returned_iff _ _ _ _ qU anchor]
  simp only [unit,not_and_or,not_forall,not_not]
  let T:=tests (N:=N) Q r f
  have nz (l : Divisor N) : 2*(Q:ZMod l.val)≠0 := by
    have k:=((two.mul qU).map (reduce l)).ne_zero
    simpa only [map_mul,map_ofNat,map_natCast] using k
  have first (l : Divisor N) : term T (l,true) x=1 ↔ reduce l (built Q r f x (Fin.last (n+2)):ZMod N)=0 := by
    refine Iff.trans ?_ (lead_cut (inN l) Q r f x (nz l)).symm
    simp [term,T,tests,PhysicalGuardConditional.fails,PhysicalGuardCoordinate.act]
    exact Iff.rfl
  have second (l : Divisor N) : term T (l,false) x=1 ↔ reduce l (aeval (point N r Q) (derivative (polynomial (built Q r f x))))=0 := by
    refine Iff.trans ?_ (derivative_cut (inN l) Q r f x qU (nz l)).symm
    simp [term,T,tests,PhysicalGuardConditional.fails,PhysicalGuardCoordinate.act,reduce]
    exact Iff.rfl
  change (if ∃i,term T i x=1 then (1:ℝ) else 0)=1 ↔ _
  simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · rintro ⟨⟨l,b⟩,hit⟩
    cases b
    · exact Or.inr ⟨l,(second l).mp hit⟩
    · exact Or.inl ⟨l,(first l).mp hit⟩
  · rintro (⟨l,h⟩|⟨l,h⟩)
    · exact ⟨(l,true),(first l).mpr h⟩
    · exact ⟨(l,false),(second l).mpr h⟩
end PhysicalGuardDecision
