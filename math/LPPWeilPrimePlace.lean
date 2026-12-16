module

public import LPPWeilPairPlaces
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-! Astra 6.2. Every choice of one root from each conjugate pair of the
actual ordinary Weil quartic is the reduction pattern of a prime over p. -/
noncomputable section
namespace LPPWeilPrimePlace
open Polynomial LPPWeilBox LPPWeilFieldModel LPPWeilRootPairing LPPWeilPairPlaces
open scoped Polynomial
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

abbrev Integers (p : ℕ) (a b : ℤ) := integralClosure ℤ (Splitting p a b)

def integerRoot {p : ℕ} {a b : ℤ} (x : Roots p a b) : Integers p a b := by
  refine ⟨(x:Splitting p a b),?_⟩
  refine ⟨weilPolynomial p a b,(LPPWeilSupply.monicQuartic p a b).1,?_⟩
  have h := (mem_rootSet.mp x.property).2
  rw [aeval_def,eval₂_map] at h
  have castEq : (algebraMap ℚ (Splitting p a b)).comp (Int.castRingHom ℚ)=
      algebraMap ℤ (Splitting p a b) := Subsingleton.elim _ _
  rw [castEq] at h
  exact h

theorem integerProduct {p : ℕ} {a b : ℤ} (p0 : p≠0) (x : Roots p a b) :
    integerRoot x*integerRoot (partner p0 x)=(p:Integers p a b) := by
  apply Subtype.ext
  change (x:Splitting p a b)*(partner p0 x:Splitting p a b)=(p:Splitting p a b)
  rw [partnerValue,mul_comm,div_mul_cancel₀ _ (rootNonzero p0 x)]

theorem integerTrace {p : ℕ} {a b : ℤ} (p0 : p≠0) (x : Roots p a b) :
    let t := integerRoot x+integerRoot (partner p0 x)
    t*((a:Integers p a b)-t)=(b:Integers p a b) := by
  dsimp only
  apply Subtype.ext
  let E := Splitting p a b
  let t : E := (x:E)+(partner p0 x:E)
  change t*((a:E)-t)=(b:E)
  have tr : t^2-(a:E)*t+(b:E)=0 := by
    dsimp only [t]
    rw [partnerValue]
    exact rootTraceEq p0 x
  linear_combination -tr

def rationalPrime (p : ℕ) : Ideal ℤ := Ideal.span {(p:ℤ)}

theorem existsPlace {p : ℕ} (prime : p.Prime) (a b : ℤ) :
    ∃P : Ideal (Integers p a b),
      P.IsPrime ∧ P.comap (algebraMap ℤ (Integers p a b))=rationalPrime p := by
  letI : (rationalPrime p).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr prime.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp prime)
  have ker : RingHom.ker (algebraMap ℤ (Integers p a b))≤rationalPrime p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective
      (algebraMap ℤ (Integers p a b)) from Int.cast_injective)]
    exact bot_le
  exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (rationalPrime p) ker

theorem residuePair {p : ℕ} {a b : ℤ} (p0 : p≠0) (ord : ¬(p:ℤ)∣b)
    (P : Ideal (Integers p a b)) (prime : P.IsPrime)
    (contract : P.comap (algebraMap ℤ (Integers p a b))=rationalPrime p)
    (x : Roots p a b) :
    (integerRoot x∈P ∧ integerRoot (partner p0 x)∉P) ∨
    (integerRoot x∉P ∧ integerRoot (partner p0 x)∈P) := by
  have pMem : (p:Integers p a b)∈P := by
    change (p:ℤ)∈P.comap (algebraMap ℤ (Integers p a b))
    rw [contract]
    exact Ideal.mem_span_singleton_self _
  have bNot : (b:Integers p a b)∉P := by
    change (b:ℤ)∉P.comap (algebraMap ℤ (Integers p a b))
    rw [contract]
    exact fun h=>ord (Ideal.mem_span_singleton.mp h)
  have someM : integerRoot x∈P ∨ integerRoot (partner p0 x)∈P := by
    apply prime.mem_or_mem
    rw [integerProduct]
    exact pMem
  have noBoth : ¬(integerRoot x∈P ∧ integerRoot (partner p0 x)∈P) := by
    rintro ⟨hx,hy⟩
    apply bNot
    rw [←integerTrace p0 x,mul_comm]
    exact P.mul_mem_left _ (P.add_mem hx hy)
  exact someM.elim (fun x=>Or.inl ⟨x,fun y=>noBoth ⟨x,y⟩⟩)
    (fun y=>Or.inr ⟨fun x=>noBoth ⟨x,y⟩,y⟩)

def integerGalois {p : ℕ} {a b : ℤ} (g : (Quartic p a b).Gal) :
    Integers p a b→+*Integers p a b where
  toFun x := ⟨g x.1,x.2.map (g.toAlgHom.restrictScalars ℤ)⟩
  map_one' := Subtype.ext (map_one g.toAlgHom)
  map_mul' x y := Subtype.ext (map_mul g.toAlgHom x.1 y.1)
  map_zero' := Subtype.ext (map_zero g.toAlgHom)
  map_add' x y := Subtype.ext (map_add g.toAlgHom x.1 y.1)

theorem actionIntegerRoot {p : ℕ} {a b : ℤ} (g : (Quartic p a b).Gal) (x : Roots p a b) :
    integerGalois g (integerRoot x)=integerRoot (galoisRoot g x) := rfl

theorem prescribedPlace {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (r2 : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (prime : p.Prime) (ord : ¬(p:ℤ)∣b) (x y : Roots p a b)
    (yx : y≠x) (ym : y≠partner prime.ne_zero x) :
    ∃P : Ideal (Integers p a b), P.IsPrime ∧
      P.comap (algebraMap ℤ (Integers p a b))=rationalPrime p ∧
      integerRoot x∈P ∧ integerRoot y∈P ∧
      integerRoot (partner prime.ne_zero x)∉P ∧
      integerRoot (partner prime.ne_zero y)∉P := by
  let p0 := prime.ne_zero
  let m := partner (p:=p) (a:=a) (b:=b) p0
  have inv : Function.Involutive m := partnerInvolutive p0
  obtain ⟨P,pp,liesOver⟩ := existsPlace prime a b
  have selected (z : Roots p a b) :
      ∃w : Roots p a b,(w=z ∨ w=m z) ∧ integerRoot w∈P := by
    rcases residuePair p0 ord P pp liesOver z with h|h
    · exact ⟨z,Or.inl rfl,h.1⟩
    · exact ⟨m z,Or.inr rfl,h.2⟩
  obtain ⟨u,hu,up⟩ := selected x
  obtain ⟨v,hv,vp⟩ := selected y
  have myx : m y≠x := fun e=>ym ((inv y).symm.trans (congrArg m e))
  have mymx : m y≠m x := fun e=>yx (inv.injective e)
  have vu : v≠u := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact yx
    · exact myx
    · exact ym
    · exact mymx
  have vm : v≠m u := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact ym
    · exact mymx
    · rw [inv x]; exact yx
    · rw [inv x]; exact myx
  obtain ⟨g,gh⟩ := pairAction large box r1 r2 p0 x y u v yx ym vu vm
  let P' := P.comap (integerGalois g)
  have pp' : P'.IsPrime := pp.comap _
  have over' : P'.comap (algebraMap ℤ (Integers p a b))=rationalPrime p := by
    rw [Ideal.comap_comap,show (integerGalois g).comp (algebraMap ℤ (Integers p a b))=
      algebraMap ℤ (Integers p a b) from Subsingleton.elim _ _,liesOver]
  have lands (z : Roots p a b) : integerRoot z∈P' ↔ integerRoot (galoisRoot g z)∈P := by
    change integerGalois g (integerRoot z)∈P ↔ _
    rw [actionIntegerRoot]
  have ht : integerRoot x∈P' ∧ integerRoot y∈P' := by
    rw [lands,lands]
    rcases gh with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨a.symm ▸ up,b.symm ▸ vp⟩
    · exact ⟨a.symm ▸ vp,b.symm ▸ up⟩
  have excluded (z : Roots p a b) (hz : integerRoot z∈P') : integerRoot (m z)∉P' := by
    rcases residuePair p0 ord P' pp' over' z with e|e
    · exact e.2
    · exact False.elim (e.1 hz)
  exact ⟨P',pp',over',ht.1,ht.2,excluded x ht.1,excluded y ht.2⟩

end LPPWeilPrimePlace
#print axioms LPPWeilPrimePlace.residuePair
#print axioms LPPWeilPrimePlace.prescribedPlace
