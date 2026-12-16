module

public import PrivateIdealBasis
import all KalaiClassSurjectivity

@[expose] public section

/-! Astra 6.2. Normalize the actual reduced product basis to the
accepted pair. The class identification uses the pre-existing proper
ideal equivalence, including conductor and ramified cases. -/
namespace PrivateCanonicalProduct
open ConcretePrivateMultiplier PrivateProductHNF PrivateIdealBasis
open KalaiAcceptedIdeal
open scoped nonZeroDivisors
open private primitive_repr equivalent_integral class_eq_of_ideal from KalaiClassSurjectivity
set_option maxHeartbeats 4000000

variable {d : ℤ}

structure PairCode where
  a : ℕ
  r : ℤ
  deriving DecidableEq, Repr

def PairCode.ofAccepted (x : Accepted d) : PairCode := ⟨x.a,x.r⟩

def PairCode.reduce (d : ℤ) (I T : PairCode) : PairCode × (Zsqrtd d × Zsqrtd d) :=
  let x := entry d I.a T.a I.r T.r
  (⟨(leading x.1 x.2).toNat,middle x.1 x.2⟩,x)

theorem norm_divisibility {I : Ideal (Zsqrtd d)} {z w : Zsqrtd d}
    (basis : lattice [z,w]=I.restrictScalars ℤ) :
    index z w∣ConcretePrivateMultiplier.norm z ∧ index z w∣dot z w ∧
      index z w∣ConcretePrivateMultiplier.norm w := by
  let c : Zsqrtd d := ⟨0,1⟩
  have zm : z∈I := show z∈I.restrictScalars ℤ from basis ▸ generator (by simp)
  have wm : w∈I := show w∈I.restrictScalars ℤ from basis ▸ generator (by simp)
  have action (v u : Zsqrtd d) : index v (c*u)=dot v u := by
    simp [index,dot,c]
    ring
  have self (v : Zsqrtd d) : dot v v=ConcretePrivateMultiplier.norm v := rfl
  constructor
  · simpa only [action,self] using det_dvd basis zm (I.mul_mem_left c zm)
  · constructor
    · simpa only [action] using det_dvd basis zm (I.mul_mem_left c wm)
    · simpa only [action,self] using det_dvd basis wm (I.mul_mem_left c wm)

theorem norm_identity (z w : Zsqrtd d) :
    ConcretePrivateMultiplier.norm z*ConcretePrivateMultiplier.norm w-(dot z w)^2=
      -d*(index z w)^2 := by
  unfold ConcretePrivateMultiplier.norm dot index
  ring

abbrev frac (d : ℤ) := FractionalIdeal (Zsqrtd d)⁰ (FractionRing (Zsqrtd d))

theorem exactEndpoint [IsDomain (Zsqrtd d)] (hd : d<0) (I T : Accepted d) :
    let out := PairCode.reduce d (.ofAccepted I) (.ofAccepted T)
    let z := out.2.1
    let w := out.2.2
    ∃ J : Accepted d,
      out.1=.ofAccepted J ∧
      I.ideal*T.ideal^2=pair z w ∧
      index z w=(I.a:ℤ)*(T.a:ℤ)^2 ∧
      leading z w=(J.a:ℤ) ∧
      middle z w=J.r ∧
      J.classOf=I.classOf*T.classOf^2 := by
  let out := PairCode.reduce d (.ofAccepted I) (.ofAccepted T)
  let z := out.2.1
  let w := out.2.2
  let L := I.ideal*T.ideal^2
  let b := index z w
  let a := leading z w
  let r := middle z w
  let c := ConcretePrivateMultiplier.norm w / b
  have raw := entry_data hd I T
  change lattice [z,w]=L.restrictScalars ℤ ∧
    b=(I.a:ℤ)*(T.a:ℤ)^2 ∧
    -(ConcretePrivateMultiplier.norm z)<2*dot z w ∧ 2*dot z w≤ConcretePrivateMultiplier.norm z ∧
    ConcretePrivateMultiplier.norm z≤ConcretePrivateMultiplier.norm w ∧
    (ConcretePrivateMultiplier.norm z=ConcretePrivateMultiplier.norm w → 0≤2*dot z w) at raw
  obtain ⟨hbasis,hdet,hlo,hhi,hord,htie⟩ := raw
  have bp : 0<b := hdet.symm ▸ mul_pos (Int.natCast_pos.mpr I.positive)
    (sq_pos_of_pos (Int.natCast_pos.mpr T.positive : (0:ℤ)<T.a))
  have zN : z≠0 := by
    intro e
    simp [b,e,index] at bp
  have wN : w≠0 := by
    intro e
    simp [b,e,index] at bp
  have np := norm_pos hd zN
  have wp := norm_pos hd wN
  have divs := norm_divisibility hbasis
  have ad : a*b=ConcretePrivateMultiplier.norm z := Int.ediv_mul_cancel divs.1
  have rd : r*b=dot z w := Int.ediv_mul_cancel divs.2.1
  have cd : c*b=ConcretePrivateMultiplier.norm w := Int.ediv_mul_cancel divs.2.2
  have ap : 0<a := pos_of_mul_pos_left (ad.symm ▸ np) bp.le
  have cp : 0<c := pos_of_mul_pos_left (cd.symm ▸ wp) bp.le
  let A := a.toNat
  let C := c.toNat
  have aCast : (A:ℤ)=a := Int.toNat_of_nonneg ap.le
  have cCast : (C:ℤ)=c := Int.toNat_of_nonneg cp.le
  have low : -a<2*r := by
    apply lt_of_mul_lt_mul_right _ bp.le
    have e := hlo
    rw [←ad,←rd] at e
    nlinarith only [e]
  have high : 2*r≤a := by
    apply le_of_mul_le_mul_right _ bp
    have e := hhi
    rw [←ad,←rd] at e
    nlinarith only [e]
  have ordered : a≤c := by
    apply le_of_mul_le_mul_right _ bp
    rwa [ad,cd]
  have tie : a=c → 0≤r := by
    intro e
    have eq : ConcretePrivateMultiplier.norm z=ConcretePrivateMultiplier.norm w := by
      rw [←ad,←cd,e]
    have pos := htie eq
    rw [←rd] at pos
    have mp : 0≤r*b := by omega
    exact nonneg_of_mul_nonneg_left mp bp
  have discEq : a*c=r^2-d := by
    have id := norm_identity z w
    rw [←ad,←cd,←rd] at id
    have fac : (a*c-(r^2-d))*b^2=0 := by
      change (a*c-(r^2-d))*b^2=0
      rw [show (a*c-(r^2-d))*b^2=(a*b)*(c*b)-(r*b)^2+d*b^2 by ring]
      linarith only [id]
    exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (pow_ne_zero _ bp.ne'))
  have scaling := ConcretePrivateMultiplier.exact z w divs.1 divs.2.1
  have idL : L=pair z w := asIdeal hbasis
  have reduced : Ideal.span {star z}*L=
      Ideal.span {(b:Zsqrtd d)}*QuadraticIdeals.repr d A r := by
    rw [idL,scaling]
    change Ideal.span {(b:Zsqrtd d)}*pair (a:Zsqrtd d) (QuadraticIdeals.shift d r)=
      Ideal.span {(b:Zsqrtd d)}*pair (A:Zsqrtd d) (QuadraticIdeals.shift d r)
    have ea : (A:Zsqrtd d)=(a:Zsqrtd d) := by exact_mod_cast aCast
    rw [ea]
  let M : (frac d)ˣ := I.unitIdeal*T.unitIdeal^2
  have mL : (M:frac d)=↑L := by
    simp only [M,L,pow_two,Units.val_mul,I.integral_eq,T.integral_eq,FractionalIdeal.coeIdeal_mul]
  have starN : star z≠0 := by
    intro h
    apply zN
    simpa using congrArg star h
  have bN : (b:Zsqrtd d)≠0 := Int.cast_ne_zero.mpr bp.ne'
  obtain ⟨U,hU,hClass⟩ := equivalent_integral M mL starN bN reduced
  have discAC : (A:ℤ)*(C:ℤ)=r^2-d := by rw [aCast,cCast,discEq]
  have prim0 := primitive_repr U hU discAC
  have prim : Nat.gcd (Nat.gcd A (2*r).natAbs) c.natAbs=1 := by
    rwa [cCast] at prim0
  let J : Accepted d :=
    ⟨A,r,c,Int.natCast_pos.mp (aCast.symm ▸ ap),by rwa [aCast],by rwa [aCast],
      by rwa [aCast],by rwa [aCast],by rwa [aCast],prim⟩
  refine ⟨J,rfl,idL,hdet,aCast.symm,rfl,?_⟩
  calc
    J.classOf = ClassGroup.mk _ U := class_eq_of_ideal J U hU
    _ = ClassGroup.mk _ M := hClass
    _ = I.classOf*T.classOf^2 := by simp [M,Accepted.classOf]

end PrivateCanonicalProduct

set_option linter.hashCommand false in
#print axioms PrivateCanonicalProduct.exactEndpoint
