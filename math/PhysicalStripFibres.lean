module

public import SignedEuclideanFloorSum
public import FifthChildRationalPopulation
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Astra 6.2. The actual raw rank domain at a fixed denominator is
precisely the printed signed interval in the congruence coordinate.
The count has no dependence on primality or later numerical gates. -/

namespace PhysicalStripFibres

open Finset FifthIncoming
open FifthChildRationalPopulation (rawBox)
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 24500

def low (M V : ℕ) := (M*V+15)/16
def high (M V : ℕ) := M*V/8

def edge (Q r s b : ℕ) : ℤ := ((r:ℤ)-(Q:ℤ)*(s:ℤ))*(b:ℤ)
def left (q M V Q r s b : ℕ) : ℤ := (edge Q r s b-(high M V:ℤ)-1)/((Q:ℤ)*q)+1
def right (q M V Q r s b : ℕ) : ℤ := (edge Q r s b-(low M V:ℤ))/((Q:ℤ)*q)
def coord (q s b : ℕ) (z : ℤ) : ℤ := (s:ℤ)*(b:ℤ)+(q:ℤ)*z

theorem interval {q M V Q r s b : ℕ} (qp : 0<q) (Qp : 0<Q) (z : ℤ) :
    z∈Icc (left q M V Q r s b) (right q M V Q r s b) ↔
      (low M V:ℤ)≤(r:ℤ)*b-(Q:ℤ)*coord q s b z ∧
        (r:ℤ)*b-(Q:ℤ)*coord q s b z≤(high M V:ℤ) := by
  have d : 0<(Q:ℤ)*q := mul_pos (by exact_mod_cast Qp) (by exact_mod_cast qp)
  simp only [mem_Icc,left,right]
  rw [show (edge Q r s b-(high M V:ℤ)-1)/((Q:ℤ)*q)+1≤z ↔
    (edge Q r s b-(high M V:ℤ)-1)/((Q:ℤ)*q)<z by omega]
  rw [Int.ediv_lt_iff_lt_mul d,Int.le_ediv_iff_mul_le d]
  have eq : (r:ℤ)*b-(Q:ℤ)*coord q s b z=edge Q r s b-z*((Q:ℤ)*q) := by unfold edge coord;ring
  rw [eq]
  omega

private theorem naturalStrip {M V Q r a b : ℕ} (mv : 0<M*V) :
    Q*a<r*b ∧ M*V≤16*(r*b-Q*a) ∧ 8*(r*b-Q*a)≤M*V ↔
    (low M V:ℤ)≤(r:ℤ)*b-(Q:ℤ)*a ∧ (r:ℤ)*b-(Q:ℤ)*a≤(high M V:ℤ) := by
  constructor
  · rintro ⟨pos,l,u⟩
    have lo' : low M V≤r*b-Q*a := by unfold low;omega
    have hi' : r*b-Q*a≤high M V := by unfold high;omega
    rw [←Int.natCast_mul,←Int.natCast_mul,←Int.ofNat_sub pos.le]
    exact ⟨by exact_mod_cast lo',by exact_mod_cast hi'⟩
  · rintro ⟨l,u⟩
    have lp : 0<low M V := by unfold low;omega
    have positive : 0<(r:ℤ)*b-(Q:ℤ)*a := (by exact_mod_cast lp : (0:ℤ)<(low M V:ℤ)).trans_le l
    have pos : Q*a<r*b := by exact_mod_cast sub_pos.mp positive
    have eq : ((r*b-Q*a:ℕ):ℤ)=(r:ℤ)*b-(Q:ℤ)*a := by
      rw [Int.ofNat_sub pos.le,Nat.cast_mul,Nat.cast_mul]
    rw [←eq] at l u
    have l' : low M V≤r*b-Q*a := by exact_mod_cast l
    have u' : r*b-Q*a≤high M V := by exact_mod_cast u
    unfold low at l'
    unfold high at u'
    exact ⟨pos,by omega,by omega⟩

noncomputable def fibre (q M V Q r : ℕ) (s : ZMod q) (b : ℕ) :=
  (rawBox q M V Q r s).filter (fun v=>v.2=b)

private theorem remainderForm {q a b : ℕ} (qp : 0<q) (s : ZMod q) :
    (a:ZMod q)=s*(b:ZMod q) ↔ ∃z : ℤ,(a:ℤ)=coord q s.val b z := by
  letI : NeZero q := ⟨qp.ne'⟩
  let w : ℤ := (a:ℤ)-(s.val:ℤ)*(b:ℤ)
  have cast : (Int.cast w : ZMod q)=(a:ZMod q)-s*(b:ZMod q) := by
    simp only [w,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  constructor
  · intro eq
    have zero : (Int.cast w : ZMod q)=0 := by rw [cast,eq,sub_self]
    obtain ⟨z,h⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w q).mp zero
    exact ⟨z,by unfold coord; dsimp only [w] at h; linarith only [h]⟩
  · rintro ⟨z,eq⟩
    have dv : (q:ℤ)∣w := ⟨z,by unfold coord at eq; dsimp only [w]; linarith only [eq]⟩
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd w q).mpr dv
    rw [cast] at zero
    exact sub_eq_zero.mp zero

private theorem inBounds {q M V Q r b : ℕ} (s : ZMod q) (Qp : 0<Q)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (hb : b∈Ioc (V/2) (3*V/4))
    (z : ℤ) (a : (low M V:ℤ)≤(r:ℤ)*b-(Q:ℤ)*coord q s.val b z)
    (upper : (r:ℤ)*b-(Q:ℤ)*coord q s.val b z≤(high M V:ℤ)) :
    0≤coord q s.val b z ∧ coord q s.val b z<(V:ℤ) := by
  obtain ⟨bot,top⟩ := mem_Ioc.mp hb
  obtain ⟨rlo,rhi⟩ := mem_Ioc.mp hr
  have rp : 0<r := (Nat.zero_le _).trans_lt rlo
  have bp : 0<b := (Nat.zero_le _).trans_lt bot
  have rz : r<Q := rhi.trans_lt (fieldPrimeData hq).2.1
  have Bv : b<V := by omega
  have mv : M*V≤4*(r*b) := by
    calc
      _ ≤ (2*r)*(2*b) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have u : high M V<r*b := by
    unfold high
    have prod : 0<r*b := Nat.mul_pos rp bp
    omega
  have nonneg : 0≤(Q:ℤ)*coord q s.val b z := by
    have uz : (high M V:ℤ)<(r:ℤ)*b := by exact_mod_cast u
    linarith only [upper,uz]
  have cq : 0<(Q:ℤ) := by exact_mod_cast Qp
  have ca : 0≤coord q s.val b z :=
    nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using nonneg) cq
  have smaller : (Q:ℤ)*coord q s.val b z<(Q:ℤ)*V := by
    have bl : (r:ℤ)*b<(Q:ℤ)*b := mul_lt_mul_of_pos_right (by exact_mod_cast rz) (by exact_mod_cast bp)
    have bv : (Q:ℤ)*b≤(Q:ℤ)*V := mul_le_mul_of_nonneg_left (by exact_mod_cast Bv.le) cq.le
    linarith only [a,bl,bv,show (0:ℤ)≤(low M V:ℤ) from Int.natCast_nonneg _]
  exact ⟨ca,(mul_lt_mul_iff_right₀ cq).mp smaller⟩

theorem fibreCount {q M V Q r b : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (hb : b∈Ioc (V/2) (3*V/4)) (nd : ¬q∣b) :
    (fibre q M V Q r s b).card=(Icc (left q M V Q r s.val b) (right q M V Q r s.val b)).card := by
  have Qp := (fieldPrimeData hq).1.pos
  have mp : 0<M := Qp.trans_le (fieldPrimeData hq).2.2
  have Vp : 0<V := by obtain ⟨lo,hi⟩:=mem_Ioc.mp hb;omega
  have mv := Nat.mul_pos mp Vp
  let E (z : ℤ) := coord q s.val b z
  let B := Icc (left q M V Q r s.val b) (right q M V Q r s.val b)
  let there (z : ℤ) : ℕ×ℕ := ((E z).toNat,b)
  have lift (z : ℤ) (hz : z∈B) : ((E z).toNat:ℤ)=E z := by
    obtain ⟨l,u⟩ := (interval qp Qp z).mp hz
    exact Int.toNat_of_nonneg (inBounds s Qp hq hr hb z l u).1
  symm
  apply card_bij (fun z _=>there z)
  · intro z hz
    obtain ⟨l,u⟩ := (interval qp Qp z).mp hz
    have c := inBounds s Qp hq hr hb z l u
    have up : (E z).toNat<V := by
      have h : ((E z).toNat:ℤ)<(V:ℤ) := by rw [lift z hz];exact c.2
      exact_mod_cast h
    have sl := (remainderForm qp s).mpr ⟨z,lift z hz⟩
    have strip : Q*(E z).toNat<r*b ∧ M*V≤16*(r*b-Q*(E z).toNat) ∧ 8*(r*b-Q*(E z).toNat)≤M*V := by
      apply (naturalStrip mv).mpr
      rw [lift z hz]
      exact ⟨l,u⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr up,hb⟩,
      strip.1,strip.2.1,strip.2.2,sl,nd⟩,rfl⟩
  · intro z hz t ht eq
    have e := congrArg (fun x : ℕ×ℕ=>(x.1:ℤ)) eq
    change ((E z).toNat:ℤ)=((E t).toNat:ℤ) at e
    rw [lift z hz,lift t ht] at e
    have same := add_left_cancel (show (s.val:ℤ)*b+(q:ℤ)*z=(s.val:ℤ)*b+(q:ℤ)*t from e)
    exact mul_left_cancel₀ (show (q:ℤ)≠0 by exact_mod_cast qp.ne') same
  · intro a ha
    obtain ⟨raw,eq⟩ := mem_filter.mp ha
    obtain ⟨_,pos,l,u,sl,_⟩ := mem_filter.mp raw
    have rel : (a.1:ZMod q)=s*(b:ZMod q) := by simpa only [eq] using sl
    obtain ⟨z,zEq⟩ := (remainderForm qp s).mp rel
    have exactStrip : (low M V:ℤ)≤(r:ℤ)*b-(Q:ℤ)*a.1 ∧ (r:ℤ)*b-(Q:ℤ)*a.1≤(high M V:ℤ) := by
      apply (naturalStrip mv).mp
      simpa only [eq] using (And.intro pos (And.intro l u))
    have iz := (interval qp Qp z).mpr (by rw [←zEq];exact exactStrip)
    refine ⟨z,iz,?_⟩
    apply Prod.ext
    · change (E z).toNat=a.1
      rw [show E z=(a.1:ℤ) from zEq.symm]
      exact Int.toNat_natCast _
    · exact eq.symm

def encode (q s b : ℕ) (z : ℤ) : ℕ×ℕ := ((coord q s b z).toNat,b)

theorem encodeMem {q M V Q r b : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (hb : b∈Ioc (V/2) (3*V/4)) (nd : ¬q∣b) (z : ℤ)
    (hz : z∈Icc (left q M V Q r s.val b) (right q M V Q r s.val b)) :
    encode q s.val b z∈fibre q M V Q r s b := by
  have Qp := (fieldPrimeData hq).1.pos
  have mp : 0<M := Qp.trans_le (fieldPrimeData hq).2.2
  have Vp : 0<V := by obtain ⟨lo,hi⟩:=mem_Ioc.mp hb;omega
  obtain ⟨l,u⟩ := (interval qp Qp z).mp hz
  have c := inBounds s Qp hq hr hb z l u
  have cast : ((coord q s.val b z).toNat:ℤ)=coord q s.val b z := Int.toNat_of_nonneg c.1
  have upper : (coord q s.val b z).toNat<V := by
    have h : ((coord q s.val b z).toNat:ℤ)<(V:ℤ) := by rw [cast];exact c.2
    exact_mod_cast h
  have sl := (remainderForm qp s).mpr ⟨z,cast⟩
  have strip : Q*(coord q s.val b z).toNat<r*b ∧ M*V≤16*(r*b-Q*(coord q s.val b z).toNat) ∧
      8*(r*b-Q*(coord q s.val b z).toNat)≤M*V := by
    apply (naturalStrip (Nat.mul_pos mp Vp)).mpr
    rw [cast]
    exact ⟨l,u⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr upper,hb⟩,
    strip.1,strip.2.1,strip.2.2,sl,nd⟩,rfl⟩

theorem encodeInj {q M V Q r b : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (hb : b∈Ioc (V/2) (3*V/4)) :
    Set.InjOn (encode q s.val b) (↑(Icc (left q M V Q r s.val b) (right q M V Q r s.val b)) : Set ℤ) := by
  intro z hz t ht eq
  have Qp := (fieldPrimeData hq).1.pos
  have lift (w : ℤ) (hw : w∈Icc (left q M V Q r s.val b) (right q M V Q r s.val b)) :
      ((coord q s.val b w).toNat:ℤ)=coord q s.val b w := by
    obtain ⟨l,u⟩ := (interval qp Qp w).mp hw
    exact Int.toNat_of_nonneg (inBounds s Qp hq hr hb w l u).1
  have e := congrArg (fun x : ℕ×ℕ=>(x.1:ℤ)) eq
  change ((coord q s.val b z).toNat:ℤ)=((coord q s.val b t).toNat:ℤ) at e
  rw [lift z hz,lift t ht] at e
  have same := add_left_cancel (show (s.val:ℤ)*b+(q:ℤ)*z=(s.val:ℤ)*b+(q:ℤ)*t from e)
  exact mul_left_cancel₀ (show (q:ℤ)≠0 by exact_mod_cast qp.ne') same
end PhysicalStripFibres
