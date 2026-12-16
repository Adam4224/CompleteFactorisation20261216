module

public import PhysicalStripFibres

@[expose] public section

/-! Astra 6.2. The raw prefix count subtracts exactly the denominators
divisible by the active congruence modulus. It evaluates four finite
floor sums with signed slopes, using no sieve or traversal in the box. -/

namespace PhysicalStripPrefix

open Finset FifthIncoming
open FifthChildRationalPopulation (rawBox)
open PhysicalStripFibres (edge left right fibre fibreCount)
open scoped Classical BigOperators
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

def start (V : ℕ) := V/2+1
def length (V : ℕ) := 3*V/4-V/2

def span (q M V Q r s b : ℕ) : ℤ :=
    right q M V Q r s b+1-left q M V Q r s b

private theorem spanNonneg {q M V Q r s b : ℕ} (qp : 0<q) (Qp : 0<Q)
    (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    0≤span q M V Q r s b := by
  let m : ℤ := (Q:ℤ)*q
  have mp : 0<m := mul_pos (by exact_mod_cast Qp) (by exact_mod_cast qp)
  let a : ℤ := edge Q r s b-(PhysicalStripFibres.high M V:ℤ)-1
  let c : ℤ := edge Q r s b-(PhysicalStripFibres.low M V:ℤ)
  have below : a≤c := by
    dsimp only [a,c]
    omega
  have p : (a/m)*m≤a := (Int.le_ediv_iff_mul_le mp).mp le_rfl
  have le : a/m≤c/m := (Int.le_ediv_iff_mul_le mp).mpr (p.trans below)
  change 0≤c/m+1-(a/m+1)
  omega

theorem spanCount {q M V Q r s b : ℕ} (qp : 0<q) (Qp : 0<Q)
    (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    ((Icc (left q M V Q r s b) (right q M V Q r s b)).card:ℤ)=span q M V Q r s b :=
  Int.card_Icc_of_le (left q M V Q r s b) (right q M V Q r s b)
    (sub_nonneg.mp (spanNonneg qp Qp fit))

def along (q M V Q r s h b z : ℕ) : ℤ :=
  let a : ℤ := (r:ℤ)-(Q:ℤ)*(s:ℤ)
  let u := a*(b:ℤ)
  SignedEuclideanFloorSum.eval h (Q*q) (a*(z:ℤ)) (u-PhysicalStripFibres.low M V) -
    SignedEuclideanFloorSum.eval h (Q*q) (a*(z:ℤ)) (u-PhysicalStripFibres.high M V-1)

theorem alongExact {q M V Q r s h b z : ℕ} (qp : 0<q) (Qp : 0<Q) :
    along q M V Q r s h b z=∑j∈range h,span q M V Q r s (b+z*j) := by
  have m : 0<Q*q := Nat.mul_pos Qp qp
  dsimp only [along]
  rw [SignedEuclideanFloorSum.correct m,SignedEuclideanFloorSum.correct m]
  unfold SignedEuclideanFloorSum.spec
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have linear : edge Q r s (b+z*j)=
      (((r:ℤ)-(Q:ℤ)*(s:ℤ))*(z:ℤ))*(j:ℤ)+((r:ℤ)-(Q:ℤ)*(s:ℤ))*(b:ℤ) := by
    unfold edge
    push_cast
    ring
  unfold span left right
  rw [linear,Nat.cast_mul]
  simp only [←add_sub_assoc]
  omega

def ceilDiv (x q : ℕ) := (x+q-1)/q

theorem ceil_iff (x q k : ℕ) (qp : 0<q) : ceilDiv x q≤k ↔ x≤q*k := by
  unfold ceilDiv
  rw [show (x+q-1)/q≤k ↔ (x+q-1)/q<k+1 by omega,Nat.div_lt_iff_lt_mul qp,Nat.add_mul,Nat.one_mul,
    Nat.mul_comm k q]
  omega

private theorem divisibleImage {lo hi q : ℕ} (qp : 0<q) :
    (Ico lo hi).filter (fun d=>q∣d)=(Ico (ceilDiv lo q) (ceilDiv hi q)).image (q*·) := by
  ext b
  constructor
  · intro h
    obtain ⟨mem,k,rfl⟩ := mem_filter.mp h
    have m := mem_Ico.mp mem
    have up : k<ceilDiv hi q := by
      by_contra! nope
      exact (Nat.not_le_of_gt (show q*k<hi from m.2)) ((ceil_iff hi q k qp).mp nope)
    exact mem_image.mpr ⟨k,mem_Ico.mpr ⟨(ceil_iff lo q k qp).mpr m.1,up⟩,rfl⟩
  · intro h
    obtain ⟨k,mem,rfl⟩ := mem_image.mp h
    have m := mem_Ico.mp mem
    have up : q*k<hi := by
      by_contra! nope
      exact (Nat.not_le_of_gt (show k<ceilDiv hi q from m.2)) ((ceil_iff hi q k qp).mpr nope)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(ceil_iff lo q k qp).mp m.1,up⟩,dvd_mul_right _ _⟩

def count (q M V Q r s h : ℕ) : ℕ :=
  let b:=start V
  let c:=ceilDiv b q
  (along q M V Q r s h b 1 -
    along q M V Q r s (ceilDiv (b+h) q-c) (q*c) q).toNat

noncomputable def initialSegment (q M V Q r : ℕ) (s : ZMod q) (h : ℕ) :=
  (rawBox q M V Q r s).filter (fun b=>b.2<start V+h)

private theorem sliceIn {V h b : ℕ} (fit : h≤length V) (mem : b∈Ico (start V) (start V+h)) :
    b∈Ioc (V/2) (3*V/4) := by
  have bt := mem_Ico.mp mem
  unfold start at bt
  unfold length at fit
  apply mem_Ioc.mpr
  omega

private theorem contribution {q M V Q r h b : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (inside : b∈Ico (start V) (start V+h)) (fit : h≤length V)
    (strip : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    ((((initialSegment q M V Q r s h).filter (fun a=>a.2=b)).card:ℕ):ℤ)=
      if q∣b then 0 else span q M V Q r s.val b := by
  have eq : (initialSegment q M V Q r s h).filter (fun a=>a.2=b)=fibre q M V Q r s b := by
    ext a
    simp only [initialSegment,fibre,mem_filter]
    have ok := (mem_Ico.mp inside).2
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · rintro ⟨h,e⟩
      exact ⟨⟨h,e.symm ▸ ok⟩,e⟩
  rw [eq]
  by_cases div : q∣b
  · rw [if_pos div]
    have empty : fibre q M V Q r s b=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a h
      obtain ⟨v,eq⟩:=mem_filter.mp h
      exact (mem_filter.mp v).2.2.2.2.2 (eq.symm ▸ div)
    simp only [empty,card_empty,Nat.cast_zero]
  · rw [if_neg div,fibreCount s qp hq hr (sliceIn fit inside) div]
    exact spanCount qp (fieldPrimeData hq).1.pos strip

theorem actual {q M V Q r h : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : h≤length V)
    (strip : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    count q M V Q r s.val h=(initialSegment q M V Q r s h).card := by
  let b:=start V
  let D:=initialSegment q M V Q r s h
  let v := span q M V Q r s.val
  have bSum : (D.card:ℤ)=∑d∈Ico b (b+h),if q∣d then 0 else v d := by
    have proj (j : ℕ×ℕ) (hj : j∈D) : j.2∈Ico b (b+h) := by
      obtain ⟨raw,cap⟩:=mem_filter.mp hj
      have den := (mem_Ioc.mp (mem_product.mp (mem_filter.mp raw).1).2).1
      exact mem_Ico.mpr ⟨by dsimp only [b,start];omega,cap⟩
    rw [card_eq_sum_card_fiberwise proj,Nat.cast_sum]
    exact sum_congr rfl (fun _ hm=>contribution s qp hq hr hm fit strip)
  have split :
      (∑d∈Ico b (b+h),if q∣d then 0 else v d) =
        (∑d∈Ico b (b+h),v d)-(∑d∈(Ico b (b+h)).filter (fun d=>q∣d),v d) := by
    rw [Finset.sum_filter,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    by_cases g : q∣d <;> simp [g]
  have indiv :
      (∑d∈Ico b (b+h),v d)=along q M V Q r s.val h b 1 := by
    rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,alongExact qp (fieldPrimeData hq).1.pos]
    simp only [one_mul,v]
  have remove :
      (∑d∈(Ico b (b+h)).filter (fun d=>q∣d),v d)=
        along q M V Q r s.val (ceilDiv (b+h) q-ceilDiv b q) (q*ceilDiv b q) q := by
    rw [divisibleImage qp,Finset.sum_image,Finset.sum_Ico_eq_sum_range,alongExact qp (fieldPrimeData hq).1.pos]
    · simp only [Nat.mul_add,v]
    · intro a _ c _ same
      exact Nat.eq_of_mul_eq_mul_left qp same
  dsimp only [count]
  rw [show start V=b from rfl,←indiv,←remove,←split,←bSum]
  exact Int.toNat_natCast _

end PhysicalStripPrefix
