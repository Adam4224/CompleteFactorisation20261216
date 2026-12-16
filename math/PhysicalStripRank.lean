module

public import PhysicalStripPrefix
public import Mathlib.Data.Nat.Size
public import PhysicalPrefixRank

@[expose] public section

/-! Astra 6.2. The printed rank decoder directly computes the selected
denominator and congruence coordinate. On each raw box it is an exact
bijection on the occupied ranks; the dyadic padding is rejected. -/
namespace PhysicalStripRank

open Finset FifthIncoming
open FifthChildRationalPopulation (rawBox rankSpace)
open PhysicalStripPrefix (start length count initialSegment span)
open PhysicalStripFibres (fibre left right encode)
open scoped Classical
set_option maxRecDepth 27000
set_option maxHeartbeats 14500000

def address (q M V Q r s rank : ℕ) : ℕ :=
  PhysicalPrefixRank.seek (count q M V Q r s) rank (length V).size 0 (length V)

def point (q M V Q r s rank : ℕ) : ℕ×ℕ :=
  let j := address q M V Q r s rank
  let b := start V+j
  let z := left q M V Q r s b+((rank-count q M V Q r s j:ℕ):ℤ)
  encode q s b z

def decode (q M V Q r s rank : ℕ) : Option (ℕ×ℕ) :=
  if rank<count q M V Q r s (length V) then some (point q M V Q r s rank) else none

theorem stripFits {M V : ℕ} (big : 16≤M*V) : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V := by
  unfold PhysicalStripFibres.low PhysicalStripFibres.high
  omega

theorem fullCount {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    count q M V Q r s.val (length V)=(rawBox q M V Q r s).card := by
  rw [PhysicalStripPrefix.actual s qp hq hr le_rfl fit]
  congr 1
  apply filter_eq_self.mpr
  intro a ha
  have aB := (mem_Ioc.mp (mem_product.mp (mem_filter.mp ha).1).2).2
  unfold start length
  omega

private theorem startCount {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    count q M V Q r s.val 0=0 := by
  rw [PhysicalStripPrefix.actual s qp hq hr (Nat.zero_le _) fit]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hb,non⟩ := mem_filter.mp ha
  have aB := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hb).1).2).1
  unfold start at non
  omega

private theorem plusOne {q M V Q r j : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V)
    (js : j<length V) :
    count q M V Q r s.val (j+1)=count q M V Q r s.val j+(fibre q M V Q r s (start V+j)).card := by
  let old := initialSegment q M V Q r s j
  let extra := fibre q M V Q r s (start V+j)
  have disjoint : Disjoint old extra := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have l := (mem_filter.mp ha).2
    have e := (mem_filter.mp hb).2
    omega
  have eq : initialSegment q M V Q r s (j+1)=old∪extra := by
    ext a
    simp only [old,extra,initialSegment,fibre,mem_filter,mem_union]
    by_cases g : a∈rawBox q M V Q r s
    · simp only [g,true_and];omega
    · simp only [g,false_and,false_or]
  rw [PhysicalStripPrefix.actual s qp hq hr (Nat.succ_le_of_lt js) fit,
    PhysicalStripPrefix.actual s qp hq hr js.le fit,eq,Finset.card_union_of_disjoint disjoint]

structure DigitData (q M V Q r : ℕ) (s : ZMod q) (rank : ℕ) : Prop where
  inside : address q M V Q r s.val rank<length V
  lower : count q M V Q r s.val (address q M V Q r s.val rank)≤rank
  denom : start V+address q M V Q r s.val rank∈Ioc (V/2) (3*V/4)
  coord : left q M V Q r s.val (start V+address q M V Q r s.val rank)+
    ((rank-count q M V Q r s.val (address q M V Q r s.val rank):ℕ):ℤ) ∈
      Icc (left q M V Q r s.val (start V+address q M V Q r s.val rank))
        (right q M V Q r s.val (start V+address q M V Q r s.val rank))
  unit : ¬q∣start V+address q M V Q r s.val rank

theorem digitData {q M V Q r rank : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V)
    (rk : rank<(rawBox q M V Q r s).card) : DigitData q M V Q r s rank := by
  let c:=count q M V Q r s.val
  let j:=address q M V Q r s.val rank
  have c0 : c 0≤rank := by rw [show c 0=0 from startCount s qp hq hr fit]; exact Nat.zero_le _
  have cup : rank<c (length V) := by
    change rank<count q M V Q r s.val (length V)
    rwa [fullCount s qp hq hr fit]
  have step:=PhysicalPrefixRank.find c rank (length V).size 0 (length V)
    ((Nat.sub_le _ _).trans (Nat.lt_size_self _).le) c0 cup (Nat.zero_le _)
  have inside : j<length V := step.2.1
  have lo : c j≤rank := step.2.2.1
  have high : rank<c (j+1) := step.2.2.2
  let b:=start V+j
  have bRange : b∈Ioc (V/2) (3*V/4) := by
    dsimp only [b,start]
    have z := inside
    unfold length at z
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have gap : rank-c j<(fibre q M V Q r s b).card := by
    have sum : c (j+1)=c j+(fibre q M V Q r s b).card := plusOne s qp hq hr fit inside
    omega
  have unit : ¬q∣b := by
    intro h
    obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt gap)
    obtain ⟨raw,f⟩ := mem_filter.mp ha
    exact (mem_filter.mp raw).2.2.2.2.2 (f.symm ▸ h)
  have exactSpan := PhysicalStripPrefix.spanCount (q:=q) (M:=M) (V:=V) (Q:=Q) (r:=r) (s:=s.val) (b:=b)
    qp (fieldPrimeData hq).1.pos fit
  rw [←PhysicalStripFibres.fibreCount s qp hq hr bRange unit] at exactSpan
  have cardGap : ((rank-c j:ℕ):ℤ)<span q M V Q r s.val b := by rw [←exactSpan]; exact_mod_cast gap
  unfold span at cardGap
  have zIn : left q M V Q r s.val b+((rank-c j:ℕ):ℤ)∈Icc (left q M V Q r s.val b) (right q M V Q r s.val b) := by
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  exact ⟨inside,lo,bRange,zIn,unit⟩

theorem pointMem {q M V Q r rank : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V)
    (rk : rank<(rawBox q M V Q r s).card) :
    point q M V Q r s.val rank∈rawBox q M V Q r s := by
  have d := digitData s qp hq hr fit rk
  have member := PhysicalStripFibres.encodeMem s qp hq hr d.denom d.unit _ d.coord
  exact (mem_filter.mp member).1

theorem pointInj {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V)
    {i j : ℕ} (hi : i<(rawBox q M V Q r s).card) (hj : j<(rawBox q M V Q r s).card)
    (eq : point q M V Q r s.val i=point q M V Q r s.val j) : i=j := by
  let u:=address q M V Q r s.val i
  let v:=address q M V Q r s.val j
  let b:=start V+u
  let c:=count q M V Q r s.val
  have e : u=v := Nat.add_left_cancel (show start V+u=start V+v from congrArg Prod.snd eq)
  have a := digitData s qp hq hr fit hi
  have w := digitData s qp hq hr fit hj
  have au : c u≤ i := a.lower
  have wv : c v≤j := w.lower
  have first : left q M V Q r s.val b+((i-c u:ℕ):ℤ)∈Icc (left q M V Q r s.val b) (right q M V Q r s.val b) :=
    a.coord
  have other : left q M V Q r s.val (start V+v)+((j-c v:ℕ):ℤ)∈
      Icc (left q M V Q r s.val (start V+v)) (right q M V Q r s.val (start V+v)) := w.coord
  have second : left q M V Q r s.val b+((j-c u:ℕ):ℤ)∈Icc (left q M V Q r s.val b) (right q M V Q r s.val b) := by
    rw [←e] at other
    exact other
  change encode q s.val b (left q M V Q r s.val b+((i-c u:ℕ):ℤ))=
    encode q s.val (start V+v) (left q M V Q r s.val (start V+v)+((j-c v:ℕ):ℤ)) at eq
  rw [←e] at eq wv
  have zEq := PhysicalStripFibres.encodeInj s qp hq hr a.denom first second eq
  omega

theorem rejectsPadding {q M V Q r rank : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    decode q M V Q r s.val rank=none ↔ (rawBox q M V Q r s).card≤rank := by
  unfold decode
  rw [fullCount s qp hq hr fit]
  by_cases a : rank<(rawBox q M V Q r s).card <;> simp [a,Nat.not_le.mpr,Nat.le_of_not_gt]

noncomputable def numbering {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    Fin (rawBox q M V Q r s).card ≃ (rawBox q M V Q r s : Type) := by
  let f (i : Fin (rawBox q M V Q r s).card) : (rawBox q M V Q r s : Type) :=
    ⟨point q M V Q r s.val i.val,pointMem s qp hq hr fit i.isLt⟩
  have g : Function.Injective f := by
    intro x y eq
    apply Fin.ext
    exact pointInj s qp hq hr fit x.isLt y.isLt (congrArg Subtype.val eq)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨g,by simp only [Fintype.card_fin,Fintype.card_coe]⟩)

theorem numbering_point {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V)
    (i : Fin (rawBox q M V Q r s).card) :
    ((numbering s qp hq hr fit i):ℕ×ℕ)=point q M V Q r s.val i.val := rfl
end PhysicalStripRank
