module

public import Batteries.Tactic.OpenPrivate
public import BitPublicFieldPrice
import all BitArchiveProductCost
import all BitPublicOrderClock

@[expose] public section

/-! Astra 6.2. The two cleared order products use short atoms against
the actual growing coefficients. Both finished words share one size cap. -/
namespace BitPublicProductsPrice

open LiteralPublicOrder
open BitArchiveProductCost (mass)
open BitPublicOrderClock (width fit_mass scaleRun scale_bound mulTicks multiplyTicks productRun product_bound product_value)
open BitPublicBackendClock (atomsRun atoms_value productsOn)
open BitPublicLiftPrice (WordBound)
open NativeInitializedField (Proposal)
open MainInternalRequestLoop (Atom)
open private initial_mass from BitArchiveProductCost
open private size_mul from BitPublicOrderClock

set_option maxHeartbeats 10500000
set_option maxRecDepth 26000

def small (h : ℕ) (x : Atom) : Prop := x.point.1.size≤h ∧ x.point.2.size≤h

theorem atom_word (a : ℤ) (h : ℕ) (ca : a.natAbs.size≤h) (x : Atom) (cx : small h x) :
    WordBound 2 (2*h+1) (LiteralPhysicalFieldData.atomWord a x) := by
  have exactMass : mass (LiteralPhysicalFieldData.atomWord a x)=a.natAbs*x.point.1+x.point.2 := by
    simp only [LiteralPhysicalFieldData.atomWord,mass,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,add_zero]
  have prod := size_mul a.natAbs x.point.1
  refine ⟨le_rfl,?_⟩
  rw [exactMass]
  exact (BitPublicLiftBounds.size_add _ _).trans (Nat.add_le_add_right
    (max_le (prod.trans (by have first := cx.1; omega)) (cx.2.trans (by omega))) 1)

theorem scaled_atom (a : ℤ) (h : ℕ) (ca : a.natAbs.size≤h) (x : Atom) (cx : small h x) :
    WordBound 2 (3*h+1) (scale a (LiteralPhysicalFieldData.atomWord a x)) := by
  have shape := atom_word a h ca x cx
  refine ⟨by simpa only [scale,List.length_map] using shape.len,?_⟩
  exact (BitPublicLiftBounds.scaling a _).trans (by have bits := shape.bits; omega)

def atomPrice (A h : ℕ) : ℕ :=
  3*(16*(A+1)*(h+2)*(2*h+3))+16*(A+1)*(h+2)^2+16*(A+1)*(h+2)

theorem atoms_bound (A h : ℕ) (a : ℤ) (xs : List Atom) (ha : a.natAbs.size≤h)
    (all : ∀x∈xs,small h x) :
    (atomsRun A a xs).2≤(xs.length+1)*(atomPrice A h+(A+1)) := by
  induction xs with
  | nil =>
    change A+1≤(0+1)*(atomPrice A h+(A+1))
    simp only [zero_add,one_mul]
    exact Nat.le_add_left _ _
  | cons x xs ih =>
    have xFit := all x (List.mem_cons_self)
    have shape := atom_word a h ha x xFit
    have asize : width a≤h+1 := Nat.add_le_add_right ha 1
    have xsize : width (x.point.1:ℤ)≤h+1 := Nat.add_le_add_right xFit.1 1
    have ysize : width (x.point.2:ℤ)≤h+1 := Nat.add_le_add_right xFit.2 1
    have scaling : (scaleRun A a (LiteralPhysicalFieldData.atomWord a x)).2≤
        3*(16*(A+1)*(h+2)*(2*h+3)) :=
      (scale_bound A a _ (h+1) (2*h+2) asize (fit_mass _ shape.bits)).trans_eq rfl
    have init : mulTicks A a (x.point.1:ℤ)≤16*(A+1)*(h+2)^2 := by
      calc
        _ = (16*(A+1))*((width a+1)*(width (x.point.1:ℤ)+1)) := by unfold mulTicks; ring
        _ ≤ (16*(A+1))*((h+2)*(h+2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right asize 1) (Nat.add_le_add_right xsize 1))
        _ = _ := by ring
    have signed := Nat.mul_le_mul_left (16*(A+1)) (Nat.add_le_add_right ysize 1)
    have rest := ih (fun y hy=>all y (List.mem_cons_of_mem _ hy))
    simp only [atomsRun,List.length_cons,Nat.succ_eq_add_one]
    calc
      _ ≤ 3*(16*(A+1)*(h+2)*(2*h+3))+(xs.length+1)*(atomPrice A h+(A+1))+
          16*(A+1)*(h+2)^2+16*(A+1)*(h+2) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add scaling rest) init) signed
      _ ≤ _ := by
        rw [show (xs.length+1+1)*(atomPrice A h+(A+1))=
          ((3*(16*(A+1)*(h+2)*(2*h+3))+(xs.length+1)*(atomPrice A h+(A+1))+
            16*(A+1)*(h+2)^2+16*(A+1)*(h+2))+(A+1)) by unfold atomPrice; ring]
        exact Nat.le_add_right _ _

def productWidth (low : Word) (count h : ℕ) : ℕ :=
  count*(3*h+1+2*low.length*(1+mass low).size)+1

def productPrice (A : ℕ) (low : Word) (count h : ℕ) : ℕ :=
  (count+1)*(multiplyTicks A low.length (mass low).size (productWidth low count h)
    (3*h+2) (1+mass low).size+(A+1))

theorem rectangular (A : ℕ) (low : Word) (pos : 0<low.length) (h : ℕ) (xs : List Word)
    (small : ∀x∈xs,WordBound low.length (3*h+1) x) :
    WordBound low.length (productWidth low xs.length h)
        (productRun A low xs (initial low.length 1)).1 ∧
      (productRun A low xs (initial low.length 1)).2≤productPrice A low xs.length h := by
  let d := low.length
  let z := initial d 1
  let b := 3*h+1
  let t := xs.length*(b+2*d*(1+mass low).size)
  have init : mass z≤2^0 := by simpa only [z,pow_zero,Int.natAbs_one] using initial_mass d 1
  have powCap : (1+mass low)^(2*d)≤2^(2*d*(1+mass low).size) := by
    calc
      _ ≤ (2^(1+mass low).size)^(2*d) :=
        Nat.pow_le_pow_left (Nat.lt_size_self (1+mass low)).le _
      _ = _ := by rw [←pow_mul,Nat.mul_comm (1+mass low).size]
  have leaves : ∀x∈xs,x.length≤d ∧ mass x≤2^b := by
    intro x mx
    have hx := small x mx
    exact ⟨hx.len,((Nat.lt_size_self (mass x)).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) hx.bits)).le⟩
  have fit := BitArchiveProductCost.fold_mass low pos xs b (2*d*(1+mass low).size)
    leaves powCap z 0 (initial_length _ _) init
  have cap := Nat.size_le_size fit
  rw [Nat.size_pow] at cap
  have length := LiteralPhysicalFieldData.fold_width low pos xs z (initial_length _ _)
  rw [product_value]
  refine ⟨⟨length.le,?_⟩,?_⟩
  · change (mass (xs.foldl (multiply low) z)).size≤t+1
    simpa only [zero_add] using cap
  · exact product_bound A low pos xs z b 0 t (initial_length _ _) init leaves
      (by simp only [zero_add,t,d,le_refl])

theorem products_bounds {N n : ℕ} (A : ℕ) (P : Proposal N n) (low : Word)
    (degree : 2≤low.length) (rs : PrivateWordProduct.Records) (h : ℕ)
    (ha : P.A.natAbs.size≤h) (all : ∀x∈LiteralPhysicalFieldData.copies rs,small h x) :
    let count := (LiteralPhysicalFieldData.copies rs).length
    let actual := productsOn A P low rs
    WordBound low.length (productWidth low count h) actual.1.1 ∧
    WordBound low.length (productWidth low count h) actual.1.2 ∧
    actual.2≤(count+1)*(atomPrice A h+(A+1))+2*productPrice A low count h+
      64*(A+1)*(low.length+1)*(count+rs.length+1)*(h+2) := by
  let xs := LiteralPhysicalFieldData.copies rs
  let first := xs.map (fun a=>scale P.A (LiteralPhysicalFieldData.atomWord P.A a))
  let second := xs.map (fun _=>initial low.length P.A)
  have N1 : first.length=xs.length := List.length_map _
  have N2 : second.length=xs.length := List.length_map _
  have pos : 0<low.length := by omega
  have firstFit : ∀ x∈first,WordBound low.length (3*h+1) x := by
    intro x mx
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mx
    have entry := scaled_atom P.A h ha a (all a ma)
    exact ⟨entry.len.trans degree,entry.bits⟩
  have secondFit : ∀ x∈second,WordBound low.length (3*h+1) x := by
    intro x mx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mx
    exact ⟨(initial_length _ _).le,(Nat.size_le_size (initial_mass low.length P.A)).trans
      (ha.trans (by omega))⟩
  have firstBill := rectangular A low pos h first firstFit
  have secondBill := rectangular A low pos h second secondFit
  rw [N1] at firstBill
  rw [N2] at secondBill
  have atoms := atoms_bound A h P.A xs ha all
  have copy : 64*(A+1)*(low.length+1)*(xs.length+rs.length+1)*(width P.A+1)≤
      64*(A+1)*(low.length+1)*(xs.length+rs.length+1)*(h+2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right ha 1) 1)
  simp only [productsOn,atoms_value]
  exact ⟨firstBill.1,secondBill.1,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add atoms firstBill.2) secondBill.2) copy).trans_eq (by ring)⟩

end BitPublicProductsPrice

set_option linter.hashCommand false in
#print axioms BitPublicProductsPrice.products_bounds
