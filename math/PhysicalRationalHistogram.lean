module

public import RationalGridEnergy

@[expose] public section

/-! Astra 6.2. Each eligible lattice point is counted in the actual
ratio histogram before primitivity deletion. The numerator can be
divided by the prescribed source prime. -/
noncomputable section
namespace PhysicalRationalHistogram
open Finset RationalSampling RationalProjection OriginalRational
open scoped BigOperators Classical

abbrev Pair := ℕ×ℕ
def numerator (Q r e : ℕ) (x : Pair) := (r*x.2-Q*x.1)/e
def project (Q r e : ℕ) (x : Pair) := (numerator Q r e x,x.2)
def ratio (Q q : ℕ) (z : Pair) := coords Q q z.1 / coords Q q z.2
def marginal (Q q : ℕ) [NeZero Q] (V B : Finset ℕ) (u : (ZMod Q)ˣ×(ZMod q)ˣ) :=
  hist (V ×ˢ B) (fun z => (ratio Q q z).2) u.2/Fintype.card (ZMod Q)ˣ

theorem inject {Q r e : ℕ} (Qp : 0<Q) (P : Finset Pair)
    (eq : ∀x∈P,Q*x.1+e*numerator Q r e x=r*x.2) :
    Set.InjOn (project Q r e) (P:Set Pair) := by
  intro x hx y hy same
  have b := congrArg Prod.snd same
  have v := congrArg Prod.fst same
  change x.2=y.2 at b
  change numerator Q r e x=numerator Q r e y at v
  have h := eq x hx
  rw [b,v,←eq y hy] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left Qp (Nat.add_right_cancel h)) b

theorem codeAt (Q q r e a b v : ℕ) (s : ZMod q)
    (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (u : (ZMod Q)ˣ×(ZMod q)ˣ)
    (iq : (wQ:ZMod Q)*e=1) (il : (wq:ZMod q)*e=1)
    (root : (a:ZMod q)=s*(b:ZMod q)) (numer : Q*a+e*v=r*b)
    (cop : v.Coprime Q ∧ v.Coprime q) (den : b.Coprime Q ∧ b.Coprime q)
    (ue : code Q q wQ wq (r,s)=embed Q q u) : ratio Q q (v,b)=u := by
  have left := congrArg (fun z : ℕ => (z:ZMod Q)) numer
  have right := congrArg (fun z : ℕ => (z:ZMod q)) numer
  push_cast at left right
  simp only [ZMod.natCast_self,zero_mul,zero_add] at left
  rw [root] at right
  have side : (e:ZMod q)*v=((r:ZMod q)-(Q:ZMod q)*s)*(b:ZMod q) := by linear_combination right
  have first := congrArg Prod.fst ue
  have second := congrArg Prod.snd ue
  change (r:ZMod Q)*(wQ:ZMod Q)=(u.1:ZMod Q) at first
  change ((r:ZMod q)-(Q:ZMod q)*s)*(wq:ZMod q)=(u.2:ZMod q) at second
  apply div_eq_iff_eq_mul.mpr
  apply Prod.ext <;> apply Units.ext
  · change (unit Q v:ZMod Q)=(u.1:ZMod Q)*(unit Q b:ZMod Q)
    rw [unitVal cop.1,unitVal den.1,←first]
    calc
      _ = ((wQ:ZMod Q)*e)*v := by rw [iq,one_mul]
      _ = (r:ZMod Q)*(wQ:ZMod Q)*b := by rw [mul_assoc,left];ring
  · change (unit q v:ZMod q)=(u.2:ZMod q)*(unit q b:ZMod q)
    rw [unitVal cop.2,unitVal den.2,←second]
    calc
      _ = ((wq:ZMod q)*e)*v := by rw [il,one_mul]
      _ = _ := by rw [mul_assoc,side];ring

theorem population (Q q r e : ℕ) [NeZero Q] [NeZero q] (s : ZMod q)
    (P : Finset Pair) (V B : Finset ℕ) (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (u : (ZMod Q)ˣ×(ZMod q)ˣ)
    (iq : (wQ:ZMod Q)*e=1) (il : (wq:ZMod q)*e=1)
    (point : ∀x∈P,let v:=numerator Q r e x
      v∈V ∧ x.2∈B ∧ Q*x.1+e*v=r*x.2 ∧ (x.1:ZMod q)=s*(x.2:ZMod q))
    (vc : ∀v∈V,v.Coprime Q ∧ v.Coprime q) (bc : ∀b∈B,b.Coprime Q ∧ b.Coprime q)
    (ue : code Q q wQ wq (r,s)=embed Q q u) :
    (P.card:ℝ)≤marginal Q q V B u+Real.sqrt (sampleCost Q q V B wQ wq (r,s)) := by
  let H := (V ×ˢ B).filter (fun z => ratio Q q z=u)
  have contains (x) (hx : x∈P) : project Q r e x∈H := by
    obtain ⟨vi,bi,eq,ro⟩ := point x hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨vi,bi⟩,codeAt Q q r e x.1 x.2 _ s wQ wq u iq il ro eq (vc _ vi) (bc _ bi) ue⟩
  have inj := inject (NeZero.pos Q) P (fun x hx => (point x hx).2.2.1)
  have size := card_le_card_of_injOn (project Q r e) contains inj
  have hEq : (H.card:ℝ)=hist (V ×ˢ B) (ratio Q q) u := by
    rw [hist,←sum_filter];simp [H]
  have e := atUnit Q q V B wQ wq (r,s) u ue
  rw [e,Real.sqrt_sq_eq_abs]
  have zz : hist (V ×ˢ B) (ratio Q q) u≤marginal Q q V B u+|residual Q q V B u| := by
    change _≤_+|hist (V ×ˢ B) (ratio Q q) u-marginal Q q V B u|
    linarith only [le_abs_self (hist (V ×ˢ B) (ratio Q q) u-marginal Q q V B u)]
  exact (Nat.cast_le.mpr size).trans (hEq.le.trans zz)
end PhysicalRationalHistogram
#print axioms PhysicalRationalHistogram.population
