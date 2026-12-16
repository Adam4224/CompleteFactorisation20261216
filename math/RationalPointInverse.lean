module

public import PhysicalRationalHistogram

@[expose] public section

/-! Astra 6.2. Inverting the rational congruences and counting the
original point population before primitivity rejection. -/
noncomputable section
namespace RationalPointInverse
open Finset PhysicalRationalHistogram
open scoped Classical

def lift (Q r e v b : ℕ) := (r*b-e*v)/Q

theorem recover {Q q r e v b : ℕ} (s : ZMod q) (qc : Q.Coprime q) (below : e*v≤r*b)
    (large : (e:ZMod Q)*v=(r:ZMod Q)*b)
    (small : (e:ZMod q)*v=((r:ZMod q)-(Q:ZMod q)*s)*b) :
    Q*lift Q r e v b+e*v=r*b ∧ (lift Q r e v b:ZMod q)=s*(b:ZMod q) := by
  have diff : Q∣r*b-e*v := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub below,Nat.cast_mul,Nat.cast_mul,large,sub_self])
  have eq : Q*lift Q r e v b+e*v=r*b := by
    rw [lift,Nat.mul_div_cancel' diff,Nat.sub_add_cancel below]
  refine ⟨eq,?_⟩
  let u := ZMod.unitOfCoprime Q qc
  have non : (Q:ZMod q)*(lift Q r e v b:ZMod q)=(Q:ZMod q)*(s*(b:ZMod q)) := by
    have h := congrArg (fun n : ℕ => (n:ZMod q)) eq
    push_cast at h
    linear_combination h-small
  have c := congrArg (fun t : ZMod q => (↑u⁻¹:ZMod q)*t) non
  have cu : (↑u⁻¹:ZMod q)*(Q:ZMod q)=1 := by
    rw [←ZMod.coe_unitOfCoprime Q qc];exact Units.inv_mul u
  simpa only [←mul_assoc,cu,one_mul] using c

def window (q Q r e : ℕ) (s : ZMod q) (V B : Finset ℕ) :=
  (V ×ˢ B).filter (fun z => (e:ZMod Q)*z.1=(r:ZMod Q)*z.2 ∧
    (e:ZMod q)*z.1=((r:ZMod q)-(Q:ZMod q)*s)*z.2)

def raw (q Q r e cap : ℕ) (s : ZMod q) (V B : Finset ℕ) :=
  ((range (r*cap+1)) ×ˢ B).filter (fun x => let v:=numerator Q r e x
    v∈V ∧ Q*x.1+e*v=r*x.2 ∧ (x.1:ZMod q)=s*(x.2:ZMod q))

theorem exactCount (q Q r e cap : ℕ) (s : ZMod q) (V B : Finset ℕ)
    (qp : 0<Q) (ep : 0<e) (qc : Q.Coprime q) (bmax : ∀b∈B,b≤cap)
    (geo : ∀v∈V,∀b∈B,e*v≤r*b) :
    (raw q Q r e cap s V B).card=(window q Q r e s V B).card := by
  let R := raw q Q r e cap s V B
  let T := window q Q r e s V B
  have maps (x : Pair) (hx : x∈R) : project Q r e x∈T := by
    obtain ⟨xr,xv,n,h⟩ := mem_filter.mp hx
    have m₁ := congrArg (fun a : ℕ => (a:ZMod Q)) n
    have m₂ := congrArg (fun a : ℕ => (a:ZMod q)) n
    push_cast at m₁ m₂
    rw [h] at m₂
    refine mem_filter.mpr ⟨mem_product.mpr ⟨xv,(mem_product.mp xr).2⟩,?_,?_⟩
    · simpa only [project,ZMod.natCast_self,zero_mul,zero_add] using m₁
    · change (e:ZMod q)*(numerator Q r e x:ZMod q)=((r:ZMod q)-(Q:ZMod q)*s)*(x.2:ZMod q)
      linear_combination m₂
  have forward := card_le_card_of_injOn (project Q r e) maps
    (inject qp R (fun _ hx => (mem_filter.mp hx).2.2.1))
  have back (z : Pair) (hz : z∈T) :
      let p : Pair := (lift Q r e z.1 z.2,z.2)
      p∈R ∧ project Q r e p=z := by
    obtain ⟨m,l,k⟩ := mem_filter.mp hz
    obtain ⟨vi,bi⟩ := mem_product.mp m
    have eR := recover s qc (geo _ vi _ bi) l k
    let a := lift Q r e z.1 z.2
    have hsum : Q*a+e*z.1=r*z.2 := eR.1
    have n : r*z.2-Q*a=e*z.1 := by rw [←hsum,Nat.add_sub_cancel_left]
    have v : numerator Q r e (a,z.2)=z.1 := by
      change (r*z.2-Q*a)/e=z.1;rw [n,Nat.mul_div_cancel_left _ ep]
    have am : a≤r*cap := by
      calc
        a ≤ r*z.2-e*z.1 := Nat.div_le_self _ _
        _ ≤ r*z.2 := Nat.sub_le _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (bmax _ bi)
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),bi⟩,?_,?_,eR.2⟩,?_⟩
    · exact v.symm ▸ vi
    · change Q*a+e*numerator Q r e (a,z.2)=_
      rw [v];exact eR.1
    · exact Prod.ext v rfl
  have reverse := card_le_card_of_injOn (fun z : Pair => (lift Q r e z.1 z.2,z.2))
    (fun z hz => (back z hz).1) (fun x hx y hy eq =>
      (back x hx).2.symm.trans ((congrArg (project Q r e) eq).trans (back y hy).2))
  exact Nat.le_antisymm forward reverse

end RationalPointInverse
#print axioms RationalPointInverse.recover
#print axioms RationalPointInverse.exactCount
