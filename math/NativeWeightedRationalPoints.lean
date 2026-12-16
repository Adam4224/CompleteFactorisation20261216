module

public import NativeWeightedRationalSieve
public import RationalPopulationResidual

@[expose] public section

/-! Astra 6.2. Pull the weighted rational energy back to the physical
points and the original clipped offset and prospective-root draws. -/
noncomputable section
namespace NativeWeightedRationalPoints

open Finset PhysicalRationalHistogram RationalPointInverse RationalProjection
open RationalPopulationResidual RationalSampling OriginalRational
open NativeWeightedRationalEnergy
open scoped Classical BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def weighted (A : Finset (ℕ×ℕ)) (w : ℕ→ℝ) := ∑x∈A,w x.2

theorem exactWeights (q Q r e cap : ℕ) (s : ZMod q) (V B : Finset ℕ) (w : ℕ→ℝ)
    (qp : 0<Q) (ep : 0<e) (qc : Q.Coprime q) (bmax : ∀b∈B,b≤cap)
    (geo : ∀v∈V,∀b∈B,e*v≤r*b) :
    weighted (raw q Q r e cap s V B) w=weighted (window q Q r e s V B) w := by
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
  unfold weighted
  refine sum_bij (s:=R) (t:=T) (fun x _=>project Q r e x) maps ?_ ?_ ?_
  · intro x hx y hy eq
    exact inject qp R (fun _ hx => (mem_filter.mp hx).2.2.1) hx hy eq
  · intro z hz
    exact ⟨(lift Q r e z.1 z.2,z.2),(back z hz).1,(back z hz).2⟩
  · intros
    rfl

def fraction (Q q : ℕ) [NeZero Q] (V B : Finset ℕ) (w : ℕ→ℝ)
    (u : (ZMod Q)ˣ×(ZMod q)ˣ) :=
  bucket (V ×ˢ B) (fun z=>(ratio Q q z).2) (fun z=>w z.2) u.2/(Fintype.card (ZMod Q)ˣ:ℝ)

def residual (Q q : ℕ) [NeZero Q] (V B : Finset ℕ) (w : ℕ→ℝ)
    (u : (ZMod Q)ˣ×(ZMod q)ˣ) :=
  bucket (V ×ˢ B) (ratio Q q) (fun z=>w z.2) u-fraction Q q V B w u

theorem exactResidual (q Q r e cap : ℕ) [NeZero Q] [NeZero q] (s : ZMod q) (V B : Finset ℕ) (w : ℕ→ℝ)
    (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (u : (ZMod Q)ˣ×(ZMod q)ˣ)
    (ep : 0<e) (qc : Q.Coprime q) (bmax : ∀b∈B,b≤cap) (geo : ∀v∈V,∀b∈B,e*v≤r*b)
    (iq : (wQ:ZMod Q)*e=1) (il : (wq:ZMod q)*e=1)
    (vc : ∀v∈V,v.Coprime Q ∧ v.Coprime q) (bc : ∀b∈B,b.Coprime Q ∧ b.Coprime q)
    (ue : code Q q wQ wq (r,s)=embed Q q u) :
    weighted (raw q Q r e cap s V B) w-fraction Q q V B w u=residual Q q V B w u := by
  have sets : window q Q r e s V B=(V ×ˢ B).filter (fun z=>ratio Q q z=u) := by
    ext z
    simp only [window,mem_filter]
    apply and_congr_right;intro h
    exact (decode s wQ wq u iq il (vc _ (mem_product.mp h).1) (bc _ (mem_product.mp h).2) ue).symm
  rw [exactWeights q Q r e cap s V B w (NeZero.pos Q) ep qc bmax geo,sets,residual,bucket,←sum_filter]
  rfl

def sampleCost (Q q : ℕ) [NeZero Q] [NeZero q] (V B : Finset ℕ) (w : ℕ→ℝ)
    (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (z : ℕ×ZMod q) :=
  liftCost (embed Q q) (fun u=>(residual Q q V B w u)^2) (code Q q wQ wq z)

theorem sampleCostAt (Q q : ℕ) [NeZero Q] [NeZero q] (V B : Finset ℕ) (w : ℕ→ℝ)
    (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (z : ℕ×ZMod q) (u : (ZMod Q)ˣ×(ZMod q)ˣ)
    (ue : code Q q wQ wq z=embed Q q u) : sampleCost Q q V B w wQ wq z=(residual Q q V B w u)^2 := by
  rw [sampleCost,ue,onImage _ (embed_injective _ _)]

theorem sampleEnergy (Q q : ℕ) [NeZero Q] [NeZero q] (V B : Finset ℕ) (w : ℕ→ℝ)
    (wQ : (ZMod Q)ˣ) (wq Qu : (ZMod q)ˣ) (qu : (Qu:ZMod q)=Q) (rs : Finset ℕ)
    (short : ∀r∈rs,r<Q) (samples : Finset (ℕ×ZMod q)) (inRange : ∀z∈samples,z.1∈rs) :
    (∑z∈samples,sampleCost Q q V B w wQ wq z)≤NativeWeightedRationalSieve.energy q V B w Q := by
  have h := pullback (embed Q q) (fun u=>(residual Q q V B w u)^2) (fun _=>sq_nonneg _)
    samples (code Q q wQ wq) (codeInjective Q q wQ wq Qu qu rs short samples inRange)
  refine h.trans_eq ?_
  rw [NativeWeightedRationalSieve.energy,dif_neg (NeZero.ne Q),NativeWeightedRationalEnergy.markedEnergy,Fintype.sum_prod_type,sum_comm]
  rfl

def exposure (q Q e cap : ℕ) (V B : Finset ℕ) (w : ℕ→ℝ)
    (u : (ZMod Q)ˣ×(ZMod q)ˣ) (t : ℕ×ZMod q) : ℝ :=
  if hx : Q=0 then 0 else
    letI : NeZero Q := ⟨hx⟩
    (weighted (raw q Q t.1 e cap t.2 V B) w-fraction Q q V B w u)^2

theorem integrated (q e cap M lo T : ℕ) [NeZero q] (mpos : 0<M) (ep : 0<e)
    (qs rs V B : Finset ℕ) (w : ℕ→ℝ) (labels : ℕ→Finset (ℕ×ZMod q))
    (wQ : ∀Q : ℕ,(ZMod Q)ˣ) (wq Qu : ℕ→(ZMod q)ˣ)
    (u : ∀Q : ℕ,(ℕ×ZMod q)→(ZMod Q)ˣ×(ZMod q)ˣ)
    (pr : ∀Q∈qs,Q.Prime ∧ lo≤Q ∧ Q≤M ∧ Q.Coprime q)
    (short : ∀Q∈qs,∀r∈rs,r<Q) (size : ∀v∈V,∀b∈B,v*b≤T) (vpos : ∀v∈V,0<v)
    (bp : ∀b∈B,b.Prime ∧ b≤cap)
    (vc : ∀Q∈qs,∀v∈V,v.Coprime Q ∧ v.Coprime q) (bc : ∀Q∈qs,∀b∈B,b.Coprime Q ∧ b.Coprime q)
    (qu : ∀Q∈qs,((Qu Q):ZMod q)=Q) (iq : ∀Q∈qs,((wQ Q):ZMod Q)*e=1) (il : ∀Q∈qs,((wq Q):ZMod q)*e=1)
    (member : ∀Q∈qs,∀t∈labels Q,t.1∈rs)
    (phases : ∀Q∈qs,∀t∈labels Q,code Q q (wQ Q) (wq Q) t=embed Q q (u Q t))
    (geo : ∀Q∈qs,∀t∈labels Q,∀v∈V,∀b∈B,e*v≤t.1*b) :
    (lo:ℝ)*(∑Q∈qs,∑t∈labels Q,exposure q Q e cap V B w (u Q t) t)≤
      ((M:ℝ)^2+4*Real.pi*(T+1))*((T.size:ℝ)*((V.card:ℝ)*(∑b∈B,(w b)^2))) := by
  have next := NativeWeightedRationalSieve.originalEnergy q M lo mpos qs V B w (fun Q hQ=>(pr Q hQ).1)
    (fun Q hQ=>⟨(pr Q hQ).2.1,(pr Q hQ).2.2.1⟩) T size vpos (fun b hb=>(bp b hb).1) vc bc
  apply le_trans _ next
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro Q hQ
  letI : NeZero Q := ⟨(pr Q hQ).1.ne_zero⟩
  have actual (t : ℕ×ZMod q) (ht : t∈labels Q) :
      exposure q Q e cap V B w (u Q t) t=sampleCost Q q V B w (wQ Q) (wq Q) t := by
    unfold exposure
    rw [dif_neg (NeZero.ne Q),sampleCostAt Q q V B w (wQ Q) (wq Q) t (u Q t) (phases Q hQ t ht)]
    rw [exactResidual q Q t.1 e cap t.2 V B w (wQ Q) (wq Q) (u Q t) ep (pr Q hQ).2.2.2
      (fun b hb=>(bp b hb).2) (geo Q hQ t ht) (iq Q hQ) (il Q hQ) (vc Q hQ) (bc Q hQ) (phases Q hQ t ht)]
  exact (sum_congr rfl actual).le.trans (sampleEnergy Q q V B w (wQ Q) (wq Q) (Qu Q) (qu Q hQ)
    rs (short Q hQ) (labels Q) (member Q hQ))

end NativeWeightedRationalPoints
