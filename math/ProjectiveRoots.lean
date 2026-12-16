module

public import RootSystems
public import RootLikelihood
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Coefficient conditioning including the projective point at infinity. -/
open scoped Classical
open Finset
namespace ProjectiveRoots

def leadingOK {K : Type*} {d : ℕ} (lead : Option K) (c : Fin (d+1) → K) : Prop :=
  match lead with
  | none => True
  | some z => c (Fin.last d)=z

def extra {K : Type*} : Option K → ℕ
  | none => 0
  | some _ => 1

def localRows {p d r : ℕ} [Fact p.Prime] (s base mult : Fin r → ZMod p) (lead : Option (ZMod p))
    (c : Fin (d+1) → ZMod p) : Prop :=
  (∀ i,base i + mult i * RootSystems.evaluations s c i = 0) ∧ leadingOK lead c

/-- A finite root and the projective point at infinity impose independent
conditions. The latter fixes the leading coefficient. -/
theorem mixedRootCard {p d r : ℕ} [Fact p.Prime] (s base mult : Fin r → ZMod p)
    (lead : Option (ZMod p)) (hs : Function.Injective s) (hr : r+extra lead≤d+1)
    (hm : ∀ i,mult i≠0) :
    Nat.card {c : Fin (d+1) → ZMod p // localRows s base mult lead c} *
      p^(r+extra lead)=p^(d+1) := by
  classical
  cases lead with
  | none =>
    let eq (c : Fin (d+1) → ZMod p) :
        localRows s base mult none c ↔ ∀ i,base i+mult i*RootSystems.evaluations s c i=0 :=
      ⟨And.left,fun h=>⟨h,True.intro⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]
    exact RootSystems.affineRootCard s hs (by simpa only [extra,Nat.add_zero] using hr) base mult hm
  | some z =>
    let f := fun i => base i+mult i*(z*s i^d)
    let pred (w : Fin d → ZMod p) := ∀ i,f i+mult i*RootSystems.evaluations s w i=0
    let low (c : Fin (d+1) → ZMod p) := fun j : Fin d => c j.castSucc
    have finiteEq (c : Fin (d+1) → ZMod p) (i : Fin r) :
        RootSystems.evaluations s c i =
          RootSystems.evaluations s (low c) i+c (Fin.last d)*s i^d :=
      Fin.sum_univ_castSucc (fun j => c j*s i^(j:ℕ))
    have eq (c : Fin (d+1) → ZMod p) (h : c (Fin.last d)=z) :
        (∀ i,base i+mult i*RootSystems.evaluations s c i=0) ↔ pred (low c) := by
      apply forall_congr'
      intro i
      rw [finiteEq,h]
      dsimp only [f]
      ring_nf
    let e : {c : Fin (d+1) → ZMod p // localRows s base mult (some z) c} ≃
        {w : Fin d → ZMod p // pred w} := {
      toFun := fun c => ⟨low c.1,(eq c.1 c.2.2).mp c.2.1⟩
      invFun := fun w => ⟨Fin.snoc (α:=fun _=>ZMod p) w.1 z,
        (eq _ (Fin.snoc_last _ _)).mpr (by simpa only [low,Fin.snoc_castSucc] using w.2),
        Fin.snoc_last _ _⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · change Fin.snoc (α:=fun _=>ZMod p) (low c.1) z (Fin.last d)=_
          rw [Fin.snoc_last]; exact c.2.2.symm
        · change Fin.snoc (α:=fun _=>ZMod p) (low c.1) z k.castSucc=_
          rw [Fin.snoc_castSucc]
      right_inv := fun w => by
        apply Subtype.ext
        funext i
        change Fin.snoc (α:=fun _=>ZMod p) w.1 z i.castSucc=_
        rw [Fin.snoc_castSucc] }
    rw [Nat.card_congr e]
    have res := RootSystems.affineRootCard s hs (show r≤d by dsimp only [extra] at hr; omega) f mult hm
    change Nat.card {w : Fin d → ZMod p // pred w} * p^(r+1)=p^(d+1)
    rw [pow_succ,pow_succ,← Nat.mul_assoc]
    exact congrArg (fun z => z*p) res


def homogeneous {K : Type*} [Semiring K] {d : ℕ} (c : Fin (d+1) → K) (a b : K) : K :=
  ∑ j : Fin (d+1),c j*a^(j:ℕ)*b^(d-(j:ℕ))

theorem finiteValue {K : Type*} [Field K] {d : ℕ} (c : Fin (d+1) → K) (a b : K) (hb : b≠0) :
    homogeneous c a b=b^d*∑ j : Fin (d+1),c j*(a/b)^(j:ℕ) := by
  rw [homogeneous,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (j:ℕ)≤d := by omega
  have h := congrArg (fun n : ℕ => b^n) (Nat.sub_add_cancel hj)
  change b^(d-(j:ℕ)+(j:ℕ))=b^d at h
  rw [pow_add] at h
  rw [div_pow,←h]
  field_simp

theorem infinityValue {K : Type*} [Field K] {d : ℕ} (c : Fin (d+1) → K) (a : K) :
    homogeneous c a 0=c (Fin.last d)*a^d := by
  rw [homogeneous,Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro j _ hj
    have lt : (j:ℕ)<d := by
      have neq : (j:ℕ)≠d := fun h => hj (Fin.ext h)
      omega
    simp only [zero_pow (show d-(j:ℕ)≠0 by omega),mul_zero]
  · simp

/-- The coefficient sphere cut out by *all* prescribed prime equations,
including a leading equation at each prime if required. -/
noncomputable def compatibleSet {ι : Type*} [Fintype ι] (d : ℕ) (p r : ι → ℕ)
    (prime : ∀ i,Fact (p i).Prime) (cp : Pairwise fun i j=>(p i).Coprime (p j))
    (s base mult : (i : ι) → Fin (r i) → ZMod (p i)) (lead : (i : ι) → Option (ZMod (p i))) : Finset (Fin (d+1) → ZMod (∏ i,p i)) := by
  classical
  letI : NeZero (∏ i,p i) := ⟨(Finset.prod_pos (fun i _ => (prime i).out.pos)).ne'⟩
  exact Finset.univ.filter (fun c : Fin (d+1) → ZMod (∏ i,p i) => ∀ i,
    @localRows (p i) d (r i) (prime i) (s i) (base i) (mult i) (lead i)
      (RootSystems.crtCoordinates p cp (d+1) c i))

theorem mixedCRT {ι : Type*} [Fintype ι] (d : ℕ) (p r : ι → ℕ)
    (prime : ∀ i,Fact (p i).Prime) (cp : Pairwise fun i j=>(p i).Coprime (p j))
    (s base mult : (i : ι) → Fin (r i) → ZMod (p i)) (lead : (i : ι) → Option (ZMod (p i)))
    (hs : ∀ i,Function.Injective (s i)) (hr : ∀ i,r i+extra (lead i)≤d+1) (hm : ∀ i j,mult i j≠0) :
    (compatibleSet d p r prime cp s base mult lead).card*(∏ i,p i^(r i+extra (lead i)))=(∏ i,p i)^(d+1) := by
  classical
  letI : NeZero (∏ i,p i) := ⟨(Finset.prod_pos (fun i _ => (prime i).out.pos)).ne'⟩
  let good (i : ι) (w : Fin (d+1) → ZMod (p i)) :=
    @localRows (p i) d (r i) (prime i) (s i) (base i) (mult i) (lead i) w
  let ec := RootSystems.crtCoordinates p cp (d+1)
  let equiv : {v // ∀ i,good i (ec v i)} ≃ ((i:ι)→{w //good i w}) :=
    (ec.subtypeEquiv (fun _ => Iff.rfl)).trans Equiv.subtypePiEquivPi
  have cc : (compatibleSet d p r prime cp s base mult lead).card=Nat.card {v // ∀ i,good i (ec v i)} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  rw [cc,Nat.card_congr equiv,Nat.card_pi,← Finset.prod_mul_distrib,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  letI := prime i
  exact mixedRootCard (s i) (base i) (mult i) (lead i) (hs i) (hr i) (hm i)

theorem mixedProbability {ι : Type*} [Fintype ι] (d : ℕ) (p r : ι → ℕ)
    (prime : ∀ i,Fact (p i).Prime) (cp : Pairwise fun i j=>(p i).Coprime (p j))
    (s base mult : (i : ι) → Fin (r i) → ZMod (p i)) (lead : (i : ι) → Option (ZMod (p i)))
    (hs : ∀ i,Function.Injective (s i)) (hr : ∀ i,r i+extra (lead i)≤d+1) (hm : ∀ i j,mult i j≠0)
    (sigma : ℝ) (positive : 0<sigma) (small : GaussianFibres.thetaError (sigma/(∏ i,p i:ℕ))<1) :
    let index := ∏ i,p i^(r i+extra (lead i))
    let S := compatibleSet d p r prime cp s base mult lead
    let e := GaussianFibres.thetaError (sigma/(∏ i,p i:ℕ))
    let mass := ∑ c ∈ S,∏ j,RootLikelihood.probability sigma (c j)
    ((1-e)/(1+e))^(d+1) ≤ (index:ℝ)*mass ∧ (index:ℝ)*mass ≤ ((1+e)/(1-e))^(d+1) :=
  RootLikelihood.systemProbability (Finset.prod_pos (fun i _ => (prime i).out.pos)) sigma positive small _ _
    (mixedCRT d p r prime cp s base mult lead hs hr hm)

#print axioms mixedProbability
#print axioms finiteValue
#print axioms infinityValue

#print axioms mixedRootCard
end ProjectiveRoots
