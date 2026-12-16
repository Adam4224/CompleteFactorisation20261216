module

public import EllipticGaussStabilizers
public import EllipticGaussRootForms

@[expose] public section

/-! Astra 6.2. The exact finite root count is the properly weighted count of
primitive representations across the checked reduced forms. -/

noncomputable section
namespace EllipticGaussRepresentations
open EllipticReducedKronecker EllipticGaussReduction EllipticGaussStabilizers EllipticGaussRootForms
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 4100000

def Primitive (q : Form) (n : ℤ) :=
  {xy : ℤ×ℤ // Int.gcd xy.1 xy.2=1 ∧ value q xy.1 xy.2=n}

def Raw (Δ n : ℤ) := Σ q : ↥(finiteForms Δ),Primitive q.val n

def chosen (q : Form) {n : ℤ} (w : Primitive q n) : Basis :=
  canonical q (bezoutBasis w.2.1)

theorem chosenFirst (q : Form) {n : ℤ} (w : Primitive q n) :
    ((chosen q w).x,(chosen q w).y)=w.1 := rfl

theorem chosenValue (q : Form) {n : ℤ} (w : Primitive q n) :
    value q (chosen q w).x (chosen q w).y=n := w.2.2

def rootOf {Δ n : ℤ} (n0 : 0<n) (w : Raw Δ n) : Root Δ n :=
  residue n0 (membership.mp w.1.2).1 (bezoutBasis w.2.2.1) w.2.2.2

theorem chosenRoot {Δ n : ℤ} (n0 : 0<n) (w : Raw Δ n) :
    changeForm w.1.1 (chosen w.1.1 w.2)=rootForm (rootOf n0 w) :=
  rootMap n0 (membership.mp w.1.2).1 (bezoutBasis w.2.2.1) w.2.2.2

def atColumn {Δ n : ℤ} (q : ↥(finiteForms Δ)) (B : Basis) (v : value q.1 B.x B.y=n) :
    Raw Δ n := ⟨q,⟨(B.x,B.y),gcdFirst B,v⟩⟩

private theorem intervalResidue {n b b' k : ℤ} (n0 : 0<n) (lb : 0≤b) (ub : b<2*n)
    (lb' : 0≤b') (ub' : b'<2*n) (relation : b'=b+2*n*k) : b'=b := by
  rcases lt_trichotomy k 0 with h|h|h
  · have t : k≤ -1 := by omega
    have m := mul_le_mul_of_nonneg_left t (by omega : 0≤2*n)
    nlinarith only [m,ub,lb',relation]
  · simpa only [h,mul_zero,add_zero] using relation
  · have t : 1≤k := by omega
    have m := mul_le_mul_of_nonneg_left t (by omega : 0≤2*n)
    nlinarith only [m,lb,ub',relation]

theorem atColumnRoot {Δ n : ℤ} (n0 : 0<n) {r : Root Δ n}
    (q : ↥(finiteForms Δ)) (B : Basis) (v : value q.1 B.x B.y=n)
    (b : changeForm q.1 B=rootForm r) :
    rootOf n0 (atColumn q B v)=r := by
  let w := atColumn q B v
  let C := chosen q.1 w.2
  have x : C.x=B.x := rfl
  have y : C.y=B.y := rfl
  obtain ⟨k,s⟩ := secondCompletion B C x y
  have cEq : cross q.1 C=(rootOf n0 w).1 := by
    exact congrArg (fun f : Form=>f.2.1) (chosenRoot n0 w)
  have bEq : cross q.1 B=r.1 := congrArg (fun f : Form=>f.2.1) b
  rw [s,crossShear,v,bEq] at cEq
  exact Subtype.ext (intervalResidue n0 r.2.1 r.2.2.1 (rootOf n0 w).2.1
    (rootOf n0 w).2.2.1 cEq.symm)

def AtRoot {Δ n : ℤ} (n0 : 0<n) (r : Root Δ n) :=
  {w : Raw Δ n // rootOf n0 w=r}

def centre {Δ n : ℤ} (neg : Δ<0) (n0 : 0<n) (r : Root Δ n) :
    {q : ↥(finiteForms Δ) × Basis // changeForm q.1.val q.2=rootForm r} := by
  apply Classical.choice
  obtain ⟨q,B,hq,mapped⟩ := rootFibre neg n0 r
  exact ⟨⟨(⟨q,hq⟩,B),mapped⟩⟩

/-- Each root fibre lies over a single reduced form and is in bijection with
its full proper stabilizer. Primitive vectors, rather than arbitrary second
columns, index the fibre. -/
def rootOrbit {Δ n : ℤ} (neg : Δ<0) (n0 : 0<n) (r : Root Δ n) :
    Auto (centre neg n0 r).1.1.1 ≃ AtRoot n0 r := by
  let q := (centre neg n0 r).1.1
  let B := (centre neg n0 r).1.2
  have br : changeForm q.1 B=rootForm r := (centre neg n0 r).2
  let act (g : Auto q.1) := comp g.1 B
  have eq (g : Auto q.1) : changeForm q.1 (act g)=rootForm r := by
    rw [show act g=comp g.1 B from rfl,←act_comp,g.2,br]
  have ve (g : Auto q.1) : value q.1 (act g).x (act g).y=n := congrArg Prod.fst (eq g)
  let push (g : Auto q.1) : AtRoot n0 r :=
    ⟨atColumn q (act g) (ve g),atColumnRoot n0 q _ (ve g) (eq g)⟩
  apply Equiv.ofBijective push
  constructor
  · intro g h e
    have exy : ((act h).x,(act h).y)=((act g).x,(act g).y) := by
      have two := congrArg (fun w : AtRoot n0 r=>w.1.2.1) e.symm
      exact two
    have crossE : cross q.1 (act h)=cross q.1 (act g) := by
      have f := congrArg (fun a : Form=>a.2.1) ((eq h).trans (eq g).symm)
      exact f
    have actEq := sameFirst (by rw [ve]; exact n0) (congrArg Prod.fst exy) (congrArg Prod.snd exy) crossE
    have invEq := congrArg (fun a=>comp a (inverse B)) actEq
    change comp (comp h.1 B) (inverse B)=comp (comp g.1 B) (inverse B) at invEq
    simp only [comp_assoc,inv_right,id_right] at invEq
    exact Subtype.ext invEq.symm
  · rintro ⟨⟨f,w⟩,rwf⟩
    let C := chosen f.1 w
    have Cf : changeForm f.1 C=rootForm r := (chosenRoot n0 ⟨f,w⟩).trans (congrArg rootForm rwf)
    have qf : q=f := Subtype.ext (uniqueRootFibre B C q.2 f.2 br Cf)
    subst f
    have e : changeForm q.1 (comp C (inverse B))=q.1 := by
      rw [←act_comp,Cf,←br,act_inv]
    let A : Auto q.1 := ⟨comp C (inverse B),e⟩
    have actA : act A=C := by
      change comp (comp C (inverse B)) B=C
      rw [comp_assoc,inv_left,id_right]
    refine ⟨A,Subtype.ext ?_⟩
    change atColumn q (act A) (ve A)=⟨q,w⟩
    apply congrArg (Sigma.mk q)
    apply Subtype.ext
    exact (congrArg (fun Z : Basis=>(Z.x,Z.y)) actA).trans (chosenFirst q.1 w)

theorem sameForm {Δ n : ℤ} (neg : Δ<0) (n0 : 0<n) (r : Root Δ n)
    (v : AtRoot n0 r) : v.1.1=(centre neg n0 r).1.1 := by
  have ev : changeForm v.1.1.1 (chosen v.1.1.1 v.1.2)=rootForm r :=
    (chosenRoot n0 v.1).trans (congrArg rootForm v.2)
  exact Subtype.ext (uniqueRootFibre _ _ v.1.1.2 (centre neg n0 r).1.1.2 ev (centre neg n0 r).2)

instance {Δ n : ℤ} : Finite (Root Δ n) := by
  apply Finite.of_injective (fun b : Root Δ n=>(⟨b.1,mem_Ico.mpr ⟨b.2.1,b.2.2.1⟩⟩ : ↥(Ico 0 (2*n))))
  intro a b e
  exact Subtype.ext (congrArg (fun w : ↥(Ico 0 (2*n))=>w.1) e)

theorem atRootFinite {Δ n : ℤ} (neg : Δ<0) (n0 : 0<n) (r : Root Δ n) : Finite (AtRoot n0 r) := by
  let q := (centre neg n0 r).1.1
  let p := properColumns (membership.mp q.2)
  exact Finite.of_equiv _ (p.symm.trans (rootOrbit neg n0 r))

def partition {Δ n : ℤ} (n0 : 0<n) : Raw Δ n ≃ Σ r : Root Δ n,AtRoot n0 r where
  toFun w := ⟨rootOf n0 w,⟨w,rfl⟩⟩
  invFun w := w.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨r,⟨w,e⟩⟩
    subst r
    rfl

theorem rawFinite {Δ n : ℤ} (neg : Δ<0) (n0 : 0<n) : Finite (Raw Δ n) := by
  letI (r : Root Δ n) : Finite (AtRoot n0 r) := atRootFinite neg n0 r
  exact Finite.of_equiv _ (partition n0).symm

theorem primitiveFinite {Δ n : ℤ} (neg : Δ<0) (n0 : 0<n) (q : ↥(finiteForms Δ)) :
    Finite (Primitive q.1 n) := by
  letI : Finite (Σ q : ↥(finiteForms Δ),Primitive q.1 n) := rawFinite neg n0
  apply Finite.of_injective (fun w : Primitive q.1 n=>(⟨q,w⟩ : Raw Δ n))
  intro a b e
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

theorem exactWeighted {Δ n : ℤ} (neg : Δ<0) (n0 : 0<n) :
    (Nat.card (Root Δ n):ℚ)=
      ∑q : ↥(finiteForms Δ),weight q.1*(Nat.card (Primitive q.1 n):ℚ) := by
  letI : Fintype (Root Δ n) := Fintype.ofFinite _
  letI (r : Root Δ n) : Finite (AtRoot n0 r) := atRootFinite neg n0 r
  letI (r : Root Δ n) : Fintype (AtRoot n0 r) := Fintype.ofFinite _
  letI (q : ↥(finiteForms Δ)) : Finite (Primitive q.1 n) := primitiveFinite neg n0 q
  letI (q : ↥(finiteForms Δ)) : Fintype (Primitive q.1 n) := Fintype.ofFinite _
  letI : Fintype (Raw Δ n) := inferInstanceAs (Fintype (Σ q : ↥(finiteForms Δ),Primitive q.1 n))
  have sums (r : Root Δ n) :
      ∑w : AtRoot n0 r,weight w.1.1.1=1 := by
    let q := (centre neg n0 r).1.1
    have c := Nat.card_congr (rootOrbit neg n0 r)
    have nc : Nat.card (Auto q.1)≠0 := by
      have : Nonempty (Auto q.1) := ⟨⟨identity,act_id _⟩⟩
      letI : Finite (Auto q.1) := Finite.of_equiv _ (properColumns (membership.mp q.2)).symm
      exact Nat.card_pos.ne'
    have same (w : AtRoot n0 r) : weight w.1.1.1=weight q.1 :=
      congrArg (fun q : ↥(finiteForms Δ)=>weight q.1) (sameForm neg n0 r w)
    simp_rw [same]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,←Nat.card_eq_fintype_card,←c,
      exactWeights (membership.mp q.2)]
    exact mul_one_div_cancel (by exact_mod_cast nc)
  calc
    _ = ∑_r : Root Δ n,(1:ℚ) := by simp [Nat.card_eq_fintype_card]
    _ = ∑r : Root Δ n,∑w : AtRoot n0 r,weight w.1.1.1 :=
      sum_congr rfl (fun r _=>(sums r).symm)
    _ = ∑w : (Σ r : Root Δ n,AtRoot n0 r),weight w.2.1.1.1 := by rw [←Finset.univ_sigma_univ,Finset.sum_sigma]
    _ = ∑w : Raw Δ n,weight w.1.1 := (Equiv.sum_comp (partition (Δ:=Δ) n0) _).symm
    _ = _ := by
      change (∑w : (Σ q : ↥(finiteForms Δ),Primitive q.1 n),weight w.1.1)=_
      rw [←Finset.univ_sigma_univ,Finset.sum_sigma]
      apply sum_congr rfl
      intro q _
      simp [Nat.card_eq_fintype_card,mul_comm]

end EllipticGaussRepresentations

#print axioms EllipticGaussRepresentations.rootOrbit
#print axioms EllipticGaussRepresentations.exactWeighted
