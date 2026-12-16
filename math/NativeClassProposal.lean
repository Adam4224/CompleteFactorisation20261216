module

public import LiteralProposalSupport
public import CarriedCoefficientLength

@[expose] public section

/-! Astra 6.2. Integrate the actual CRT root phase over the carried
coefficient sampler. Dependence on the prime lists and their order is
retained throughout. -/
noncomputable section
namespace NativeClassProposal
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open KalaiBinaryClassCursor (Limits)
open LiteralRectangleFront (Packed)
open LiteralProposalFront (Datum)
open KalaiClassLaw
open CarriedCoefficientLength
open scoped Classical

def root (N : ℕ) (L : Limits) (p : Packed) :=
  KalaiCarriedFactors.runFactored N p.1.values p.2.1.values p.2.2.1.values
    p.1.valid p.2.1.valid p.2.2.1.valid L.blocks L.trials

private theorem atom (N K : ℕ) (L : Limits) (p : Packed) (maxCap : cap N≤2^K) :
    ∃r, fits r (root N L p) ∧ ∀x : Reduced N,
      let u:ℝ:=if value p=x.a then 1/((4*KalaiDyadicProposal.multiplicity x.a:ℕ):ℝ) else 0
      LiteralRootPhase.debit L.blocks L.trials K*u≤r.mean (hit x) ∧ r.mean (hit x)≤u := by
  obtain ⟨t,h,all⟩:=LiteralRootPhase.native N L.blocks L.trials (primes p) (cop p)
  refine ⟨t,h,fun x=>?_⟩
  have B:=all x
  dsimp only at B ⊢
  rw [KalaiLocalRootCRT.carried_weight _ (cop p),product] at B
  by_cases eq : value p=x.a
  · simp only [eq,if_pos] at B ⊢
    have sz : value p≤2^K := eq ▸ (Nat.le_sqrt.mpr (by simpa only [pow_two] using x.leading_square_bound)).trans maxCap
    exact ⟨(mul_le_mul_of_nonneg_right (debit (b:=L.blocks) (t:=L.trials) (bound p K sz)) (by positivity)).trans B.1,B.2⟩
  · simpa only [if_neg eq,mul_zero] using B

private theorem join_native (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (L : Limits) :
    KalaiBinaryClassCursor.propose rh grh N L=
    KalaiBinaryClassCursor.bind (LiteralProposalFront.native rh grh (Nat.clog 2 (cap N)) L)
      (fun p=>root N L p.2) := by
  let K:=Nat.clog 2 (cap N)
  unfold KalaiBinaryClassCursor.propose LiteralProposalFront.native
  funext w
  cases hc : KalaiBinaryClassCursor.label K L.blocks w with
  | mk ij tail=>
    change (KalaiBinaryClassCursor.bind (KalaiBinaryClassCursor.label K L.blocks) _ w)=_
    simp only [KalaiBinaryClassCursor.bind,hc,show KalaiBinaryClassCursor.label (Nat.clog 2 (cap N)) L.blocks w=(ij,tail) from hc]
    cases ij with
    | none=>rfl
    | some c=>
      dsimp only
      rw [LiteralRectangleFront.into_roots]
      cases hp : LiteralRectangleFront.native rh grh K c.1 c.2 L tail with
      | mk z rest=>cases z <;> simp only [KalaiBinaryClassCursor.bind,hp,show LiteralRectangleFront.native rh grh (Nat.clog 2 (cap N)) c.1 c.2 L tail=_ from hp,Option.map,root]

private theorem mono (r : Reader α) (f g : α→ℝ) (ineq : ∀x,f x≤g x) : r.mean f≤r.mean g := by
  induction r with
  | done x=>exact ineq x
  | draw _ _ l u=>exact div_le_div_of_nonneg_right (add_le_add l u) (by norm_num)

theorem native (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (L : Limits) :
    let K:=Nat.clog 2 (cap N)
    let s:=LiteralProposalFront.reader K L
    ∃r, fits r (KalaiBinaryClassCursor.propose rh grh N L) ∧ ∀x : Reduced N,
      let W:ℝ:=((4*KalaiDyadicProposal.multiplicity x.a:ℕ):ℝ)
      let mass:=s.mean (LiteralProposalSupport.leading x.a)
      mass*(LiteralRootPhase.debit L.blocks L.trials K/W)≤r.mean (hit x) ∧ r.mean (hit x)≤mass*(1/W) := by
  let K:=Nat.clog 2 (cap N)
  let s:=LiteralProposalFront.reader K L
  have capK : cap N≤2^K := Nat.le_pow_clog (by decide) _
  choose f agree law using fun p=>atom N K L p capK
  let k:=fun d : Datum=>f d.2
  refine ⟨FairRectangleLaw.next s k,?_,fun x=>?_⟩
  · rw [join_native]
    exact LiteralProposalFront.optional (LiteralProposalFront.connected rh grh K L) fun z=>agree z.2
  · let W:ℝ:=((4*KalaiDyadicProposal.multiplicity x.a:ℕ):ℝ)
    let Lw:=LiteralRootPhase.debit L.blocks L.trials K
    let score:=LiteralProposalSupport.leading x.a
    change s.mean score*(Lw/W)≤(FairRectangleLaw.next s k).mean (hit x) ∧
      (FairRectangleLaw.next s k).mean (hit x)≤s.mean score*(1/W)
    rw [FairRectangleLaw.next,mean_bind,←mean_mul,←mean_mul]
    have at_leaf (y : Option Datum) : score y*(Lw/W)≤(y.elim (.done none) k).mean (hit x) ∧
         (y.elim (.done none) k).mean (hit x)≤score y*(1/W) := by
      cases y with
      | none=>simp [score,LiteralProposalSupport.leading,hit,mean]
      | some d=>
        have law':=law d.2 x
        change Lw*(if value d.2=x.a then 1/W else 0)≤(f d.2).mean (hit x) ∧
              (f d.2).mean (hit x)≤(if value d.2=x.a then 1/W else 0) at law'
        have sh : score (some d)=(if value d.2=x.a then (1:ℝ) else 0) := by
          simp only [score,LiteralProposalSupport.leading,hit,Option.map,Option.some.injEq,RectangleAddresses.value,LiteralProposalFront.coords,CarriedCoefficientLength.value]
          exact ite_cond_congr rfl
        rw [sh]
        change (if value d.2=x.a then (1:ℝ) else 0)*(Lw/W)≤(f d.2).mean (hit x) ∧
               (f d.2).mean (hit x)≤(if value d.2=x.a then (1:ℝ) else 0)*(1/W)
        by_cases eq : value d.2=x.a <;> simpa only [eq,if_false,if_true,one_mul,zero_mul,mul_zero,mul_one_div,zero_div] using law'
    exact ⟨mono _ _ _ (fun y=>(at_leaf y).1),mono _ _ _ (fun y=>(at_leaf y).2)⟩

end NativeClassProposal
set_option linter.hashCommand false in
#print axioms NativeClassProposal.native
