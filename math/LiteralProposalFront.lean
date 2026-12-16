module

public import LiteralRectangleLabel
public import TypedRectangleFront
public import RectangleAddresses

@[expose] public section

/-! Astra 6.2. Keep the selected rectangle and carried prime lists on the
same fair cursor. Each one-based address has its measured finite mass. -/
noncomputable section
namespace LiteralProposalFront
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open KalaiBinaryClassCursor (Limits)
open LiteralRectangleFront (Packed erase)
open KalaiDyadicProposal FairRectangleLaw
open RectangleAddresses (Address)
open scoped Classical

abbrev Datum := (ℕ×ℕ) × Packed

def coords (w : Datum) : Address :=
  ⟨w.1.1,w.1.2,w.2.1.values.prod,w.2.2.1.values.prod,w.2.2.2.1.values.prod,w.2.2.2.2+1⟩

def reader (K : ℕ) (L : Limits) : Reader (Option Datum) :=
  next (LiteralRectangleLabel.draw K L.blocks) fun ij=>
    mapped (TypedRectangleFront.reader K ij.1 ij.2 L) (Option.map fun p=>(ij,p))

def native (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K : ℕ) (L : Limits) :
    KalaiBinaryClassCursor.Cursor Datum :=
  KalaiBinaryClassCursor.bind (KalaiBinaryClassCursor.label K L.blocks) fun ij w=>
    let p:=LiteralRectangleFront.native rh grh K ij.1 ij.2 L w
    (p.1.map (fun v=>(ij,v)),p.2)

theorem optional {r : Reader (Option α)} {c : KalaiBinaryClassCursor.Cursor α} (h : fits r c)
    {f : α→Reader (Option β)} {q : α→KalaiBinaryClassCursor.Cursor β} (more : ∀x,fits (f x) (q x)) :
    fits (next r f) (KalaiBinaryClassCursor.bind c q) := by
  have eq : KalaiBinaryClassCursor.bind c q=chain c (fun z=>z.elim (pureValue none) q) := by
    funext w;cases hc : c w with | mk z v=>cases z <;> simp [KalaiBinaryClassCursor.bind,chain,pureValue,hc]
  rw [eq];apply bind_fits r c h
  intro z;cases z with
  | none=>exact pure_fits _
  | some x=>exact more x

theorem connected (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K : ℕ) (L : Limits) :
    fits (reader K L) (native rh grh K L) :=
  optional (LiteralRectangleLabel.native _ _) fun ij=>map_fits (TypedRectangleFront.native rh grh K ij.1 ij.2 L) _

def score (z : Address) (y : Option Datum) := hit z (y.map coords)

theorem atom (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K : ℕ) (L : Limits)
    (z : Address) (valid : RectangleAddresses.valid K z) :
    (reader K L).mean (score z)=
     KalaiFactoredBits.cappedIndexMass (labels K).card L.blocks *
      ((lists (2^z.i) (bandUpper z.i) L).mean (FairFactoredInterval.hit z.d) *
       ((lists (2^z.j) (bandUpper z.j) L).mean (FairFactoredInterval.hit z.u) *
        ((lists 1 (2^(K-2*z.i-z.j)) L).mean (FairFactoredInterval.hit z.v) *
         KalaiFactoredBits.cappedIndexMass (2^(z.i+1)) L.blocks))) := by
  obtain ⟨i,j,d,u,v,b⟩:=z
  obtain ⟨hK,_,hd,_,_,_,_,hb,keep⟩:=valid
  dsimp only at *
  have step : b-1+1=b := by omega
  have off : b-1<2^(i+1) := by omega
  let target : Address:=⟨i,j,d,u,v,b⟩
  let cost:=pay d u v (b-1)
  let P:=(front K i j L).mean cost
  have seen (ij : ℕ×ℕ) (w : Option Packed) :
      score target (w.map fun x=>(ij,x))=if ij=(i,j) then cost (w.map erase) else 0 := by
    obtain ⟨k,l⟩:=ij
    cases w with
    | none=>simp [score,hit,cost,pay]
    | some p=>
      obtain ⟨D,U,V,a⟩:=p
      simp only [score,hit,target,Option.map,Option.some.injEq,coords,RectangleAddresses.Address.mk.injEq,
        cost,erase,pay,Prod.mk.injEq]
      have e : a+1=b ↔ a=b-1 := by omega
      by_cases lab : k=i ∧ l=j
      · obtain ⟨rfl,rfl⟩:=lab
        simp [e]
      · exact (if_neg (fun all=>lab ⟨all.1,all.2.1⟩)).trans (if_neg lab).symm
  have tag (ij : ℕ×ℕ) :
      (mapped (TypedRectangleFront.reader K ij.1 ij.2 L) (Option.map fun x=>(ij,x))).mean (score target)=
        hit (i,j) (some ij)*P := by
    rw [map_mean];simp_rw [seen]
    by_cases eq : ij=(i,j)
    · subst ij;simp only [if_pos rfl,hit,Option.some.injEq,if_true,one_mul]
      exact TypedRectangleFront.same rh grh K i j L cost
    · simp [eq,hit,mean_const]
  change (reader K L).mean (score target)=_
  rw [reader,next,mean_bind]
  have transfer (y : Option (ℕ×ℕ)) :
      (y.elim (.done none) (fun ij=>mapped (TypedRectangleFront.reader K ij.1 ij.2 L) (Option.map fun x=>(ij,x)))).mean (score target)=hit (i,j) y*P := by
    cases y with
    | none=>simp [mean,score,hit]
    | some ij=>exact tag ij
  simp_rw [transfer];rw [mean_mul,LiteralRectangleLabel.atom _ _ _ (mem_labels.mpr hK)]
  exact congrArg (_ * ·) (FairRectangleLaw.atom K i j L d u v (b-1) off (step ▸ keep))

end LiteralProposalFront
set_option linter.hashCommand false in
#print axioms LiteralProposalFront.atom
