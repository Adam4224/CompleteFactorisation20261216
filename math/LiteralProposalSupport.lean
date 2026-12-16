module

public import LiteralProposalFront
public import CappedIntervalSupport

@[expose] public section

/-! Astra 6.2. Every value returned by the actual numerical prefix is a
legal address. This includes the support needed to sum all addresses of
one coefficient without losing mass to an unlisted value. -/
noncomputable section
namespace LiteralProposalSupport
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open UniformRecursiveProgram CappedIntervalSupport
open KalaiBinaryClassCursor (Limits)
open FairRectangleLaw FairFactoredInterval
open LiteralProposalFront RectangleAddresses
open scoped Classical BigOperators

def allowed (P : α→Prop) (z : Option α) : Prop := z.elim True P

theorem next_all {r : Reader (Option α)} {P : α→Prop} {Q : β→Prop}
    (h : Every (allowed P) r) (f : α→Reader (Option β)) (ok : ∀a,P a→Every (allowed Q) (f a)) :
    Every (allowed Q) (next r f) := by
  apply bind_all _ _ h;intro z hz
  cases z with | none=>trivial | some a=>exact ok a hz

theorem lists_all (l u : ℕ) (L : Limits) :
    Every (allowed (fun fs : List ℕ=>fs.prod∈Finset.Icc l u)) (lists l u L) := by
  let r:=trial l u L.blocks L.chain
  have first : Every (allowed (fun fs : List ℕ=>fs.prod∈Finset.Icc l u)) r := by
    apply bind_all _ _ (retained u L.blocks L.chain);intro z hz
    cases z with
    | none=>trivial
    | some xs=>
      change allowed _ (restrict l (some xs))
      by_cases good : l≤xs.prod
      · simp only [restrict,Option.bind_some,if_pos good,allowed,Option.elim,Finset.mem_Icc]
        exact ⟨good,by simpa [under] using hz⟩
      · simp [restrict,good,allowed]
  change Every _ (trials r L.inner)
  generalize L.inner=n
  induction n with
  | zero=>trivial
  | succ n ih=>
    apply bind_all _ _ first;intro z hz
    cases z with | none=>exact ih | some x=>exact hz

def numeric (i j : ℕ) (x : Point) : Address := ⟨i,j,x.1.prod,x.2.1.prod,x.2.2.1.prod,x.2.2.2+1⟩

theorem front_all (K i j : ℕ) (L : Limits) (budget : 2*i+j≤K) :
    Every (allowed (fun x=>valid K (numeric i j x))) (front K i j L) := by
  unfold front
  apply next_all (lists_all _ _ _);intro d hd
  apply next_all (lists_all _ _ _);intro u hu
  apply next_all (lists_all _ _ _);intro v hv
  unfold next
  apply any_bind;intro z
  cases z with
  | none=>trivial
  | some b=>
    dsimp only [Option.elim]
    by_cases keep : b+1≤d.prod
    · rw [if_pos keep]
      obtain ⟨dl,du⟩:=Finset.mem_Icc.mp hd
      obtain ⟨ul,uu⟩:=Finset.mem_Icc.mp hu
      obtain ⟨vl,vu⟩:=Finset.mem_Icc.mp hv
      unfold KalaiDyadicProposal.bandUpper at du uu
      have dp : 0<(2:ℕ)^(i+1) := by positivity
      have up : 0<(2:ℕ)^(j+1) := by positivity
      have dlim : d.prod<2^(i+1) := by omega
      have ulim : u.prod<2^(j+1) := by omega
      exact ⟨budget,dl,dlim,ul,ulim,vl,vu,Nat.succ_pos b,keep⟩
    · rw [if_neg keep];trivial

theorem labels_all (K b : ℕ) : Every (allowed (fun ij : ℕ×ℕ=>2*ij.1+ij.2≤K)) (LiteralRectangleLabel.draw K b) := by
  unfold LiteralRectangleLabel.draw mapped
  apply any_bind;intro z;cases z with
  | none=>trivial
  | some n=>
    change allowed _ ((KalaiBinaryClassCursor.rectangles K)[n]?)
    cases e : (KalaiBinaryClassCursor.rectangles K)[n]? with
    | none=>trivial
    | some ij=>exact KalaiBinaryClassCursor.legal.mp (List.mem_of_getElem? e)

theorem every (K : ℕ) (L : Limits) : Every (allowed (fun w=>valid K (coords w))) (reader K L) := by
  apply next_all (labels_all _ _);intro ij good
  unfold TypedRectangleFront.reader mapped
  apply bind_all (P:=allowed (fun p=>valid K (numeric ij.1 ij.2 (LiteralRectangleFront.erase p))))
  · apply bind_all _ _ (front_all K ij.1 ij.2 L good)
    intro z hz;cases z with
    | none=>trivial
    | some x=>
      change allowed (fun p=>valid K (numeric ij.1 ij.2 (LiteralRectangleFront.erase p))) (TypedRectangleFront.restore x)
      unfold TypedRectangleFront.restore
      split
      · exact hz
      · trivial
  · intro z hz;cases z with | none=>trivial | some p=>exact hz

def leading (a : ℕ) (w : Option Datum) := FairCursorProduct.hit a (w.map fun y=>value (coords y))

theorem coefficient (K a : ℕ) (L : Limits) (cap : a≤2^K) :
    (reader K L).mean (leading a)=∑z ∈ witnesses K a cap,(reader K L).mean (score z) := by
  rw [←sum_mean]
  apply on_leaves _ _ (every K L)
  intro w hw;cases w with
  | none=>simp [leading,score,FairCursorProduct.hit]
  | some x=>
    have ha : valid K (coords x) := hw
    have band:=mem K a cap (coords x)
    by_cases eq : value (coords x)=a
    · have keep:=(band.mpr ⟨ha,eq⟩)
      simp [leading,score,FairCursorProduct.hit,eq,keep]
    · have miss : coords x∉witnesses K a cap := fun h=>eq (band.mp h).2
      simp [leading,score,FairCursorProduct.hit,eq,miss]

end LiteralProposalSupport
set_option linter.hashCommand false in
#print axioms LiteralProposalSupport.coefficient
