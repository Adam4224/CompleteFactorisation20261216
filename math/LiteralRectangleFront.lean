module

public import FairRectangleLaw

@[expose] public section

/-! Astra 6.2. Literal three-interval proposal prefix on a single
binary tape. No independent pre-materialized interval outcomes are
assumed. The carried factor lists are retained for the next CRT stage. -/
namespace LiteralRectangleFront
open FairStoppedSuffix FairStoppedSuffix.Reader KalaiBinaryClassCursor KalaiDyadicProposal
open FairRectangleLaw FairFactoredInterval LiteralIntervalRetry
abbrev Packed := FactorList × FactorList × FactorList × ℕ

def erase (z : Packed) : Point := (z.1.values,z.2.1.values,z.2.2.1.values,z.2.2.2)

def native (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K i j : ℕ) (L : Limits) : Cursor Packed :=
  KalaiBinaryClassCursor.bind (retry (factored rh grh (2^i) (bandUpper i) L.blocks L.chain) L.inner) fun d=>
  KalaiBinaryClassCursor.bind (retry (factored rh grh (2^j) (bandUpper j) L.blocks L.chain) L.inner) fun u=>
  KalaiBinaryClassCursor.bind (retry (factored rh grh 1 (2^(K-2*i-j)) L.blocks L.chain) L.inner) fun v=>
  KalaiBinaryClassCursor.bind (index (2^(i+1)) L.blocks) fun b=>
    if b+1≤d.values.prod then pureValue (d,u,v,b) else reject

def agrees {α β : Type*} (r : Reader (Option α)) (c : Cursor β) (v : β→α) (B : ℕ) :=
  ∀w : List Bool,B≤w.length → r.read w=some ((c w).1.map v,(c w).2)

private theorem link {α β γ δ : Type*} {r : Reader (Option α)} {c : Cursor β} {v : β→α} {B T : ℕ}
    (fixed : agrees r c v B) (rr : α→Reader (Option γ)) (cc : β→Cursor δ) (out : δ→γ)
    (more : ∀x,agrees (rr (v x)) (cc x) out T) :
    agrees (FairRectangleLaw.next r rr) (KalaiBinaryClassCursor.bind c cc) out (B+r.depth+T) := by
  intro w room
  rw [FairRectangleLaw.next,execute_bind,fixed w (by omega)]
  cases h : c w with
  | mk z tail =>
    have eq:=fixed w (by omega)
    rw [h] at eq
    have used:=consumed r w tail (z.map v) eq
    cases z with
    | none => simp [Option.elim,Reader.read,KalaiBinaryClassCursor.bind,h]
    | some x =>
      simpa only [Option.map_some,Option.elim,KalaiBinaryClassCursor.bind,h] using more x tail (by omega)

def intervalCap (lo hi : ℕ) (L : Limits) := L.inner*max ((L.chain+1)*(L.blocks*Nat.clog 2 hi)) (trial lo hi L.blocks L.chain).depth

theorem connected (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K i j : ℕ) (L : Limits) :
    ∃ B : ℕ,agrees (front K i j L) (native rh grh K i j L) erase B := by
  have interval (lo hi : ℕ) : agrees (lists lo hi L) (retry (factored rh grh lo hi L.blocks L.chain) L.inner)
      FactorList.values (intervalCap lo hi L) := fun w room=>physical rh grh lo hi L.blocks L.chain L.inner w room
  have indexLaw (m : ℕ) : agrees (FairKalaiIndex.choose m L.blocks) (index m L.blocks) id (L.blocks*Nat.clog 2 m) := by
    intro w room
    simpa only [index,Option.map_id,id_eq] using FairKalaiIndex.concrete m L.blocks w room
  unfold front native
  let B:=L.blocks*Nat.clog 2 (2^(i+1))+(FairKalaiIndex.choose (2^(i+1)) L.blocks).depth+0
  let V:=intervalCap 1 (2^(K-2*i-j)) L+(lists 1 (2^(K-2*i-j)) L).depth+B
  let U:=intervalCap (2^j) (bandUpper j) L+(lists (2^j) (bandUpper j) L).depth+V
  refine ⟨_,link (T:=U) (interval _ _) _ _ _ (fun d=>?_ )⟩
  apply link (T:=V) (interval _ _)
  intro u
  apply link (T:=B) (interval _ _)
  intro v
  apply link (T:=0) (indexLaw _)
  intro b w _
  by_cases keep : b+1≤d.values.prod <;> simp [keep,erase,pureValue,reject,Reader.read]

private theorem assoc {α β γ : Type*} (a : Cursor α) (f : α→Cursor β) (g : β→Cursor γ) :
    KalaiBinaryClassCursor.bind (KalaiBinaryClassCursor.bind a f) g=KalaiBinaryClassCursor.bind a (fun x=>KalaiBinaryClassCursor.bind (f x) g) := by
  funext w
  cases h : a w with
  | mk z tail => cases z <;> simp [KalaiBinaryClassCursor.bind,h]

theorem into_roots (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N K i j : ℕ) (L : Limits) :
    rectangle rh grh N K i j L=KalaiBinaryClassCursor.bind (native rh grh K i j L)
      (fun x=>KalaiCarriedFactors.runFactored N x.1.values x.2.1.values x.2.2.1.values
        x.1.valid x.2.1.valid x.2.2.1.valid L.blocks L.trials) := by
  dsimp only [rectangle,native]
  simp_rw [assoc]
  apply congrArg (KalaiBinaryClassCursor.bind _)
  funext d
  apply congrArg (KalaiBinaryClassCursor.bind _)
  funext u
  apply congrArg (KalaiBinaryClassCursor.bind _)
  funext v
  apply congrArg (KalaiBinaryClassCursor.bind _)
  funext b
  by_cases h : b+1≤d.values.prod <;> simp only [h,if_pos,if_neg] <;> rfl

end LiteralRectangleFront
set_option linter.hashCommand false in
#print axioms LiteralRectangleFront.connected
