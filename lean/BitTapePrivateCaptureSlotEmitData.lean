module

public import BitTapePrivateCaptureSlotData

@[expose] public section

/-! A slot keeps accumulated reversed books outside the mapped
local arithmetic tracks. The caller changes the books only at commit. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call Within)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open PrivateChronological (Row)
open BitYPrivate (rowTree pairCodeTree)
open BitTape.Compact (bin)
open BitYFeasible (Small)
open TreeIO (width tape state frame)
open Rational.Branch (choose_yes choose_no)
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option autoImplicit false
variable {N h b W : ℕ} {I : PairCode} {ctx x : T} {cap : Caps} {c : Counts} {L : Books}

def before (ctx : T) (I : PairCode) (x : T) (L : Books) :=
  bank ctx (bin I.a) [] (bin 1) [] (tape x) [] [] [] L

def emitRun := books.draw.seq finish.draw

theorem whole {config : T} {G P : Draw.Block Pair.Port}
    {out : Store Port Cell} {u : List Bool} {M J : ℕ}
    (r : (logic config G P).Exec (state (model N ctx I cap h b c) true) (state x true) u M)
    (endRun : emitRun.Exec (before ctx I x L) out [] J) :
    (block config G P).Exec (live N ctx I cap h b c L) out u
      (augmentPrice ctx (packet N I cap h b c)+M+J+8) := by
  let f := fun y => bank ctx (bin I.a) [] (bin 1) (bin 1) (tape y) [] [] [] L
  have a := augment_exec ctx (packet N I cap h b c) (bin I.a) [] (bin 1) [] L
  have y := localLink.drawRun (m:=f (model N ctx I cap h b c)) (s:=f x) r
    (by intro i; cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> first | rfl | cases e)
  have clear : (Block.clear Port.flag).Exec (f x) (before ctx I x L) 3 :=
    Block.clear_exec _ (a:=bin 1) rfl rfl (by intro i ne;cases i <;> first | rfl | cases (ne rfl))
  have s := a.draw.seq (y.seq (clear.draw.seq endRun))
  rw [List.nil_append,List.nil_append,List.append_nil] at s
  exact s.mono (by omega)

abbrev Item := Option (ℕ×T)
def response : Item → T
  | none => .pair .nil .nil
  | some (b,y) => .pair (.pair (num b) y) (.bit true)
def event : Item → List Cell
  | none => []
  | some (b,y) => (Log.item b y).reverse
def space (W : ℕ) : Item → Prop
  | none => True
  | some (b,y) => width (.pair (num b) y) ≤ 2*W+2

def draftFee (p : T) (W : ℕ) := 5*W+40+TreeIO.fee p (3*W+122)

theorem draft_small (p : T) : Small id (draftFee p) :=
  (((Small.const 5).mul Small.scale).add (.const 40)).add
    (Elliptic.fee_small p (((Small.const 3).mul Small.scale).add (.const 122)))

theorem draft_exec {p : T} {o : Item} {J : Books} {i : Port} {ne : Port.request≠i}
    (fits : width x ≤ W) (call : Call p x (response o) 120) (size : space W o)
    (ins : before ctx I x J i=event o ++ before ctx I x L i)
    (rest : ∀ j, j≠i → before ctx I x J j=before ctx I x L j)
    (log : i=.obs ∨ i=.kept ∨ i=.scalars) :
    (saveRecord p i ne).Exec (before ctx I x L) (before ctx I x J) (draftFee p W) := by
  have bill (y : T) (a : Bool) (sz : width y≤2*W+2) :
      recordPrice p x y a 120 ≤ 3*W+7+TreeIO.fee p (3*W+122) := by
    have k := ((TreeIO.each p).choose_spec x y a 120).trans
      (Nat.pow_le_pow_left (show width x+width y+120+2≤3*W+122+2 by omega) _)
    unfold recordPrice TreeIO.fee;omega
  cases o with
  | none =>
    have eq : before ctx I x J=before ctx I x L := by
      funext j
      by_cases ej : j=i
      · subst j;exact ins
      · exact rest j ej
    rw [eq]
    have d := record_draft (y:=.nil) (on:=false) call ctx (bin I.a) [] (bin 1) [] L
    let s := bank ctx (bin I.a) [] (bin 1) [] (tape x) (tape .nil) [] [] L
    have erase : (Block.clear Port.request).Exec s (before ctx I x L) 3 :=
      Block.clear_exec _ (a:=tape .nil) rfl rfl (by intro j z;cases j <;> first | rfl | cases (z rfl))
    have pass := choose_no (P:=(emit i ne).seq (Block.clear .flag)) (show isActive (peek s)=false from rfl) erase
    have h := bill .nil false (by rw [TreeIO.nil_width];omega)
    exact (d.seq pass).mono (by unfold draftFee;omega)
  | some o =>
    obtain ⟨j,y⟩ := o
    let t := T.pair (num j) y
    have d := record_draft (y:=t) (on:=true) call ctx (bin I.a) [] (bin 1) [] L
    let s := bank ctx (bin I.a) [] (bin 1) (bin 1) (tape x) (tape t) [] [] L
    let e := bank ctx (bin I.a) [] (bin 1) (bin 1) (tape x) [] [] [] J
    have push := emit_exec (s:=s) (e:=e) i ne j y rfl rfl
      (by rcases log with rfl|rfl|rfl <;> exact ins)
      (by intro a ns z;have h := (rest a z).symm;cases a <;> first | rfl | exact h | cases (ns rfl))
    have clear : (Block.clear Port.flag).Exec e (before ctx I x J) 3 :=
      Block.clear_exec _ (a:=bin 1) rfl rfl (by intro a z;cases a <;> first | rfl | cases (z rfl))
    have pass := choose_yes (D:=Block.clear .request) (show isActive (peek s)=true from rfl) (push.seq clear)
    have z := bill t true size
    change width (.pair (num j) y)≤2*W+2 at size
    exact (d.seq pass).mono (by unfold draftFee;omega)

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.whole
