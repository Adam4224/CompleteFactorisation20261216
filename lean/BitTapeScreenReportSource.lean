module

public import BitTapeScreenReportRun
public import BitYScreenReportPrice

@[expose] public section

/-! Natural source arguments are serialized once. The walk depth is
N cubed but the confidence and retry parameters remain N.size. -/
noncomputable section
namespace BitTape.ScreenReport
open BitXCode (T num smallTree leCode powCode sizeCode)
open BitYCost (Within Call)
open TreeIO (width frame state)
open BitYPre (pow_apply size_apply le_apply)
open BitYPrivate (extractBody extract_counted reportPair)
open BitYScreenReport (Args)
open BitYArithmetic (powCost)
open BitPrivateReportInput (emit empty)
open BitCantorBudgetedTrial (execute exact_trial)
open SmallPart (Tree)
open SmallFactorStreamedTrials (transform)
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

def src (s : Args) := input s.q s.N s.b s.y s.a
def job (s : Args) : Job := ⟨s.h,s.L,s.cutoff,s.y,s.L,s.a⟩
def Inside (s : Args) := 0<s.a ∧ s.a ≤ s.h
instance (s : Args) : Decidable (Inside s) := by unfold Inside; infer_instance

def number := T.arg.snd.fst
def cap := T.app (.app powCode number) (.literal (num 3))
def confidence := T.app sizeCode number
def argVal := T.arg.snd.snd.snd.snd

def acceptBody : T :=
  let quiet := T.mk (.literal (.pair .nil (.pair .nil .nil))) (.literal .nil)
  let go := T.mk .arg (.literal (.bit true))
  .branch argVal quiet (.branch (.app (.app leCode argVal) cap) quiet go)
def acceptCode := T.pair acceptBody .nil

def requestBody : T :=
  let high := T.fst .arg
  let target := T.fst (.snd (.snd (.snd .arg)))
  let base := T.branch high target (.fst (.snd (.snd .arg)))
  let args := T.mk high (.mk cap (.mk confidence (.mk base (.mk target (.mk confidence argVal)))))
  .mk args (.literal (.bit true))
def requestCode := T.pair requestBody .nil

def emitBody : T :=
  let target := T.fst (.snd (.snd (.snd (.fst .arg))))
  let read := T.app (.mk (.literal extractBody) target) (.snd .arg)
  .mk (.mk (.fst read) (.literal (.pair .nil .nil))) (.literal .nil)
def emitCode := T.pair emitBody .nil

def sourceVisits (s : Args) := powCost s.N 3+76*s.N.size+38*s.a.size+320
def accepted (s : Args) : T × Bool :=
  if Inside s then (src s,true) else (output (empty s.a s.y),false)

theorem accept_call (s : Args) :
    Call acceptCode (src s) (.pair (accepted s).1 (.bit (accepted s).2)) (sourceVisits s) := by
  apply Call.body
  let e := frame acceptBody (src s) .nil
  have a : Within .arg e (src s) 2 := Within.arg
  have v : Within argVal e (num s.a) 6 := a.right.right.right.right
  have cube : Within cap e (num (s.N^3)) (5+powCost s.N 3) := pow_apply a.right.left Within.literal
  have le := le_apply v cube
  have b := min_le_left s.a.size (s.N^3).size
  by_cases small : s.a=0
  · have miss : ¬Inside s := fun x => by have := x.1;omega
    rw [accepted,ite_eq_right miss]
    rw [small,BitXCode.num_zero] at v
    exact (v.no (Within.literal.mk Within.literal)).mono (by unfold sourceVisits;omega)
  have pos := Nat.pos_of_ne_zero small
  by_cases fit : s.a ≤ s.N^3
  · rw [accepted,ite_eq_left (show Inside s from ⟨pos,fit⟩)]
    rw [decide_eq_true fit] at le
    exact (Within.positive v pos (le.yes (a.mk Within.literal))).mono (by unfold sourceVisits;omega)
  · rw [accepted,ite_eq_right (show ¬Inside s from fun h => fit h.2)]
    rw [decide_eq_false fit] at le
    exact (Within.positive v pos (le.no (Within.literal.mk Within.literal))).mono
      (by unfold sourceVisits;omega)

theorem request_call (s : Args) :
    Call requestCode (src s) (.pair (request s.q (job s)) (.bit true)) (sourceVisits s) := by
  apply Call.body
  let e := frame requestBody (src s) .nil
  have a : Within .arg e (src s) 2 := Within.arg
  have cube : Within cap e (num (s.N^3)) (5+powCost s.N 3) := pow_apply a.right.left Within.literal
  have conf : Within confidence e (num s.N.size) (4+38*s.N.size+6) := size_apply a.right.left
  have cut : Within (.branch (.fst .arg) (.fst (.snd (.snd (.snd .arg)))) (.fst (.snd (.snd .arg))))
      e (num s.cutoff) 20 := by
    have q : Within (.fst .arg) e (.bit s.q) 3 := a.left
    rw [Args.cutoff]
    cases h : s.q
    · rw [h] at q
      exact (q.no a.right.right.right.left).mono (by decide)
    · rw [h] at q
      exact (q.yes a.right.right.left).mono (by decide)
  have fin := a.right.right.right.left.mk (conf.mk a.right.right.right.right)
  have done := a.left.mk (cube.mk (conf.mk (cut.mk fin)))
  exact (done.mk Within.literal).mono (by unfold sourceVisits;omega)

theorem emit_call (s : Args) (t : Tree s.a) (ok : shape t) :
    Call emitCode (.pair (src s) (smallTree t))
      (.pair (output (emit s.y t)) (.bit false)) (reads s.a+40) := by
  apply Call.body
  let e := frame emitBody (.pair (src s) (smallTree t)) .nil
  have a : Within .arg e (.pair (src s) (smallTree t)) 2 := Within.arg
  have cut := a.left.right.right.right.left
  have r := Within.app ((Within.literal (y:=extractBody)).mk cut) a.right (extract_counted s.y t)
  exact ((r.left.mk Within.literal).mk Within.literal).mono (by have := price_extract ok s.y;omega)


open BitYSource (read)
open FifthPrintedGateWiring (Report)
variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

theorem read_inside (s : Args) (h : Inside s) :
    read rh grh s.q s.N s.b s.y s.a =
      transform (readGate rh grh s.q (job s) h.1) (emit s.y) := by
  cases s with
  | mk q N b y a =>
    have fit : 0<a ∧ a≤N^3 := h
    cases q
    · change BitPrivateReportInput.rational rh grh execute N y a = _
      rw [BitPrivateReportInput.rational,dite_eq_left fit,
        BitScreenArithmeticGenusPrefix.run_agrees rh grh execute (exact_trial rh grh)]
      rfl
    · change BitPrivateReportInput.combined rh grh execute N b y a = _
      rw [BitPrivateReportInput.combined,dite_eq_left fit,
        BitScreenArithmeticGenusPrefix.run_agrees rh grh execute (exact_trial rh grh)]
      rfl

theorem read_outside (s : Args) (h : ¬Inside s) :
    read rh grh s.q s.N s.b s.y s.a =
      SmallFactorStreamedTrials.ret (empty s.a s.y) := by
  have fit : ¬(0<s.a ∧ s.a ≤ s.N^3) := h
  simp only [BitYSource.read,BitPrivateReportInput.rational,BitPrivateReportInput.combined,dite_eq_right fit,
    ite_self]

def srcRoom (s : Args) := 8*(s.width+2)
def checkWork (s : Args) := TreeIO.fee acceptCode (2*srcRoom s+sourceVisits s)
def requestWork (s : Args) := TreeIO.fee requestCode (srcRoom s+dataRoom (job s)+sourceVisits s)
def emitWork (s : Args) := TreeIO.fee emitCode
  (srcRoom s+treeRoom s.a+1+(factorRoom s.y s.a+4)+(reads s.a+40))
def sourceExtra (s : Args) :=
  checkWork s+1+(keepCost (srcRoom s) (requestWork s+1)+1+emitWork s+3)

def insideBlock (P : Draw.Block Pair.Port) :=
  (keep ((TreeIO.body requestCode).draw.seq P)).seq (TreeIO.body emitCode).draw
def reportBlock (P : Draw.Block Pair.Port) :=
  (TreeIO.body acceptCode).draw.seq (optional (insideBlock P))

theorem src_width (s : Args) : width (src s) ≤ srcRoom s := by
  have b : width (.bit s.q) ≤ 3 := by cases s.q <;> decide
  have := Genus.width_num s.N
  have := Genus.width_num s.b
  have := Genus.width_num s.y
  have := Genus.width_num s.a
  simp only [src,input,srcRoom,TreeIO.pair_width,Args.width]
  omega

theorem out_width (s : Args) (t : Tree s.a) :
    width (output (emit s.y t)) ≤ factorRoom s.y s.a + 4 := by
  change width (.pair (BitYPrivate.factorsTree (SmallPart.extract s.y t).1) (.pair .nil .nil)) ≤ _
  simp only [TreeIO.pair_width,TreeIO.nil_width]
  have := factor_bound s.y t
  omega

theorem accept_exec (s : Args) :
    (TreeIO.body acceptCode).Exec (state (src s) true)
      (state (accepted s).1 (accepted s).2) (checkWork s) := by
  have b := src_width s
  have out : width (accepted s).1 ≤ srcRoom s := by
    unfold accepted
    split
    · exact b
    · change width (.pair .nil (.pair .nil .nil)) ≤ _
      simp only [TreeIO.pair_width,TreeIO.nil_width,srcRoom];omega
  exact Elliptic.fire (accept_call s) (show _ ≤ 2*srcRoom s+sourceVisits s by omega)

theorem inside_exec {P : Draw.Block Pair.Port} (s : Args) {t : Tree s.a} {u : List Bool} {k : ℕ}
    (h : shape t)
    (e : P.Exec (state (request s.q (job s)) true) (state (smallTree t) false) u k) :
    (insideBlock P).Exec (state (src s) true) (state (output (emit s.y t)) false) u
      (keepCost (srcRoom s) (requestWork s+1)+1+emitWork s+k) := by
  have a := src_width s
  have b := req_width s.q (job s)
  have c := out_width s t
  have d := width_reached h
  have get := Elliptic.fire (request_call s)
    (show _ ≤ srcRoom s+dataRoom (job s)+sourceVisits s by omega)
  have showReport := Elliptic.fire (emit_call s t h)
    (show _ ≤ srcRoom s+treeRoom s.a+1+(factorRoom s.y s.a+4)+(reads s.a+40)
      by rw [TreeIO.pair_width];omega)
  have r := (keep_exec (get.draw.seq e)).seq showReport.draw
  rw [List.nil_append,List.append_nil] at r
  exact r.mono (by unfold requestWork emitWork keepCost;omega)

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.inside_exec
