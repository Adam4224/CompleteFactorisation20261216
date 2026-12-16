module

public import BitTapePrivateFactorData

@[expose] public section

/-! One fixed microprogram stores the current ordered prime results.
It appends only to a local list bounded by the norm's binary size. -/
noncomputable section
namespace BitTape.Private.FactorScan
open BitXCode (T num)
open TreeIO (width state frame)
open BitYCost (Call Within)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open SmallPart (Factors)
open Source (outTree)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {N : ℕ}

def pushBody := T.branch .arg .outer (.mk (.fst .arg) (.app .self (.snd .arg)))
theorem append (rs zs : Records) :
    Within pushBody (.pair (Log.recordsTree rs) (.pair pushBody (Log.recordsTree zs)))
      (Log.recordsTree (rs++zs)) (14*rs.length+7) := by
  induction rs with
  | nil => exact (Within.no Within.arg Within.outer).mono (by decide)
  | cons r rs ih =>
    let ρ := T.pair (Log.recordsTree (r::rs)) (.pair pushBody (Log.recordsTree zs))
    have a : Within .arg ρ (.pair (Log.recordTree r) (Log.recordsTree rs)) 2 := Within.arg
    exact (a.yes (a.left.mk (Within.app .self a.right ih))).mono (by rw [List.length_cons];omega)

def beginBody := T.mk (.mk (.fst .arg) (.mk (.snd .arg) (.literal .nil))) (.literal (.bit true))
def beginCode := T.pair beginBody .nil
def guardBody := T.branch (.fst (.snd .arg))
  (.mk (.mk (.literal (.tag 1)) (.snd (.snd .arg))) (.literal .nil))
  (.mk .arg (.literal (.bit true)))
def guardCode := T.pair guardBody .nil
def selectBody := T.mk (.mk (.fst .arg) (.fst (.fst (.fst (.snd .arg))))) (.literal (.bit true))
def selectCode := T.pair selectBody .nil

def resumeBody :=
  let pair := T.arg.fst.snd.fst.fst
  let current := T.arg.fst.snd.snd
  let done := T.mk (.snd .arg) (.literal .nil)
  let entry := T.mk (.mk pair T.arg.snd.snd) (.literal .nil)
  let logs := T.app (.mk (.literal pushBody) entry) current
  let next := T.mk (.fst (.fst .arg)) (.mk T.arg.fst.snd.fst.snd logs)
  T.branch T.arg.snd.fst done
    (.branch T.arg.snd.fst.snd (.mk next (.literal (.bit true))) done)
def resumeCode := T.pair resumeBody .nil
def resume (ctx : T) (p : Pe) (fs : Factors) (rs : Records) : Outcome N Word → T × Bool
  | .failed => (tree (N:=N) .failed,false)
  | .factor d ok => (tree (.factor d ok),false)
  | .row w => (snapshot ctx fs (rs++[(p,w)]),true)

theorem begin_call (ctx : T) (fs : Factors) :
    Call beginCode (input ctx fs) (.pair (snapshot ctx fs []) (.bit true)) 20 := by
  have a : Within .arg (frame beginBody (input ctx fs) .nil)
      (.pair ctx (Log.factorsTree fs)) 2 := Within.arg
  exact Call.body (((a.left.mk (a.right.mk (Within.literal (y:=.nil)))).mk (Within.literal (y:=.bit true))).mono (by decide))

theorem stop_call (N : ℕ) (ctx : T) (rs : Records) :
    Call guardCode (snapshot ctx [] rs) (.pair (tree (N:=N) (.row rs)) (.bit false)) 20 := by
  have a : Within .arg (frame guardBody (snapshot ctx [] rs) .nil)
      (.pair ctx (.pair .nil (Log.recordsTree rs))) 2 := Within.arg
  exact Call.body ((a.right.left.no (((Within.literal (y:=.tag 1)).mk a.right.right).mk (Within.literal (y:=.nil)))).mono (by decide))

theorem guard_call (ctx : T) (p : Pe) (fs : Factors) (rs : Records) :
    Call guardCode (snapshot ctx (p::fs) rs)
      (.pair (snapshot ctx (p::fs) rs) (.bit true)) 20 := by
  have a : Within .arg (frame guardBody (snapshot ctx (p::fs) rs) .nil)
      (.pair ctx (.pair (.pair (Log.pointTree p) (Log.factorsTree fs)) (Log.recordsTree rs))) 2 := Within.arg
  exact Call.body ((a.right.left.yes (a.mk (Within.literal (y:=.bit true)))).mono (by decide))

theorem select_call (ctx : T) (p : Pe) (fs : Factors) (rs : Records) :
    Call selectCode (snapshot ctx (p::fs) rs) (.pair (.pair ctx (num p.1)) (.bit true)) 20 := by
  have a : Within .arg (frame selectBody (snapshot ctx (p::fs) rs) .nil)
      (.pair ctx (.pair (.pair (.pair (num p.1) (num p.2)) (Log.factorsTree fs)) (Log.recordsTree rs))) 2 := Within.arg
  exact Call.body (((a.left.mk a.right.left.left.left).mk (Within.literal (y:=.bit true))).mono (by decide))

theorem resume_call (ctx : T) (p : Pe) (fs : Factors) (rs : Records) (o : Outcome N Word) :
    Call resumeCode (.pair (snapshot ctx (p::fs) rs) (outTree o))
      (.pair (resume ctx p fs rs o).1 (.bit (resume ctx p fs rs o).2)) (14*rs.length+80) := by
  apply Call.body
  have a : Within .arg (frame resumeBody (.pair (snapshot ctx (p::fs) rs) (outTree o)) .nil)
      (.pair (.pair ctx (.pair (.pair (Log.pointTree p) (Log.factorsTree fs)) (Log.recordsTree rs))) (outTree o)) 2 :=
    Within.arg
  cases o <;> simp only [Source.outTree,T.tag] at a
  case failed => exact (a.right.left.no (a.right.mk (Within.literal (y:=.nil)))).mono (by omega)
  case factor d ok => exact (a.right.left.yes (a.right.left.right.yes (a.right.mk (Within.literal (y:=.nil))))).mono (by omega)
  case row w =>
    have data := a.left.right.left
    have enter := (data.left.mk a.right.right).mk (Within.literal (y:=.nil))
    have run := Within.app ((Within.literal (y:=pushBody)).mk enter) a.left.right.right (append rs [(p,w)])
    have next := a.left.left.mk (data.right.mk run)
    exact (a.right.left.yes (a.right.left.right.no (next.mk (Within.literal (y:=.bit true))))).mono (by omega)

end BitTape.Private.FactorScan
#print axioms BitTape.Private.FactorScan.resume_call
