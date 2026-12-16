module

public import BitYScreenReportMerge
public import BitYPreCutoff
public import BitYPrivateGateRate

@[expose] public section

/-! A fixed source reader. The rightmost field is the original
finite tape. The two paths have their own base and target cutoff
selection, while the cap N^3 and the confidence parameter N.size
are computed directly on the input. -/
noncomputable section
namespace BitYScreenReport
open BitXCode BitYCost BitYPre
open BitYPrivate hiding RReport
open BitYPublic (RRead)
open BitYSource (RReport read reportInput ReportFee ReportSpec reportScale reportWidth ReportPrice)
open BitYScreen (Cheap cheap_merged)
open SmallPart (Tree extract)
open BitCantorPaidTreeBound (potential)
open BitPrivateReportInput (rational combined emit)
open FifthPrintedGateWiring (Report)
open LatePrivateReports (neutral stamp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
variable {N base target a L W G F : ℕ} {bits : List Bool} {ρ x y z : T} {i j k : ℕ}
open BitYArithmetic (powCost)
open BitCantorBudgetedTrial (execute)
open SmallFactorStreamedTrials (transform thenRead)

def number := T.arg.snd.fst
def cap := (powCode.app number).app (num 3).literal
def confidence := sizeCode.app number
def first := T.arg.snd.snd.fst
def last := T.arg.snd.snd.snd.fst
def value := T.arg.snd.snd.snd.snd.fst
def tape := T.arg.snd.snd.snd.snd.snd

def run (cutoff : T) :=
  let data := T.mk (cutoff.mk confidence) (cap.mk (value.mk tape))
  T.app (.literal (.pair runGenus .nil)) data

def slow := (T.mk (.literal simple) last).app (run last)
def setup :=
  cap.mk (first.mk (last.mk (confidence.mk (neutralBody.lam.app value))))
def fast :=
  let pair := (T.mk (.literal gateAfterGenus) setup).app (run first)
  (T.mk (.literal merged) last).app pair

def quiet := walkPack (.literal (.pair .nil (.pair .nil .nil))) tape
def inside := T.arg.fst.branch slow fast
def body :=
  value.branch quiet (((leCode.app value).app cap).branch quiet inside)

def env (q : Bool) (N base target a : ℕ) (bits : List Bool) (ρ : T) :=
  T.pair (reportInput q N base target a bits) ρ

variable {q : Bool}
theorem input_num : Within number (env q N base target a bits ρ) (num N) 4 :=
  Within.arg.right.left
theorem input_base : Within first (env q N base target a bits ρ) (num base) 5 :=
  Within.arg.right.right.left
theorem input_target : Within last (env q N base target a bits ρ) (num target) 6 :=
  Within.arg.right.right.right.left
theorem input_value : Within value (env q N base target a bits ρ) (num a) 7 :=
  Within.arg.right.right.right.right.left
theorem input_tape : Within tape (env q N base target a bits ρ) (.bits bits) 7 :=
  Within.arg.right.right.right.right.right
theorem input_cap : Within cap (env q N base target a bits ρ) (num (N^3)) (5+powCost N 3) :=
  pow_apply input_num Within.literal
theorem input_conf : Within confidence (env q N base target a bits ρ) (num N.size) (4+38*N.size+6) :=
  size_apply input_num

def common (N : ℕ) := powCost N 3+38*N.size+400

theorem genus_run {y : ℕ} (u : Within x (env q N base target a bits ρ) (num y) i)
    (g : Within runGenus (.pair (runInput y N.size (N^3) a bits) (.pair runGenus .nil)) z G) :
    Within (run x) (env q N base target a bits ρ) z (i+G+common N) := by
  have d := Within.mk (Within.mk u input_conf) (Within.mk input_cap (Within.mk input_value input_tape))
  exact (Within.app .literal d g).mono (by unfold common; omega)

theorem setup_run (pos : 0<a) :
    Within setup (env q N base target a bits ρ)
      (gateGenusParams (N^3) base target N.size pos) (common N) := by
  let e := env q N base target a bits ρ
  have quiet := Within.app .lam input_value (neutral_counted pos (.pair neutralBody e))
  exact (Within.mk input_cap (Within.mk input_base (Within.mk input_target
    (Within.mk input_conf quiet)))).mono (by unfold common; omega)

theorem quiet_run (q : Bool) (N base target a : ℕ) (bits : List Bool) (ρ : T) :
    ∃ v, Within quiet (env q N base target a bits ρ) v 20 ∧
      RRead RReport (some (BitPrivateReportInput.empty a target,bits)) v := by
  exact ⟨_,(walkPack_counted Within.literal input_tape).mono (by decide),
    _,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits bits⟩

end BitYScreenReport
#print axioms BitYScreenReport.setup_run
