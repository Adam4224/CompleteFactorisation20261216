module

public import BitYProbeCountTicket

@[expose] public section

namespace BitYProbeCount.Ticket
open BitXCode BitYCost BitYFeasible BitYPre
open BitCantorDenseCoefficients (poly)
open BitProbeDenseProposal (reduced_value)
open BitProbeDenseArithmetic (monic_value start_value)
open BitProbeDenseClock (normalizeRun normalize_value)
open BitProbeDenseFactor (initial initial_value)
open BitProbeDenseNode (Fits)
open BitProbeDenseForest (push_ready Ready stepFee)
open BitProbeDenseTree (push State)
open NativeProbeLiteralProposal (root_width)
set_option maxHeartbeats 3100000
set_option maxRecDepth 19000

abbrev Prime := {s : Ticket // s.p.Prime}
namespace Prime
variable (v : Prime)
def src := v.val.input
def w := v.val.scale
def hp : Fact v.val.p.Prime := ⟨v.property⟩
def n := v.val.d + v.val.d + 2
def raw := BitProbeDenseProposal.reduced v.val.F v.val.p
def norm := @normalizeRun v.val.p v.hp v.raw
def init := @initial v.val.p v.hp v.norm.1
def start := @push v.val.p v.hp v.init.1 ⟨[],[]⟩
def field := BitProbeDenseForest.field v.val.F v.val.X v.val.d v.val.b v.n v.val.tape.1 v.property
  v.val.tape.2.2

theorem mon : (poly v.norm.1).Monic := by
  let _ := v.hp
  rw [norm,normalize_value,monic_value,raw,reduced_value]
  exact Polynomial.monic_normalize (v.val.guard.good v.val.tape.1)

theorem sized : @Fits v.val.p v.hp v.init.1 v.n := by
  let _ := v.hp
  rw [init,initial_value]
  refine ⟨?_,(BitProbeDenseLengths.start_length_monic _ v.mon).trans ?_⟩
  · rw [start_value]
    exact NativeProbeSplitCore.start_linear _ v.mon
  rw [norm,normalize_value]
  apply (BitProbeDenseLengths.monic_length _).trans
  simp only [raw,BitProbeDenseProposal.reduced,BitCantorDenseCoefficients.fromFn,List.length_ofFn,n,d]
  omega

def row : Walk :=
  let _ := v.hp
  ⟨v.val.p,v.hp,v.val.d,v.val.b,v.n,v.val.d,v.start,
    NativeProbeLazyRoots.read v.val.bits v.val.d v.val.b v.val.b v.val.d
      (root_width v.val.X v.val.d v.val.tape.1) v.val.tape.2.2,
    push_ready v.sized (s:=⟨[],[]⟩) (by simp [Ready]),by unfold n; omega,le_rfl⟩

theorem modulus : Modulus src w (fun v => v.val.p) :=
  ⟨fun v => v.property.one_lt,⟨sizeP.pull Subtype.val,candidate.fast.pull Subtype.val⟩⟩
theorem deg' : Num src w (fun v => v.val.d) :=
  ⟨deg.width.pull Subtype.val,deg.fast.pull Subtype.val⟩
theorem b' : Num src w (fun v => v.val.b) :=
  ⟨trials.width.pull Subtype.val,trials.fast.pull Subtype.val⟩
theorem n' : Num src w n := (deg'.add deg').add (.const 2)
theorem norm_run : Paid src w (fun v => v.val.p) norm :=
  normalized hp modulus ((form.pull Subtype.val).reduce modulus)
theorem init_run : Paid src w (fun v => v.val.p) init :=
  initial_run hp modulus norm_run.word mon

theorem row_input : Fast src w (fun v => v.row.input) := by
  have empty : Fast src w (fun v => stateTree (⟨[],[]⟩ : State v.val.p)) :=
    Fast.const (.pair .nil .nil)
  have s := push_run hp modulus init_run.word empty
  have read := (reader.pull (fun v : Prime => v.val) (Fast.input (e:=src))).forest hp
    (fun v => root_width v.val.X v.val.d v.val.tape.1)
  exact modulus.num.fast.pair (deg'.fast.pair (b'.fast.pair (n'.fast.pair
    (deg'.fast.pair (s.pair read)))))

theorem small : Small w (fun v => v.row.scale) := by
  have d' := sd.pull (fun v : Prime => v.val)
  exact ((modulus.num.width.add d').add (sb.pull Subtype.val)).add
    ((d'.add d').add (.const 2))

theorem field_exec : Fast src w (fun v => maybe denseTree v.field.1) ∧
    Num src w (fun v => v.field.2) := by
  have h := Walk.run.adapt row small row_input
  simp only [Walk.output,leafTree] at h
  have price := Num.of_small ((Walk.fee.pull row).rescale small) h.right
  have scan := (Num.const 32).mul (deg'.add (.const 2))
  have step := (Num.const 64).mul (n'.add (.const 1))
  exact ⟨h.left,(((scan.add norm_run.bill).add init_run.bill).add step).add price⟩

end Prime
end BitYProbeCount.Ticket
#print axioms BitYProbeCount.Ticket.Prime.field_exec
