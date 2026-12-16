module

public import BitYReconstructFieldInput
public import BitYReconstructProposal
public import BitYReconstructArchivePaid
public import BitYReconstructProducts
public import BitYReconstructModMeter
public import BitYReconstructMass

@[expose] public section

/-! Close over one archive and one family. Read the selected field's
proposal and collect precisely its requested reports in ID order. -/
noncomputable section
namespace BitYReconstruct.Field
open BitXCode BitYCost
open NativeMixedLedger (Archive Family FieldSlot)
open BitYFamily (slot)
open BitYReconstructArchive (Valid rows RIndex rowFee fieldFee)
open BitYPublic (RRecords)
open LiteralPublicOrder (Word)
open PrivateWordProduct (Records)
open NativeInitializedField (Proposal)
open LiteralPhysicalFieldData (low)
open BitPublicOrderClock (width Run)
open BitPublicBackendClock (fieldRun productsOn)
open BitPublicModularClock (answerRun unitTicks)
open BitArchiveProductCost (mass)
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {N k raw n A B K L U : ℕ}
variable {ar : Archive raw k} {F : Family N k} {ids : List ar.Row} {j : FieldSlot k}
variable {x t f answer ρ u v w y : T}

def context (A N : ℕ) (archive family ids answer : T) :=
  T.pair (num A) (.pair (num N) (.pair archive (.pair family (.pair ids answer))))

def beginField : T :=
  let N := T.outer.snd.fst
  let ar := T.outer.snd.snd.fst
  let F := T.outer.snd.snd.snd.fst
  let ids := T.outer.snd.snd.snd.snd.fst
  let data := T.mk N (.mk (F.fst.app T.arg) (F.snd.fst.app T.arg))
  .mk (.app (.lam proposalInit) data) (BitYReconstructArchive.fieldReports .arg ar ids)

def start (A N : ℕ) (x f t answer : T) (j : FieldSlot k) (body : T) :=
  push (slot j) body (context A N x f t answer)

def data (P : Proposal N n) (r : T) := T.pair (proposalTree P) r

theorem enter (pos : 1<N) (s : BitYFlag.Slot F j f K)
    (size : proposalFee N (F.level j) K ≤ L)
    (ha : Valid ar x) (hi : RL (RIndex ar) ids t)
    (A : ℕ) (answer body : T) :
    ∃ r, Within beginField (start A N x f t answer j body) (data (F.proposal j) r)
      (2*K+L+fieldFee ar j ids+100) ∧ RRecords (ids.flatMap (ar.fieldRecord j)) r := by
  let e := start A N x f t answer j body
  have ctx : Within .outer e (context A N x f t answer) 3 := Within.outer
  have tag : Within .arg e (slot j) 2 := Within.arg
  have g : Within T.outer.snd.snd.snd.fst e f 7 := ctx.snd.snd.snd.fst
  have h := s.level.run g.fst tag
  have q := s.proposal.run g.snd.fst tag
  have p := Within.app .lam (ctx.snd.fst.mk (h.mk q)) (proposal_counted pos s (.pair proposalInit e))
  obtain ⟨r,got,rep⟩ := BitYReconstructArchive.reports ha hi tag ctx.snd.snd.fst ctx.snd.snd.snd.snd.fst
  exact ⟨r,(p.mk got).mono (by omega),rep⟩

def multiplyField : T :=
  let d := T.arg.fst
  productsCode T.outer.snd.snd.fst d.snd.fst d.fst T.arg.snd

theorem multiply (P : Proposal N n) (rs : Records)
    (rep : RRecords rs u) (fit : (productsOn A P (low P) rs).2.size≤B)
    (body z : T) (x f t answer : T) (j : FieldSlot k) :
    Within multiplyField (push (data P u) z (start A N x f t answer j body))
      (runTree pairWords (productsOn A P (low P) rs))
      (productsWork B*(productsOn A P (low P) rs).2+40) := by
  let e := push (data P u) z (start A N x f t answer j body)
  have h : Within .arg e (data P u) 2 := Within.arg
  have m : Within T.outer.snd.snd.fst e (num A) 6 := Within.outer.snd.snd.fst
  exact (products_counted P rs (low:=low P) m h.fst.snd.fst h.fst.fst h.snd rep fit).mono (by omega)

end BitYReconstruct.Field
#print axioms BitYReconstruct.Field.enter
#print axioms BitYReconstruct.Field.multiply
