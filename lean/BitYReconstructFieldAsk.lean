module

public import BitYReconstructFieldStart

@[expose] public section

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

def uv (A : ℕ) (P : Proposal N n) (rs : Records) := productsOn A P (low P) rs

def anchor (P : Proposal N n) : ZMod N := (P.A : ZMod N)*P.m

def result (A : ℕ) (P : Proposal N n) (rs : Records) :=
  answerRun A (low P) (uv A P rs).1.1 (uv A P rs).1.2 (anchor P)

def query (A : ℕ) (P : Proposal N n) (rs : Records) :=
  input A N (low P) (uv A P rs).1.1 (uv A P rs).1.2 (anchor P)

theorem length_uv (A : ℕ) (P : Proposal N n) (rs : Records) :
    (uv A P rs).1.1.length = (low P).length := by
  have pos : 0 < (low P).length := by rw [LiteralPhysicalFieldData.width]; omega
  unfold uv productsOn
  dsimp only
  rw [BitPublicOrderClock.product_value]
  exact LiteralPhysicalFieldData.fold_width _ pos _ _ (LiteralPublicOrder.initial_length _ _)

def ask : T :=
  let c := T.outer.snd.snd.snd.snd
  let d := T.outer.fst.fst
  let ans := c.snd.snd.snd.snd.snd
  .app ans (.mk c.fst (.mk c.snd.fst (.mk d.fst
    (.mk T.arg.fst.fst (.mk T.arg.fst.snd d.snd.snd)))))

abbrev encode (N : ℕ) := runTree (outcomeTree (residue N) (n:=N))

def Pays (answer : T) (A : ℕ) (P : Proposal N n) (rs : Records) (U : ℕ) :=
  Call answer (query A P rs) (encode N (result A P rs)) (U*((result A P rs).2+1))

theorem ask_run (P : Proposal N n) (rs : Records) (h : Pays answer A P rs U)
    (x f t r a b c : T) (j : FieldSlot k) :
    Within ask (push (runTree pairWords (uv A P rs)) c
      (push (data P r) b (start A N x f t answer j a)))
      (encode N (result A P rs)) (U*((result A P rs).2+1)+70) := by
  let e := push (runTree pairWords (uv A P rs)) c (push (data P r) b (start A N x f t answer j a))
  have d : Within T.outer.fst.fst e (proposalTree P) 5 := Within.outer.fst.fst
  have z : Within T.outer.snd.snd.snd.snd e (context A N x f t answer) 7 :=
    Within.outer.snd.snd.snd.snd
  have pair : Within .arg e (runTree pairWords (uv A P rs)) 2 := Within.arg
  have read := z.fst.mk (z.snd.fst.mk (d.fst.mk (pair.fst.fst.mk (pair.fst.snd.mk d.snd.snd))))
  exact (Call.run h z.snd.snd.snd.snd.snd read).mono (by omega)

end BitYReconstruct.Field
#print axioms BitYReconstruct.Field.ask_run
#print axioms BitYReconstruct.Field.length_uv
