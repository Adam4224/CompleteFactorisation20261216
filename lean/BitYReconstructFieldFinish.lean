module

public import BitYReconstructFieldBounds

@[expose] public section

noncomputable section
namespace BitYReconstruct.Field
open BitXCode BitYCost
open NativeMixedLedger (Archive Family FieldSlot)
open BitYFamily (slot)
open BitYReconstructArchive (Valid rows RIndex rowFee fieldArchiveWork)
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

open BitYReconstructArchive (rowsCode rows_run)

def finalize : T :=
  let ctx := T.outer.snd.snd.snd.snd.snd.snd
  let info := T.outer.snd.snd.fst
  let p := info.fst
  let ar := ctx.snd.snd.fst
  let ids := ctx.snd.snd.snd.snd.fst
  let fee := fieldFeeCode ctx.fst ctx.snd.fst (measureWord p.fst) (massCode p.fst)
    (signedWidth p.snd.fst) (measureWord ids) (suc (rowsCode ar)) (measureWord info.snd)
    T.outer.fst.snd T.arg.snd
  T.arg.fst.mk fee

def localCost (N L B : ℕ) := L*(15*L+18)+L*(95*(L+L)+70)+68*(L+1)+15*B+
  fieldFeeWork (B+N.size+(L+L)+1)+400

theorem read_length {α : Type} {R : Rel α} {xs : List α} {a : ℕ}
    (r : RL R xs t) (h : Within x ρ t a) (bound : xs.length.size ≤ B) :
    Within (measureWord x) ρ (num xs.length) (a+xs.length*(15*B+18)+6) :=
  (Within.app .lam h (BitYScalar.length_counted r bound ρ)).mono (by omega)

theorem finalize_paid (P : Proposal N n) (rs : Records) (r : T)
    (pos : 0<N) (limits : Limits P L)
    (ha : Valid ar x) (hi : RL (RIndex ar) ids t) (rep : RRecords rs r)
    (wi : ids.length.size≤B) (wr : rs.length.size≤B) (wv : (rows ar).size≤B)
    (fit : (charge A P rs ar ids).size≤B)
    (f answer a b c d : T) (j : FieldSlot k) :
    Within finalize (push (encode N (result A P rs)) d (push (runTree pairWords (uv A P rs)) c
      (push (data P r) b (start A N x f t answer j a))))
      (encode N ((result A P rs).1,charge A P rs ar ids))
      (ids.length*(15*B+18)+rs.length*(15*B+18)+rowFee ar+localCost N L B) := by
  let e := push (encode N (result A P rs)) d (push (runTree pairWords (uv A P rs)) c
    (push (data P r) b (start A N x f t answer j a)))
  have ans : Within .arg e (encode N (result A P rs)) 2 := Within.arg
  have pair : Within T.outer.fst e (runTree pairWords (uv A P rs)) 4 := Within.outer.fst
  have info : Within T.outer.snd.snd.fst e (data P r) 6 := Within.outer.snd.snd.fst
  have ctx : Within T.outer.snd.snd.snd.snd.snd.snd e (context A N x f t answer) 9 :=
    Within.outer.snd.snd.snd.snd.snd.snd
  have lo : Within T.outer.snd.snd.fst.fst.fst e (wordTree (low P)) 8 := info.fst.fst
  have head : Within T.outer.snd.snd.fst.fst.snd.fst e (integer P.A) 9 := info.fst.snd.fst
  have lead := width_int head
  have len := word_length lo ((Nat.size_le.mpr Nat.lt_two_pow_self).trans limits.length)
  have massCost := mass_counted lo limits.massSize
  have sel := read_length hi ctx.snd.snd.snd.snd.fst wi
  have repLen := read_length rep info.snd wr
  have visits := suc_small (rows_run ha ctx.snd.snd.fst) wv
  have fee := field_fee_counted (A:=A) (N:=N) (n:=(low P).length) (w:=mass (low P))
    (a:=width P.A) (i:=ids.length) (v:=rows ar+1) (r:=rs.length)
    (u:=(uv A P rs).2) (d:=(result A P rs).2) pos (Nat.succ_pos _) fit
    ctx.fst ctx.snd.fst len massCost lead sel visits repLen pair.snd ans.snd
  have l := Nat.mul_le_mul_right (15*L+18) limits.length
  have m := Nat.mul_le_mul_right (95*(L+L)+70) limits.length
  have v := limits.leading
  have w := fieldFeeWork_mono (show B+N.size+(mass (low P)).size+1≤B+N.size+(L+L)+1 by
    have := limits.massSize
    omega)
  exact (ans.fst.mk fee).mono (by unfold localCost; omega)

end BitYReconstruct.Field
#print axioms BitYReconstruct.Field.finalize_paid
