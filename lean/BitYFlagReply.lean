module

public import BitYFlagData

@[expose] public section

/-! Return the exact public outcome, preserving the distinction between
an incomplete packet and a failed solver on a complete packet. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYSparseCode (push)
open NativeObservedArchive (PivotRows)
open BitYPacket (RAnswer)

abbrev Answer := Option (Option (List (ℕ×ZMod 2)) × List Bool)
abbrev Response (N k : ℕ) := RO (RP (RPublic N k) (RL RB))

def reply {N k : ℕ} (F : Family N k) (ps : PivotRows k) (q : Answer) :
    Option (ReachedPublicCursor.Public N k × List Bool) :=
  q.map fun (result,tail) =>
    ((match result with | none => .failed | some payload => .row (F,ps,payload)),tail)

def replyBody : T :=
  let t := T.snd .arg
  let v := T.fst (.fst t)
  let failed := T.pair (.tag 0) .nil
  let payload := T.mk (.fst (.fst .arg)) (.mk (.snd (.fst .arg)) (.fst v))
  let ok := T.mk (.literal (.tag 1)) (.mk payload (.literal .nil))
  .branch t (.literal .nil)
    (.mk (.mk (.branch v (.literal failed) ok) (.snd (.fst t))) (.literal .nil))

theorem reply_run {N k : ℕ} {F : Family N k} {ps : PivotRows k}
    {q : Answer} {f y t : T} (h : RFamily N k F f) (p : RPivots k ps y)
    (r : RAnswer q t) (ρ : T) :
    ∃ z, Within replyBody (push (.pair (.pair f y) t) replyBody ρ) z 80 ∧
      Response N k (reply F ps q) z := by
  cases q with
  | none =>
    change t=.nil at r
    subst t
    exact ⟨.nil,(Within.no Within.arg.right .literal).mono (by decide),rfl⟩
  | some q =>
    rcases q with ⟨v,tail⟩
    obtain ⟨_,rfl,u,b,rfl,hv,hb⟩ := r
    have a : Within .arg (push (.pair (.pair f y) (.pair (.pair u b) .nil)) replyBody ρ)
      (.pair (.pair f y) (.pair (.pair u b) .nil)) 2 := .arg
    have w := a.right.left.right
    have z := a.right.left.left
    cases v with
    | none =>
      change u=.nil at hv
      subst u
      let failed := T.pair (.tag 0) .nil
      exact ⟨T.pair (.pair failed b) .nil,(a.right.yes (((z.no Within.literal).mk w).mk (Within.literal (y:=.nil)))).mono (by decide),
        ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,hb⟩⟩
    | some row =>
      obtain ⟨v,rfl,hr⟩ := hv
      have pay := a.left.left.mk (a.left.right.mk z.left)
      let ok := T.pair (.tag 1) (.pair (.pair f (.pair y v)) .nil)
      exact ⟨T.pair (.pair ok b) .nil,(a.right.yes (((z.yes (Within.literal.mk (pay.mk .literal))).mk w).mk (Within.literal (y:=.nil)))).mono (by decide),
        ⟨_,rfl,_,_,rfl,⟨rfl,⟨_,_,rfl,h,_,_,rfl,p,hr⟩,trivial⟩,hb⟩⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.reply_run
