module

public import BitYFlagSolve

@[expose] public section

/-! Retain the access bound of the exact family in every successful row
reply. The unrestricted family relation alone hides this information. -/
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


def Resident (K N k : ℕ) : Rel (ReachedPublicCursor.Public N k) :=
  fun out v => match out with
  | .row row => Ready row.1 v.right.left.left K
  | _ => True

abbrev Retained (K N k : ℕ) := RO (RP (Resident K N k) (RL RB))

theorem retain_reply {K N k : ℕ} {F : Family N k} {ps : PivotRows k}
    {q : Answer} {f y t : T} (h : Ready F f K) (p : RPivots k ps y)
    (r : RAnswer q t) (ρ : T) :
    ∃ z, Within replyBody (push (.pair (.pair f y) t) replyBody ρ) z 80 ∧
      Retained K N k (reply F ps q) z := by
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
        ⟨_,rfl,_,_,rfl,trivial,hb⟩⟩
    | some row =>
      obtain ⟨v,rfl,hr⟩ := hv
      have pay := a.left.left.mk (a.left.right.mk z.left)
      let ok := T.pair (.tag 1) (.pair (.pair f (.pair y v)) .nil)
      exact ⟨T.pair (.pair ok b) .nil,(a.right.yes (((z.yes (Within.literal.mk (pay.mk .literal))).mk w).mk (Within.literal (y:=.nil)))).mono (by decide),
        ⟨_,rfl,_,_,rfl,h,hb⟩⟩

end
end BitYFlag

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

open BitYSparseMount (data vec)
open BitYSparseCode (push)
open BitYProbeCount (packList)
open BitYPublic (RRows RRecords RPair RWord)
open NativePhysicalPrepared (Returned)
open NativeObservedArchive (PivotRows)
open BitSparseResidentLayout (archiveFlags)
open SparseParityRuns (flags)
open RetainedColumnCodes (code)
open LiteralPublicFlags (emit)
variable {N k K B m : ℕ} {F : Family N k} {f x y : T}

open BitYSparseMount (append_run appendBody lengthBody length_run vec_map)
open BitYSparseCode (tick)
open BitFlagScan (scan peak_spec)
variable {rs : Returned m} {ps : PivotRows k}


open BitYSparseMount (run issue chartBody chartCost)
open BitYSparseCode (paid idx)
open BitYSparseCore (RMount coreBody coreCost core_counted)
open BitSparsePaidMounted (solve)
open BitYPacket (cost solve_counted RAnswer)

open BitXUncut (archive)


theorem retain_applied (h : Ready F f K)
    (pr : RRows m rs x) (pv : RPivots k ps y)
    (room : (scan F rs ps).1≤B) (j : ℕ) (bits : List Bool) (ρ : T) :
    ∃ z, Within archiveBody (inner f x y j bits ρ) z (elapsed F rs ps j K B) ∧
      Retained K N k (archive F rs ps j bits) z := by
  let env := inner f x y j bits ρ
  have a := idx 4 f (env:=env) rfl
  have b := idx 3 x (env:=env) rfl
  have c := idx 2 y (env:=env) rfl
  have tab := Within.app .lam (a.mk (b.mk c)) (table_run h pr pv room env)
  let mat := T.pair (num (rs.length+ps.length)) (table F rs ps)
  let ctx := push mat inject env
  have u : Within .arg ctx mat 2 := .arg
  have packet := Within.app .lam tab (u.left.mk (u.right.mk
    ((idx 2 (num j) (env:=ctx) rfl).mk (idx 1 (.bits bits) (env:=ctx) rfl))))
  obtain ⟨t,e,r⟩ := mounted room j bits env
  have ans := Within.app .lam packet e
  obtain ⟨z,g,hz⟩ := retain_reply h pv r env
  exact ⟨z,(Within.app .lam ((a.mk c).mk ans.left) g).mono (by unfold elapsed; omega),hz⟩


end
end BitYFlag

namespace BitYFlagSolve
open BitXCode BitYCost BitYFlag
open BitYPublic (RRows)
open BitYSparseCode (push idx)
open NativeMixedLedger (Family FieldSlot)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
open MainInternalChildLoop (Outcome)
open BitXUncut (solve)
open BitYProbeCount (lambdas)
open BitXCode (index)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
noncomputable section
variable {N m k s B K j : ℕ} {F : Family N k} {rs : Returned m}
  {f x y t : T} {packer : PivotRows s → PivotRows k}


theorem retain_response (ready : Ready F f K) (hr : RRows m rs x)
    (pack : ∀ ps y, RPivots s ps y → RPivots k (packer ps) y)
    {p : Outcome N (PivotRows s)} (r : ROutcome N (RPivots s) p t) (j : ℕ) (bits : List Bool) :
    ∃ z,Call (saved f x j t) (.bits bits) z (price F rs packer j K p) ∧
      Retained K N k (solve F rs packer j p bits) z := by
  let env := T.pair (.bits bits) (saved f x j t)
  have a := idx 1 t (env:=env) rfl
  have b := a.fst
  have stream : Within .arg env (.bits bits) 2 := .arg
  have keep := (a.mk stream).mk (Within.literal (y:=.nil))
  have bitsR : RL RB bits (.bits bits) := by
    clear env a b stream keep
    induction bits with
    | nil => rfl
    | cons c cs ih => exact ⟨_,_,rfl,rfl,ih⟩
  cases p with
  | failed =>
    rw [show t.left=.nil from r.1] at b
    exact ⟨.pair (.pair t (.bits bits)) .nil,Call.body ((b.no keep).mono (by simp only [price]; decide)),
      _,rfl,_,_,rfl,trivial,bitsR⟩
  | factor d h =>
    rw [show t.left=.tag 2 from r.1] at b
    exact ⟨.pair (.pair t (.bits bits)) .nil,Call.body
      ((b.yes (b.snd.yes keep)).mono (by simp only [price]; decide)),_,rfl,_,_,rfl,trivial,bitsR⟩
  | row ps =>
    rw [show t.left=.tag 1 from r.1] at b
    obtain ⟨z,c,h⟩ := retain_applied ready hr (pack ps _ r.2.1) le_rfl j bits env
    have s : Within (.snd (.snd .outer)) env (state f x j) 5 := Within.outer.snd.snd
    refine ⟨z,Call.body ?_,h⟩
    exact (b.yes (b.snd.no (Within.app (.app (.app (.app (.app .lam s.left .lam)
      s.right.left .lam) a.snd.fst .lam) s.right.right .lam) stream c))).mono
      (by unfold price; dsimp only; omega)

end
end BitYFlagSolve

#print axioms BitYFlagSolve.retain_response
