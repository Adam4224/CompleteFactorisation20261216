module

public import BitYFlagRate

@[expose] public section

/-! A row reply continues directly into the installed archive body.
Failures and early factors preserve the entire supplied suffix. -/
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

def state (f x : T) (j : ℕ) := T.pair f (.pair x (num j))

noncomputable def body : T :=
  let s := T.snd (.snd .outer)
  let keep := T.mk (.mk (index 1) .arg) (.literal .nil)
  let rows := T.fst (.snd (index 1))
  let use := T.app (.app (.app (.app (.app (lambdas 5 archiveBody) (.fst s)) (.fst (.snd s))) rows)
    (.snd (.snd s))) .arg
  .branch (.fst (index 1)) keep (.branch (.snd (.fst (index 1))) use keep)

noncomputable def reader (f x : T) (j : ℕ) := T.pair (.lam body) (state f x j)
noncomputable def saved (f x : T) (j : ℕ) (t : T) := T.pair body (.pair t (reader f x j))
noncomputable def price (F : Family N k) (rs : Returned m) (packer : PivotRows s → PivotRows k)
    (j K : ℕ) (p : Outcome N (PivotRows s)) :=
  match p with
  | .row ws =>
    let ps := packer ws
    elapsed F rs ps j K (BitFlagScan.scan F rs ps).1 + 100
  | _ => 40

theorem response (hf : RFamily N k F f) (ready : Ready F f K) (hr : RRows m rs x)
    (pack : ∀ ps y, RPivots s ps y → RPivots k (packer ps) y)
    {p : Outcome N (PivotRows s)} (r : ROutcome N (RPivots s) p t) (j : ℕ) (bits : List Bool) :
    ∃ z,Call (saved f x j t) (.bits bits) z (price F rs packer j K p) ∧
      Response N k (solve F rs packer j p bits) z := by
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
      _,rfl,_,_,rfl,r,bitsR⟩
  | factor d h =>
    rw [show t.left=.tag 2 from r.1] at b
    exact ⟨.pair (.pair t (.bits bits)) .nil,Call.body
      ((b.yes (b.snd.yes keep)).mono (by simp only [price]; decide)),_,rfl,_,_,rfl,r,bitsR⟩
  | row ps =>
    rw [show t.left=.tag 1 from r.1] at b
    obtain ⟨z,c,h⟩ := applied hf ready hr (pack ps _ r.2.1) le_rfl j bits env
    have s : Within (.snd (.snd .outer)) env (state f x j) 5 := Within.outer.snd.snd
    refine ⟨z,Call.body ?_,h⟩
    exact (b.yes (b.snd.no (Within.app (.app (.app (.app (.app .lam s.left .lam)
      s.right.left .lam) a.snd.fst .lam) s.right.right .lam) stream c))).mono
      (by unfold price; dsimp only; omega)

end
end BitYFlagSolve
set_option linter.hashCommand false in
#print axioms BitYFlagSolve.response
