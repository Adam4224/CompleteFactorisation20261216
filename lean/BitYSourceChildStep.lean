module

public import BitYSourceDrive
public import BitYPublicFlatten

@[expose] public section

/-! Execute and concatenate children in the order specified by the
report. Unlike eager flattening, this copies no prefix of a failed list. -/
namespace BitYSource.Kids
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame input_eq)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateChildrenInput (children childList descend)
open FifthSourceIncidence (pointSlope)
open BitYPre (indexed)
open BitYSource.Frame (ResultBound pred_run)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {N m q i j k W M K L : ℕ} {qs : List ℕ}
  {p ρ b c x y g t : T} {on : Prop} {bits : List Bool} {v : ℕ×ℕ}

abbrev Branch (N : ℕ) := ∀ q : ℕ, ZMod q → Input (Outcome N Word)
variable {f : Branch N}

def read (f : Branch N) (v : ℕ×ℕ) (q : ℕ) := f q (pointSlope q v)
def walk (f : Branch N) (v : ℕ×ℕ) (m : ℕ) (qs : List ℕ) : Input (Outcome N Word) :=
  fun bits=>mapReply List.flatten (children (read f v) m qs bits)
def step (u : reply N Word) (more : Input (Outcome N Word)) : reply N Word :=
  match u with
  | none => none
  | some (.failed,t) => some (.failed,t)
  | some (.factor d h,t) => some (.factor d h,t)
  | some (.row w,t) => mapReply (w++·) (more t)

theorem cons (bits : List Bool) :
    walk f v (m+1) (q::qs) bits = step (read f v q bits) (walk f v m qs) := by
  simp only [walk,children,thenRead,transform]
  rcases read f v q bits with _|⟨o,t⟩
  · rfl
  cases o with
  | failed | factor => rfl
  | row w =>
    simp only [step,walk,thenRead]
    rcases children (read f v) m qs t with _|⟨o,u⟩
    · rfl
    cases o <;> rfl

def merge := mapTree .arg (Commit.append (value (index 1)) (value .arg))
def back := isRow .arg .arg (.app (.lam merge) (.app (.snd .outer)
  (.mk (.snd (.fst (index 1))) (.mk (.app predCode (.fst (.snd (index 1)))) (tail .arg)))))
def group (l : T) (m : ℕ) (b : T) := T.pair l (.pair (num m) b)

theorem step_run {u : reply N Word} {more : Input (Outcome N Word)}
    (hu : RReply N RWord u y)
    (len : on → ∀ w t, u=some (.row w,t) → w.length≤W)
    (later : ∀ tail, ResultBound on p (frame (group x m (.bits tail)) p ρ)
      (more tail) K) (q : ℕ) (bits : List Bool) :
    ResultBound on back (frame y back (frame (group (.pair (num q) x) (m+1) (.bits bits)) p ρ))
      (step u more) (K+30*W+15*(m+1).size+160) := by
  let l := group (.pair (num q) x) (m+1) (.bits bits)
  let e := frame y back (frame l p ρ)
  have a : Within .arg e y 2 := .arg
  rcases u with _|⟨o,t⟩
  · change y=.nil at hu
    subst y
    exact ⟨_,_,isRow_none a a,rfl,fun _=>by omega⟩
  obtain ⟨_,rfl,w,b',rfl,hw,ht⟩ := hu
  cases o with
  | failed =>
    exact ⟨_,_,isRow_failed a hw.1 a,
      ⟨_,rfl,_,_,rfl,⟨hw.1,trivial⟩,ht⟩,fun _=>by omega⟩
  | factor d cert =>
    exact ⟨_,_,isRow_factor a hw.1 a,
      ⟨_,rfl,_,_,rfl,⟨hw.1,hw.2.1,hw.2.2.1,trivial⟩,ht⟩,fun _=>by omega⟩
  | row word =>
    obtain rfl := input_eq ht
    obtain ⟨out,j,recRun,hr,bd⟩ := later t
    have old : Within (index 1) e l 4 := indexed 1 rfl
    have visit := Within.app Within.outer.right
      (old.left.right.mk ((pred_run old.right.left).mk (tail_run a))) recRun
    let mid := frame out merge e
    have head : Within (index 1) mid (yes w (.bits t)) 4 := indexed 1 rfl
    obtain ⟨res,rn,r⟩ := map_run (S:=RWord) (j:=30*word.length+44)
      (c:=Commit.append (value (index 1)) (value .arg))
      (word++·) hr (Within.arg (f:=.pair merge e)) (fun v tree rep get=>by
        obtain ⟨z,hz,run⟩ := Commit.append_body hw.2.1 rep
        exact ⟨z,(Commit.append_run run (val_run head rfl) get).mono (by omega),hz⟩)
    refine ⟨_,_,isRow_yes a hw.1 (Within.app .lam visit rn),r,fun h=>?_⟩
    have small := bd h
    have l' := len h _ _ rfl
    omega

end
end BitYSource.Kids
set_option linter.hashCommand false in
#print axioms BitYSource.Kids.step_run
