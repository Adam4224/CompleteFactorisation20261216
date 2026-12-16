module

public import BitYSourceDescent

@[expose] public section

/-! A private success stores the parent label and the actual two
reports. Internal successes restore the omitted parent factor. -/
namespace BitYSource.Point
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame input_eq)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report reject)
open FifthRecursiveSourceTransaction (Result)
open BitPrivatePointInput (rawTest acceptTest)
open BitYSource.Frame (Event expense retain)
open Floor.Rank (encode)
open BitYPre (indexed)
open BitYSparse (GoodReport)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
noncomputable section

variable {N p a b y Y base m i j k l n W M K A C : ℕ} {rat alg : Report}
  {ρ d e g x t : T} {on inner : Prop} {bits : List Bool} {v : ℕ×ℕ}
  {f : Kids.Branch N} {bad : ℤ} {localFrame : Bool}

def parent (localFrame : Bool) (p : ℕ) (v : ℕ×ℕ) (rat alg : Report) : Atom :=
  ⟨p,v,rat.factors,if localFrame then (p,1)::alg.factors else alg.factors⟩

def won (localFrame : Bool) (out : Outcome N Word) : Result N Unit :=
  ⟨⟨none,true,true,if localFrame then false else !out.failedFlag⟩,(),out⟩

def accepted (localFrame : Bool) (p : ℕ) (v : ℕ×ℕ) (rat alg : Report) (res : reply N Word) : Event N :=
  (mapReply (fun ws=>parent localFrame p v rat alg::ws) res).map
    fun z=>(won localFrame z.1,z.2)

theorem accepted_cost (res : reply N Word) :
    expense A C (accepted localFrame p v rat alg res)=A+C := by
  unfold accepted
  rcases mapReply _ res with _|⟨z,s⟩
  · rfl
  change 1*A+1*C=A+C
  simp

def applyFrame (localFrame : Bool) (u : Event N) : Event N :=
  if localFrame then u.map fun r=>(ReachedInternalLiveDraft.internalize r.1,r.2) else u

theorem accepted_exact (localFrame : Bool) (p : ℕ) (v : ℕ×ℕ) (rat alg : Report)
    (u : reply N (List Word)) :
    applyFrame localFrame (u.map fun z=>
      let ans := FifthRecursiveSourceExecution.sourceCommit N p v rat alg z.1
      (⟨⟨none,true,true,!ans.failedFlag⟩,(),ans⟩,z.2)) =
    accepted localFrame p v rat alg (mapReply List.flatten u) := by
  rcases u with _|⟨out,s⟩
  · cases localFrame <;> rfl
  cases localFrame <;> cases out <;> rfl

def label (inside : Bool) (p alg : T) := if inside then
  T.mk (.mk p (.literal (num 1))) alg.fst else alg.fst

def atom (inside : Bool) (p v rat alg : T) :=
  T.mk p (.mk v (.mk rat.fst (.mk (label inside p alg) (.literal .nil))))

theorem atom_run {P V R D u w : T} (localFrame : Bool)
    (hp : Within P ρ (num p) i) (hv : Within V ρ (encode v) j)
    (hr : Within R ρ u k) (hs : Within D ρ w l)
    (r : RReport rat u) (s : RReport alg w) :
    ∃ z, Within (atom localFrame P V R D) ρ z (2*i+j+k+l+12) ∧
      RAtom (parent localFrame p v rat alg) z := by
  cases localFrame
  · exact ⟨_,(hp.mk (hv.mk (hr.fst.mk (hs.fst.mk .literal)))).mono (by omega),
      rfl,⟨_,_,rfl,rfl,rfl⟩,r.1,s.1,trivial⟩
  · have a₀ := (hp.mk (Within.literal (y:=num 1))).mk hs.fst
    exact ⟨_,(hp.mk (hv.mk (hr.fst.mk (a₀.mk .literal)))).mono (by omega),
      rfl,⟨_,_,rfl,rfl,rfl⟩,r.1,⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,s.1⟩,trivial⟩

def pack := T.branch .arg (.literal .nil)
  (.mk (.literal (num 1)) (.mk (.literal (num 1)) .arg))

theorem pack_run {u : reply N Word} (localFrame : Bool) (r : RReply N RWord u x) (ρ : T) :
    ∃ z, Within pack (frame x pack ρ) z 10 ∧
      retain (u.map fun y=>(won localFrame y.1,y.2)) z := by
  rcases u with _|⟨o,s⟩
  · change x=.nil at r
    subst x
    exact ⟨_,(Within.no .arg .literal).mono (by omega),rfl⟩
  obtain ⟨_,rfl,w,t,rfl,hw,ht⟩ := r
  obtain rfl := input_eq ht
  exact ⟨_,(Within.yes .arg (.mk .literal (.mk .literal .arg))).mono (by omega),w,rfl,hw⟩

def save (localFrame : Bool) (P V R D : T) :=
  T.app (.lam pack) (mapTree .arg (.mk (atom localFrame P V R D) (BitYPublic.value .arg)))

theorem save_run {P V R D u w : T} {res : reply N Word}
    (localFrame : Bool) (hp : Within P ρ (num p) i) (hv : Within V ρ (encode v) j)
    (hr : Within R ρ u k) (hs : Within D ρ w l)
    (r : RReport rat u) (s : RReport alg w)
    (z : RReply N RWord res x) (arg : Within .arg ρ x 2) :
    ∃ y, Within (save localFrame P V R D) ρ y (2*i+j+k+l+70) ∧
      retain (accepted localFrame p v rat alg res) y := by
  obtain ⟨a,e,h⟩ := atom_run localFrame hp hv hr hs r s
  obtain ⟨t,ev,rep⟩ := map_run (S:=RWord) (j:=2*i+j+k+l+19)
    (c:=.mk (atom localFrame P V R D) (BitYPublic.value .arg))
    (fun ws=>parent localFrame p v rat alg::ws) z arg
    (fun _ _ ok got=>⟨_,e.mk got,_,_,rfl,h,ok⟩)
  obtain ⟨out,call,ok⟩ := pack_run localFrame rep ρ
  exact ⟨_,(Within.app .lam ev call).mono (by omega),ok⟩

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.save_run
