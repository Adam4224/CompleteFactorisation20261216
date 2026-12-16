module

public import BitYFlagMode

@[expose] public section

/-! Strip construction and exact population of the compiled trial. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitPrivateBudgetedRank (Strip)
open BitYPublic.Floor.Strip (RStrip)

noncomputable def entry := YPrograms.code.BitAuxiliaryPaidTrial.trial
noncomputable def start := (T.right^[15]) entry
noncomputable def countBody := start.right.left.right
noncomputable def bindBody := countBody.right.left.right

def place : List T→T→T→T
  | [],_,ρ=>ρ
  | v::vs,p,ρ=>place vs p.right (push v p.right ρ)

def env (C : Context) (R : Frame) (u g ρ : T) :=
  place [.nil,.nil,num C.fee,num C.N,num C.S.height,num R.width,num C.S.base,
    num R.child,u,num C.Q,num C.r,num C.n,C.v,integer C.bad,g] entry ρ

def strip (C : Context) (R : Frame) (m : Mode) : Strip :=
  ⟨m.prime,C.S.height,R.width,C.Q,C.r,(LateAuxiliaryFloorRank.residue C.Q C.r m).val⟩
def encode (s : Strip) :=
  T.pair (num s.q) (.pair (num s.M) (.pair (num s.V) (.pair (num s.Q)
    (.pair (num s.r) (.pair (num s.slope) .nil)))))
def issue (s : Strip) (e : T) :=
  push (Floor.Rank.encode (count s)) bindBody (push (encode s) countBody e)
def debit (C : Context) (R : Frame) (m : Mode) :=
  price m.prime C.Q C.r + Floor.Strip.price (strip C R m)+2000

theorem population {C : Context} {R : Frame} {m : Mode} {u g ρ f : T}
    (h : RMode m u) (pos : 0 < m.prime)
    (b : Within bindBody (issue (strip C R m) (env C R u g ρ)) f k) :
    Within start (env C R u g ρ) f (debit C R m+k) := by
  let e := env C R u g ρ
  let s := strip C R m
  have hm := idx 6 u (env:=e) rfl
  have hq := idx 5 (num C.Q) (env:=e) rfl
  have hr := idx 4 (num C.r) (env:=e) rfl
  have hp := prime h hm
  have r := take_val pos hp (slope h pos hq hr hm)
  have x := hp.mk ((idx 10 (num C.S.height) (env:=e) rfl).mk
    ((idx 9 (num R.width) (env:=e) rfl).mk (hq.mk (hr.mk (r.mk (Within.literal (y:=.nil)))))))
  have repr : RStrip s (encode s) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have t := Floor.Strip.counted repr (idx 0 (encode s) (env:=push (encode s) countBody e) rfl)
  exact (Within.app .lam x (.app .lam t b)).mono (by unfold debit; dsimp only [s]; omega)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.population
