module

public import BitYSourceInvoke

@[expose] public section

/-! Each descended label is a certified prime from an accepted report.
Its guard compares just the two cutoffs. The base case of a top launch
returns the empty word, internal children return failed. -/
namespace BitYSource.Climb
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq fstFast sndFast)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L D : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {on : Prop} {fee : ReportFee}

open BitPrivateRecursiveInput (Schedule Level legalTest)
open Rank.Region (power power_run power_bound Width)
open BitYPre (le_apply succ_apply)
open BitYArithmetic (powStepCost powCost)
open Rank (Region)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
variable {S : Schedule} {h p m : ℕ} {g v loopCode : T} {f : Kids.Branch N}
  {a : Region N} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def pair (h j : ℕ) (u : T) := T.pair (num h) (.pair (num j) u)
def Again (on : Prop) (f : Kids.Branch N) (g : T) (h j K : ℕ) :=
  ∀ p : ℕ, p.Prime → p.size≤3*N.size+1 → ∀ t bits, ∃ z m,
    Call g (pair h j (Kids.arg p t bits)) z m ∧ RReply N RWord (f p t bits) z ∧
    (on → m≤K)
def Thin (f : Kids.Branch N) (W : ℕ) :=
  ∀ p : ℕ, p.Prime → p.size≤3*N.size+1 → ∀ t bits w r, f p t bits=some (.row w,r) → w.length≤W

def guarded (l : Bool) (S : Schedule) (f : Kids.Branch N) : Kids.Branch N :=
  fun p t => if p≤2^S.terminal then (if l then ret (.row []) else ret .failed)
    else if p≤2^S.maxLabel then f p t else ret .failed

def test (x y : T) := (leCode.app x).app (power y)
def testCost (p e : ℕ) := powCost 2 e+38*min p.size (2^e).size+38
def testMax (N M : ℕ) := M*powStepCost (M+1)+38*(3*N.size+1)+56
def toll (N M : ℕ) := 2*testMax N M+100
theorem test_run {n e : ℕ} (u : Within x ρ (num n) i) (w : Within y ρ (num e) j) :
    Within (test x y) ρ (.bit (decide (n≤2^e))) (i+j+testCost n e) :=
  (le_apply u (power_run w)).mono (by unfold testCost; omega)
theorem test_le {e : ℕ} (u : p.size≤3*N.size+1) (w : e≤M) : testCost p e≤testMax N M := by
  have h₁ := power_bound w
  unfold testCost testMax
  omega

def gate (l : Bool) :=
  let r := T.outer.snd.snd
  let s := r.snd.snd
  let b := T.arg.snd.snd
  T.branch (test T.arg.fst s.fst)
    (.branch (test T.arg.fst s.snd.fst) (accept (.literal failed) b)
      (.app r (.mk T.outer.fst (.mk T.outer.snd.fst .arg))))
    (accept (.literal (if l then row .nil else failed)) b)

theorem ready (l : Bool) (r : RSchedule S v)
    (levels : on → S.terminal≤M ∧ S.maxLabel≤M) (a : Region N)
    (child : Again on f (.pair loopCode (.pair a.header v)) h j K)
    (thin : on → Thin f W) :
    Kids.Ready on (guarded l S f)
      (.pair (gate l) (pair h j (.pair loopCode (.pair a.header v)))) W (toll N M+K) := by
  intro p prime small t bits
  let k := T.pair loopCode (.pair a.header v)
  let e := frame (Kids.arg p t bits) (gate l) (pair h j k)
  have x : Within .arg e (Kids.arg p t bits) 2 := .arg
  have u : Within .outer e (pair h j k) 3 := .outer
  have top := u.right.right.right.right.fst
  rw [show v.left=num S.terminal from r.1] at top
  have endp := u.right.right.right.right.snd.fst
  rw [show v.right.left=num S.maxLabel from r.2.1] at endp
  have q := test_run x.left top
  have d := test_run x.left endp
  have lim (paid : on) := test_le small (levels paid).1
  have lim' (paid : on) := test_le small (levels paid).2
  by_cases e₀ : p≤2^S.terminal
  · rw [decide_eq_true e₀] at q
    simp only [guarded,ite_eq_left e₀]
    cases l
    · refine ⟨_,_,Call.body (q.yes (accept_run .literal x.right.right)),
        ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun paid=>⟨?_,?_⟩⟩
      · have z := lim paid; unfold toll; omega
      · intro w t eq; cases eq
    · refine ⟨_,_,Call.body (q.yes (accept_run .literal x.right.right)),
        ⟨_,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits bits⟩,fun paid=>⟨?_,?_⟩⟩
      · have z := lim paid; unfold toll; omega
      · intro w t eq; cases eq; exact Nat.zero_le _
  rw [decide_eq_false e₀] at q
  simp only [guarded,ite_eq_right e₀]
  by_cases e₁ : p≤2^S.maxLabel
  · rw [decide_eq_true e₁] at d
    rw [ite_eq_left e₁]
    obtain ⟨out,i,go,ok,le⟩ := child p prime small t bits
    refine ⟨_,_,Call.body (q.no (d.yes (go.run u.right.right
      (u.left.mk (u.right.left.mk x))))),ok,fun paid=>⟨?_,thin paid p prime small t bits⟩⟩
    have z := lim paid
    have z' := lim' paid
    have z'' := le paid
    unfold toll; omega
  rw [decide_eq_false e₁] at d
  rw [ite_eq_right e₁]
  refine ⟨_,_,Call.body (q.no (d.no (accept_run .literal x.right.right))),
    ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun paid=>⟨?_,?_⟩⟩
  · have z := lim paid
    have z' := lim' paid
    unfold toll; omega
  · intro w t eq; cases eq

theorem rec_guard (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (l : Bool) (r : RSchedule S v)
    (levels : on → S.terminal≤M ∧ S.maxLabel≤M) (a : Region N)
    (child : Again on f (.pair loopCode (.pair a.header v)) h j K)
    (thin : on → Thin f W) :
    Kids.Ready on (fun p t bits => if l && decide (p≤2^S.terminal) then ret (.row []) bits
      else if legalTest S.terminal S.maxLabel p then f p t bits else ret .failed bits)
      (.pair (gate l) (pair h j (.pair loopCode (.pair a.header v)))) W (toll N M+K) := by
  intro p prime small t bits
  have eq : (if l && decide (p≤2^S.terminal) then ret (.row []) bits
      else if legalTest S.terminal S.maxLabel p then f p t bits else ret .failed bits) =
      guarded l S f p t bits := by
    have hit := (NativeLiteralPrimeTest.correct rh grh p).mpr prime
    cases l <;> by_cases left : p≤2^S.terminal <;> by_cases right : p≤2^S.maxLabel <;>
      simp [guarded,legalTest,hit,left,right,show (2^S.terminal < p) ↔ ¬p≤2^S.terminal from not_le.symm]
  simp only [eq]
  exact ready l r levels a child thin p prime small t bits

end
end BitYSource.Climb
set_option linter.hashCommand false in
#print axioms BitYSource.Climb.ready
