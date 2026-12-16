module

public import BitYPublicDriveBounds

@[expose] public section

/-! Quotas in the recursive argument and continuation are ordinary
binary natural numbers. Failed outcomes return to the very same loop. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Drive
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls)
open BitAuxiliaryPaidDrive (bill billedCandidate)
open BitAuxiliarySourceCursor (numericCharge)
open ReachedFloorCounterDraft (zeroCalls)
open BitYPre (lt_apply mod_apply)
open CommonField (flag)
variable {N tick raw alg cand i j : ℕ} {a b x y z ρ : T}
variable {own kid M h : ℕ} {on : Prop} {g v : T} {once : Pay (Result N Unit)}
def bump : T := .mk (add (add (.fst (index 2)) (index 9)) (.fst .arg))
  (merge (index 1) (.snd .arg))
def payload (r : T) := T.fst (.fst (.snd r))
def result (r : T) := T.fst (.snd (.snd (payload r)))
def unread (r : T) := tail (.snd r)
def resume : T :=
  let q := index 2
  let v := T.mk (.app predCode (.fst q))
    (.mk (sub (.fst (.snd q)) (.fst (.snd .arg)))
      (.mk (sub (.fst (.snd (.snd q))) (.fst (.snd (.snd .arg)))) (unread (index 1))))
  .app (.lam bump) (.app (.snd (.snd (.snd .outer))) v)
def done : T := .mk (add (.fst (index 1)) (index 8))
  (accept (.mk .arg (result (index 1))) (unread (index 1)))
def choose : T := .branch (.fst (result (index 1))) resume done
def check : T := .branch (.snd .arg)
  (.mk (add (.fst .arg) (index 7)) (.literal .nil))
  (.app (.lam choose) (charge (index 8) (payload .arg)))
def empty : T := .mk (.literal (num 0))
  (accept (.literal (.pair (rep zeroCalls) failed)) (.snd (.snd (.snd .arg))))
def loop : T := .branch (.fst .arg) empty
  (.branch (.fst (.snd .arg)) empty (.branch (.fst (.snd (.snd .arg))) empty
    (.app (.lam check) (.app (index 5) (.snd (.snd (.snd .arg)))))))
def body : T := .app (.lam loop) (.mk (index 3) (.mk (index 2) (.mk (index 1) .arg)))
def code := lambdas 7 body

def state (r a c : ℕ) (bits : List Bool) :=
  T.pair (num r) (.pair (num a) (.pair (num c) (.bits bits)))
def base (N tick : ℕ) (g : T) (ρ : T) :=
  frame g (lambdas 4 body) (frame (num tick) (lambdas 5 body) (frame (num N) (lambdas 6 body) ρ))
def origin (r a c : ℕ) (bits : List Bool) (ρ : T) :=
  frame (.bits bits) body (frame (num c) (.lam body)
    (frame (num a) (lambdas 2 body) (frame (num r) (lambdas 3 body) ρ)))

def originKey (r a c : ℕ) (bits : List Bool) (ρ : T) := T.pair (state r a c bits) ρ

def cap (N tick : ℕ) (g ρ : T) :=
  let st := ρ.left
  frame st.right.right.right body (frame st.right.right.left (.lam body)
    (frame st.right.left (lambdas 2 body) (frame st.left (lambdas 3 body)
      (base N tick g ρ.right))))

def env (N tick raw alg cand : ℕ) (g ρ : T) (bits : List Bool) :=
  frame (state (raw+1) (alg+1) (cand+1) bits) loop (cap N tick g ρ)

theorem out_run {t : T} {r : Result N Unit} {p : ℕ}
    (hr : RResult N r x) (u : Within a ρ (.pair (num p) (yes x t)) i) :
    Within (result a) ρ x.right.right.left (i+6) ∧
    OutcomeR N RWord r.outcome x.right.right.left := ⟨u.right.left.left.snd.snd.fst,hr.2.2.1⟩

theorem go_done {o : Outcome N Word} {p q : T}
    (h : OutcomeR N RWord o x) (yes : o.failedFlag = false)
    (u : Within a ρ x i) (v : Within q ρ y j) :
    Within (.branch (.fst a) p q) ρ y (i+j+2) := by
  have l := u.fst
  cases o with
  | failed => contradiction
  | row w =>
    rw [show x.left=.tag 1 from h.1] at l
    exact (l.yes v).mono (by omega)
  | factor d ok =>
    rw [show x.left=.tag 2 from h.1] at l
    exact (l.yes v).mono (by omega)

theorem go_next {o : Outcome N Word} {p q : T}
    (h : OutcomeR N RWord o x) (yes : o.failedFlag = true)
    (u : Within a ρ x i) (v : Within p ρ y j) :
    Within (.branch (.fst a) p q) ρ y (i+j+2) := by
  have l := u.fst
  cases o with
  | failed =>
    rw [show x.left=.tag 0 from h.1] at l
    exact (l.no v).mono (by omega)
  | row | factor => contradiction

end Drive
end BitYPublic
