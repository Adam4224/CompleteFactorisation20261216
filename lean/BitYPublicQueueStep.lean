module

public import BitYPublicMap

@[expose] public section

/-! One charged nonempty public queue iteration. -/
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

namespace Queue

variable {N s p tick : ℕ} {ps : List ℕ} {f : ℕ → Pay (Outcome N (Datum s))}

def stepBill (t p : ℕ) (z : OutcomeBill N (Datum s)) (next : Pay (Outcome N (Entries s))) :
    OutcomeBill N (Entries s) :=
  match z.2 with
  | none => (t+z.1,none)
  | some (.failed,bits) => (t+z.1,some (.failed,bits))
  | some (.factor d h,bits) => (t+z.1,some (.factor d h,bits))
  | some (.row w,bits) => join t z.1 p w (next bits)

theorem cons (t p : ℕ) (f : ℕ → Pay (Outcome N (Datum s))) (ps : List ℕ) (bits : List Bool) :
    queue t f (p::ps) bits = stepBill t p (f p bits) (queue t f ps) := by
  simp only [queue,BitAuxiliaryPaidPoint.extra,BitAuxiliaryPaidDrive.bind,stepBill]
  rcases (f p bits).2 with _|⟨o,b⟩
  · rfl
  cases o with
  | failed | factor => rfl
  | row w =>
    have E : (consReturned (p,1) w : Outcome N (Entries s) → _) = mapRow (fun l => ((p,1),w)::l) := by
      funext x
      cases x <;> rfl
    simp only [E]
    rfl

def merge : T := mergeTerm (index 6) (.fst (index 1)) (.fst (.fst (index 2)))
  (value (.snd (index 1))) .arg
def stop : T := .mk (add (index 5) (.fst .arg)) (.snd .arg)
def cont : T := .app (.lam merge) (.app (.snd .outer)
  (.mk (.snd (.fst (index 1))) (tail (.snd .arg))))
def check : T := isRow (.snd .arg) stop cont
def loop : T := .branch (.fst .arg)
  (.mk (.literal (num 0)) (accept (.literal (row .nil)) (.snd .arg)))
  (.app (.lam check) (.app (.app (index 3) (.fst (.fst .arg))) (.snd .arg)))
def body : T := .app (.lam loop) (.mk (index 1) .arg)
def code := lambdas 6 body

def cap (tick : ℕ) (g r b ρ : T) :=
  frame b body (frame r (.lam body) (frame g (lambdas 2 body) (frame (num tick) (lambdas 3 body) ρ)))
def round (M K : ℕ) := 200*M.size+K+300
def price (m M K : ℕ) := m*round M K+20

variable {M K m U : ℕ} {on : Prop} {u v r g b ρ : T}
  {next : Pay (Outcome N (Entries s))}

def Result (on : Prop) (k : ℕ) (c ρ : T) (z : OutcomeBill N (Entries s)) (u : ℕ) :=
  ∃ y j, Within c ρ y j ∧ ROutcome N (REntries s) z y ∧ (on → j ≤ k ∧ z.1 ≤ u)

theorem step_run {z : OutcomeBill N (Datum s)}
    (hz : ROutcome N (RDatum s) z u) (tail_run' :
      ∀ bits, Result on (price m M K) loop
        (frame (.pair v (.bits bits)) loop (cap tick g r b ρ))
        (next bits) (m*(tick+U)))
    (h : on → z.1 ≤ U) (le : (m+1)*(tick+U) ≤ M) (t : T) :
    Result on (price m M K + 200*M.size+250) check
      (frame u check (frame (.pair (.pair (num p) v) t) loop (cap tick g r b ρ)))
      (stepBill tick p z next) ((m+1)*(tick+U)) := by
  rcases z with ⟨a,o⟩
  obtain ⟨_,x,rfl,rfl,hx⟩ := hz
  let e := frame (.pair (num a) x) check
    (frame (.pair (.pair (num p) v) t) loop (cap tick g r b ρ))
  have aa : Within .arg e (.pair (num a) x) 2 := .arg
  have tt : Within (index 5) e (num tick) 12 := indexed 5 rfl
  have off := (add_apply tt aa.left).mk aa.right
  rw [Nat.succ_mul] at le
  have small (h' : on) : tick.size ≤ M.size ∧ a.size ≤ M.size ∧ tick+a ≤ (m+1)*(tick+U) := by
    have ha : a≤U := h h'
    rw [Nat.succ_mul]
    exact ⟨Nat.size_le_size (by omega),Nat.size_le_size (by omega),by omega⟩
  rcases o with _|⟨out,bits⟩
  · change x=.nil at hx
    subst x
    refine ⟨_,_,isRow_none aa.right off,⟨_,_,rfl,rfl,rfl⟩,fun h' => ?_⟩
    obtain ⟨sm,sa,ss⟩ := small h'
    exact ⟨by omega,ss⟩
  obtain ⟨_,rfl,w,y,rfl,hw,hy⟩ := hx
  cases out with
  | failed =>
    refine ⟨_,_,isRow_failed aa.right hw.1 off,
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨hw.1,trivial⟩,hy⟩,fun h' => ?_⟩
    obtain ⟨sm,sa,ss⟩ := small h'
    exact ⟨by omega,ss⟩
  | factor d cert =>
    refine ⟨_,_,isRow_factor aa.right hw.1 off,
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨hw.1,hw.2.1,hw.2.2.1,trivial⟩,hy⟩,fun h' => ?_⟩
    obtain ⟨sm,sa,ss⟩ := small h'
    exact ⟨by omega,ss⟩
  | row d =>
    obtain rfl := input_eq hy
    obtain ⟨z,j,ev,hz,hj⟩ := tail_run' bits
    have orig : Within (index 1)
        (frame (.pair (num a) (yes w (.bits bits))) check
          (frame (.pair (.pair (num p) v) t) loop (cap tick g r b ρ)))
        (.pair (.pair (num p) v) t) 4 := indexed 1 rfl
    have recCall := Within.app Within.outer.right
      (orig.left.right.mk (tail_run aa.right)) ev
    let env := frame z merge
      (frame (.pair (num a) (yes w (.bits bits))) check
        (frame (.pair (.pair (num p) v) t) loop (cap tick g r b ρ)))
    have head : Within (index 1) env (.pair (num a) (yes w (.bits bits))) 4 :=
      indexed 1 rfl
    have old : Within (index 2) env (.pair (.pair (num p) v) t) 6 := indexed 2 rfl
    obtain ⟨out,eo,ho⟩ := merge_run hz hw.2.1
      (indexed 6 (ρ:=env) (x:=num tick) rfl) head.left old.left.left
      (val_run head.right rfl) Within.arg
    refine ⟨_,_,isRow_yes aa.right hw.1 (Within.app .lam recCall eo),ho,fun h' => ?_⟩
    obtain ⟨sm,sa,ss⟩ := small h'
    obtain ⟨sj,sz⟩ := hj h'
    have ha : a≤U := h h'
    have s1 := Nat.size_le_size (show (next bits).1 ≤ M by omega)
    have s2 := Nat.size_le_size (show a+(next bits).1 ≤ M by omega)
    refine ⟨by omega,?_⟩
    change tick+(a+(next bits).1) ≤ _
    rw [Nat.succ_mul]
    omega

end Queue
end BitYPublic
#print axioms BitYPublic.Queue.step_run
