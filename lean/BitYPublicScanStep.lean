module

public import BitYPublicMap
public import BitYProbeCountRetry

@[expose] public section

/-! Iterate directly over the field draw spine, maintaining its index
for the coefficient and bad-prime closures. -/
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

namespace Scan

variable {N m offset tick M K U : ℕ} {X : Type} {R : Rel X} {on : Prop}
  {u v r run ρ : T} {next : Pay (Outcome N X)}

def stepBill (t : ℕ) (z : OutcomeBill N X) (next : Pay (Outcome N X)) : OutcomeBill N X :=
  match z.2 with
  | some (.failed,bits) => (t+(z.1+(next bits).1),(next bits).2)
  | _ => (t+z.1,z.2)

theorem cons (t : ℕ) (f : Fin (m+1) → Pay (Outcome N X)) (bits : List Bool) :
    scan t (m+1) f bits = stepBill t (f 0 bits) (scan t m (fun i => f i.succ)) := by
  simp only [scan,BitAuxiliaryPaidPoint.extra,BitAuxiliaryPaidDrive.bind,stepBill]
  generalize f 0 bits = z
  rcases z with ⟨_,_|⟨o,b⟩⟩
  · rfl
  cases o <;> rfl

def finish : T := .mk (add (index 11) (add (.fst (index 1)) (.fst .arg))) (.snd .arg)
def stop : T := .mk (add (index 10) (.fst .arg)) (.snd .arg)
def cont : T := .app (.lam finish) (.app (.snd .outer)
  (.mk (.snd (.fst (index 1))) (.mk (.app succCode (.fst (.snd (index 1))))
    (tail (.snd .arg)))))
def check : T := isFailed (.snd .arg) stop cont
def loop (run : T) : T := .branch (.fst .arg)
  (.mk (.literal (num 0)) (accept (.literal failed) (.snd (.snd .arg))))
  (.app (.lam check) (.app (.lam run) (.mk (.fst (.fst .arg)) (.snd .arg))))

def round (M K : ℕ) := 200*M.size+K+300
def price (m M K : ℕ) := m*round M K+20
def state (v : T) (i : ℕ) (bits : List Bool) := T.pair v (.pair (num i) (.bits bits))

def Result (on : Prop) (R : Rel X) (k : ℕ) (c ρ : T) (z : OutcomeBill N X) (u : ℕ) :=
  ∃ y j, Within c ρ y j ∧ ROutcome N R z y ∧ (on → j ≤ k ∧ z.1 ≤ u)
def Tick (ρ : T) (tick : ℕ) := ((fun t : T => t.right.right)^[8] ρ).left=num tick

theorem step_run {z : OutcomeBill N X}
    (hz : ROutcome N R z u) (tickVal : Tick ρ tick) (tail_run' :
      ∀ bits, Result on R (price m M K) (loop run)
        (frame (state v (offset+1) bits) (loop run) ρ)
        (next bits) (m*(tick+U)))
    (h : on → z.1 ≤ U) (le : (m+1)*(tick+U) ≤ M) (lo : offset ≤ M) (bits : List Bool) :
    Result on R (price m M K + 200*M.size+250) check
      (frame u check (frame (state (.pair r v) offset bits) (loop run) ρ))
      (stepBill tick z next) ((m+1)*(tick+U)) := by
  rcases z with ⟨a,o⟩
  obtain ⟨_,x,rfl,rfl,hx⟩ := hz
  let e := frame (.pair (num a) x) check
    (frame (state (.pair r v) offset bits) (loop run) ρ)
  have aa : Within .arg e (.pair (num a) x) 2 := .arg
  have tt : Within (index 10) e (num tick) 22 := indexed 10 tickVal
  have off := (add_apply tt aa.left).mk aa.right
  rw [Nat.succ_mul] at le
  have small (h' : on) : tick.size ≤ M.size ∧ a.size ≤ M.size ∧ tick+a ≤ (m+1)*(tick+U) := by
    have ha : a≤U := h h'
    rw [Nat.succ_mul]
    exact ⟨Nat.size_le_size (by omega),Nat.size_le_size (by omega),by omega⟩
  rcases o with _|⟨out,rest⟩
  · change x=.nil at hx
    subst x
    refine ⟨_,_,aa.right.no off,⟨_,_,rfl,rfl,rfl⟩,fun h' => ?_⟩
    obtain ⟨sm,sa,ss⟩ := small h'
    exact ⟨by omega,ss⟩
  obtain ⟨_,rfl,w,y,rfl,hw,hy⟩ := hx
  cases out with
  | row d =>
    refine ⟨_,_,isFailed_no (k:=0) aa.right hw.1 off,
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,hw,hy⟩,fun h' => ?_⟩
    obtain ⟨sm,sa,ss⟩ := small h'
    exact ⟨by omega,ss⟩
  | factor d cert =>
    refine ⟨_,_,isFailed_no (k:=1) aa.right hw.1 off,
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,hw,hy⟩,fun h' => ?_⟩
    obtain ⟨sm,sa,ss⟩ := small h'
    exact ⟨by omega,ss⟩
  | failed =>
    obtain rfl := input_eq hy
    obtain ⟨z,j,ev,hz,hj⟩ := tail_run' rest
    obtain ⟨_,b,rfl,rfl,hb⟩ := hz
    let env := frame (.pair (num a) (yes w (.bits rest))) check
      (frame (state (.pair r v) offset bits) (loop run) ρ)
    have orig : Within (index 1) env (state (.pair r v) offset bits) 4 := indexed 1 rfl
    have recCall := Within.app Within.outer.right
      (orig.left.right.mk ((BitYProbeCount.succ orig.right.left).mk (tail_run aa.right))) ev
    let fin := frame (.pair (num (next rest).1) b) finish env
    have head : Within (index 1) fin (.pair (num a) (yes w (.bits rest))) 4 :=
      indexed 1 rfl
    have old : Within (index 11) fin (num tick) 24 := indexed 11 tickVal
    have arg : Within .arg fin (.pair (num (next rest).1) b) 2 := .arg
    have eo := (add_apply old (add_apply head.left arg.left)).mk arg.right
    refine ⟨_,_,isFailed_yes aa.right hw.1 (Within.app .lam recCall eo),
      ⟨_,_,rfl,rfl,hb⟩,fun h' => ?_⟩
    obtain ⟨sm,sa,ss⟩ := small h'
    obtain ⟨sj,sz⟩ := hj h'
    have ha : a≤U := h h'
    have s0 := Nat.size_le_size lo
    have s1 := Nat.size_le_size (show (next rest).1 ≤ M by omega)
    have s2 := Nat.size_le_size (show a+(next rest).1 ≤ M by omega)
    refine ⟨by omega,?_⟩
    change tick+(a+(next rest).1) ≤ _
    rw [Nat.succ_mul]
    omega

end Scan
end BitYPublic
#print axioms BitYPublic.Scan.step_run
