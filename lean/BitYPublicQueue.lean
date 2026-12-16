module

public import BitYPublicQueueStep

@[expose] public section

/-! Actual ordered demands and the repeated paid prime callback. -/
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

variable {N s tick M K U : ℕ} {ps : List ℕ}
  {f : ℕ → Pay (Outcome N (Datum s))} {on : Prop}
  {g ρ v r b : T}

def PrimeCalls (on : Prop) (f : ℕ → Pay (Outcome N (Datum s))) (g : T) (ps : List ℕ)
    (K U : ℕ) := ∀ p ∈ ps, ∀ bits, ∃ a y i j, Call g (num p) a i ∧ Call a (.bits bits) y j ∧
      ROutcome N (RDatum s) (f p bits) y ∧ (on → i+j ≤ K ∧ (f p bits).1 ≤ U)

theorem loop_run (calls : PrimeCalls on f g ps K U) (hr : RL RN ps v)
    (le : ps.length*(tick+U) ≤ M) (bits : List Bool) :
    Result on (price ps.length M K) loop
      (frame (.pair v (.bits bits)) loop (cap tick g r b ρ))
      (queue tick f ps bits) (ps.length*(tick+U)) := by
  induction ps generalizing v bits with
  | nil =>
    change v=.nil at hr
    subst v
    have a : Within .arg (frame (.pair .nil (.bits bits)) loop (cap tick g r b ρ))
        (.pair .nil (.bits bits)) 2 := .arg
    refine ⟨_,_,a.left.no (Within.literal.mk (accept_run Within.literal a.right)),
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits bits⟩,fun _ => ?_⟩
    exact ⟨by simp [price],Nat.zero_le _⟩
  | cons p ps ih =>
    obtain ⟨_,v,rfl,rfl,hv⟩ := hr
    obtain ⟨x,y,i,j,hi,hj,hy,bd⟩ := calls p (by simp) bits
    rw [List.length_cons] at le ⊢
    have le' : ps.length*(tick+U) ≤ M :=
      (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans le
    have tail := ih (fun q h => calls q (List.mem_cons_of_mem _ h)) hv le'
    rw [cons]
    obtain ⟨z,k,hz,hq,hk⟩ := step_run (p:=p) hy tail (fun o => (bd o).2) le (.bits bits)
    let e := frame (.pair (.pair (num p) v) (.bits bits)) loop (cap tick g r b ρ)
    have a : Within .arg e (.pair (.pair (num p) v) (.bits bits)) 2 := .arg
    have c := hj.run (hi.run (indexed 3 (ρ:=e) rfl) a.left.left) a.right
    refine ⟨_,_,a.left.yes (Within.app .lam c hz),hq,fun o => ⟨?_,(hk o).2⟩⟩
    have fee := (hk o).1
    have head := (bd o).1
    unfold price round at *
    rw [Nat.succ_mul ps.length]
    omega

abbrev RPrime (N s : ℕ) := Arrow RN fun _ => RPay (OutcomeR N (RDatum s))
abbrev Rule := Arrow RN fun {N} => Arrow RN fun {s} => Arrow RN fun _ =>
  Arrow (RPrime N s) fun _ => Arrow (RL RN) fun _ => RPay (OutcomeR N (REntries s))

theorem realizes (ρ : T) : Realizes Rule (@queue) code ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro s _ rfl
  apply Realizes.lam
  rintro t _ rfl
  apply Realizes.lam
  intro f g hg
  apply Realizes.lam
  intro ps v hv
  apply Realizes.lam
  intro bits b hb
  obtain rfl := input_eq hb
  have calls : PrimeCalls False f g ps 0 0 := by
    intro p _ xs
    obtain ⟨a,h,ha⟩ := hg p _ rfl
    obtain ⟨y,u,hy⟩ := ha xs _ (bool_bits xs)
    obtain ⟨i,hi⟩ := app_call h
    obtain ⟨j,hj⟩ := app_call u
    exact ⟨a,y,i,j,hi,hj,hy,False.elim⟩
  let z := frame (num s) (lambdas 4 body) (frame (num N) (lambdas 5 body) ρ)
  obtain ⟨_,_,e,r,_⟩ := loop_run (tick:=t) (r:=v) (b:=.bits bits) (ρ:=z)
    calls hv le_rfl bits
  exact ⟨_,(Within.app .lam ((indexed 1 rfl).mk Within.arg) e).value,r⟩

def bill (tick K U n : ℕ) := price n (n*(tick+U)) K + 25

theorem counted {a c d e q h : T} {i j k l m n : ℕ} {bits : List Bool}
    (calls : PrimeCalls True f g ps K U) (hr : RL RN ps v)
    (hn : Within a ρ (num N) i) (hs : Within c ρ (num s) j)
    (ht : Within d ρ (num tick) k) (hf : Within e ρ g l)
    (hp : Within q ρ v m) (hb : Within h ρ (.bits bits) n) :
    ∃ y, Within (.app (.app (.app (.app (.app (.app code a) c) d) e) q) h) ρ y
      (i+j+k+l+m+n+bill tick K U ps.length) ∧
      ROutcome N (REntries s) (queue tick f ps bits) y := by
  let z := frame (num s) (lambdas 4 body) (frame (num N) (lambdas 5 body) ρ)
  obtain ⟨_,_,ev,r,cost⟩ := loop_run (tick:=tick) (r:=v) (b:=.bits bits) (ρ:=z)
    calls hr le_rfl bits
  have fin : Within body (cap tick g v (.bits bits) z) _ _ :=
    Within.app .lam ((indexed 1 rfl).mk Within.arg) ev
  refine ⟨_,(Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app .lam hn .lam) hs .lam) ht .lam) hf .lam) hp .lam) hb fin).mono ?_,r⟩
  have fee := (cost trivial).1
  unfold bill
  omega

end Queue
end BitYPublic
#print axioms BitYPublic.Queue.realizes
#print axioms BitYPublic.Queue.counted
