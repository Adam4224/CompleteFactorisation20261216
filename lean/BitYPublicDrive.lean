module

public import BitYPublicDriveStep

@[expose] public section

/-! An exact implementation of the auxiliary public retry driver. -/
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

theorem loop_run (runs : Runs on once g own kid) (bits : List Bool) (ρ : T)
    (m : room own kid tick raw alg cand ≤ M) :
    Receipt on raw loop
      (frame (state raw alg cand bits) loop (cap N tick g ρ))
      (bill tick once raw alg cand bits) 0
      (time N M own kid raw cand) (fees own kid tick raw cand) := by
  induction raw generalizing bits alg cand with
  | zero =>
    have a : Within .arg (frame (state 0 alg cand bits) loop (cap N tick g ρ))
        (state 0 alg cand bits) 2 := .arg
    have r := a.left
    rw [num_zero] at r
    refine ⟨_,_,r.no (Within.literal.mk (accept_run Within.literal a.right.right.right)),
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨_,_,rfl,rep_ok _,⟨rfl,trivial⟩⟩,bool_bits bits⟩,
      ⟨le_rfl,le_rfl,le_rfl⟩,fun _ => ⟨?_,Nat.zero_le _⟩⟩
    unfold time
    omega
  | succ raw ih =>
    have a : Within .arg (frame (state (raw+1) alg cand bits) loop (cap N tick g ρ))
        (state (raw+1) alg cand bits) 2 := .arg
    cases alg with
    | zero =>
      have r := a.right.left
      rw [num_zero] at r
      refine ⟨_,_,a.left.positive (Nat.succ_pos _)
        (r.no (Within.literal.mk (accept_run Within.literal a.right.right.right))),
        ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨_,_,rfl,rep_ok _,⟨rfl,trivial⟩⟩,bool_bits bits⟩,
        ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,fun _ => ⟨?_,Nat.zero_le _⟩⟩
      unfold time
      omega
    | succ alg =>
      cases cand with
      | zero =>
        have r := a.right.right.left
        rw [num_zero] at r
        refine ⟨_,_,a.left.positive (Nat.succ_pos _) (a.right.left.positive (Nat.succ_pos _)
          (r.no (Within.literal.mk (accept_run Within.literal a.right.right.right)))),
          ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨_,_,rfl,rep_ok _,⟨rfl,trivial⟩⟩,bool_bits bits⟩,
          ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,fun _ => ⟨?_,Nat.zero_le _⟩⟩
        unfold time
        omega
      | succ cand =>
        obtain ⟨v,h,u,hw,bd⟩ := runs bits
        let e := env N tick raw alg cand g ρ bits
        have call := u.run (indexed 5 (ρ:=e) rfl) a.right.right.right
        obtain ⟨z,j,hz,hq,sq,hj⟩ := check_run (bits:=bits) (g:=g) (ρ:=ρ)
          (next:=bill tick once raw) hw bd m (fun c hc xs => ih xs (next_room hc m))
        rw [step]
        refine ⟨_,_,a.left.positive (Nat.succ_pos _) (a.right.left.positive (Nat.succ_pos _)
          (a.right.right.left.positive (Nat.succ_pos _) (Within.app .lam call hz))),
          hq,sq,fun o => ⟨?_,(hj o).2⟩⟩
        have := (hj o).1
        omega

abbrev Rule := Arrow RN fun {N} => Arrow RN fun _ => Arrow (RPay (RResult N)) fun _ =>
  Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => RPay (ROut N)

theorem realizes (ρ : T) : Realizes Rule (@bill) code ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro tick _ rfl
  apply Realizes.lam
  intro once g hg
  apply Realizes.lam
  rintro raw _ rfl
  apply Realizes.lam
  rintro alg _ rfl
  apply Realizes.lam
  rintro cand _ rfl
  apply Realizes.lam
  intro bits w hw
  obtain rfl := input_eq hw
  have runs : Runs False once g 0 0 := by
    intro bits
    obtain ⟨z,h,r⟩ := hg bits _ (bool_bits bits)
    obtain ⟨i,u⟩ := app_call h
    exact ⟨_,_,u,r,False.elim⟩
  obtain ⟨_,_,ev,r,_⟩ := loop_run (raw:=raw) (alg:=alg) (cand:=cand) (tick:=tick)
    runs bits (originKey raw alg cand bits ρ) le_rfl
  exact ⟨_,(Within.app .lam ((indexed 3 rfl).mk ((indexed 2 rfl).mk
    ((indexed 1 rfl).mk Within.arg))) ev).value,r⟩

theorem counted {c d e f p : T} {k l m n q : ℕ} {bits : List Bool}
    (runs : Runs True once g own kid)
    (hn : Within a ρ (num N) i) (ht : Within b ρ (num tick) j)
    (hg : Within c ρ g k) (hr : Within d ρ (num raw) l)
    (ha : Within e ρ (num alg) m) (hc : Within f ρ (num cand) n)
    (hw : Within p ρ (.bits bits) q) :
    ∃ y, Within (.app (.app (.app (.app (.app (.app (.app code a) b) c) d) e) f) p) ρ y
      (i+j+k+l+m+n+q+total N own kid tick raw alg cand) ∧
      RBill (ROut N) (bill tick once raw alg cand bits) y ∧
      (bill tick once raw alg cand bits).1 ≤ fees own kid tick raw cand := by
  obtain ⟨_,_,ev,r,_,cost⟩ := loop_run (raw:=raw) (alg:=alg) (cand:=cand) (tick:=tick)
    runs bits (originKey raw alg cand bits ρ) le_rfl
  have fin : Within body (origin raw alg cand bits (base N tick g ρ)) _ _ :=
    Within.app .lam ((indexed 3 rfl).mk ((indexed 2 rfl).mk ((indexed 1 rfl).mk Within.arg))) ev
  refine ⟨_,(Within.app (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app .lam hn .lam) ht .lam) hg .lam) hr .lam) ha .lam) hc .lam) hw fin).mono ?_,
    r,(cost trivial).2⟩
  have := (cost trivial).1
  unfold total
  omega

end Drive
end BitYPublic
#print axioms BitYPublic.Drive.realizes
#print axioms BitYPublic.Drive.counted
