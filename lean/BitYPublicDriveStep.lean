module

public import BitYPublicDriveCode

@[expose] public section

/-! One charged trial. Continuation costs are indexed by the reduced
candidate quota even if the source returned no data at the next attempt. -/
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
open BitYPre (indexed)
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
variable {next : ℕ → ℕ → Pay (Out N)} {bits : List Bool}
theorem check_run {w : Bill (Result N Unit)}
    (hw : RBill (RResult N) w v)
    (bounds : on → h ≤ own+billedCandidate w.2*kid ∧ w.1 ≤ own+billedCandidate w.2*kid)
    (m : room own kid tick (raw+1) (alg+1) (cand+1) ≤ M)
    (tail' : ∀ c : Calls, Small c 1 → ∀ xs,
      Receipt on raw loop
        (frame (state raw (alg+1-c.algebraic) (cand+1-c.candidates) xs) loop (cap N tick g ρ))
        (next (alg+1-c.algebraic) (cand+1-c.candidates) xs) 0
        (time N M own kid raw (cand+1-c.candidates))
        (fees own kid tick raw (cand+1-c.candidates))) :
    Receipt on (raw+1) check (frame v check (env N tick raw alg cand g ρ bits))
      (stepBill tick alg cand w next) (h+35) (time N M own kid (raw+1) (cand+1))
      (fees own kid tick (raw+1) (cand+1)) := by
  rcases w with ⟨a,r⟩
  obtain ⟨_,y,rfl,rfl,hy⟩ := hw
  let e := frame (.pair (num a) y) check (env N tick raw alg cand g ρ bits)
  have arg : Within .arg e (.pair (num a) y) 2 := .arg
  have limits : raw+1≤M ∧ alg+1≤M ∧ cand+1≤M ∧ tick≤M := by
    unfold room at m
    omega
  have sm := Nat.size_le_size limits.2.2.2
  rcases r with _|⟨r,xs⟩
  · change y=.nil at hy
    subst y
    have fee := BitYPre.add_apply arg.left (indexed 7 (x:=num tick) rfl)
    refine ⟨_,_,arg.right.no (fee.mk .literal),⟨_,_,rfl,rfl,rfl⟩,trivial,fun o => ?_⟩
    have hd : h≤own+1*kid ∧ a≤own+1*kid := bounds o
    obtain ⟨t,f,l⟩ := budget_step (N:=N) (c:=⟨1,1,1⟩) ⟨le_rfl,le_rfl,le_rfl⟩ m
    dsimp only at t f
    have sa := Nat.size_le_size (show a≤M by omega)
    change _ ∧ a+tick≤_
    unfold overhead at t
    omega
  obtain ⟨_,rfl,x,b,rfl,hx,hb⟩ := hy
  obtain rfl := input_eq hb
  let c := numericCharge r
  have hc := single r
  have hd : on → h≤own+c.candidates*kid ∧ a≤own+c.candidates*kid := bounds
  obtain ⟨t,f,l⟩ := budget_step (N:=N) hc m
  have ev := charge_ok hx (indexed 8 (x:=num N)
    (ρ:=frame (.pair (num a) (yes x (.bits xs))) check (env N tick raw alg cand g ρ bits)) rfl)
    arg.right.left.left
  let ec := frame (rep c) choose
    (frame (.pair (num a) (yes x (.bits xs))) check (env N tick raw alg cand g ρ bits))
  have cur : Within .arg ec (rep c) 2 := .arg
  have first : Within (index 1) ec (.pair (num a) (yes x (.bits xs))) 4 := indexed 1 rfl
  obtain ⟨out,hr⟩ := out_run hx first
  have rem := tail_run first.right
  change own+c.candidates*kid+time N M own kid raw (cand+1-c.candidates)+overhead N M=_ at t
  change own+c.candidates*kid+tick+fees own kid tick raw (cand+1-c.candidates)=_ at f
  simp only [stepBill]
  split
  next fail =>
    obtain ⟨z,j,hj,rz,sj,bj⟩ := tail' c hc xs
    obtain ⟨_,u,rfl,rfl,hu⟩ := rz
    let r1 := next (alg+1-c.algebraic) (cand+1-c.candidates) xs
    have prev : Within (index 2) ec (state (raw+1) (alg+1) (cand+1) bits) 6 :=
      indexed 2 rfl
    have r' := BitYProbeCount.pred prev.left
    have a' := sub_ok prev.right.left cur.right.left hc.2.1
    have c' := sub_ok prev.right.right.left cur.right.right.left hc.2.2
    have go := Within.app Within.outer.right.right.right (r'.mk (a'.mk (c'.mk rem))) hj
    let em := frame (.pair (num r1.1) u) bump ec
    have ar : Within .arg em (.pair (num r1.1) u) 2 := .arg
    have head : Within (index 2) em (.pair (num a) (yes x (.bits xs))) 6 := indexed 2 rfl
    have sum := BitYPre.add_apply (BitYPre.add_apply head.left (indexed 9 (x:=num tick) rfl)) ar.left
    obtain ⟨u',eu,ru,su⟩ := merge_ok hc sj hu (indexed 1 (ρ:=em) rfl) ar.right
    have go' := go_next (q:=done) hr fail out (Within.app .lam go (sum.mk eu))
    refine ⟨_,_,arg.right.yes (Within.app .lam ev go'),⟨_,_,rfl,rfl,ru⟩,su,fun o => ?_⟩
    have b1 := hd o
    have b2 : 0+j≤time N M own kid raw (cand+1-c.candidates) ∧
        r1.1≤fees own kid tick raw (cand+1-c.candidates) := bj o
    have s1 := Nat.size_le_size (show a ≤ M by omega)
    have s2 := Nat.size_le_size (show a+tick ≤ M by omega)
    have s3 := Nat.size_le_size (show r1.1 ≤ M by omega)
    have sr := Nat.size_le_size limits.1
    have sr' := Nat.size_le_size ((Nat.le_succ raw).trans limits.1)
    have sa := Nat.size_le_size limits.2.1
    have sc := Nat.size_le_size limits.2.2.1
    change _ ∧ a+tick+r1.1≤_
    unfold overhead at t
    omega
  next ok =>
    have fee := BitYPre.add_apply first.left (indexed 8 (x:=num tick) rfl)
    have go := go_done (p:=resume) hr (Bool.eq_false_iff.mpr ok) out
      (fee.mk (accept_run (cur.mk out) rem))
    refine ⟨_,_,arg.right.yes (Within.app .lam ev go),
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨_,_,rfl,rep_ok _,hr⟩,bool_bits xs⟩,?_,fun o => ?_⟩
    · exact ⟨hc.1.trans (Nat.le_add_left _ _),hc.2.1.trans (Nat.le_add_left _ _),
        hc.2.2.trans (Nat.le_add_left _ _)⟩
    have b1 := hd o
    have s1 := Nat.size_le_size (show a ≤ M by omega)
    change _ ∧ a+tick≤_
    unfold overhead at t
    omega

end Drive
end BitYPublic
#print axioms BitYPublic.Drive.check_run
