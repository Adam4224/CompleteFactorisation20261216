module

public import BitYPublicMounted
public import BitYPublicPlanAdapter
public import BitYPublicPivot
public import BitYPublicLookups

@[expose] public section

/-! The whole scheduled cursor up to the solver callback. -/
noncomputable section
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

namespace Go
open LateAuxiliaryOrderedPivot (Draw)
open BitPublicPaidPivot (fields)
open BitPublicPivotDebit (needed)
open BitAuxiliaryNumberSchedule (mount)
open Fields (RDraw RForms RBads)
open BitAuxiliaryPaidTrial (trial)
open BitYSparseMount (data)
open BitYSparseMount (represents)
variable {A : ℕ → Type} {k N m : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {xs : List Draw} {forms : Fin xs.length → FieldIncidences.Form (m+2)}
  {bad : Fin xs.length → ℤ} {log : Returned (LatePrivateCutoffs.raw k N)}
  {run x F B v g ρ : T} {bits : List Bool}

abbrev Reply (N s : ℕ) := Outcome N (Entries s)
abbrev RResponse (N s : ℕ) := OutcomeR N (REntries s)

def paid (k N m : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (xs : List Draw) (forms : Fin xs.length → FieldIncidences.Form (m+2))
    (bad : Fin xs.length → ℤ) (log : Returned (LatePrivateCutoffs.raw k N)) :=
  queue 0 (fields rh grh 0 0 N (mount k N) xs forms bad)
    (needed (k:=k) (N:=N) (mount k N) log)

def read (A : ℕ → Type) {k N m : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (xs : List Draw) (forms : Fin xs.length → FieldIncidences.Form (m+2))
    (bad : Fin xs.length → ℤ) (log : Returned (LatePrivateCutoffs.raw k N))
    (finish : Reply N xs.length → Input (A N)) : Input (A N) :=
  SmallFactorStreamedTrials.thenRead
    (BitAuxiliaryPaidDrive.cursor (paid k N m rh grh xs forms bad log)) finish

def lengthBody : T := .branch .arg (.literal (num 0)) (.app succCode (.app .self (.snd .arg)))
def lengthCost (s : ℕ) := s*(15*s.size+16)+5

theorem length_run (rx : RL RDraw xs x) (ρ : T) :
    Within lengthBody (frame x lengthBody ρ) (num xs.length) (lengthCost xs.length) := by
  unfold lengthCost
  induction xs generalizing x with
  | nil =>
    change x=.nil at rx
    subst x
    exact (Within.arg.no .literal).mono (by simp)
  | cons a xs ih =>
    obtain ⟨v,y,rfl,_,hy⟩ := rx
    have arg : Within .arg (frame (.pair v y) lengthBody ρ) (.pair v y) 2 := .arg
    have d := Nat.size_le_size (show xs.length ≤ xs.length+1 by omega)
    have h := Nat.mul_le_mul_left xs.length
      (show 15*xs.length.size+16≤15*(xs.length+1).size+16 by omega)
    rw [List.length_cons,Nat.succ_mul xs.length]
    exact (arg.yes (BitYProbeCount.succ (Within.app Within.self arg.right (ih hy)))).mono (by omega)

def sch : T := .app (.app (Plan.code Plan.schedule) (index 10)) (index 9)
def keys : T := .app (.app (.app (.app Demand.code (index 10)) (index 9)) sch) (index 2)
def select (run : T) : T :=
  Pivot.body (Mounted.code run) (.literal .nil) (.literal .nil) (.literal (num 0)) (index 9)
    sch (index 5) (index 8) (index 4) (index 3) keys .arg (.app (.lam lengthBody) (index 5))
def post : T := .branch (.snd .arg) (.literal .nil)
  (.app (.app (index 2) (.fst (.fst (.snd .arg)))) (.snd (.fst (.snd .arg))))
def body (run : T) := T.app (.lam post) (select run)
def code (run : T) := lambdas 11 (body run)
def cap (run : T) (k N m : ℕ) (x F B v g : T) (bits : List Bool) (ρ : T) :=
  (frame (.bits bits) (lambdas 0 (body run))
    (frame g (lambdas 1 (body run))
    (frame v (lambdas 2 (body run))
    (frame B (lambdas 3 (body run))
    (frame F (lambdas 4 (body run))
    (frame x (lambdas 5 (body run))
    (frame .nil (lambdas 6 (body run))
    (frame .nil (lambdas 7 (body run))
    (frame (num m) (lambdas 8 (body run))
    (frame (num N) (lambdas 9 (body run))
    (frame (num k) (lambdas 10 (body run))
    ρ)))))))))))

theorem select_value (htrial : ∀ ρ, Realizes Mounted.TrialRule trial run ρ)
    (rx : RL RDraw xs x) (rf : RForms xs.length m forms F) (rb : RBads xs.length bad B)
    (rv : RRows (LatePrivateCutoffs.raw k N) log v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (bits : List Bool) (g ρ : T) :
    Realizes (ROutcome N (REntries xs.length)) (paid k N m rh grh xs forms bad log bits)
      (select run) (cap run k N m x F B v g bits ρ) := by
  let e := cap run k N m x F B v g bits ρ
  have hk := indexed 10 (ρ:=e) (x:=(num k)) rfl
  have hn := indexed 9 (ρ:=e) (x:=(num N)) rfl
  have hm := indexed 8 (ρ:=e) (x:=(num m)) rfl
  have hx := indexed 5 (ρ:=e) (x:=x) rfl
  have hf := indexed 4 (ρ:=e) (x:=F) rfl
  have hb := indexed 3 (ρ:=e) (x:=B) rfl
  have hv := indexed 2 (ρ:=e) (x:=v) rfl
  have hw : Within .arg e (.bits bits) 2 := .arg
  obtain ⟨t,ht,st⟩ := Plan.mount_run hk hn
  have key := Demand.counted (k:=k) (N:=N) (mount k N) log hk hn ht hv st rv
  have len := Within.app .lam hx (length_run rx e)
  have z0 := (Fields.realizes (Mounted.realizes htrial) e).app (a:=rh) (d:=(.literal .nil)) ⟨.nil,.literal,rfl⟩
  have z1 := z0.app (a:=grh) (d:=(.literal .nil)) ⟨.nil,.literal,rfl⟩
  have z2 := z1.app (a:=0) (d:=(.literal (num 0))) ⟨(num 0),.literal,rfl⟩
  have z3 := z2.app (a:=0) (d:=(.literal (num 0))) ⟨(num 0),.literal,rfl⟩
  have z4 := z3.app (a:=N) (d:=(index 9)) ⟨(num N),hn.value,rfl⟩
  have z5 := z4.app (a:=(mount k N)) (d:=sch) ⟨t,ht.value,st⟩
  have z6 := z5.app (a:=xs) (d:=(index 5)) ⟨x,hx.value,rx⟩
  have z7 := z6.app (a:=m) (d:=(index 8)) ⟨(num m),hm.value,rfl⟩
  have z8 := z7.app (a:=forms) (d:=(index 4)) ⟨F,hf.value,rf⟩
  have z9 := z8.app (a:=bad) (d:=(index 3)) ⟨B,hb.value,rb⟩
  have q0 := (Queue.realizes e).app (a:=N) (d:=index 9) ⟨_,hn.value,rfl⟩
  have q1 := q0.app (a:=xs.length) (d:=.app (.lam lengthBody) (index 5)) ⟨_,len.value,rfl⟩
  have q2 := q1.app (a:=0) (d:=.literal (num 0)) ⟨_,.literal,rfl⟩
  have q3 := q2.app z9
  have q4 := q3.app (a:=needed (k:=k) (N:=N) (mount k N) log) (d:=keys)
    ⟨_,key.value,represents (num ∘ id) _ (fun _ => rfl)⟩
  exact q4.app (a:=bits) (d:=.arg) ⟨_,hw.value,bool_bits bits⟩

end Go
end BitYPublic
#print axioms BitYPublic.Go.select_value
