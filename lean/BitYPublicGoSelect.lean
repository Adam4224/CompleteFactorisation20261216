module

public import BitYPublicGo

@[expose] public section

/-! Actual pivot invocation bound under the pointwise trial and field
lookup hypotheses. No global table-size or valid-prime assumption is
made for the requests. The interval tests handle unsupported inputs. -/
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
open Mounted (Ready Context Width sourceCost)
variable {K L own W depth solver : ℕ}

def Trials (run : T) (k N m : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (xs : List Draw) (forms : Fin xs.length → FieldIncidences.Form (m+2)) (F : T)
    (bad : Fin xs.length → ℤ) (K own : ℕ) :=
  ∀ t (ht : RSchedule (mount k N) t) (i : Fin xs.length) a j,
    Call F (num i.val) a j → j≤K → ∀ ha : Fields.RField (m+2) (forms i) a,
    (∀ l : Fin (m+2+1), Call a (num l.val) (integer (forms i l)) K) →
    Ready True run ⟨rh,grh,0,0,N,mount k N,(xs.get i).1,(xs.get i).2.1,
      m+2,forms i,bad i,t,a,ht,ha⟩ own

def sourceClock (k N W own depth : ℕ) :=
  sourceCost N 0 (mount k N).inverse W own depth

theorem calls (ready : Trials run k N m rh grh xs forms F bad K own)
    (w : Width (mount k N) W) (le : (mount k N).tail.length ≤ depth)
    (rf : Forms forms F K) (rb : Bads bad B L)
    {t : T} (ht : RSchedule (mount k N) t) (p : ℕ) :
    Fields.Calls True (Mounted.code run) rh grh 0 0 N (mount k N) t xs forms F bad B p
      (K+L+sourceClock k N W own depth) (sourceClock k N W own depth) := by
  intro i
  obtain ⟨a,j,hj,ha,lt,ca⟩ := rf i
  have call := Mounted.counted (ready t ht i a j hj lt ha ca) w le p
  exact ⟨a,j,L,sourceClock k N W own depth,hj,rb i,call,fun _ => by omega⟩

def price (k N m s W own depth K L : ℕ) (log : Returned (LatePrivateCutoffs.raw k N)) :=
  let T := sourceClock k N W own depth
  2*Plan.mountCost k N + Demand.bill (k:=k) (N:=N) (mount k N) log + lengthCost s +
    Pivot.price s m 0 (K+L+T) T (needed (k:=k) (N:=N) (mount k N) log).length + 300

theorem selected (ready : Trials run k N m rh grh xs forms F bad K own)
    (w : Width (mount k N) W) (le : (mount k N).tail.length ≤ depth)
    (rx : RL RDraw xs x) (rf : Forms forms F K) (rb : Bads bad B L)
    (rv : RRows (LatePrivateCutoffs.raw k N) log v) (bits : List Bool) (g ρ : T) :
    ∃ y, Within (select run) (cap run k N m x F B v g bits ρ) y
      (price k N m xs.length W own depth K L log) ∧
      ROutcome N (REntries xs.length) (paid k N m rh grh xs forms bad log bits) y := by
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
  let ps := needed (k:=k) (N:=N) (mount k N) log
  have rp : RL RN ps (data id ps) := represents (num ∘ id) _ (fun _ => rfl)
  obtain ⟨y,ev,r⟩ := Pivot.counted (fun p _ => calls ready w le rf rb st p)
    rx rp .literal .literal .literal hn ht hx hm hf hb key hw len
  exact ⟨_,ev.mono (by unfold price ps; dsimp only; omega),r⟩

end Go
end BitYPublic
#print axioms BitYPublic.Go.selected
