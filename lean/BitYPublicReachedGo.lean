module

public import BitYPublicReached

@[expose] public section

/-! Price the pivot reader under the exact-suffix trial hypothesis. -/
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
open Mounted (Reached Context Width sourceCost)
variable {K L own W depth solver : ℕ}
variable {R : Rel (A N)} {finish : Reply N xs.length → Input (A N)}

def ReachedTrials (run : T) (k N m : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (xs : List Draw) (forms : Fin xs.length → FieldIncidences.Form (m+2)) (F : T)
    (bad : Fin xs.length → ℤ) (K own : ℕ) :=
  ∀ t (ht : RSchedule (mount k N) t) (i : Fin xs.length) a j,
    Call F (num i.val) a j → j≤K → ∀ ha : Fields.RField (m+2) (forms i) a,
    (∀ l : Fin (m+2+1), Call a (num l.val) (integer (forms i l)) K) →
    Reached True run ⟨rh,grh,0,0,N,mount k N,(xs.get i).1,(xs.get i).2.1,
      m+2,forms i,bad i,t,a,ht,ha⟩ own


theorem calls_reached (ready : ReachedTrials run k N m rh grh xs forms F bad K own)
    (w : Width (mount k N) W) (le : (mount k N).tail.length ≤ depth)
    (rf : Forms forms F K) (rb : Bads bad B L)
    {t : T} (ht : RSchedule (mount k N) t) (p : ℕ) :
    Fields.Calls True (Mounted.code run) rh grh 0 0 N (mount k N) t xs forms F bad B p
      (K+L+sourceClock k N W own depth) (sourceClock k N W own depth) := by
  intro i
  obtain ⟨a,j,hj,ha,lt,ca⟩ := rf i
  have call := Mounted.counted_reached (ready t ht i a j hj lt ha ca) w le p
  exact ⟨a,j,L,sourceClock k N W own depth,hj,rb i,call,fun _ => by omega⟩


theorem selected_reached (ready : ReachedTrials run k N m rh grh xs forms F bad K own)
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
  obtain ⟨y,ev,r⟩ := Pivot.counted (fun p _ => calls_reached ready w le rf rb st p)
    rx rp .literal .literal .literal hn ht hx hm hf hb key hw len
  exact ⟨_,ev.mono (by unfold price ps; dsimp only; omega),r⟩


theorem body_counted_reached (ready : ReachedTrials run k N m rh grh xs forms F bad K own)
    (w : Width (mount k N) W) (le : (mount k N).tail.length ≤ depth)
    (rx : RL RDraw xs x) (rf : Forms forms F K) (rb : Bads bad B L)
    (rv : RRows (LatePrivateCutoffs.raw k N) log v)
    (solve : Continue R (paid k N m rh grh xs forms bad log bits).2 finish g solver)
    (ρ : T) :
    ∃ y, Within (body run) (cap run k N m x F B v g bits ρ) y
      (price k N m xs.length W own depth K L log+solver+30) ∧
      RRead R (read A (k:=k) rh grh xs forms bad log finish bits) y := by
  obtain ⟨_,ev,_,y,rfl,rfl,ry⟩ := selected_reached ready w le rx rf rb rv bits g ρ
  let out := paid k N m rh grh xs forms bad log bits
  let e := frame (.pair (num out.1) y) post (cap run k N m x F B v g bits ρ)
  have arg : Within .arg e (.pair (num out.1) y) 2 := .arg
  unfold read SmallFactorStreamedTrials.thenRead BitAuxiliaryPaidDrive.cursor
  cases eq : (paid k N m rh grh xs forms bad log bits).2 with
  | none =>
    rw [eq] at ry
    change y=.nil at ry
    subst y
    exact ⟨_,(Within.app .lam ev (arg.right.no .literal)).mono (by omega),rfl⟩
  | some got =>
    obtain ⟨o,s⟩ := got
    rw [eq] at ry
    obtain ⟨_,rfl,u,t,rfl,ru,rt⟩ := ry
    obtain rfl := input_eq rt
    obtain ⟨f,z,i,j,hf,hz,r,bd⟩ := solve o s eq u ru
    have p := indexed 2 (ρ:=frame (.pair (num out.1) (yes u (.bits s))) post
      (cap run k N m x F B v g bits ρ)) (x:=g) rfl
    have c := hf.run p arg.right.left.left
    exact ⟨_,(Within.app .lam ev (arg.right.yes (hz.run c arg.right.left.right))).mono
      (by omega),r⟩

theorem counted_reached {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : T} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 : ℕ}
    (ready : ReachedTrials run k N m rh grh xs forms F bad K own)
    (w : Width (mount k N) W) (le : (mount k N).tail.length ≤ depth)
    (rx : RL RDraw xs x) (rf : Forms forms F K) (rb : Bads bad B L)
    (rv : RRows (LatePrivateCutoffs.raw k N) log v)
    (solve : Continue R (paid k N m rh grh xs forms bad log bits).2 finish g solver)
    (h0 : Within a0 ρ (num k) i0)
    (h1 : Within a1 ρ (num N) i1)
    (h2 : Within a2 ρ (num m) i2)
    (h3 : Within a3 ρ .nil i3)
    (h4 : Within a4 ρ .nil i4)
    (h5 : Within a5 ρ x i5)
    (h6 : Within a6 ρ F i6)
    (h7 : Within a7 ρ B i7)
    (h8 : Within a8 ρ v i8)
    (h9 : Within a9 ρ g i9)
    (h10 : Within a10 ρ (.bits bits) i10) :
    ∃ y, Within (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (code run) a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) ρ y
      (i0+i1+i2+i3+i4+i5+i6+i7+i8+i9+i10+price k N m xs.length W own depth K L log+solver+52) ∧
      RRead R (read A (k:=k) rh grh xs forms bad log finish bits) y := by
  obtain ⟨_,ev,r⟩ := body_counted_reached ready w le rx rf rb rv solve ρ
  exact ⟨_,(Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app .lam h0 .lam) h1 .lam) h2 .lam) h3 .lam) h4 .lam) h5 .lam) h6 .lam) h7 .lam) h8 .lam) h9 .lam) h10 ev).mono (by omega),r⟩


end Go
end BitYPublic
#print axioms BitYPublic.Go.counted_reached
