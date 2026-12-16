module

public import BitYSourceMount
public import BitYPublicMap

@[expose] public section

/-! Ordered, terminating traversal of the source factors. The recursive
call is made only when a row is returned by the current prime. -/
namespace BitYSource
open BitXCode BitYCost BitYPublic
open BitYPre (indexed succ_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitYSetup.Field (OutcomeR)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open SmallFactorStreamedTrials (Input)
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {N Q r a m K : ℕ} {fs : SmallPart.Factors} {f : Trial N} {on : Prop}
  {g c d x y z v ρ : T} {i j : ℕ} {bits : List Bool}

namespace Prime

def step (p : ℕ×ℕ) (u : reply N Word) (next : Input (Outcome N Records)) : reply N Records :=
  match u with
  | none => none
  | some (.failed,t) => some (.failed,t)
  | some (.factor d h,t) => some (.factor d h,t)
  | some (.row w,t) => mapReply (fun rs=>(p,w)::rs) (next t)

theorem cons (p : ℕ×ℕ) : primes f (p::fs) bits = step p (f p.1 bits) (primes f fs) := by
  rw [primes]
  rcases f p.1 bits with _|⟨o,t⟩
  · rfl
  cases o with
  | failed | factor => rfl
  | row w =>
    have e : (PrivateFactorSearchLoop.consReturned p w : Outcome N Records → _) =
        mapRow (fun rs=>(p,w)::rs) := by
      funext a
      cases a <;> rfl
    simp only [Option.bind_some,step,mapReply,e]

def merge := mapTree .arg (.mk (.mk (.fst (.fst (index 2))) (value (index 1))) (value .arg))
def branch := isRow .arg .arg (.app (.lam merge) (.app (.snd .outer)
  (.mk (.snd (.fst (index 1))) (tail .arg))))
def loop := T.branch (.fst .arg)
  (accept (.literal (row .nil)) (.snd .arg))
  (.app (.lam branch) (.app (.app (index 3) (.fst (.fst (.fst .arg)))) (.snd .arg)))
def body := T.app (.lam loop) (.mk (index 1) .arg)
def code := body.lam.lam.lam
def cap (g x b ρ : T) := frame b body (frame x body.lam (frame g body.lam.lam ρ))

def Result (on : Prop) (k : ℕ) (p ρ : T) (o : reply N Records) : Prop :=
  ∃ y j, Within p ρ y j ∧ RReply N RRecords o y ∧ (on → j≤k)

theorem step_run {p : ℕ×ℕ} {next : Input (Outcome N Records)} {u : reply N Word}
    (hp : RPair p x) (hu : RReply N RWord u y)
    (later : ∀ t, Result on m loop (frame (.pair v (.bits t)) loop ρ) (next t)) (b : T) :
    Result on (m+105) branch (frame y branch (frame (.pair (.pair x v) b) loop ρ))
      (step p u next) := by
  let e := frame y branch (frame (.pair (.pair x v) b) loop ρ)
  have aa : Within .arg e y 2 := .arg
  rcases u with _|⟨o,t⟩
  · change y=.nil at hu
    subst y
    exact ⟨_,_,isRow_none aa aa,rfl,fun _=>by omega⟩
  obtain ⟨_,rfl,w,b',rfl,hw,ht⟩ := hu
  cases o with
  | failed =>
    exact ⟨_,_,isRow_failed aa hw.1 aa,
      ⟨_,rfl,_,_,rfl,⟨hw.1,trivial⟩,ht⟩,fun _=>by omega⟩
  | factor d cert =>
    exact ⟨_,_,isRow_factor aa hw.1 aa,
      ⟨_,rfl,_,_,rfl,⟨hw.1,hw.2.1,hw.2.2.1,trivial⟩,ht⟩,fun _=>by omega⟩
  | row word =>
    obtain rfl := input_eq ht
    obtain ⟨out,j,recRun,hr,bd⟩ := later t
    have old : Within (index 1) e (.pair (.pair x v) b) 4 := indexed 1 rfl
    have visit := Within.app Within.outer.right (old.left.right.mk (tail_run aa)) recRun
    let q := frame out merge e
    have head : Within (index 1) q (yes w (.bits t)) 4 := indexed 1 rfl
    have orig : Within (index 2) q (.pair (.pair x v) b) 6 := indexed 2 rfl
    obtain ⟨res,rn,r⟩ := map_run (S:=RRecords) (j:=26)
      (c:=.mk (.mk (.fst (.fst (index 2))) (value (index 1))) (value .arg))
      (fun rs=>(p,word)::rs) hr (Within.arg (f:=.pair merge e))
      (fun rs tree rep get=>⟨_,((orig.left.left.mk (val_run head rfl)).mk get).mono (by omega),
        _,_,rfl,⟨_,_,rfl,hp,hw.2.1⟩,rep⟩)
    refine ⟨_,_,isRow_yes aa hw.1 (Within.app .lam visit rn),r,fun h=>?_⟩
    have small := bd h
    omega


def Calls (on : Prop) (f : Trial N) (g : T) (fs : SmallPart.Factors) (K : ℕ) : Prop :=
  ∀ pe∈fs, ∀ bits, ∃ a y i j, Call g (num pe.1) a i ∧ Call a (.bits bits) y j ∧
    RReply N RWord (f pe.1 bits) y ∧ (on → i+j≤K)

def price (m K : ℕ) := m*(K+140)+20

theorem loop_run (calls : Calls on f g fs K) (hv : RL RPair fs v) (t : List Bool) :
    Result on (price fs.length K) loop (frame (.pair v (.bits t)) loop (cap g x y ρ))
      (primes f fs t) := by
  induction fs generalizing v t with
  | nil =>
    change v=.nil at hv
    subst v
    have u : Within .arg (frame (.pair .nil (.bits t)) loop (cap g x y ρ)) (.pair .nil (.bits t)) 2 := .arg
    exact ⟨_,_,u.left.no (accept_run Within.literal u.right),
      ⟨_,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits t⟩,fun _=>by simp [price]⟩
  | cons p ps ih =>
    obtain ⟨_,v,rfl,⟨_,_,rfl,rfl,rfl⟩,hv⟩ := hv
    obtain ⟨u,b,i,j,h₁,h₂,hr,bd⟩ := calls p List.mem_cons_self t
    have later := ih (fun q h=>calls q (List.mem_cons_of_mem p h)) hv
    let pe := T.pair (num p.1) (num p.2)
    let u₀ := T.pair (.pair pe v) (.bits t)
    let e := frame u₀ loop (cap g x y ρ)
    have old : Within .arg e u₀ 2 := .arg
    have invoke := h₂.run (h₁.run (indexed 3 (ρ:=e) rfl) old.left.left.left) old.right
    rw [cons]
    obtain ⟨out,k,ev,rep,small⟩ := step_run (p:=p) (x:=pe) ⟨_,_,rfl,rfl,rfl⟩ hr later (.bits t)
    refine ⟨_,_,old.left.yes (Within.app .lam invoke ev),rep,fun h=>?_⟩
    have c := small h
    have d := bd h
    unfold price at *
    rw [List.length_cons,Nat.succ_mul ps.length]
    omega

theorem visit {u : T} {k : ℕ} (calls : Calls on f g fs K) (hv : RL RPair fs v)
    (hg : Within c ρ g i) (hx : Within d ρ v j) (ht : Within u ρ (.bits bits) k) :
    Result on (i+j+k+price fs.length K+20) (.app (.app (.app code c) d) u) ρ (primes f fs bits) := by
  obtain ⟨out,m,ev,rep,le⟩ := loop_run (x:=v) (y:=.bits bits) (ρ:=ρ) calls hv bits
  have fin : Within body (cap g v (.bits bits) ρ) _ _ :=
    Within.app .lam ((indexed 1 rfl).mk Within.arg) ev
  refine ⟨_,_,Within.app (.app (.app .lam hg .lam) hx .lam) ht fin,rep,fun h=>?_⟩
  have b := le h
  omega

end Prime
end
end BitYSource
set_option linter.hashCommand false in
#print axioms BitYSource.Prime.step_run
