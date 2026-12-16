module

public import BitYFlagPublic
public import BitYPublicGoCount

@[expose] public section

/-! Cost of the installed reader. The sparse solve is charged only when
the paid queue returned a row, using the actual pivot data. -/
namespace BitYFlagPublic
open BitXCode BitYCost
open BitYFlag (RData RPublic RFamily PricedProbe AuxCalls)
open BitYPublic (RRows)
open BitYPublic.Fields (RDraw RBads RForms)
open BitYProbeCount (access RNumbers lambdas)
open BitYFamily (I Q Lookups)
open BitYSparseCode (push idx)
open BitXCode (index)
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open BitPublicPivotCursor (draws auxSlot)
open BitPublicPivotDebit (SourceForm)
open BitPublicSparseReserve (markWidthWith)
open NativePhysicalPrepared (Returned)
open ReachedPublicCursor (Public)
open BitXUncut (readPublic)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 31000
noncomputable section
variable {k N n m K L : ℕ} [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}
  {log : Returned (LatePrivateCutoffs.raw k N)} {forms : SourceForm D}
  {d u b g x ρ go : T} {bits : List Bool}

open BitYPublic
open BitAuxiliaryNumberSchedule (mount)
open BitPublicResidentField (family)
open BitPublicSparseReserve (pack)
open BitPublicPaidTerminal (numericalRows)
variable {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {run : T}
  {J W own depth M : ℕ}

def result (D : Data k N n m) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : FieldSlot N.size→ProbeNumbers) (forms : SourceForm D)
    (log : Returned (LatePrivateCutoffs.raw k N)) (bits : List Bool) :=
  (Go.paid k N m rh grh (draws D) forms (fun i=>(a (auxSlot D i)).bad) log bits).2

def extra (D : Data k N n m) (out : D.Probes) (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=numbers (D.P i) (width N)) (log : Returned (LatePrivateCutoffs.raw k N))
    (J : ℕ) (q : Option (Go.Reply N (draws D).length × List Bool)) :=
  match q with
  | none => 0
  | some (p,_) => 1 + BitYFlagSolve.price (family D out a known) (numericalRows k N log)
      (pack D) (markWidthWith k N n m a) J p

theorem charged (hf : RFamily N N.size (family D out a known) (BitYFlag.bundle n m d u b))
    (ok : BitYFlag.Ready (family D out a known) (BitYFlag.bundle n m d u b) J)
    (hx : RRows (LatePrivateCutoffs.raw k N) log x)
    (q : Option (Go.Reply N (draws D).length × List Bool)) :
    Go.Continue (RA N) q (BitYFlagSolve.«continue» D out a known log)
      (payload n m d u b x (markWidthWith k N n m a)) (extra D out a known log J q) := by
  intro p rest eq t ht
  subst q
  obtain ⟨z,h,r⟩ := BitYFlagSolve.response hf ok (BitYFlagSolve.log_repr hx)
    (BitYFlagSolve.pivot_repr D) (p:=p) ht (markWidthWith k N n m a) rest
  exact ⟨_,z,1,_,Call.body Within.lam,h,r,le_rfl⟩

def total (D : Data k N n m) (out : D.Probes) (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=numbers (D.P i) (width N)) (rh : RiemannHypothesis)
    (grh : CharacterAbel.GRH) (forms : SourceForm D)
    (log : Returned (LatePrivateCutoffs.raw k N)) (bits : List Bool)
    (L K W own depth M J : ℕ) :=
  budget k N n m L K + Go.price k N m (draws D).length W own depth M (L+12) log +
    extra D out a known log J (result D rh grh a forms log bits) + 250

theorem counted (hd : RData k N n m D d) (aux : AuxCalls D d (access N.size+500))
    (hb : Lookups (fun _=>RNumbers) L a b) (valid : BitYFlagMark.Valid a b K)
    (hf : RFamily N N.size (family D out a known) (BitYFlag.bundle n m d u b))
    (ok : BitYFlag.Ready (family D out a known) (BitYFlag.bundle n m d u b) J)
    (hx : RRows (LatePrivateCutoffs.raw k N) log x)
    (hg : Forms forms g M)
    (ready : Go.Trials run k N m rh grh (draws D) forms g (fun i=>(a (auxSlot D i)).bad) M own)
    (width : Mounted.Width (mount k N) W) (le : (mount k N).tail.length ≤ depth)
    (bits : List Bool) (ρ : T) :
    ∃ y, Within (body (Go.code run)) (env (Go.code run) k N n m d u b g x bits ρ) y
      (total D out a known rh grh forms log bits L K W own depth M J) ∧
      BitYFlag.Response N N.size (readPublic D out rh grh a known forms log bits) y := by
  obtain ⟨w,z,start,rw,rz,ez⟩ := assembled hd aux hb valid (Go.code run) u g x bits ρ
  let j := markWidthWith k N n m a
  let e := scope (Go.code run) k N n m d u b g x bits ρ w z j
  have arg : Within .arg e (.pair (.pair w z) (payload n m d u b x j)) 2 := .arg
  have solve := charged hf ok hx (result D rh grh a forms log bits)
  obtain ⟨y,step,r⟩ := Go.counted (A:=Answer) (R:=RA N) (bits:=bits) ready width le rw hg ez hx solve
    (idx 14 (num k) (env:=e) rfl) (idx 13 (num N) (env:=e) rfl) (idx 11 (num m) (env:=e) rfl)
    .literal .literal arg.left.left (idx 3 g (env:=e) rfl) arg.left.right
    (idx 2 x (env:=e) rfl) arg.right (idx 1 (.bits bits) (env:=e) rfl)
  rw [read_eq]
  exact ⟨y,(Within.app .lam start step).mono (by unfold total; omega),r⟩

end
end BitYFlagPublic
set_option linter.hashCommand false in
#print axioms BitYFlagPublic.counted
