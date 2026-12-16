module

public import BitYPublicDraws

@[expose] public section

/-! Package the draw spine with the bad-integer closure. -/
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

open BitYFlag (RData RTape AuxCalls)
open BitYProbeCount (RNumbers access FinCalls)
open BitYFamily (I Lookups)
open BitPublicPivotCursor (draws auxSlot)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateUniformOpenedProbes (trip)
open NativeLateMainJointLaw (Tape)
open Fields (RDraw RBads)

def badBody := T.fst (.app (.snd (.snd (index 1))) (.mk .arg (.literal .nil)))

def bundleBody : T :=
  let data := T.fst (.snd .arg)
  let aux := Mounted.get 7 data
  .mk (.app (.lam drawBody) (.mk (.app sizeCode (.fst .arg))
    (.mk (.literal (num 0)) aux))) (.lam badBody)
def bundle (n d b : T) := T.app (.lam bundleBody) (.mk n (.mk d b))

def bundlePrice (N K : ℕ) := drawCost N.size N.size K + 38*N.size + 40
def fee (N _L : ℕ) := bundlePrice N (access N.size + 500)

variable {k N n m : ℕ} [NeZero N] {D : Data k N n m}
  {a : FieldSlot N.size → ProbeNumbers} {d b x y z ρ : T} {i j l K L : ℕ}

theorem bundle_run (aux : AuxCalls D d K) (ha : Lookups (fun _=>RNumbers) L a b)
    (hn : Within x ρ (num N) i) (hd : Within y ρ d j) (hb : Within z ρ b l) :
    ∃ w u, Within (bundle x y z) ρ (.pair w u) (i+j+l+bundlePrice N K) ∧
      RL RDraw (draws D) w ∧ RBads (draws D).length (fun i => (a (auxSlot D i)).bad) u ∧
      Bads (fun i => (a (auxSlot D i)).bad) u (L+12) := by
  let e := frame (.pair (num N) (.pair d b)) bundleBody ρ
  have arg : Within .arg e (.pair (num N) (.pair d b)) 2 := .arg
  have calls : ∀ j : Fin N.size, ∃ t,
      Call d.right.right.right.right.right.right.right.left (num (0+j.val)) t K ∧
      RTape (D.aux j).val t := by
    intro j
    rw [Nat.zero_add]
    exact aux j
  obtain ⟨w,ev,rw⟩ := draw_run calls (M:=N.size) (by omega) e
  have size : Within (.app sizeCode (.fst .arg)) e (num N.size) (3+38*N.size+6) := by
    obtain ⟨_,p,h⟩ := arg.left
    exact Within.mono (BitYArithmetic.size_counted h) (by omega)
  have run := Within.app .lam (size.mk (Within.literal.mk
    arg.right.left.snd.snd.snd.snd.snd.snd.snd.fst)) ev
  have cost : Bads (fun i => (a (auxSlot D i)).bad) (.pair badBody e) (L+12) := by
    intro i
    obtain ⟨v,h,hv⟩ := ha (auxSlot D i)
    let env := frame (num i.val) badBody e
    have pre := indexed 1 (ρ:=env) (x:=.pair (num N) (.pair d b)) rfl
    have first := (h.run pre.right.right (Within.arg.mk Within.literal)).fst
    rw [show v.left=integer (a (auxSlot D i)).bad from hv.1] at first
    exact Call.body (first.mono (by omega))
  refine ⟨_,_,(Within.app .lam (hn.mk (hd.mk hb)) (run.mk Within.lam)).mono ?_,rw,?_,cost⟩
  · unfold bundlePrice
    omega
  · rintro i _ rfl
    exact ⟨_,(cost i).value,rfl⟩

theorem bundle_counted (_rd : RData k N n m D d)
    (aux : AuxCalls D d (access N.size+500)) (ha : Lookups (fun _=>RNumbers) L a b)
    (hn : Within x ρ (num N) i) (hd : Within y ρ d j) (hb : Within z ρ b l) :
    ∃ w u, Within (bundle x y z) ρ (.pair w u) (i+j+l+fee N L) ∧
      RL RDraw (draws D) w ∧ RBads (draws D).length (fun i => (a (auxSlot D i)).bad) u ∧
      Bads (fun i => (a (auxSlot D i)).bad) u (L+12) :=
  bundle_run aux ha hn hd hb

theorem bundle_value (rd : RData k N n m D d) (ha : Arrow (I N.size) (fun _=>RNumbers) a b)
    (hn : Eval x ρ (num N)) (hd : Eval y ρ d) (hb : Eval z ρ b) :
    ∃ w u, Eval (bundle x y z) ρ (.pair w u) ∧ RL RDraw (draws D) w ∧
      RBads (draws D).length (fun i => (a (auxSlot D i)).bad) u := by
  obtain ⟨K,aux⟩ := to_finite rd.2.2.2.2.2.2.2.1
  obtain ⟨L,lu⟩ := to_lookups ha
  obtain ⟨_,p⟩ := BitXHeap.Tree.counted hn
  obtain ⟨_,q⟩ := BitXHeap.Tree.counted hd
  obtain ⟨_,r⟩ := BitXHeap.Tree.counted hb
  obtain ⟨_,_,e,rw,ru,_⟩ := bundle_run (D:=D) (K:=K) aux lu
    (exact_cost p) (exact_cost q) (exact_cost r)
  exact ⟨_,_,e.value,rw,ru⟩

end BitYPublic
#print axioms BitYPublic.bundle_counted
#print axioms BitYPublic.bundle_value
