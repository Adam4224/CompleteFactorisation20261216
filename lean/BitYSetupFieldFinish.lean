module

public import BitYSetupFields

@[expose] public section

/-! Replace the numerical field finalizer. The supplied guard program
may be the emitted guard. Each accepted return has a materialized
coefficient function even when the incoming form is a closure. -/
namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field


abbrev OutcomeR (N : ℕ) {α : Type} (R : Rel α) : Rel (Outcome N α) :=
  Outcome.rec (motive:=fun _ => T → Prop) (more (variantTag 0) (fun _ => True))
    (fun x => more (variantTag 1) (more (R x) (fun _ => True)))
    (fun d h => more (variantTag 2) (more (RN d) (more (Erased _ h) (fun _ => True))))
abbrev FieldR (n : ℕ) := Arrow (RF (n+2+1)) (fun _ => RI)
abbrev InitR (n : ℕ) := Arrow RN fun _ => Arrow RN fun _ => FieldR n
abbrev RunR := Arrow RN fun {N} => Arrow RN fun {n} =>
  Arrow (Erased (NeZero N)) fun [NeZero N] => Arrow RN fun _ => Arrow RN fun _ =>
  Arrow (FieldR n) fun _ => Arrow (RL (RO RI)) fun _ => OutcomeR N (FieldR n)

def Strong (n : ℕ) : Rel (Accepted n) := fun a t =>
  Row n a t ∧ PricedRow n (access (n+3)+20) a t

abbrev FinishR (R : ∀ n, Rel (Accepted n)) :=
  Arrow RN fun {N} => Arrow RN fun {n} => Arrow (Erased (NeZero N)) fun [NeZero N] =>
  Arrow (InitR n) fun _ => Arrow (OutcomeR N (RP RN RN)) fun _ =>
  Arrow (RL (RO RI)) fun _ => OutcomeR N (R n)

def switch (p q : T) : T := .branch (.fst p) p (.branch (.snd (.fst p)) q p)
def val (t : T) : T := .fst (.snd t)
def save : T :=
  let q := val (index 2)
  .mk (.literal (.tag 1))
    (.mk (.mk (.fst q) (.mk (.snd q) (.mk (index 1)
      (.mk (load (index 5) (val .arg)) (.literal .nil))))) (.literal .nil))

def execute (run : T) : T :=
  let q := val (index 1)
  let base := T.app (.app (index 2) (.fst q)) (.snd q)
  .app (.app (.app (.app (.app (.app (.app run (index 5)) (index 4))
    (.literal .nil)) (.fst q)) (.snd q)) base) .arg

def write : T := switch .arg save
def finishBody (run : T) := switch (index 1) (.app (.lam write) (execute run))
def finish (run : T) := lambdas 6 (finishBody run)

variable {N n Q r : ℕ} {xs : List (Option ℤ)} {u w t ρ : T}

theorem failed {α β : Type} {R : Rel α} {S : Rel β} {p q : T}
    (h : OutcomeR N R .failed u) (e : Eval p ρ u) :
    Realizes (OutcomeR N S) .failed (switch p q) ρ := by
  have eq : u.left=.nil := h.1
  exact ⟨_,.no (eq ▸ (Eval.fst e) : Eval (.fst p) ρ .nil) e,h⟩

theorem factor {α β : Type} {R : Rel α} {S : Rel β} {p q : T} {d : ℕ}
    {ok : 1<d ∧ d<N ∧ d∣N} (h : OutcomeR N R (.factor d ok) u) (e : Eval p ρ u) :
    Realizes (OutcomeR N S) (.factor d ok) (switch p q) ρ := by
  have eq : u.left=.pair .nil (.pair .nil .nil) := h.1
  have z : Eval (.fst p) ρ (.pair .nil (.pair .nil .nil)) := eq ▸ (Eval.fst e)
  exact ⟨_,.yes z (.yes z.right e),h⟩

theorem row {α β : Type} {R : Rel α} {S : Rel β} {p q : T} {x : α} {y : Outcome N β}
    (h : OutcomeR N R (.row x) u) (e : Eval p ρ u)
    (b : Realizes (OutcomeR N S) y q ρ) : Realizes (OutcomeR N S) y (switch p q) ρ := by
  have eq : u.left=.pair .nil .nil := h.1
  have z : Eval (.fst p) ρ (.pair .nil .nil) := eq ▸ (Eval.fst e)
  obtain ⟨v,ev,hv⟩ := b
  exact ⟨v,.yes z (.no z.right ev),hv⟩

theorem save_eval (F : Form (n+2))
    (hd : Eval (index 5) ρ (num n)) (he : Eval (index 2) ρ u)
    (hp : RP RN RN (Q,r) u.right.left)
    (hx : Eval (index 1) ρ w) (h : RL (RO RI) xs w)
    (hv : Eval .arg ρ t) (hf : FieldR n F t.right.left) :
    Realizes (OutcomeR N (Strong n)) (.row ⟨Q,r,xs,F⟩) save ρ := by
  obtain ⟨a,b,eq,rfl,rfl⟩ := hp
  have y : Eval (val (index 2)) ρ (.pair (num Q) (num r)) := eq ▸ he.snd.fst
  have prepared := load_eval hd hv.snd.fst hf
  refine ⟨_,.mk .literal (.mk (.mk y.left (.mk y.right (.mk hx (.mk prepared .literal))))
    .literal),rfl,⟨?_,?_⟩,trivial⟩
  · exact ⟨rfl,rfl,h,value F,trivial⟩
  · exact read F

theorem done (out : Outcome N (Form (n+2))) (h : OutcomeR N (FieldR n) out t)
    (hd : get ρ 4 = num n) (he : get ρ 1 = u)
    (hp : RP RN RN (Q,r) u.right.left)
    (hx : get ρ 0 = w) (hw : RL (RO RI) xs w) :
    Realizes (OutcomeR N (Strong n)) (match out with
      | .failed => .failed
      | .factor d cert => .factor d cert
      | .row F => .row ⟨Q,r,xs,F⟩) write (.pair t (.pair write ρ)) := by
  cases out with
  | failed => exact failed h .arg
  | factor d cert => exact factor h .arg
  | row F =>
    exact row h .arg (save_eval F (lookup_frame 5 _ hd) (lookup_frame 2 _ he)
      hp (lookup_frame 1 _ hx) hw .arg h.2.1)

end Field
end
end BitYSetup
#print axioms BitYSetup.Field.done
