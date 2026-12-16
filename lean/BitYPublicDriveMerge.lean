module

public import BitYPublicCharge

@[expose] public section

/-! Increment the returned counters only on a present response. -/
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

variable {c d : Calls} {m M k l p : ℕ} {f g : T}
theorem small_add (h : Small c 1) (t : Small d m) : Small (c.add d) (m+1) :=
  ⟨by change c.raw+d.raw≤_; have := h.1; have := t.1; omega,
    by change c.algebraic+d.algebraic≤_; have := h.2.1; have := t.2.1; omega,
    by change c.candidates+d.candidates≤_; have := h.2.2; have := t.2.2; omega⟩

def combine (p q : T) := counts (add (.fst p) (.fst q))
  (add (.fst (.snd p)) (.fst (.snd q)))
  (add (.fst (.snd (.snd p))) (.fst (.snd (.snd q))))

theorem combine_ok (h : Small c 1) (t : Small d m) (hd : RCalls d y)
    (ha : Within a ρ (rep c) i) (hb : Within b ρ y j) :
    Within (combine a b) ρ (rep (c.add d)) (3*i+3*j+192*m.size+160) := by
  have r := hb.fst
  have w := hb.snd.fst
  have v := hb.snd.snd.fst
  rw [show y.left=num d.raw from hd.1] at r
  rw [show y.right.left=num d.algebraic from hd.2.1] at w
  rw [show y.right.right.left=num d.candidates from hd.2.2.1] at v
  have x := add_apply ha.left r
  have y := add_apply ha.right.left w
  have z := add_apply ha.right.right.left v
  have ar := Nat.size_le_size h.1
  have aw := Nat.size_le_size h.2.1
  have av := Nat.size_le_size h.2.2
  have br := Nat.size_le_size t.1
  have bw := Nat.size_le_size t.2.1
  have bv := Nat.size_le_size t.2.2
  have : Nat.size 1=1 := by decide
  exact (x.mk (y.mk (z.mk Within.literal))).mono (by omega)

abbrev Response (N : ℕ) := Option (Out N × List Bool)
def Limited (m : ℕ) : Response N → Prop
  | none => True
  | some (out,_) => Small out.1 m
def join (c : Calls) (z : Response N) : Response N :=
  z.map fun (y,t) => ((c.add y.1,y.2),t)

def merge (c v : T) : T := .branch v (.literal .nil)
  (accept (.mk (combine c (.fst (.fst (.fst v)))) (.snd (.fst (.fst v)))) (tail v))

theorem merge_ok {z : Response N} (h : Small c 1) (t : Limited m z)
    (hr : RRead (ROut N) z y) (ha : Within a ρ (rep c) i) (hb : Within b ρ y j) :
    ∃ u, Within (merge a b) ρ u (3*i+6*j+192*m.size+190) ∧
      RRead (ROut N) (join c z) u ∧ Limited (m+1) (join c z) := by
  rcases z with _|⟨⟨d,o⟩,bits⟩
  · change y=.nil at hr
    subst y
    exact ⟨_,(hb.no .literal).mono (by omega),rfl,trivial⟩
  obtain ⟨_,rfl,_,_,rfl,⟨_,_,rfl,hd,ho⟩,ht⟩ := hr
  have re := combine_ok h (show Small d m from t) hd ha hb.left.left.left
  have ev := hb.yes (a:=.literal .nil) (accept_run (re.mk hb.left.left.right) (tail_run hb))
  exact ⟨_,ev.mono (by omega),⟨_,rfl,_,_,rfl,⟨_,_,rfl,rep_ok _,ho⟩,ht⟩,small_add h t⟩

end Drive
end BitYPublic
#print axioms BitYPublic.Drive.merge_ok
