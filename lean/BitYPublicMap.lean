module

public import BitYPublicOutcome

@[expose] public section

/-! Map the payload of a successful result without rebuilding the suffix. -/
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


variable {α β : Type} {R : Rel α} {S : Rel β} {N : ℕ}
  {ρ v b c d : T} {i j : ℕ}

def mapRow (f : α → β) : Outcome N α → Outcome N β
  | .row x => .row (f x)
  | .failed => .failed
  | .factor d h => .factor d h

abbrev reply (N : ℕ) (α : Type) := Option (Outcome N α × List Bool)
def mapReply (f : α → β) (x : reply N α) : reply N β :=
  x.map fun (w,t) => (mapRow f w,t)

def mapTree (b c : T) := isRow b b (accept (send c) (tail b))

theorem map_run {z : reply N α} (f : α → β) (h : RReply N R z v)
    (u : Within b ρ v i)
    (e : ∀ x w, R x w → Within (value b) ρ w (i+4) → ∃ y, Within c ρ y j ∧ S (f x) y) :
    ∃ r, Within (mapTree b c) ρ r (5*i+j+20) ∧ RReply N S (mapReply f z) r := by
  rcases z with _|⟨o,t⟩
  · change v=.nil at h
    subst v
    exact ⟨_,(isRow_none u u).mono (by omega),rfl⟩
  obtain ⟨_,rfl,w,y,rfl,hw,hy⟩ := h
  cases o with
  | failed =>
    exact ⟨_,(isRow_failed u hw.1 u).mono (by omega),
      _,rfl,_,_,rfl,⟨hw.1,trivial⟩,hy⟩
  | factor d cert =>
    exact ⟨_,(isRow_factor u hw.1 u).mono (by omega),
      _,rfl,_,_,rfl,⟨hw.1,hw.2.1,hw.2.2.1,trivial⟩,hy⟩
  | row x =>
    obtain ⟨r,ev,hr⟩ := e x _ hw.2.1 (val_run u rfl)
    exact ⟨_,(isRow_yes u hw.1 (accept_run (send_run ev) (tail_run u))).mono (by omega),
      _,rfl,_,_,rfl,⟨rfl,hr,trivial⟩,hy⟩

def add (x y : T) := T.app (.app addCode x) y
abbrev Datum (s : ℕ) := Fin s × Word
abbrev Entries (s : ℕ) := List ((ℕ × ℕ) × Datum s)
abbrev RDatum (s : ℕ) := RP (RF s) RWord
abbrev REntries (s : ℕ) := RL (RP RPair (RDatum s))

namespace Queue
variable {s p t a : ℕ} {r f g k : T} {m n : ℕ} {w : Datum s}
def mergeTerm (t h p v z : T) : T :=
  .mk (add t (add h (.fst z))) (mapTree (.snd z)
    (.mk (.mk (.mk p (.literal (num 1))) v) (value (.snd z))))

def join (t a p : ℕ) (w : Datum s) (z : OutcomeBill N (Entries s)) : OutcomeBill N (Entries s) :=
  (t+(a+z.1), mapReply (fun l => ((p,1),w)::l) z.2)

theorem merge_run {z : OutcomeBill N (Entries s)} {y : T} {l : ℕ}
    (hz : ROutcome N (REntries s) z y) (hw : RDatum s w v)
    (ht : Within b ρ (num t) i) (ha : Within c ρ (num a) j)
    (hp : Within d ρ (num p) m) (hv : Within f ρ v n)
    (hy : Within g ρ y l) :
    ∃ u, Within (mergeTerm b c d f g) ρ u
        (i+j+m+n+8*l+15*t.size+15*a.size+64*z.1.size+64*(a+z.1).size+95)
      ∧ ROutcome N (REntries s) (join t a p w z) u := by
  obtain ⟨_,_,rfl,rfl,hr⟩ := hz
  have fee := add_apply ht (add_apply ha hy.left)
  obtain ⟨r,ev,h⟩ := map_run (S:=REntries s) (j:=m+n+l+10)
    (c:=.mk (.mk (.mk d (.literal (num 1))) f) (value (.snd g)))
    (fun x => ((p,1),w)::x) hr hy.right (by
      intro x tree hx htree
      exact ⟨_,(((hp.mk Within.literal).mk hv).mk htree).mono (by omega),
        _,_,rfl,⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,hw⟩,hx⟩)
  exact ⟨_,(fee.mk ev).mono (by omega),_,_,rfl,rfl,h⟩

end Queue
end BitYPublic
#print axioms BitYPublic.Queue.merge_run
