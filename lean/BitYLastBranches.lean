module

public import BitYLastEnter

@[expose] public section

/-! Eager validation and closure preparation precede dispatch on
the inner halt. Charge the full read only when the tag is rows. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open Project (rest entered)
open BitYPublic (RKept RRows)
open BitPublicFinalCursor (readSlotsWith)
open BitYSetup (get)
open PrivateWordProduct (Records)

variable {k N n m i j : ℕ} {v ρ w a p r x d u b g go : T}

def pending (go r v ρ : T) := entered reading (launch go) r v ρ
def nextEnv (go r v ρ : T) :=
  push v.right.right.left (applyTo (launch go) r) (pending go r v ρ)

theorem prep {xs : List (ℕ×Records)} [NeZero N]
    (hk : get (.pair v ρ) 13 = num k) (hN : get (.pair v ρ) 12 = num N)
    (h : Header k N n m d u b g v.right.right.left (nextEnv go r v ρ))
    (rep : RKept xs v.right.right.left) :
    ∃ f, Within (branch reading (launch go) r) (pending go r v ρ) f
      (fee k N xs.length+1800) := by
  obtain ⟨z,t,l⟩ := reading_ok (ρ:=pending go r v ρ) hk hN rfl rep
  cases e : readSlotsWith k N xs with
  | none =>
    rw [e] at l
    change z=.nil at l
    subst z
    obtain ⟨_,_,_,q,_,le⟩ := miss (b:=launch go) (c:=r) (w:=.nil) t
    exact ⟨_,q.mono (by omega)⟩
  | some log =>
    rw [e] at l
    obtain ⟨rfl,_⟩ := l
    obtain ⟨_,q⟩ := prepare t (start h go)
    exact ⟨_,q.mono (by omega)⟩

theorem read_rows {xs : List (ℕ×Records)} [NeZero N]
    (hk : get (.pair v ρ) 13 = num k) (hN : get (.pair v ρ) 12 = num N)
    (e : v.left=.tag 2) (z : (rest v).left.left=.tag 0)
    (rep : RKept xs v.right.right.left)
    (run : ∀ log, readSlotsWith k N xs=some log →
      RRows (LatePrivateCutoffs.raw k N) log v.right.right.left →
      Output (applyTo (launch go) r) (nextEnv go r v ρ) w j) :
    Output (whole test reading (launch go) r) (.pair v ρ) w (fee k N xs.length+j+3000) := by
  obtain ⟨y,t,l⟩ := reading_ok (ρ:=pending go r v ρ) hk hN rfl rep
  cases q : readSlotsWith k N xs with
  | none =>
    rw [q] at l
    change y=.nil at l
    subst y
    exact .inr ⟨_,_,(Project.rows e z (miss t)).mono (by omega)⟩
  | some log =>
    rw [q] at l
    obtain ⟨rfl,hx⟩ := l
    rcases run log q hx with c | ⟨_,_,c⟩
    · exact .inl ((Project.rows e z (hit t c)).mono (by omega))
    · exact .inr ⟨_,_,(Project.rows e z (hit t c)).mono (by omega)⟩

end
end BitYLast
#print axioms BitYLast.read_rows
