module

public import BitYFlagGateCall

@[expose] public section

/-! The algebraic report is launched on the returned rational suffix.
Its numerical counter survives an incomplete read. The second-stage
continuation only runs on an actual return. -/
noncomputable section
namespace BitYFlagGates
open BitXCode BitYCost BitYPublic
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYPublic.Transaction (Bound Request bonus_run recover)
open BitYPrivate (RFactors)
open BitYFlagPaid (checks)
open BitPrivatePointInput (acceptTest)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report)
open BitAuxiliaryPaidDrive (Pay billedCandidate)
set_option maxRecDepth 34000
set_option maxHeartbeats 3900000
set_option autoImplicit false
variable {fee N prime y Y a b i j n L H M : ℕ} {x r s f g ρ z : T} {bits tail : List Bool}
variable {ans : ℕ × Option (Result N Unit × List Bool)}

open BitYFlagPaid (RReport)
open BitAuxiliaryPaidDrive (bind)
variable {u v y₀ d e : T} {m : ℕ}

noncomputable def binder := rPass.right.left.right.left
noncomputable def waitFor (g e : T) :=
  T.pair binder.right.right.right
    (push (.pair aCall e) binder.right.right (push g binder.right e))

private theorem supply {f t : T} (h : Call f t z i) {A B ρ : T} {j k : ℕ}
    (hf : Within A ρ f j) (ht : Within B ρ t k) :
    Within (.app A B) ρ z (j+k+i+1) := h.run hf ht

private theorem supply_two {f t u : T} (h : Call f t x i) (g : Call x u z j)
    {A B D ρ : T} {k l m : ℕ}
    (hf : Within A ρ f k) (ht : Within B ρ t l) (hu : Within D ρ u m) :
    Within (.app (.app A B) D) ρ z (k+l+i+1+m+j+1) := g.run (h.run hf ht) hu

theorem short (h : Call g (.bits bits) (.pair (num n) .nil) i) (e : T) :
    Call (waitFor g e) (.bits bits) (.pair (num n) .nil) (i+500) := by
  have c := within_eval% binder.right.right.right at (T.pair (.bits bits) (waitFor g e))
    using [supply h]
  exact Call.body (c.mono (by omega))

theorem complete (h : Call g (.bits bits) (.pair (num n) (.pair (.pair y₀ (.bits tail)) .nil)) i)
    (q : Call (.pair aCall e) y₀ d j)
    (t : Call d (.bits tail) (.pair (num m) z) L) :
    Call (waitFor g e) (.bits bits) (.pair (num (n+m)) z)
      (i+j+L+15*n.size+64*m.size+500) := by
  have c := within_eval% binder.right.right.right at (T.pair (.bits bits) (waitFor g e))
    using [supply h,supply_two q t,BitYPre.add_apply]
  exact Call.body (c.mono (by omega))

theorem bind_paid {initial : Pay Report} {after : Report → Pay (Result N Unit)}
    (env : Within (index 2) e g 6)
    (pre : ∃ y,Call g (.bits bits) (.pair (num (initial bits).1) y) i ∧
      RRead RReport (initial bits).2 y)
    (post : ∀ s w, (initial bits).2=some (s,w) → ∀ t, RReport s t →
      Bound aCall (push t aCall e) w (after s w) j) :
    Bound rPass e bits (bind initial after bits)
      (i+j+79*(bind initial after bits).1.size+540) := by
  have ready : Within rPass e (waitFor g e) 12 :=
    Within.app (.app .lam env .lam) .lam .lam
  obtain ⟨y,h,r⟩ := pre
  unfold BitAuxiliaryPaidDrive.bind
  dsimp only
  cases eq : (initial bits).2 with
  | none =>
    rw [eq] at r
    change y=.nil at r
    subst y
    exact ⟨_,_,_,_,ready,short h e,rfl,by omega⟩
  | some z =>
    obtain ⟨a,s⟩ := z
    rw [eq] at r
    obtain ⟨_,rfl,t,b,rfl,rt,rb⟩ := r
    rw [BitYCoin.input_repr s b rb] at h
    obtain ⟨_,_,_,_,w,u,r',le⟩ := post a s eq t rt
    have run := complete (e:=e) h (Call.body w) u
    have a' := Nat.size_le_size (Nat.le_add_right (initial bits).1 (after a s).1)
    have b' := Nat.size_le_size (Nat.le_add_left (after a s).1 (initial bits).1)
    exact ⟨_,_,_,_,ready,run,r',by dsimp only; omega⟩

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.bind_paid
