module

public import BitYPublicPointRate
public import BitYFlagSelect

@[expose] public section

/-! Control cost of the rational report bind. The continuation is
invoked only after a successful read, on the returned report and tail. -/
noncomputable section
namespace BitYPublic.Transaction
open BitXCode BitYCost BitYPre
open BitXCode (index)
open BitYSparseCode (idx push)
open BitPublicPaidPivot
open BitPrivateBudgetedRank (Strip width floorUnitPrice)
open Floor.Strip (RStrip)
open AuxiliaryExecutedFrame (Mode)
open Mounted (RMode Child)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (atRank)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
variable {s : Strip} {m : Mode} {a b c x y z t u ρ : T} {i j k l n q r : ℕ}
open FifthRecursiveSourceTransaction (Result)
open Floor.Rank (decoded rep encode decode_fast price)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidPoint (extra)
variable {N rank W K : ℕ} {f g e : T} {bits : List Bool}

open FifthPrintedGateWiring (Report)
open BitAuxiliaryPaidReport (report descend)
open BitAuxiliaryPaidPoint (afterRat)
open BitAuxiliaryPaidDrive (bind)
open BitYFlagLaunch (first second)
abbrev RReport : Rel Report := fun z =>
  more (RL RPair z.factors) (more (RO RN z.gcdInput) (fun _ => True))

noncomputable def binder := reports.right.left.right.left
noncomputable def onReport := reports.right.right.right
noncomputable def waiting (x e : T) :=
  T.pair binder.right.right.right
    (push (.pair onReport e) binder.right.right (push x binder.right e))

variable {tail : List Bool} {v : ℕ × ℕ} {x' : T}

theorem fail_bind (h : Call x (.bits bits) (.pair (num n) .nil) i) (e : T) :
    Call (waiting x e) (.bits bits) (.pair (num n) .nil) (i+500) := by
  have c := within_eval% binder.right.right.right at (T.pair (.bits bits) (waiting x e))
    using [first h]
  exact Call.body (c.mono (by omega))

theorem pass_bind (h : Call x (.bits bits) (.pair (num n) (.pair (.pair y (.bits tail)) .nil)) i)
    (b : Call (.pair onReport e) y x' j)
    (u : Call x' (.bits tail) (.pair (num q) z) k) :
    Call (waiting x e) (.bits bits) (.pair (num (n+q)) z)
      (i+j+k+15*n.size+64*q.size+500) := by
  have c := within_eval% binder.right.right.right at (T.pair (.bits bits) (waiting x e))
    using [first h,second b u,BitYPre.add_apply]
  exact Call.body (c.mono (by omega))

namespace Request
variable (p : Request) {L C : ℕ}
noncomputable def ratClosure (ρ : T) (v : ℕ×ℕ) :=
  p.lazyReport p.y (p.rat v) (p.scope ρ v)
noncomputable def initial (v : ℕ×ℕ) :=
  report p.rh p.grh p.fee p.N p.y (p.rat v)
noncomputable def remaining (v : ℕ×ℕ) (rat : Report) :=
  afterRat p.fee p.N p.m.prime p.y p.Y (p.rat v) (p.alg v) v rat
    (report p.rh p.grh p.fee p.N p.Y (p.alg v))
    (descend p.y (p.N.size+1) p.bad p.child v)

theorem reports_run (pre : ∃ y, Call (p.ratClosure ρ v) (.bits bits)
        (.pair (num (p.initial v bits).1) y) i ∧ RRead RReport (p.initial v bits).2 y)
    (post : ∀ a s, (p.initial v bits).2=some (a,s) → ∀ t, RReport a t →
      Bound onReport (push t onReport (p.context ρ v)) s (p.remaining v a s) j) :
    Bound reports (p.context ρ v) bits (p.stage v bits)
      (i+j+79*(p.stage v bits).1.size+540) := by
  let e := p.context ρ v
  let f := p.ratClosure ρ v
  have open' : Within reports e (waiting f e) 12 :=
    Within.app (.app .lam (idx 2 f (env:=e) rfl) .lam) .lam .lam
  obtain ⟨y,h,r⟩ := pre
  change Bound reports e bits (bind (p.initial v) (p.remaining v) bits)
    (i+j+79*(bind (p.initial v) (p.remaining v) bits).1.size+540)
  unfold BitAuxiliaryPaidDrive.bind
  dsimp only
  cases eq : (p.initial v bits).2 with
  | none =>
    rw [eq] at r
    change y=.nil at r
    subst y
    exact ⟨_,_,_,_,open',fail_bind h e,rfl,by omega⟩
  | some z =>
    obtain ⟨a,s⟩ := z
    rw [eq] at r
    obtain ⟨_,rfl,t,b,rfl,rt,rb⟩ := r
    obtain rfl := BitYProbeCount.input_eq rb
    obtain ⟨_,_,_,_,w,u,r',le⟩ := post a s eq t rt
    have run := pass_bind (e:=e) h (Call.body w) u
    have a' := Nat.size_le_size (Nat.le_add_right (p.initial v bits).1 (p.remaining v a s).1)
    have b' := Nat.size_le_size (Nat.le_add_left (p.remaining v a s).1 (p.initial v bits).1)
    exact ⟨_,_,_,_,open',run,r',by dsimp only; omega⟩

theorem stage_width (hit : p.out.1 = some v)
    (pass : BitPrivatePointInput.rawTest v = true) (bits : List Bool) :
    (p.stage v bits).1.size ≤ (p.answer bits).1.size := by
  have le := BitYFlagLaunch.selected_le p bits
  unfold selected atPoint BitAuxiliaryPaidPoint.point at le
  rw [hit] at le
  dsimp only at le
  rw [ite_eq_left pass] at le
  exact Nat.size_le_size ((Nat.le_add_left (p.stage v bits).1 p.fee).trans le)

theorem bind_charged (hit : p.out.1 = some v)
    (pass : BitPrivatePointInput.rawTest v = true)
    (pre : ∃ y, Call (p.ratClosure ρ v) (.bits bits)
        (.pair (num (p.initial v bits).1) y) i ∧ RRead RReport (p.initial v bits).2 y)
    (post : ∀ a s, (p.initial v bits).2=some (a,s) → ∀ t, RReport a t →
      Bound onReport (push t onReport (p.context ρ v)) s (p.remaining v a s)
        (j+p.visits C bits)) :
    Bound reports (p.context ρ v) bits (p.stage v bits)
      (i+j+79*(p.answer bits).1.size+540+p.visits C bits) := by
  exact (p.reports_run pre post).mono (by have := p.stage_width hit pass bits; omega)

end Request
end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.Request.bind_charged
