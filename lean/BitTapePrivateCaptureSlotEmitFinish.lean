module

public import BitTapePrivateCaptureSlotEmitUpdate

@[expose] public section

/-! Read the compact pair, stamp the exit on a proper divisor,
then reclaim all working cells or re-arm the slot counter. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call Within)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open PrivateChronological (Row)
open BitYPrivate (rowTree pairCodeTree)
open BitTape.Compact (bin)
open BitYFeasible (Small)
open TreeIO (width tape state frame)
open Rational.Branch (choose_yes choose_no)
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option autoImplicit false
variable {N h b W : ℕ} {I : PairCode} {ctx x : T} {cap : Caps} {c : Counts} {L : Books}

variable {d : ℕ} {on s : Bool} {y : T}

structure Reading where
  x : T
  d : ℕ
  s : Bool
  W : ℕ
  fits : width x ≤ W
  small : d.size ≤ W

theorem pair_bound : Small Reading.W
    (fun r=>RawPair.price resultCode r.x 0 r.d r.s.toNat 120) := by
  have u : Small Reading.W (fun r=>width r.x) := Small.scale.mono Reading.fits
  have v : Small Reading.W (fun r=>r.d.size) := Small.scale.mono Reading.small
  have w : Small Reading.W (fun r=>r.s.toNat.size) :=
    (Small.const 1).mono (fun r=>by cases r.s <;> decide)
  exact RawPair.small (k:=fun _=>0) resultCode u (.const 0) v w (.const 120)

def exitCost (W : ℕ) := (W+2)^pair_bound.choose
def finishCost (W : ℕ) := exitCost W+TreeIO.fee updateCode (41*W+170)+30
theorem finish_poly : Small id finishCost := by
  have c := Small.const (w:=@id ℕ)
  have i : Small (@id ℕ) id := Small.scale
  exact (((i.add (c 2)).pow _).add (Elliptic.fee_small updateCode
    (((c 41).mul i).add (c 170)))).add (c 30)

def status (d : ℕ) (s : Bool) : List Cell := if d=0 then bin s.toNat else [.bit false]
def cleared (ctx : T) (I : PairCode) (x : T) (L : Books) (d : ℕ) (r : List Cell) (on : Bool) :=
  bank ctx (bin I.a) (bin d) (bin 1) (bin on.toNat) (tape x) [] [] r L

theorem project (fit : width x≤W) (p : outcome x d s) (sm : d.size ≤ W) :
    (exitLink.subcall (RawPair.block resultCode)).Exec (before ctx I x L)
      (cleared ctx I x L d (bin s.toNat) false) (exitCost W) := by
  have v : Call resultCode (.pair x (num 0)) (.pair (num d) (num s.toNat)) 120 := p
  apply Block.Exec.mono _ (pair_bound.choose_spec ⟨x,d,s,W,fit,sm⟩)
  apply exitLink.subrun (RawPair.run v)
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i e;cases i <;> first | rfl | cases e

theorem seal_result (valid : s=true → d=0) :
    (Rational.Branch.choose nonemptyFactor (Order.Control.one stampFactor) idleBlock).Exec
      (cleared ctx I x L d (bin s.toNat) false) (cleared ctx I x L d (status d s) false) 3 := by
  by_cases dz : d=0
  · subst d
    apply choose_no
    · rfl
    · apply Order.Control.exec;intro i;rfl
  · have no : s=false := Bool.eq_false_iff.mpr (fun h=>dz (valid h))
    subst s
    apply choose_yes
    · change (bin d).head?.isSome=true
      have pos := Nat.size_pos.mpr (Nat.pos_of_ne_zero dz)
      have eq := Compact.bin_len d
      cases e : bin d with
      | nil => rw [e,List.length_nil] at eq;omega
      | cons => rfl
    · rw [status,ite_eq_right dz]
      apply Order.Control.exec
      intro i;cases i <;> rfl

def done (ctx : T) (I : PairCode) (L : Books) (d : ℕ) (s : Bool) (y : T) (on : Bool) :=
  if on then cleared ctx I y L d (status d s) false
  else Capture.closed ctx I (bin d) (status d s) L

theorem resume_clear (dead : on=false → y=.nil) :
    (Rational.Branch.choose keepLoop (Block.clear .flag)
      ((Block.clear .localState).seq (Block.clear .loop))).Exec
      (cleared ctx I y L d (status d s) on) (done ctx I L d s y on) 9 := by
  cases on with
  | true =>
    have cut : (Block.clear Port.flag).Exec (cleared ctx I y L d (status d s) true)
        (done ctx I L d s y true) 3 :=
      Block.clear_exec _ (a:=bin 1) rfl rfl (by intro i ne;cases i <;> first | rfl | cases (ne rfl))
    exact (choose_yes (show keepLoop _=true from rfl) cut).mono (by decide)
  | false =>
    have n := dead rfl
    subst y
    let m := bank ctx (bin I.a) (bin d) (bin 1) [] [] [] [] (status d s) L
    have free : (Block.clear Port.localState).Exec (cleared ctx I .nil L d (status d s) false) m 3 :=
      Block.clear_exec _ (a:=tape .nil) rfl rfl (by intro i ne;cases i <;> first | rfl | cases (ne rfl))
    have cut : (Block.clear Port.loop).Exec m (done ctx I L d s .nil false) 3 :=
      Block.clear_exec _ (a:=bin 1) rfl rfl (by intro i ne;cases i <;> first | rfl | cases (ne rfl))
    exact choose_no rfl (free.seq cut)

theorem finish_exec (fit : width x≤W) (p : outcome x d s)
    (sm : d.size≤W) (valid : s=true → d=0) (q : update W x y on)
    (bound : width y≤10*W+20) (dead : on=false → y=.nil) :
    finish.Exec (before ctx I x L) (done ctx I L d s y on) (finishCost W) := by
  have set := activate_exec (m:=cleared ctx I x L d (status d s) false)
    (e:=cleared ctx I x L d (status d s) true) .flag rfl
    (by intro i ne;cases i <;> first | rfl | cases (ne rfl))
  have t : Call updateCode x (.pair y (.bit on)) (30*W+150) := q
  have compute := Elliptic.fire t (show _≤41*W+170 by omega)
  have run := localLink.subrun (m:=cleared ctx I x L d (status d s) true)
    (s:=cleared ctx I y L d (status d s) on) compute
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> first | rfl | cases e)
  have acts := (project fit p sm).seq ((seal_result valid).seq
    (set.seq (run.seq (resume_clear dead))))
  exact acts.mono (by unfold finishCost;omega)

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.finish_exec
