module

public import BitTapePackPairs
public import BitTapePackOnce

@[expose] public section

/-! Derive a pair of compatible width tokens from the two measurements
left by the survey. These are local operations on the state only. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
noncomputable section
namespace Survey

namespace Before

structure Info where
  i : ℕ
  d : ℕ
  x : T
def Info.h (a : Info) := state a.x a.i a.d
def Info.u (a : Info) := Emit.space a.i a.d
def Info.size (a : Info) := width a.h+a.d+a.u

theorem get : Num (fun (a : Info)=>T.pair .nil a.h) Info.size Info.u := by
  let e := fun a : Info=>T.pair .nil a.h
  have h : Fast e Info.size (fun a=>T.pair (num a.i) (.pair (num a.d) a.x)) :=
    second (p:=fun _=>.nil) Fast.input
  have b : Small Info.size (fun a=>width (.pair (num a.i) (.pair (num a.d) a.x))) :=
    Small.scale.mono (fun a=>by change width a.h≤_;unfold Info.size;omega)
  have i := by_width (first h) (fitL b)
  have d := by_width (first (second h)) (fitL (fitR b))
  exact (i.size.add d).add (.const 1)

def out (bit : Bool) (u : ℕ) := if bit then Rank.zeros u else tape (num u)
theorem prepare (bit : Bool) :
    Emits (fun _=>.nil) Info.h Info.size (fun s=>out bit s.u) Info.h := by
  have h : Fast (fun (a : Info)=>T.pair .nil a.h) Info.size Info.h := second (p:=fun _=>.nil) Fast.input
  apply Fast.pair _ h
  cases bit with
  | false =>
    simp only [out,Bool.false_eq_true,if_false,tape,Walk.cells_bits,←TreeIO.number]
    exact packed get.fast (width_by get)
  | true =>
    have b : Small Info.size Info.u := Small.scale.mono (fun a=>Nat.le_add_left _ _)
    have z := fill (.bit false) get b (a:=fun _=>[]) (.const .nil)
    rw [show (fun s: Info=>out true s.u)=(fun s: Info=>List.replicate s.u (.bit false)) from rfl]
    simpa only [List.append_nil] using z

theorem local_step (bit : Bool) (a : Info) {M : ℕ} (le : a.size ≤ M) :
    Step (prepare bit).code ((prepare bit).fee (5*M+1)) .nil a.h (out bit a.u) a.h := by
  have u : a.u≤M := (Nat.le_add_left _ _).trans le
  have h : width a.h≤M := by unfold Info.size at le;omega
  apply (prepare bit).step a (le.trans (by omega)) (by rw [TreeIO.nil_width];omega)
    (h.trans (by omega)) (h.trans (by omega))
  cases bit with
  | false =>
    have := Genus.width_num a.u
    have t : a.u.size ≤ a.u := Nat.size_le.mpr Nat.lt_two_pow_self
    change (tape (num a.u)).length ≤ _
    rw [TreeIO.tape_len];omega
  | true =>
    change (List.replicate a.u (Cell.bit false)).length ≤ _
    rw [List.length_replicate];omega

def cost (bit : Bool) (M : ℕ) := Once.price (prepare bit).code ((prepare bit).fee (5*M+1))
def block (bit : Bool) := Once.block (prepare bit).code
theorem exec (bit : Bool) (a : Info) {M : ℕ} (le : a.size ≤ M) :
    (block bit).Exec (Once.bank (tape a.h) []) (Once.bank (tape a.h) (out bit a.u))
      (cost bit M) := Once.exec (local_step bit a le)

theorem rate {X : ℕ→Type} {m : Cost X} (bit : Bool) (h : Rate 0 m) :
    Rate 0 (fun N x=>cost bit (m N x)) :=
  Once.price_rate _ ((prepare bit).fee_rate (((Rate.c 5).left h).add (.c 1)))

end Before
end Survey
end
end BitTape.Packing
#print axioms BitTape.Packing.Survey.Before.exec
