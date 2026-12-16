module

public import BitTapePickScalarRead
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Apply the mounted multiplier once per terminating scalar,
including zero multipliers. The multiplier and input tapes end blank. -/
namespace BitTape.Pick.Scalar
open ScaleRun (maskRow)
open Tickets (plain plain_cons)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {N w t : ℕ} {mul : Block Port}

def price (w t l : ℕ) := l*(2*w+5+t)+1

theorem once (h : Spec N w t mul) (a b : ℕ) (ha : a<N) (hb : b<N) (x : L) :
    (step mul).Exec (frame (num w a) (num w N) (maskRow (low b w)++x))
      (frame (num w (a*b%N)) (num w N) x) (2*w+2+1+t) := by
  apply (read w b _ _ x).seq
  apply mulLink.subrun (h a b ha hb)
  · intro i; rfl
  · intro i; rfl
  · rintro (i|i) h <;> first | rfl | cases h

theorem run (h : Spec N w t mul) (a : ℕ) (ha : a<N) (xs : List ℕ) (fit : ∀ b∈xs,b<N) :
    (program mul).Exec (frame (num w a) (num w N) (plain w xs))
      (frame (num w (a*xs.prod%N)) (num w N) []) (price w t xs.length) := by
  induction xs generalizing a with
  | nil =>
    rw [List.prod_nil,mul_one,Nat.mod_eq_of_lt ha,price,List.length_nil,Nat.zero_mul]
    exact Block.exit (step mul) (i:=.inr ()) (m:=frame (num w a) (num w N) []) rfl
  | cons b xs ih =>
    rw [plain_cons,List.prod_cons,←Nat.mul_assoc,←Nat.mod_mul_mod]
    have tail := ih (a*b%N) (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le a) ha))
      (fun x hx=>fit x (List.mem_cons_of_mem _ hx))
    have occupied : frame (num w a) (num w N) (maskRow (low b w) ++ plain w xs) (.inr ()) ≠ [] := by
      change maskRow _ ++ _ ≠ []
      simp [maskRow]
    exact ((once h a b ha (fit _ List.mem_cons_self) _).iter occupied tail).mono
      (by rw [List.length_cons,price,price,Nat.succ_mul xs.length];omega)

theorem residues [NeZero N] (h : Spec N w t mul) (a : ZMod N) (xs : List (ZMod N)) :
    (program mul).Exec (frame (num w a.val) (num w N) (plain w (xs.map ZMod.val)))
      (frame (num w (a*xs.prod).val) (num w N) []) (price w t xs.length) := by
  have g := run h a.val (ZMod.val_lt _) (xs.map ZMod.val) (by
    intro b hb; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb; exact ZMod.val_lt _)
  have e : a.val*(xs.map ZMod.val).prod%N = (a*xs.prod).val := by
    rw [←ZMod.val_natCast,Nat.cast_mul,Nat.cast_list_prod,List.map_map]
    simp
  rw [List.length_map,e] at g
  exact g

end BitTape.Pick.Scalar
#print axioms BitTape.Pick.Scalar.run
#print axioms BitTape.Pick.Scalar.residues
