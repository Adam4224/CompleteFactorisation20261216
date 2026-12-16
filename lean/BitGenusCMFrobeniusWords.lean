module

public import BitGenusCMPell

@[expose] public section

/-! Integral expressions in Frobenius acting on the periodic lattice quotient. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


inductive Word {G : Type} [AddCommGroup G] (g : G →+ G) : (G →+ G) → Prop
  | id : Word g (AddMonoidHom.id G)
  | add {u v} : Word g u → Word g v → Word g (u+v)
  | neg {u} : Word g u → Word g (-u)
  | step {u} : Word g u → Word g (g.comp u)

theorem Word.smul {G : Type} [AddCommGroup G] {g u : G →+ G} (w : Word g u) (k : ℤ) :
    Word g (k • u) := by
  have h (n : ℕ) : Word g (n • u) := by
    induction n with
    | zero => simpa using w.add w.neg
    | succ n ih => rw [succ_nsmul]; exact ih.add w
  cases k with
  | ofNat n => simpa using h n
  | negSucc n => rw [show Int.negSucc n = -(↑(n+1 : ℕ):ℤ) by omega,neg_smul,natCast_zsmul]; exact (h (n+1)).neg

theorem Word.maps {G : Type} [AddCommGroup G] {g u : G →+ G} (w : Word g u)
    (H : AddSubgroup G) (h : ∀ x ∈ H, g x ∈ H) (x : G) (hx : x ∈ H) : u x ∈ H := by
  induction w with
  | id => exact hx
  | add _ _ a b => exact H.add_mem a b
  | neg _ a => exact H.neg_mem a
  | step _ a => exact h _ a

def powerAct (n : ℕ) : A J →+ A J where
  toFun := (F J)^[n]
  map_zero' := Function.iterate_fixed (map_zero (F J)) n
  map_add' := Projective.iter_add (F J).toAddMonoidHom n

def acts (z : LPPIntegralClass.CM p a b) (u : A J →+ A J) :=
  ∀ (x : A J) y, x.val = residue J y → (u x).val = residue J (z*y)

def generated (n : ℕ) : AddSubgroup (LPPIntegralClass.CM p a b) where
  carrier := {z | ∃ u, Word (powerAct J n) u ∧ acts J z u}
  zero_mem' := by
    refine ⟨0,?_,fun x y _ => ?_⟩
    · simpa using (Word.id (g := powerAct J n)).add Word.id.neg
    · rw [zero_mul];rfl
  add_mem' := by
    rintro z w ⟨u,a,h⟩ ⟨v,b,g⟩
    refine ⟨u+v,a.add b,fun x y e => ?_⟩
    change (u x).val + (v x).val = _
    rw [h x y e,g x y e,add_mul]
    rfl
  neg_mem' := by
    rintro z ⟨u,a,h⟩
    refine ⟨-u,a.neg,fun x y e => ?_⟩
    change -(u x).val = _
    rw [h x y e,neg_mul]
    rfl

omit [Fact p.Prime] in
theorem step_generated (n : ℕ) (z) (h : z ∈ generated J n) :
    rationalRoot p a b ^ n * z ∈ generated J n := by
  obtain ⟨u,w,g⟩ := h
  refine ⟨_,w.step,fun x y e => ?_⟩
  change ((F J)^[n] (u x)).val = _
  rw [iterate_val,g _ _ e,pow_residue,mul_assoc]
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.step_generated
