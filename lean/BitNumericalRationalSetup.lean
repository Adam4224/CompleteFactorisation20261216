module

public import BitPublicAttempt
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The setup prefix reads numerical ranks directly and stops at the first
reached rejection or proper divisor. -/
namespace BitNumericalRationalSetup
open MainInternalChildLoop (Outcome)
open KalaiExactCoin (value Word readWord)
open GuardedPublicDependency (guardUnit Failure gcd_eq_one_iff)
open PhysicalFieldSetup (stopFailure)
set_option maxHeartbeats 800000
set_option maxRecDepth 5700

def width (l u : ℕ) : ℕ := (u-l-1).size

theorem width_eq (l u : ℕ) : width l u=PhysicalRationalAffine.width l u := by
  simp only [width,PhysicalRationalAffine.width,Nat.card_Ioc]

def affine (l u i : ℕ) : Option ℕ := if i<u-l then some (l+1+i) else none

def first (w : ℕ) (f : ℕ→Option ℕ) : ℕ → List Bool → Option (Option ℕ×List Bool)
  | 0,bits => some (none,bits)
  | n+1,bits => (readWord w bits).bind fun (v,tail) =>
    match f (value w v) with
    | some a => some (some a,tail)
    | none => first w f n tail

theorem first_eq (w : ℕ) (f : ℕ→Option ℕ) (g : NativeProbeFairBits.Bits w→Option ℕ)
    (same : ∀v, f (value w v)=g (RoughRationalPacketPrefix.decode w v)) (n : ℕ) (bits : List Bool) :
    first w f n bits=RoughRationalPacketPrefix.readFirst g n bits := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    unfold first RoughRationalPacketPrefix.readFirst RoughRationalPacketPrefix.readBits
    cases readWord w bits with
    | none => rfl
    | some p =>
      obtain ⟨v,tail⟩ := p
      dsimp only [Option.map,Option.bind]
      rw [same]
      cases g (RoughRationalPacketPrefix.decode w v) with
      | none => exact ih tail
      | some _ => rfl

private theorem decode_val (w : ℕ) (v : Word w) :
    (NativeProbeFairBits.decode w (RoughRationalPacketPrefix.decode w v)).val=value w v := by
  unfold RoughRationalPacketPrefix.decode
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem prime_eq (test : ℕ→Bool) (M n : ℕ) (bits : List Bool) :
    first (width (3*M/4) M) (fun i=>(affine (3*M/4) M i).filter test) n bits=
      RoughRationalPacketPrefix.readFirst (PhysicalRationalBits.primeWord test M) n bits := by
  rw [width_eq]
  apply first_eq
  intro v
  unfold PhysicalRationalBits.primeWord PhysicalRationalAffine.affine affine
  rw [decode_val]

theorem offset_eq (M n : ℕ) (bits : List Bool) :
    first (width (M/2) (3*M/4)) (affine (M/2) (3*M/4)) n bits=
      RoughRationalPacketPrefix.readFirst (PhysicalRationalBits.offsetWord M) n bits := by
  rw [width_eq]
  apply first_eq
  intro v
  unfold PhysicalRationalBits.offsetWord PhysicalRationalAffine.affine affine
  rw [decode_val]

def guard {N : ℕ} [NeZero N] (z : ZMod N) : Except (Failure N) Unit :=
  if h : z.val.gcd N=1 then .ok ()
  else if nz : z=0 then .error .zero
  else .error (.factor (z.val.gcd N) (PublicComplete.guard z nz
    (fun hu=>h ((gcd_eq_one_iff z).mpr hu))))

theorem guard_eq {N : ℕ} [NeZero N] (z : ZMod N) :
    guard z=(guardUnit z).map (fun _=>()) := by
  unfold guard guardUnit
  by_cases yes : z.val.gcd N=1
  · simp only [dif_pos yes,Except.map]
  · simp only [dif_neg yes]
    by_cases zero : z=0
    · simp only [dif_pos zero,Except.map]
    · simp only [dif_neg zero,Except.map]

def finishGuard {N : ℕ} {A : Type} : Failure N→Outcome N A
  | .zero => .failed
  | .factor d cert => .factor d ⟨cert.2.1,cert.2.2,cert.1⟩

theorem finishGuard_eq {N : ℕ} {A : Type} (e : Failure N) :
    (finishGuard e : Outcome N A)=stopFailure e := by
  cases e <;> rfl

def run (N M p o : ℕ) [NeZero N] (test : ℕ→Bool) (bits : List Bool) :
    Option (Outcome N (ℕ×ℕ)×List Bool) :=
  (first (width (3*M/4) M) (fun i=>(affine (3*M/4) M i).filter test) p bits).bind fun (result,tail) =>
    match result with
    | none => some (.failed,tail)
    | some Q =>
      match guard (Q:ZMod N) with
      | .error e => some (finishGuard e,tail)
      | .ok () => (first (width (M/2) (3*M/4)) (affine (M/2) (3*M/4)) o tail).map fun (place,last) =>
        ((match place with | none=>.failed | some r=>.row (Q,r)),last)

theorem run_eq (N M p o : ℕ) [NeZero N] (test : ℕ→Bool) (bits : List Bool) :
    run N M p o test bits=RoughRationalPacketPrefix.run N M p o test bits := by
  simp only [run,RoughRationalPacketPrefix.run,prime_eq,offset_eq,guard_eq,finishGuard_eq]
  cases RoughRationalPacketPrefix.readFirst (PhysicalRationalBits.primeWord test M) p bits with
  | none => rfl
  | some out =>
    obtain ⟨answer,tail⟩ := out
    cases answer with
    | none => rfl
    | some q =>
      dsimp only [Option.bind]
      cases checked : guardUnit (q:ZMod N) with
      | error _ => simp only [checked,Except.map]
      | ok _ =>
        simp only [checked,Except.map]
        rfl

end BitNumericalRationalSetup

set_option linter.hashCommand false in
#print axioms BitNumericalRationalSetup.run_eq
