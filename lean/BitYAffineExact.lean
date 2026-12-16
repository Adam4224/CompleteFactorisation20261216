module

public import BitYAffineRun

@[expose] public section

/-! Equivalence to the dependent source guard, including factor returns. -/
namespace BitYAffine
open BitXCode BitYCost BitYPre BitYFeasible
open BitNumericalRationalSetup (first width affine run)
open BitYSetup.Field (OutcomeR)
open BitYSetup.Field.Guard (failed factor pass)
open MainInternalChildLoop (Outcome)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev Answer (N : ℕ) := Option (Outcome N (ℕ × ℕ) × List Bool)
def encode {N : ℕ} : Answer N → T
  | none => .nil
  | some (.failed,t) => done failed t
  | some (.factor d _,t) => done (factor d) t
  | some (.row (Q,r),t) => done (pass (.pair (num Q) (num r))) t

theorem encode_ok {N : ℕ} (a : Answer N) :
    RO (RP (OutcomeR N (RP RN RN)) (RL RB)) a (encode a) := by
  rcases a with _ | ⟨out,t⟩
  · rfl
  cases out with
  | failed => exact ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits t⟩
  | factor d cert => exact ⟨_,rfl,_,_,rfl,⟨rfl,rfl,rfl,trivial⟩,bool_bits t⟩
  | row q =>
    obtain ⟨Q,r⟩ := q
    exact ⟨_,rfl,_,_,rfl,⟨rfl,⟨_,_,rfl,rfl,rfl⟩,trivial⟩,bool_bits t⟩

theorem place_eq (N M o Q : ℕ) (bits : List Bool) :
    place M o Q bits =
      encode (N:=N) ((first (width (M/2) (3*M/4)) (affine (M/2) (3*M/4)) o bits).map
        fun (a,t) => ((match a with | none => .failed | some r => .row (Q,r)),t)) := by
  have eq : (fun i => (affine (M/2) (3*M/4) i).filter (fun _ => true)) =
      affine (M/2) (3*M/4) := by
    funext i
    cases affine (M/2) (3*M/4) i <;> rfl
  unfold place search
  rw [eq]
  rcases first (width (M/2) (3*M/4)) (affine (M/2) (3*M/4)) o bits with _ | ⟨_ | r,t⟩ <;> rfl

theorem result_eq (N M p o : ℕ) [NeZero N] (test : ℕ → Bool) (bits : List Bool) :
    result N M p o test bits = encode (run N M p o test bits) := by
  unfold result search run
  rcases first (width (3*M/4) M) (fun i => (affine (3*M/4) M i).filter test) p bits with
    _ | ⟨_ | Q,t⟩
  · rfl
  · rfl
  dsimp only [Option.bind,route,guard,BitNumericalRationalSetup.guard]
  rw [← ZMod.val_natCast]
  by_cases unit : (Q : ZMod N).val.gcd N=1
  · rw [ite_eq_left unit,dite_eq_left unit]
    exact place_eq N M o Q t
  rw [ite_eq_right unit,dite_eq_right unit]
  by_cases hz : (Q : ZMod N) = 0
  · rw [dite_eq_left hz,ite_eq_left (by simp [hz])]
    rfl
  rw [dite_eq_right hz,ite_eq_right (fun h => hz (ZMod.val_injective N (by rw [h,ZMod.val_zero])))]
  rfl

end BitYAffine
#print axioms BitYAffine.result_eq
