module

public import BitYSetupWidths

@[expose] public section

/-! The ordered prime and offset ranks both fit in the scheduled height.
Thus the width and callback prices are uniform in the successful reply. -/
namespace BitYSetup.Field
open BitXCode BitYFeasible
open BitNumericalRationalSetup (first width affine)
open BitYAffine (bounded)
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000
noncomputable section

theorem ranks {N M p o q r : ℕ} [NeZero N] {test : ℕ → Bool} {w t : List Bool}
    (ok : BitNumericalRationalSetup.run N M p o test w = some (.row (q,r),t)) :
    q ≤ M ∧ r ≤ M := by
  unfold BitNumericalRationalSetup.run at ok
  cases head : first (BitNumericalRationalSetup.width (3*M/4) M) (fun i => (affine (3*M/4) M i).filter test) p w with
  | none => rw [head] at ok; cases ok
  | some h =>
    obtain ⟨y,s⟩ := h
    rw [head] at ok
    cases y with
    | none => cases ok
    | some Q =>
      have qle := bounded _ _ _ _ _ _ _ head
      dsimp only [Option.bind] at ok
      cases guard : BitNumericalRationalSetup.guard (Q:ZMod N) with
      | error err =>
        rw [guard] at ok
        cases err <;> cases ok
      | ok u =>
        cases u
        rw [guard] at ok
        dsimp only at ok
        cases data : first (BitNumericalRationalSetup.width (M/2) (3*M/4)) (affine (M/2) (3*M/4)) o s with
        | none => rw [data] at ok; cases ok
        | some a =>
          obtain ⟨b,z⟩ := a
          rw [data] at ok
          cases b with
          | none => cases ok
          | some R =>
            have filt : (fun i => (affine (M/2) (3*M/4) i).filter (fun _ => true)) =
                affine (M/2) (3*M/4) := by
              funext i
              cases affine (M/2) (3*M/4) i <;> rfl
            rw [← filt] at data
            have rle := bounded _ _ _ _ _ _ _ data
            cases ok
            omega

structure Record where
  N : ℕ
  n : ℕ
  M : ℕ
  σ : ℕ
  q : ℕ
  r : ℕ
  A : ℕ
  D : ℕ
  K : ℕ
  prime : q ≤ M
  offset : r ≤ M

def size (s : Record) := s.N.size+s.n+s.M.size+s.σ.size+s.A+s.D+s.K
def fee (s : Record) := charge s.N s.n s.q s.r s.A s.D s.K (allBits s.N s.n s.q s.r s.σ)
def calls (s : Record) :=
  BitYBaseCalls.cCharge s.N s.n s.q s.r + BitYBaseCalls.eCharge s.N s.n s.q s.r

theorem uniform : Small size (fun s => fee s + calls s) := by
  have input : Small size (fun s => s.N.size) := Small.scale.mono (by intro s; unfold size; omega)
  have n : Small size Record.n := Small.scale.mono (by intro s; unfold size; omega)
  have m : Small size (fun s => s.M.size) := Small.scale.mono (by intro s; unfold size; omega)
  have q : Small size (fun s => s.q.size) := m.mono (fun s => Nat.size_le_size s.prime)
  have r : Small size (fun s => s.r.size) := m.mono (fun s => Nat.size_le_size s.offset)
  have scale : Small size (fun s => s.σ.size) := Small.scale.mono (by intro s; unfold size; omega)
  have a : Small size Record.A := Small.scale.mono (by intro s; unfold size; omega)
  have d : Small size Record.D := Small.scale.mono (by intro s; unfold size; omega)
  have k : Small size Record.K := Small.scale.mono (by intro s; unfold size; omega)
  have b := widths (N:=Record.N) (σ:=Record.σ) (q:=Record.q) (r:=Record.r) input n q r scale
  obtain ⟨l,u⟩ := BitYBaseCalls.polynomial (N:=Record.N) (q:=Record.q) (r:=Record.r) input n q r
  exact (charge_small (N:=Record.N) (q:=Record.q) (r:=Record.r) input n q r a d k b).add (l.add u)

end
end BitYSetup.Field
#print axioms BitYSetup.Field.ranks
#print axioms BitYSetup.Field.uniform
