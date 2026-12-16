module

public import BitOrderedBaseSeed
public import BitYProbeCountForm
public import BitYBinaryPoly

@[expose] public section

/-! Price the binary correction quotient when the coefficient closure
has a uniform bound on its calls at all positions through degree d. -/
namespace BitYCorrection
open BitXCode BitYCost BitYFeasible BitYProbeCount BitYPre
open BitOrderedBaseSeed (coefficients quotient)
open SparseBitPolynomial (Word)
set_option maxHeartbeats 3900000
set_option maxRecDepth 22000

structure Request where
  d : ℕ
  r : ℕ
  c : ℕ → ℤ
  B : Word
  f : T
  K : ℕ
  L : ℕ
  priced : ∀ i : Fin (d+1), Call f (num i.val) (integer (c i)) K
  width : ∀ i : Fin (d+1), (c i).natAbs.size ≤ L

def scale (s : Request) := s.d+s.r.size+s.B.length+s.K+s.L
def input (s : Request) := T.pair (num s.d) (.pair (num s.r) (.pair s.f (denseTree s.B)))
def out (s : Request) := quotient s.d s.r s.c s.B
def form (s : Request) : FieldIncidences.Form s.d := fun i => s.c i.val

theorem feasible : DW input scale (fun _ => 2) out := by
  have src : Fast input scale (fun s => .pair (num s.d) (.pair (num s.r) (.pair s.f (denseTree s.B)))) :=
    .input
  have b : Small scale scale := .scale
  have m : Modulus input scale (fun _ => 2) := ⟨fun _ => by decide,.const 2⟩
  have d : Small scale Request.d := b.mono (fun _ => by unfold scale; omega)
  have r : Num input scale Request.r :=
    ⟨b.mono (fun _ => by unfold scale; omega),src.right.left⟩
  have u : FormCalls input scale Request.d form :=
    FormCalls.create (Num.of_small d src.left) d src.right.right.left
      (b.mono (g:=Request.K) (fun _ => by unfold scale; omega)) Request.priced
      (b.mono (g:=Request.L) (fun _ => by unfold scale; omega)) Request.width
  have a : DW input scale (fun _ => 2) Request.B :=
    ⟨b.mono (fun _ => by unfold scale; omega),src.right.right.right⟩
  have diff := a.minus m (u.reduce m)
  have line := DW.cons (coeff_neg m (Coeff.ofNat m r)) (DW.cons (Coeff.one m) DW.empty)
  have f : ∀ _ : Request, Fact (Nat.Prime 2) := fun _ => ⟨Nat.prime_two⟩
  have hit := (divideWord f m diff line).1
  simp only [BitProbeDenseDivisionPrice.value] at hit
  exact hit

theorem bounded {d : ℕ} {c : ℕ → ℤ} {f : T} (a : Arrow RN (fun _ => RI) c f) :
    ∃ K L : ℕ, (∀ i : Fin (d+1), Call f (num i.val) (integer (c i)) K) ∧
      (∀ i : Fin (d+1), (c i).natAbs.size ≤ L) := by
  have each (i : Fin (d+1)) : ∃ k, Call f (num i.val) (integer (c i)) k := by
    obtain ⟨_,ev,rfl⟩ := a i.val _ rfl
    exact BitYBird.call_exists ev
  choose k h using each
  let l := fun i : Fin (d+1) => (c i).natAbs.size
  exact ⟨Finset.univ.sup k,Finset.univ.sup l,
    fun i => (h i).mono (Finset.le_sup (f:=k) (Finset.mem_univ i)),
    fun i => Finset.le_sup (f:=l) (Finset.mem_univ i)⟩

end BitYCorrection
set_option linter.hashCommand false in
#print axioms BitYCorrection.feasible
