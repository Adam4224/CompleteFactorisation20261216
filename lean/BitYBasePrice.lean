module

public import BitYBaseState

@[expose] public section

/-! Uniform estimates for creating and querying both callbacks on
arbitrary families of word-size moduli and arguments. -/
namespace BitYBaseCalls
open BitXCode BitYFeasible BitYCost BitYSparseCode
open BitOrderedBaseSeed (digits correction)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000

def cCharge (N n q r : ℕ) := setup n + BitYDigit.work q r (n+2) N + 1

def eCharge (N n q r : ℕ) :=
  price N n q r + (BitYCorrection.out (request N n q r .nil)).length*(tick (n+2)+40) + 26

variable {F Q R I ρ f : T} {N n q r i a b h j : ℕ}

theorem c_call (good : BaseC N n f) (hf : Within F ρ f a)
    (hq : Within Q ρ (num q) b) (hr : Within R ρ (num r) h)
    (hi : Within I ρ (num i) j) (pos : i ≤ n+2) :
    Within (.app (.app (.app F Q) R) I) ρ (integer (digits q r (n+2) N i))
      (a+b+h+j+cCharge N n q r) := by
  obtain ⟨γ,u⟩ := digits_counted good hf hq hr
  have v := (BitYDigit.at_index q r (n+2) N γ ⟨i,Nat.lt_succ_of_le pos⟩).1
  exact (v.run u hi).mono (by unfold cCharge; omega)

theorem e_call (good : BaseE N n f) (hf : Within F ρ f a)
    (hq : Within Q ρ (num q) b) (hr : Within R ρ (num r) h)
    (hi : Within I ρ (num i) j) (pos : i ≤ n+2) :
    Within (.app (.app (.app F Q) R) I) ρ
      (integer (correction (n+2) r (digits q r (n+2) N) (BitOrderedBinarySeed.word (n+2)) i))
      (a+b+h+j+eCharge N n q r) := by
  obtain ⟨γ,η,u⟩ := correction_counted good hf hq hr
  have v := BitYCorrection.request (request N n q r γ) η i
  have len : (BitYCorrection.out (request N n q r γ)).length =
      (BitYCorrection.out (request N n q r .nil)).length := rfl
  have t : tick i + 40 ≤ tick (n+2) + 40 := by
    have := Nat.size_le_size pos
    unfold tick
    omega
  have m := Nat.mul_le_mul_left (BitYCorrection.out (request N n q r γ)).length t
  rw [len] at m
  have c := v.run u hi
  rw [len] at c
  exact c.mono (by unfold eCharge; omega)

theorem polynomial {S : Type} {w N n q r : S → ℕ}
    (input : Small w (fun s => (N s).size)) (deg : Small w n)
    (modulus : Small w (fun s => (q s).size)) (arg : Small w (fun s => (r s).size)) :
    Small w (fun s => cCharge (N s) (n s) (q s) (r s)) ∧
    Small w (fun s => eCharge (N s) (n s) (q s) (r s)) := by
  let C := Small.const (w:=w)
  have d := deg.add (C 2)
  have start := ((C 15).mul d.bits).add (C 250)
  have span := (((((modulus.add arg).add d).add input).add d).add (C 2))
  have work := (span.pow (BitYSeed.exp BitYDigit.feasible)).add (C 50)
  have bits := span.pow (Classical.choose BitYDigit.widths.width)
  have word : Small w (fun s => (BitOrderedBinarySeed.word (n s+2)).length) :=
    (d.add (C 1)).mono (fun s => BitYBinary.bounded _)
  have scale := ((((d.add arg).add word).add work).add bits)
  have cost := ((scale.add (C 2)).pow (BitYSeed.exp BitYCorrection.feasible.fast)).add (C 40)
  have build := (cost.add ((C 2).mul start)).add (C 120)
  let v := fun s => request (N s) (n s) (q s) (r s) .nil
  obtain ⟨k,le⟩ := BitYCorrection.feasible.len
  have length : Small w (fun s => (BitYCorrection.out (v s)).length) :=
    ((scale.add (C 2)).pow k).mono (fun s => le (v s))
  have tickPrice := ((C 256).mul (d.bits.add (C 1))).add (C 40)
  exact ⟨(start.add work).add (C 1),(build.add (length.mul tickPrice)).add (C 26)⟩

end
end BitYBaseCalls
set_option linter.hashCommand false in
#print axioms BitYBaseCalls.polynomial
