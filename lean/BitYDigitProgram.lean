module

public import BitYDigitCompute
public import BitYUniform
public import BitYSparseMatrix

@[expose] public section

/-! Curried, polynomial-time callbacks for the base coefficients.
Handle every modulus, including the integer convention at zero. -/
namespace BitYDigit
open BitXCode BitYFeasible BitYMetadata BitYCost BitYSparseCode
open BitOrderedBaseSeed (digits)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

structure Query where
  q : ℕ
  r : ℕ
  d : ℕ
  z : ℤ
  i : ℕ

def size (v : Query) := v.q.size+v.r.size+v.d+v.z.natAbs.size+v.i.size
def input (v : Query) := T.pair (num v.q) (.pair (num v.r) (.pair (num v.d)
  (.pair (integer v.z) (num v.i))))
def output (v : Query) := integer (digits v.q v.r v.d v.z v.i)

def value (v : Query) := digits v.q v.r v.d v.z v.i

theorem widths : Signed input size value := by
  have tail : Fast input size (fun v => T.pair (num v.r) (.pair (num v.d)
      (.pair (integer v.z) (num v.i)))) := Fast.right (x:=fun v => num v.q) Fast.input
  have b : Small size size := .scale
  have q : Num input size Query.q :=
    ⟨b.mono (fun _ => by unfold size; omega), Fast.left
      (y:=fun v => .pair (num v.r) (.pair (num v.d) (.pair (integer v.z) (num v.i)))) Fast.input⟩
  have r : Num input size Query.r := ⟨b.mono (fun _ => by unfold size; omega),tail.left⟩
  have len : Small size Query.d := b.mono (fun _ => by unfold size; omega)
  have d : Num input size Query.d := Num.of_small len tail.right.left
  have z : Signed input size Query.z :=
    ⟨b.mono (fun _ => by unfold size; omega),tail.right.right.left⟩
  have i : Num input size Query.i :=
    ⟨b.mono (fun _ => by unfold size; omega),tail.right.right.right⟩
  exact compute q r d len z i

theorem feasible : Fast input size output := widths.fast

def inside := T.app (.lam (BitYSeed.body feasible))
  (.mk (BitXCode.index 4) (.mk (BitXCode.index 3) (.mk (BitXCode.index 2) (.mk (BitXCode.index 1) .arg))))
def code := T.lam (.lam (.lam (.lam (.lam inside))))
def cost (v : Query) := (size v+2)^BitYSeed.exp feasible + 50

def env (v : Query) (ρ : T) :=
  push (num v.i) inside (push (integer v.z) (.lam inside) (push (num v.d) (.lam (.lam inside))
    (push (num v.r) (.lam (.lam (.lam inside)))
      (push (num v.q) (.lam (.lam (.lam (.lam inside)))) ρ))))

theorem invoke (v : Query) (ρ : T) : Within inside (env v ρ) (output v) (cost v) := by
  let γ := env v ρ
  have a := (idx 4 (num v.q) (env:=γ) rfl).mk ((idx 3 (num v.r) (env:=γ) rfl).mk
    ((idx 2 (num v.d) (env:=γ) rfl).mk ((idx 1 (integer v.z) (env:=γ) rfl).mk
      (Within.arg (x:=num v.i)))))
  exact (Within.app .lam a (BitYSeed.priced feasible v _)).mono (by unfold cost; omega)

theorem counted {q r d i : ℕ} {z : ℤ} {Q R D Z I ρ : T} {a b c h j : ℕ}
    (hq : Within Q ρ (num q) a) (hr : Within R ρ (num r) b) (hd : Within D ρ (num d) c)
    (hz : Within Z ρ (integer z) h) (hi : Within I ρ (num i) j) :
    Within (.app (.app (.app (.app (.app code Q) R) D) Z) I) ρ (integer (digits q r d z i))
      (a+b+c+h+j+cost ⟨q,r,d,z,i⟩+10) :=
  (Within.app (.app (.app (.app (.app .lam hq .lam) hr .lam) hd .lam) hz .lam) hi
    (invoke ⟨q,r,d,z,i⟩ ρ)).mono (by omega)

theorem rule (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow RI fun _ =>
      Arrow RN fun _ => RI) digits code ρ := by
  apply Realizes.lam
  rintro q _ rfl
  apply Realizes.lam
  rintro r _ rfl
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  rintro z _ rfl
  apply Realizes.lam
  rintro i _ rfl
  exact ⟨_,(invoke ⟨q,r,d,z,i⟩ ρ).value,rfl⟩

end
end BitYDigit

noncomputable def YPrograms.code.BitOrderedBaseSeed.digits := BitYDigit.code
open BitXCode in
theorem YPrograms.correct.BitOrderedBaseSeed.digits (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow RI fun _ =>
      Arrow RN fun _ => RI) BitOrderedBaseSeed.digits YPrograms.code.BitOrderedBaseSeed.digits ρ :=
  BitYDigit.rule ρ

set_option linter.hashCommand false in
#print axioms BitYDigit.counted
set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitOrderedBaseSeed.digits
