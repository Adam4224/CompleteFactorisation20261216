module

public import BitYDigitWindow
public import BitYSeedBuild

@[expose] public section

/-! Count both installed base callbacks on their actual captured
environments, including the work of computing and retaining the
quotient for the binary correction. -/
namespace BitYBaseCalls
open BitXCode BitYCost BitYSparseCode BitYSeedBuild
open BitYDigit (capture correctionRequest)
open BitOrderedBinarySeed (word)
open BitOrderedBaseSeed (digits correction)
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000

def digitBody := T.app (.app (.app (.app BitYDigit.code (ix 1)) (ix 0)) (offset (ix 6)))
  (.app (.lam (.app ofNatCode (ix 0))) (ix 7))

def fixBody := T.app (.app (.app (.app BitYCorrection.code (offset (ix 8))) (ix 0))
  (.app (.app (ix 3) (ix 1)) (ix 0))) (ix 2)

def slot (i : ℕ) (ρ : T) := ((fun t : T => t.right.right)^[i] ρ).left
def localEnv (p ρ : T) (q r : ℕ) := push (num r) p (push (num q) (.lam p) ρ)

def BaseC (N n : ℕ) (f : T) : Prop :=
  ∃ ρ, f = .pair (.lam digitBody) ρ ∧ slot 4 ρ = num n ∧ slot 5 ρ = num N
def BaseE (N n : ℕ) (f : T) : Prop :=
  ∃ ρ, f = .pair (.lam fixBody) ρ ∧ slot 6 ρ = num n ∧
    slot 0 ρ = BitYBinary.enc (word (n+2)) ∧ BaseC N n (slot 1 ρ)

def setup (n : ℕ) := 15*(n+2).size+250

variable {N n q r a b c : ℕ} {F Q R ρ f : T}

theorem digits_counted (good : BaseC N n f) (hf : Within F ρ f a)
    (hq : Within Q ρ (num q) b) (hr : Within R ρ (num r) c) :
    ∃ γ, Within (.app (.app F Q) R) ρ (capture q r (n+2) N γ) (a+b+c+setup n) := by
  obtain ⟨t,rfl,deg,src⟩ := good
  let e := localEnv digitBody t q r
  have d := offset_cost (idx 6 (num n) (env:=e) deg)
  have m := idx 7 (num N) (env:=e) src
  have z : Within (.app (.lam (.app ofNatCode (ix 0))) (ix 7)) e (integer N) 30 := by
    exact (Within.app .lam m (Within.app .lam .arg (Within.mk .literal .arg))).mono (by omega)
  have x := BitYDigit.curry (idx 1 (num q) (env:=e) rfl) (idx 0 (num r) (env:=e) rfl) d z
  exact ⟨e,(Within.app (.app hf hq .lam) hr x).mono (by unfold setup; omega)⟩

def request (N n q r : ℕ) (γ : T) :=
  correctionRequest q r (n+2) N (word (n+2)) γ

def price (N n q r : ℕ) := BitYCorrection.price (request N n q r .nil) + 2*setup n + 120

theorem correction_counted (good : BaseE N n f) (hf : Within F ρ f a)
    (hq : Within Q ρ (num q) b) (hr : Within R ρ (num r) c) :
    ∃ γ η, Within (.app (.app F Q) R) ρ (BitYCorrection.saved (request N n q r γ) η)
      (a+b+c+price N n q r) := by
  obtain ⟨t,rfl,deg,ws,base⟩ := good
  let e := localEnv fixBody t q r
  have d := offset_cost (idx 8 (num n) (env:=e) deg)
  have rq := idx 1 (num q) (env:=e) rfl
  have rr := idx 0 (num r) (env:=e) rfl
  have cb := idx 3 (slot 1 t) (env:=e) rfl
  obtain ⟨γ,computed⟩ := digits_counted base cb rq rr
  have xs := idx 2 (BitYBinary.enc (word (n+2))) (env:=e) ws
  rw [← BitYCorrection.same] at xs
  have h := BitYCorrection.counted (request N n q r γ) d rr computed xs
  have eq : BitYCorrection.price (request N n q r γ) = BitYCorrection.price (request N n q r .nil) := rfl
  rw [eq] at h
  exact ⟨γ,e,(Within.app (.app hf hq .lam) hr h).mono (by unfold price setup; omega)⟩

end
end BitYBaseCalls
set_option linter.hashCommand false in
#print axioms BitYBaseCalls.correction_counted
