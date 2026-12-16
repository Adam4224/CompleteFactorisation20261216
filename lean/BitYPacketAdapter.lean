module

public import BitYPacketSolve

@[expose] public section

/-! Curried interface used by the generated sparse calls. The field
core needs only its own local visit theorem. -/
namespace BitYPacket
open BitXCode BitYCost BitYSparseCode BitYSparseCore
open BitSparsePaidMounted (solve)
open BitSparseLiveReserve (Mounted)
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
noncomputable section

def applyBody (p : T) : T := .app (.lam (runBody p))
  (.mk (.mk (.mk (BitXCode.index 4) (BitXCode.index 3)) (BitXCode.index 1))
    (.mk (BitXCode.index 2) .arg))

def solveCode (p : T) := T.lam (.lam (.lam (.lam (.lam (applyBody p)))))

variable {p : T} {f : ℕ → ℕ → ℕ → ℕ} {m c : ℕ} {x : T}

def frame (p : T) (m c : ℕ) (x : T) (j : ℕ) (bits : List Bool) (ρ : T) :=
  let a := applyBody p
  push (.bits bits) a (push (num j) (.lam a) (push x (.lam (.lam a))
    (push (num c) (.lam (.lam (.lam a))) (push (num m) (.lam (.lam (.lam (.lam a)))) ρ))))

theorem applied (spec : CoreSpec p f) {M : Mounted m c} (h : RMount m c M x)
    (j : ℕ) (bits : List Bool) (ρ : T) :
    ∃ t, Within (applyBody p) (frame p m c x j bits ρ)
      (paid t (solve M j bits).work) (cost f m c M.visits j+36) ∧
      RAnswer (solve M j bits).value t := by
  let γ := frame p m c x j bits ρ
  obtain ⟨t,d,e⟩ := run spec h j bits γ
  have args := (((idx 4 (num m) (env:=γ) rfl).mk
    (idx 3 (num c) (env:=γ) rfl)).mk (idx 1 (num j) (env:=γ) rfl)).mk
    ((idx 2 x (env:=γ) rfl).mk (Within.arg (x:=.bits bits)))
  exact ⟨t,(Within.app .lam args d).mono (by omega),e⟩

theorem solve_counted (spec : CoreSpec p f) {M : Mounted m c} (h : RMount m c M x)
    {j : ℕ} {bits : List Bool} {A B D E F ρ : T} {a b d e g : ℕ}
    (ha : Within A ρ (num m) a) (hb : Within B ρ (num c) b) (hd : Within D ρ x d)
    (he : Within E ρ (num j) e) (hg : Within F ρ (.bits bits) g) :
    ∃ t, Within (.app (.app (.app (.app (.app (solveCode p) A) B) D) E) F) ρ
      (paid t (solve M j bits).work) (a+b+d+e+g+cost f m c M.visits j+46) ∧
      RAnswer (solve M j bits).value t := by
  obtain ⟨t,v,r⟩ := applied spec h j bits ρ
  exact ⟨t,(Within.app (.app (.app (.app (.app .lam ha .lam) hb .lam) hd .lam) he .lam) hg v).mono
    (by omega),r⟩

theorem solve_rule (spec : CoreSpec p f) (ρ : T) :
    Realizes (Arrow RN fun {m} => Arrow RN fun {c} => Arrow (RMount m c) fun M =>
      Arrow RN fun j => Arrow (RL RB) fun bits => RR RAnswer)
      (@solve) (solveCode p) ρ := by
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro c _ rfl
  apply Realizes.lam
  intro M x h
  apply Realizes.lam
  rintro j _ rfl
  apply Realizes.lam
  intro bits b hb
  rw [BitYCoin.input_repr bits b hb]
  obtain ⟨t,v,r⟩ := applied spec h j bits ρ
  exact ⟨_,v.value,r,rfl,rfl,rfl,trivial⟩

end
end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.solve_rule
set_option linter.hashCommand false in
#print axioms BitYPacket.solve_counted
