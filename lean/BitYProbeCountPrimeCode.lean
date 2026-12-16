module

public import BitYProbeCountPrime

@[expose] public section

/-! A direct curried implementation of the metered primality test,
including the returned instruction cost. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible NativePrimeInstructionClock

def clockSize (s : ℕ × ℕ) := s.1+s.2.size
def clockInput (s : ℕ × ℕ) := T.pair (num s.1) (num s.2)

theorem clock_uniform : ∃ p : T, ∃ m : ℕ, ∀ C n c,
    Within p (.pair (.pair (num C) (num n)) c) (encodeTest C n) ((C+n.size+2)^m) := by
  have s : Small clockSize Prod.fst := Small.scale.mono (by intro i; unfold clockSize; omega)
  have a : Num clockInput clockSize Prod.fst :=
    Num.of_small s (Fast.left (y:=fun i => num i.2) Fast.input)
  have b : Num clockInput clockSize Prod.snd :=
    ⟨Small.scale.mono (by intro i; unfold clockSize; omega),
      Fast.right (x:=fun i => num i.1) Fast.input⟩
  obtain ⟨p,_,⟨m,h⟩,e⟩ := metered a s b
  exact ⟨p,m,fun C n c => (e (C,n) c).mono (h _)⟩

noncomputable def clockCore := Classical.choose clock_uniform
noncomputable def clockExponent := Classical.choose (Classical.choose_spec clock_uniform)
noncomputable def clockBody : T := .app (.lam clockCore) (.mk (.fst .outer) .arg)
noncomputable def clockCode := T.lam (.lam clockBody)

theorem clock_body (C n : ℕ) (c : T) :
    Within clockBody (.pair (num n) (.pair clockBody (.pair (num C) c)))
      (encodeTest C n) ((C+n.size+2)^clockExponent+9) := by
  have hv : ∀ z, Within clockCore (.pair (.pair (num C) (num n)) z) (encodeTest C n)
      ((C+n.size+2)^clockExponent) := Classical.choose_spec (Classical.choose_spec clock_uniform) C n
  exact (Within.app .lam (Within.outer.left.mk Within.arg) (hv _)).mono (by omega)

theorem clock_counted {a b ρ : T} {C n i j : ℕ} (hc : Within a ρ (num C) i)
    (hn : Within b ρ (num n) j) :
    Within (.app (.app clockCode a) b) ρ (encodeTest C n) (i+j+(C+n.size+2)^clockExponent+13) :=
  (Within.app (Within.app .lam hc .lam) hn (clock_body _ _ _)).mono (by omega)

theorem meteredTest_rule (ρ : T) :
    Realizes (Arrow RN (fun _ => Arrow RN (fun _ => RP RB RN))) meteredTest clockCode ρ := by
  apply Realizes.lam
  rintro C _ rfl
  apply Realizes.lam
  rintro n _ rfl
  exact ⟨_,(clock_body C n _).value,_,_,rfl,rfl,rfl⟩

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.meteredTest_rule
