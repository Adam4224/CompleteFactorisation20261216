module

public import BitYPacketInputs

@[expose] public section

/-! Total cost of the numerical packet on arbitrary tapes. This also
covers early exits on either reader and returned factors. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

open BitYBaseCalls (Coefficients)
open BitYSetup.Field (headValue)
open BitYSetup (get)

noncomputable def exponent := Classical.choose BitYBaseCalls.installed
noncomputable def price (N n M σ : ℕ) :=
  firstPrice N M + nextPrice N n σ + (N.size+n+M.size+σ.size+2)^exponent + 2000

theorem body {N n : ℕ} [NeZero N] (M σ : ℕ) (τ : T) {x γ : T}
    (seed : Coefficients N n x) (hx : get γ 1=x) (hn : get γ 4=num n)
    (w : List Bool) (ρ : T) :
    ∃ v, Within packet (ctx N n M σ τ γ w ρ) v (price N n M σ) ∧ Reply v := by
  have a := start N n M σ τ γ w ρ
  cases ok : BitNumericalRationalSetup.run N M (N.size^3) (N.size^2)
      NativeLiteralPrimeTest.test w with
  | none =>
    rw [ok] at a
    exact ⟨_,(empty (b:=finish) (c:=next) a).mono (by unfold price; omega),.inl rfl⟩
  | some ans =>
    rcases ans with ⟨out,t⟩
    cases out with
    | failed =>
      rw [ok] at a
      exact ⟨_,(halt (b:=finish) (c:=next) (z:=.nil) (w:=.bits t) a).mono (by unfold price; omega),
        .inr ⟨_,t,rfl,.inl rfl⟩⟩
    | factor d cert =>
      rw [ok] at a
      exact ⟨_,(found (b:=finish) (c:=next) (z:=.pair (num d) (.pair .nil .nil)) (w:=.bits t)
        a).mono (by unfold price; omega),.inr ⟨_,t,rfl,.inr (.inr rfl)⟩⟩
    | row qr =>
      obtain ⟨Q,r⟩ := qr
      rw [ok] at a
      change Within first _ (somePair (.pair (.tag 1) (.pair (.pair (num Q) (num r)) .nil))
        (.bits t)) _ at a
      have b := second N n M σ Q r τ γ w t ρ
      cases getxs : RoughDyadicCoefficientCursor.run σ N.size (n+2) t with
      | none =>
        rw [getxs] at b
        exact ⟨_,(short (b:=finish) a b).mono (by unfold price; omega),.inl rfl⟩
      | some ans =>
        obtain ⟨xs,u⟩ := ans
        rw [getxs] at b
        let z := BitYSetup.Field.Guard.tree xs
        let e := lastFrame finish z (.bits u) (mid N n M σ Q r τ γ w t ρ)
        obtain ⟨y,step,rel⟩ := Classical.choose_spec BitYBaseCalls.installed ok getxs
          (idx 15 (num N) (env:=e) rfl) (idx 14 (num n) (env:=e) rfl)
          .literal (idx 8 (.pair (.lam BitYBaseCalls.initBody) γ) (env:=e) rfl)
          (idx 5 (headValue Q r) (env:=e) rfl) (idx 1 z (env:=e) rfl) seed hx hn
        have done := full (b:=finish) (x:=z) (t:=.bits u) a b step
        exact ⟨_,done.mono (by unfold price exponent; omega),.inr ⟨_,u,rfl,tagged rel⟩⟩

end
end BitYReaders
#print axioms BitYReaders.body
