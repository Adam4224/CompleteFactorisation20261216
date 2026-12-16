module

public import BitYFlagPaidEntry
import all BitCantorPaidTreeBound

@[expose] public section

/-! The paid report, ready for binding before public trial translation.
All seven parameters use the ordinary curried calling convention. -/
noncomputable section
namespace BitYFlagPaid
open BitXCode BitYCost BitYPre BitYPrivate
open BitCantorPaidTree (Receipt Kids after consume walk atNode)
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open BitCantorPaidTreeBound (potential)
open GuardedCantorRecognition (cutoff cutoffBits)
open private split_room power_room positive node_mono after_bound from BitCantorPaidTreeBound
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option autoImplicit false

open BitYPublic (RPay RRead)
open BitAuxiliaryPaidReport (report)
open BitXCode (index)

def body : T := .app (.lam entry)
  (.mk (index 3) (.mk (index 4) (.mk (index 2) (.mk (index 1) (index 0)))))

def code : T := .lam (.lam (.lam (.lam (.lam (.lam (.lam body))))))

def capture (ρ : T) (fee N y a : ℕ) : T :=
  .pair (num a) (.pair (.lam body)
    (.pair (num y) (.pair (.lam (.lam body))
      (.pair (num N) (.pair (.lam (.lam (.lam body)))
        (.pair (num fee) (.pair (.lam (.lam (.lam (.lam body))))
          (.pair .nil (.pair (.lam (.lam (.lam (.lam (.lam body)))))
            (.pair .nil (.pair (.lam (.lam (.lam (.lam (.lam (.lam body)))))) ρ)))))))))))

def saved (ρ : T) (fee N y a : ℕ) := T.pair body (capture ρ fee N y a)

theorem counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee N y a : ℕ) {F : ℕ} (h : Room N y F) (w : List Bool) (ρ : T) :
    let q := report rh grh fee N y a w
    ∃ v, Call (saved ρ fee N y a) (.bits w) (.pair (num q.1) v) (price N fee y F+50) ∧
      RRead RReport q.2 v := by
  let env := T.pair (.bits w) (saved ρ fee N y a)
  have n := indexed 3 (ρ:=env) (x:=num N) rfl
  have f := indexed 4 (ρ:=env) (x:=num fee) rfl
  have z := indexed 2 (ρ:=env) (x:=num y) rfl
  have x := indexed 1 (ρ:=env) (x:=num a) rfl
  have tape := indexed 0 (ρ:=env) (x:=.bits w) rfl
  obtain ⟨v,c,r⟩ := entry_counted rh grh N fee y a h w (.pair entry env)
  exact ⟨v,Call.body ((Within.app Within.lam (n.mk (f.mk (z.mk (x.mk tape)))) c).mono
    (by omega)),r⟩

def budget (N y : ℕ) := (Finset.range (N^3+1)).sup fun a => cost a y N.size (N^3) (N^3)
theorem enough (N y : ℕ) : Room N y (budget N y) :=
  fun _b h=>Finset.le_sup (f:=fun a=>cost a y N.size (N^3) (N^3))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

abbrev Rule : Rel (RiemannHypothesis → CharacterAbel.GRH → ℕ → ℕ → ℕ → ℕ →
    BitAuxiliaryPaidDrive.Pay FifthPrintedGateWiring.Report) :=
  Arrow (BitXCode.Erased RiemannHypothesis) fun _ =>
    Arrow (BitXCode.Erased CharacterAbel.GRH) fun _ =>
      Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => RPay RReport

theorem rule (ρ : T) : Realizes Rule report code ρ := by
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  rintro fee _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro y _ rfl
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  intro w t bits
  obtain rfl := BitYCoin.input_repr w t bits
  obtain ⟨v,c,r⟩ := counted rh grh fee N y a (enough N y) w ρ
  obtain ⟨b,d,e,c⟩ := c
  change T.pair body (capture ρ fee N y a) = T.pair b d at e
  obtain ⟨rfl,rfl⟩ := T.pair.inj e
  exact ⟨_,c.value,_,_,rfl,rfl,r⟩

end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.rule
