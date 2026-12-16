module

public import BitTapePrivateGenusPacking

@[expose] public section

/-! The deterministic and curve arms consume exactly the literal reserved
packet prefix. A held cofactor suppresses further curve calculations. -/
noncomputable section
namespace BitTape.Private.Genus
open SmallFactorBranch (Divisor)
open SmallFactorDispatcher (Outcome)
open SmallFactorStreamedTrials (scan thenRead transform result scan_agrees)
open SmallFactorStreamedWalk (node skip)
open SmallFactorLiteralPrepare (prepareWith)
open GuardedCantorRecognition (cutoff cutoffBits)
open BitYPre (outcomeTree)
open SmallDivisor (out)

def decision (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {a : ℕ} (pos : 0<a) (y : ℕ) :=
  prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) a (cutoff y) pos

theorem drain {a y L : ℕ} {o v : Outcome a} {w t : List Bool}
    (h : skip a y L o w=some (v,t)) :
    v=o ∧ Packets.runInput a (cutoff y) (allot y L) true none w=some (none,t) := by
  unfold skip at h
  obtain ⟨x,hx,eq⟩ := Forest.map_some h
  rw [←scan_agrees] at hx
  obtain ⟨b,hb,e⟩ := Forest.map_some hx
  change x=some o at e
  rw [e] at eq
  refine ⟨eq,?_⟩
  unfold Packets.runInput PreHit.packet allot
  rw [←scan_agrees,transform,thenRead,hb]
  change some (SmallFactorBranch.first (fun _=>none : GenusTwoCompositeDraw.Bits a→Option (Divisor a)) _ b,t)=_
  rw [(SmallFactorBranch.first_none (fun _ : GenusTwoCompositeDraw.Bits a=>(none : Option (Divisor a))) _ b).mpr (fun _=>rfl)]

theorem node_packets (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {a : ℕ}
    (pos : 0<a) (y L : ℕ) {w t : List Bool} {o : Outcome a}
    (h : node rh grh a y L pos w=some (o,t)) :
    let q := decision rh grh pos y
    let v := planned q
    ∃ held : Option (Divisor a), ((present v)=true ∨ 1<a) ∧
      Packets.runInput a (cutoff y) (allot y L) (present v) none w=some (held,t) ∧
      chooseResult v (out held)=outcomeTree o := by
  let q := decision rh grh pos y
  change ∃ held : Option (Divisor a), (present (planned q)=true ∨ 1<a) ∧
    Packets.runInput a (cutoff y) (allot y L) (present (planned q)) none w=some (held,t) ∧
    chooseResult (planned q) (out held)=outcomeTree o
  have reached := h
  unfold node at reached
  rw [← show q=prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) a (cutoff y) pos from rfl] at reached
  revert reached
  cases q with
  | one e =>
    intro reached
    obtain ⟨rfl,empty⟩ := drain reached
    exact ⟨none,Or.inl rfl,empty,rfl⟩
  | prime e =>
    intro reached
    obtain ⟨rfl,empty⟩ := drain reached
    exact ⟨none,Or.inl rfl,empty,rfl⟩
  | divide d =>
    intro reached
    obtain ⟨rfl,empty⟩ := drain reached
    exact ⟨none,Or.inl rfl,empty,rfl⟩
  | compress e =>
    intro reached
    obtain ⟨rfl,empty⟩ := drain reached
    exact ⟨none,Or.inl rfl,empty,rfl⟩
  | curves big neg =>
    intro reached
    let : NeZero a := ⟨pos.ne'⟩
    let : Fact (1<a) := ⟨big⟩
    obtain ⟨held,hs,rfl⟩ := Forest.map_some reached
    refine ⟨held,Or.inr big,?_,?_⟩
    · unfold Packets.runInput
      unfold SmallFactorStreamedTrials.physical at hs
      have eq : (fun b=>if present (planned (.curves big neg : SmallFactorPreparation.Step a)) then none
          else Packets.check (cutoff y) b) = SmallFactorBranch.checked a (cutoff y) := by
        funext b
        simpa only [planned,decided,Option.elim_none,present,Bool.false_eq_true,ite_false,Packets.check,dite_eq_left big]
          using BitCantorBudgetedTrial.exact_trial rh grh a (cutoff y) pos big b
      rw [eq]; exact hs
    · cases held with
      | none => rfl
      | some d =>
        have e : d.val ≠ 0 := by have := d.property.1; omega
        change chooseResult .nil d.val =
          BitXCode.T.pair (.tag 2) (.pair (BitXCode.num d.val) .nil)
        cases hx : d.val with
        | zero => exact (e hx).elim
        | succ => rfl

end BitTape.Private.Genus
