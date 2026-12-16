module

public import BitTapePrivateEntrySpec
public import BitYFieldSize

@[expose] public section

/-! Reconstruction interface for the local source. Only the short
packet survives a return. The table and field are reconstructed on demand. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num integer residue)
open BitTape.Probe.Cache (packet Prepared Load)
open TreeIO (state width)
open BitYCost (Call Within)
open BitYBackend (Rate)
open BitYSetup.Field.Guard (Input input)
open BitPrivateNumberSchedule (top schedule)
open BitYNumber (topTree schedTree)
open Source (outTree)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open Filter
set_option maxRecDepth 35000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 90000
variable {k N M : ℕ}

structure Setting (k N : ℕ) where
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  s : Input
  bad : ℤ
  key : T

namespace Setting
variable (a : Setting k N)
def data := T.pair (num N) (.pair (num a.s.Q) (.pair (num a.s.r) (.pair (num a.s.n)
  (.pair (integer a.bad) (.pair (BitYSetup.Field.Guard.input a.s) (.pair (topTree k N) (schedTree k N)))))))
def source := BitYSource.single a.rh a.grh N a.s.Q a.s.r (top k N) (schedule k N)
  a.s.f a.s.xs a.bad
structure Visible (D : T) (M : ℕ) : Prop where
  get : Call D a.key a.data M
  small : width a.key ≤ M
  fits : BitYSource.Forms.Fits N a.bad a.s M
  geo : BitYSource.Allowance.Geometry k N a.s.Q a.s.r
  size : BitYNumber.price k N ≤ M
end Setting

def GeometrySpec (D : T) (k : ℕ) : Prop :=
  ∃ W : ℕ→ℕ, Rate (X:=fun _=>Unit) 0 (fun N _=>W N) ∧
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
    16≤FifthIncomingNormalization.M N → ∀ [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool),
      u.length ≤ BitTape.Opening.limit k N → Prepared l x u →
      ∃ a : Setting k N, a.key=packet l x u ∧
        a.source=BitYSparse.privateTrial l.D l.rh l.grh l.table ∧ a.Visible D (W N)

end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.GeometrySpec
