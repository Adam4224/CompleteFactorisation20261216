module

public import BitFlagArchiveProfile
public import BitFlagEmitterProfile
public import BitFlagLabelWidths

@[expose] public section

/-! Astra 6.2. Source data sufficient for the local hypotheses of the
reached matrix bound. Every prime and exponent is taken from this row. -/
namespace BitFlagSourceProfile
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
set_option autoImplicit false

theorem local_room {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) (priv : Bool) (n w : ℕ)
    (one : 1≤w) (size : rs.length≤n) (words : BitFlagRowData.Words rs n w)
    (positive : ∀r∈rs,∀a∈r.2,∀pe∈a.algebraic,0<pe.1)
    (field : (slotID j).size≤w) (count : (F.probeCount j).size≤w)
    (bad : (F.bad j).natAbs.size≤w) (primes : ∀i : F.Probe j,(F.probes j i).p.size≤w)
    (coeff : (BitFlagHeight.coefficient (F.proposal j).form).size≤w) (xy : (BitFlagSignCost.maxCoord rs).size≤w) :
    BitFlagArchiveProfile.RowRoom A F j rs priv (BitFlagEmitterProfile.outputCount n (F.probeCount j)) w
      (BitFlagEmitterProfile.cap A (F.level j+2) n (F.probeCount j) w) := by
  have profile := BitFlagEmitterProfile.actual A F j rs priv n w one size words bad primes coeff xy
  refine ⟨profile.1,profile.2,BitFlagLabelWidths.actual A F j rs priv w field count ?_⟩
  intro r hr a ha
  have room := (words r hr).2.2 a ha
  exact ⟨fun pe h=>(room.2.2 pe h).1,fun pe h=>⟨positive r hr a ha pe h,(room.1.2.2.2 pe h).1⟩⟩

end BitFlagSourceProfile
set_option linter.hashCommand false in
#print axioms BitFlagSourceProfile.local_room
