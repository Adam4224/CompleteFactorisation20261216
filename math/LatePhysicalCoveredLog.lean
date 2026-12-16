module

public import LatePrivateRowTrace
public import LatePrivatePhysicalWord
public import LateAuxiliaryPivotQueue

@[expose] public section

/-! Astra 6.2. Every rational occurrence in a physically retained
limiting main row comes from that row's checked factor report. -/
noncomputable section
namespace LatePhysicalCoveredLog
open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open MainPrivateGenusLimit (Rough)
open NativeLateMainJointLaw (Tape law accepted)
open OriginalFieldLaw FiniteExpectation
open LatePrivateRowTrace (engine)
open LateAddressedSlots (ArrayBook tapes)
open MainPrivateStoppedDriver (recorded)
open MainPrivateScreenScan (Caps)
open KalaiCompositeRow (Classes)
open scoped Topology Classical
set_option maxHeartbeats 8300000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096

theorem actual {k : ℕ} (indexed : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(u v : ℕ) [Fact (2<u)] [Fact (2<v)],u*v=N →
    ∀[NeZero N],Rough N → ∀(n : ℕ) {G : Polynomial (ZMod 2)},
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)) (z : Tape),
    z∈(law k N (M N) (n+2) large env).support → accepted (N:=N) base.form z →
    ∀ (fieldBad : ℤ) (raw : ℕ) (caps : Caps) (I : Classes u v) (ends : Fin raw→Classes u v),
    let X:=engine k (u*v) n z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2 fieldBad
    ∀ (book : ArrayBook k X raw),
      LateAuxiliaryPivotQueue.covered N (recorded raw caps (tapes X book) I ends) := by
  filter_upwards [LatePrivatePhysicalWord.actual indexed] with N verify
  intro u v lu lv h
  subst N
  intro inst rough n G base large env z hz ac fieldBad raw caps I ends X book
  rintro ⟨i,ws⟩ row w inWords a inWord pe inRat
  obtain ⟨st,ready,coins,ret⟩:=LatePrivateRowTrace.retained X book caps I ends i ws row
  change LatePrivatePhysicalSearch.physicalRun k (u*v) n z.1.1 z.1.2
    (base.form z.1.1 z.1.2) z.2 fieldBad st.factors coins=.row ws at ret
  rw [LatePrivatePhysicalSearch.runMatches] at ret
  have good := verify rough n base large env z hz ac _ st ready fieldBad coins ws ret
  exact ((good.2.2.2 w inWords a inWord).2 pe inRat)

end LatePhysicalCoveredLog
set_option linter.hashCommand false in
#print axioms LatePhysicalCoveredLog.actual
