module

public import LatePrivateArray
public import LateSlotFailureBudget
public import LatePrivateQuotaFromColumns

@[expose] public section

/-! Astra 6.2. A represented shared class reaches the requested number of checked
rows, or returns an earlier factor, with the six limiting counters in force. The
same public screen history indexes the returned factors and the recursive coins. -/
noncomputable section
namespace LatePrivateQuotaEpoch
open Filter Finset Real IntegerInputScales
open MainPrivateScreenReports (cutoff)
open MainRoutedSchedule (Tagged)
open MainPrivateStoppedDriver MainPrivateQuotaRun MainPrivateEpochSuccess MainPrivateStoppedClassLaw
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open LatePrivateCutoffs (raw caps)
open LateAuxiliarySchedule (base reserve)
open LateAddressedSlots (Source ArrayBook tapes)
open LatePrivateArray (physicalWeight prequotaFailure)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 6200000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096

theorem reached {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
    ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)],∀(_eq : u*v=N) {b : ℕ} (hK : cap (u*v)≤2^b)
    (S : Finset (Reduced (u*v))) (X : Source (u*v)) (pages : ℕ),
    0<pages → (pages:ℝ)≤exp ((base k+reserve k/16)*H N) →
    ¬MainPhysicalPrivateQuota.misses positive hK S (reserve k/32) → LateSlotPrices.Prices k X S →
    ∀I : Classes u v,GoodShared S I →
    1-(LatePrivateQuota.error k N+exp (-H N))≤
      ∑ book : ArrayBook k X (raw k (u*v)),physicalWeight X book*physicalEventMass hK
        (fun t=>profitable (recorded (raw k (u*v)) (caps k (u*v) pages) (tapes X book) I (endpointClasses I t)).result) := by
  filter_upwards [LatePrivateQuota.native late rh grh,LateSlotFailureBudget.affordable late,
    MainRoutedSchedule.windowBounds] with N native affordable bounds
  intro odd rough u v hu hv eq b hK S X pages pos small represented prices I good
  subst N
  let R:=raw k (u*v)
  let Book:=ArrayBook k X R
  let C:=caps k (u*v) pages
  let w:=fun book : Book=>physicalWeight X book
  let miss:=fun book : Book=>physicalEventMass hK (prequotaFailure (idx:=k) X S I book)
  let hit:=fun book : Book=>physicalEventMass hK
    (fun t=>profitable (recorded R C (tapes X book) I (endpointClasses I t)).result)
  have cutoffBound (j : Fin 5) p (h : Tagged (u*v) j p) : p≤cutoff (u*v) j :=
    MainPrivateScreenRepresented.bound_cutoff (fun i s z=>(bounds i s z).2) h
  obtain ⟨room,paid⟩:=native odd rough u v rfl b hK S pages pos small represented I good
  let err:=LatePrivateQuota.error k (u*v)
  have each (book : Book) : 1-(err+miss book)≤hit book :=
    (sub_le_sub_left (add_le_add_left paid (miss book)) 1).trans
      (LatePrivateQuota.reached hK S pages (tapes X book) I cutoffBound room)
  have total := sum_le_sum (s:=univ) (fun book _=>
    mul_le_mul_of_nonneg_left (each book) (LatePrivateArray.weight_nonneg X book))
  have norm : (∑ book : Book,w book)=1 := LatePrivateArray.weight_normalized X
  have cost : (∑ book : Book,w book*miss book)≤exp (-H (u*v)) :=
    (LatePrivateArray.original_law_debit hK X S I prices).trans affordable
  have identity : (∑ book : Book,w book*(1-(err+miss book)))=
      1-err-(∑ book : Book,w book*miss book) := by
    calc _ = ∑ book : Book,(w book*(1-err)-w book*miss book) := by
              apply sum_congr rfl
              intro b _
              ring
         _ = _ := by rw [sum_sub_distrib,←sum_mul,norm,one_mul]
  change (∑ book : Book,w book*(1-(err+miss book)))≤∑ book : Book,w book*hit book at total
  rw [identity] at total
  change 1-(err+exp (-H (u*v)))≤∑ book : Book,w book*hit book
  linarith only [cost,total]

end LatePrivateQuotaEpoch
set_option linter.hashCommand false in
#print axioms LatePrivateQuotaEpoch.reached
