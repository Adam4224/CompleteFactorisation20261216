module

public import BitYSparseCoreRate
public import BitYPacketRate
public import BitYBackendRecords

@[expose] public section

/-! Execution cost of the five-argument solve instruction on actual
mounted matrices. No distribution, length or success predicate is
required on the packet bits. -/
namespace BitYBackend.Call
open Filter BitYSparse BitYSparseCore BitXCode BitYCost BitYSparseCode
open LateAuxiliarySchedule (base)
open BitPublicSparseReserve (markWidthWith)
open BitFlagEmitterProfile (outputCount)
open BitSparsePaidMounted (solve)
open BitYPacket (cost solveCode RAnswer solve_counted)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000
noncomputable section
variable {k N : ℕ}

def chart (x : Call k N) :=
  (BitFlagMountedCall.build 0 x.F x.archive.privateRows x.archive.pivotRows).1

def mark (x : Call k N) :=
  letI := x.nz
  markWidthWith k N x.n x.m x.a

def entries (x : Call k N) :=
  (BitSparseResidentLayout.archiveFlags x.F x.archive.privateRows x.archive.pivotRows).flatten.length

def price (x : Call k N) := cost coreCost x.rows x.chart.1 x.chart.2.visits x.mark + 46

theorem packet (x : Call k N) {t : T} (h : RMount x.rows x.chart.1 x.chart.2 t)
    {bits : List Bool} {A B D E F ρ : T} {a b d e g : ℕ}
    (ha : Within A ρ (num x.rows) a) (hb : Within B ρ (num x.chart.1) b) (hd : Within D ρ t d)
    (he : Within E ρ (num x.mark) e) (hg : Within F ρ (.bits bits) g) :
    ∃ u, Within (.app (.app (.app (.app (.app (solveCode coreBody) A) B) D) E) F) ρ
      (paid u (solve x.chart.2 x.mark bits).work) (a+b+d+e+g+x.price) ∧
      RAnswer (solve x.chart.2 x.mark bits).value u := by
  unfold price
  rw [←Nat.add_assoc]
  exact solve_counted core_counted h ha hb hd he hg

variable (late : 15≤k)
include late

theorem peak : ∀ᶠ N : ℕ in atTop,∀ x : Call k N,
    (BitFlagScan.scan x.F x.archive.privateRows x.archive.pivotRows).1 ≤
      peakBound N.size (width k N) := by
  filter_upwards [private_price late,auxiliary_price late,field_price late] with N priv aux fields
  intro x
  let _ := x.nz
  refine (profile x.D x.out x.rh x.grh x.a x.known x.form x.log x.ws x.tail x.entered
    (width k N) ?_ ?_ (fields _ _ x.dn x.dm x.D x.out)).2
  · intro p prime le u v word hit
    exact (priv _ _ _ _ p prime le u v word hit).trans (Nat.le_add_right _ _)
  · intro p pos i u v word hit
    exact (aux _ _ _ _ _ p pos i u v word hit).trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)

theorem entries_rate : Rate (base k) (fun N (x : Call k N)=>x.entries) := by
  have h := (width_small k).peak
  have cube := h.mul (h.mul h)
  have outputs := ((((h.mul (h.mul (h.add (Small.const 2)))).add cube).add h).add cube).add
    (Small.const 3)
  refine ((rows_rate late).right (Rate.small outputs)).mono ?_
  filter_upwards [peak late] with N peak
  intro x
  exact flags_count _ _ _ _ (peak x)

theorem columns_rate : Rate (base k) (fun N (x : Call k N)=>x.chart.1) :=
  (entries_rate late).mono (Eventually.of_forall fun _ x=>(archive_traffic x.F _ _).1)

theorem visits_rate : Rate (base k) (fun N (x : Call k N)=>x.chart.2.visits) :=
  ((Rate.c 2).left (entries_rate late)).mono
    (Eventually.of_forall fun _ x=>(archive_traffic x.F _ _).2)

theorem mark_rate : Rate 0 (fun N (x : Call k N)=>x.mark) := by
  refine (Rate.bits.add (Rate.c 3)).mono ?_
  filter_upwards [row_quota late zero_lt_one] with N quota
  intro x
  let _ := x.nz
  exact (quota _ _ x.dn x.dm x.D x.out).2 x.a x.known

theorem price_rate : Rate (2*base k) (fun N (x : Call k N)=>x.price) := by
  have m := rows_rate late
  have c := columns_rate late
  have s := visits_rate late
  have j := (mark_rate late).widen m.sign
  have u := BitYPacket.solve_rate m c j (core_budget m c s (width_rate m))
    (BitYSparseCore.rate m c s)
  exact u.add ((Rate.c 46).widen u.sign)

end
end BitYBackend.Call
set_option linter.hashCommand false in
#print axioms BitYBackend.Call.packet
set_option linter.hashCommand false in
#print axioms BitYBackend.Call.price_rate
