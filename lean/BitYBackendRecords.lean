module

public import BitYBackendDegree

@[expose] public section

/-! Per-row volume and multiplicities follow from the entered capture
and pivot reply. Selection cannot increase the number of rows. -/
namespace BitYBackend
open Filter Real IntegerInputScales
open NativePhysicalPrepared (Returned)
open LateAuxiliarySchedule (base)
open PrivateWordProduct (Records)
open BitYSparse
open ReachedEveryProbeTable (caps)
open BitPublicSparseReserve (pack)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

def width (k N : ℕ) := mainWord N + auxWord k N
def bound (k N : ℕ) := width k N + rowBits N.size (width k N)+5

theorem width_small (k : ℕ) : Small (width k) := Small.main.add (Small.aux k)
theorem bound_small (k : ℕ) : Small (bound k) :=
  ((width_small k).add (width_small k).row).add (Small.const 5)

def Valid (N w : ℕ) (rs : Records) : Prop := volume rs ≤ w ∧ ∀ t∈rs,t.1.2≤N.size+1

theorem cast_valid {N u v w : ℕ} (eq : u=v) (log : Returned u)
    (h : ∀ x∈log,Valid N w x.2) :
    let rows := cast (congrArg Returned eq) log
    rows.length=log.length ∧ ∀ x∈rows,Valid N w x.2 := by
  subst v
  exact ⟨rfl,h⟩

namespace Call
variable {k : ℕ} (late : 15≤k)

noncomputable def quota {N : ℕ} (x : Call k N) : ℕ :=
  letI := x.nz
  (caps x.D x.out).rows

include late

theorem reached : ∀ᶠ N : ℕ in atTop,∀ x : Call k N,
    x.rows≤x.quota*(1+rowBits N.size (width k N)) ∧
    ∀ i : x.archive.Row, Valid N (bound k N) (x.archive.record i) := by
  filter_upwards [private_price late,auxiliary_price late] with N priv aux
  intro x
  let _ := x.nz
  let w := width k N
  let v := rowBits N.size w
  obtain ⟨pos,bits,shared,obs,kept,scalars,middle,hit,read,reply⟩ := x.entered
  obtain ⟨num,origin⟩ := captured x.D x.out x.rh x.grh x.a x.known pos bits
    (congrArg Prod.fst hit) x.log read
  have ok : PrivateBound x.D x.rh x.grh x.a w := fun p hp le a b word h=>
    (priv _ _ _ _ p hp le a b word h).trans (Nat.le_add_right _ _)
  have vol (t) (ht : t∈x.log) : volume t.2≤v := origin_price (origin t ht) ok
  have valid (t) (ht : t∈x.log) : Valid N (bound k N) t.2 := by
    refine ⟨(vol t ht).trans ((Nat.le_add_left v w).trans (Nat.le_add_right _ _)),?_⟩
    intro r hr
    have o := origin t ht
    have room : FactorRoom N.size (t.2.map Prod.fst) :=
      ⟨o.1,o.2.1.trans_lt (Nat.lt_size_self N)⟩
    exact (room.label (pe:=r.1) (List.mem_map.mpr ⟨r,hr,rfl⟩)).2.1.trans (Nat.le_succ _)
  have casted : x.archive.privateRows.length=x.log.length ∧
      ∀ t∈x.archive.privateRows,Valid N (bound k N) t.2 :=
    cast_valid (BitPrivateInitializedSlot.raw_eq pos k).symm x.log valid
  obtain ⟨pvt,each⟩ := pivot_log x.D x.rh x.grh x.a x.form x.log middle x.tail x.ws reply v vol
  constructor
  · change x.archive.privateRows.length+(pack x.D x.ws).length ≤ _*(1+v)
    rw [casted.1,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add num (pvt.trans (Nat.mul_le_mul_right v num))
  · rintro (i|i)
    · exact casted.2 _ (List.get_mem _ i)
    · let z := (pack x.D x.ws).get i
      obtain ⟨one,pp,label,j,a,b,source⟩ := each z (List.get_mem _ _)
      have ha : wordBits z.2.2 ≤ w+z.1.1.size :=
        (aux x.D x.rh x.grh x.a x.form _ pp j a b _ source).trans
          (Nat.add_le_add_right (Nat.le_add_left _ _) _)
      change Valid N (w+v+5) [(z.1,z.2.2)]
      rw [show z.1=(z.1.1,1) by exact Prod.ext rfl one]
      refine ⟨pivot_price.trans (Nat.add_le_add_right (ha.trans (Nat.add_le_add_left label _)) _),?_⟩
      simp

theorem quota_rate : Rate (base k) (fun N (x : Call k N)=>x.quota) := by
  refine ⟨(by norm_num : (0:ℝ)≤95/100).trans (LateAuxiliarySchedule.baseRange
    (by omega : 12≤k)).1,fun η hp=>?_⟩
  filter_upwards [row_quota late hp] with N h
  intro x
  let _ := x.nz
  exact (h _ _ x.dn x.dm x.D x.out).1

theorem rows_rate : Rate (base k) (fun N (x : Call k N)=>x.rows) :=
  ((quota_rate late).right ((Rate.c 1).add (Rate.small (width_small k).row))).mono
    ((reached late).mono fun _ h x=>(h x).1)

theorem ids_rate : Rate (base k) (fun N (x : Call k N)=>x.ids.length) :=
  (rows_rate late).mono (Eventually.of_forall fun _ x=>x.picked)

end Call
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Call.ids_rate
