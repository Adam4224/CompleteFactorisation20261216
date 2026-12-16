module

public import BitYFlagVisits

@[expose] public section

/-! The backend rate is pulled back along actual sparse calls. On the
complement no backend call is needed; the payment is at most 41. -/
namespace BitYFlagPublic
open Filter IntegerInputScales Real
open LateAuxiliarySchedule (base charge)
open BitYBackend (Rate Cost)
open BitYPublic
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000
noncomputable section
variable {X : ℕ→Type} {k N : ℕ} {j : Cost X}

theorem visit_price (late : 15≤k) (g : ∀ N,X N→BitYBackend.Call k N) (h : Rate 0 j) :
    Rate (2*base k) (fun N x=>Visit.rowPrice (g N x) (j N x)) := by
  let b := fun N (r : BitYBackend.Call k N)=>
    (BitFlagScan.scan r.F r.archive.privateRows r.archive.pivotRows).1
  have s : Rate 0 (fun N x=>b N (g N x)) :=
    (((Rate.small (X:=BitYBackend.Call k) (BitYBackend.width_small k).peak).mono
      (g:=b) (BitYBackend.Call.peak late)).pull g)
  have m := (BitYBackend.Call.rows_rate late).pull g
  have c := (BitYBackend.Call.columns_rate late).pull g
  have t := (BitYBackend.Call.entries_rate late).pull g
  have p := (BitYBackend.Call.price_rate late).pull g
  have chart := BitYSparseMount.chart_rate m c t ((Rate.c 16).left s)
  have bill := (chart.add p).add ((Rate.c 48).widen p.sign)
  have table := BitYFlag.table_rate h s m
  have cost := ((table.double.add bill).add ((Rate.c 200).widen p.sign)).add
    ((Rate.c 100).widen p.sign)
  exact ((Rate.c 1).widen p.sign).add cost

theorem extra_rate (late : 15≤k) (v : ∀ N,X N→Visit k N) (h : Rate 0 j) :
    Rate (2*base k) (fun N x=>(v N x).payment (j N x)) := by
  let Y := fun N=>{x : X N // (v N x).sparse}
  let g := fun N (y : Y N)=>(v N y.val).backend y.property
  have r := visit_price late g (h.pull fun _ y=>y.val)
  have e := (Rate.c (X:=X) 41).widen r.sign
  refine ⟨r.sign,fun η p=>?_⟩
  filter_upwards [r.bound η p,e.bound η p] with N run skip
  intro x
  by_cases q : (v N x).sparse
  · rw [Visit.matched _ q]
    exact run ⟨x,q⟩
  · exact (Nat.cast_le.mpr (Visit.early _ q _)).trans (skip x)

end
end BitYFlagPublic
set_option linter.hashCommand false in
#print axioms BitYFlagPublic.extra_rate
