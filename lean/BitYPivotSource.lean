module

public import BitYPivotSchedule

@[expose] public section

/-! A single mounted auxiliary tree has rate at most charge. The
candidate factor, and thus every fixed-depth fan-out, is small. -/
namespace BitYPivot
open Filter Real IntegerInputScales
open BitYBackend (Rate Cost)
open BitAuxiliaryNumberSchedule (mount Frame)
open BitAuxiliaryQuotation (quote fan fan_poly source_grow)
open LateAuxiliarySchedule (charge)
open BitAuxiliaryPaidMounted (sourceAllowance)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000

variable {k : ℕ} {X : ℕ→Type} {fee : Cost X} (late : 15≤k)

abbrev Frames (k : ℕ) (X : ℕ→Type) := fun N=>X N × Level k N

include late in
theorem quote_rate (h : Rate 0 fee) :
    Rate 0 (fun N (x : Frames k X N)=>quote (fee N x.1) N (mount k N) x.2.val) := by
  have c := Rate.c (X:=Frames k X)
  have s := Rate.bits (X:=Frames k X)
  have F := h.pull (fun _ (x : Frames k X _)=>x.1)
  have base := Rate.small (X:=Frames k X) (base_report late)
  have child := (child_report late).pull (fun _ (x : Frames k X _)=>x.2)
  have m : Rate 0 (fun N (_ : Frames k X N)=>(mount k N).height.size) :=
    s.mono ((parameters late).mono fun _ t _=>Nat.size_le_size t.1)
  have q : Rate 0 (fun N (x : Frames k X N)=>x.2.val.parent.size) :=
    (Rate.small (aux_small k)).mono ((parameters late).mono fun _ t x=>(t.2.2 x.2).2.2)
  have v : Rate 0 (fun N (x : Frames k X N)=>x.2.val.width.size) :=
    s.mono ((parameters late).mono fun _ t x=>Nat.size_le_size (t.2.2 x.2).1)
  have prod : Rate 0 (fun N (x : Frames k X N)=>((mount k N).height*x.2.val.parent).size) :=
    (m.add q).mono (Eventually.of_forall fun _ _=>BitYSparse.mul_size _ _)
  have pref : Rate 0 (fun N (x : Frames k X N)=>(PhysicalStripPrefix.length x.2.val.width).size) := by
    refine v.mono (Eventually.of_forall fun _ _=>Nat.size_le_size ?_)
    unfold PhysicalStripPrefix.length
    omega
  have width := q.max (m.max (v.max (m.max (m.max q))))
  have unit := (c 64).left (((c 16).left (width.add (c 1))).pow 2)
  have count := (unit.left (((c 8).left prod).add (c 11))).add (c 1)
  have digit := ((width.add (c 1)).pow 2).left ((c 2).left v)
  have rank := unit.left (((pref.add (c 2)).left (((c 8).left prod).add (c 13))).add (c 2))
  have reports := (((c 3).left F).add (F.add base)).add (F.add child)
  exact ((count.add digit).add rank).add reports

def high (xs : List ℕ) := xs.foldr max 0

theorem high_le (xs : List ℕ) (w : ℕ) (h : ∀ x∈xs,x≤w) : high xs≤w := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact max_le (h x List.mem_cons_self) (ih fun _ hx=>h _ (List.mem_cons_of_mem _ hx))

theorem le_high (xs : List ℕ) (z : ℕ) (h : z∈xs) : z≤high xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|t
    · exact le_max_left _ _
    · exact (ih t).trans (le_max_right _ _)

def top (k N fee : ℕ) := high ((levels k N).map (quote fee N (mount k N)))

include late in
theorem top_rate (h : Rate 0 fee) : Rate 0 (fun N (x : X N)=>top k N (fee N x)) := by
  refine ⟨le_rfl,fun η pos=>?_⟩
  filter_upwards [(quote_rate late h).bound η pos] with N bound
  intro x
  apply Nat.le_floor_iff (exp_pos _).le |>.mp
  apply high_le
  intro v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact Nat.le_floor (bound (x,⟨r,hr⟩))

theorem fan_rate (X : ℕ→Type) : Rate 0 (fun N (_ : X N)=>fan N) := by
  have c := Rate.c (X:=X)
  have s := Rate.bits (X:=X)
  exact (((c 128).left (((c 2).left s).add (c 7))).left (s.add (c 1))).mono
    (Eventually.of_forall fun N _=>fan_poly N)

include late in
theorem source_rate (h : Rate 0 fee) :
    Rate (charge k) (fun N (x : X N)=>
      sourceAllowance (fee N x) N (mount k N) (quote (fee N x) N (mount k N))) := by
  have c := Rate.c (X:=X)
  have s := Rate.bits (X:=X)
  have repeats : Rate 0 (fun N (_ : X N)=>FifthPrintedRawQuota.repeats N) :=
    (((c 2).left s).add (c 7)).mono (Eventually.of_forall fun _ _=>AuxiliaryPrintedWork.repeatsUpper _)
  have inv := inverse_rate late X
  have raw := ((c 4096).left (((c 128).left repeats).add repeats)).left inv
  have fanout := fan_rate X
  have candidate := fanout.mono (g:=fun N _=>RoutedSourceTransaction.candidateCap N)
    (Eventually.of_forall fun _ _=>Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have times := (h.widen inv.sign).add (raw.right ((top_rate late h).add h))
  have kid := candidate.left ((s.add (c 1)).left h)
  have unit := (h.widen inv.sign).add (times.add (kid.widen inv.sign))
  have gain := ((c 2).add fanout).pow (BitAuxiliaryNumberSchedule.table k).length
  refine (unit.right gain).mono (Eventually.of_forall ?_)
  intro N x
  have up := source_grow (fee N x) N (mount k N) (quote (fee N x) N (mount k N))
    (top k N (fee N x)) (fun R hr=>le_high _ _ (List.mem_map.mpr ⟨R,hr,rfl⟩))
  rw [BitYSparse.aux_length] at up
  exact up

end BitYPivot
set_option linter.hashCommand false in
#print axioms BitYPivot.source_rate
