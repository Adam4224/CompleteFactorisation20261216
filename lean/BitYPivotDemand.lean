module

public import BitYPivotFee

@[expose] public section

/-! Demand collection and sorting on actual retained rows. Distinct
prime requests are bounded by occurrences, without assuming independence. -/
namespace BitYPivot
open Filter Real
open BitYBackend (Rate)
open BitYSparse (Small volume wordBits mainWord mainBits)
open LateAuxiliarySchedule (base)
open BitFlagScan (parts hit length_le)
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open BitAuxiliaryNumberSchedule (mount)
open BitPublicPivotDebit (needed)
open LiteralLatePivotPhase (snapshot)
open RetainedPivotQueue (occurrences)
open BitPublicDemandClock (keyWidth structural receipt)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 21000

theorem walk_word (w : Word) (i : ℕ) :
    w.foldl (fun n a=>n+a.rational.length+1) i ≤ i+wordBits w := by
  induction w generalizing i with
  | nil => exact Nat.le_add_right _ _
  | cons a w ih =>
    have h := length_le BitFlagScan.pair a.rational
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    simp only [wordBits,BitFlagScan.walk,BitFlagScan.atom,BitFlagScan.join]
    omega

theorem walk_row (rs : Records) (i : ℕ) :
    rs.foldl (fun n r=>r.2.foldl (fun n a=>n+a.rational.length+1) (n+1)) i ≤ i+volume rs := by
  induction rs generalizing i with
  | nil => exact Nat.le_add_right _ _
  | cons r rs ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ((Nat.add_le_add_right (walk_word _ _) _).trans ?_)
    simp only [volume,wordBits,BitFlagScan.walk,BitFlagScan.record,BitFlagScan.join]
    omega

theorem walk_log {n : ℕ} (rows : NativePhysicalPrepared.Returned n) (i v : ℕ)
    (h : ∀ x∈rows,volume x.2≤v) :
    rows.foldl (fun n x=>x.2.foldl (fun n r=>r.2.foldl
      (fun n a=>n+a.rational.length+1) (n+1)) (n+1)) i ≤ i+rows.length*(v+1) := by
  induction rows generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    have cost := (walk_row x.2 (i+1)).trans (Nat.add_le_add_left (h x List.mem_cons_self) _)
    exact (ih _ (fun _ hx=>h _ (List.mem_cons_of_mem _ hx))).trans
      ((Nat.add_le_add_right cost _).trans_eq (by omega))

theorem width_bound (xs : List ℕ) (v i : ℕ) (start : i≤v) (all : ∀ x∈xs,x.size≤v) :
    xs.foldl (fun w x=>max w x.size) i≤v := by
  induction xs generalizing i with
  | nil => exact start
  | cons x xs ih =>
    exact ih _ (max_le start (all _ List.mem_cons_self)) (fun _ hx=>all _ (List.mem_cons_of_mem _ hx))

def len (N : ℕ) := BitYSparse.rowBits N.size (mainWord N)

namespace Request
variable {k N : ℕ}

noncomputable def rows (x : Request k N) := x.log.length
noncomputable def labels (x : Request k N) := occurrences (snapshot x.log)
noncomputable def requests (x : Request k N) :=
  letI := x.nz
  needed (k:=k) (N:=N) (mount k N) x.log
noncomputable def cost (x : Request k N) := receipt N.size (mount k N).base (snapshot x.log)
noncomputable def links (x : Request k N) := structural (snapshot x.log)
noncomputable def quota (x : Request k N) :=
  letI := x.nz
  (ReachedEveryProbeTable.caps x.D x.out).rows

variable (late : 15≤k)
include late

theorem captured : ∀ᶠ N : ℕ in atTop,∀ x : Request k N,
    x.rows≤x.quota ∧ ∀ t∈x.log,volume t.2≤len N := by
  filter_upwards [BitYSparse.private_price late] with N p
  intro x
  let _ := x.nz
  obtain ⟨pos,bits,shared,obs,kept,scalars,middle,h,e⟩ := x.seen
  obtain ⟨b,o⟩ := BitYSparse.captured x.D x.out x.rh x.grh x.a x.known pos bits
    (congrArg Prod.fst h) x.log e
  exact ⟨b,fun t ht=>BitYSparse.origin_price (o t ht) (p x.D x.rh x.grh x.a)⟩

theorem rows_rate : Rate (base k) (fun N (x : Request k N)=>x.rows) := by
  refine ⟨(by norm_num : (0:ℝ)≤95/100).trans (LateAuxiliarySchedule.baseRange
    (by omega : 12≤k)).1,fun η hp=>?_⟩
  filter_upwards [BitYSparse.row_quota late hp,captured late] with N h b
  intro x
  let _ := x.nz
  exact (Nat.cast_le.mpr (b x).1).trans (h _ _ x.dn x.dm x.D x.out).1

theorem request_rate : Rate (base k) (fun N (x : Request k N)=>x.requests.length) := by
  refine ((rows_rate late).right (Rate.small Small.main.row)).mono ?_
  filter_upwards [captured late] with N h
  intro x
  let _ := x.nz
  exact BitYSparse.demand_count (mount k N) x.log _ (h x).2

theorem lengths : Rate (base k) (fun N (x : Request k N)=>x.labels.length) := by
  refine ((rows_rate late).right (Rate.small Small.main.row)).mono ?_
  filter_upwards [captured late] with N h
  intro x
  exact BitYBackend.flat_bound _ x.log _ (fun t ht=>(BitYSparse.row_occurrences _).trans ((h x).2 t ht))

theorem key_rate : Rate 0 (fun N (x : Request k N)=>keyWidth (mount k N).base x.labels) := by
  refine (Rate.bits.add (Rate.small Small.main.row)).mono ?_
  filter_upwards [captured late,parameters late] with N h q
  intro x
  apply width_bound _ _ _ ((Nat.size_le_size q.2.1).trans (Nat.le_add_right _ _))
  intro p hp
  obtain ⟨t,ht,inside⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,v⟩ := List.mem_flatMap.mp inside
  obtain ⟨w,hw,e⟩ := List.mem_flatMap.mp v
  obtain ⟨pe,he,rfl⟩ := List.mem_map.mp e
  have row := hit ((h x).2 t ht) hr
  have atom := hit (parts row).2 hw
  have label := hit (parts (parts atom).2).2 he
  exact ((Nat.le_succ _).trans (parts label).1).trans (Nat.le_add_left _ _)

theorem links_rate : Rate (base k) (fun N (x : Request k N)=>x.links) := by
  have rows := rows_rate late
  refine (((Rate.c 1).widen rows.sign).add
    (rows.right ((Rate.small Small.main.row).add (Rate.c 1)))).mono ?_
  filter_upwards [captured late] with N h
  exact fun x=>walk_log x.log 1 _ (h x).2

theorem price : Rate (base k) (fun N (x : Request k N)=>x.cost) := by
  have c := Rate.c (X:=Request k)
  have s := Rate.bits (X:=Request k)
  have n := lengths late
  have w := (key_rate late).add (c 1)
  have u := ((c 4).left (s.add (c 1))).left w
  have one := (c 1).widen n.sign
  have sort := ((one.max n).right (n.size.add (c 1))).right ((((c 2).left u).add (c 2)).add (c 32))
  have cols := (sort.add ((c 4).left (n.add one))).add
    ((n.right (((c 2).left u).add (c 9))).add ((c 5).widen n.sign))
  exact cols.add ((((c 32).left (s.add (c 1))).left ((links_rate late).add one)).right w)

end Request
end BitYPivot
set_option linter.hashCommand false in
#print axioms BitYPivot.Request.price
