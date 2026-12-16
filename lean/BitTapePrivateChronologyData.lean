module

public import BitTapePrivateFactorData
public import BitTapePrivateCaptureData
public import BitTapePrivateLogBounds
public import BitYLastKept

@[expose] public section

/-! The local record envelope charges the endpoint, scalar and each
private single-prime reply once. The log tapes never enter this width. -/
noncomputable section
namespace BitTape.Private.Chronology
open BitXCode (T num)
open TreeIO (width)
open BitYPrivate (rowTree)
open BitPrivateInitializedSlot (raw)
open PrivateWordProduct (Records)
open KalaiClassLaw (Reduced)
open BitYBackend (Cost Rate)
open LateAuxiliarySchedule (base)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 700000

variable {k N W b : ℕ} {P : Draw.Block Pair.Port} {ctx : T} {src : BitDirectPrivateSlots.Trial N}

def bound (k N W : ℕ) := 4*(raw k N).size+12*N.size+FactorScan.bound N W+40
def gain (k N W : ℕ) := 3*(bound k N W+1)
def total (k N W : ℕ) := raw k N * gain k N W

theorem bound_rate {X : ℕ→Type} {w : Cost X} (late : 15≤k) (h : Rate 0 w) :
    Rate 0 (fun N x=>bound k N (w N x)) := by
  have r := BitYLast.raw_rate (X:=X) late
  exact ((((Rate.c 4).left r.size).add ((Rate.c 12).left Rate.bits)).add (FactorScan.bound_rate h)).add (.c 40)

theorem gain_rate {X : ℕ→Type} {w : Cost X} (late : 15≤k) (h : Rate 0 w) :
    Rate 0 (fun N x=>gain k N (w N x)) := (Rate.c 3).left ((bound_rate late h).add (.c 1))

theorem total_rate {X : ℕ→Type} {w : Cost X} (late : 15≤k) (h : Rate 0 w) :
    Rate (2*base k) (fun N x=>total k N (w N x)) :=
  (BitYLast.raw_rate late).right (gain_rate late h)

theorem record_cost {rs : Records} (entry : Entry.Served P ctx N W src)
    (orig : BitYSparse.Origin src rs) : width (Log.recordsTree rs) ≤ FactorScan.bound N W := by
  have fs := FactorScan.first orig.1 orig.2.1 W
  have n : rs.length ≤ N.size := by simpa using fs.size
  have each : ∀ r∈rs,width (Log.recordTree r)+1 ≤ FactorScan.item N W := by
    intro r hr
    obtain ⟨prime,hp,he⟩ := fs.valid r.1 (List.mem_map.mpr ⟨r,hr,rfl⟩)
    obtain ⟨x,y,hit⟩ := orig.2.2 r hr
    obtain ⟨_,_,h,_⟩ := entry _ prime hp hit
    have cost := FactorScan.cost_point hp he
    change width (.pair (Log.pointTree r.1) (Log.wordTree r.2))+1 ≤ _
    simp only [TreeIO.pair_width,Source.outTree,FactorScan.item] at h ⊢
    omega
  suffices width (Log.recordsTree rs) ≤ rs.length*FactorScan.item N W+1 by
    have z := Nat.mul_le_mul_right (FactorScan.item N W) n
    unfold FactorScan.bound
    omega
  clear orig fs n
  induction rs with
  | nil => simp [Log.recordsTree,BitYPrivate.listTree,TreeIO.nil_width]
  | cons r rs ih =>
    have x := each r List.mem_cons_self
    have y := ih (fun p hp=>each p (List.mem_cons_of_mem r hp))
    change width (.pair (Log.recordTree r) (Log.recordsTree rs)) ≤ _
    rw [TreeIO.pair_width,List.length_cons,Nat.succ_mul]
    omega

theorem kept {rs : Records} (entry : Entry.Served P ctx N W src)
    (index : b<raw k N) (orig : BitYSparse.Origin src rs) :
    width (.pair (num b) (Log.recordsTree rs)) ≤ bound k N W := by
  have t := record_cost entry orig
  have i := Nat.size_le_size index.le
  have z := Genus.width_num b
  rw [TreeIO.pair_width]
  unfold bound
  omega

theorem scalar {row : PrivateChronological.Row N} (pos : 0<N) (index : b<raw k N)
    (endpt : ∃ J : Reduced N, row.endpoint=.ofAccepted J) :
    width (.pair (num b) (rowTree row)) ≤ bound k N W := by
  obtain ⟨J,eq⟩ := endpt
  have a := Class.class_width J
  have t := Log.scalar_width (r:=row) (i:=b) pos (by rw [eq]; exact a.1) (by rw [eq]; exact a.2)
  have i := Nat.size_le_size index.le
  unfold bound
  omega

theorem obs {v : ℕ} (index : b<raw k N) (size : v.size≤N.size+3) :
    width (.pair (num b) (num v)) ≤ bound k N W := by
  have i := Nat.size_le_size index.le
  have x := Genus.width_num b
  have y := Genus.width_num v
  rw [TreeIO.pair_width]
  unfold bound
  omega

theorem cells {A : Type} {Z n : ℕ} {xs : List (ℕ×A)} (f : A→T) (count : xs.length≤n)
    (cost : ∀ x∈xs, width (.pair (num x.1) (f x.2))≤Z) :
    (Log.encode f xs).length ≤ n*(Z+1) := by
  apply le_trans _ (Nat.mul_le_mul_right (Z+1) count)
  clear count
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := cost x List.mem_cons_self
    have u := ih (fun r hr=>cost r (List.mem_cons_of_mem x hr))
    rw [TreeIO.pair_width] at t
    rw [Log.encode_cons,List.length_append,Log.item_length,List.length_cons,Nat.succ_mul]
    omega

theorem bump {row : PrivateChronological.Row N} {keep : Option Records}
    (entry : Entry.Served P ctx N W src) (pos : 0<N) (index : b<raw k N)
    (endpt : ∃ J : Reduced N, row.endpoint=.ofAccepted J)
    (orig : ∀ rs, keep=some rs → BitYSparse.Origin src rs) :
    (Capture.bump b row keep).cells ≤ gain k N W := by
  have t := scalar (W:=W) pos index endpt
  obtain ⟨J,eq⟩ := endpt
  have h := obs (W:=W) (v:=row.endpoint.a) index (by rw [eq]; exact (Class.class_width J).1)
  rw [TreeIO.pair_width] at t h
  cases keep with
  | none =>
    simp only [Capture.bump,Capture.pack,Capture.Books.cells,List.length_reverse,Option.map_none,
      Option.toList_none,Log.obs,Log.kept,Log.scalars,Log.encode_cons,Log.encode_nil,
      List.length_append,List.length_nil,Log.item_length,gain]
    omega
  | some rs =>
    have u := kept entry index (orig rs rfl)
    rw [TreeIO.pair_width] at u
    simp only [Capture.bump,Capture.pack,Capture.Books.cells,List.length_reverse,Option.map_some,
      Option.toList_some,Log.obs,Log.kept,Log.scalars,Log.encode_cons,Log.encode_nil,
      List.length_append,List.length_nil,Log.item_length,gain]
    omega

structure Fits (raw Z L : ℕ) (obs : List (ℕ×ℕ)) (kept : List (ℕ×Records))
    (scalars : List (ℕ×PrivateChronological.Row N)) : Prop where
  obs_count : obs.length≤raw
  kept_count : kept.length≤raw
  scalar_count : scalars.length≤raw
  cells : (Log.obs obs).length+(Log.kept kept).length+(Log.scalars scalars).length≤L
  kept_width : ∀ r∈kept,width (.pair (num r.1) (Log.recordsTree r.2))≤Z
  scalar_width : ∀ r∈scalars,width (.pair (num r.1) (rowTree r.2))≤Z

end BitTape.Private.Chronology
#print axioms BitTape.Private.Chronology.bump
#print axioms BitTape.Private.Chronology.total_rate
