module

public import BitTapePackSerial
public import BitTapeChronoRate
public import BitTapeGenusWord

@[expose] public section

/-! Local payload and scalar formatting. Columns are computed in a
separate pass, so no field information is required for this pass. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open Pick.Content (Code coordinates summary coords atoms line bundle)
open BitTape.Private
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitYPrivate (rowTree pairTree)
open ScaleRun (maskRow)
open Genus (width_num)
variable {S : Type} {w : S→ℕ} {e : S→T}

theorem num_width (n : ℕ) : n.size ≤ width (num n) := by
  have h := (list_width T.bit (BitXHeap.encode n.size n)).1
  rw [BitXHeap.encode_length] at h
  exact h

theorem by_width {n : S→ℕ} (h : Fast e w (fun s=>num (n s))) (v : Small w (fun s=>width (num (n s)))) :
    Num e w n := ⟨v.mono (fun _=>num_width _),h⟩

theorem width_by {n : S→ℕ} (v : Num e w n) : Small w (fun s=>width (num (n s))) :=
  (((Small.const 4).mul v.width).add (.const 1)).mono fun _=>width_num _

namespace Archive
def header (W b : ℕ) := T.pair (num W) (num b)

def body (s : ℕ) (rs : Records) := bundle.put (s,rs.map summary)
def kept (W : ℕ) (i : ℕ) (rs : Records) := Pick.record W (some i) (body 0 rs)
def pivot (W j : ℕ) (r : (ℕ×ℕ) × Word) := Pick.record W none (body (j+1) [r])
def logEntry (W b i x : ℕ) := BitTape.ready W (i,low x b)

theorem payload {j : S→ℕ} {r : S→Records} (idx : Num e w j)
    (d : Fast e w (fun s=>Log.recordsTree (r s))) (le : Small w (fun s=>width (Log.recordsTree (r s)))) :
    Fast e w (fun s=>cells (maskRow (body (j s) (r s)))) := by
  have endWord := records_serial r (fun _=>[.last]) d le (Fast.const (cells [.last]))
  have out := nat_serial j _ idx.fast (width_by idx) endWord
  simpa only [body,bundle,Pick.Content.together,maskRow,bits,List.map_append,List.append_assoc] using out

structure Main where
  W : ℕ
  b : ℕ
  i : ℕ
  rs : Records
  fit : i<2^W

def Main.source (r : Main) := T.pair (num r.i) (Log.recordsTree r.rs)
def Main.ctx (r : Main) := header r.W r.b
def Main.out (r : Main) := kept r.W r.i r.rs
def Main.size (r : Main) := width r.source + r.W

theorem main_code : Emits Main.source Main.ctx Main.size Main.out Main.ctx := by
  let p := fun r : Main => T.pair r.source r.ctx
  have x : Fast p Main.size (fun r=>T.pair (num r.i) (Log.recordsTree r.rs)) :=
    first (q:=Main.ctx) Fast.input
  have z : Fast p Main.size (fun r=>header r.W r.b) := second (p:=Main.source) Fast.input
  have len : Small Main.size (fun r=>width (.pair (num r.i) (Log.recordsTree r.rs))) :=
    Small.scale.mono (fun _=>Nat.le_add_right _ _)
  have sw : Small Main.size Main.W := Small.scale.mono (fun _=>Nat.le_add_left _ _)
  have id := by_width (first x) (fitL len)
  have u : Num p Main.size Main.W := Num.of_small sw (first (q:=fun r=>num r.b) z)
  have head := low_fast id u sw Main.fit
  have tail := payload (.const 0) (second x) (fitR len)
  have a := append (a:=fun r : Main=>bits (low r.i r.W))
    (by simpa [bits,low] using sw) head (cons .last tail)
  apply Fast.pair _ z
  simpa only [Main.out,kept,Pick.record,Pick.header,maskRow,List.append_assoc,
    List.singleton_append] using a

structure Pivot where
  W : ℕ
  b : ℕ
  j : ℕ
  r : (ℕ×ℕ) × Word

def Pivot.source (p : Pivot) := T.pair (Log.pointTree p.r.1) (.pair (num p.j) (Log.wordTree p.r.2))
def Pivot.ctx (p : Pivot) := header p.W p.b
def Pivot.out (p : Pivot) := pivot p.W p.j p.r
def Pivot.size (p : Pivot) := width p.source

theorem pivot_code : Emits Pivot.source Pivot.ctx Pivot.size Pivot.out Pivot.ctx := by
  let e := fun p : Pivot=>T.pair p.source p.ctx
  have a : Fast e Pivot.size Pivot.source := first (q:=Pivot.ctx) Fast.input
  have z : Fast e Pivot.size Pivot.ctx := second (p:=Pivot.source) Fast.input
  have l : Small Pivot.size (fun p=>width p.source) := Small.scale
  simp only [Pivot.source] at a l
  have idx := (by_width (first (second a)) (fitL (fitR l))).add (Num.const 1)
  have recs : Fast e Pivot.size (fun p=>Log.recordsTree [p.r]) :=
    ((first a).pair (second (second a))).pair (.const .nil)
  have lim : Small Pivot.size (fun p=>width (Log.recordsTree [p.r])) :=
    (Small.scale.add (.const 3)).mono fun p=>by
      change width (.pair (.pair (Log.pointTree p.r.1) (Log.wordTree p.r.2)) .nil) ≤ _
      simp only [Pivot.size,Pivot.source,TreeIO.pair_width,TreeIO.nil_width]
      omega
  exact (cons .mark (payload idx recs lim)).pair z

structure Scalar where
  W : ℕ
  b : ℕ
  i : ℕ
  x : ℕ
  tail : T
  id_fit : i<2^W
  val_fit : x<2^b

def Scalar.source (r : Scalar) := T.pair (num r.i) (.pair r.tail (.pair (num r.x) .nil))
def Scalar.ctx (r : Scalar) := header r.W r.b
def Scalar.out (r : Scalar) := logEntry r.W r.b r.i r.x
def Scalar.size (r : Scalar) := r.W+r.b

theorem scalar_code : Emits Scalar.source Scalar.ctx Scalar.size Scalar.out Scalar.ctx := by
  let p := fun r : Scalar=>T.pair r.source r.ctx
  have x : Fast p Scalar.size Scalar.source := first (q:=Scalar.ctx) Fast.input
  have z : Fast p Scalar.size Scalar.ctx := second (p:=Scalar.source) Fast.input
  change Fast p Scalar.size (fun r=>T.pair (num r.i) (.pair r.tail (.pair (num r.x) .nil))) at x
  change Fast p Scalar.size (fun r=>T.pair (num r.W) (num r.b)) at z
  have sw : Small Scalar.size Scalar.W := Small.scale.mono (fun _=>Nat.le_add_right _ _)
  have sb : Small Scalar.size Scalar.b := Small.scale.mono (fun _=>Nat.le_add_left _ _)
  have key : Num p Scalar.size Scalar.i :=
    ⟨sw.mono (fun r=>Nat.size_le.mpr r.id_fit),first x⟩
  have val : Num p Scalar.size Scalar.x :=
    ⟨sb.mono (fun r=>Nat.size_le.mpr r.val_fit),first (second (second x))⟩
  have hi := high_fast key (Num.of_small sw (first z)) sw Scalar.id_fit
  have lo := low_fast val (Num.of_small sb (second z)) sb Scalar.val_fit
  have back := append (a:=fun r : Scalar=>bits (low r.x r.b)) (b:=fun _=>[.last])
    (by simpa [bits,low] using sb) lo (Fast.const _)
  have mid := append (a:=fun r : Scalar=>bits (high r.i r.W))
    (by simpa [bits,high,low] using sw) hi (cons .sep back)
  exact (cons .mark mid).pair z

end Archive
end BitTape.Packing
#print axioms BitTape.Packing.Archive.main_code
#print axioms BitTape.Packing.Archive.pivot_code
#print axioms BitTape.Packing.Archive.scalar_code
