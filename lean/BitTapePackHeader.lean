module

public import BitTapePackBudget
public import BitTapePackSurvey
public import BitTapeTicketsCore
public import BitTapePickScalarCore

@[expose] public section

/-! Emit all numeric headers from the small tree assembled by physical
pushes after ranking. Binary dimensions stay binary when possible. -/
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

open BitYBackend (Final)
noncomputable section
namespace Header

structure Args where
  k : ℕ
  N : ℕ
  m : ℕ
  n : ℕ
  d : ℕ
  raw : ℕ
  j : ℕ
  start : ℕ
  ctx : T
  pos : 0<N

def Args.h (a : Args) := T.pair (num a.start) (.pair (num a.N) (.pair (num a.k)
  (.pair (num a.raw) (.pair (num a.j) (.pair (num a.n) (Survey.state a.ctx a.m a.d))))))
def Args.w (a : Args) := (a.m+a.n).size
def Args.key (a : Args) := (a.m+a.raw).size
def Args.rat (a : Args) := radix a.k a.N a.m
def vars (k : ℕ) := k+Scale.fee k+BitYSparse.auxScale k+(BitAuxiliaryNumberSchedule.table k).length

def Args.size (a : Args) :=
  width a.h + vars a.k + a.j + a.rat + 4*a.key + 4*a.N.size + a.w + 4

inductive Op where | width | rows | marks | archive | key | rational | base | modulus

def output (o : Op) (a : Args) : L :=
  match o with
  | .width => List.replicate a.w .mark
  | .rows => Compact.bin a.m
  | .marks => List.replicate a.j .mark
  | .archive => tape (Archive.header a.key a.N.size)
  | .key => Tickets.template a.key
  | .rational => Rational.Build.zeros a.rat
  | .base => Pick.Scalar.num a.N.size (a.start%a.N)
  | .modulus => Pick.Scalar.num a.N.size a.N

variable {S : Type} {e : S→T} {w n : S→ℕ} {t : S→T}
theorem repeat_cells (c : Cell) (v : Num e w n) (s : Small w n) :
    Fast e w (fun i=>cells (List.replicate (n i) c)) := by
  simpa only [List.append_nil] using fill c v s (a:=fun _=>[]) (.const .nil)
theorem serialize (v : Fast e w t) (h : Small w (fun s=>width (t s))) :
    Fast e w (fun s=>cells (tape (t s))) := by
  simp only [tape,Walk.cells_bits,←TreeIO.number]
  exact Survey.packed v h
theorem binary (v : Num e w n) :
    Fast e w (fun s=>cells (Compact.bin (n s))) := by
  simp only [Compact.bin,Walk.cells_bits]
  exact v.fast

def env (a : Args) := T.pair .nil a.h

theorem fast (o : Op) : Emits (fun _=>.nil) Args.h Args.size (output o) Args.h := by
  have h : Fast env Args.size Args.h := second (p:=fun _=>.nil) Fast.input
  apply Fast.pair _ h
  have sh : Small Args.size (fun a=>width a.h) :=
    Small.scale.mono (fun a=>by unfold Args.size;omega)
  change Fast env Args.size (fun a=>cells (output o a))
  change Fast env Args.size (fun a=>a.h) at h
  simp only [Args.h,Survey.state] at sh h
  have start : Num env Args.size Args.start := by_width (first h) (fitL sh)
  have h1 := second h
  have sh1 := fitR sh
  have N : Num env Args.size Args.N := by_width (first h1) (fitL sh1)
  have h2 := second h1
  have sh2 := fitR sh1
  have k : Num env Args.size Args.k := by_width (first h2) (fitL sh2)
  have h3 := second h2
  have sh3 := fitR sh2
  have raw : Num env Args.size Args.raw := by_width (first h3) (fitL sh3)
  have h4 := second h3
  have sh4 := fitR sh3
  have j : Num env Args.size Args.j := by_width (first h4) (fitL sh4)
  have h5 := second h4
  have sh5 := fitR sh4
  have n : Num env Args.size Args.n := by_width (first h5) (fitL sh5)
  have h6 := second h5
  have sh6 := fitR sh5
  have m : Num env Args.size Args.m := by_width (first h6) (fitL sh6)
  have q : Num env Args.size Args.w := (m.add n).size
  have key : Num env Args.size Args.key := (m.add raw).size
  have sc : Small Args.size (fun a=>vars a.k) :=
    Small.scale.mono (fun a=>by unfold Args.size;omega)
  cases o with
  | width => exact repeat_cells .mark q (Small.scale.mono fun a=>by unfold Args.size;omega)
  | rows => exact binary m
  | marks => exact repeat_cells .mark j (Small.scale.mono fun a=>by unfold Args.size;omega)
  | archive =>
    exact serialize (t:=fun a:Args=>T.pair (num a.key) (num a.N.size)) (key.fast.pair N.size.fast)
      (by simp only [TreeIO.pair_width]; exact ((width_by key).add (width_by N.size)).add (.const 1))
  | key =>
    simp only [output,Tickets.template,bits,List.map_replicate]
    exact repeat_cells (.bit false) key (Small.scale.mono fun a=>by unfold Args.size;omega)
  | rational =>
    have r : Num env Args.size Args.rat := compute k (sc.mono fun a=>by unfold vars;omega)
      N m (sc.mono fun a=>by unfold vars;omega) (sc.mono fun a=>by unfold vars;omega)
      (sc.mono fun a=>by unfold vars;omega)
    exact repeat_cells (.bit false) r (Small.scale.mono fun a=>by unfold Args.size;omega)
  | base => exact low_fast (remainder start N) N.size N.width (fun a=>(Nat.mod_lt a.start a.pos).trans (Nat.lt_size_self _))
  | modulus => exact low_fast N N.size N.width (fun _=>Nat.lt_size_self _)

theorem lengths (o : Op) (a : Args) : (output o a).length ≤ a.size := by
  have m : a.m.size≤width a.h := by
    have := num_width a.m
    simp only [Args.h,Survey.state,TreeIO.pair_width]
    omega
  have k := Genus.width_num a.key
  have nk := Genus.width_num a.N.size
  have d : a.key.size ≤ a.key := Nat.size_le.mpr Nat.lt_two_pow_self
  have e : a.N.size.size ≤ a.N.size := Nat.size_le.mpr Nat.lt_two_pow_self
  cases o <;> simp only [output,Compact.bin_len,List.length_replicate,Tickets.template,bits,
    Pick.Scalar.num,low,List.length_map,digits_length,TreeIO.tape_len,Archive.header,
    TreeIO.pair_width,Rational.Build.zeros,Args.size] <;> omega

theorem step (o : Op) (a : Args) {M : ℕ} (h : a.size≤M) :
    Step (fast o).code ((fast o).fee M) .nil a.h (output o a) a.h := by
  have s : width a.h≤ a.size := by unfold Args.size;omega
  exact (fast o).step a h ((show width .nil≤ a.size by rw [TreeIO.nil_width];unfold Args.size;omega).trans h)
    (s.trans h) (s.trans h) ((lengths o a).trans h)

end Header
end
end BitTape.Packing
#print axioms BitTape.Packing.Header.step
