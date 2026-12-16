module

public import BitTapePackSurveyRun

@[expose] public section

/-! Expand a numbered list of keys to one radix record per
nonzero coordinate, with the row ID stored in the payload. -/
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

open BitYPrivate (listTree)
open Survey (wr numbered records largest largest_le)
noncomputable section
namespace Emit

def occurrence (u i c : ℕ) := bits (low c u) ++ .mark :: .sep :: (bits (low i u) ++ [.last])
def row (u i : ℕ) (cs : List ℕ) := cs.flatMap (occurrence u i)

structure Request where
  u : ℕ
  i : ℕ
  cs : List ℕ
  fit : i<2^u
  wide : wr cs ≤ u

def Request.arg (r : Request) := numbered r.i r.cs
def Request.ctx (r : Request) := num r.u
def Request.out (r : Request) := row r.u r.i r.cs

theorem piece {S : Type} {e : S→T} {w u i c : S→ℕ} {tail : S→L}
    (hu : Num e w u) (hi : Num e w i) (hc : Num e w c) (sz : Small w u)
    (fi : ∀ s,i s<2^(u s)) (fc : ∀ s,c s<2^(u s))
    (endp : Fast e w (fun s=>cells (tail s))) :
    Fast e w (fun s=>cells (occurrence (u s) (i s) (c s) ++ tail s)) := by
  have a := low_fast hc hu sz fc
  have b := low_fast hi hu sz fi
  have y := append (a:=fun s=>bits (low (i s) (u s)))
    (by simpa [bits,low] using sz) b (cons .last endp)
  have x := append (a:=fun s=>bits (low (c s) (u s)))
    (by simpa [bits,low] using sz) a (cons .mark (cons .sep y))
  simpa only [occurrence,List.append_assoc,List.cons_append,List.nil_append] using x

theorem fast : Emits Request.arg Request.ctx Request.u Request.out Request.ctx := by
  let e := fun r : Request=>T.pair r.arg r.ctx
  have a : Fast e Request.u Request.arg := first (q:=Request.ctx) Fast.input
  have u : Num e Request.u Request.u := Num.of_small Small.scale (second (p:=Request.arg) Fast.input)
  change Fast e Request.u (fun r=>T.pair (num r.i) (listTree num r.cs)) at a
  have i : Num e Request.u Request.i :=
    ⟨Small.scale.mono (fun r=>Nat.size_le.mpr r.fit),first a⟩
  have cs := second a
  simp only [list_eq] at cs
  have len : Small Request.u (fun r=>r.cs.length) :=
    Small.scale.mono fun r=>(list_width num r.cs).1.trans r.wide
  apply Fast.pair _ u.fast
  let step := fun (r : Request) c ys=>occurrence r.u r.i c ++ ys
  have eq (r : Request) (xs : List ℕ) : xs.foldr (step r) [] = row r.u r.i xs := by
    induction xs with
    | nil => rfl
    | cons c cs ih => rw [List.foldr_cons,ih];rfl
  apply BitYList.equal (x:=fun r=>cells (r.cs.foldr (step r) [])) _
    (fun r=>congrArg cells (eq r r.cs))
  let base := fun _ : Request=> ([] : L)
  let val := fun _ : Request=>cells
  apply BitYList.fold (step:=step) (val:=val) (start:=base) len cs (.const .nil)
  let h := BitYList.ctx (f:=Request.cs) e num val step base
  have g : Fast h (fun (r : BitYList.Node Request.cs)=>r.s.u) (fun r=>e r.s) := BitYList.original
  have w (r : BitYList.Node Request.cs) : r.x.size≤ r.s.u :=
    (num_width _).trans (((list_width num r.s.cs).2 r.x (r.mem.subset List.mem_cons_self)).trans r.s.wide)
  exact piece (u.bind (fun (r : BitYList.Node Request.cs)=>r.s) g) (i.bind (fun (r : BitYList.Node Request.cs)=>r.s) g)
    (c:=fun (r : BitYList.Node Request.cs)=>r.x) ⟨Small.scale.mono w,BitYList.front⟩ Small.scale (fun (r : BitYList.Node Request.cs)=>r.s.fit)
    (fun r=>Nat.size_le.mp (w r)) (tail:=fun (r : BitYList.Node Request.cs)=>r.xs.foldr (step r.s) []) BitYList.previous

def cap (u : ℕ) := 20*(u+1)^2

theorem run_one (r : Request) :
    Step fast.code (fast.fee (cap r.u)) r.arg r.ctx r.out r.ctx := by
  have su : r.u.size ≤ r.u := Nat.size_le.mpr Nat.lt_two_pow_self
  have si := Nat.size_le.mpr r.fit
  have us := Genus.width_num r.u
  have isz := Genus.width_num r.i
  have le : 10*r.u+10≤ cap r.u := by unfold cap;nlinarith
  apply fast.step r
  · omega
  · rw [Request.arg,numbered,TreeIO.pair_width]
    have sw : width (listTree num r.cs) ≤ r.u := r.wide
    omega
  · unfold Request.ctx;omega
  · unfold Request.ctx;omega
  · have eq (xs : List ℕ) : (row r.u r.i xs).length = xs.length*(2*r.u+3) := by
      induction xs with
      | nil => simp [row]
      | cons x xs ih =>
        simp only [row,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
        rw [ih,Nat.add_mul,one_mul]
        simp [occurrence,bits,low];omega
    rw [Request.out,eq]
    have a := (list_width num r.cs).1.trans r.wide
    exact (Nat.mul_le_mul_right _ a).trans (by unfold cap;nlinarith)

end Emit
end
end BitTape.Packing
#print axioms BitTape.Packing.Emit.run_one
