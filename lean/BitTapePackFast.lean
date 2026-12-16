module

public import BitTapePackWalk
public import BitTapeModUpdate
public import BitTapePrePad
public import BitYList
public import BitYFeasibleLoop

@[expose] public section

/-! Uniform compilation of local cell-output functions. A local
computation has no access to the rest of the chronological stream. -/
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

variable {S : Type} {e x h z : S → T} {w n d : S → ℕ} {a b : S → L}

theorem append (sa : Small w (fun s => (a s).length))
    (ha : Fast e w (fun s => cells (a s))) (hb : Fast e w (fun s => cells (b s))) :
    Fast e w (fun s => cells (a s++b s)) := by
  have eq (u : L) : cells u = BitYList.tree glyph u := by
    induction u with
    | nil => rfl
    | cons c cs ih => rw [cells,ih];rfl
  have fold (l t : L) : l.foldr List.cons t = l++t := by
    induction l <;> simp_all only [List.foldr_cons,List.foldr_nil,List.nil_append,List.cons_append]
  simp only [eq] at ha hb ⊢
  apply BitYList.equal (x:=fun s => BitYList.tree glyph ((a s).foldr List.cons (b s))) _
    (fun s => congrArg (BitYList.tree glyph) (fold _ _))
  apply BitYList.fold (val:=fun _ => BitYList.tree glyph) (step:=fun _ => List.cons) (start:=b) sa ha hb
  exact BitYList.front.pair BitYList.previous

theorem cons (c : Cell) (ha : Fast e w (fun s => cells (a s))) :
    Fast e w (fun s => cells (c::a s)) :=
  (Fast.const (glyph c)).pair ha

def rev : T :=
  .branch (.fst .arg) (.snd .arg)
    (.app .self (.mk (.snd (.fst .arg)) (.mk (.fst (.fst .arg)) (.snd .arg))))

theorem rev_count (a b : L) (ρ : T) :
    Within rev (frame rev (.pair (cells a) (cells b)) ρ)
      (cells (a.reverse++b)) ((a.length+1)*24) := by
  induction a generalizing b with
  | nil => exact (Within.arg.left.no Within.arg.right).mono (by simp)
  | cons d a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (Within.arg.left.yes
      (Within.app Within.self (Within.arg.left.right.mk (Within.arg.left.left.mk Within.arg.right))
        (ih (d::b)))).mono (by omega)

theorem rev_append (sa : Small w (fun s => (a s).length))
    (ha : Fast e w (fun s => cells (a s))) (hb : Fast e w (fun s => cells (b s))) :
    Fast e w (fun s => cells ((a s).reverse++b s)) := by
  obtain ⟨p,_,hp,hp'⟩ := ha.pair hb
  refine ⟨.app (.lam rev) p,_,(hp.add ((sa.add (.const 1)).mul (.const 24))).add (.const 2),?_⟩
  intro s c
  exact (Within.app .lam (hp' s c) (rev_count _ _ _)).mono (by omega)

theorem fill (c : Cell) (hn : Num e w n) (sn : Small w n)
    (ha : Fast e w (fun s => cells (a s))) :
    Fast e w (fun s => cells (List.replicate (n s) c++a s)) := by
  let v := fun (s : S) (i : ℕ) => cells (List.replicate i c++a s)
  apply BitYFeasible.Fast.iterate (x:=v) hn sn ha
  have g := BitYFeasible.state e w n v
  simp only [v,List.replicate_succ,List.cons_append,cells]
  exact (Fast.const (glyph c)).pair g

theorem low_fast (hn : Num e w n) (hd : Num e w d) (sd : Small w d)
    (fit : ∀ s, n s < 2^(d s)) :
    Fast e w (fun s => cells (bits (low (n s) (d s)))) := by
  have a : Fast e w (fun s => cells (Compact.bin (n s))) := by
    simp only [Compact.bin,Walk.cells_bits]
    exact hn.fast
  have r := hd.sub hn.size
  have qr := fill (a:=fun _=>[]) (.bit false) r (sd.mono fun _ => Nat.sub_le _ _) (Fast.const .nil)
  have v := append (a:=fun s=>Compact.bin (n s)) (by simpa only [Compact.bin_len] using hn.width) a qr
  apply BitYList.equal v
  intro s
  rw [Mod.Update.low_eq,←PrePad.pad_encode (Nat.size_le.mpr (fit s))]
  simp [PrePad.pad]

theorem high_fast (hn : Num e w n) (hd : Num e w d) (sd : Small w d)
    (fit : ∀ s, n s < 2^(d s)) :
    Fast e w (fun s => cells (bits (high (n s) (d s)))) := by
  have g := rev_append (a:=fun s=>bits (low (n s) (d s))) (b:=fun _=>[])
    (by simpa [bits,low] using sd) (low_fast hn hd sd fit) (Fast.const .nil)
  simpa only [high,bits,List.map_reverse,List.append_nil] using g

def Emits (x h : S → T) (w : S → ℕ) (a : S → L) (z : S → T) : Prop :=
  Fast (fun s=>T.pair (x s) (h s)) w (fun s => T.pair (cells (a s)) (z s))

noncomputable section
namespace Emits
variable (v : Emits x h w a z)
def code : T := .pair (.mk (BitYSeed.body v) (.literal .nil)) .nil
def fee (m : ℕ) := (m+2)^BitYSeed.exp v + 2 + m

theorem fee_rate {X : ℕ→Type} {f : Cost X} (r : Rate 0 f) :
    Rate 0 (fun N i=>v.fee (f N i)) :=
  ((((r.add (.c 2)).pow (BitYSeed.exp v)).add (.c 2)).add r)

theorem step (s : S) {m : ℕ} (sw : w s≤ m)
    (xw : width (x s)≤ m) (hw : width (h s)≤ m) (zw : width (z s)≤ m)
    (aw : (a s).length≤ m) :
    Step v.code (v.fee m) (x s) (h s) (a s) (z s) := by
  have b : Call v.code (.pair (x s) (h s)) (.pair (.pair (cells (a s)) (z s)) (.bit false))
      ((w s+2)^BitYSeed.exp v + 1 + 1) :=
    Call.body ((BitYSeed.priced v s v.code).mk Within.literal)
  have le := Nat.pow_le_pow_left (Nat.add_le_add_right sw 2) (BitYSeed.exp v)
  exact ⟨_,b,by unfold fee;omega,by unfold fee;omega,
    by unfold fee;omega,by unfold fee;omega,by unfold fee;omega⟩

end Emits
end
end BitTape.Packing
#print axioms BitTape.Packing.Emits.step
