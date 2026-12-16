module

public import BitTapePreHitMainField
public import BitTapePreHitMainAccumulate

@[expose] public section

/-! The current accumulator, modulus and selected bodies survive a field
call. The only variable-length control is the unconsumed proposal list. -/
namespace BitTape.PreHit.Main.Loader
open BitTape.Order
open BitTape.Order.Height (nat)
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 60000
open BitYBackend (Call Final Focus Rate)
open NativeMixedLedger (FieldSlot slotID)
open Params (entry)
variable {k N : ℕ}

def step := (localPorts.subcall decode).seq advance
def program := step.loop (.inl .src)

noncomputable section
def Checked (k N : ℕ) : Prop := ∀ x : Focus k N,
  Selected.block.Exec (Selected.input x) (Selected.output x) (Selected.price N x)

def selected (c : Call k N) := Pick.bodies (Pick.Content.body c.archive) c.ids

def stream (c : Call k N) (js : List (FieldSlot N.size)) : L :=
  js.flatMap fun j => entry ⟨c,j⟩

theorem stream_cons (c : Call k N) (j : FieldSlot N.size) (js : List (FieldSlot N.size)) :
    stream c (j::js) = entry ⟨c,j⟩ ++ stream c js := by
  simp only [stream,List.flatMap_cons]

theorem nonempty (x : Focus k N) (s : L) : entry x ++ s ≠ [] := by
  intro h
  have z := congrArg List.length h
  rw [List.length_append,entry,Params.piece_length,List.length_nil] at z
  omega

theorem worst_exists (c : Call k N) :
    ∃ j : FieldSlot N.size, ∀ i, Selected.price N ⟨c,i⟩ ≤ Selected.price N ⟨c,j⟩ := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun j => Selected.price N ⟨c,j⟩) Finset.univ_nonempty
  exact ⟨j,fun i => h i (Finset.mem_univ _)⟩

def worst (c : Call k N) : Focus k N := ⟨c,Classical.choose (worst_exists c)⟩

def charge (c : Call k N) (D : ℕ) :=
  Selected.price N (worst c) + 2*D + 5*N.size + Mod.Update.price N.size + 27

def beginAt (s r : L) (a : ZMod N) := state (plain s r [] []) a

def terminal (r : L) (a : ZMod N) : Outcome N (ZMod N) → Store Wide Cell
  | .row b => state (plain [] r [] []) b
  | .factor d _ => state (plain [] r [] (num N.size d)) a
  | .failed => state (plain [] r [] [.mark]) a

variable [NeZero N]

theorem step_run (h : Checked k N) (x : Focus k N) (s : L) (a : ZMod N)
    {D : ℕ} (le : (entry x ++ s).length ≤ D) :
    step.Exec (beginAt (entry x++s) (rows x) a)
      (updated s (rows x) a (Selected.result x)) (charge x.call D) := by
  have u := liftLocal (decode_run x s (h x)) (num N.size N) (num N.size a.val)
  have v := advance_run s (rows x) a (Selected.result x)
  refine (u.seq v).mono ?_
  have cap : Selected.price N x ≤ Selected.price N (worst x.call) :=
    Classical.choose_spec (worst_exists x.call) x.slot
  rw [List.length_append] at le
  unfold charge
  omega

theorem complete (h : Checked k N) (c : Call k N) (js : List (FieldSlot N.size))
    (a : ZMod N) {D : ℕ} (le : (stream c js).length ≤ D) :
    ∃ b : ZMod N, program.Exec (beginAt (stream c js) (selected c) a)
      (terminal (selected c) b (LiteralArchiveSquare.multiplyFieldsRows c.archive c.F c.ids js a))
      (js.length*(charge c D+2)+1) := by
  induction js generalizing a with
  | nil =>
    rw [List.length_nil,zero_mul,zero_add]
    exact ⟨a,Block.exit step (i:=.inl .src) (m:=beginAt (stream c []) (selected c) a) rfl⟩
  | cons j js ih =>
    let x : Focus k N := ⟨c,j⟩
    let s := stream c js
    rw [stream_cons] at le ⊢
    have p := step_run h x s a le
    have t : beginAt (entry x++s) (rows x) a (.inl .src) ≠ [] := nonempty x s
    have l : (stream c js).length ≤ D := by rw [List.length_append] at le; omega
    have last : charge c D + 2 + 1 ≤ (js.length+1)*(charge c D+2)+1 := by
      rw [Nat.add_mul,one_mul];omega
    rw [LiteralArchiveSquare.multiplyFieldsRows,List.length_cons]
    cases e : LiteralArchiveSquare.fieldRows c.archive c.F c.ids j with
    | failed =>
      have eq : Selected.result x=.failed := e
      rw [eq] at p
      have f := Block.exit step (i:=.inl .src) (m:=updated s (rows x) a .failed) rfl
      exact ⟨a,(p.iter t f).mono last⟩
    | factor d hd =>
      have eq : Selected.result x=.factor d hd := e
      rw [eq] at p
      have f := Block.exit step (i:=.inl .src) (m:=updated s (rows x) a (.factor d hd)) rfl
      exact ⟨a,(p.iter t f).mono last⟩
    | row b =>
      have eq : Selected.result x=.row b := e
      rw [eq] at p
      obtain ⟨u,q⟩ := ih (a*b) l
      refine ⟨u,(p.iter t q).mono ?_⟩
      change charge c D + _ + _ ≤ _
      rw [Nat.add_mul,one_mul]
      omega

end
end BitTape.PreHit.Main.Loader
#print axioms BitTape.PreHit.Main.Loader.complete
