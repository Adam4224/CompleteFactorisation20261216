module

public import BitTapePreHitMainLoader
public import BitTapeOrderParams
public import BitTapePick
public import BitTapePickPayload

@[expose] public section

/-! Five groups per field are stacked in the direct register format
of the field block. The serialization is consumed exactly once. -/
namespace BitTape.PreHit.Main.Loader
open BitTape.Order
open BitTape.Order.Stream (word)
open BitTape.Order.Add (term)
open BitTape.Order.Evaluate (enc)
open BitTape.Order.Height (nat)
open BitYBackend (Call Final Focus Rate)
open NativeMixedLedger (FieldSlot slotID)
open LiteralPhysicalFieldData (copies)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 60000
variable {k N : ℕ}

open Params (piece entry key modulus residue leading)
def extract := (read .key).seq ((read .modulus).seq ((read .arg).seq ((read .low).seq (read .lead))))

theorem load (j n m p a s rows : L)
    (clean : Cell.sep ∉ j ∧ Cell.sep ∉ n ∧ Cell.sep ∉ m ∧ Cell.sep ∉ p ∧ Cell.sep ∉ a) :
    extract.Exec (bank (piece j n m p a++s) [] rows [] [] [] [] [])
      (bank s j rows n m p a []) ((piece j n m p a).length+4) := by
  obtain ⟨hj,hn,hm,hp,ha⟩ := clean
  let ta := a.reverse++(.sep::s)
  let tp := p.reverse++(.sep::ta)
  let tm := m.reverse++(.sep::tp)
  let tn := n.reverse++(.sep::tm)
  let tj := j.reverse++(.sep::tn)
  let v₀ := bank tj [] rows [] [] [] [] []
  let v₁ := bank tn j rows [] [] [] [] []
  let v₂ := bank tm j rows n [] [] [] []
  let v₃ := bank tp j rows n m [] [] []
  let v₄ := bank ta j rows n m p [] []
  let v₅ := bank s j rows n m p a []
  have b := pop .key (by decide) v₀ v₁ j tn hj rfl rfl rfl rfl
    (by intro t x y;cases t <;> first | rfl | contradiction)
  have c := pop .modulus (by decide) v₁ v₂ n tm hn rfl rfl rfl rfl
    (by intro t x y;cases t <;> first | rfl | contradiction)
  have d := pop .arg (by decide) v₂ v₃ m tp hm rfl rfl rfl rfl
    (by intro t x y;cases t <;> first | rfl | contradiction)
  have e := pop .low (by decide) v₃ v₄ p ta hp rfl rfl rfl rfl
    (by intro t x y;cases t <;> first | rfl | contradiction)
  have f := pop .lead (by decide) v₄ v₅ a s ha rfl rfl rfl rfl
    (by intro t x y;cases t <;> first | rfl | contradiction)
  have eq : piece j n m p a++s=tj := by simp [piece,tj,tn,tm,tp,ta]
  rw [eq]
  exact (b.seq (c.seq (d.seq (e.seq f)))).mono (by simp [piece];omega)

def rows (x : Focus k N) := Pick.bodies (Pick.Content.body x.call.archive) x.call.ids
def initial (x : Focus k N) (s : L) := bank (entry x ++ s) [] (rows x) [] [] [] [] []
def opened (x : Focus k N) (s : L) :=
  bank s (key x) (rows x) (modulus N) (residue x) (word x.low) (leading x) []

theorem launch (x : Focus k N) (s : L) :
    extract.Exec (initial x s) (opened x s) ((entry x).length+4) :=
  load _ _ _ _ _ _ _ (Params.clean x)

end BitTape.PreHit.Main.Loader
#print axioms BitTape.PreHit.Main.Loader.launch
