module

public import BitTapePreHitMainBundle
public import BitTapePreHitMainFieldRate

@[expose] public section

/-! The field controller runs on the two retained bodies and parameter
streams and the physical residue registers of the preceding transaction.
No lookup into the source archive is available to the program. -/
namespace BitTape.PreHit.Main.Itinerary
open BitTape.Order
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)
open BitYBackend (Call Final Focus Rate)
open NativeMixedLedger (FieldSlot)
open LateAuxiliarySchedule (base)
open Filter
open LiteralArchiveSquare (itinerary multiplyFieldsRows)
open Loader (L Reg Wide Checked selected stream charge worst)
set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 200000
variable {k N : ℕ}

open ReachedVerifiedFactorOutput (Factor)
open BitTape.PreHit.Main.Joined (answer pair rational scalar route returned)
open _root_.BitTape.PreHit.Main.Bundle (frame)

def ports : Link Wide Bundle.Slot where
  toSlot
    | .inl .src => some (.inr ())
    | .inl .rows => some (.inl (.inl (.inl (.inr .rows))))
    | .inl .points => some (.inl (.inr .factor))
    | .inr false => some (.inl (.inl (.inr .modulus)))
    | .inr true => some (.inl (.inr .acc))
    | _ => none
  fromSlot
    | .inr _ => some (.inl .src)
    | .inl (.inl (.inl (.inr .rows))) => some (.inl .rows)
    | .inl (.inr .factor) => some (.inl .points)
    | .inl (.inl (.inr .modulus)) => some (.inr false)
    | .inl (.inr .acc) => some (.inr true)
    | _ => none
  forward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by
    rintro ((((j|j)|j)|j)|j) i h
    · cases h
    · cases j <;> cases h; rfl
    · cases j <;> cases h; rfl
    · cases j <;> cases h <;> rfl
    · cases j; cases h; rfl

def block := ports.subcall Loader.program

def update (v : Joined.Mem) (acc factor : L) : Joined.Mem
  | .inr .acc => acc
  | .inr .factor => factor
  | i => v i

theorem enter {n : ℕ} {s r : L} {a b : ZMod N} {f : L} (v : Joined.Mem)
    (rows : v (.inl (.inl (.inr .rows)))=r)
    (modulus : v (.inl (.inr .modulus))=num N.size N)
    (acc : v (.inr .acc)=num N.size a.val)
    (clear : v (.inr .factor)=[])
    (h : Loader.program.Exec (Loader.beginAt s r a) (Loader.state (Loader.plain [] r [] f) b) n) :
    block.Exec (frame v s) (frame (update v (num N.size b.val) f) []) n := by
  apply ports.subrun h
  · rintro (i|i)
    · cases i <;> first | rfl | exact rows.symm | exact clear.symm
    · cases i <;> first | exact modulus.symm | exact acc.symm
  · rintro (i|i)
    · cases i <;> first | rfl | exact rows.symm
    · cases i <;> first | rfl | exact modulus.symm
  · rintro (i|i) h'
    · cases i with
      | inl j => rfl
      | inr j => cases j <;> first | rfl | cases h'
    · cases h'

theorem checked (big : 1<N) (h : Checked k N) (z : Final k N) :
    Bundle.Field block z (price N z) (Params.data N z) := by
  let _ := z.call.nz
  constructor
  · intro i a ha d hd
    obtain ⟨rows,_,_,modulus,acc,_,off⟩ := Joined.layout z big i
    rw [ha] at acc off
    obtain ⟨b,hb⟩ := all_fields h z a
    change Loader.program.Exec _ (Loader.terminal _ b (route z a)) _ at hb
    rw [hd] at hb
    exact ⟨update (returned z i) (num N.size b.val) (num N.size d.val),[],
      enter (a:=a) (b:=b) _ rows modulus acc off hb,rfl⟩
  · intro i a ha r v hv hr
    obtain ⟨rows,_,pre,modulus,acc,flag,off⟩ := Joined.layout z big i
    rw [ha] at acc flag off
    rw [hr] at pre
    obtain ⟨b,hb⟩ := all_fields h z a
    change Loader.program.Exec _ (Loader.terminal _ b (route z a)) _ at hb
    rw [hv] at hb
    exact ⟨update (returned z i) (num N.size v.val) [],[],
      enter (a:=a) (b:=v) _ rows modulus acc off hb,pre,rfl,modulus,rfl,flag⟩

theorem fields_of (h : ∀ᶠ N : ℕ in atTop, Checked k N) :
    Bundle.Fields block k price Params.data := by
  filter_upwards [h,eventually_gt_atTop (1:ℕ)] with N done big
  exact checked big done

end BitTape.PreHit.Main.Itinerary
#print axioms BitTape.PreHit.Main.Itinerary.fields_of
