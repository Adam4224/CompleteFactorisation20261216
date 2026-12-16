module

public import BitYSetupTape
public import BitYArithmeticInverse

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field
open BitYFeasible BitYPre
open BitYMetadata (Signed)
open MainParentChildIncidences (tapeForm)
namespace Guard


variable {U : Type} {e : U → T} {w n i : U → ℕ} {a b : ∀ s, ZMod (n s)} {z : U → ℤ}

structure Mod (e : U → T) (w n : U → ℕ) : Prop where
  pos : ∀ u, 0<n u
  num : Num e w n

abbrev R (e : U → T) (w n : U → ℕ) (a : ∀ u, ZMod (n u)) :=
  Fast e w (fun u => residue (n u) (a u))

namespace Mod
variable (m : Mod e w n)
include m

theorem val (x : R e w n a) : Num e w (fun s => (a s).val) := by
  refine ⟨m.num.width.mono ?_,x.output_eq (fun s => residue_pos (m.pos s) _)⟩
  intro s
  let _ : NeZero (n s) := ⟨(m.pos s).ne'⟩
  exact Nat.size_le_size (ZMod.val_lt _).le

theorem cast (x : Signed e w z) : R e w n (fun s => (z s : ZMod (n s))) := by
  obtain ⟨p,_,hp,h⟩ := m.num.fast
  obtain ⟨q,_,hq,k⟩ := x.fast
  have fee : Small w (fun s => BitYArithmetic.intDivCost (z s).natAbs.size (n s).size) :=
    ((x.width.mul (((Small.const 159).mul m.num.width).add (.const 192))).add
      ((Small.const 136).mul (x.width.add m.num.width))).add (.const 186)
  refine ⟨zmodIntCastBody p q,_,((((Small.const 2).mul hp).add hq).add fee).add (.const 4),?_⟩
  intro u c
  obtain ⟨_,l1,v1⟩ := h u c
  obtain ⟨_,l2,v2⟩ := k u c
  exact Within.mono (BitYArithmetic.zmodIntCast_counted v1 v2) (by omega)

theorem nat (x : Num e w i) : R e w n (fun s => (i s : ZMod (n s))) := by
  simpa only [Int.cast_natCast] using m.cast (BitYMetadata.cast x)

theorem add (x : R e w n a) (y : R e w n b) : R e w n (fun s => a s+b s) := by
  obtain ⟨p,_,hp,h⟩ := m.num.fast
  obtain ⟨q,_,hq,k⟩ := x
  obtain ⟨r,_,hr,l⟩ := y
  have fee := ((Small.const 700).mul ((m.num.width.add (.const 1)).pow 2)).add (.const 24)
  exact ⟨.app (.app (.app zmodAddCode p) q) r,_,((hp.add hq).add hr).add fee,
    fun s c => mod_add_counted (m.pos s) (h s c) (k s c) (l s c)⟩

theorem mul (x : R e w n a) (y : R e w n b) : R e w n (fun s => a s*b s) := by
  obtain ⟨p,_,hp,h⟩ := m.num.fast
  obtain ⟨q,_,hq,k⟩ := x
  obtain ⟨r,_,hr,l⟩ := y
  have fee := ((Small.const 700).mul ((m.num.width.add (.const 1)).pow 2)).add (.const 24)
  exact ⟨.app (.app (.app zmodMulCode p) q) r,_,((hp.add hq).add hr).add fee,
    fun s c => mod_mul_counted (m.pos s) (h s c) (k s c) (l s c)⟩

theorem inv (x : R e w n a) : R e w n (fun s => (a s)⁻¹) := by
  obtain ⟨p,_,hp,h⟩ := m.num.fast
  obtain ⟨q,_,hq,k⟩ := x
  have fee := (residueInvSmall m.num.width).add (.const 23)
  exact ⟨.app (.app zmodInvCode p) q,_,(hp.add hq).add fee,
    fun s c => mod_inv_counted (m.pos s) (h s c) (k s c)⟩

theorem pow (x : R e w n a) (j : Num e w i) (hi : Small w i) :
    R e w n (fun s => a s ^ i s) := by
  apply (m.nat ((m.val x).pow j hi)).output_eq
  intro s
  let _ : NeZero (n s) := ⟨(m.pos s).ne'⟩
  dsimp only
  rw [Nat.cast_pow,ZMod.natCast_zmod_val]

end Mod
theorem modulus : Mod input weight Input.N := ⟨Input.pos,modN⟩

end Guard
end Field
end
end BitYSetup
#print axioms BitYSetup.Field.Guard.Mod.pow
