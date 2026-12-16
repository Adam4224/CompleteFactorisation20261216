module

public import OriginalRationalFieldCap
public import Mathlib.Data.Nat.Size
public import NativeProbeFairBits

@[expose] public section

/-! Astra 6.2. Use an affine interval index in the actual bit machine.
Only the proof reindexes into the old abstract Finset numbering. -/
noncomputable section
namespace PhysicalRationalAffine

open Finset
open FifthOwnRawSearch (rankSpace ranks)
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

abbrev Rank (l u : ℕ) := Fin (rankSpace (Ioc l u).card)

def enumerate (l u : ℕ) : Fin (Ioc l u).card ≃ ↥(Ioc l u) where
  toFun k := ⟨l+1+k.val,mem_Ioc.mpr (by have h := k.isLt; have c : (Ioc l u).card=u-l := Nat.card_Ioc l u; omega)⟩
  invFun q := ⟨q.val-l-1,by have h := mem_Ioc.mp q.property; rw [Nat.card_Ioc]; omega⟩
  left_inv k := by
    apply Fin.ext
    change l+1+k.val-l-1=k.val
    omega
  right_inv q := by
    apply Subtype.ext
    change l+1+(q.val-l-1)=q.val
    have h := (mem_Ioc.mp q.property).1
    omega

def affine (l u : ℕ) (k : Rank l u) : Option ℕ :=
  if k.val<u-l then some (l+1+k.val) else none

def padFun {n cap : ℕ} (h : n≤cap) (e : Fin n≃Fin n) (k : Fin cap) : Fin cap :=
  if hk : k.val<n then ⟨(e ⟨k.val,hk⟩).val,(e ⟨k.val,hk⟩).isLt.trans_le h⟩ else k

theorem pad_comp {n cap : ℕ} (h : n≤cap) (e : Fin n≃Fin n) (k : Fin cap) :
    padFun h e.symm (padFun h e k)=k := by
  unfold padFun
  split
  next here =>
    simp only [dif_pos (e ⟨k.val,here⟩).isLt]
    apply Fin.ext
    exact congrArg (fun i : Fin n=>i.val) (e.symm_apply_apply ⟨k.val,here⟩)
  next outside =>
    rfl

def pad {n cap : ℕ} (h : n≤cap) (e : Fin n≃Fin n) : Fin cap≃Fin cap where
  toFun := padFun h e
  invFun := padFun h e.symm
  left_inv := pad_comp h e
  right_inv := pad_comp h e.symm

theorem room (s : ℕ) : s≤rankSpace s := by
  by_cases h : s=0
  · omega
  · exact (FifthChildRationalPopulation.rankSpaceBounds (Nat.pos_of_ne_zero h)).1

def indexChange (l u : ℕ) : Rank l u≃Rank l u :=
  pad (room _) ((enumerate l u).trans (Ioc l u).equivFin)

theorem affine_eq (l u : ℕ) (n : Rank l u) :
    ranks (Ioc l u) (indexChange l u n)=affine l u n := by
  let e := (enumerate l u).trans (Ioc l u).equivFin
  change ranks (Ioc l u) (padFun (room _) e n)=_
  unfold padFun ranks affine
  have c : (Ioc l u).card=u-l := Nat.card_Ioc l u
  by_cases h : n.val<(Ioc l u).card
  · have h' : n.val<u-l := by omega
    rw [dif_pos h]
    simp only [dif_pos (e ⟨n.val,h⟩).isLt,if_pos h']
    exact congrArg (fun x : ↥(Ioc l u)=>some x.val) ((Ioc l u).equivFin.symm_apply_apply (enumerate l u ⟨n.val,h⟩))
  · have h' : ¬n.val<u-l := by omega
    rw [dif_neg h,dif_neg h,if_neg h']

theorem affine_sound (l u : ℕ) (k : Rank l u) {q : ℕ} (ret : affine l u k=some q) :
    q∈Ioc l u := by
  unfold affine at ret
  split at ret
  next h =>
    obtain rfl := Option.some.inj ret
    exact mem_Ioc.mpr (by omega)
  next _ => cases ret

abbrev width (l u : ℕ) := ((Ioc l u).card-1).size
abbrev Bits (l u : ℕ) := NativeProbeFairBits.Bits (width l u)

def changeBits (l u : ℕ) : Bits l u≃Rank l u :=
  (NativeProbeFairBits.decode (width l u)).trans (indexChange l u)

theorem decode_affine (l u : ℕ) (t : Bits l u) :
    ranks (Ioc l u) (changeBits l u t)=affine l u (NativeProbeFairBits.decode (width l u) t) :=
  affine_eq l u _

theorem bit_length (l u N : ℕ) (m : u≤N) : width l u≤N.size := by
  apply Nat.size_le_size
  rw [Nat.card_Ioc]
  exact ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans m

end PhysicalRationalAffine
