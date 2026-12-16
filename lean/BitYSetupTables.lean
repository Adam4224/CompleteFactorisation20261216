module

public import BitYSetupRecords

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


variable {N n m K B : ℕ} {p : Records n m} {r : T}

theorem cached {s : ℕ} {d : FieldSlot s → ℕ}
    (F : ∀ i, FieldIncidences.Form (d i+2)) (i : FieldSlot s) :
    cache N F (width N) i = BitIntegerProbeCursor.numbers N (d i) (F i) (width N) := by
  cases i with
  | none => rfl
  | some j => simp only [cache,List.getElem?_ofFn,dite_eq_left j.isLt,Option.getD_some]

def cost (N n m B K : ℕ) :=
  access N.size+(N.size+2)^BitYSeed.exp widthFast+
    (N.size+(n+m)+(width N).size+B+K+2)^BitYMetadata.exponent+100

def Installed (p : Records n m) (size : p.2.length=N.size) (r : T) (L K : ℕ) :=
  let t := σ N n m r
  let F := recordForm p size
  Tables F (cache N F (width N)) (.pair degree t) (.pair absent t) (.pair form t)
    (.pair metadata t) L K

theorem tables {size : p.2.length=N.size} (h : Forms p size r K)
    (bound : ∀ i j, (recordForm p size i j).natAbs.size ≤ B) {L : ℕ}
    (fee : cost N n m B K ≤ L) : Installed p size r L K := by
  intro i
  obtain ⟨v,hv,c⟩ := h i
  let s := σ N n m r
  let t := T.pair (slot i) (.pair metadata s)
  have x : Within (.fst .outer) t (num N) 4 := Within.outer.left
  have y := BitYMetadata.counted x (dim r metadata i) (hv _) (BitYSeed.unary_count widthFast x)
      c (bound i)
  unfold cost at fee
  have lt : levels n m i ≤ n+m := by
    cases i with
    | none => exact Nat.le_add_right _ _
    | some _ => exact Nat.le_add_left _ _
  have eq := Nat.pow_le_pow_left (show N.size+levels n m i+(width N).size+B+K+2 ≤
    N.size+(n+m)+(width N).size+B+K+2 by omega) BitYMetadata.exponent
  refine ⟨.nil,v,_,Call.body ((dim r _ i).mono (by omega)),
    Call.body (Within.literal.mono (by omega)),Call.body ((hv _).mono (by omega)),
    Call.body (y.mono (by omega)),?_,c⟩
  rw [cached]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem cost_poly (D q : ℕ) :
    ∃ L j, ∀ N n m : ℕ, n ≤ N.size → m ≤ N.size →
      cost N n m N.size (D*(N.size+1)^q) ≤ L*(N.size+1)^j := by
  have h := Poly.self Nat.size
  have widthSize : Poly Nat.size (fun N => (width N).size) := by
    apply (((Poly.const 2).mul h).add (.const 1)).mono
    intro N
    exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ))
      (show 2*N.size < 2*N.size+1 by omega))
  have ac : Poly Nat.size (fun N => access N.size) :=
    h.mul (((Poly.const 15).mul h.size).add (.const 30))
  have e := (((((h.add (h.add h)).add widthSize).add h).add
    ((Poly.const D).mul ((h.add (.const 1)).pow q))).add (.const 2)).pow BitYMetadata.exponent
  obtain ⟨L,j,lim⟩ := ((ac.add ((h.add (.const 2)).pow (BitYSeed.exp widthFast))).add e).add
    (.const 100)
  refine ⟨L,j,fun N n m hn hm => le_trans ?_ (lim N)⟩
  unfold cost
  dsimp only
  gcongr

theorem form_table {d : FieldSlot N.size → ℕ} {F : ∀ i, FieldIncidences.Form (d i+2)}
    {a : FieldSlot N.size → ProbeNumbers} {x u v y : T} {L : ℕ}
    (h : Tables F a x u v y L K) :
    Arrow (I N.size) (fun i => Arrow (RF (d i+2+1)) (fun _ => RI)) F v ∧
    Arrow (I N.size) (fun _ => RNumbers) a y := by
  have hslot : ∀ i z, I N.size i z → z=slot i := by
    intro i z hz
    cases i with
    | none => exact hz
    | some i => obtain ⟨_,rfl,_⟩ := hz; simp only [slot]; congr 1
  constructor
  · intro i z hz
    obtain ⟨_,w,_,_,_,hw,_,_,c⟩ := h i
    rw [hslot i z hz]
    refine ⟨w,hw.value,?_⟩
    rintro j _ rfl
    exact ⟨_,(c j).value,rfl⟩
  · intro i z hz
    obtain ⟨_,_,w,_,_,_,hw,r,_⟩ := h i
    rw [hslot i z hz]
    exact ⟨w,hw.value,r⟩

end
end BitYSetup
#print axioms BitYSetup.tables
#print axioms BitYSetup.cost_poly
