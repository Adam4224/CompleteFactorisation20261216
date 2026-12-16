module

public import LPPWeilGaloisQuartic

@[expose] public section

/-! Astra 6.2. The actual regular quartic Galois action is transitive
on choices of one root from each complex conjugate pair. -/
noncomputable section
namespace LPPWeilPairPlaces
open Polynomial LPPWeilBox LPPWeilFieldModel LPPWeilRootPairing LPPWeilGaloisQuartic
open scoped Polynomial
set_option maxHeartbeats 4900000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

theorem rootOne {p : ℕ} {a b : ℤ} (z : Roots p a b) : galoisRoot 1 z=z := rfl

theorem rootMul {p : ℕ} {a b : ℤ} (g h : (Quartic p a b).Gal) (z : Roots p a b) :
    galoisRoot (g*h) z=galoisRoot g (galoisRoot h z) := rfl

theorem rootInjective {p : ℕ} {a b : ℤ} (g : (Quartic p a b).Gal) :
    Function.Injective (galoisRoot g) := by
  intro x y e
  exact Subtype.ext (g.injective (congrArg (fun z : Roots p a b=>(z:Splitting p a b)) e))

theorem rootExhaust {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regOne : ¬∃d : ℤ,d^2=deltaOne a b) (p0 : p≠0) {x y : Roots p a b}
    (xy : y≠x) (xm : y≠partner p0 x) (z : Roots p a b) :
    z=x ∨ z=partner p0 x ∨ z=y ∨ z=partner p0 y := by
  classical
  let m := partner (p:=p) (a:=a) (b:=b) p0
  have inv := partnerInvolutive (a:=a) (b:=b) p0
  have mx : m x≠x := partnerNe large box p0 x
  have my : m y≠y := partnerNe large box p0 y
  have myx : m y≠x := by
    intro e
    apply xm
    have c := congrArg m e
    change partner p0 (partner p0 y)=partner p0 x at c
    rw [inv y] at c
    exact c
  have mymx : m y≠m x := fun e=>xy (inv.injective e)
  let S : Finset (Roots p a b) := {x,m x,y,m y}
  have C : S.card=4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem,Finset.card_singleton]
    · simpa using my.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm xm, Ne.symm mymx⟩
    · simp [Ne.symm mx,Ne.symm xy,Ne.symm myx]
  have equal := Finset.eq_univ_of_card S (C.trans (rootsCard large box regOne).symm)
  have mem : z∈S := equal.symm ▸ Finset.mem_univ z
  simpa only [S,Finset.mem_insert,Finset.mem_singleton] using mem

private theorem potentialStabilizer {p : ℕ} {a b : ℤ}
    (large : 8100≤p) (box : InBox p a b) (regOne : ¬∃d : ℤ,d^2=deltaOne a b)
    (many : 4<Fintype.card (Quartic p a b).Gal) (z : Roots p a b) :
    ∃h : (Quartic p a b).Gal,h≠1 ∧ galoisRoot h z=z := by
  classical
  by_contra! no
  have injective : Function.Injective (fun g : (Quartic p a b).Gal=>galoisRoot g z) := by
    intro g h equal
    change galoisRoot g z=galoisRoot h z at equal
    have fix : galoisRoot (h⁻¹*g) z=z := by
      rw [rootMul,equal,←rootMul,show h⁻¹*h=1 by simp,rootOne]
    have one : h⁻¹*g=1 := Classical.byContradiction (fun ne=>no (h⁻¹*g) ne fix)
    have n := congrArg (fun k=>(h*k : (Quartic p a b).Gal)) one
    simpa only [←mul_assoc,show h*h⁻¹=1 by simp,one_mul,mul_one] using n
  have cap := Fintype.card_le_of_injective _ injective
  rw [rootsCard large box regOne] at cap
  omega

private theorem flipOther {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regOne : ¬∃d : ℤ,d^2=deltaOne a b) (p0 : p≠0) {x y : Roots p a b}
    (xy : y≠x) (xm : y≠partner p0 x) {h : (Quartic p a b).Gal}
    (h1 : h≠1) (hx : galoisRoot h x=x) : galoisRoot h y=partner p0 y := by
  have mx : galoisRoot h (partner p0 x)=partner p0 x := by rw [galoisPartner,hx]
  rcases rootExhaust large box regOne p0 xy xm (galoisRoot h y) with e|e|e|e
  · exact False.elim (xy (rootInjective h (e.trans hx.symm)))
  · exact False.elim (xm (rootInjective h (e.trans mx.symm)))
  · exfalso
    apply h1
    apply galoisExt
    intro z
    rw [rootOne]
    rcases rootExhaust large box regOne p0 xy xm z with rfl|rfl|rfl|rfl
    · exact hx
    · exact mx
    · exact e
    · rw [galoisPartner,e]
  · exact e

private theorem fourAction {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (r2 : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (four : Fintype.card (Quartic p a b).Gal=4) (p0 : p≠0)
    (u v : Roots p a b) (vu : v≠u) (vm : v≠partner p0 u) :
    ∃k : (Quartic p a b).Gal,galoisRoot k u=v ∧ galoisRoot k (partner p0 v)=u := by
  let G := (Quartic p a b).Gal
  obtain ⟨g,gOrder⟩ := orderFourAtFour large box r1 r2 four
  have gen : ∀h : G,∃i : Fin 4,g^(i:ℕ)=h := by
    have inj : Function.Injective (fun i : Fin 4=>(g^(i:ℕ):G)) := by
      intro i j eq
      have h := pow_inj_mod.mp (show g^(i:ℕ)=g^(j:ℕ) from eq)
      rw [gOrder,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at h
      exact Fin.ext h
    have surj := ((Fintype.bijective_iff_injective_and_card (fun i : Fin 4=>(g^(i:ℕ):G))).mpr
      ⟨inj,by rw [Fintype.card_fin,four]⟩).2
    exact surj
  have free (z : Roots p a b) :
      Function.Injective (fun h : G=>galoisRoot h z) :=
    ((Fintype.bijective_iff_surjective_and_card (fun h : G=>galoisRoot h z)).mpr
      ⟨galoisTransitive large box r1 z, four.trans (rootsCard large box r1).symm⟩).1
  have flipAt (z : Roots p a b) : galoisRoot (g^2) z=partner p0 z := by
    obtain ⟨j,jz⟩ := galoisTransitive large box r1 z (partner p0 z)
    have jj : j^2=1 := free z (by
      change galoisRoot (j^2) z=galoisRoot 1 z
      rw [pow_two,rootMul,jz,galoisPartner,jz,partnerInvolutive p0 z,rootOne])
    obtain ⟨i,ij⟩ := gen j
    have i0 : (i:ℕ)≠0 := by
      intro e
      have a := jz
      rw [←ij,e,pow_zero,rootOne] at a
      exact partnerNe large box p0 z a.symm
    have dvd : 4∣(i:ℕ)*2 := by
      have jpow := jj
      rw [←ij,←pow_mul] at jpow
      simpa only [gOrder] using orderOf_dvd_iff_pow_eq_one.mpr jpow
    have i2 : (i:ℕ)=2 := by omega
    simpa only [←ij,i2] using jz
  obtain ⟨k,ku⟩ := galoisTransitive large box r1 u v
  obtain ⟨i,ik⟩ := gen k
  have i0 : (i:ℕ)≠0 := by
    intro e
    rw [←ik,e,pow_zero,rootOne] at ku
    exact vu ku.symm
  have i2 : (i:ℕ)≠2 := by
    intro e
    rw [←ik,e,flipAt] at ku
    exact vm ku.symm
  have kk : k*k=g^2 := by
    rw [←ik,←pow_add]
    apply pow_inj_mod.mpr
    rw [gOrder]
    have H := i.isLt
    omega
  refine ⟨k,ku,?_⟩
  rw [galoisPartner,←ku,←rootMul,kk,flipAt,partnerInvolutive p0 u]

theorem pairAction {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (r2 : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (p0 : p≠0) (x y u v : Roots p a b)
    (yx : y≠x) (ym : y≠partner p0 x) (vu : v≠u) (vm : v≠partner p0 u) :
    ∃g : (Quartic p a b).Gal,
      (galoisRoot g x=u ∧ galoisRoot g y=v) ∨
      (galoisRoot g x=v ∧ galoisRoot g y=u) := by
  obtain ⟨h,hu⟩ := galoisTransitive large box r1 x u
  have yU : galoisRoot h y≠u := fun e=>yx (rootInjective h (e.trans hu.symm))
  have yM : galoisRoot h y≠partner p0 u := by
    rw [←hu,←galoisPartner]
    exact fun e=>ym (rootInjective h e)
  have src := Fintype.card_le_of_surjective (fun g : (Quartic p a b).Gal=>galoisRoot g x)
    (galoisTransitive large box r1 x)
  rw [rootsCard large box r1] at src
  rcases rootExhaust large box r1 p0 vu vm (galoisRoot h y) with Hy|Hy|Hy|Hy
  · exact False.elim (yU Hy)
  · exact False.elim (yM Hy)
  · exact ⟨h,Or.inl ⟨hu,Hy⟩⟩
  · rcases eq_or_lt_of_le src with four|many
    · obtain ⟨k,ku,kv⟩ := fourAction large box r1 r2 four.symm p0 u v vu vm
      refine ⟨k*h,Or.inr ⟨?_,?_⟩⟩
      · rw [rootMul,hu,ku]
      · rw [rootMul,Hy,kv]
    · obtain ⟨k,k1,ku⟩ := potentialStabilizer large box r1 many u
      have kv := flipOther large box r1 p0 vu vm k1 ku
      refine ⟨k*h,Or.inl ⟨?_,?_⟩⟩
      · rw [rootMul,hu,ku]
      · rw [rootMul,Hy,galoisPartner,kv,partnerInvolutive p0 v]

end LPPWeilPairPlaces
#print axioms LPPWeilPairPlaces.pairAction
