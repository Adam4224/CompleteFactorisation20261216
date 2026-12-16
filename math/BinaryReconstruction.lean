module

public import OrderResidues
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Public binary seeds and divided targets in the integer power order. -/
open Polynomial
open scoped Classical
namespace BinaryReconstruction

variable {g : ℤ[X]}

abbrev Code (g : ℤ[X]) := Fin g.natDegree → Fin 2

noncomputable def rep (hg : g.Monic) (a : Code g) : AdjoinRoot g :=
  (AdjoinRoot.powerBasisAux' hg).equivFun.symm (fun i => ((a i).val:ℤ))

noncomputable def code (hg : g.Monic) (x : AdjoinRoot g) : Code g := fun i =>
  let t := ((AdjoinRoot.powerBasisAux' hg).equivFun x i)%2
  if t=0 then 0 else 1

theorem repClose (hg : g.Monic) (x : AdjoinRoot g) :
    (2:AdjoinRoot g) ∣ x-rep hg (code hg x) := by
  apply (HenselCertificate.coordinateDivisibility hg 2 _).mpr
  intro i
  simp only [map_sub,Pi.sub_apply,rep,LinearEquiv.apply_symm_apply,code]
  let t := (AdjoinRoot.powerBasisAux' hg).equivFun x i
  change (2:ℤ) ∣ t-(((if t%2=0 then 0 else 1 : Fin 2).val):ℤ)
  split_ifs <;> exact ⟨t/2,by norm_num; omega⟩

noncomputable def divideByFour (hg : g.Monic) (x : AdjoinRoot g) : AdjoinRoot g :=
  let c := (AdjoinRoot.powerBasisAux' hg).equivFun
  c.symm (fun i => c x i / 4)

theorem divideExact (hg : g.Monic) (x : AdjoinRoot g) :
    divideByFour hg (4*x)=x := by
  let c := (AdjoinRoot.powerBasisAux' hg).equivFun
  apply c.injective
  change c (c.symm _) = c x
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change c (4*x) i / 4 = c x i
  have sc : (4:AdjoinRoot g)*x=(4:ℤ) • x := by rw [zsmul_eq_mul]; norm_num
  rw [sc,map_smul]
  change 4*c x i/4=c x i
  omega

/-- Each branch uses three public bit vectors. The final verification in
the integer order can reject any branch with a spurious seed. -/
noncomputable def branch (hg : g.Monic) (target : AdjoinRoot g) (k : ℕ)
    (a y b : Code g) : AdjoinRoot g :=
  let w := rep hg a
  let C := divideByFour hg (target-w^2)
  let out := HenselCertificate.run w C (HenselCertificate.reduceOrder hg) k
    ((2:ℤ),rep hg y,rep hg b)
  w+2*HenselCertificate.reduceOrder hg out.1 out.2.1

def valid (hg : g.Monic) (target : AdjoinRoot g) (a y b : Code g) : Prop :=
  let w := rep hg a
  let C := divideByFour hg (target-w^2)
  (4:AdjoinRoot g) ∣ target-w^2 ∧
  (2:AdjoinRoot g) ∣ C-(rep hg y)^2-w*rep hg y ∧
  (2:AdjoinRoot g) ∣ 1-w*rep hg b

theorem completeSeed (hg : g.Monic) [Fact (Irreducible (g.map (Int.castRingHom (ZMod 2))))]
    (target s : AdjoinRoot g) (square : s^2=target)
    (unit : OrderResidues.reduce g 2 target≠0) (k : ℕ)
    (bound : ∀ i, |(AdjoinRoot.powerBasisAux' hg).equivFun s i|+1 < (2:ℤ)^(2^k)) :
    ∃ a y b : Code g, valid hg target a y b ∧ branch hg target k a y b=s := by
  let a := code hg s
  let w := rep hg a
  obtain ⟨v,ev⟩ := repClose hg s
  change s-w=2*v at ev
  have hv : s=w+2*v := by rw [← ev]; ring
  let C := divideByFour hg (target-w^2)
  have Cid : v^2+w*v=C := by
    dsimp only [C]
    rw [← square,hv,show (w+2*v)^2-w^2=4*(v^2+w*v) by ring,divideExact]
  let red := OrderResidues.reduce g 2
  have two : red 2=0 := by
    calc
      red 2=2 := map_ofNat red 2
      _ = AdjoinRoot.of _ (2:ZMod 2) := (map_ofNat _ 2).symm
      _ = 0 := by rw [show (2:ZMod 2)=0 by decide,map_zero]
  have ws : red s=red w := by rw [hv,map_add,map_mul,two,zero_mul,add_zero]
  have wu : red w≠0 := by
    intro h
    apply unit
    change red target=0
    rw [← square,map_pow,ws,h,zero_pow (by decide : (2:ℕ)≠0)]
  let y := code hg v
  let b₀ := OrderResidues.lift hg 2 (red w)⁻¹
  let b := code hg b₀
  have br : red (rep hg b)=(red w)⁻¹ := by
    calc
      _ = red b₀ := ((OrderResidues.equalResidues g 2 _ _).mpr (repClose hg b₀)).symm
      _ = _ := OrderResidues.reduceLift hg _ _
  have inv : (2:AdjoinRoot g) ∣ 1-(2*rep hg y+w)*rep hg b := by
    apply (OrderResidues.equalResidues g 2 _ _).mp
    change red 1=red ((2*rep hg y+w)*rep hg b)
    rw [map_one,map_mul,map_add,map_mul,two,zero_mul,zero_add,br,mul_inv_cancel₀ wu]
  let c := (AdjoinRoot.powerBasisAux' hg).equivFun
  have small (i : Fin g.natDegree) : 2*|c v i| < (2:ℤ)^(2^k) := by
    have cs : c s i=c w i+2*c v i := by
      rw [hv,map_add,Pi.add_apply,show (2:AdjoinRoot g)*v=(2:ℤ) • v by rw [zsmul_eq_mul]; norm_num,map_smul]
      rfl
    have cw : c w i=((a i).val:ℤ) := by
      change c (c.symm _) i=_
      rw [LinearEquiv.apply_symm_apply]
    have h := (a i).isLt
    have hb := bound i
    change |c s i|+1<_ at hb
    rw [cw] at cs
    have lo := neg_le_abs (c s i)
    have hi := le_abs_self (c s i)
    rcases le_total 0 (c v i) with hpos | hneg
    · rw [abs_of_nonneg hpos]; omega
    · rw [abs_of_nonpos hneg]; omega
  have lifted := HenselCertificate.reconstruct hg w C v Cid 2 (by decide) (rep hg y) (rep hg b) (repClose hg v) inv k small
  have trueChecks : valid hg target a y b := by
    refine ⟨⟨v^2+w*v,?_⟩,?_,?_⟩
    · change target-w^2=_
      rw [← square,hv]; ring
    · change (2:AdjoinRoot g) ∣ C-(rep hg y)^2-w*rep hg y
      rw [← Cid,show v^2+w*v-(rep hg y)^2-w*rep hg y=(v-rep hg y)*(v+rep hg y+w) by ring]
      exact dvd_mul_of_dvd_left (repClose hg v) _
    · apply (OrderResidues.equalResidues g 2 _ _).mp
      change red 1=red (w*rep hg b)
      rw [map_one,map_mul,br,mul_inv_cancel₀ wu]
  refine ⟨a,y,b,trueChecks,?_⟩
  change w+2*_=s
  exact (congrArg (fun u => w+2*u) lifted).trans hv.symm

/-- Size of the complete, fixed-modulus public seed search. -/
theorem numberOfBranches (g : ℤ[X]) :
    Fintype.card (Code g × Code g × Code g) = 8^g.natDegree := by
  simp only [Fintype.card_prod,Code,Fintype.card_fun,Fintype.card_fin]
  rw [← mul_pow,← mul_pow]
  norm_num

#print axioms completeSeed
#print axioms numberOfBranches
end BinaryReconstruction
