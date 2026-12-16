module

public import MainPrivateEntropyCost
public import Mathlib.Data.Nat.Size
public import MainPrivateSharedDraw
public import MainPrivateGenusLimit

@[expose] public section

noncomputable section
namespace MainPhysicalPrivateQuota
open Filter Finset Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation MainRoutedSchedule
open FifthIncoming FifthIncomingPublic FifthIncomingNormalization MainTopRecursiveInterface
open FifthCleanOctaves (onField fieldMono)
open PrivateWindowMinimum PrivateWindowPopulations KalaiClassLaw MainPrivateSharedDraw
open scoped Classical Topology BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

def misses {N K : ℕ} (pos : 0<N) (hK : cap N≤2^K) (S : Finset (Reduced N)) (η : ℝ) :=
  letI := MainFivePrivateClasses.quadraticDomain pos
  letI := finiteClasses pos
  formMass hK (good pos S) < exp (-(η*H N)) ∨
    ∃ I ∈ good pos S, formMass hK (rows pos S I)<exp (-((1077/1375+η)*H N))

theorem epochInputs (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (η : ℝ) (eta : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (pos : 0<N),(deg : n+2=mainDegree N) → Odd N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (mo : F.Monic) (ir : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A:=asInternal deg mo ir fd base
      let u:=originalSampler N large sp
      onField u N n (fun Q r xs=>if misses pos (KalaiOuterAcceptance.scale_covers N)
        (represented (MainFivePrivateClasses.mask A base.form Q r xs)) η then 1 else 0)
        ≤ (D N)^(-2*B N)+1/16 := by
  filter_upwards [MainPrivateScreenPrice.acquired rh grh,MainPrivateEntropyCost.coefficient η eta,
    MainPrivateGenusLimit.eventualCap eta] with N fields cost genus
  intro n pos deg odd rough F mo ir fd base large sp A u
  letI := MainFivePrivateClasses.quadraticDomain pos
  letI := finiteClasses pos
  let hK:=KalaiOuterAcceptance.scale_covers N
  let mask:=MainFivePrivateClasses.mask A base.form
  have sz:0<N.size.size:=Nat.size_pos.mpr (Nat.size_pos.mpr pos)
  have windowPos (j : Fin 5) : 0<MainPrivateScreenPrice.window N j :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.pow_pos (Nat.mul_pos (by decide : 0<16384) (Nat.pow_pos sz))))
  have costPos : (0:ℝ)<MainPrivateScreenPrice.cost N := Nat.cast_pos.mpr (Nat.mul_pos (by positivity)
    (prod_pos (fun j _ => windowPos j)))
  have costCap := (Real.log_le_iff_le_exp costPos).mp cost
  have mass : exp (-((1077/1375+η)*H N)) ≤ 1/(MainPrivateScreenPrice.cost N:ℝ) := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le costPos costCap
  have size : (MainPrivateSharedClass.torsion (G N)).card = MainPrivateGenusLimit.squareMapCard N := by
    rw [MainPrivateGenusLimit.squareMapCard_eq pos,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x : G N => x^2=1)).symm
  have torPos : (0:ℝ)<MainPrivateGenusLimit.squareMapCard N := Nat.cast_pos.mpr (MainPrivateGenusLimit.squareMapCard_positive pos)
  have gp : exp (-(η*H N))≤1/((MainPrivateSharedClass.torsion (G N)).card:ℝ) := by
    rw [size,exp_neg,←one_div]
    exact one_div_le_one_div_of_le torPos (genus rough)
  apply le_trans (fieldMono u N n _ (fun Q r xs=>if MainFivePhysicalMass.firstHit hK (mask Q r xs) <
    1/(MainPrivateScreenPrice.cost N:ℝ) then 1 else 0) _)
    (fields n (KalaiOuterAcceptance.scale N) hK deg odd rough F mo ir fd base large sp)
  intro Q _ r _ xs
  let S:=represented (mask Q r xs)
  have law:=joint pos hK S
  by_cases low : MainFivePhysicalMass.firstHit hK (mask Q r xs)<1/(MainPrivateScreenPrice.cost N:ℝ)
  · rw [if_pos low]; split <;> norm_num
  · have no : ¬misses pos hK S η := by
      rintro (tooFew|⟨I,hi,tooFew⟩)
      · exact (not_lt_of_ge (gp.trans law.1)) tooFew
      · have sel : 1/(MainPrivateScreenPrice.cost N:ℝ)≤formMass hK S := le_of_not_gt low
        exact (not_lt_of_ge (mass.trans (sel.trans (law.2 I hi)))) tooFew
    rw [if_neg low,if_neg no]

end MainPhysicalPrivateQuota
#print axioms MainPhysicalPrivateQuota.epochInputs
