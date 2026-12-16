module

public import MainFiveSplitNative
public import PrivateWindowMinimum
public import BinaryPhysicalBase

@[expose] public section

/-! Astra 6.2. Transfer of the original single-field bound to the actual
private sampler's set of reduced forms, including its exact first-hit mass. -/
noncomputable section
namespace MainFivePrivateClasses
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization FifthOwnRationalPopulation
open MainRoutedSchedule MainActualRecursiveMass MainActualRecursiveTree MainTopRecursiveInterface
open PrivateWindowPopulations PrivateWindowMinimum KalaiClassLaw
open FifthCleanOctaves (onField fieldMono)
open scoped Classical BigOperators Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

def mask {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (xs : List (Option ℤ)) :
    PrivateWindowPopulations.Mask N :=
  fun i => if i.1.val<3 then MainFiveSplitNative.earlyMask A i.1 Q r xs
    else fun p=>MainTopRecursiveClean.fails (failedTree A N.size.size (firstBits N)) N n p Q r f xs

theorem quadraticDomain {N : ℕ} (pos : 0<N) : IsDomain (Zsqrtd (disc N)) := by
  have d : disc N < 0 := neg_neg_of_pos (mul_pos (by norm_num) (Int.natCast_pos.mpr pos))
  letI : NoZeroDivisors (Zsqrtd (disc N)) := ⟨by
    intro x y h
    have eq := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at eq
    exact (mul_eq_zero.mp eq).imp ((Zsqrtd.norm_eq_zero_iff d x).mp) ((Zsqrtd.norm_eq_zero_iff d y).mp)⟩
  exact NoZeroDivisors.to_isDomain _

theorem supply (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),(deg : n+2=mainDegree N) → Odd N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (mo : F.Monic) (ir : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A:=asInternal deg mo ir fd base
      let u:=originalSampler N large sp
      onField u N n (fun Q r xs=>if (represented (mask A base.form Q r xs)).card <
          choices (@capacity N) then 1 else 0) ≤ (D N)^(-2*B N)+1/16 := by
  filter_upwards [MainFiveSplitNative.allWindows rh grh,PrivateWindowMinimum.covered,eventually_gt_atTop (0:ℕ)] with N all count pos
  letI := quadraticDomain pos
  intro n deg odd rough F mo ir fd base large sp A u
  let bad:=failedTree A N.size.size (firstBits N)
  apply le_trans (fieldMono u N n _ (fun Q r xs=>if MainFiveSplit.short N
    (MainFiveSplitNative.earlyMask A) bad base.form Q r xs then 1 else 0) _)
    (all n deg odd rough F mo ir fd base large sp)
  intro Q _ r _ xs
  by_cases short : MainFiveSplit.short N (MainFiveSplitNative.earlyMask A) bad base.form Q r xs
  · rw [if_pos short]
    split <;> norm_num
  · have bands (i : Bin N) : (MainRoutedRational.lowEdge (expn i):ℝ)/
          (16*log (2*(MainRoutedRational.lowEdge (expn i):ℝ)))≤(usable (mask A base.form Q r xs) i).card :=
      le_of_not_gt (fun h => short ⟨i.1,i.2.val,i.2.property,h⟩)
    rw [if_neg short,if_neg (not_lt.mpr (count (mask A base.form Q r xs) bands))]

end MainFivePrivateClasses
#print axioms MainFivePrivateClasses.supply
