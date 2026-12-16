module

public import AuxiliaryPhysicalTapeSupport
public import Batteries.Tactic.OpenPrivate
public import PhysicalPublicPolynomial
public import GuardedPublicDependency
import all OriginalFiniteCoefficientLaw

@[expose] public section

/-! Astra 6.2. Original coefficient-tape exhaustion and global-zero
derivative rejection, with proper-factor returns taken as successes. -/
noncomputable section
namespace AuxiliaryGaussianSetupGuard
open Finset Real Polynomial FiniteGaussianCost FiniteExpectation
open SamplerTransfer OriginalFieldLaw OriginalFiniteCoefficientLaw
open PublicAnchorGuards
open scoped Classical BigOperators
open private pushMean from OriginalFiniteCoefficientLaw
open OriginalFiniteCoefficientLaw (attemptMean)
set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

def hit (σ j N : ℕ) (base : ℤ[X]) (tailPoly : List (Option ℤ)→ℤ[X])
    (r Q : ℤ) : List (Option ℤ)→Prop
  | some s::tail => s∈points σ j ∧ derivativeSample N base (tailPoly tail) r Q s=0
  | _ => False

def headTest (σ j N : ℕ) (base tail : ℤ[X]) (r Q : ℤ) : Option ℤ→ℝ
  | none => 0
  | some s => if s∈points σ j ∧ derivativeSample N base tail r Q s=0 then 1 else 0

private theorem headTestBound (σ j N : ℕ) (base tail : ℤ[X]) (r Q : ℤ) :
    Test (headTest σ j N base tail r Q) := by
  intro z
  cases z with
  | none => exact ⟨le_rfl,zero_le_one⟩
  | some s => simp only [headTest]; split <;> norm_num

private theorem idealHead {σ j N : ℕ} (sp : 0<σ) (base tail : ℤ[X]) (r Q : ℤ)
    (width : ∀x∈points σ j,∀y∈points σ j,(x-y).natAbs<N)
    (hQ : IsUnit (Q : ZMod N)) (h2 : IsUnit (2 : ZMod N)) :
    ideal (σ:ℝ) (headTest σ j N base tail r Q)≤3/(σ:ℝ) := by
  let B := (points σ j).filter (fun s=>derivativeSample N base tail r Q s=0)
  have s1 : 1≤(σ:ℝ) := Nat.one_le_cast.mpr sp
  have hp : 0<(σ:ℝ) := Nat.cast_pos.mpr sp
  have tot := (BoundedGaussian.coarseTotal s1).1
  have totPos : 0<RootLikelihood.total (σ:ℝ) := by linarith only [tot,hp]
  have raw : idealRaw (σ:ℝ) (headTest σ j N base tail r Q)=
      ∑s∈B,GaussianFibres.gaussian σ s := by
    unfold idealRaw
    calc
      _ = ∑' s : ℤ, if s∈B then GaussianFibres.gaussian σ s else 0 := by
        apply tsum_congr
        intro s
        by_cases good : s∈B
        · rw [if_pos good]
          change GaussianFibres.gaussian σ s*(if s∈points σ j ∧ derivativeSample N base tail r Q s=0
            then 1 else 0)=_
          rw [if_pos (mem_filter.mp good),mul_one]
        · rw [if_neg good]
          change GaussianFibres.gaussian σ s*(if s∈points σ j ∧ derivativeSample N base tail r Q s=0
            then 1 else 0)=_
          rw [if_neg (fun h=>good (mem_filter.mpr h)),mul_zero]
      _ = _ := (tsum_eq_sum (s:=B) (fun s hs=>if_neg hs)).trans
        (sum_congr rfl (fun s hs=>if_pos hs))
  have max1 (s : ℤ) : GaussianFibres.gaussian σ s≤1 := by
    apply exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  have one := derivative_zero_mass base tail r Q (points σ j) width hQ h2
    (fun s : ℤ=>GaussianFibres.gaussian σ s) 1 zero_le_one (fun s _=>max1 s)
  unfold ideal
  rw [raw]
  exact ((div_le_div_of_nonneg_right one totPos.le).trans
    (one_div_le_one_div_of_le (by linarith only [hp] : 0<(σ:ℝ)/3) tot)).trans_eq (by ring)

private theorem headMean {σ j : ℕ} (sp : 0<σ) (jp : 0<j) (f : Option ℤ→ℝ) :
    (coordinate σ j sp jp).mean f=DyadicCoefficientDraw.tape σ j 1 (fun xs=>f (xs.headD none)) := by
  exact attemptMean σ j (j^24) f

theorem finiteHead {σ j N : ℕ} (sp : 0<σ) (j64 : 64≤j) (base tail : ℤ[X]) (r Q : ℤ)
    (width : ∀x∈points σ j,∀y∈points σ j,(x-y).natAbs<N)
    (hQ : IsUnit (Q : ZMod N)) (h2 : IsUnit (2 : ZMod N)) :
    (coordinate σ j sp (by omega)).mean (headTest σ j N base tail r Q)≤
      3/(σ:ℝ)+exp (-(j:ℝ)^10) := by
  let f := headTest σ j N base tail r Q
  have test := headTestBound σ j N base tail r Q
  have hi := idealHead sp base tail r Q width hQ h2
  have tv := DyadicCoefficientDraw.original j σ 1 j64 sp (by omega) (fun xs=>f (xs.headD none))
    (fun xs=>test (xs.headD none))
  rw [←headMean sp (by omega : 0<j) f] at tv
  change |(coordinate σ j sp (by omega)).mean f-ideal (σ:ℝ) f|≤exp (-(j:ℝ)^10) at tv
  exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) tv)).trans
    (by linarith only [hi])

private theorem splitTail {σ j : ℕ} (sp : 0<σ) (jp : 0<j) (d : ℕ) (f : List (Option ℤ)→ℝ) :
    DyadicCoefficientDraw.tape σ j (d+1) f=
      (vectors σ j sp jp d).mean (fun xs=>(coordinate σ j sp jp).mean (fun z=>f (z::xs))) := by
  rw [←OriginalFiniteCoefficientLaw.original σ j sp jp (d+1),vectors,pushMean,jointMean]
  exact Law.swap _ _ (fun z xs=>f (z::xs))

theorem derivative {σ j N : ℕ} (sp : 0<σ) (j64 : 64≤j) (m : ℕ)
    (base : ℤ[X]) (tailPoly : List (Option ℤ)→ℤ[X]) (r Q : ℤ)
    (width : ∀x∈points σ j,∀y∈points σ j,(x-y).natAbs<N)
    (hQ : IsUnit (Q : ZMod N)) (h2 : IsUnit (2 : ZMod N)) :
    DyadicCoefficientDraw.tape σ j (m+1) (fun xs=>if hit σ j N base tailPoly r Q xs then (1:ℝ) else 0)≤
      3/(σ:ℝ)+exp (-(j:ℝ)^10) := by
  let jp : 0<j := by omega
  rw [splitTail sp jp m]
  have cap (tail : List (Option ℤ)) :
      (coordinate σ j sp jp).mean (fun z=>if hit σ j N base tailPoly r Q (z::tail) then (1:ℝ) else 0)≤
        3/(σ:ℝ)+exp (-(j:ℝ)^10) := by
    have matchTest : (fun z=>if hit σ j N base tailPoly r Q (z::tail) then (1:ℝ) else 0)=
        headTest σ j N base (tailPoly tail) r Q := by
      funext z
      cases z with
      | none => exact if_neg (by simp [hit])
      | some s =>
        by_cases good : s∈points σ j ∧ derivativeSample N base (tailPoly tail) r Q s=0 <;>
          simp only [hit,headTest,good,if_true,if_false]
    rw [matchTest]
    exact finiteHead sp j64 base (tailPoly tail) r Q width hQ h2
  exact ((vectors σ j sp jp m).mono (fun xs _=>cap xs)).trans_eq (Law.mean_const _ _)

private theorem idealNoExhaustion (σ : ℝ) (m : ℕ) (g : List (Option ℤ)→ℝ)
    (zero : ∀xs,none∉xs → g xs=0) : SamplerTransfer.vector (ideal σ) m g=0 := by
  induction m generalizing g with
  | zero => exact zero [] (by simp)
  | succ m ih =>
    change (∑' s : ℤ,GaussianFibres.gaussian σ s *
      SamplerTransfer.vector (ideal σ) m (fun xs=>g (some s::xs)))/RootLikelihood.total σ=0
    have h (s : ℤ) : SamplerTransfer.vector (ideal σ) m (fun xs=>g (some s::xs))=0 :=
      ih _ (fun xs hx=>zero _ (by simp [hx]))
    simp only [h,mul_zero,tsum_zero,zero_div]

theorem exhaustion {σ j : ℕ} (sp : 0<σ) (j64 : 64≤j) (m : ℕ) (mj : m≤j) :
    DyadicCoefficientDraw.tape σ j m (fun xs=>if none∈xs then (1:ℝ) else 0)≤
      exp (-(j:ℝ)^10) := by
  let f := fun xs : List (Option ℤ)=>if none∈xs then (1:ℝ) else 0
  have choice : ∀xs,0≤f xs ∧ f xs≤1 := by intro xs; dsimp only [f]; split <;> norm_num
  have tv := DyadicCoefficientDraw.original j σ m j64 sp mj f choice
  rw [idealNoExhaustion (σ:ℝ) m f (fun xs no=>if_neg no),sub_zero] at tv
  exact (le_abs_self _).trans tv

theorem original {σ j N : ℕ} (sp : 0<σ) (j64 : 64≤j) (m : ℕ) (mj : m+1≤j)
    (base : ℤ[X]) (tailPoly : List (Option ℤ)→ℤ[X]) (r Q : ℤ)
    (width : ∀x∈points σ j,∀y∈points σ j,(x-y).natAbs<N)
    (hQ : IsUnit (Q : ZMod N)) (h2 : IsUnit (2 : ZMod N)) :
    DyadicCoefficientDraw.tape σ j (m+1)
      (fun xs=>if none∈xs ∨ hit σ j N base tailPoly r Q xs then (1:ℝ) else 0)≤
      3/(σ:ℝ)+2*exp (-(j:ℝ)^10) := by
  let jp : 0<j := by omega
  have both : DyadicCoefficientDraw.tape σ j (m+1)
      (fun xs=>if none∈xs ∨ hit σ j N base tailPoly r Q xs then (1:ℝ) else 0)≤
      DyadicCoefficientDraw.tape σ j (m+1) (fun xs=>if none∈xs then (1:ℝ) else 0)+
      DyadicCoefficientDraw.tape σ j (m+1)
        (fun xs=>if hit σ j N base tailPoly r Q xs then (1:ℝ) else 0) := by
    rw [←OriginalFiniteCoefficientLaw.original σ j sp jp,←OriginalFiniteCoefficientLaw.original σ j sp jp,
      ←OriginalFiniteCoefficientLaw.original σ j sp jp,←Law.mean_add]
    apply Law.mono
    intro xs _
    by_cases lost : none∈xs <;> by_cases zero : hit σ j N base tailPoly r Q xs <;>
      simp [lost,zero]
  have e := exhaustion sp j64 (m+1) mj
  have deriv := derivative sp j64 m base tailPoly r Q width hQ h2
  refine both.trans ((add_le_add e deriv).trans_eq ?_)
  ring

end AuxiliaryGaussianSetupGuard
#print axioms AuxiliaryGaussianSetupGuard.derivative
#print axioms AuxiliaryGaussianSetupGuard.exhaustion
#print axioms AuxiliaryGaussianSetupGuard.original
