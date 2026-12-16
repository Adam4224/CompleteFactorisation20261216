module

public import DyadicCoefficientDraw
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Data.Nat.Size
public import FairKalaiIndex
import all FairKalaiIndex

@[expose] public section

/-! Read the actual dyadic Gaussian coefficient tape left to right.
Each valid rank has the exact dyadic acceptance numerator in the setup law. -/
noncomputable section
namespace RoughDyadicCoefficientCursor
open FairStoppedSuffix FairStoppedSuffix.Reader KalaiExactCoin
open Finset DyadicCoefficientDraw FiniteGaussianCost
open scoped Classical BigOperators
open private parts from FairKalaiIndex

def rankWidth (σ j : ℕ) := (2*radius σ j).size

def addressed (σ j i : ℕ) : ℤ := (i:ℤ)-(radius σ j:ℤ)

def trialReader (σ j : ℕ) : Reader (Option ℤ) :=
  (FairKalaiIndex.word (rankWidth σ j)).bind fun a=>
    let i := value (rankWidth σ j) a
    if i<2*radius σ j+1 then
      let z := addressed σ j i
      (FairKalaiIndex.word (bits j)).bind fun b=>
        .done (if value (bits j) b<coins σ j z then some z else none)
    else .done none

def trialCursor (σ j : ℕ) (w : List Bool) : Option (Option ℤ×List Bool) :=
  (readWord (rankWidth σ j) w).bind fun (a,tail)=>
    let i := value (rankWidth σ j) a
    if i<2*radius σ j+1 then
      let z := addressed σ j i
      (readWord (bits j) tail).map fun (b,last)=>
        ((if value (bits j) b<coins σ j z then some z else none),last)
    else some (none,tail)

theorem trial_read (σ j : ℕ) (w : List Bool) : (trialReader σ j).read w=trialCursor σ j w := by
  rw [trialReader,execute_bind,FairKalaiIndex.word_read,trialCursor]
  cases h : readWord (rankWidth σ j) w with
  | none => rfl
  | some pair =>
    obtain ⟨a,tail⟩ := pair
    by_cases inside : value (rankWidth σ j) a<2*radius σ j+1
    · simp only [Option.bind_some,inside,if_true,execute_bind,FairKalaiIndex.word_read]
      cases readWord (bits j) tail with
      | none => rfl
      | some pair => cases pair; rfl
    · simp only [Option.bind_some,inside,if_false,Reader.read]

private theorem rank_mem (σ j i : ℕ) (hi : i<2*radius σ j+1) :
    addressed σ j i∈points σ j := by
  unfold points addressed
  exact mem_Icc.mpr (by omega)

private def rankEquiv (σ j : ℕ) : Fin (2*radius σ j+1) ≃ ↥(points σ j) where
  toFun i := ⟨addressed σ j i.val,rank_mem σ j i.val i.isLt⟩
  invFun z := ⟨(z.val+(radius σ j:ℤ)).toNat,by
    have hz := mem_Icc.mp z.property
    have nonneg : 0≤z.val+(radius σ j:ℤ) := by omega
    have cast := Int.toNat_of_nonneg nonneg
    omega⟩
  left_inv i := by
    apply Fin.ext
    change ((i.val:ℤ)-(radius σ j:ℤ)+(radius σ j:ℤ)).toNat=i.val
    rw [sub_add_cancel,Int.toNat_natCast]
  right_inv z := by
    apply Subtype.ext
    have hz := mem_Icc.mp z.property
    change (((z.val+(radius σ j:ℤ)).toNat:ℕ):ℤ)-(radius σ j:ℤ)=z.val
    rw [Int.toNat_of_nonneg (by omega : 0≤z.val+(radius σ j:ℤ))]
    omega

private theorem sum_addressed (σ j : ℕ) (f : ℤ→ℝ) :
    (∑ i∈range (2*radius σ j+1),f (addressed σ j i))=∑ z∈points σ j,f z := by
  rw [←Fin.sum_univ_eq_sum_range]
  trans ∑ z : ↥(points σ j),f z.val
  · exact Fintype.sum_equiv (rankEquiv σ j) _ _ (fun _=>rfl)
  · rw [Finset.univ_eq_attach]
    exact Finset.sum_attach _ _

private theorem card_points (σ j : ℕ) : (points σ j).card=2*radius σ j+1 := by
  have c := Fintype.card_congr (rankEquiv σ j)
  rw [Fintype.card_fin,Fintype.card_coe] at c
  exact c.symm

private theorem coin_cap (σ j : ℕ) (positive : 0<σ) (z : ℤ) (hz : z∈points σ j) :
    coins σ j z≤2^bits j := by
  have low := sub_nonneg.mp (weights positive hz).2.1
  have top : GaussianFibres.gaussian σ z≤1 := by
    unfold GaussianFibres.gaussian
    rw [Real.exp_le_one_iff,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg ((z:ℝ)/σ)))
  have cap : (weight σ j z:ℚ)≤1 := by exact_mod_cast low.trans top
  unfold weight at cap
  have den : (0:ℚ)<2^bits j := by positivity
  have h := (div_le_iff₀ den).mp cap
  exact_mod_cast (by simpa only [one_mul] using h : (coins σ j z:ℚ)≤(2:ℚ)^bits j)

private theorem threshold (k C : ℕ) (cap : C≤2^k) (win miss : ℝ) :
    (FairKalaiIndex.word k).mean (fun w=>if value k w<C then win else miss)=
      ((C:ℝ)/(2:ℝ)^k)*win+(1-(C:ℝ)/(2:ℝ)^k)*miss := by
  rw [FairKalaiIndex.numbers k (fun x=>if x<C then win else miss)]
  rw [parts cap (fun _=>win) miss]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub cap,Nat.cast_pow,Nat.cast_ofNat]
  have nz : (2:ℝ)^k≠0 := by positivity
  field_simp [nz]

theorem trial_mean (σ j : ℕ) (positive : 0<σ) (f : Option ℤ→ℝ) :
    (trialReader σ j).mean f=
      (∑ z∈points σ j,(weight σ j z:ℝ)*f (some z))/(proposalSize σ j:ℝ)+
      (1-(∑ z∈points σ j,(weight σ j z:ℝ))/(proposalSize σ j:ℝ))*f none := by
  let R := radius σ j
  let V (z : ℤ) := (weight σ j z:ℝ)*f (some z)+(1-(weight σ j z:ℝ))*f none
  let payoff (i : ℕ) := if i<2*R+1 then V (addressed σ j i) else f none
  have point (w : Word (rankWidth σ j)) :
      (if value (rankWidth σ j) w<2*R+1 then
        (FairKalaiIndex.word (bits j)).bind (fun b=>.done
          (if value (bits j) b<coins σ j (addressed σ j (value (rankWidth σ j) w))
          then some (addressed σ j (value (rankWidth σ j) w)) else none))
        else .done none).mean f=payoff (value (rankWidth σ j) w) := by
    by_cases active : value (rankWidth σ j) w<2*R+1
    · rw [if_pos active,mean_bind]
      let z := addressed σ j (value (rankWidth σ j) w)
      have cap := coin_cap σ j positive z (rank_mem σ j _ active)
      have h := threshold (bits j) (coins σ j z) cap (f (some z)) (f none)
      have test (b : Word (bits j)) :
          f (if value (bits j) b<coins σ j z then some z else none)=
          if value (bits j) b<coins σ j z then f (some z) else f none := by
        split <;> rfl
      change (FairKalaiIndex.word (bits j)).mean
        (fun b => f (if value (bits j) b<coins σ j z then some z else none)) = _
      calc
        _ = (FairKalaiIndex.word (bits j)).mean
            (fun b => if value (bits j) b<coins σ j z then f (some z) else f none) :=
          congrArg (FairKalaiIndex.word (bits j)).mean (funext test)
        _ = _ := by
          simpa only [payoff,if_pos active,V,weight,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
            Rat.cast_ofNat] using h
    · simp only [if_neg active,payoff,Reader.mean]
  have mean_eq : (trialReader σ j).mean f =
      (FairKalaiIndex.word (rankWidth σ j)).mean (fun w => payoff (value (rankWidth σ j) w)) :=
    (mean_bind _ _ f).trans (congrArg (FairKalaiIndex.word (rankWidth σ j)).mean (funext point))
  rw [mean_eq]
  rw [FairKalaiIndex.numbers]
  dsimp only [payoff]
  have cap : 2*R+1≤2^rankWidth σ j := Nat.lt_size_self (2*R)
  rw [parts cap (fun i=>V (addressed σ j i)) (f none)]
  rw [sum_addressed]
  have sumV : (∑ z∈points σ j,V z)=
      (∑ z∈points σ j,(weight σ j z:ℝ)*f (some z))+
      ((2*R+1:ℝ)-∑ z∈points σ j,(weight σ j z:ℝ))*f none := by
    simp only [V,sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
      card_points,mul_one]
    push_cast; rfl
  rw [sumV,Nat.cast_sub cap]
  simp only [proposalSize,rankWidth,Nat.cast_pow,Nat.cast_ofNat]
  push_cast
  have nz : (2:ℝ)^(2*radius σ j).size≠0 := by positivity
  field_simp [nz]
  all_goals ring

def scalarReader (σ j : ℕ) : ℕ→Reader (Option ℤ)
  | 0 => .done none
  | k+1 => (trialReader σ j).bind fun a=>a.elim (scalarReader σ j k) (fun z=>.done (some z))

def scalarCursor (σ j : ℕ) : ℕ→List Bool→Option (Option ℤ×List Bool)
  | 0,w => some (none,w)
  | k+1,w => (trialCursor σ j w).bind fun (a,tail)=>
      a.elim (scalarCursor σ j k tail) (fun z=>some (some z,tail))

theorem scalar_read (σ j k : ℕ) (w : List Bool) : (scalarReader σ j k).read w=scalarCursor σ j k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [scalarReader,execute_bind,trial_read,scalarCursor]
    cases trialCursor σ j w with
    | none => rfl
    | some result =>
      obtain ⟨a,tail⟩ := result
      cases a
      · exact ih tail
      · rfl

theorem scalar_mean (σ j k : ℕ) (positive : 0<σ) (f : Option ℤ→ℝ) :
    (scalarReader σ j k).mean f=
      SamplerTransfer.draw (points σ j) (fun z=>(weight σ j z:ℝ)) (proposalSize σ j) k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scalarReader,mean_bind,trial_mean σ j positive]
    simp only [Option.elim_some,Option.elim_none,Reader.mean,SamplerTransfer.draw,
      BoundedGaussian.trial,ih]

def vectorReader (σ j : ℕ) : ℕ→Reader (List (Option ℤ))
  | 0 => .done []
  | d+1 => (scalarReader σ j (j^24)).bind fun z=>
      (vectorReader σ j d).bind fun zs=>.done (z::zs)

def run (σ j : ℕ) : ℕ→List Bool→Option (List (Option ℤ)×List Bool)
  | 0,w => some ([],w)
  | d+1,w => (scalarCursor σ j (j^24) w).bind fun (z,tail)=>
      (run σ j d tail).map fun (zs,last)=>(z::zs,last)

theorem read_eq (σ j d : ℕ) (w : List Bool) : (vectorReader σ j d).read w=run σ j d w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    rw [vectorReader,execute_bind,scalar_read,run]
    cases scalarCursor σ j (j^24) w with
    | none => rfl
    | some out =>
      obtain ⟨z,tail⟩ := out
      simp only [Option.bind_some,execute_bind,ih]
      cases run σ j d tail with
      | none => rfl
      | some pair => cases pair; rfl

theorem mean_eq (σ j d : ℕ) (positive : 0<σ) (f : List (Option ℤ)→ℝ) :
    (vectorReader σ j d).mean f=DyadicCoefficientDraw.tape σ j d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp only [vectorReader,mean_bind,Reader.mean,ih,DyadicCoefficientDraw.tape,
      SamplerTransfer.vector,scalar_mean σ j _ positive]

end RoughDyadicCoefficientCursor

set_option linter.hashCommand false in
#print axioms RoughDyadicCoefficientCursor.trial_mean
set_option linter.hashCommand false in
#print axioms RoughDyadicCoefficientCursor.read_eq
set_option linter.hashCommand false in
#print axioms RoughDyadicCoefficientCursor.mean_eq
