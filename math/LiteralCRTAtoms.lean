module

public import FairRootIndices
public import FairRootThinning
public import LiteralRootTables

@[expose] public section

/-! Astra 6.2. A completed prime-power table, the actual finite thinning
coin, a local index for each prime, CRT, and the canonical pair filter.
The estimate is independent of the order in the carried prime list. -/
noncomputable section
namespace LiteralCRTAtoms
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open KalaiLocalRootCRT KalaiLocalRootProgram KalaiPhysicalFilter KalaiRootCRT KalaiClassLaw
open KalaiFactoredBits
open scoped Classical

private theorem by_code {N a : ℕ} (x : Reduced N) (ha : a=x.a) :
    ∃! w : ModularRoot (disc N) a,execute (disc N) a w.val=some x := by
  subst a
  letI : NeZero x.a := ⟨x.positive.ne'⟩
  let w : ModularRoot (disc N) x.a := (residueCode x).2
  have center : w.val.valMinAbs=x.r := code_centered x
  refine ⟨w,execute_exact.mpr ⟨rfl,center⟩,?_⟩
  intro v hv
  apply (centered_equiv (disc N) x.a).injective
  apply Subtype.ext
  exact (execute_exact.mp hv).2.trans center.symm

def output (N : ℕ) (ms : List ℕ) (cop : CoprimeChain ms) (v : LocalRoots (disc N) ms) :=
  execute (disc N) (modulus ms) (joinAll (disc N) ms cop v).val

theorem unique_tuple (N : ℕ) (ms : List ℕ) (cop : CoprimeChain ms) (x : Reduced N)
    (leading : modulus ms=x.a) : ∃! v : LocalRoots (disc N) ms,output N ms cop v=some x := by
  obtain ⟨w,hw,uniq⟩:=by_code x leading
  obtain ⟨v,eq⟩:=(joinAll_bijective (disc N) ms cop).2 w
  refine ⟨v,by simpa only [output,eq] using hw,?_⟩
  intro u hu
  apply (joinAll_bijective (disc N) ms cop).1
  exact (uniq _ hu).trans eq.symm

theorem choice_weight (D : ℤ) (b : ℕ) (ms : List ℕ) (c : Tables D ms) (x : LocalRoots D ms) :
    0≤FairRootIndices.weight D b ms ∧
    FiniteKalaiDistortion.good b ^ ms.length * localChoiceWeight D ms ≤ FairRootIndices.weight D b ms ∧
    FairRootIndices.weight D b ms ≤ localChoiceWeight D ms := by
  let g:=FiniteKalaiDistortion.good b
  have gp : 0≤g := (FiniteKalaiDistortion.range_good b).1
  induction ms with
  | nil => simp [FairRootIndices.weight,localChoiceWeight]
  | cons q ms ih =>
    obtain ⟨v,vs⟩:=x
    obtain ⟨i,_⟩:=c.1.exactPick.2 v
    have cp : 0<count D q := c.1.size_eq_count ▸ (Nat.zero_le i.val).trans_lt i.isLt
    obtain ⟨ln,lo,up⟩:=ih c.2 vs
    have ax:=FiniteKalaiDistortion.atom (count D q) b cp
    have inv : 0≤((count D q:ℕ):ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have mass : 0≤cappedIndexMass (count D q) b := (mul_nonneg gp inv).trans ax.1
    have law : 0≤localChoiceWeight D ms := ln.trans up
    refine ⟨mul_nonneg mass ln,?_,mul_le_mul ax.2 up ln inv⟩
    change g^(ms.length+1)*(((count D q:ℕ):ℝ)⁻¹*localChoiceWeight D ms)≤_
    rw [pow_succ]
    calc
      _ = (g*((count D q:ℕ):ℝ)⁻¹)*(g^ms.length*localChoiceWeight D ms) := by ring
      _ ≤ _ := mul_le_mul ax.1 lo (mul_nonneg (pow_nonneg gp _) law) mass

def finish (N b : ℕ) (fs : List PrimePower) (cop : CoprimeChain (moduli fs))
    (c : Tables (disc N) (moduli fs)) : Reader (Option (Reduced N)) :=
  FairRootThinning.after (sizeProduct _ _ c) (4*carriedWeight fs) b
    (mapped (FairRootIndices.selections (disc N) b (moduli fs) c) (fun z=>z.bind (output N _ cop)))

theorem fixed (N b : ℕ) (fs : List PrimePower) (cop : CoprimeChain (moduli fs))
    (c : Tables (disc N) (moduli fs)) (x : Reduced N) (h : modulus (moduli fs)=x.a) :
    (finish N b fs cop c).mean (hit x)=
    (count (disc N) x.a:ℝ)*cappedIndexMass (4*carriedWeight fs) b*
      FairRootIndices.weight (disc N) b (moduli fs) := by
  obtain ⟨v,found,unique⟩:=unique_tuple N _ cop x h
  have pay (z : Option (LocalRoots (disc N) (moduli fs))) :
      hit x (z.bind (output N _ cop))=hit v z := by
    cases z with
    | none=>rfl
    | some u=>
      by_cases yes : u=v
      · subst u;simp [hit,found]
      · have no : output N (moduli fs) cop u≠some x := fun e=>yes (unique u e)
        simp [hit,no,yes]
  have pos : 0<4*carriedWeight fs := by
    rw [carried_weight fs cop,h];exact Nat.mul_pos (by decide) (KalaiRootBound.weight_pos x.positive)
  have under : sizeProduct (disc N) (moduli fs) c≤4*carriedWeight fs := by
    rw [size_product _ _ cop,carried_weight fs cop,h]
    exact KalaiClassLaw.coin_bound (KalaiRootBound.class_root_bound N) x
  rw [finish,FairRootThinning.atom _ _ _ _ pos under,map_mean]
  simp_rw [pay]
  rw [FairRootIndices.atom,size_product _ _ cop,h]

theorem fixed_bounds (N b : ℕ) (fs : List PrimePower) (cop : CoprimeChain (moduli fs))
    (c : Tables (disc N) (moduli fs)) (x : Reduced N) (h : modulus (moduli fs)=x.a) :
    (FiniteKalaiDistortion.good b)^((moduli fs).length+1)/((4*carriedWeight fs:ℕ):ℝ)
        ≤ (finish N b fs cop c).mean (hit x) ∧
    (finish N b fs cop c).mean (hit x)≤1/((4*carriedWeight fs:ℕ):ℝ) := by
  obtain ⟨v,_,_⟩:=unique_tuple N _ cop x h
  let g:=FiniteKalaiDistortion.good b
  let S:=((count (disc N) x.a:ℕ):ℝ)
  let T:=((4*carriedWeight fs:ℕ):ℝ)
  let k:=(moduli fs).length
  have gs : 0≤g := (FiniteKalaiDistortion.range_good b).1
  have sPos : 0<S := Nat.cast_pos.mpr (accepted_count_pos x)
  have dn : 0<4*carriedWeight fs := by
    rw [carried_weight fs cop,h];exact Nat.mul_pos (by decide) (KalaiRootBound.weight_pos x.positive)
  have tPos : 0<T := Nat.cast_pos.mpr dn
  have ix:=FiniteKalaiDistortion.atom _ b dn
  obtain ⟨mass,wl,wh⟩:=choice_weight (disc N) b _ c v
  rw [local_choice_weight _ _ cop,h] at wl wh
  rw [fixed _ _ _ _ _ _ h]
  let M:=cappedIndexMass (4*carriedWeight fs) b
  let Q:=FairRootIndices.weight (disc N) b (moduli fs)
  change g*T⁻¹≤M ∧ M≤T⁻¹ at ix
  change g^k*S⁻¹≤Q at wl
  change Q≤S⁻¹ at wh
  change g^(k+1)/T≤S*M*Q ∧ S*M*Q≤1/T
  have mn:= (mul_nonneg gs (inv_nonneg.mpr tPos.le)).trans ix.1
  constructor
  · calc _ = (S*(g*T⁻¹))*(g^k*S⁻¹) := by rw [pow_succ];field_simp [sPos.ne',tPos.ne'] <;> ring
         _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ix.1 sPos.le) wl
                    (mul_nonneg (pow_nonneg gs _) (inv_nonneg.mpr sPos.le)) (mul_nonneg sPos.le mn)
  · calc _ ≤ (S*T⁻¹)*S⁻¹ := mul_le_mul (mul_le_mul_of_nonneg_left ix.2 sPos.le) wh mass
                                  (mul_nonneg sPos.le (inv_nonneg.mpr tPos.le))
         _ = _ := by field_simp [sPos.ne',tPos.ne'] <;> ring

end LiteralCRTAtoms
set_option linter.hashCommand false in
#print axioms LiteralCRTAtoms.fixed_bounds
