module

public import LiteralCRTAtoms

@[expose] public section

/-! Astra 6.2. The complete bounded root phase on the actual fair suffix.
Its probability bounds hold simultaneously for every canonical reduced pair. -/
noncomputable section
namespace LiteralRootPhase
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open KalaiLocalRootCRT KalaiPhysicalFilter KalaiRootCRT KalaiClassLaw LiteralCRTAtoms

def length_eq (fs : List PrimePower) : (moduli fs).length=fs.length := by
  induction fs with
  | nil=>rfl
  | cons _ fs ih=>simp [moduli,ih]

private theorem other (N b : ℕ) (fs : List PrimePower) (cop : CoprimeChain (moduli fs))
    (hi : modulus (moduli fs)≤cap N) (c : Tables (disc N) (moduli fs)) (x : Reduced N)
    (ne : modulus (moduli fs)≠x.a) : (finish N b fs cop c).mean (hit x)=0 := by
  have pos:=modulus_positive fs
  have dn : 0<4*carriedWeight fs := by
    rw [carried_weight fs cop];exact Nat.mul_pos (by decide) (KalaiRootBound.weight_pos pos)
  have under : sizeProduct (disc N) (moduli fs) c≤4*carriedWeight fs := by
    rw [size_product _ _ cop,carried_weight fs cop]
    exact KalaiRootBound.class_root_bound N _ pos hi
  have pay (z : Option (LocalRoots (disc N) (moduli fs))) :
      hit x (z.bind (output N _ cop))=0 := by
    cases z with
    | none=>simp [hit]
    | some v=>
      have nope : output N (moduli fs) cop v≠some x := fun e=>ne (execute_exact.mp e).1
      simp [hit,nope]
  rw [finish,FairRootThinning.atom _ _ _ _ dn under,map_mean]
  simp only [pay,mean_const,mul_zero]

def debit (b t n : ℕ) : ℝ :=
  LiteralRootTables.chance b t^n * FiniteKalaiDistortion.good b^(n+1)

theorem debit_nonneg (b t n : ℕ) : 0≤debit b t n :=
  mul_nonneg (pow_nonneg (LiteralRootTables.chance_bounds b t).1 _) (pow_nonneg (FiniteKalaiDistortion.range_good b).1 _)

private theorem mono (r : Reader α) (f g : α→ℝ) (h : ∀x,f x≤g x) : r.mean f≤r.mean g := by
  induction r with
  | done z=>exact h z
  | draw l u hl hu=> exact div_le_div_of_nonneg_right (add_le_add hl hu) (by norm_num)

private theorem multiply (r : Reader (Option α)) (f : α→Reader (Option β)) (x : β)
    (l u : ℝ) (bounds : ∀a,l≤(f a).mean (hit x) ∧ (f a).mean (hit x)≤u) :
    let entire:=r.bind fun z=>z.elim (.done none) f
    r.mean live*l≤entire.mean (hit x) ∧ entire.mean (hit x)≤r.mean live*u := by
  dsimp only
  rw [mean_bind,←mean_mul,←mean_mul]
  constructor
  · apply mono;intro z;cases z with
    | none=>simp [live,hit,mean]
    | some a=>simpa [live] using (bounds a).1
  · apply mono;intro z;cases z with
    | none=>simp [live,hit,mean]
    | some a=>simpa [live] using (bounds a).2

theorem native (N b t : ℕ) (fs : List PrimePower) (cop : CoprimeChain (moduli fs)) :
    ∃r, fits r (KalaiLocalRootCRT.run N fs cop b t) ∧ ∀x : Reduced N,
      let u : ℝ := if modulus (moduli fs)=x.a then 1/((4*carriedWeight fs:ℕ):ℝ) else 0
      debit b t fs.length*u ≤ r.mean (hit x) ∧ r.mean (hit x)≤u := by
  classical
  by_cases hi : modulus (moduli fs)≤cap N
  · let D:=disc N
    let ms:=moduli fs
    obtain ⟨r,first,pl⟩:=LiteralRootTables.all D b t fs
    let f:=finish N b fs cop
    let k : Tables D ms→Cursor (Option (Reduced N)) := fun c=>
      FairRootThinning.physical (sizeProduct D ms c) (4*carriedWeight fs) b
        (fun w=>((chooseAll b ms c w).1.bind (output N ms cop),(chooseAll b ms c w).2))
    have more (c : Tables D ms) : fits (f c) (k c) :=
      FairRootThinning.next (map_fits (FairRootIndices.native D b ms c) (fun z=>z.bind (output N ms cop))) _ _ _
    let full:=r.bind fun z=>z.elim (.done none) f
    refine ⟨full,?_,fun x=>?_⟩
    · have eq : KalaiLocalRootCRT.run N fs cop b t =
          chain (prepareAll D b t fs) (fun z=>z.elim (pureValue none) k) := by
        funext w
        cases h : prepareAll D b t fs w with
        | mk z rest =>
          cases z with
          | none => simp only [KalaiLocalRootCRT.run,if_pos hi,show prepareAll (disc N) b t fs w=(none,rest) from h,chain,h,Option.elim,pureValue]
          | some c =>
            change (if _ then _ else _) = _
            simp only [KalaiLocalRootCRT.run,hi,if_pos,show prepareAll (disc N) b t fs w=(some c,rest) from h,
              chain,h,Option.elim,k,FairRootThinning.physical,D,ms,output]
            rfl
      rw [eq]
      apply bind_fits r _ first
      intro z;cases z with
      | none=>exact pure_fits _
      | some c=>exact more c
    · dsimp only
      by_cases lead : modulus ms=x.a
      · simp only [show modulus (moduli fs)=x.a from lead,if_pos]
        have B:=multiply r f x _ _ (fun c=>fixed_bounds N b fs cop c x lead)
        rw [length_eq] at B
        have T : 0≤((4*carriedWeight fs:ℕ):ℝ) := Nat.cast_nonneg _
        have nonneg:=div_nonneg (pow_nonneg (FiniteKalaiDistortion.range_good b).1 (fs.length+1)) T
        constructor
        · calc _ = LiteralRootTables.chance b t^fs.length*
                (FiniteKalaiDistortion.good b^(fs.length+1)/((4*carriedWeight fs:ℕ):ℝ)) := by unfold debit;ring
               _ ≤ _ := (mul_le_mul_of_nonneg_right pl nonneg).trans B.1
        · exact B.2.trans ((mul_le_mul_of_nonneg_right (FairTonelliSearch.bounds r).2 (div_nonneg zero_le_one T)).trans_eq (one_mul _))
      · simp only [show modulus (moduli fs)≠x.a from lead,if_neg,if_false,mul_zero]
        have B:=multiply r f x 0 0 (fun c=>by rw [show (f c).mean (hit x)=0 from other N b fs cop hi c x lead];exact ⟨le_rfl,le_rfl⟩)
        simpa only [mul_zero] using B
  · refine ⟨.done none,⟨0,fun w _=>by simp only [KalaiLocalRootCRT.run,if_neg hi,Reader.read]⟩,fun x=>?_⟩
    have ne : modulus (moduli fs)≠x.a := by
      intro eq
      exact hi (eq ▸ Nat.le_sqrt.mpr (by simpa [pow_two] using x.leading_square_bound))
    simp only [if_neg ne,mean,show hit x none=0 from by simp [hit],mul_zero,le_refl,and_self]

end LiteralRootPhase
set_option linter.hashCommand false in
#print axioms LiteralRootPhase.native
