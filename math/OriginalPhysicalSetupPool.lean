module

public import PhysicalFieldSetup
public import PhysicalBinarySeed
public import OriginalAuxiliaryPool
public import MainPrivateEntropyCost
import all MainPrivateEntropyCost
import all OriginalAuxiliaryPool

@[expose] public section

/-! Astra 6.2. The one original main slot and the complete original
auxiliary tuple pass their exact physical setup before probes, or
return a verified divisor, outside the stated original-law debit. -/
noncomputable section
namespace OriginalPhysicalSetupPool
open Filter Finset Real
open FieldIncidences (Form)
open IntegerInputScales ActualFieldDegree FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation FifthWindowCase
open FifthIncomingNormalization (M)
open AuxiliaryPrintedScales AuxiliaryPrintedProfile
open OriginalAuxiliaryPool
open MainInternalChildLoop (Outcome)
open MainParentChildIncidences (tapeForm)
open PrivateVirtualUniform (indicator indicator_nonneg)
open MainExecutedCoefficientSupport (Allowed vectorOnSupport supportedOfReads)
open FiniteExpectation
open scoped Classical Topology
open private one_mono one_const from OriginalAuxiliaryPool
open private normalizedSize from MainPrivateEntropyCost
set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

/-- An earlier proper factor stops the setup just as in the public program. -/
def auxRun {N m : ℕ} (step : FieldDraw→Outcome N (Form (m+2))) :
    List FieldDraw→Outcome N (List (Form (m+2)))
  | [] => .row []
  | a::as =>
    match step a with
    | .failed => .failed
    | .factor d h => .factor d h
    | .row f =>
      match auxRun step as with
      | .failed => .failed
      | .factor d h => .factor d h
      | .row fs => .row (f::fs)

def execute {N n m : ℕ} (main : FieldDraw→Outcome N (Form (n+2)))
    (aux : FieldDraw→Outcome N (Form (m+2))) (a : FieldDraw) (as : List FieldDraw) :
    Outcome N (Form (n+2)×List (Form (m+2))) :=
  match main a with
  | .failed => .failed
  | .factor d h => .factor d h
  | .row f =>
    match auxRun aux as with
    | .failed => .failed
    | .factor d h => .factor d h
    | .row fs => .row (f,fs)

private theorem auxFailed {N m : ℕ} (step : FieldDraw→Outcome N (Form (m+2))) :
    ∀as,(auxRun step as).failedFlag=true → ∃x∈as,(step x).failedFlag=true := by
  intro as
  induction as with
  | nil => simp [auxRun,Outcome.failedFlag]
  | cons a as ih =>
    intro failed
    cases run : step a with
    | failed => exact ⟨a,List.mem_cons_self ..,by simp only [run,Outcome.failedFlag]⟩
    | factor d h => simp [auxRun,run,Outcome.failedFlag] at failed
    | row f =>
      have rest : (auxRun step as).failedFlag=true := by
        cases e : auxRun step as <;> simp [auxRun,run,e,Outcome.failedFlag] at failed ⊢
      obtain ⟨x,hx,yes⟩ := ih rest
      exact ⟨x,List.mem_cons_of_mem _ hx,yes⟩

theorem failureUnion {N n m : ℕ} (main : FieldDraw→Outcome N (Form (n+2)))
    (aux : FieldDraw→Outcome N (Form (m+2))) (a : FieldDraw) (as : List FieldDraw)
    (fail : (execute main aux a as).failedFlag=true) :
    (main a).failedFlag=true ∨ ∃x∈as,(aux x).failedFlag=true := by
  cases run : main a with
  | failed => exact Or.inl (by simp only [run,Outcome.failedFlag])
  | factor d h => simp [execute,run,Outcome.failedFlag] at fail
  | row f =>
    apply Or.inr
    apply auxFailed
    cases e : auxRun aux as <;> simp [execute,run,e,Outcome.failedFlag] at fail ⊢

private theorem auxReturned {N m : ℕ} (step : FieldDraw→Outcome N (Form (m+2))) :
    ∀as (fs : List (Form (m+2))),auxRun step as=.row fs →
      List.Forall₂ (fun a f=>step a=.row f) as fs := by
  intro as
  induction as with
  | nil =>
    intro fs done
    have empty : []=fs := Outcome.row.inj done
    subst fs
    exact .nil
  | cons a as ih =>
    intro fs done
    cases first : step a with
    | failed => simp [auxRun,first] at done
    | factor d h => simp [auxRun,first] at done
    | row f =>
      cases tail : auxRun step as with
      | failed => simp [auxRun,first,tail] at done
      | factor d h => simp [auxRun,first,tail] at done
      | row left =>
        have forms : f::left=fs := Outcome.row.inj (by simpa only [auxRun,first,tail] using done)
        subst fs
        exact .cons first (ih left tail)

theorem returned {N n m : ℕ} (main : FieldDraw→Outcome N (Form (n+2)))
    (aux : FieldDraw→Outcome N (Form (m+2))) (a : FieldDraw) (as : List FieldDraw)
    (f : Form (n+2)) (fs : List (Form (m+2)))
    (done : execute main aux a as=.row (f,fs)) :
    main a=.row f ∧ List.Forall₂ (fun a f=>aux a=.row f) as fs := by
  cases h : main a with
  | failed => simp [execute,h] at done
  | factor d p => simp [execute,h] at done
  | row left =>
    cases t : auxRun aux as with
    | failed => simp [execute,h,t] at done
    | factor d p => simp [execute,h,t] at done
    | row right =>
      have forms : (left,right)=(f,fs) := Outcome.row.inj (by simpa only [execute,h,t] using done)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj forms
      exact ⟨rfl,auxReturned aux as right t⟩

def physical {N n : ℕ} [NeZero N] (f : ℕ→ℕ→Form (n+2)) (a : FieldDraw) : Outcome N (Form (n+2)) :=
  PhysicalFieldSetup.run (N:=N) a.1 a.2.1 (f a.1 a.2.1) a.2.2

private theorem onSupportMono {σ j : ℕ} (sp : 0<σ) (jp : 0<j) (d : ℕ)
    (f g : List (Option ℤ)→ℝ)
    (rel : ∀xs,xs.length=d → (∀z∈xs,Allowed (FiniteGaussianCost.radius σ j) z) → f xs≤g xs) :
    DyadicCoefficientDraw.tape σ j d f≤DyadicCoefficientDraw.tape σ j d g := by
  let h := fun xs=>if xs.length=d ∧ (∀z∈xs,Allowed (FiniteGaussianCost.radius σ j) z) then f xs else g xs
  rw [vectorOnSupport sp d f h (by intro xs len allowed; exact (if_pos ⟨len,allowed⟩).symm)]
  rw [←OriginalFiniteCoefficientLaw.original σ j sp jp,←OriginalFiniteCoefficientLaw.original σ j sp jp]
  apply Law.mono
  intro xs _
  change (if xs.length=d ∧ (∀z∈xs,Allowed (FiniteGaussianCost.radius σ j) z) then f xs else g xs)≤g xs
  split
  next here => exact rel xs here.1 here.2
  next => exact le_rfl

private theorem denominatorRoom {N degree M Q : ℕ} (m2 : 2≤M) (d3 : 3≤degree)
    (pow : M^degree≤N) (hq : Q∈fieldPrimes M) : 1<Q ∧ Q<N := by
  have prime := fieldPrimeData hq
  have M0 : 0<M := (by decide : 0<2).trans_le m2
  have bound : M^3≤N := (Nat.pow_le_pow_right M0 d3).trans pow
  have lower : M<M^3 := by
    have h2 : 1<M^2 := (by decide : 1<4).trans_le (Nat.pow_le_pow_left m2 2)
    calc
      M = 1*M := (one_mul _).symm
      _ < M^2*M := Nat.mul_lt_mul_of_pos_right h2 M0
      _ = _ := (pow_succ _ _).symm
  exact ⟨prime.1.one_lt,prime.2.2.trans_lt (lower.trans_le bound)⟩

private theorem twoUnit {N : ℕ} [NeZero N] (odd : Odd N) : IsUnit (2:ZMod N) :=
  (ZMod.isUnit_iff_coprime 2 N).mpr odd.coprime_two_left

private theorem onePrice {N n M σ : ℕ} [NeZero N] [Nontrivial (ZMod N)]
    (u : Sampler) (env : 0<envSize M) (sp : 0<σ) (jp : 0<N.size)
    (tape : ∀g,SamplerTransfer.vector u.mean (n+2) g=DyadicCoefficientDraw.tape σ N.size (n+2) g)
    (b : Polynomial (ZMod 2)) (monic : b.Monic) (deg : b.natDegree=n+2)
    (base : BaseFamily N n M b) (eps : ℝ) (eps0 : 0≤eps)
    (range : ∀Q∈fieldPrimes M,1<Q ∧ Q<N)
    (small : ∀Q∈fieldPrimes M,∀r∈offsets M,∀xs : List (Option ℤ),xs.length=n+2 → none∉xs →
      (∀z∈xs,Allowed (FiniteGaussianCost.radius σ N.size) z) →
      (tapeForm Q r (base.form Q r) xs (Fin.last (n+2))).natAbs<N)
    (price : ∀Q∈fieldPrimes M,∀r∈offsets M,IsUnit (Q:ZMod N) →
      DyadicCoefficientDraw.tape σ N.size (n+2)
        (fun xs=>if AuxiliaryPhysicalSetupGuard.discarded N Q r (base.form Q r) xs then (1:ℝ) else 0)≤eps) :
    one u M (n+2) (fun a=>indicator ((physical (N:=N) base.form a).failedFlag=true))≤eps := by
  unfold one AuxiliaryCleanTape.tapeMean
  rw [←FifthOwnRationalPopulation.meanConst M env eps]
  apply originalMono
  intro Q hQ r hr
  rw [tape]
  let test := fun xs=>indicator ((physical (N:=N) base.form (Q,r,xs)).failedFlag=true)
  have block {xs : List (Option ℤ)} (len : xs.length=n+2)
      (supp : ∀z∈xs,Allowed (FiniteGaussianCost.radius σ N.size) z)
      (failing : (physical (N:=N) base.form (Q,r,xs)).failedFlag=true) :
      IsUnit (Q:ZMod N) ∧ AuxiliaryPhysicalSetupGuard.discarded N Q r (base.form Q r) xs :=
    PhysicalFieldSetup.failuresOnly Q r (base.form Q r) xs (range Q hQ).1 (range Q hQ).2
      (PhysicalFieldSetupCoefficients.fieldAnchor base hQ hr xs)
      (PhysicalFieldSetupCoefficients.leadingNonzero monic deg base hQ hr xs)
      (fun complete=>small Q hQ r hr xs len complete supp) failing
  change DyadicCoefficientDraw.tape σ N.size (n+2) test≤eps
  by_cases good : IsUnit (Q:ZMod N)
  · refine (onSupportMono sp jp (n+2) test _ ?_).trans (price Q hQ r hr good)
    intro xs len supp
    by_cases hit : (physical (N:=N) base.form (Q,r,xs)).failedFlag=true
    · simp only [test,indicator,hit,(block len supp hit).2,if_true,le_refl]
    · simp only [test,indicator,if_neg hit]
      split <;> norm_num
  · have upper := onSupportMono sp jp (n+2) test (fun _=>0) (fun xs len supp=>by
      have notFail : ¬(physical (N:=N) base.form (Q,r,xs)).failedFlag=true :=
        fun hit=>good (block len supp hit).1
      simp only [test,indicator,if_neg notFail,le_refl])
    have zero : DyadicCoefficientDraw.tape σ N.size (n+2) (fun _=>0)=0 :=
      (OriginalFiniteCoefficientLaw.original σ N.size sp jp (n+2) (fun _=>0)).symm.trans (Law.mean_const _ 0)
    rw [zero] at upper
    exact upper.trans eps0

private theorem oneAdd (u : Sampler) (M degree : ℕ) (f g : FieldDraw→ℝ) :
    one u M degree (fun a=>f a+g a)=one u M degree f+one u M degree g :=
  AuxiliaryCleanTape.add u M degree _ _

private theorem poolAny (u : Sampler) (M degree : ℕ) (env : 0<envSize M)
    (bad : FieldDraw→Prop) (eps : ℝ) (eps0 : 0≤eps)
    (onePaid : one u M degree (fun a=>indicator (bad a))≤eps) :
    ∀k,pool u M degree k (fun xs=>indicator (∃a∈xs,bad a))≤(k:ℝ)*eps := by
  intro k
  induction k with
  | zero => simp [pool,indicator]
  | succ k ih =>
    rw [pool]
    have part (a : FieldDraw) :
        pool u M degree k (fun xs=>indicator (∃x∈a::xs,bad x))≤ indicator (bad a)+(k:ℝ)*eps := by
      by_cases badA : bad a
      · have adjust : (fun xs=>indicator (∃x∈a::xs,bad x))=(fun _=>(1:ℝ)) := by
          funext xs
          exact if_pos ⟨a,List.mem_cons_self ..,badA⟩
        rw [adjust,pool_const u M degree env k]
        simp only [indicator,badA,if_true]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) eps0)
      · have same : (fun xs=>indicator (∃x∈a::xs,bad x))=(fun xs=>indicator (∃x∈xs,bad x)) := by
          funext xs
          by_cases hit : ∃x∈xs,bad x <;> simp [indicator,List.exists_mem_cons,badA,hit]
        rw [same,indicator,if_neg badA,zero_add]
        exact ih
    refine (one_mono u M degree part).trans ?_
    rw [oneAdd,one_const u M degree env,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left onePaid _ |>.trans_eq (add_comm _ _)

def joined (uMain uAux : Sampler) (Mmain Maux n m k : ℕ)
    (observe : FieldDraw→List FieldDraw→ℝ) : ℝ :=
  one uMain Mmain n (fun a=>pool uAux Maux m k (observe a))

private theorem joinedPrice {N n m : ℕ} (main : FieldDraw→Outcome N (Form (n+2)))
    (aux : FieldDraw→Outcome N (Form (m+2))) (uMain uAux : Sampler) (Mmain Maux k : ℕ)
    (envMain : 0<envSize Mmain) (envAux : 0<envSize Maux)
    (eps : ℝ) (eps0 : 0≤eps)
    (mainPaid : one uMain Mmain (n+2) (fun x=>indicator ((main x).failedFlag=true))≤eps)
    (auxPaid : one uAux Maux (m+2) (fun x=>indicator ((aux x).failedFlag=true))≤eps) :
    joined uMain uAux Mmain Maux (n+2) (m+2) k
      (fun a as=>indicator ((execute main aux a as).failedFlag=true))≤((k:ℝ)+1)*eps := by
  have auxBound := poolAny uAux Maux (m+2) envAux _ eps eps0 auxPaid k
  have row (a : FieldDraw) :
      pool uAux Maux (m+2) k (fun as=>indicator ((execute main aux a as).failedFlag=true))≤
      indicator ((main a).failedFlag=true)+(k:ℝ)*eps := by
    refine (pool_mono uAux Maux (m+2) k
      (f:=fun as=>indicator ((execute main aux a as).failedFlag=true))
      (g:=fun as=>indicator ((main a).failedFlag=true ∨ ∃x∈as,(aux x).failedFlag=true)) ?_).trans ?_
    · intro as
      by_cases stop : (execute main aux a as).failedFlag=true
      · simp only [indicator,stop,failureUnion main aux a as stop,if_true,le_refl]
      · exact (if_neg stop).le.trans (indicator_nonneg _)
    · by_cases badA : (main a).failedFlag=true
      · simp only [badA,true_or,indicator,if_true]
        rw [pool_const uAux Maux (m+2) envAux]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) eps0)
      · have same : (fun (as : List FieldDraw)=>indicator ((main a).failedFlag=true ∨ ∃x∈as,(aux x).failedFlag=true))=
            (fun as=>indicator (∃x∈as,(aux x).failedFlag=true)) := by
          funext as
          apply congrArg indicator
          exact propext ⟨fun h=>h.resolve_left badA,Or.inr⟩
        rw [same,indicator,if_neg badA,zero_add]
        exact auxBound
  unfold joined
  refine (one_mono uMain Mmain (n+2) row).trans ?_
  rw [oneAdd,one_const uMain Mmain (n+2) envMain,add_mul,one_mul]
  exact (add_le_add_left mainPaid _).trans_eq (add_comm _ _)

private theorem slotOverhead : ∀ᶠ N : ℕ in atTop,(N.size:ℝ)+1≤exp (H N) := by
  filter_upwards [normalizedSize.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    timeTop.eventually_ge_atTop (2*log 2),timeTop.eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N logRate large hp jp
  have bits : 1≤(N.size:ℝ) := Nat.one_le_cast.mpr jp
  have v : log (N.size:ℝ)≤H N/2 := by
    have z := (div_lt_iff₀ hp).mp logRate
    linarith only [z]
  have zz : (N.size:ℝ)+1≤2*N.size := by linarith only [bits]
  calc
    _ ≤ (2:ℝ)*N.size := zz
    _ ≤ _ := (log_le_iff_le_exp (by positivity)).mp (by
      rw [log_mul (by norm_num) (zero_lt_one.trans_le bits).ne']; linarith only [v,large])

theorem original (rh : RiemannHypothesis) (K : ℝ) (positive : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N] [Nontrivial (ZMod N)], Odd N →
    ∀ n m : ℕ,n+2=mainDegree N → m+2=degree d N →
    ∀ {bMain bAux : Polynomial (ZMod 2)},bMain.Monic → bMain.natDegree=n+2 →
      bAux.Monic → bAux.natDegree=m+2 →
    ∀(main : BaseFamily N n (M N) bMain) (aux : BaseFamily N m (height d N) bAux)
      (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    joined (FifthIncomingPublic.originalSampler N large sp) (AuxiliaryActualRootLaw.sampler N large)
      (M N) (height d N) (n+2) (m+2) N.size
      (fun a as=>indicator ((execute (physical (N:=N) main.form) (physical (N:=N) aux.form) a as).failedFlag=true))≤
      exp (-(K*H N)) := by
  have K1 : 0<K+1 := by linarith only [positive]
  let auxHeight := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [MainPhysicalSetupGuard.actual (K+1) K1,AuxiliaryPhysicalSetupGuard.actual (K+1) K1,
    PhysicalFieldSetupCoefficients.main,PhysicalFieldSetupCoefficients.auxiliary,
    FifthIncomingPooledBudget.parentDenominatorLower rh,auxHeight.eventually_ge_atTop 32,
    auxHeight.eventually AuxiliaryFieldGeometry.priceSmall,slotOverhead]
    with N mainPrice auxPrice mainCoeffs auxCoeffs mainGeom sizeA auxPrime overhead
  intro ne nontriv odd n m dn dm bMain bAux monM bdM monA bdA main aux large sp
  let eps := exp (-((K+1)*H N))
  let mainU := FifthIncomingPublic.originalSampler N large sp
  let auxU := AuxiliaryActualRootLaw.sampler N large
  have sa : 0<noise N := Nat.pow_pos (by decide)
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have eA : 0<envSize (height d N) := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le sizeA)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le sizeA))))).trans_le
    (envLower rh sizeA auxPrime)
  have u2 := twoUnit odd
  have mainOne := onePrice mainU mainGeom.2.2.1 sp jp
    (originalSamplerTape N large sp (n+2)) bMain monM bdM main eps (exp_pos _).le
    (fun Q hQ=>denominatorRoom ((by decide : 2≤32).trans mainGeom.1) (rounding _).2.1
      (MainExecutedNormHeight.heightPow N) hQ)
    (fun Q hQ r hr xs len complete allowed=>mainCoeffs dn main Q hQ r hr xs len complete
      (supportedOfReads N xs allowed) _)
    (fun Q _ r _ hQ=>mainPrice n dn Q r (main.form Q r) hQ u2)
  have auxOne := onePrice auxU eA sa jp (fun _=>rfl) bAux monA bdA aux eps (exp_pos _).le
    (fun Q hQ=>denominatorRoom ((by decide : 2≤32).trans sizeA) (rounding _).2.1
      (AuxiliaryExecutedHeight.heightPow N) hQ)
    (fun Q hQ r hr xs len complete allowed=>auxCoeffs dm aux Q hQ r hr xs len complete
      (AuxiliaryPhysicalTapeSupport.ofReads N xs allowed) _)
    (fun Q _ r _ hQ=>auxPrice m dm Q r (aux.form Q r) hQ u2)
  apply (joinedPrice _ _ mainU auxU _ _ N.size mainGeom.2.2.1 eA eps (exp_pos _).le mainOne auxOne).trans
  apply (mul_le_mul_of_nonneg_right overhead (exp_pos _).le).trans_eq
  rw [←exp_add]
  congr 1
  ring

end OriginalPhysicalSetupPool
#print axioms OriginalPhysicalSetupPool.failureUnion
#print axioms OriginalPhysicalSetupPool.original

#print axioms OriginalPhysicalSetupPool.returned
