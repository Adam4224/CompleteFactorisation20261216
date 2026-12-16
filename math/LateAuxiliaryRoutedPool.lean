module

public import LateAuxiliaryRoutedPivot
public import LateAuxiliaryPoolSupport
public import LateAuxiliaryPoolSetupLoss
public import LateAuxiliaryPhysicalSupply
import all LateAuxiliaryPhysicalSupply

@[expose] public section

/-! Astra 6.2. The original physical setup and the exact limiting-base
pivot queue, with retained logs chosen after seeing the shared fields. -/
noncomputable section
namespace LateAuxiliaryRoutedPool
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule
open LateAuxiliaryOrderedPivot (supported)
open LateAuxiliaryRoutedPivot (Book run)
open LateAuxiliaryPivotQueue (covered)
open LateAuxiliaryPoolSupply (targets succeeds)
open OriginalAuxiliaryPool (FieldDraw pool pool_mono)
open OriginalPhysicalSetupPool (auxRun physical)
open PrivateVirtualUniform (prob indicator)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open KalaiAdaptiveTranscript
open MainPrivateGenusLimit (Rough)
open private add from LateAuxiliaryPhysicalSupply
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option synthInstance.maxSize 4096
abbrev Missing {j N n : ℕ} [NeZero N] (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (jp : 0<N.size) (xs : List FieldDraw) :=
  ∃p∈targets j N,∀x∈xs,¬succeeds (j:=j) f jp p x

def fail {j N n l : ℕ} [NeZero N] {Obs Res : Type*}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List FieldDraw)
    (bad : Fin xs.length→ℤ) (L : Log Obs Records Res l) : ℝ :=
  prob (fun bits : Book (j:=j) (N:=N) xs.get L=>
    (run (j:=j) (N:=N) xs.get f bad (List.finRange xs.length) L bits).failedFlag=true)

private theorem fail_at_most_one {j N n l : ℕ} [NeZero N] {Obs Res : Type*}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List FieldDraw)
    (bad : Fin xs.length→ℤ) (L : Log Obs Records Res l) : fail (j:=j) (N:=N) f xs bad L≤1 := by
  unfold fail
  rw [PrivateVirtualUniform.prob_card]
  by_cases h : (Fintype.card (Book (j:=j) (N:=N) xs.get L):ℝ)=0
  · rw [h,div_zero]
    exact zero_le_one
  · apply (div_le_iff₀ ((Nat.cast_nonneg _).lt_of_ne' h)).mpr
    rw [one_mul]
    rw [←Finset.card_univ]
    exact Nat.cast_le.mpr (card_le_card (fun a _=>mem_univ a))

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    ∀ {Obs Res : Type*} {l : ℕ} (chosen : List FieldDraw→Log Obs Records Res l)
      (bad : (xs : List FieldDraw)→Fin xs.length→ℤ),
    (∀xs : List FieldDraw,(∀z∈xs,supported z j N n) → covered N (chosen xs)) →
    pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (n+2) N.size
      (fun xs=>fail (j:=j) (N:=N) base.form xs (bad xs) (chosen xs))≤2*exp (-H N) := by
  filter_upwards [LateAuxiliaryPoolSupply.cover rh grh late,LateAuxiliaryRoutedPivot.run_price rh grh lpp late,
    LateAuxiliaryPoolBudget.both,LateAuxiliaryPrimePrices.actual late 1 zero_lt_one,
    LateAuxiliaryWindow.scales late (firstInTable j)] with N supply exec budget big firstRoom
  intro nz n deg pos odd rough B₂ irr mon bd base large env Obs Res l chosen bad keys
  let M:=fieldHeight j N
  let jp : 0<N.size := (by decide : 0<64).trans_le large
  let u:=AuxiliaryActualRootLaw.sampler N large
  let S:=fun xs=>Missing (j:=j) base.form jp xs
  have cover := supply n deg pos odd rough B₂ irr mon bd base large env
  have point (xs : List FieldDraw) (supp : ∀z∈xs,supported z j N n) :
      fail (j:=j) (N:=N) base.form xs (bad xs) (chosen xs)≤ indicator (S xs)+exp (-H N) := by
    by_cases missing : S xs
    · rw [indicator,if_pos missing]
      exact (fail_at_most_one ..).trans (le_add_of_nonneg_right (exp_nonneg _))
    · rw [indicator,if_neg missing,zero_add]
      have fieldRange (i : Fin xs.length) (_ : i∈List.finRange xs.length) : supported (xs.get i) j N n :=
        supp _ (List.mem_iff_get.mpr ⟨i,rfl⟩)
      have card (p : ℕ) (pp : p.Prime) (p0 : baseCut j N<p) (p1 : p≤LateAuxiliaryPoolBudget.upper N) :
          ∃i∈List.finRange xs.length,succeeds (j:=j) base.form jp p (xs.get i) := by
        by_contra! no
        apply missing
        refine ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨p0,p1⟩,pp⟩,?_⟩
        intro x hx
        obtain ⟨i,eq⟩:=List.mem_iff_get.mp hx
        simpa only [eq] using no i (List.mem_finRange i)
      have rough' (q : ℕ) (pp : q.Prime) (hi : q≤LateAuxiliaryPoolBudget.upper N) : ¬q∣N :=
        rough q pp ((big q pp.pos (hi.trans ((LateAuxiliaryExecutedSchedule.firstCap j N).symm.le.trans firstRoom.2.2.2.2.1))).2.2.2.1)
      unfold fail
      apply PrivateVirtualUniform.prob_transfer_le
      exact exec n deg rough' B₂ mon irr bd base jp xs.get (bad xs) (List.finRange xs.length)
        fieldRange card (chosen xs) (keys xs supp)
  have bound := LateAuxiliaryPoolSupport.supported_mono (j:=j) (n:=n) large env N.size point
  rw [add u M (n+2) N.size,OriginalAuxiliaryPool.pool_const u M (n+2) env] at bound
  exact bound.trans ((add_le_add_left (cover.trans budget.1) _).trans_eq (by ring))

def execute {j N n l : ℕ} [NeZero N] {Obs Res : Type*}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List FieldDraw) (bad : Fin xs.length→ℤ)
    (L : Log Obs Records Res l) (t : Book (j:=j) (N:=N) xs.get L) :
      Outcome N (List ((ℕ×ℕ)×(Fin xs.length×Word))) :=
  match auxRun (physical (N:=N) f) xs with
  | .failed => .failed
  | .factor d hd => .factor d hd
  | .row _ => run (j:=j) (N:=N) xs.get f bad (List.finRange xs.length) L t

private theorem atMost {j N n l : ℕ} [NeZero N] {Obs Res : Type*}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List FieldDraw) (bad : Fin xs.length→ℤ)
    (L : Log Obs Records Res l) :
    prob (fun t : Book (j:=j) (N:=N) xs.get L=>(execute (j:=j) (N:=N) f xs bad L t).failedFlag=true)≤
      indicator ((auxRun (physical (N:=N) f) xs).failedFlag=true)+fail (j:=j) (N:=N) f xs bad L := by
  let T := Book (j:=j) (N:=N) xs.get L
  letI : Nonempty T := PrivateFactorSearchLoop.liveCoins _ _
  cases st : auxRun (physical (N:=N) f) xs with
  | failed =>
    simp only [execute,st,Outcome.failedFlag,indicator,if_true]
    have u : prob (fun _ : T=>True)=1 := by
      rw [prob]
      simp only [indicator,if_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact div_self ((Nat.cast_pos.mpr (@Fintype.card_pos T _ inferInstance)).ne')
    exact u.le.trans (le_add_of_nonneg_right (PrivateVirtualUniform.prob_nonnegative _))
  | factor d hd =>
    simpa only [execute,st,Outcome.failedFlag,Bool.false_eq_true,indicator,if_false,zero_add,
      PrivateVirtualUniform.prob_false] using! PrivateVirtualUniform.prob_nonnegative
        (fun t : T=>(run (j:=j) (N:=N) xs.get f bad (List.finRange xs.length) L t).failedFlag=true)
  | row fs => simp only [execute,st,Outcome.failedFlag,Bool.false_eq_true,indicator,if_false,zero_add,fail,le_refl]

theorem opened (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    ∀ {Obs Res : Type*} {l : ℕ} (chosen : List FieldDraw→Log Obs Records Res l)
      (bad : (xs : List FieldDraw)→Fin xs.length→ℤ),
    (∀xs : List FieldDraw,(∀z∈xs,supported z j N n) → covered N (chosen xs)) →
    pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (n+2) N.size
      (fun xs=>prob (fun t : Book (j:=j) (N:=N) xs.get (chosen xs)=>
        (execute (j:=j) (N:=N) base.form xs (bad xs) (chosen xs) t).failedFlag=true))≤
      exp (-H N/2)+2*exp (-H N) := by
  filter_upwards [original rh grh lpp late,
    LateAuxiliaryPoolSetupLoss.original rh late] with N rate setup
  intro nz n deg pos odd rough B₂ irr mon bd base large env Obs Res l chosen bad keys
  let u:=AuxiliaryActualRootLaw.sampler N large
  let M:=fieldHeight j N
  let a:=fun xs=>indicator ((auxRun (physical (N:=N) base.form) xs).failedFlag=true)
  let b:=fun xs=>fail (j:=j) (N:=N) base.form xs (bad xs) (chosen xs)
  have m := pool_mono u M (n+2) N.size (g:=fun xs=>a xs+b xs)
    (fun xs=>atMost (j:=j) (N:=N) base.form xs (bad xs) (chosen xs))
  rw [add] at m
  exact m.trans (add_le_add (setup n deg pos odd rough B₂ base large env)
    (rate n deg pos odd rough B₂ irr mon bd base large env chosen bad keys))

end LateAuxiliaryRoutedPool
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRoutedPool.opened
