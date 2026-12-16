module

public import ReachedPrivateMeterDraft
public import BitPrivateScreenEpoch

@[expose] public section

/-! Astra 6.2. A completed fair prefix returns an actual joint ledger
and outcome from the finite source law. The bound applies to each
reached suffix, including executions that fail the current descent. -/
noncomputable section
namespace BitReachedDescentCharge
open FairStoppedSuffix FairStoppedSuffix.Reader
open ReachedProductMeanDraft
open MainPrivateScreenReports (State)
open LatePrivatePhysicalSearch (Addresses)
open Filter IntegerInputScales
open scoped Classical BigOperators

private theorem mean_nn {X : Type*} (tree : Reader X) (pay : X → ℝ) (nn : ∀x,0≤pay x) :
    0≤tree.mean pay := by
  induction tree with
  | done x => exact nn x
  | draw l r hl hr => exact div_nonneg (add_nonneg hl hr) (by norm_num)

theorem reached_positive {X : Type*} (tree : Reader X) (pay : X → ℝ) (nn : ∀x,0≤pay x)
    (w rest : List Bool) (x : X) (hit : tree.read w=some (x,rest)) (positive : 0<pay x) :
    0<tree.mean pay := by
  induction tree generalizing w with
  | done y =>
    have same : y=x := congrArg Prod.fst (Option.some.inj hit)
    exact same ▸ positive
  | draw l r hl hr =>
    cases w with
    | nil => cases hit
    | cons b w =>
      cases b with
      | false => exact div_pos (add_pos_of_pos_of_nonneg (hl w hit) (mean_nn r pay nn)) (by norm_num)
      | true => exact div_pos (add_pos_of_nonneg_of_pos (mean_nn l pay nn) (hr w hit)) (by norm_num)

theorem book (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N n Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (fs : SmallPart.Factors) (w rest : List Bool) (z : ℝ×ReachedPrivateMeterDraft.Returned N)
    (hit : (ReachedPrivateMeterDraft.execute rh grh k N n Q r f xs bad C d fs).read w=some (z,rest)) :
    ∃ t : Addresses k N Q r fs,LatePrivateFloorMeter.execute k N n Q r f xs bad C d fs t=z := by
  classical
  let pay := fun y : ℝ×ReachedPrivateMeterDraft.Returned N=>if y=z then (1:ℝ) else 0
  have positive := reached_positive _ pay (fun y=>by dsimp only [pay];split <;> norm_num)
    w rest z hit (by simp [pay])
  rw [ReachedPrivateMeterDraft.execute_mean] at positive
  by_contra! miss
  have nonePaid : (fun t : Addresses k N Q r fs=>pay (LatePrivateFloorMeter.execute k N n Q r f xs bad C d fs t))=
      fun _=>0 := funext (fun t=>if_neg (miss t))
  rw [nonePaid] at positive
  simp [avg] at positive

theorem per_launch (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k)
    (C d : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ n Q r a : ℕ, ∀f : FieldIncidences.Form (n+2),
    ∀ (xs : List (Option ℤ)) (bad : ℤ) (st : State a) (w rest : List Bool) (z : ℝ×ReachedPrivateMeterDraft.Returned N),
    a≤N → (ReachedPrivateMeterDraft.execute rh grh k N n Q r f xs bad C d st.factors).read w=some (z,rest) →
    z.1≤Real.exp ((1921/2000:ℝ)*H N) := by
  filter_upwards [LatePrivateFloorMeter.state late C d] with N bounded
  intro n Q r a f xs bad st w rest z small hit
  obtain ⟨t,rfl⟩ := book rh grh k N n Q r f xs bad C d st.factors w rest z hit
  exact bounded f xs bad st t small

open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver PrivateWordProduct
open BitPrivateScreenEpoch

def scanLaw {N a : ℕ} (caps : Caps) (used : Counts) : ScanResult N a → Prop
  | .discarded c => c.launches=used.launches
  | .stopped _ => True
  | .launch c _ _ => used.launches<caps.launches ∧ c.launches=used.launches+1

theorem scan_law {N a : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N) (is : List (Fin 5))
    (used : Counts) (st : State a) (w tail : List Bool) (out : ScanResult N a)
    (hit : (ReachedFiveScreenScan.reached caps gate is used st).read w=some (out,tail)) :
    scanLaw caps used out := by
  induction is generalizing used st w with
  | nil =>
    have eq : ReachedFiveScreenScan.finish caps used st=out := congrArg Prod.fst (Option.some.inj hit)
    rw [←eq]
    unfold ReachedFiveScreenScan.finish
    split
    · split
      · exact ⟨by assumption,rfl⟩
      · trivial
    · rfl
  | cons i is ih =>
    by_cases room : used.visits i<caps.visits i
    · simp only [ReachedFiveScreenScan.reached,if_pos room,Reader.execute_bind] at hit
      cases e : (gate i st.remaining st.remaining_pos).read w with
      | none => simp [e] at hit
      | some v =>
        obtain ⟨report,rest⟩ := v
        simp only [e] at hit
        split at hit
        · have rest_bound := ih (bumpVisit used i) _ rest hit
          cases out <;> exact rest_bound
        · have eq : ScanResult.discarded (bumpVisit used i)=out := congrArg Prod.fst (Option.some.inj hit)
          rw [←eq]
          rfl
    · simp only [ReachedFiveScreenScan.reached,if_neg room,Reader.read,Option.some.injEq,Prod.mk.injEq] at hit
      rw [←hit.1]
      trivial

def launched {N a : ℕ} : ScanResult N a → Bool
  | .launch _ _ _ => true
  | _ => false

theorem source_counts {k N n Q r a : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (used : Counts) (caps : Caps) (scan : ScanResult N a) (w tail : List Bool)
    (reply : SlotReply N Records) (next : Counts) (hs : scanLaw caps used scan)
    (hit : (ReachedNumericalSlot.after (ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d)
      scan).read w=some (reply,tail)) (resumes : nextCounts reply=some next) :
    next.launches=used.launches+(launched scan).toNat := by
  cases scan with
  | discarded c =>
    simp only [ReachedNumericalSlot.after,Reader.read,Option.some.injEq,Prod.mk.injEq] at hit
    rw [←hit.1] at resumes
    have same : c=next := Option.some.inj resumes
    exact same ▸ hs
  | stopped e =>
    simp only [ReachedNumericalSlot.after,Reader.read,Option.some.injEq,Prod.mk.injEq] at hit
    rw [←hit.1] at resumes
    cases resumes
  | launch c st good =>
    change next.launches=used.launches+1
    by_cases fits : a≤N
    · simp only [ReachedNumericalSlot.after,if_pos fits,ReachedChargedPrivateSlot.readSource,Reader.execute_bind] at hit
      cases e : (ReachedPrivateMeterDraft.execute rh grh k N n Q r f xs bad C d st.factors).read w with
      | none => simp [e] at hit
      | some v =>
        obtain ⟨⟨cost,out⟩,rest⟩ := v
        simp only [e,Reader.read,Option.some.injEq,Prod.mk.injEq] at hit
        rw [←hit.1] at resumes
        cases out with
        | failed => exact (congrArg Counts.launches (Option.some.inj resumes)).symm.trans hs.2
        | factor u proper => cases resumes
        | row rows =>
          by_cases fault : PrivateCheckedPhysicalRow.defect N Q r a st.factors (.row rows)
          · simp only [ReachedNativeSourceSlot.verify,if_pos fault,nextCounts,Option.some.injEq] at resumes
            exact resumes ▸ hs.2
          · simp only [ReachedNativeSourceSlot.verify,if_neg fault,nextCounts,Option.some.injEq] at resumes
            exact (congrArg Counts.launches resumes).symm.trans hs.2
    · simp only [ReachedNumericalSlot.after,if_neg fits,Reader.read,Option.some.injEq,Prod.mk.injEq] at hit
      rw [←hit.1] at resumes
      exact (congrArg Counts.launches (Option.some.inj resumes)).symm.trans hs.2

/-- Follow the actual gate and source readers. Charge a reserved unit
for each dispatched launch, including a short or discarded launch. -/
def chargeSlot {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d L : ℕ) (caps : Caps) :
    Meter N := fun _ used a w=>
  if a.Coprime N then
    if pos : 0<a then
      match (ReachedFiveScreenScan.reached caps (ReachedNativeFiveScreens.gate rh grh k N) printedOrder used (initial a pos)).read w with
      | none => ⟨none,0⟩
      | some (s,rest) =>
        ⟨(ReachedNumericalSlot.after (ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d) s).read rest,
          (launched s).toNat*L⟩
    else ⟨some (.halted .invalidNorm,w),0⟩
  else ⟨some (.halted (checkNorm N a),w),0⟩

theorem charge_exact {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d L : ℕ) (caps : Caps)
    (b : ℕ) (used : Counts) (a : ℕ) (w : List Bool) :
    (chargeSlot (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d L caps b used a w).result=
      (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps b used a).read w := by
  unfold chargeSlot ReachedNativePrivateArchive.readSlot ReachedNumericalSlot.run
  split
  · split
    · rename_i pos
      rw [Reader.execute_bind]
      cases got : (ReachedFiveScreenScan.reached caps (ReachedNativeFiveScreens.gate rh grh k N)
        printedOrder used (initial a pos)).read w with
      | none => rfl
      | some v => obtain ⟨s,rest⟩ := v; rfl
    · rfl
  · rfl

def localLaw {N : ℕ} (caps : Caps) (used : Counts) (L : ℕ) (out : Charge N) : Prop :=
  ∃ j, out.work=j*L ∧ used.launches+j≤caps.launches ∧
    ∀ reply rest next,out.result=some (reply,rest) → nextCounts reply=some next →
      next.launches=used.launches+j

private theorem no_next {N : ℕ} (caps : Caps) (used : Counts) (L : ℕ) (r : Option (SlotReply N Records×List Bool))
    (fit : used.launches≤caps.launches) (halt : ∀v t,r=some (v,t) → nextCounts v=none) :
    localLaw caps used L ⟨r,0⟩ := by
  refine ⟨0,(Nat.zero_mul _).symm,fit,?_⟩
  intro v t n hv hn
  rw [halt v t hv] at hn
  cases hn

theorem charge_law {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d L : ℕ) (caps : Caps)
    (b : ℕ) (used : Counts) (a : ℕ) (w : List Bool) (fit : used.launches≤caps.launches) :
    localLaw caps used L (chargeSlot (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d L caps b used a w) := by
  unfold chargeSlot
  split
  · split
    · rename_i pos
      cases seen : (ReachedFiveScreenScan.reached caps (ReachedNativeFiveScreens.gate rh grh k N)
        printedOrder used (initial a pos)).read w with
      | none => exact no_next caps used L _ fit (fun _ _ h=>by cases h)
      | some pair =>
        obtain ⟨s,rest⟩ := pair
        have known := scan_law caps _ printedOrder used (initial a pos) w rest s seen
        refine ⟨(launched s).toNat,rfl,?_,?_⟩
        · cases s with
          | stopped _ => exact fit
          | discarded _ => exact fit
          | launch _ _ _ => exact known.1
        · exact fun reply tail next hit cont=>
            source_counts (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d used caps s rest tail reply next known hit cont
    · apply no_next caps used L _ fit
      intro v t h
      exact congrArg nextCounts (congrArg Prod.fst (Option.some.inj h)).symm
  · apply no_next caps used L _ fit
    intro v t h
    exact congrArg nextCounts (congrArg Prod.fst (Option.some.inj h)).symm

theorem launch_budget {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d L : ℕ) (caps : Caps) :
    Conserves (chargeSlot (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d L caps)
      (fun c=>c.launches≤caps.launches) (fun c=>(caps.launches-c.launches)*L) where
  stop b c a w fit := by
    obtain ⟨j,work,bound,_⟩ := charge_law (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d L caps b c a w fit
    rw [work]
    exact Nat.mul_le_mul_right _ (by omega)
  advance b c a w reply tail next fit hit continued := by
    obtain ⟨j,work,bound,commit⟩ := charge_law (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d L caps b c a w fit
    have update := commit reply tail next hit continued
    refine ⟨update.trans_le bound,?_⟩
    rw [work,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem actual_epochs {k N n Q r raw pub : ℕ} [NeZero N] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d L : ℕ) (caps : Caps)
    (draw : FairCursorLaw.Cursor (Option (KalaiClassLaw.Reduced N)))
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub)) (w : List Bool) :
    let run := epoch draw (chargeSlot (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d L caps) caps afterRows w
    run.1=ReachedVerifiedFactorOutput.execute draw (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps) caps afterRows w ∧
      run.2≤caps.launches*L := by
  simpa only [zeroCounts,Nat.sub_zero] using epoch_budget draw _
    (charge_exact (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d L caps) caps
    (launch_budget rh grh f xs bad C d L caps) (Nat.zero_le _) afterRows w

def perLaunchBudget (N : ℕ) : ℕ := ⌈Real.exp ((1921/2000:ℝ)*H N)⌉₊

theorem total_budget {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop, ∀ columns : ℕ,
    (((LatePrivateCutoffs.caps k N columns).launches*perLaunchBudget N : ℕ):ℝ)≤
      Real.exp ((19221/10000:ℝ)*H N) := by
  filter_upwards [LatePrivateLaunchClock.counter late,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (10000:ℝ)] with N counter large
  intro columns
  let X := Real.exp ((1921/2000:ℝ)*H N)
  have one : 1≤X := Real.one_le_exp (by linarith only [large])
  have ceiling : (perLaunchBudget N:ℝ)≤2*X := by
    have z := (Nat.ceil_lt_add_one (Real.exp_pos ((1921/2000:ℝ)*H N)).le).le
    change (⌈X⌉₊:ℝ)≤2*X
    change (⌈X⌉₊:ℝ)≤X+1 at z
    linarith
  have two : (2:ℝ)≤Real.exp ((1/10000:ℝ)*H N) := by
    have z := Real.add_one_le_exp ((1/10000:ℝ)*H N)
    linarith
  push_cast
  calc
    _ ≤ Real.exp ((9614999/10000000:ℝ)*H N)*(2*X) :=
      mul_le_mul (counter columns) ceiling (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp ((9614999/10000000:ℝ)*H N)*(Real.exp ((1/10000:ℝ)*H N)*X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by
      dsimp only [X]
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [large]

end BitReachedDescentCharge
