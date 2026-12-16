module

public import BitYLastLink

@[expose] public section

/-! Transport the installed private result to the very same evaluated
table, capture and tape. The cost assumption on capture needs only a
visit count. Its output shape follows from the compiler certificate. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYResume (Request capture)
open BitPrivateInitializedSlot (cache)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitYSetup (metadata)
open BitYProbeCount (RNumbers)
open BitYFamily (Lookups)
open ReachedPublicCursor (Private)

abbrev RPrivate (N : ℕ) : Rel (Private N) :=
  PrivateChronologicalLinear.Outcome.rec
    (motive := fun _ => T → Prop) (fun d tested => more (variantTag 0) (more (RN d) (more (RL RN
    tested) fun _ => True))) (fun tested => more (variantTag 1) (more (RL RN tested) fun _ => True))
    fun observations retained publicResult privateRows => more (variantTag 2) (more (RL (RP RN RN)
    observations) (more (BitYPublic.RKept retained)
    (more (MainPrivateStoppedDriver.Halt.rec (motive := fun _ => T → Prop) (more (variantTag 0) fun
    _ => True) (fun reason => more (variantTag 1) (more (MainPrivateScreenScan.Exhaustion.rec
    (motive := fun _ => T → Prop) (more (variantTag 0) fun _ => True) (fun j => more (variantTag 1)
    (more (RF 5 j) fun _ => True)) (more (variantTag 2) fun _ => True) reason) fun _ => True)) (more
    (variantTag 2) fun _ => True) (fun d => more (variantTag 3) (more (RS RN (fun d =>
    KalaiCompositeHalving.proper N d) d) fun _ => True)) publicResult) (more (RL (RP RN fun obj =>
    more ((fun obj => more (RN obj.1) (more (RI obj.2) fun _ => True)) obj.1) (more (RZ N obj.2) fun
    _ => True)) privateRows) fun _ => True))))

variable {k N : ℕ} (q : Request k N)
noncomputable def table := cache N (recordForm q.p q.size) (width N)
noncomputable def loadFee := BitYSetup.cost N q.n q.m N.size (250*(N.size+1)^2)

theorem known :
    let _ := q.nz
    ∀ i,table q i=RoughReachedSetupData.numbers (q.D.P i) (width N) :=
  let _ := q.nz
  BitPrivateInitializedSlot.cache_eq q.D.P _ q.same (width N)

theorem lookup :
    Lookups (fun _ => RNumbers) (loadFee q) (table q) (.pair metadata q.payload) := by
  intro i
  obtain ⟨_,_,z,_,_,_,c,t,_⟩ := q.installed i
  exact ⟨z,c,t⟩

noncomputable def response :=
  let _ := q.nz
  BitPrivatePaidPublic.capture q.D (table q) q.rh q.grh
    (Nat.pos_of_ne_zero (NeZero.ne N)) q.bits

theorem actual :
    Realizes (RP (RO (RP RN (RPrivate N))) (RL RB)) (response q) capture q.entry := by
  let _ := q.nz
  let e := q.entry
  have a : Realizes RN k (index 13) e := ⟨_,(idx 13 (num k) (env:=e) rfl).value,rfl⟩
  have n : Realizes RN N (index 12) e := ⟨_,(idx 12 (num N) (env:=e) rfl).value,rfl⟩
  have m : Realizes RN q.n (index 11) e := ⟨_,(idx 11 (num q.n) (env:=e) rfl).value,rfl⟩
  have j : Realizes RN q.m (index 10) e := ⟨_,(idx 10 (num q.m) (env:=e) rfl).value,rfl⟩
  have h := ((((YPrograms.correct.BitPrivatePaidPublic.capture e).app a).app n).app m).app j
  have y := (h.app (erased q.nz e)).app (a:=q.D) ⟨_,(idx 8 q.g (env:=e) rfl).value,q.data⟩
  have z := y.app (a:=table q) ⟨_,(idx 4 (.pair metadata q.payload) (env:=e) rfl).value,
    (lookup q).value⟩
  have f := ((z.app (erased q.rh e)).app (erased q.grh e)).app
    (erased (Nat.pos_of_ne_zero (NeZero.ne N)) e)
  exact f.app (a:=q.bits) ⟨_,(idx 0 (.bits q.bits) (env:=e) rfl).value,bool_bits q.bits⟩

end
end BitYLast
#print axioms BitYLast.actual
