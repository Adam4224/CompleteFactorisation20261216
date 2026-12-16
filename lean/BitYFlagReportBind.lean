module

public import BitYFlagReportUse
public import BitYPublicReport
public import BitYSparseReports
import all BitPublicPivotCursor

@[expose] public section

/-! Exact two-part report callback. The second receipt is required only
when the first report returns, on the resulting suffix, with a product
bound on the emitted factor list and the matching candidate debit. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitYFlagTrial (width once_width ReachedVisits)
open FifthIncoming (fieldPrimes offsets)
open BitYFlagPublic (Visit)
open BitYFlagPhysical (auxPrice)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
variable {C : Context} {R : Frame} {m : Mode} {child : Child C.N} {u g : T}
  {W K L H N : ℕ}

open BitYPublic.Transaction (Bound reports Request RReport onReport)
open BitPrivatePointInput (rawTest)

def bindPrice (M L : ℕ) := L+L+79*M+540

def Parts (p : Request) (v : ℕ×ℕ) (ρ : T) (bits : List Bool) (M L H : ℕ) :=
  ((p.initial v bits).1.size≤M →
    ∃ y,Call (p.ratClosure ρ v) (.bits bits)
      (.pair (num (p.initial v bits).1) y) L ∧ RRead RReport (p.initial v bits).2 y) ∧
  (∀ a s, (p.initial v bits).2=some (a,s) →
    BitYSparse.GoodReport (3*p.N.size+1) a → (p.remaining v a s).1.size≤M →
    ∀ t, RReport a t → Bound onReport (push t onReport (p.context ρ v)) s (p.remaining v a s)
      (L+billedCandidate (p.remaining v a s).2*((p.N.size+1)*H)))

theorem bind_parts (p : Request) (v : ℕ×ℕ) (bits : List Bool) {M : ℕ}
    (ready : ReportReady p v bits M) (parts : Parts p v ρ bits M L H) :
    Bound reports (p.context ρ v) bits (p.stage v bits)
      (bindPrice M L+billedCandidate (p.stage v bits).2*((p.N.size+1)*H)) := by
  have w := ready.2.2.2.2.2.1
  have eq := show p.stage v bits = BitAuxiliaryPaidDrive.bind (p.initial v) (p.remaining v) bits from rfl
  unfold BitAuxiliaryPaidDrive.bind at eq
  dsimp only at eq
  have wi : (p.initial v bits).1.size≤M := by
    refine le_trans (Nat.size_le_size ?_) w
    rw [eq]
    cases (p.initial v bits).2 with
    | none => exact le_rfl
    | some z => cases z; exact Nat.le_add_right _ _
  let j := L+billedCandidate (p.stage v bits).2*((p.N.size+1)*H)
  refine (p.reports_run (j:=j) (parts.1 wi) ?_).mono (by unfold j bindPrice; omega)
  intro a s hit t rt
  have good := BitYSparse.auxiliary_ok p.rh p.grh p.fee p.N p.y (p.rat v)
    (3*p.N.size+1) (Nat.lt_succ_self _) a bits s hit
  rw [hit] at eq
  rw [eq] at w
  change ((p.initial v bits).1+(p.remaining v a s).1).size≤M at w
  unfold j
  rw [eq]
  exact parts.2 a s hit good ((Nat.size_le_size (Nat.le_add_left _ _)).trans w) t rt

noncomputable def PartsKernel (k : ℕ) (C : Context) (L : ℕ) :=
  ∀ R ∈ C.S.first :: C.S.tail, ∀ t, RFrame R t →
    ∀ (m : Mode), 0 < m.prime → m.prime ≤ R.parent → ∀ u (h : RMode m u),
    ∀ (child : Child C.N) g H, ChildCalls True child g H → Mounted.Present C R child →
    ∀ bits ρ xs rank tail, (read (strip C R m) xs).2=some (rank,tail) →
      let a := args C R m child rank.val u g h
      let e := resumeEnv C R m rank.val u g (.pair (input C t u g bits) ρ)
      ∀ v, a.out.1=some v → rawTest v = true →
        ReportReady a v tail (reportSpan k C.N) →
        Parts a v e tail (reportSpan k C.N) L H

noncomputable def PartsReports (v : Visit k N) (F : T) (L : ℕ) :=
  letI := v.nz
  let xs := draws v.D
  let M := auxPrice N v.n v.m
  ∀ t (ht : RSchedule (mount k N) t) (i : Fin xs.length) a j,
    Call F (num i.val) a j → j≤M → ∀ ha : Fields.RField (v.m+2) (v.forms i) a,
    (∀ l : Fin (v.m+2+1), Call a (num l.val) (integer (v.forms i l)) M) →
    PartsKernel k ⟨v.rh,v.grh,0,0,N,mount k N,(xs.get i).1,(xs.get i).2.1,
      v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩ L


variable {X : ℕ→Type}


theorem parts_bound (h : PartsKernel k C L) :
    BoundedKernel k C (bindPrice (reportSpan k C.N) L) := by
  intro R mem t rt m hp le u hu child g H hc present bits ρ xs rank tail hit a e vec got ok ready
  exact bind_parts a vec tail ready (h R mem t rt m hp le u hu child g H hc present
    bits ρ xs rank tail hit vec got ok ready)

theorem parts_to_reports {v : Visit k N} {F : T} (h : PartsReports v F L) :
    BoundedReports v F (bindPrice (reportSpan k N) L) := by
  let _ := v.nz
  intro t ht i a j call le ha coef
  exact parts_bound (h t ht i a j call le ha coef)

theorem parts_reached (late : 15≤k) (v : ∀ N,X N→Visit k N) (g : ∀ N,X N→T)
    (point : ∃ L : Cost X, Rate 0 L ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
      PartsReports (v N x) (g N x) (L N x)) :
    ∃ o : Cost X, Rate 0 o ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,BitYFlagTrial.ReachedRequired
      YPrograms.code.BitAuxiliaryPaidTrial.trial (v N x) (g N x) (o N x) := by
  apply bounded_reached late v g
  obtain ⟨L,l,point⟩ := point
  have b := ((l.add l).add ((Rate.c 79).left (reportSpan_rate late X))).add (Rate.c 540)
  refine ⟨_,b,?_⟩
  filter_upwards [point] with N h
  exact fun x=>parts_to_reports (h x)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.parts_reached
