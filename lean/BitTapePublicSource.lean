module

public import BitTapePublicPrice

@[expose] public section

/-! A common rate-zero bound for public dispatch. Charge prime tests
by bit length, even at the first interval. -/
noncomputable section
namespace BitTape.Public
open BitXCode (T num integer residue RL more RN leCode)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open TreeIO (state width)
open BitAuxiliaryNumberSchedule (Frame Schedule mount)
open BitYPublic (RFrame RSchedule)
open BitYPublic.Mounted (interval interval_ok intervalCost quota_ok quotas quotaCost)
open BitPrivateBudgetedRank (Strip)
open AuxiliaryExecutedFrame (Mode)
open ReachedAuxiliarySource (inPrimeInterval)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open Trial.Auxiliary (inside context)
open Private.Source (Dispatched dispatchTree Boundary childRequest)
open Genus (width_num)
open Filter
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 74000
variable {N k W M d q K : ℕ} {S : Schedule} {R : Frame} {m : Mode} {rows : List Frame}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool} {ctx : T}

open Probe.Cache (Load packet objectCode cost allowance data)
open BitTape.Opening (limit)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitYProbeCount (access)
open BitPublicPivotCursor (draws auxSlot)
open BitYSetup (Installed σ)
open BitTape.Public.Field (payload)
open BitDenseSeededWatchdog (exactForm)

open LateAuxiliarySchedule (charge base)
open BitAuxiliaryNumberSchedule (mount_value)
open BitYPivot (inverse_rate base_report child_report high high_le le_high)
open BitAuxiliaryPaidReport (reportAllowance)
open LateInternalGatePrices (genus)
open BitYPublic.Plan (mountCost mount_rate)
open BitYSparse (auxBits)
open BitYPivot (len)
variable {X : ℕ→Type}

open Private.Source (outTree)

open Private.Source (Work Ticket Price output bill bill_mono boundary_fail)
open Trial.Auxiliary (runner space trial)
open ScreenReport (All)
variable {P J : Draw.Block Pair.Port} {e h : ℕ}

namespace Field
variable {f : Field N}
def PaidAt (P : Draw.Block Pair.Port) (e d k N h : ℕ) (key : T) (src : Input (Outcome N Word)) :=
  Work dispatch (runner coefficient P) N (area d k N) (desk d k N) (fixed e d k N)
    h key src (fare e d k N h)
structure Valid (f : Field N) (k : ℕ) : Prop where
  same : f.S=plan k N
  sized : f.Bound (bound k N)
  read : ∀ m rows, Call coefficient (f.resume m rows) f.code (span (bound k N))
variable (a : f.Valid k) (reader : All P d)
include a reader

theorem one (b : f.Active R) (s : f.Later rows) (p : m.prime.size≤ bound k N) (pos : 0 < m.prime) :
    Ticket (runner coefficient P) (f.resume m rows) (f.job R m rows) false
      (trial (f.job R m rows) m f.rh f.grh) (rawCost d k N) (algCost d k N) (desk d k N) := by
  have live := job_ok a.sized b s p pos (a.read m rows)
  have can := f.fits R m rows (a.sized.big R b)
  intro bits t z hit
  obtain ⟨v,u,x,w,g,ls,wd,go⟩ := Trial.Auxiliary.run reader can live hit
  refine ⟨v,u,x,w,g,ls,wd,go.mono ?_⟩
  have mem : R ∈ (plan k N).first::(plan k N).tail := by rw [←a.same];exact b
  have l := Nat.mul_le_mul_left (unit d k N) (reports_le mem)
  change loadFee d k N + (unit d k N * genus f.S.base +
    BitYSource.Frame.expense (unit d k N * genus R.child) 0 (some (z,t))) ≤ _
  rw [a.same,←Nat.add_assoc]
  apply Nat.add_le_add_left
  simp only [BitYSource.Frame.expense,algCost]
  gcongr

theorem paid (e h : ℕ) (rows : List Frame) (small : rows.length≤ h)
    (ok : ∀ R rs, rows=R::rs → f.Active R ∧ f.Later rs)
    (m : Mode) (p : m.prime.size≤ bound k N) (pos : 0 < m.prime)
    (key : T) (short : width key≤ area d k N)
    (go : Call dispatch key (dispatchTree (f.issue m rows)) (area d k N)) :
    PaidAt P e d k N h key (f.branch m rows) := by
  induction h generalizing rows m key with
  | zero =>
    have y : rows=[] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    exact Work.fail (boundary_fail short go)
  | succ h ih =>
    cases rows with
    | nil =>
      exact Work.extend (Work.fail (boundary_fail short go)) (Nat.zero_le _) (fixed_le _ _ _ _ _)
    | cons R rs =>
      obtain ⟨b,s⟩ := ok R rs rfl
      have q := (frame_width a.sized b s p pos).trans (area_bound d k N)
      have hw : Boundary dispatch key (f.frame R m rs) (area d k N) := ⟨short,q,go⟩
      have jobs : ∀ (q : ℕ) (t : ZMod q), q.Prime → q.size≤3*N.size+1 →
          PaidAt P e d k N h (f.child m rs q t) (f.below rs q t) := by
        intro q t prime sq
        have fit := child_bits (k:=k) sq
        have cc := (f.child_call m rs q t).mono ((next_bound a.sized fit s).trans (enough d k N))
        have kw := (child_width a.sized s p t prime.pos sq).trans (area_bound d k N)
        rw [lower]
        unfold next at cc
        cases live : inPrimeInterval f.S.base f.S.first.child q <;> rw [live] at cc
        · exact Work.extend (Work.fail (boundary_fail kw cc)) (Nat.zero_le _) (fixed_le _ _ _ _ _)
        · have u := suffix q rs
          have lim : (lookup q rs).length≤ h := u.length_le.trans (by simp only [List.length_cons] at small;omega)
          have sub := u.trans s
          have rest : ∀ R' rs', lookup q rs=R'::rs' → f.Active R' ∧ f.Later rs' := by
            intro R' rs' eq
            rw [eq] at sub
            exact ⟨List.mem_cons_of_mem _ (sub.subset List.mem_cons_self),(List.suffix_cons _ _).trans sub⟩
          exact ih _ lim rest (.internal q t) fit prime.pos _ kw cc
      have ev := Work.serve (U:=fare e d k N h) (h:=h) (by exact le_rfl) hw (one a reader b s p pos) jobs
      change PaidAt P e d k N (h+1) key (f.step R m rs)
      rw [step_eq]
      refine ev.extend le_rfl ?_
      rw [fare]
      change bill _ _ _ _ (rawFromInverse f.S.inverse N) (algebraicCap N f.S.inverse) _ (N.size+1)≤_
      rw [a.same]
      exact le_rfl

theorem root_paid (e : ℕ) (p : ℕ) (hp : p.size≤ bound k N) :
    PaidAt P e d k N (depth k) (f.root p) (f.top p) := by
  have kw := (root_width a.sized hp).trans (area_bound d k N)
  have go := (f.root_call p).mono ((root_bound a.sized hp).trans (enough d k N))
  rw [upper]
  unfold initial at go
  cases live : inPrimeInterval f.S.base f.S.first.parent p <;> rw [live] at go
  · exact Work.extend (Work.fail (boundary_fail kw go)) (Nat.zero_le _) (fixed_le _ _ _ _ _)
  · have pos := (ReachedAuxiliarySource.interval_iff f.rh f.grh _ _ _).mp live
    have len : (f.S.first::f.S.tail).length ≤ depth k := by
      rw [a.same];exact BitAuxiliaryQuotation.depth k N
    refine paid a reader e _ (f.S.first::f.S.tail) len ?_ (.source p) hp pos.1.pos _ kw go
    rintro R rs eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ⟨List.mem_cons_self,List.suffix_refl _⟩

end Field
theorem sources (late : 15≤ k) (reader : All P d) (engine : Price Field.dispatch (runner coefficient P) J e) :
    Sources J k := by
  refine ⟨area d k,fun N=>fare e d k N (depth k)+fixed e d k N,area_rate late d,?_,?_⟩
  · have f := fare_rate (X:=fun _=>Unit) late e d (depth k)
    exact f.add ((fixed_rate late e d).widen f.sign)
  apply Eventually.of_forall
  intro N f hs b c p hp bits t o hit
  have a : f.Valid k := ⟨hs,b,c⟩
  exact engine (by unfold area;omega) (by unfold area;omega) (Field.root_paid a reader e p hp) hit

end BitTape.Public
#print axioms BitTape.Public.sources
