module

public import BitTapePrivateEntryData
public import BitTapePrivateEntryForm
public import BitTapeSupplyBlock

@[expose] public section

/-! Reconstruct the exact private main field, schedule cursors, and bad
integer from the packet and its checked metadata reader. The resulting
closures stay internal to the short tree evaluation. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num integer)
open BitTape.Probe.Cache (packet Prepared Load objectCode context entry allowance cost)
open BitTape.Opening (limit)
open BitTape.Probe
open BitYCost (Call Within)
open BitYBackend (Rate)
open BitYPrivate (InitGeometry)
open BitYField (prime offset form xs bad budget)
open BitYNumber (topTree schedTree openFee)
open Filter
set_option maxHeartbeats 3000000
set_option maxRecDepth 35000
set_option synthInstance.maxSize 90000
set_option autoImplicit false

def scheduleKey := T.outer.fst.fst.snd.fst
def number := T.arg.snd.fst.fst
def top := T.app (.app BitYNumber.topCode scheduleKey) number
def sched := T.app (.app BitYNumber.scheduleCode scheduleKey) number
def badCode := T.fst (.app (.mk (.literal BitYSetup.metadata) (.fst (.snd .arg))) (.literal .nil))
def collect := T.mk number (.mk qVal (.mk rVal (.mk nVal (.mk badCode (.mk oracle (.mk top sched))))))
def reader := T.pair (.app (.lam collect) (.app (.literal objectCode) .arg)) .nil

def quota (k N : ℕ) := BitYFlagPhysical.limit k N+cost k N+15+N.size+BitYNumber.price k N
def work (k N : ℕ) :=
  Supply.size k N + quota k N + cost k N + openFee k N + allowance k N (limit k N) + 700

variable {k N : ℕ}
theorem work_rate (late : 15 ≤ k) : Rate (X:=fun _=>Unit) 0 (fun N _=>work k N) := by
  obtain ⟨m,e⟩ := BitYFlagPhysical.limit_small k
  have small : Rate (X:=fun _=>Unit) 0 (fun N _=>BitYFlagPhysical.limit k N) :=
    ((Rate.bits.add (.c 2)).pow m).mono (Eventually.of_forall fun _ _=>e _)
  have q := (((small.add (Cache.price late)).add (.c 15)).add Rate.bits).add (BitYNumber.small_fee k).1
  exact (((((Supply.size_rate late).add q).add (Cache.price late)).add (BitYNumber.small_fee k).2).add
    (Cache.allowance_rate late)).add (.c 700)

variable [NeZero N] (l : Load k N)
def geom : InitGeometry k N := ⟨_,_,l.dn,l.dm,l.D⟩

theorem field_eq : (l.table none).bad=bad (geom l) := by rw [l.sound]; rfl

theorem reconstruct (x : l.D.Probes) (u : List Bool)
    (fit : TreeIO.width (packet l x u) ≤ Supply.size k N)
    (ready : Prepared l x u) (bd : BitYField.Bounds (geom l))
    (geo : BitYSource.Allowance.Geometry k N (prime (geom l)) (offset (geom l))) :
    ∃ a : Setting k N, a.key=packet l x u ∧
      a.source=BitYSparse.privateTrial l.D l.rh l.grh l.table ∧ a.Visible reader (work k N) := by
  obtain ⟨y,g,_,ins,obj,ev,_⟩ := ready
  let d := geom l
  let ρ := T.pair (context l x y g) (.pair collect (.pair (packet l x u) reader))
  have arg : Within .arg ρ (.pair g (.pair (entry l y) (Cache.data l x))) 2 := Within.arg
  have S := arg.right.left
  have index : Within scheduleKey ρ (num k) 7 := Within.outer.fst.fst.snd.fst
  have hn : Within number ρ (num N) 5 := S.fst
  have deg : Within nVal ρ (num d.n) 6 := S.snd.fst
  have cursor : Within top ρ (topTree k N) 25 :=
    Within.app (Within.app .lam index .lam) hn (BitYNumber.top_body k N ρ)
  have schedule : Within sched ρ (schedTree k N) (openFee k N+16) :=
    (Within.app (Within.app .lam index .lam) hn (BitYNumber.schedule_body k N ρ)).mono (by omega)
  obtain ⟨v,run,rep⟩ := Cache.resident l ins none
  have md : Within (.mk (.literal BitYSetup.metadata) (.fst (.snd .arg))) ρ
      (Cache.metaFn (entry l y)) 6 := (Within.literal (y:=BitYSetup.metadata)).mk S
  have badRead : Within badCode ρ (integer (bad d)) (cost k N+9) := by
    have eq : v.left=integer (bad d) := (show v.left=integer (l.table none).bad from rep.1).trans
      (congrArg integer (field_eq l))
    rw [←eq]
    exact (run.run md (Within.literal (y:=.nil))).fst.mono (by omega)
  obtain ⟨q,r,_⟩ := extract d arg obj.1
  obtain ⟨s,hq,hr,hdeg,same,ok,ora⟩ := build d arg deg obj.1 obj.2.1 bd
  have q' : Within qVal ρ (num s.Q) 12 := by rw [hq];exact q
  have r' : Within rVal ρ (num s.r) 12 := by rw [hr];exact r
  have n' : Within nVal ρ (num s.n) 6 := by rw [hdeg];exact deg
  let a : Setting k N := ⟨l.rh,l.grh,s,bad d,packet l x u⟩
  have assembled : Within collect ρ a.data (quota k N+cost k N+openFee k N+600) := by
    have pay := hn.mk (q'.mk (r'.mk (n'.mk (badRead.mk (ora.mk (cursor.mk schedule))))))
    have eq : budget d=quota k N := rfl
    exact pay.mono (by omega)
  refine ⟨a,rfl,?_,?_,?_,ok _ ?_,?_,?_⟩
  · change BitYSource.single l.rh l.grh N s.Q s.r (BitPrivateNumberSchedule.top k N) (BitPrivateNumberSchedule.schedule k N) s.f s.xs (bad d) = _
    rw [same]
    unfold BitYSparse.privateTrial
    rw [field_eq] <;> rfl
  · apply Call.body
    exact (Within.app .lam (ev.run .literal Within.arg) assembled).mono (by unfold work;omega)
  · exact fit.trans (by unfold work;omega)
  · change quota k N ≤ _
    unfold work;omega
  · change BitYSource.Allowance.Geometry k N s.Q s.r
    rw [hq,hr]
    exact geo
  · unfold work quota;omega

theorem geometry (late : 15 ≤ k) : GeometrySpec reader k := by
  refine ⟨work k,work_rate late,?_⟩
  filter_upwards [BitYField.bounds late,BitYSource.Allowance.geometry late,Probe.fields_small late]
    with N bd shape small
  intro _ _ _ nz l x u short prep
  have mem := Finset.mem_product.mp (Finset.mem_sigma.mp l.D.z.property).1
  exact reconstruct l x u (Supply.ctx_size l x small short) prep (bd _) (shape l.pos mem.1 mem.2)

theorem uniform : ∃ D : T, ∀ k,15 ≤ k → GeometrySpec D k := ⟨reader,fun _=>geometry⟩
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.uniform
