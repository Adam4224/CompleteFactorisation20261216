module

public import BitYFieldForm

@[expose] public section

noncomputable section
namespace BitYField
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open BitYFlag (RData RTape)
open BitYFlagPhysical (enough)
open BitYBaseCalls (Coefficients)
open BitYSetup.Field (baseForm formBits)
open BitYPre (indexed)
open BitYBackend (Rate Cost)
open Filter
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {k N n m Q r B : ℕ} {ρ x y z u v t a b g : T}

variable (d : InitGeometry k N)
open BitYFlagPhysical (limit limit_small)
open RoughReachedSetupData (numbers numbers_exact)
open LateUniformProbeFamily (width)
open RoughFieldProbeComposition (Records)

noncomputable def bad := (d.table none).bad
noncomputable def budget := limit k N+d.metadataFee+15+N.size+BitYNumber.price k N

theorem budget_rate {X : ℕ → Type} (late : 15≤k) (v : ∀ N, X N → InitGeometry k N) :
    Rate 0 (fun N s => budget (v N s)) := by
  obtain ⟨m,r⟩ := limit_small k
  have u : Rate (X:=X) 0 (fun N _ => limit k N) :=
    ((Rate.bits.add (Rate.c 2)).pow m).mono (Eventually.of_forall fun _ _ => r _)
  exact (((u.add (initialized_metadata_rate late v)).add (Rate.c 15)).add Rate.bits).add
    (BitYNumber.small_fee k).1

theorem budget_tables : BitYSource.Tables N (BitPrivateNumberSchedule.top k N)
    (BitPrivateNumberSchedule.schedule k N) (BitYNumber.topTree k N) (BitYNumber.schedTree k N) (budget d) :=
  BitYNumber.tables (Nat.le_add_left _ _)

theorem bad_read (p : Records d.n d.m) (len : p.2.length=N.size) (r : T)
    (same : let _ := d.nz; ∀ i,BitIntegerProbeCursor.recordForm p len i=(d.data.P i).form)
    (installed : BitYSetup.Installed p len r d.metadataFee (250*(N.size+1)^2))
    (table : Within (index 9) ρ (.pair BitYSetup.metadata (BitYSetup.σ N d.n d.m r)) 20) :
    Within (T.arg.fst.lam.app ((index 9).app T.nil.literal)) ρ (integer (bad d)) (d.metadataFee+30) := by
  let _ := d.nz
  have h := installed_column_reads installed
  have eq : BitPrivateInitializedSlot.cache N (BitIntegerProbeCursor.recordForm p len) (width N)=d.table :=
    funext (BitPrivateInitializedSlot.cache_eq d.data.P (BitIntegerProbeCursor.recordForm p len) same (width N))
  rw [eq] at h
  obtain ⟨v,run,rep⟩ := h none
  unfold bad
  rw [←rep.bad]
  exact (Within.app .lam (run.run table Within.literal) Within.arg.fst).mono (by omega)

structure Bounds (d : InitGeometry k N) : Prop where
  degree : d.n ≤ budget d
  q : (prime d).size ≤ budget d
  r : (offset d).size ≤ budget d
  head : BitYFlag.headCost N d.n (prime d) (offset d) ≤ budget d
  len : (xs d).length ≤ budget d
  coord : ∀ i,(BitYSetup.Field.Guard.read (xs d) i).natAbs.size ≤ budget d
  badSize : (bad d).natAbs.size ≤ N.size^3+1

theorem bounds (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ d : InitGeometry k N, Bounds d := by
  filter_upwards [enough late,BitYSparse.geometry_data late,initialized_degree_widths late] with N e big deg
  intro d
  let _ := d.nz
  obtain ⟨fit,_,_⟩ := e _ _ d.dn d.dm d.data
  obtain ⟨h,_,q,r,l,w⟩ := fit none
  have le : BitYFlagPhysical.price k N d.n d.m ≤ budget d :=
    (Nat.le_add_right _ N.size).trans (Nat.le_add_right _ _)
  refine ⟨(deg d).1.trans (by unfold budget; omega),q.trans le,r.trans le,
    (Nat.le_add_left _ _).trans (h.trans le),l.trans le,fun i => (w i).trans le,?_⟩
  obtain ⟨degree,coeff⟩ := big d.n d.m d.dn d.dm d.data none
  have degree' : LateOpenedFamilyBudget.levels (s:=N.size) d.n d.m none+2≤N.size := by omega
  change (numbers (d.data.P none) (width N)).bad.natAbs.size≤_
  rw [(numbers_exact (d.data.P none) _).1]
  have hh := Nat.size_le_size (NativeProbeDeterminantHeight.native_D_size (d.data.P none) d.data.large degree' coeff)
  rw [Nat.size_pow] at hh
  exact hh
end BitYField
#print axioms BitYField.bounds
#print axioms BitYField.budget_rate
