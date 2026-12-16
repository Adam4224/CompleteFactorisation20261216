module

public import LateMainSourceDebit
public import PhysicalLateMainAssembly
public import MainRoutedTopNormalization
public import FifthActiveDebit

@[expose] public section

/-! Astra 6.2. First selected debit on every late main source window.
The actual lost own sites and the marked tests share the original Option word. -/
noncomputable section
namespace LateMainSourceFirstStep
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards)
open NativeLateMainIncoming (Incoming incomingData pool)
open NativeLateMainRootTape (originalSampler)
open NativeLateMainFixedCount (centre)
open FifthIncomingPublic (BaseFamily markedMean)
open MainPrivateGenusLimit (Rough)
open LateMainSourceIncidence (originalLoss incomingDebit)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 13300000
set_option maxRecDepth 22000

def children (k N : ℕ) (i : Fin 5) : Finset ℕ :=
  (pool k N).filter (·≤childCeiling k N i)

abbrev Child (k N : ℕ) (i : Fin 5) := {q : ℕ // q∈children k N i}

def address {k N : ℕ} {i : Fin 5} (q : Child k N i) : Incoming k N :=
  ⟨q.val,(mem_filter.mp q.property).1⟩

theorem bound {k N : ℕ} {i : Fin 5} (q : Child k N i) : q.val≤childCeiling k N i :=
  (mem_filter.mp q.property).2

instance {k N : ℕ} {i : Fin 5} (q : Child k N i) : Fact q.val.Prime :=
  ⟨(incomingData (address q)).1⟩

theorem harmonicBound (k N : ℕ) (i : Fin 5) :
    (∑q : Child k N i,(1:ℝ)/(q.val:ℝ))≤1+log (childCeiling k N i:ℝ) := by
  have sub : children k N i⊆Icc 1 (childCeiling k N i) := by
    intro q hq
    let x : Child k N i := ⟨q,hq⟩
    exact mem_Icc.mpr ⟨(incomingData (address x)).1.pos,bound x⟩
  have e := harmonic_le_one_add_log (childCeiling k N i)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at e
  simp only [Rat.cast_inv,Rat.cast_natCast] at e
  rw [show (univ : Finset (Child k N i))=(children k N i).attach from
    Finset.univ_eq_attach (children k N i)]
  rw [show (∑q∈(children k N i).attach,(1:ℝ)/(q.val:ℝ))=∑q∈children k N i,(1:ℝ)/(q:ℝ) by
    exact sum_attach (children k N i) (fun q : ℕ => (1:ℝ)/(q:ℝ))]
  exact (sum_le_sum_of_subset_of_nonneg sub
    (fun q _ _ => div_nonneg zero_le_one (Nat.cast_nonneg q))).trans (by simpa only [one_div] using e)

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(i : Fin 5) (s : ℕ),Bands N i s →
    ∀(n : ℕ),n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (_env : 0<envSize (M N)),
    let f:=base.form
    let u:=originalSampler k N large
    let η:=LateMainSourceSelection.charge*(D N)^(-7*B N)
    ∀bad : ∀q : Child k N i,ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop,
      let mass:=fun q : Child k N i=>markedMean u (M N) f (q:=q.val)
        (fun Q r t xs=>if bad q Q r t xs then 1 else 0)
      originalLoss u (fun q : Child k N i=>q.val) bad k N n i (lowEdge s) f≤
        (D N)^(130:ℝ)*(3*(∑q : Child k N i,mass q/(q.val:ℝ))+
          6*sqrt η*(1+log (childCeiling k N i:ℝ))) := by
  filter_upwards [LateMainSourceDebit.original late rh grh,actualGuards late,
    PhysicalLateMainAssembly.tagRange late,MainRoutedTopNormalization.bandTags,
    NativeLateMainFixedCentre.pointwise late rh,geometry] with N debit guards window tags fixed geo
  intro nz odd rough i s band n deg G irr mon bd base large env f u η bad mass
  let P:=lowEdge s
  have gate := guards i s band
  have qQ (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (q : Child k N i) : q.val<Q :=
    ((bound q).trans_lt gate.childAboveTag).trans_le
      ((by omega : P≤2*P).trans (gate.upperTag.trans (fieldPrimeData hQ).2.1.le))
  have qV (q : Child k N i) : q.val≤sourceWidth k N i/2 := (bound q).trans gate.childUnderWidth
  have qN (q : Child k N i) : ¬q.val∣N :=
    rough q.val (incomingData (address q)).1 (((bound q).trans gate.childAboveTag.le).trans
      ((by omega : P≤2*P).trans (window i s band)))
  have weight (p : ℕ) (hp : p∈sourcePrimes P) : 0≤centre k N i p := by
    obtain ⟨m0,dL,cL,_,_⟩ := fixed i p ((tags i s band).2 p hp).1
    exact (div_nonneg (mul_nonneg m0.le ((exp_pos _).le.trans dL)) (by norm_num)).trans cL
  have anchor (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) :
      FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ) := (base.valid Q hQ r hr).2.2.2.1
  have price (q : Child k N i) :
      incomingDebit (k:=k) (N:=N) u i P f (bad q)≤(D N)^(130:ℝ)/(q.val:ℝ)*
        (3*mass q+6*sqrt η) :=
    debit odd rough i s band (address q) (bound q) n deg irr mon bd base large env (bad q)
  refine (LateMainSourceIncidence.averaged u (fun q : Child k N i=>q.val) bad i
    gate.tagAboveSmooth qQ qV qN weight f anchor).trans ((sum_le_sum (fun q _=>price q)).trans ?_)
  have regroup (q : Child k N i) :
      (D N)^(130:ℝ)/(q.val:ℝ)*(3*mass q+6*sqrt η)=
        (D N)^(130:ℝ)*(3*(mass q/(q.val:ℝ))+6*sqrt η*(1/(q.val:ℝ))) := by ring
  simp_rw [regroup,←mul_sum,sum_add_distrib]
  have a : (∑q : Child k N i,3*(mass q/(q.val:ℝ)))=3*(∑q : Child k N i,mass q/(q.val:ℝ)) := by rw [mul_sum]
  have b : (∑q : Child k N i,6*sqrt η*(1/(q.val:ℝ)))=6*sqrt η*(∑q : Child k N i,1/(q.val:ℝ)) := by rw [mul_sum]
  rw [a,b]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (harmonicBound k N i) (by positivity : 0≤6*sqrt η)) _)
    (rpow_nonneg (zero_le_one.trans geo.1) _)

end LateMainSourceFirstStep
set_option linter.hashCommand false in
#print axioms LateMainSourceFirstStep.actual
