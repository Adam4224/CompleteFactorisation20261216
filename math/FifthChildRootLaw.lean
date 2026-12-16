module

public import FifthIncomingPublic
public import FifthChildAlgebra

@[expose] public section

/-! Astra 6.2. Conditioning the original dyadic coefficient tape on the
single admissible public polynomial root at the queried child. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
namespace FifthChildRootLaw
open Finset Real Filter FifthWindowCase FifthIncoming IntegerInputScales
open scoped BigOperators Classical Topology

def event {n q Q r : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q) : Set (Fin (n+2)→ℤ) :=
  {c | FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed c)) q s.val}

def system {n q Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (q2 : 2<q) (hs : admissible q Q r s) : CompatibleFiniteRoots.System Unit (n+2) where
  p := fun _ => q
  r := fun _ => 1
  prime := fun _ => inferInstance
  cop := fun i k ne => False.elim (ne (Subsingleton.elim i k))
  value := fun _ _ => s
  base := fun _ _ => FifthIncomingPublic.modularValue s f
  mult := fun _ _ => 2*((Q:ZMod q)*s-r)
  distinct := fun _ _ _ _ => Subsingleton.elim _ _
  degree := fun _ => by change 1≤n+2; omega
  invert := fun _ _ => mul_ne_zero (fun z => not_le.mpr q2 (Nat.le_of_dvd (by decide : 0<2)
    ((ZMod.natCast_eq_zero_iff 2 q).mp z))) (sub_ne_zero.mpr (Ne.symm hs))

theorem systemSize {n q Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (q2 : 2<q) (hs : admissible q Q r s) :
    (system f s q2 hs).modulus=q ∧ (system f s q2 hs).index=q := by
  simp [system,CompatibleFiniteRoots.System.modulus,CompatibleFiniteRoots.System.index]

theorem modular {n q Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (c : Fin (n+2)→ℤ) :
    FifthIncomingPublic.modularValue s (sampledForm Q r f (VectorCoefficientLaw.listed c))=
      FifthIncomingPublic.modularValue s f+2*((Q:ZMod q)*s-r)*(∑i : Fin (n+2),(c i:ZMod q)*s^(i:ℕ)) := by
  have atOne (F : FieldIncidences.Form (n+2)) :
      (FieldIncidences.evaluation F (s.val,1):ZMod q)=FifthIncomingPublic.modularValue s F := by
    rw [FifthSourceIdealPair.castEvaluation]
    simp [ProjectiveRoots.homogeneous,FifthIncomingPublic.modularValue,ZMod.natCast_zmod_val]
  have known := congrArg (fun z : ℤ => (z:ZMod q)) (FifthSourceIdealPair.listedObservation (Q:=Q) (r:=r) f (s.val,1) c)
  push_cast at known
  rw [atOne,atOne] at known
  have m : (FifthSourceIdealPair.multiplier Q r (s.val,1):ZMod q)=2*((Q:ZMod q)*s-r) := by
    simp [FifthSourceIdealPair.multiplier,ZMod.natCast_zmod_val]
  have t : (ScalarCoefficientPlane.target n ((s.val:ℕ):ℤ) 1 c:ZMod q)=∑i : Fin (n+2),(c i:ZMod q)*s^(i:ℕ) := by
    simp [ScalarCoefficientPlane.target,EvaluationPlane.homogeneous,ZMod.natCast_zmod_val]
  simpa only [m,Prod.fst,Prod.snd,Nat.cast_one,t] using known

theorem systemEvent {n q Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (q2 : 2<q) (hs : admissible q Q r s) : (system f s q2 hs).event=event (Q:=Q) (r:=r) f s := by
  let g := system f s q2 hs
  ext c
  change ResidueVectorMass.residues g.modulus c∈g.solutions ↔ FieldIncidences.isRoot _ q s.val
  rw [CompatibleFiniteRoots.System.solutions,mem_filter]
  simp only [mem_univ,true_and]
  have root : FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed c)) q s.val ↔
      FifthIncomingPublic.modularValue s (sampledForm Q r f (VectorCoefficientLaw.listed c))=0 := by
    simp only [FieldIncidences.isRoot,FifthIncomingPublic.modularValue,ZMod.natCast_zmod_val]
  rw [root,modular]
  have coeff (i : Unit) (k : Fin (n+2)) :
      (ZMod.prodEquivPi g.p g.cop (ResidueVectorMass.residues g.modulus c k)) i=(c k:ZMod q) := by
    change (ZMod.prodEquivPi g.p g.cop ((c k:ℤ):ZMod (∏i,g.p i))) i=_
    rw [map_intCast]
    rfl
  constructor
  · intro valid
    have h := valid () (⟨0,by change 0<1;decide⟩ : Fin (g.r ()))
    simp only [CompatibleFiniteRoots.System.valid,coeff] at h
    exact h
  · intro valid i a
    simp only [coeff]
    exact valid

theorem width : ∀ᶠ N : ℕ in atTop,∀ q : ℕ,0<q → q≤childY N →
    let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
    let j := (N.size:ℝ)
    2≤σ/q ∧ log (1024*((mainDegree N:ℝ)+1))≤Real.pi*(σ/q)^2 ∧ (q:ℝ)≤exp (j^2) := by
  filter_upwards [FifthChildRationalPopulation.childExponent,FifthOwnRationalPopulation.mainRanges,
    FifthOwnSeparated.coefficientPrices,FifthOwnRationalPopulation.workTop.eventually_ge_atTop 1,
    InputDegreeScale.sizeTop.eventually_ge_atTop 4096,geometry,
    FifthOwnRationalPopulation.scaleTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with N child main sizes W1 large geo scale np
  intro q qp upper σ j
  let V := (parentV N:ℝ)
  have vp : 0<V := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have jp : 4096≤j := by change (4096:ℝ)≤(N.size:ℝ);exact_mod_cast large
  have j1 : 1≤j := by linarith only [jp]
  have j0 := zero_lt_one.trans_le j1
  have logQ := (log_le_log qr (Nat.cast_le.mpr upper)).trans child.2.1
  have qV : (q:ℝ)≤V^2 := (log_le_log_iff qr (pow_pos vp _)).mp (by
    rw [log_pow];change log (q:ℝ)≤2*log V
    linarith only [main.2.2.1,logQ,W1])
  have j10 : j≤j^10 := le_self_pow₀ j1 (by decide : (10:ℕ)≠0)
  have den : j≤σ/q := (le_div_iff₀ qr).mpr (by
    have u := mul_le_mul j10 qV qr.le (pow_nonneg j0.le _)
    change j*q≤((parentV N^2*N.size^10:ℕ):ℝ)
    simpa only [Nat.cast_mul,Nat.cast_pow,mul_comm,V,j] using u)
  have sizeR : (mainDegree N:ℝ)≤j := by
    change (mainDegree N:ℝ)≤(N.size:ℝ)
    exact_mod_cast (show mainDegree N≤N.size by omega)
  have cp : 0<1024*((mainDegree N:ℝ)+1) := mul_pos (by norm_num) (by linarith only [Nat.cast_nonneg (α:=ℝ) (mainDegree N)])
  have twice := mul_le_mul_of_nonneg_right jp j0.le
  have big := pow_le_pow_left₀ j0.le den 2
  have pi := le_mul_of_one_le_left (sq_nonneg (σ/q)) (by linarith only [Real.pi_gt_three] : 1≤Real.pi)
  have id := ShortDescent.workIdentity N (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
  have work := mul_le_mul_of_nonneg_right scale (zero_le_one.trans W1)
  change 1*FifthOwnRationalPopulation.workScale N≤ShortDescent.scale N*ShortDescent.work N at work
  rw [id,one_mul] at work
  have input := log_le_log (Nat.cast_pos.mpr np : (0:ℝ)<N) (by exact_mod_cast (Nat.lt_size_self N).le : (N:ℝ)≤2^N.size)
  rw [log_pow] at input
  have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have bit := mul_le_mul_of_nonneg_left (by linarith only [log2] : log 2≤1) j0.le
  change log (N:ℝ)≤j*log 2 at input
  refine ⟨(by linarith only [jp] : (2:ℝ)≤j).trans den,?_,?_⟩
  · nlinarith only [log_le_sub_one_of_pos cp,twice,big,sizeR,pi,jp]
  · apply (log_le_log_iff qr (exp_pos _)).mp
    rw [log_exp];nlinarith only [logQ,W1,work,input,bit,twice,jp]

def conditionalMean (N n Q r q : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (u : (Fin (n+2)→ℤ)→ℝ) : ℝ :=
  let F := DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
  let S := PhysicalFiniteSampler.accepts id (event (Q:=Q) (r:=r) f s)
  F (FiniteGaussianRoot.mask S (PhysicalFiniteSampler.read id u))/F (FiniteGaussianRoot.mask S (fun _ => 1))

theorem conditional : ∀ᶠ N : ℕ in atTop,∀ (n Q r q : ℕ) [Fact q.Prime],
    n+2=mainDegree N → 2<q → q≤childY N →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),admissible q Q r s →
      let σ := ShortScorePhysicalWidth.sigma N
      let S := PhysicalFiniteSampler.accepts id (event (Q:=Q) (r:=r) f s)
      0<DyadicCoefficientDraw.tape σ N.size (n+2) (FiniteGaussianRoot.mask S (fun _ => 1)) ∧
      ∀u : (Fin (n+2)→ℤ)→ℝ,(∀c,0≤u c ∧ u c≤1) →
      |conditionalMean N n Q r q f s u-FibreWeights.conditioned (CoefficientLaw.raw σ) id (event (Q:=Q) (r:=r) f s) u|
      ≤exp (-((N.size:ℝ)^9)) := by
  filter_upwards [width,FifthOwnSeparated.coefficientPrices] with N widths size
  intro n Q r q fact deg q2 top f s hs σ S
  let g := system f s q2 hs
  obtain ⟨modulo,index⟩ := systemSize f s q2 hs
  obtain ⟨flat,wide,imax⟩ := widths q (Fact.out : q.Prime).pos top
  rw [←deg] at wide
  have num : n+2≤N.size := by omega
  have bound (u) (ok : ∀c,0≤u c ∧ u c≤1) := DyadicSearchLaw.rootLaw g N.size σ size.1 size.2.2.1 num
    (modulo.symm ▸ flat) (modulo.symm ▸ wide) (index.symm ▸ imax) u ok
  have align := systemEvent f s q2 hs
  have z := bound (fun _ => 0) (by norm_num)
  rw [show g.event=event (Q:=Q) (r:=r) f s from align] at z
  refine ⟨z.1,?_⟩
  intro u ok
  have h := bound u ok
  rw [show g.event=event (Q:=Q) (r:=r) f s from align] at h
  exact h.2
end FifthChildRootLaw
#print axioms FifthChildRootLaw.conditional
