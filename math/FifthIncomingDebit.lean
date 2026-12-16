module

public import FifthIncomingNormalization
public import FifthChildRootLaw
public import FifthChildSlopeGrid

@[expose] public section

/-! Astra 6.2. Integrating first-child failures on the original marked tape. -/
noncomputable section
namespace FifthIncomingDebit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization
open scoped Classical BigOperators Topology
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem vectorLength (u : Sampler) (k : ℕ) (f g : List (Option ℤ)→ℝ)
    (h : ∀xs, xs.length=k → f xs=g xs) :
    SamplerTransfer.vector u.mean k f=SamplerTransfer.vector u.mean k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean k (fun xs => f (z::xs)))=
      u.mean (fun z => SamplerTransfer.vector u.mean k (fun xs => g (z::xs)))
    congr 1
    funext z
    exact ih _ _ (fun xs ls => h (z::xs) (by simp [ls]))

private theorem decoded {k : ℕ} {xs : List (Option ℤ)} (h : xs.length=k) :
    none∉xs ↔ xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode k xs) := by
  constructor
  · intro complete
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · let j : Fin xs.length := ⟨i,h.symm ▸ hi⟩
      have nonempty : xs.get j ≠ none := fun z => complete (List.mem_iff_get.mpr ⟨j,z⟩)
      cases hz : xs.get j with
      | none => exact (nonempty hz).elim
      | some a =>
        have get : xs[i]?=some (some a) := (List.getElem?_eq_getElem j.isLt).trans (congrArg some hz)
        simp only [VectorCoefficientLaw.listed,List.getElem?_ofFn,dif_pos hi,
          PhysicalFiniteSampler.decode,get,Option.join,Option.getD,Option.bind,id_eq] <;> rfl
    · have get : xs[i]? = none := List.getElem?_eq_none (by omega)
      simp only [VectorCoefficientLaw.listed,List.getElem?_ofFn,dif_neg hi,get]
  · intro eq
    rw [eq]
    intro h
    change none ∈ List.ofFn (fun i : Fin k => some (PhysicalFiniteSampler.decode k xs i)) at h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact Option.some_ne_none _ hi

theorem markSupport {n q Q r : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (hs : admissible q Q r s) {xs : List (Option ℤ)} (len : xs.length=n+2) :
    marked Q r f s xs ↔ PhysicalFiniteSampler.accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) xs := by
  unfold marked PhysicalFiniteSampler.accepts
  rw [decoded len]
  simp only [hs,true_and,id_eq]
  constructor
  · rintro ⟨eq,hit⟩
    refine ⟨eq,?_⟩
    change FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))) q s.val
    rwa [←eq]
  · rintro ⟨eq,hit⟩
    change FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))) q s.val at hit
    exact ⟨eq,by rwa [←eq] at hit⟩

theorem originalMarkedConditional {N n q Q r : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (hs : admissible q Q r s)
    (e : (Fin (n+2)→ℤ)→ℝ)
    (pos : 0<DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
      (FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id
        (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)) (fun _ => 1))) :
    let u := originalSampler N large sp
    SamplerTransfer.vector u.mean (n+2) (fun xs => if marked Q r f s xs then e (PhysicalFiniteSampler.decode (n+2) xs) else 0)=
      SamplerTransfer.vector u.mean (n+2) (fun xs => if marked Q r f s xs then 1 else 0)*
        FifthChildRootLaw.conditionalMean N n Q r q f s e := by
  intro u
  let S := PhysicalFiniteSampler.accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
  have eq (a : (Fin (n+2)→ℤ)→ℝ) :
      SamplerTransfer.vector u.mean (n+2) (fun xs => if marked Q r f s xs then a (PhysicalFiniteSampler.decode (n+2) xs) else 0)=
        DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
          (FiniteGaussianRoot.mask S (PhysicalFiniteSampler.read id a)) := by
    rw [←originalSamplerTape N large sp]
    exact vectorLength u _ _ _ (fun xs len => by
      simpa only [S,FiniteGaussianRoot.mask,PhysicalFiniteSampler.read,id_eq] using
        (if_congr (markSupport f s hs len) rfl rfl :
          (if marked Q r f s xs then a (PhysicalFiniteSampler.decode (n+2) xs) else 0)=
            if S xs then a (PhysicalFiniteSampler.decode (n+2) xs) else 0))
  rw [eq e,show SamplerTransfer.vector u.mean (n+2) (fun xs => if marked Q r f s xs then 1 else 0)=
    DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2) (FiniteGaussianRoot.mask S (fun _ => 1))
    from eq (fun _ => 1)]
  unfold FifthChildRootLaw.conditionalMean
  let tape := DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
  let num := tape (FiniteGaussianRoot.mask S (PhysicalFiniteSampler.read id e))
  let den := tape (FiniteGaussianRoot.mask S (fun _ => 1))
  have den0 : den ≠ 0 := pos.ne'
  change num = den * (num / den)
  rw [mul_comm den, div_mul_cancel₀ _ den0]

theorem rootGuard : ∀ᶠ N : ℕ in atTop,
    ∀q : FifthChildRationalPopulation.Octave N,
      2<q.val ∧ q.val≤ShortScorePhysicalWidth.sigma N ∧
      (q.val:ℝ)≤exp ((N.size:ℝ)^2) := by
  filter_upwards [FifthChildRootLaw.width,FifthChildRationalPopulation.arithmetic] with N wide arith
  intro q
  obtain ⟨qp,_,qy⟩ := FifthChildRationalPopulation.octData q
  have a := arith q
  obtain ⟨space,_,small⟩ := wide q.val qp.pos qy
  have q2 := ((by decide : 2<32).trans_le a.widthLarge).trans a.widthGuard
  have p : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have h := (le_div_iff₀ p).mp space
  have wider : (q.val:ℝ)≤ShortScorePhysicalWidth.sigma N := by linarith only [h,p]
  exact ⟨q2,Nat.cast_le.mp wider,small⟩

theorem actualDeficiencyMass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,∀q : FifthChildRationalPopulation.Octave N,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
        (by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
            exact markedMean (originalSampler N large sp) (M N) f
              (fun Q r s _ => if FifthChildRationalPopulation.IsDeficient N q.val Q r s then 1 else 0)≤
                6*exp (-FifthOwnRationalPopulation.workScale N/2000000)) := by
  obtain ⟨C,_,h⟩ := FifthChildRationalPopulation.childOriginalLaw rh grh
  filter_upwards [h,rootGuard] with N law guard
  intro n q large sp f
  letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
  have ⟨q2,wide,small⟩ := guard q
  have prob := (law q).2.2.2.2.1
  exact (deficientRootMass (originalSampler N large sp) (M N) (y N) (childV N) f q2 wide small).trans
    (mul_le_mul_of_nonneg_left prob (by norm_num))

def rationalBad (C : ℝ) (N q Q r : ℕ) (s : ZMod q) : Prop :=
  FifthChildRationalPopulation.IsDeficient N q Q r s ∨ FifthChildRationalGrid.gridBad C N q Q r s

theorem actualRationalMass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀q : FifthChildRationalPopulation.Octave N,
      0<envSize (M N) ∧
      (by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
          exact FifthChildRationalGrid.markedMean q.val (M N)
            (fun Q r s => if rationalBad C N q.val Q r s then 1 else 0)≤
              exp (-FifthOwnRationalPopulation.workScale N/2000000)+exp (-FifthOwnRationalPopulation.workScale N/4000000)) ∧
      (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q.val,admissible q.val Q r s → ¬rationalBad C N q.val Q r s →
        FifthChildRationalPopulation.m N q.val/2≤((childBox q.val (y N) (M N) (childV N) Q r s).card:ℝ) ∧
        FifthChildSlopeGrid.actualClose N q.val Q r s≤
          13*(524290:ℝ)^2*(FifthChildRationalPopulation.m N q.val)^2/(ShortDescent.angleBins N:ℝ)) := by
  obtain ⟨CG,CG0,grid⟩ := FifthChildSlopeGrid.actualSlopeOriginalLaw rh grh
  obtain ⟨CR,_,rational⟩ := FifthChildRationalPopulation.childOriginalLaw rh grh
  refine ⟨CG,CG0,?_⟩
  filter_upwards [grid,rational] with N grid rat
  intro q
  letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
  have ⟨gbad,gcut,_⟩ := grid q
  have ⟨env,_,_,_,rbad,rcut⟩ := rat q
  refine ⟨env,?_,?_⟩
  · let R (Q r : ℕ) (s : ZMod q.val) : ℝ := if FifthChildRationalPopulation.IsDeficient N q.val Q r s then 1 else 0
    let G (Q r : ℕ) (s : ZMod q.val) : ℝ := if FifthChildRationalGrid.gridBad CG N q.val Q r s then 1 else 0
    have er : FifthChildRationalGrid.markedMean q.val (M N) R=badProbability q.val (y N) (M N) (childV N) := by
      unfold FifthChildRationalGrid.markedMean badProbability badCount
      congr 1
      congr 1
      funext Q r
      rw [←sum_filter]
      rw [←Finset.sum_filter]
      have eq : (univ.filter (admissible q.val Q r)).filter (FifthChildRationalPopulation.IsDeficient N q.val Q r)=
        (univ : Finset (ZMod q.val)).filter (deficient q.val (y N) (M N) (childV N) Q r) := by
        ext s
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
      rw [eq]
      simp only [sum_const,nsmul_eq_mul,mul_one]
    have cmp := FifthChildRationalGrid.markedMono q.val (M N)
      (fun Q r s => if rationalBad CG N q.val Q r s then 1 else 0) (fun Q r s => R Q r s+G Q r s)
      (by
        intro Q _ r _ s _
        by_cases hr : FifthChildRationalPopulation.IsDeficient N q.val Q r s <;>
          by_cases hg : FifthChildRationalGrid.gridBad CG N q.val Q r s <;>
          simp [rationalBad,R,G,hr,hg])
    have add : FifthChildRationalGrid.markedMean q.val (M N) (fun Q r s => R Q r s+G Q r s)=
        FifthChildRationalGrid.markedMean q.val (M N) R+FifthChildRationalGrid.markedMean q.val (M N) G := by
      unfold FifthChildRationalGrid.markedMean originalMean
      simp_rw [show ∀Q r (s : ZMod q.val), (if admissible q.val Q r s then R Q r s+G Q r s else 0)=
        (if admissible q.val Q r s then R Q r s else 0)+(if admissible q.val Q r s then G Q r s else 0) by
        intro Q r s; split <;> simp_all]
      simp only [sum_add_distrib,add_div]
    exact cmp.trans (add.trans_le (add_le_add (er.trans_le rbad) gbad))
  · intro Q hQ r hr s hs good
    have notDef : ¬FifthChildRationalPopulation.IsDeficient N q.val Q r s := fun p => good (Or.inl p)
    have notGrid : ¬FifthChildRationalGrid.gridBad CG N q.val Q r s := fun p => good (Or.inr p)
    refine ⟨?_,gcut Q hQ r hr s hs notGrid⟩
    have eq := childBoxCount (y:=y N) (V:=childV N) hQ hr s hs
    rw [←eq]
    exact (rcut Q hQ r hr s hs notDef).1

def failure {d q : ℕ} (R : ℕ→ℕ→ZMod q→Prop)
    (B : ℕ→ℕ→ZMod q→(Fin d→ℤ)→Prop)
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : Prop :=
  R Q r s ∨ B Q r s (PhysicalFiniteSampler.decode d xs)

theorem integrate {N n q Hf : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (q2 : 2<q) (wide : q≤ShortScorePhysicalWidth.sigma N) (small : (q:ℝ)≤exp ((N.size:ℝ)^2))
    (env : 0<envSize Hf) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (R : ℕ→ℕ→ZMod q→Prop) (B : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→Prop) (ε : ℝ) (eps : 0≤ε)
    (support : ∀Q∈fieldPrimes Hf,∀r∈offsets Hf,∀s : ZMod q,admissible q Q r s →
      0<DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s))
          (fun _ => 1)))
    (good : ∀Q∈fieldPrimes Hf,∀r∈offsets Hf,∀s : ZMod q,admissible q Q r s → ¬R Q r s →
      FifthChildRootLaw.conditionalMean N n Q r q (f Q r) s (fun c => if B Q r s c then 1 else 0)≤ε) :
    markedMean (originalSampler N large sp) Hf f
      (fun Q r s xs => if failure R B Q r s xs then 1 else 0)≤
      6*(FifthChildRationalGrid.markedMean q Hf (fun Q r s => if R Q r s then 1 else 0)+ε) := by
  let u := originalSampler N large sp
  let rFlag (Q r : ℕ) (s : ZMod q) : ℝ := if admissible q Q r s then (if R Q r s then 1 else 0) else 0
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have bound (Q : ℕ) (hQ : Q∈fieldPrimes Hf) (r : ℕ) (hr : r∈offsets Hf) (s : ZMod q) :
      SamplerTransfer.vector u.mean (n+2)
        (fun xs => if marked Q r (f Q r) s xs then (if failure R B Q r s xs then 1 else 0) else 0)≤
        6/(q:ℝ)*rFlag Q r s+(6/(q:ℝ))*ε := by
    have cap := actualRootCap (Q:=Q) (r:=r) u (f Q r) q2 wide small s
    have nonneg : 0≤6/(q:ℝ)*ε := mul_nonneg (div_nonneg (by norm_num) q0.le) eps
    by_cases ad : admissible q Q r s
    · by_cases rat : R Q r s
      · have hit (xs : List (Option ℤ)) : failure R B Q r s xs := Or.inl rat
        simpa only [rFlag,if_pos ad,if_pos rat,if_pos (hit _),mul_one] using
          cap.trans (le_add_of_nonneg_right nonneg)
      · let v (c : Fin (n+2)→ℤ) : ℝ := if B Q r s c then 1 else 0
        have ident := originalMarkedConditional (Q:=Q) (r:=r) large sp (f Q r) s ad v (support Q hQ r hr s ad)
        change SamplerTransfer.vector u.mean (n+2) _= _ at ident
        simp only [failure,rat,false_or,rFlag,if_pos ad,if_false,mul_zero,zero_add]
        rw [ident]
        have root0 : 0≤SamplerTransfer.vector u.mean (n+2) (fun xs => if marked Q r (f Q r) s xs then 1 else 0) := by
          calc
            (0:ℝ) = SamplerTransfer.vector u.mean (n+2) (fun _ => 0) := (FifthWindowCase.vectorConst u 0 _).symm
            _ ≤ _ := FiniteGaussianRoot.listOrdered u.mean u.mono _ _ _ (fun _ => by split <;> norm_num)
        exact mul_le_mul_of_nonneg_left (good Q hQ r hr s ad rat) root0 |>.trans
          (mul_le_mul_of_nonneg_right cap eps)
    · have no (xs) : ¬marked Q r (f Q r) s xs := fun h => ad h.1
      simp only [no,if_false,rFlag,ad,mul_zero,zero_add]
      rw [FifthWindowCase.vectorConst]
      exact nonneg
  unfold markedMean
  simp_rw [vectorSum]
  have step := originalMono Hf _ (fun Q r => ∑s : ZMod q,(6/(q:ℝ)*rFlag Q r s+6/(q:ℝ)*ε))
    (fun Q hQ r hr => sum_le_sum (s:=univ) (fun s _ => bound Q hQ r hr s))
  refine step.trans_eq ?_
  have each (Q r : ℕ) : (∑s : ZMod q, (6/(q:ℝ)*rFlag Q r s+6/(q:ℝ)*ε))=
      6/(q:ℝ)*(∑s : ZMod q,rFlag Q r s)+6*ε := by
    simp only [sum_add_distrib,←mul_sum,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    field_simp [q0.ne']
  simp_rw [each]
  have origAdd (A B : ℕ→ℕ→ℝ) : originalMean Hf (fun Q r => A Q r+B Q r)=originalMean Hf A+originalMean Hf B := by
    unfold originalMean
    simp only [sum_add_distrib,add_div]
  rw [origAdd,originalScale,FifthOwnRationalPopulation.meanConst Hf env]
  unfold FifthChildRationalGrid.markedMean
  dsimp only [rFlag]
  ring

/-- The source sees the rational/grid loss and the root-conditional loss on
the same original distribution. The latter estimate is the analytic field
input on good labels of the actual child box. -/
theorem actualFirstChildMass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N →
    ∀q : FifthChildRationalPopulation.Octave N,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2))
      (B : ℕ→ℕ→ZMod q.val→(Fin (n+2)→ℤ)→Prop) (ε : ℝ),0≤ε →
      (by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
          exact ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q.val,admissible q.val Q r s →
            FifthChildRationalPopulation.m N q.val/2≤((childBox q.val (y N) (M N) (childV N) Q r s).card:ℝ) →
            FifthChildSlopeGrid.actualClose N q.val Q r s≤
              13*(524290:ℝ)^2*(FifthChildRationalPopulation.m N q.val)^2/(ShortDescent.angleBins N:ℝ) →
            FifthChildRootLaw.conditionalMean N n Q r q.val (f Q r) s (fun c => if B Q r s c then 1 else 0)≤ε) →
      (by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
          exact markedMean (originalSampler N large sp) (M N) f
            (fun Q r s xs => if failure (rationalBad C N q.val) B Q r s xs then 1 else 0)≤
              6*(exp (-FifthOwnRationalPopulation.workScale N/2000000)+
                exp (-FifthOwnRationalPopulation.workScale N/4000000)+ε)) := by
  obtain ⟨C,C0,rational⟩ := actualRationalMass rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [rational,rootGuard,FifthChildRootLaw.conditional] with N rat guard root
  intro n deg q large sp f B ε eps good
  letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
  have ⟨_,_,qy⟩ := FifthChildRationalPopulation.octData q
  have ⟨q2,wide,small⟩ := guard q
  have ⟨env,paid,shape⟩ := rat q
  have first := integrate large sp q2 wide small env f (rationalBad C N q.val) B ε eps
    (fun Q _ r _ s hs => (root n Q r q.val deg q2 qy (f Q r) s hs).1)
    (fun Q hQ r hr s hs h => good Q hQ r hr s hs (shape Q hQ r hr s hs h).1 (shape Q hQ r hr s hs h).2)
  exact first.trans (mul_le_mul_of_nonneg_left (add_le_add_left paid ε) (by norm_num))

theorem debitAtRoot {N n q P : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (keep : ℕ→ℕ→ZMod q→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop)
    (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) (η : ℝ)
    (mass : markedMean (originalSampler N large sp) (M N) f (fun Q r s xs => if bad Q r s xs then 1 else 0)≤η)
    (energy : sourceCoefficientEnergy (originalSampler N large sp) q (y N) (childY N) (M N) (V N) P f
      (fun Q r s => sourceWeight q (y N) (M N) (V N) P Q r (threshold N) (keep Q r s))≤
        (66+624*(N.size:ℝ)^30760)*((D N)^(194:ℝ)/(q:ℝ))^2) :
    markedMean (originalSampler N large sp) (M N) f (fun Q r s xs => if bad Q r s xs then
      sourceLoad (y N) (childY N) (M N) (V N) P f
        (fun Q r s => sourceWeight q (y N) (M N) (V N) P Q r (threshold N) (keep Q r s)) Q r s xs else 0)≤
      sqrt (66+624*(N.size:ℝ)^30760) * |(D N)^(194:ℝ)/(q:ℝ)| * sqrt η := by
  let u := originalSampler N large sp
  let w := fun Q r s => sourceWeight q (y N) (M N) (V N) P Q r (threshold N) (keep Q r s)
  have base := publicDebit u (y N) (childY N) (M N) (V N) P f w bad
  have up := mul_le_mul (sqrt_le_sqrt energy) (sqrt_le_sqrt mass) (sqrt_nonneg _) (sqrt_nonneg _)
  refine base.trans (up.trans_eq ?_)
  rw [sqrt_mul (by positivity : 0≤(66+624*(N.size:ℝ)^30760)),sqrt_sq_eq_abs]

end FifthIncomingDebit

#print axioms FifthIncomingDebit.actualFirstChildMass
#print axioms FifthIncomingDebit.debitAtRoot
