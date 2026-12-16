module

public import GuardedCantorScaleClasses

@[expose] public section

/-! Astra 6.2. Useful tape populations on a fixed raw quintic
and the exact finite split across raw models. -/
noncomputable section
namespace GuardedCantorUsefulTapes
open Polynomial CoefficientFibres GenusTwoCompositeDraw GuardedCantorStep
open GuardedCantorSetup GuardedCantorAffine GuardedCantorScaleClasses GuardedCantorSpecialize
open GuardedCantorScalar GuardedCantorClasses
open scoped Polynomial Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]

def drawCoordinates : Tape p ≃ CurveTuples.Draw (ZMod p) where
  toFun x := ((uCoeff x,vCoeff x),hCoeff x)
  invFun x := @Fin.addCases 4 4 (fun _ => ZMod p) (@Fin.addCases 2 2 (fun _ => ZMod p) x.1.1 x.1.2) x.2
  left_inv x := by
    funext i
    induction i using @Fin.addCases 4 4 with
    | left i =>
      induction i using @Fin.addCases 2 2 with
      | left c =>
        simp only [Fin.addCases_left]
        rfl
      | right c =>
        simp only [Fin.addCases_left,Fin.addCases_right]
        unfold vCoeff
        congr 1
        exact Fin.ext (by simp [Nat.add_comm])
    | right c =>
      simp only [Fin.addCases_right]
      unfold hCoeff
      congr 1
      exact Fin.ext (by simp [Nat.add_comm])
  right_inv x := by
    rcases x with ⟨⟨a,b⟩,c⟩
    apply Prod.ext
    · apply Prod.ext <;> funext i
      · change Fin.addCases (Fin.addCases a b) c (Fin.castAdd 4 (Fin.castAdd 2 i))=a i
        simp
      · unfold vCoeff
        have eq : (⟨(i:ℕ)+2,by omega⟩ : Fin 8)=Fin.castAdd 4 (Fin.natAdd 2 i) :=
          Fin.ext (by simp [Nat.add_comm])
        simp only [eq,Fin.addCases_left,Fin.addCases_right]
    · funext i
      unfold hCoeff
      have eq : (⟨(i:ℕ)+4,by omega⟩ : Fin 8)=Fin.natAdd 4 i := Fin.ext (by simp [Nat.add_comm])
      simp only [eq,Fin.addCases_right]

def fixedTapes (f : (ZMod p)[X]) := {x : Tape p // rawCurve x=f ∧ fieldValid x}

def admissibleCoordinates (f : (ZMod p)[X]) (x : CurveTuples.Pair (ZMod p)) : Prop :=
  Squarefree (CurveTuples.quad x.1) ∧ IsCoprime (CurveTuples.quad x.1) f

def rawEligible (f : (ZMod p)[X]) :=
  {z : Reduced f // z.1.u.natDegree=2 ∧ Squarefree z.1.u ∧ IsCoprime z.1.u f}

theorem leadingRaw {x : Tape p} (e : (rawCurve x).natDegree=5) : lead x≠0 := by
  intro z
  have b : (pack (hCoeff x)).degree<(3:ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | h
    · exact (packCoeff _ (3:Fin 4)).trans z
    · exact packHigh _ (by omega)
  have b' : (pack (hCoeff x)).natDegree≤2 := by
    by_cases z' : pack (hCoeff x)=0
    · simp [z']
    · have bl := (natDegree_lt_iff_degree_lt z').mpr b
      omega
  have uv : (rawPoint x).u.natDegree=2 := CurveTuples.degQuad _
  have vv : (rawPoint x).v.natDegree≤1 := by
    by_cases z' : (rawPoint x).v=0
    · simp [z']
    · have bl := (natDegree_lt_iff_degree_lt z').mpr (packDegree (vCoeff x))
      omega
  have mul : ((rawPoint x).u*pack (hCoeff x)).natDegree≤4 :=
    natDegree_mul_le.trans (by omega)
  have pow : ((rawPoint x).v^2).natDegree≤2 := natDegree_pow_le_of_le _ vv
  have sum := (natDegree_add_le _ _).trans (max_le mul (pow.trans (by decide)))
  change (rawCurve x).natDegree≤4 at sum
  omega

def fixedCoordinates (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f) :
    fixedTapes (p:=p) f ≃
      {x : CurveTuples.Pair (ZMod p) // CurveTuples.eligible f x ∧ admissibleCoordinates f x} :=
  (drawCoordinates.subtypeEquiv (fun x => by
    constructor
    · rintro ⟨e,h⟩
      exact ⟨e,h.2.2.1,e ▸ h.2.2.2⟩
    · rintro ⟨e,u,r⟩
      change rawCurve x=f at e
      have dep : (rawCurve x).natDegree=5 := (congrArg natDegree e).trans fd
      refine ⟨e,leadingRaw dep,?_,u,?_⟩
      · rwa [e]
      · rw [e]; exact r)).trans
    (CurveTuples.fibreEquiv f fd.le (admissibleCoordinates f))

def developedPair (x : CurveTuples.Pair (ZMod p)) : Pair (ZMod p) :=
  ⟨CurveTuples.quad x.1,pack x.2⟩

theorem developedMonic (x : CurveTuples.Pair (ZMod p)) : (developedPair x).u.Monic :=
  (monic_X_pow 2).add_of_left (by simpa using packDegree x.1)

theorem developedReduced (x : CurveTuples.Pair (ZMod p)) : (developedPair x).reduced := by
  have m := developedMonic x
  have d : (developedPair x).u.degree=(2:ℕ) := by
    rw [degree_eq_natDegree m.ne_zero,show (developedPair x).u.natDegree=2 from CurveTuples.degQuad _]
  exact ⟨(CurveTuples.degQuad x.1).le,d ▸ packDegree x.2⟩

def eligibleEquiv (f : (ZMod p)[X]) :
    {x : CurveTuples.Pair (ZMod p) // CurveTuples.eligible f x ∧ admissibleCoordinates f x}≃
      rawEligible f :=
  Equiv.ofBijective (fun x => ⟨⟨developedPair x.1,⟨developedMonic x.1,x.2.1⟩,developedReduced x.1⟩,
    CurveTuples.degQuad x.1.1,x.2.2⟩) (by
    constructor
    · intro a b e
      have e' : developedPair a.1=developedPair b.1 :=
        congrArg (fun z : rawEligible f => z.1.1) e
      apply Subtype.ext
      apply Prod.ext <;> funext i
      · have q := congrArg Pair.u e'
        change X^2+pack a.1.1=X^2+pack b.1.1 at q
        exact (packCoeff _ i).symm.trans ((congrArg (fun f : (ZMod p)[X] => f.coeff i) (add_left_cancel q)).trans (packCoeff _ i))
      · exact (packCoeff _ i).symm.trans
          ((congrArg (fun z : Pair (ZMod p) => z.v.coeff i) e').trans (packCoeff _ i))
    · rintro ⟨⟨z,adm,red⟩,ud,us,uc⟩
      have top : z.u.degree=(2:ℕ) := by rw [degree_eq_natDegree adm.1.ne_zero,ud]
      have cutU : (z.u-X^2).degree<(2:WithBot ℕ) := by
        change (z.u-X^2).degree<((2:ℕ):WithBot ℕ)
        rw [degree_lt_iff_coeff_zero]
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | h
        · change z.u.natDegree=2 at ud
          rw [coeff_sub,coeff_X_pow_self]
          have q := adm.1.leadingCoeff
          rw [←coeff_natDegree,ud] at q
          rw [q,sub_self]
        · change z.u.natDegree=2 at ud
          have cl := coeff_eq_zero_of_natDegree_lt (p:=z.u) (ud.trans_lt h)
          simp only [coeff_sub,cl,coeff_X_pow,if_neg (ne_of_gt h),sub_zero]
      have cutV : z.v.degree<(2:ℕ) := red.2.trans_eq top
      let x : CurveTuples.Pair (ZMod p) := (fun i => (z.u-X^2).coeff i,fun i => z.v.coeff i)
      have exU : (developedPair x).u=z.u := by
        change X^2+pack x.1=z.u
        rw [CoefficientFibres.packPolynomial 2 _ cutU]
        ring
      have exV : (developedPair x).v=z.v := CoefficientFibres.packPolynomial 2 _ cutV
      have cmp : developedPair x=z := by
        calc
          developedPair x = ⟨(developedPair x).u,(developedPair x).v⟩ := rfl
          _ = ⟨z.u,z.v⟩ := congrArg₂ Pair.mk exU exV
          _ = z := by cases z; rfl
      refine ⟨⟨x,?_,?_,?_⟩,?_⟩
      · change (developedPair x).u∣f-(developedPair x).v^2
        simpa [cmp] using adm.2
      · change Squarefree (developedPair x).u
        simpa [cmp] using us
      · change IsCoprime (developedPair x).u f
        simpa [cmp] using uc
      · apply Subtype.ext
        apply Subtype.ext
        exact cmp)

def fixedTapeEquiv (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f) :
    fixedTapes (p:=p) f ≃ rawEligible f :=
  (fixedCoordinates f fd sq).trans (eligibleEquiv f)

theorem fixedTapeCard (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f) :
    Nat.card (fixedTapes (p:=p) f)=Nat.card (rawEligible f) :=
  Nat.card_congr (fixedTapeEquiv f fd sq)

theorem fixedTapePoint (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (x : fixedTapes f) : ((fixedTapeEquiv f fd sq x).1.1)=rawPoint x.1 := rfl

def chosenTapes (F : Finset (ZMod p)[X]) : Finset (Tape p) :=
  Finset.univ.filter (fun x => fieldValid x ∧ rawCurve x∈F)

def tapesAt (f : (ZMod p)[X]) : Finset (Tape p) :=
  Finset.univ.filter (fun x => rawCurve x=f ∧ fieldValid x)

theorem tapeFibreCard (f : (ZMod p)[X]) : (tapesAt f).card=Nat.card (fixedTapes f) := by
  have e : {x // x∈tapesAt f} ≃ fixedTapes f :=
    Equiv.subtypeEquivRight fun x => by simp [tapesAt,fixedTapes]
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem chosenTapeCount (F : Finset (ZMod p)[X]) :
    (chosenTapes F).card=∑ f∈F,(tapesAt f).card := by
  have h := Finset.card_eq_sum_card_fiberwise (f:=rawCurve) (s:=chosenTapes F) (t:=F)
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  rw [h]
  apply Finset.sum_congr rfl
  intro f hf
  congr 1
  ext x
  by_cases ex : rawCurve x=f
  · simp [chosenTapes,tapesAt,ex,hf]
  · simp [chosenTapes,tapesAt,ex]

theorem chosenTapeFlagCount (F : Finset (ZMod p)[X]) (ks : List ℕ) (b : Bool) :
    ((chosenTapes F).filter (fun x=>(localFlag ks x).getD false=b)).card=
      ∑ f∈F,((tapesAt f).filter (fun x=>(localFlag ks x).getD false=b)).card := by
  have h := Finset.card_eq_sum_card_fiberwise (f:=rawCurve)
    (s:=(chosenTapes F).filter (fun x=>(localFlag ks x).getD false=b)) (t:=F)
    (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2)
  rw [h]
  apply Finset.sum_congr rfl
  intro f hf
  congr 1
  ext x
  by_cases ex : rawCurve x=f
  · simp [chosenTapes,tapesAt,ex,hf,and_comm]
  · simp [chosenTapes,tapesAt,ex]

theorem chosenTapeBalance (F : Finset (ZMod p)[X]) (ks : List ℕ)
    (each : ∀ f∈F,∀ b : Bool,(tapesAt f).card≤
      3*((tapesAt f).filter (fun x=>(localFlag ks x).getD false=b)).card) (b : Bool) :
    (chosenTapes F).card≤3*((chosenTapes F).filter (fun x=>(localFlag ks x).getD false=b)).card := by
  rw [chosenTapeCount,chosenTapeFlagCount,Finset.mul_sum]
  exact Finset.sum_le_sum (fun f hf => each f hf b)

def monicField (f : (ZMod p)[X]) := scaled f.leadingCoeff 4 f

theorem chosenScaledCurve {f : (ZMod p)[X]} (x : fixedTapes f) :
    (acceptedInput x.1 x.2.2).f.map (red (dvd_refl p))=monicField f := by
  have lt := rawCurveTop x.1 (isUnit_iff_ne_zero.mpr x.2.2.1)
  have A : lead x.1=f.leadingCoeff := lt.2.symm.trans (congrArg leadingCoeff x.2.1)
  have e := (scaledSpecialization (dvd_refl p) x.1 (isUnit_iff_ne_zero.mpr x.2.2.1)).1
  simpa only [acceptedInput,selfComponent,x.2.1,A,monicField] using e

theorem chosenScaledPoint {f : (ZMod p)[X]} (fd : f.natDegree=5) (sq : Squarefree f)
    (x : fixedTapes f) :
    (acceptedInput x.1 x.2.2).point.map (red (dvd_refl p))=
      (scaledReduced f.leadingCoeff (isUnit_iff_ne_zero.mpr (fun z => by
        have h := leadingCoeff_eq_zero.mp z; rw [h,natDegree_zero] at fd; omega)) f
          (fixedTapeEquiv f fd sq x).1).1 := by
  have lt := rawCurveTop x.1 (isUnit_iff_ne_zero.mpr x.2.2.1)
  have A : lead x.1=f.leadingCoeff := lt.2.symm.trans (congrArg leadingCoeff x.2.1)
  have e := (scaledSpecialization (dvd_refl p) x.1 (isUnit_iff_ne_zero.mpr x.2.2.1)).2
  have d : (rawPoint x.1).u.natDegree=2 := CurveTuples.degQuad _
  have e' := fixedTapePoint f fd sq x
  simpa only [acceptedInput,selfComponent,A,scaledReduced,e',d] using e

theorem leadingUnit {f : (ZMod p)[X]} (fd : f.natDegree=5) : IsUnit f.leadingCoeff :=
  isUnit_iff_ne_zero.mpr (fun z => by
    have h := leadingCoeff_eq_zero.mp z
    rw [h,natDegree_zero] at fd
    omega)

theorem monicFieldDegree {f : (ZMod p)[X]} (fd : f.natDegree=5) :
    (monicField f).natDegree=5 :=
  (scaledDegree (leadingUnit fd) _ _).trans fd

theorem monicFieldSquarefree {f : (ZMod p)[X]} (fd : f.natDegree=5) (sq : Squarefree f) :
    Squarefree (monicField f) := scaledSquarefree (leadingUnit fd) 4 sq

def fixedScaledClass (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f) (odd : IsUnit (2:(ZMod p)[X]))
    [IsDedekindDomain (Affine (monicField f))] (x : fixedTapes f) : ClassGroup (Affine (monicField f)) :=
  (reducedClassEquivalence (monicField f) (monicFieldDegree fd) (monicFieldSquarefree fd sq) odd)
    (reducedScaleEquivalence f.leadingCoeff (leadingUnit fd) f (fixedTapeEquiv f fd sq x).1)

theorem fixedScaledClassInjective (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (odd : IsUnit (2:(ZMod p)[X])) [IsDedekindDomain (Affine (monicField f))] :
    Function.Injective (fixedScaledClass f fd sq odd) := by
  intro x y eq
  apply (fixedTapeEquiv f fd sq).injective
  apply Subtype.ext
  apply (reducedScaleEquivalence f.leadingCoeff (leadingUnit fd) f).injective
  exact (reducedClassEquivalence (monicField f) (monicFieldDegree fd)
    (monicFieldSquarefree fd sq) odd).injective eq

private def classBit (f : (ZMod p)[X]) (a : Pair (ZMod p)) (h : a.u≠0)
    (s : IsDedekindDomain (Affine f)) (ks : List ℕ) : Bool := by
  letI := s
  exact decide ((classOf (base f) (baseInjective f) (ordinate f) a h)^ks.prod=1)

private theorem classBitCongr {f g : (ZMod p)[X]} {a b : Pair (ZMod p)} {h : a.u≠0} {j : b.u≠0}
    {s : IsDedekindDomain (Affine f)} {t : IsDedekindDomain (Affine g)}
    (eq : f=g) (eq' : a=b) (ks : List ℕ) : classBit f a h s ks=classBit g b j t ks := by
  cases eq
  cases eq'
  rfl

theorem fixedScaledFlag (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f) (odd : IsUnit (2:ZMod p))
    [IsDedekindDomain (Affine (monicField f))] (x : fixedTapes f) (ks : List ℕ) :
    (localFlag ks x.1).getD false=
      decide ((fixedScaledClass f fd sq (by simpa only [map_ofNat] using odd.map C) x)^ks.prod=1) := by
  rw [localFlagClassExact _ x.2.2 odd ks,Option.getD_some]
  let a := acceptedInput x.1 x.2.2
  let z := (reducedScaleEquivalence f.leadingCoeff (leadingUnit fd) f (fixedTapeEquiv f fd sq x).1).1
  have adm := (reducedScaleEquivalence f.leadingCoeff (leadingUnit fd) f (fixedTapeEquiv f fd sq x).1).2.1
  have nz : (a.point.map (red (dvd_refl p))).u≠0 :=
    ((makeInputGoodAt (dvd_refl p) _ (isUnit_iff_ne_zero.mpr x.2.2.1)).valid).1.ne_zero
  change classBit (a.f.map (red (dvd_refl p))) (a.point.map (red (dvd_refl p))) nz
      (acceptedDedekind _ x.2.2 odd) ks=
    classBit (monicField f) z adm.1.ne_zero inferInstance ks
  exact classBitCongr (chosenScaledCurve x) (chosenScaledPoint fd sq x) ks

def rawExcluded (f : (ZMod p)[X]) :=
  {z : Reduced f // ¬ (z.1.u.natDegree=2 ∧ Squarefree z.1.u ∧ IsCoprime z.1.u f)}

theorem rawPartition (f : (ZMod p)[X]) :
    Nat.card (rawExcluded f)+Nat.card (rawEligible f)=Nat.card (Reduced f) := by
  letI := reducedFinite f
  letI := Fintype.ofFinite (Reduced f)
  let good (z : Reduced f) : Prop := z.1.u.natDegree=2 ∧ Squarefree z.1.u ∧ IsCoprime z.1.u f
  letI : Fintype {x //good x} := Fintype.ofFinite _
  letI : Fintype {x //¬good x} := Fintype.ofFinite _
  change Nat.card {x //¬good x}+Nat.card {x //good x}=Nat.card (Reduced f)
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have e := Fintype.card_le_of_injective (Subtype.val : {x //good x}→Reduced f) Subtype.val_injective
  omega

private theorem fixedFlagCard (f : (ZMod p)[X]) (ks : List ℕ) (b : Bool) :
    ((tapesAt f).filter (fun x=>(localFlag ks x).getD false=b)).card=
      Nat.card {x : fixedTapes f // (localFlag ks x.1).getD false=b} := by
  let e : {x //x∈(tapesAt f).filter (fun x=>(localFlag ks x).getD false=b)}≃
      {x : fixedTapes f // (localFlag ks x.1).getD false=b} := {
    toFun := fun x => ⟨⟨x.1,by simpa [tapesAt] using (Finset.mem_filter.mp x.2).1⟩,
      (Finset.mem_filter.mp x.2).2⟩
    invFun := fun x => ⟨x.1.1,Finset.mem_filter.mpr ⟨by simpa [tapesAt] using x.1.2,x.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- A deletion count for the reduced representatives of this raw
quintic immediately prices the operational flag on the original
eight-coordinate fibre. -/
theorem fixedTapeBalance (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f) (odd : IsUnit (2:ZMod p))
    (ks : List ℕ) {m : ℕ} (mo : Odd m) (ko : Odd ks.prod) (cover : m∣ks.prod)
    (order : Nat.card (Reduced f)=2*m) (deleted : 6*Nat.card (rawExcluded f)≤2*m) (b : Bool) :
    (tapesAt f).card≤3*((tapesAt f).filter (fun x=>(localFlag ks x).getD false=b)).card := by
  have oddPoly : IsUnit (2:(ZMod p)[X]) := by simpa only [map_ofNat] using odd.map C
  letI := affineDedekind (monicField f) (monicFieldDegree fd) (monicFieldSquarefree fd sq) oddPoly
  letI := affineClassFinite (monicField f) (monicFieldDegree fd) (monicFieldSquarefree fd sq) oddPoly
  letI : Fintype (ClassGroup (Affine (monicField f))) := Fintype.ofFinite _
  letI : Fintype (fixedTapes f) :=
    Fintype.ofFinite {x : Tape p // rawCurve x=f ∧ fieldValid x}
  let J := ClassGroup (Affine (monicField f))
  let M : fixedTapes f↪J := ⟨fixedScaledClass f fd sq oddPoly,fixedScaledClassInjective f fd sq oddPoly⟩
  let C : Finset J := Finset.univ.map M
  let E : Finset J := Finset.univ \ C
  have cardJ : Fintype.card J=2*m := by
    let e := (reducedScaleEquivalence f.leadingCoeff (leadingUnit fd) f).trans
      (reducedClassEquivalence (monicField f) (monicFieldDegree fd) (monicFieldSquarefree fd sq) oddPoly)
    exact Nat.card_eq_fintype_card.symm.trans ((Nat.card_congr e).symm.trans order)
  have cardC : C.card=(tapesAt f).card := by
    rw [tapeFibreCard,Nat.card_eq_fintype_card]
    simp [C]
  have owned : E.card=Nat.card (rawExcluded f) := by
    have e := rawPartition f
    rw [order] at e
    simp only [E,Finset.card_univ_diff,cardJ,cardC,tapeFibreCard,fixedTapeCard f fd sq]
    omega
  have cap : 6*E.card≤Fintype.card J := by simpa only [owned,cardJ] using deleted
  have compare := retainedIdentityOdds cardJ mo ko cover E cap b
  have de : Finset.univ \ E=C := by
    ext x
    simp [E]
  rw [de,cardC] at compare
  have cEq : (C.filter (fun x : J => decide (x^ks.prod=1)=b)).card=
      ((tapesAt f).filter (fun x=>(localFlag ks x).getD false=b)).card := by
    dsimp only [C]
    rw [Finset.filter_map,Finset.card_map,fixedFlagCard,Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
    rw [fixedScaledFlag f fd sq odd]
    rfl
  rwa [cEq] at compare

theorem fixedTapeDeletion (f : (ZMod p)[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (m : ℕ) (order : Nat.card (Reduced f)=2*m) :
    (tapesAt f).card=2*m-Nat.card (rawExcluded f) := by
  have e := rawPartition f
  rw [order] at e
  rw [tapeFibreCard,fixedTapeCard f fd sq]
  omega

structure UsefulCurve (a z : ℕ) (f : (ZMod p)[X]) where
  part : ℕ
  degree : f.natDegree=5
  squarefree : Squarefree f
  order : Nat.card (Reduced f)=2*part
  oddPart : Odd part
  size : part≤16*a^2
  smooth : ∀ q,q.Prime → q∣part → q≤z
  central : 6*(14*p+3)≤2*part

theorem chosenTapesPrice {a z : ℕ} (F : Finset (ZMod p)[X]) (odd : IsUnit (2:ZMod p))
    (curve : ∀ f∈F, UsefulCurve (p:=p) a z f)
    (delete : ∀ f∈F,Nat.card (rawExcluded f)≤14*p+3) :
    ∑ f∈F, (Nat.card (Reduced f)-(14*p+3))≤(chosenTapes F).card ∧
    ∀ b : Bool,(chosenTapes F).card≤
      3*((chosenTapes F).filter (fun x=>(localFlag (primeStages a z) x).getD false=b)).card := by
  constructor
  · rw [chosenTapeCount]
    apply Finset.sum_le_sum
    intro f h
    let c := curve f h
    rw [fixedTapeDeletion f c.degree c.squarefree c.part c.order,c.order]
    exact Nat.sub_le_sub_left (delete f h) _
  · apply chosenTapeBalance
    intro f hf
    let c := curve f hf
    apply fixedTapeBalance f c.degree c.squarefree odd (primeStages a z) c.oddPart
      (primeStagesOdd _ _) (primeStagesCover c.oddPart c.size c.smooth) c.order
    exact (Nat.mul_le_mul_left _ (delete f hf)).trans c.central

theorem actualUsefulBlock {a q : ℕ} [NeZero a] [Fact (1<a)] [NeZero q] [Fact q.Prime] [Fact (1<q)]
    (h : p*q∣a) (cop : p.Coprime q) (z : ℕ) (F : Finset (ZMod p)[X]) (odd : IsUnit (2:ZMod p))
    (curve : ∀ f∈F, UsefulCurve (p:=p) a z f)
    (delete : ∀ f∈F,Nat.card (rawExcluded f)≤14*p+3) :
    ((∑ f∈F, (Nat.card (Reduced f)-(14*p+3)):ℕ):ℝ)/(768*(p:ℝ)^8)≤
      (Nat.card {b : Bits a // inRange b ∧ verifiedSplit (primeStages a z) (fromBits b)}:ℝ)/
        ((2:ℝ)^a.size)^8 := by
  obtain ⟨count,odds⟩ := chosenTapesPrice F odd curve delete
  have block := scheduledBlockProbability h cop z (chosenTapes F)
    (fun _ e => (Finset.mem_filter.mp e).2.1) odds
  apply le_trans _ block
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)

#print axioms chosenTapeBalance
#print axioms chosenScaledPoint
#print axioms fixedScaledFlag
#print axioms fixedTapeBalance
#print axioms actualUsefulBlock

#print axioms fixedTapeEquiv

end GuardedCantorUsefulTapes
