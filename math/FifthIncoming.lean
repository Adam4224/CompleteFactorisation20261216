module

public import FifthWindowCase
public import FieldIncidences
public import EvaluationPlane

@[expose] public section

/-! Astra 6.2. Rationally deficient children in the original fifth-window
tape, including the same-field coefficient incidences charged to them. -/
noncomputable section
namespace FifthIncoming
open Finset Real FifthWindowCase
open RationalSampling RationalGridEnergy SmoothDenominatorMarginal
open scoped Classical BigOperators

def fieldPrimes (M : ℕ) := (Ioc (3*M/4) M).filter Nat.Prime
def offsets (M : ℕ) := Ioc (M/2) (3*M/4)
def childDenominators (V : ℕ) := (Ioc (V/2) (3*V/4)).filter Nat.Prime
def childDenominatorsAt (q V : ℕ) := (childDenominators V).filter (fun b => b.Coprime q)
def childNumerators (q y M V : ℕ) :=
  SmoothDenominatorMarginal.numerators q y ((M*V-1)/16) (M*V/8)

def admissible (q Q r : ℕ) (s : ZMod q) : Prop := (r:ZMod q)≠(Q:ZMod q)*s
def allowedLabels (q M Q : ℕ) [NeZero q] : Finset (ℕ×ZMod q) :=
  ((offsets M) ×ˢ univ).filter (fun z => admissible q Q z.1 z.2)

def childCount (q y M V Q r : ℕ) (s : ZMod q) : ℕ :=
  (RationalPointInverse.raw q Q r 1 V s (childNumerators q y M V) (childDenominatorsAt q V)).card

def childReference (q y M V : ℕ) : ℝ :=
  ((childNumerators q y M V).card:ℝ)*(childDenominatorsAt q V).card/(q*M:ℝ)

def deficient (q y M V Q r : ℕ) (s : ZMod q) : Prop :=
  admissible q Q r s ∧ (childCount q y M V Q r s:ℝ)<childReference q y M V/2

def envSize (M : ℕ) : ℝ := (fieldPrimes M).card*(offsets M).card
def originalMean (M : ℕ) (f : ℕ→ℕ→ℝ) : ℝ :=
  (∑ Q∈fieldPrimes M,∑ r∈offsets M,f Q r)/envSize M

def badCount (q y M V : ℕ) [NeZero q] (Q r : ℕ) : ℝ :=
  ((univ : Finset (ZMod q)).filter (deficient q y M V Q r)).card

def badProbability (q y M V : ℕ) [NeZero q] : ℝ :=
  originalMean M (badCount q y M V)/(q:ℝ)

theorem originalMono (M : ℕ) (f g : ℕ→ℕ→ℝ)
    (h : ∀Q∈fieldPrimes M,∀r∈offsets M,f Q r≤g Q r) :
    originalMean M f≤originalMean M g := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun Q hQ => sum_le_sum (h Q hQ)))
    (by unfold envSize; positivity)

theorem originalScale (M : ℕ) (c : ℝ) (f : ℕ→ℕ→ℝ) :
    originalMean M (fun Q r => c*f Q r)=c*originalMean M f := by
  simp only [originalMean,←mul_sum]
  ring

theorem originalSum {ι : Type*} (S : Finset ι) (M : ℕ) (f : ι→ℕ→ℕ→ℝ) :
    originalMean M (fun Q r => ∑i∈S,f i Q r)=∑i∈S,originalMean M (f i) := by
  unfold originalMean
  rw [←sum_div]
  congr 1
  calc
    _ = ∑Q∈fieldPrimes M,∑i∈S,∑r∈offsets M,f i Q r :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm

theorem vectorSum {ι : Type*} (S : Finset ι) (u : Sampler) (k : ℕ)
    (g : ι→List (Option ℤ)→ℝ) :
    SamplerTransfer.vector u.mean k (fun xs => ∑i∈S,g i xs)=
      ∑i∈S,SamplerTransfer.vector u.mean k (g i) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean k (fun xs => ∑i∈S,g i (z::xs)))=_
    have eq (z : Option ℤ) :
        SamplerTransfer.vector u.mean k (fun xs => ∑ i∈S,g i (z::xs))=
          ∑i∈S,SamplerTransfer.vector u.mean k (fun xs => g i (z::xs)) := ih _
    simp_rw [eq]
    rw [Sampler.mean,drawSum]
    rfl

theorem vectorScale (u : Sampler) (k : ℕ) (c : ℝ) (f : List (Option ℤ)→ℝ) :
    SamplerTransfer.vector u.mean k (fun xs => c*f xs)=c*SamplerTransfer.vector u.mean k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean k (fun xs => c*f (z::xs)))=_
    have eq (z : Option ℤ) :
        SamplerTransfer.vector u.mean k (fun xs => c*f (z::xs))=
          c*SamplerTransfer.vector u.mean k (fun xs => f (z::xs)) := ih _
    simp_rw [eq]
    rw [Sampler.mean,drawMul]
    rfl

def slopeStatistic {d : ℕ} (q y M V W Q r : ℕ) [Fact q.Prime]
    (f : Fin (d+1)→ℤ) (a : ℝ)
    (keep : List (Option ℤ)→Option ℤ→ZMod q→ℕ→ℕ→Prop) (xs : List (Option ℤ)) (z : Option ℤ) : ℝ :=
  ∑s : ZMod q, if deficient q y M V Q r s then
    a*incidence W (baseForm q f) ((higher xs).map (Int.castRingHom (ZMod q)))
      Q r s (fun c t a b => none∉xs ∧ keep xs c t a b) z else 0

def slopeIncidences (u : Sampler) {d : ℕ} (q y M V W Q r : ℕ) [Fact q.Prime]
    (f : Fin (d+1)→ℤ) (a : ℝ) (keep : List (Option ℤ)→Option ℤ→ZMod q→ℕ→ℕ→Prop) : ℝ :=
  SamplerTransfer.vector u.mean (d-1) (fun xs => u.mean (slopeStatistic q y M V W Q r f a keep xs))

/-- Arbitrary selection on the full coefficient tape is permitted inside
the count. Deficiency is determined by the original rational draw. -/
theorem slopeIncidencesBound (u : Sampler) {q y M V W Q r d N : ℕ} [Fact q.Prime]
    (qW : q≤W) (wide : q≤u.σ) (small : (q:ℝ)≤exp ((u.j:ℝ)^2))
    (uq : (Q:ZMod q)≠0) (oddq : (2:ZMod q)≠0) (un : (N:ZMod q)≠0)
    (f : Fin (d+1)→ℤ) (anchor : (Q:ZMod q)^d*(baseForm q f).eval ((r:ZMod q)/Q)=N)
    (a : ℝ) (az : 0≤a) (keep : List (Option ℤ)→Option ℤ→ZMod q→ℕ→ℕ→Prop) :
    slopeIncidences u q y M V W Q r f a keep ≤ (12*a*(W:ℝ)^2/(q:ℝ)^2)*badCount q y M V Q r := by
  let c := 12*a*(W:ℝ)^2/(q:ℝ)^2
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have cap (xs : List (Option ℤ)) (s : ZMod q) :
      u.mean (fun z => a*incidence W (baseForm q f) ((higher xs).map (Int.castRingHom (ZMod q)))
        Q r s (fun c t a b => none∉xs ∧ keep xs c t a b) z) ≤ c := by
    unfold Sampler.mean
    rw [drawMul]
    have b := oneSlope W (baseForm q f) ((higher xs).map (Int.castRingHom (ZMod q))) uq oddq un anchor s
      (fun c t a b => none∉xs ∧ keep xs c t a b) u.j u.σ u.large wide small
      u.w u.M u.capacity u.volume u.positive u.rounded
    have cr : (W:ℝ)/q≥1 := (one_le_div qp).mpr (Nat.cast_le.mpr qW)
    have price : 6*((W:ℝ)*(1+(W:ℝ)/q))/(q:ℝ) ≤ 12*((W:ℝ)/q)^2 := by
      calc
        _ = 6*((W:ℝ)/q)*(1+(W:ℝ)/q) := by ring
        _ ≤ _ := by nlinarith only [cr, sq_nonneg ((W:ℝ)/q-1)]
    exact (mul_le_mul_of_nonneg_left (((le_div_iff₀ qp).mpr
      (by simpa only [mul_comm] using b)).trans price) az).trans_eq (by dsimp [c]; ring)
  unfold slopeIncidences
  refine (FiniteGaussianRoot.listOrdered u.mean u.mono (d-1) _ (fun _ => c*badCount q y M V Q r) ?_).trans_eq
    (vectorConst u _ _)
  intro xs
  unfold Sampler.mean slopeStatistic
  rw [drawSum]
  change (∑ s : ZMod q, u.mean (fun z => if deficient q y M V Q r s then _ else 0)) ≤ _
  calc
    _ ≤ ∑s : ZMod q,if deficient q y M V Q r s then c else 0 := by
      apply sum_le_sum
      intro s _
      by_cases h : deficient q y M V Q r s
      · simp only [h,if_true]; exact cap xs s
      · simp only [h,if_false,Sampler.mean,drawConst,le_refl]
    _ = c*badCount q y M V Q r := by
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul,badCount]
      ring

theorem fieldPrimeData {M Q : ℕ} (h : Q∈fieldPrimes M) :
    Q.Prime ∧ 3*M/4<Q ∧ Q≤M := by
  obtain ⟨h,pr⟩ := mem_filter.mp h
  exact ⟨pr,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

theorem denominatorData {V b : ℕ} (h : b∈childDenominators V) :
    b.Prime ∧ V/2<b ∧ b≤3*V/4 := by
  obtain ⟨h,pr⟩ := mem_filter.mp h
  exact ⟨pr,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

theorem numeratorData {q y M V v : ℕ} (h : v∈childNumerators q y M V) :
    0<v ∧ 16*v≥M*V ∧ 8*v≤M*V ∧ SmoothIntervals.smooth y v ∧ v.Coprime q := by
  obtain ⟨m,sm,cp⟩ := mem_filter.mp h
  obtain ⟨lo,hi⟩ := mem_Ioc.mp m
  have nz : 0<v := (Nat.zero_le _).trans_lt lo
  exact ⟨nz,by omega,by omega,sm,cp⟩

theorem denominatorLe {V b : ℕ} (h : b∈childDenominators V) : b≤V := by
  have bh := (denominatorData h).2.2
  omega

theorem offsetLt {M Q r : ℕ} (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) : r<Q :=
  (mem_Ioc.mp hr).2.trans_lt (fieldPrimeData hQ).2.1

theorem numeratorTimesDenominator {q y M V v b r : ℕ} (hr : r∈offsets M)
    (hv : v∈childNumerators q y M V) (hb : b∈childDenominators V) : v≤r*b := by
  have m : M≤2*r := by have e := (mem_Ioc.mp hr).1; omega
  have w : V≤2*b := by have e := (denominatorData hb).2.1; omega
  have prod := Nat.mul_le_mul m w
  have high := (numeratorData hv).2.2.1
  nlinarith only [prod,high,Nat.zero_le (r*b)]

theorem numeratorCoprime {q y M V v Q : ℕ} (hv : v∈childNumerators q y M V)
    (pr : Q.Prime) (lower : y<Q) : v.Coprime Q := by
  apply Nat.Coprime.symm
  apply pr.coprime_iff_not_dvd.mpr
  intro h
  have bound := Nat.mem_smoothNumbers'.mp (numeratorData hv).2.2.2.1 Q pr h
  omega

theorem primeCoprime {q p : ℕ} (qq : q.Prime) (pp : p.Prime) (lt : q<p) : q.Coprime p := by
  apply qq.coprime_iff_not_dvd.mpr
  intro dv
  rcases (Nat.dvd_prime pp).mp dv with h|h
  · exact qq.ne_one h
  · omega

def fieldUnit (q M Q : ℕ) [Fact q.Prime] (qM : q≤3*M/4) : (ZMod q)ˣ :=
  if h : Q∈fieldPrimes M then
    ZMod.unitOfCoprime Q (primeCoprime Fact.out (fieldPrimeData h).1 (qM.trans_lt (fieldPrimeData h).2.1)).symm
  else 1

theorem fieldUnitVal {q M Q : ℕ} [Fact q.Prime] (qM : q≤3*M/4) (hQ : Q∈fieldPrimes M) :
    ((fieldUnit q M Q qM):ZMod q)=Q := by
  simp [fieldUnit,hQ,ZMod.coe_unitOfCoprime]

def phaseUnit (q M Q : ℕ) [Fact q.Prime] (t : ℕ×ZMod q) : (ZMod Q)ˣ×(ZMod q)ˣ :=
  if h : Q∈fieldPrimes M ∧ t∈allowedLabels q M Q then
    haveI : Fact Q.Prime := ⟨(fieldPrimeData h.1).1⟩
    let left := Units.mk0 (t.1:ZMod Q) (fun z => by
      have ht := (mem_product.mp (mem_filter.mp h.2).1).1
      exact (not_le.mpr (offsetLt h.1 ht)) (Nat.le_of_dvd
        ((Nat.zero_le _).trans_lt (mem_Ioc.mp ht).1)
        ((ZMod.natCast_eq_zero_iff _ _).mp z)))
    let right := Units.mk0 ((t.1:ZMod q)-(Q:ZMod q)*t.2) (sub_ne_zero.mpr (mem_filter.mp h.2).2)
    (left,right)
  else (1,1)

theorem phaseUnitCode {q M Q : ℕ} [Fact q.Prime] (hQ : Q∈fieldPrimes M)
    (t : ℕ×ZMod q) (ht : t∈allowedLabels q M Q) :
    code Q q 1 1 t=embed Q q (phaseUnit q M Q t) := by
  have h : Q∈fieldPrimes M ∧ t∈allowedLabels q M Q := ⟨hQ,ht⟩
  simp only [phaseUnit,dif_pos h,RationalSampling.code,embed,Units.val_one,mul_one,Units.val_mk0]

def numeratorEnd (M V : ℕ) := M*V/8
def productEnd (M V : ℕ) := numeratorEnd M V*V

def residualPrice (q y M V : ℕ) : ℝ :=
  let T := productEnd M V
  ((M:ℝ)^2+4*Real.pi*(T+1))*(T.size*(childNumerators q y M V).card*(childDenominatorsAt q V).card)

def childExcess (C : ℝ) (q y M V Q : ℕ) (t : ℕ×ZMod q) : ℝ :=
  OriginalSmoothRationalGrid.excess C q Q 1 V (numeratorEnd M V) (V+1) t
    (childNumerators q y M V) (childDenominatorsAt q V)

/-- The integrated residual on the exact prime and offset intervals
of the rational sampler. Every admissible slope occurs on the left. -/
theorem childResidual (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(q y M V : ℕ) [Fact q.Prime], 0<M → y≤3*M/4 → V≤3*M/4 → q≤3*M/4 →
    ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(childExcess C q y M V Q t)^2)≤
      residualPrice q y M V := by
  obtain ⟨C,cz,integrated⟩ := OriginalSmoothRationalGrid.integrated (I:=Unit) (J:=Unit) grh
  refine ⟨C,cz,?_⟩
  intro q y M V inst mp yM vM qM
  let A := childNumerators q y M V
  let B := childDenominatorsAt q V
  have vHi : (M*V-1)/16≤numeratorEnd M V := by
    have d := Nat.sub_le (M*V) 1
    unfold numeratorEnd
    omega
  have primeQ (Q : ℕ) (hQ : Q∈fieldPrimes M) :
      Q.Prime ∧ 3*M/4≤Q ∧ Q≤M ∧ Q.Coprime q := by
    obtain ⟨pr,lo,hi⟩ := fieldPrimeData hQ
    exact ⟨pr,lo.le,hi,(primeCoprime inst.out pr (qM.trans_lt lo)).symm⟩
  have copV (Q : ℕ) (hQ : Q∈fieldPrimes M) (v : ℕ) (hv : v∈A) :
      v.Coprime Q ∧ v.Coprime q :=
    ⟨numeratorCoprime hv (fieldPrimeData hQ).1 (yM.trans_lt (fieldPrimeData hQ).2.1),
     (numeratorData hv).2.2.2.2⟩
  have copB (Q : ℕ) (hQ : Q∈fieldPrimes M) (b : ℕ) (hb : b∈B) :
      b.Coprime Q ∧ b.Coprime q := by
    obtain ⟨bmem,bc⟩ := mem_filter.mp hb
    have bQ := (denominatorLe bmem).trans_lt (vM.trans_lt (fieldPrimeData hQ).2.1)
    exact ⟨primeCoprime (denominatorData bmem).1 (fieldPrimeData hQ).1 bQ,bc⟩
  have numerBound (v : ℕ) (hv : v∈A) : v≤numeratorEnd M V := (mem_Ioc.mp (mem_filter.mp hv).1).2
  have h := integrated q 1 M (3*M/4) (productEnd M V) V y (fieldPrimes M) (offsets M) A B
    {()} {()} (fun _ => ()) (fun _ => ()) (fun _ => (M*V-1)/16) (fun _ => numeratorEnd M V)
    (fun _ => 0) (fun _ => V+1) (fun _ => 1) (fun _ => 1) (fun Q => fieldUnit q M Q qM)
    (fun Q => allowedLabels q M Q) (fun Q t => phaseUnit q M Q t)
    mp (by decide) (fun _ _ => mem_singleton_self ()) (fun _ _ => mem_singleton_self ())
    (fun _ _ => ⟨vHi,by simp [cell,A,childNumerators,numeratorEnd]⟩)
    (fun _ _ b hb => mem_Ico.mpr ⟨Nat.zero_le _,by
      simpa only [zero_add,Nat.lt_succ_iff] using denominatorLe (mem_filter.mp (mem_filter.mp hb).1).1⟩)
    primeQ (fun _ hQ _ hr => offsetLt hQ hr)
    (fun v hv _ hb => Nat.mul_le_mul (numerBound v hv) (denominatorLe (mem_filter.mp hb).1))
    (fun _ hv => (numeratorData hv).1) (fun _ hb => ⟨(denominatorData (mem_filter.mp hb).1).1,denominatorLe (mem_filter.mp hb).1⟩)
    copV copB (fun _ hQ => fieldUnitVal qM hQ)
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ t ht => (mem_filter.mp ht).1)
    (fun _ hQ t ht => phaseUnitCode hQ t ht)
    (fun _ _ t ht v hv b hb => by
      simpa only [one_mul] using numeratorTimesDenominator (mem_product.mp (mem_filter.mp ht).1).1 hv
        (mem_filter.mp hb).1)
  simpa only [A,B,sum_singleton,cell,Finset.filter_true,childExcess,residualPrice] using h

/-- Any population using the closed rational-height interval supplies
positive primitive points and the same strict slope range. -/
theorem rawPointRange {q M V Q r a b : ℕ} (s : ZMod q)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (A B : Finset ℕ) (den : B⊆childDenominators V) (height : ∀v∈A,M*V≤16*v ∧ 8*v≤M*V)
    (h : (a,b)∈RationalPointInverse.raw q Q r 1 V s A B) :
    0<a ∧ a<b ∧ a.Coprime b ∧ 12*a≤11*b := by
  obtain ⟨hbox,hv,eq,_⟩ := mem_filter.mp h
  have hb := den (mem_product.mp hbox).2
  have d := denominatorData hb
  let v := PhysicalRationalHistogram.numerator Q r 1 (a,b)
  change Q*a+1*v=r*b at eq
  rw [one_mul] at eq
  have Qp := (fieldPrimeData hQ).1.pos
  have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
  have bpos : 0<b := (denominatorData hb).1.pos
  have ra := offsetLt hQ hr
  have ab : a<b := by
    have rr := Nat.mul_lt_mul_of_pos_right ra bpos
    by_contra! hba
    have aa := Nat.mul_le_mul_left Q hba
    omega
  have apos : 0<a := by
    by_contra! ha
    have z : a=0 := by omega
    have left : v=r*b := by simpa [z] using eq
    have rlower : M≤2*r := by have e := (mem_Ioc.mp hr).1; omega
    have blower : V≤2*b := by omega
    have prod := Nat.mul_le_mul rlower blower
    have hi := (height _ hv).2
    change 8*v≤M*V at hi
    have rr := Nat.mul_pos rp bpos
    nlinarith only [left,prod,hi,rr]
  have cp := (denominatorData hb).1.coprime_iff_not_dvd.mpr (fun h =>
    (not_le.mpr ab) (Nat.le_of_dvd apos h))
  have strip : 4*b≤3*V := by omega
  have mulb := Nat.mul_le_mul (fieldPrimeData hQ).2.2 strip
  have vb : Q*b≤12*v := by nlinarith only [mulb,(height _ hv).1]
  have rb := Nat.mul_le_mul_right b ra.le
  have ub : 12*a*Q≤11*b*Q := by nlinarith only [vb,eq,rb]
  exact ⟨apos,ab,cp.symm,Nat.le_of_mul_le_mul_right ub Qp⟩

theorem childPrimitive {q y M V Q r a b : ℕ} (s : ZMod q)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (h : (a,b)∈RationalPointInverse.raw q Q r 1 V s (childNumerators q y M V) (childDenominatorsAt q V)) :
    0<a ∧ a<b ∧ a.Coprime b := by
  obtain ⟨ap,ab,cp,_⟩ := rawPointRange s hQ hr _ _ (filter_subset _ _)
    (fun _ hv => ⟨(numeratorData hv).2.1,(numeratorData hv).2.2.1⟩) h
  exact ⟨ap,ab,cp⟩

def childBox (q y M V Q r : ℕ) (s : ZMod q) : Finset (ℕ×ℕ) :=
  ((range V) ×ˢ childDenominators V).filter (fun z =>
    let v := r*z.2-Q*z.1
    Q*z.1<r*z.2 ∧ M*V≤16*v ∧ 8*v≤M*V ∧ SmoothIntervals.smooth y v ∧
      z.1.Coprime z.2 ∧ (z.1:ZMod q)=s*(z.2:ZMod q))

/-- The counted rational set is the primitive physical search box with
the original closed numerator bounds. -/
theorem childBoxCount {q y M V Q r : ℕ} [Fact q.Prime]
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
    childCount q y M V Q r s=(childBox q y M V Q r s).card := by
  unfold childCount
  congr 1
  ext z
  obtain ⟨a,b⟩ := z
  have Qp : 0<Q := (fieldPrimeData hQ).1.pos
  let v := r*b-Q*a
  have hnum : PhysicalRationalHistogram.numerator Q r 1 (a,b)=v := by
    simp [PhysicalRationalHistogram.numerator,v]
  constructor
  · intro hx
    obtain ⟨_,ab,cp⟩ := childPrimitive s hQ hr hx
    obtain ⟨hb,hv,eq,hit⟩ := mem_filter.mp hx
    have den := (mem_filter.mp (mem_product.mp hb).2).1
    rw [hnum] at hv eq
    rw [one_mul] at eq
    change Q*a+v=r*b at eq
    obtain ⟨vp,lo,hi,sm,_⟩ := numeratorData hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (ab.trans_le (denominatorLe den)),den⟩,
      by change Q*a<r*b ∧ _; exact ⟨by omega,lo,hi,sm,cp,hit⟩⟩
  · intro hx
    obtain ⟨hbox,hlt,lo,hi,sm,prim,hit⟩ := mem_filter.mp hx
    have hb := (mem_product.mp hbox).2
    change Q*a<r*b at hlt
    change M*V≤16*v at lo
    change 8*v≤M*V at hi
    change SmoothIntervals.smooth y v at sm
    have vp : 0<v := by dsimp [v]; omega
    have bu : b.Coprime q := Nat.Coprime.symm ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr (fun bd => by
      have bz : (b:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr bd
      have az : (a:ZMod q)=0 := by simpa [bz] using hit
      have ad := (ZMod.natCast_eq_zero_iff _ _).mp az
      have gcd := Nat.dvd_gcd ad bd
      change a.gcd b=1 at prim
      rw [prim] at gcd
      exact (Fact.out : q.Prime).ne_one (Nat.dvd_one.mp gcd)))
    have hb' : b∈childDenominatorsAt q V := mem_filter.mpr ⟨hb,bu⟩
    have hEq : Q*a+v=r*b := Nat.add_sub_of_le hlt.le
    have cast := congrArg (fun x : ℕ => (x:ZMod q)) hEq
    push_cast at cast
    change (a:ZMod q)=s*(b:ZMod q) at hit
    rw [hit] at cast
    have val : (v:ZMod q)=((r:ZMod q)-(Q:ZMod q)*s)*b := by linear_combination cast
    have bh : (b:ZMod q)≠0 := fun zz =>
      (Fact.out : q.Prime).coprime_iff_not_dvd.mp bu.symm ((ZMod.natCast_eq_zero_iff _ _).mp zz)
    have cmp : v.Coprime q := Nat.Coprime.symm ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr (fun h => by
      have nz := mul_ne_zero (sub_ne_zero.mpr hs) bh
      rw [←val] at nz
      exact nz ((ZMod.natCast_eq_zero_iff _ _).mpr h)))
    have vin : v∈childNumerators q y M V := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,sm,cmp⟩
    have ac : a≤r*V :=
      ((Nat.le_mul_of_pos_left a Qp).trans hlt.le).trans
        (Nat.mul_le_mul_left r (denominatorLe hb))
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),hb'⟩,hnum.symm ▸ vin,?_,hit⟩
    change Q*a+1*PhysicalRationalHistogram.numerator Q r 1 (a,b)=r*b
    rw [hnum,one_mul]
    exact Nat.add_sub_of_le hlt.le

theorem principalLower {q y M V Q : ℕ} [NeZero q] (hQ : Q∈fieldPrimes M) :
    childReference q y M V≤OriginalSmoothRationalGrid.reference Q q
      (childNumerators q y M V) (childDenominatorsAt q V) := by
  have tp : 0<(q.totient:ℝ)*(Q.totient:ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos))
  have bound : (q.totient:ℝ)*(Q.totient:ℝ)≤(q:ℝ)*(M:ℝ) := by
    exact_mod_cast Nat.mul_le_mul (Nat.totient_le q) ((Nat.totient_le Q).trans (fieldPrimeData hQ).2.2)
  rw [childReference,OriginalSmoothRationalGrid.reference,div_div]
  exact div_le_div_of_nonneg_left (by positivity) tp bound

def childAllowance (C : ℝ) (q M V Q : ℕ) : ℝ :=
  OriginalSmoothRationalGrid.allowance C Q q (numeratorEnd M V) (V+1) (childDenominatorsAt q V)

theorem deficientExcess {C : ℝ} {q y M V Q r : ℕ} [NeZero q]
    (hQ : Q∈fieldPrimes M) (s : ZMod q) (h : deficient q y M V Q r s)
    (allow : childAllowance C q M V Q≤childReference q y M V/4) :
    childReference q y M V/4≤childExcess C q y M V Q (r,s) := by
  have ref := principalLower (q:=q) (y:=y) (V:=V) hQ
  let c := OriginalSmoothRationalGrid.reference Q q (childNumerators q y M V) (childDenominatorsAt q V)
  have lower := neg_le_abs ((childCount q y M V Q r s:ℝ)-c)
  have mx := le_max_left (|((childCount q y M V Q r s:ℝ)-c)|-childAllowance C q M V Q) 0
  change |((childCount q y M V Q r s:ℝ)-c)|-childAllowance C q M V Q≤childExcess C q y M V Q (r,s) at mx
  exact le_of_lt (by linarith only [ref,h.2,allow,lower,mx])

theorem missingLabelsPrice {C : ℝ} {q y M V Q : ℕ} [NeZero q]
    (hQ : Q∈fieldPrimes M) (allow : childAllowance C q M V Q≤childReference q y M V/4) :
    (childReference q y M V/4)^2*(∑r∈offsets M,badCount q y M V Q r)≤
      ∑t∈allowedLabels q M Q,(childExcess C q y M V Q t)^2 := by
  let m := childReference q y M V/4
  have mz : 0≤m := by dsimp [m,childReference]; positivity
  calc
    _ = ∑t∈allowedLabels q M Q,if deficient q y M V Q t.1 t.2 then m^2 else 0 := by
      rw [allowedLabels,sum_filter,sum_product,mul_sum]
      apply sum_congr rfl
      intro r _
      simp only [badCount]
      rw [show m^2*(((univ : Finset (ZMod q)).filter (deficient q y M V Q r)).card:ℝ)=
          ∑s∈(univ : Finset (ZMod q)).filter (deficient q y M V Q r),m^2 by simp;ring,sum_filter]
      apply sum_congr rfl
      intro s _
      by_cases h : deficient q y M V Q r s
      · simp only [h,h.1,if_true]
      · simp only [h,if_false,ite_self]
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      by_cases h : deficient q y M V Q t.1 t.2
      · simp only [h,if_true]
        exact pow_le_pow_left₀ mz (deficientExcess hQ t.2 h allow) 2
      · simp only [h,if_false,sq_nonneg]

def failureBound (q y M V : ℕ) : ℝ :=
  residualPrice q y M V/
    (((3*M/4:ℕ):ℝ)*envSize M*q*(childReference q y M V/4)^2)

theorem failureBoundExpanded (q y M V : ℕ) (ep : 0<envSize M)
    (qp : 0<q) (mp : 0<M) (lp : 0<3*M/4) (cp : 0<childReference q y M V) :
    let T := productEnd M V
    failureBound q y M V=
      16*q*(M:ℝ)^2*((M:ℝ)^2+4*Real.pi*(T+1))*T.size/
        (((3*M/4:ℕ):ℝ)*envSize M*(childNumerators q y M V).card*(childDenominatorsAt q V).card) := by
  intro T
  have ng : 0<(childNumerators q y M V).card := by
    by_contra! h
    have hz : (childNumerators q y M V).card=0 := by omega
    simp [childReference,hz] at cp
  have bg : 0<(childDenominatorsAt q V).card := by
    by_contra! h
    have hz : (childDenominatorsAt q V).card=0 := by omega
    simp [childReference,hz] at cp
  unfold failureBound childReference residualPrice
  dsimp only
  field_simp [ep.ne',Nat.cast_ne_zero.mpr qp.ne',Nat.cast_ne_zero.mpr mp.ne',
    Nat.cast_ne_zero.mpr lp.ne',Nat.cast_ne_zero.mpr ng.ne',Nat.cast_ne_zero.mpr bg.ne']
  ring

/-- Dividing the exact integrated residual by the number of original
draws, and applying the deterministic deficiency threshold. -/
theorem deficientProbability (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(q y M V : ℕ) [Fact q.Prime], 0<M → y≤3*M/4 → V≤3*M/4 → q≤3*M/4 →
      0<envSize M → 0<childReference q y M V →
      (∀Q∈fieldPrimes M,childAllowance C q M V Q≤childReference q y M V/4) →
      badProbability q y M V≤failureBound q y M V := by
  obtain ⟨C,cz,res⟩ := childResidual grh
  refine ⟨C,cz,?_⟩
  intro q y M V inst mp yM vM qM ep cp allowance
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr inst.out.pos
  have lp : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (inst.out.pos.trans_le qM)
  have hp : 0<(childReference q y M V/4)^2 := by positivity
  unfold failureBound
  apply (le_div_iff₀ (mul_pos (mul_pos (mul_pos lp ep) qp) hp)).mpr
  calc
    _ = ((3*M/4:ℕ):ℝ)*
        (∑Q∈fieldPrimes M,(childReference q y M V/4)^2*(∑r∈offsets M,badCount q y M V Q r)) := by
      rw [badProbability,originalMean,←mul_sum]
      field_simp [ep.ne',qp.ne']
    _ ≤ ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(childExcess C q y M V Q t)^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun Q hQ => missingLabelsPrice hQ (allowance Q hQ))) lp.le
    _ ≤ _ := res q y M V mp yM vM qM

theorem actualSinglePrime (u : Sampler) {q y M V W P P' d : ℕ} [Fact q.Prime]
    (q2 : 2<q) (qW : q≤W) (wide : q≤u.σ) (small : (q:ℝ)≤exp ((u.j:ℝ)^2))
    (p : P.Prime) (p' : P'.Prime) (qP : q<P) (qP' : q<P') (qM : q≤3*M/4)
    (f : ℕ→ℕ→Fin (d+1)→ℤ)
    (anchor : ∀Q∈fieldPrimes M,∀r∈offsets M,
      (∑i : Fin (d+1),f Q r i*(r:ℤ)^(i:ℕ)*(Q:ℤ)^(d-i.val))=(P*P':ℕ))
    (a : ℝ) (az : 0≤a) (keep : ℕ→ℕ→List (Option ℤ)→Option ℤ→ZMod q→ℕ→ℕ→Prop) :
    originalMean M (fun Q r => slopeIncidences u q y M V W Q r (f Q r) a (keep Q r))≤
      (12*a*(W:ℝ)^2/q)*badProbability q y M V := by
  have oddq : (2:ZMod q)≠0 := fun h => (not_le.mpr q2)
    (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have un : ((P*P':ℕ):ZMod q)≠0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (primeUnit p qP) (primeUnit p' qP')
  calc
    _ ≤ originalMean M (fun Q r => (12*a*(W:ℝ)^2/(q:ℝ)^2)*badCount q y M V Q r) := by
      apply originalMono
      intro Q hQ r hr
      have uq := primeUnit (fieldPrimeData hQ).1 (qM.trans_lt (fieldPrimeData hQ).2.1)
      exact slopeIncidencesBound u qW wide small uq oddq un (f Q r)
        (baseAnchor (f Q r) r Q (P*P') uq (anchor Q hQ r hr)) _ az (keep Q r)
    _ = _ := by rw [originalScale,badProbability]; ring

abbrev InLevel (L Y : ℕ) := {q : ℕ // q∈(Ioc L Y).filter Nat.Prime}

instance {L Y : ℕ} (q : InLevel L Y) : Fact q.val.Prime := ⟨(mem_filter.mp q.property).2⟩

def levelDebit (u : Sampler) {d : ℕ} (L Y y M V W : ℕ)
    (f : ℕ→ℕ→Fin (d+1)→ℤ) (a : ℝ) (keep : ∀(q : InLevel L Y),
      ℕ→ℕ→List (Option ℤ)→Option ℤ→ZMod q.val→ℕ→ℕ→Prop) : ℝ :=
  originalMean M (fun Q r => SamplerTransfer.vector u.mean (d-1) (fun xs => u.mean (fun z =>
    ∑q : InLevel L Y,slopeStatistic q.val y M V W Q r (f Q r) a (keep q Q r) xs z)))

def octaveDebit (u : Sampler) {d : ℕ} (Y y M V W : ℕ)
    (f : ℕ→ℕ→Fin (d+1)→ℤ) (a : ℝ) (keep : ∀(q : InOctave Y),
      ℕ→ℕ→List (Option ℤ)→Option ℤ→ZMod q.val→ℕ→ℕ→Prop) : ℝ :=
  levelDebit u (Y/2) Y y M V W f a keep

theorem splitLevel (u : Sampler) {d : ℕ} (L Y y M V W : ℕ)
    (f : ℕ→ℕ→Fin (d+1)→ℤ) (a : ℝ) (keep : ∀(q : InLevel L Y),
      ℕ→ℕ→List (Option ℤ)→Option ℤ→ZMod q.val→ℕ→ℕ→Prop) :
    levelDebit u L Y y M V W f a keep=
      ∑q : InLevel L Y,originalMean M (fun Q r =>
        slopeIncidences u q.val y M V W Q r (f Q r) a (keep q Q r)) := by
  unfold levelDebit slopeIncidences
  rw [←originalSum]
  have inner (Q r : ℕ) (xs : List (Option ℤ)) :
      u.mean (fun z => ∑q : InLevel L Y,slopeStatistic q.val y M V W Q r (f Q r) a (keep q Q r) xs z)=
        ∑q : InLevel L Y,u.mean (slopeStatistic q.val y M V W Q r (f Q r) a (keep q Q r) xs) := by
    simp only [Sampler.mean,drawSum]
  simp_rw [inner,vectorSum]

theorem octaveMass (Y : ℕ) (yp : 0<Y) : (∑q : InOctave Y, (1:ℝ)/q.val)≤2 := by
  have num : Fintype.card (InOctave Y)≤Y := by
    rw [Fintype.card_coe]
    exact (card_filter_le _ _).trans ((Nat.card_Ioc _ _).trans_le (Nat.sub_le _ _))
  have each (q : InOctave Y) : (1:ℝ)/q.val≤2/Y := by
    have lo := (mem_Ioc.mp (mem_filter.mp q.property).1).1
    have large : (Y:ℝ)≤2*q.val := by exact_mod_cast (show Y≤2*q.val by omega)
    have qp : 0<(q.val:ℝ) := Nat.cast_pos.mpr ((mem_filter.mp q.property).2.pos)
    exact (div_le_div_iff₀ qp (Nat.cast_pos.mpr yp)).mpr (by simpa only [one_mul] using large)
  calc
    _ ≤ ∑_q : InOctave Y, (2:ℝ)/Y := sum_le_sum (fun q _ => each q)
    _ = (Fintype.card (InOctave Y):ℝ)*(2/Y) := by simp
    _ ≤ (Y:ℝ)*(2/Y) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr num) (by positivity)
    _ = _ := by field_simp [Nat.cast_ne_zero.mpr yp.ne']

/-- The actual debit, with the same rational and coefficient draw shared
by every label. The right side contains only explicit arithmetic input
from the rational intervals and the one-point weight. -/
theorem actualDeficientLevel (grh : CharacterAbel.GRH) : ∃ C : ℝ,0≤C ∧
    ∀(u : Sampler) (d L Y y M V W P P' : ℕ) (f : ℕ→ℕ→Fin (d+1)→ℤ)
      (a : ℝ) (keep : ∀(q : InLevel L Y),ℕ→ℕ→List (Option ℤ)→Option ℤ→ZMod q.val→ℕ→ℕ→Prop),
      2≤L → Y≤W → Y≤u.σ → (Y:ℝ)≤exp ((u.j:ℝ)^2) →
      P.Prime → P'.Prime → Y<P → Y<P' → Y≤3*M/4 →
      0<M → 0<envSize M → 0≤a → y≤3*M/4 → V≤3*M/4 →
      (∀Q∈fieldPrimes M,∀r∈offsets M,
        (∑i : Fin (d+1),f Q r i*(r:ℤ)^(i:ℕ)*(Q:ℤ)^(d-i.val))=(P*P':ℕ)) →
      (∀q : InLevel L Y,0<childReference q.val y M V ∧
        ∀Q∈fieldPrimes M,childAllowance C q.val M V Q≤childReference q.val y M V/4) →
      levelDebit u L Y y M V W f a keep≤
        12*a*(W:ℝ)^2*(∑q : InLevel L Y,failureBound q.val y M V/(q.val:ℝ)) := by
  obtain ⟨C,cz,bound⟩ := deficientProbability grh
  refine ⟨C,cz,?_⟩
  intro u d L Y y M V W P P' f a keep l2 yw wide small p p' yp yp' ym mp ep az yM vM anchor data
  rw [splitLevel,mul_sum]
  apply sum_le_sum
  intro q _
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp q.property).1
  obtain ⟨cp,al⟩ := data q
  have q2 : 2<q.val := l2.trans_lt lo
  have qM := hi.trans ym
  have qb := bound q.val y M V mp yM vM qM ep cp al
  have each := actualSinglePrime u (q:=q.val) (y:=y) (V:=V) q2 (hi.trans yw) (hi.trans wide)
    ((Nat.cast_le.mpr hi).trans small) p p' (hi.trans_lt yp) (hi.trans_lt yp') qM f anchor a az (keep q)
  exact each.trans ((mul_le_mul_of_nonneg_left qb (by positivity)).trans_eq (by ring))

theorem actualDeficientOctave (grh : CharacterAbel.GRH) : ∃ C : ℝ,0≤C ∧
    ∀(u : Sampler) (d Y y M V W P P' : ℕ) (f : ℕ→ℕ→Fin (d+1)→ℤ)
      (a : ℝ) (keep : ∀(q : InOctave Y),ℕ→ℕ→List (Option ℤ)→Option ℤ→ZMod q.val→ℕ→ℕ→Prop),
      4≤Y → Y≤W → Y≤u.σ → (Y:ℝ)≤exp ((u.j:ℝ)^2) →
      P.Prime → P'.Prime → Y<P → Y<P' → Y≤3*M/4 →
      0<M → 0<envSize M → 0≤a → y≤3*M/4 → V≤3*M/4 →
      (∀Q∈fieldPrimes M,∀r∈offsets M,
        (∑i : Fin (d+1),f Q r i*(r:ℤ)^(i:ℕ)*(Q:ℤ)^(d-i.val))=(P*P':ℕ)) →
      (∀q : InOctave Y,0<childReference q.val y M V ∧
        ∀Q∈fieldPrimes M,childAllowance C q.val M V Q≤childReference q.val y M V/4) →
      octaveDebit u Y y M V W f a keep≤
        12*a*(W:ℝ)^2*(∑q : InOctave Y,failureBound q.val y M V/(q.val:ℝ)) := by
  obtain ⟨C,cz,all⟩ := actualDeficientLevel grh
  refine ⟨C,cz,?_⟩
  intro u d Y y M V W P P' f a keep y4
  exact all u d (Y/2) Y y M V W P P' f a keep (by omega)

section PooledSource

def sourcePrimes (P : ℕ) := (Ioc P (2*P)).filter Nat.Prime

def tagNumerators (q y M V p : ℕ) :=
  numerators q y ((M*V-1)/(16*p)) ((M*V)/(8*p))

def taggedNumerators (q y M V p : ℕ) := (tagNumerators q y M V p).image (fun k => p*k)

def pooledNumerators (q y M V P : ℕ) := (sourcePrimes P).biUnion (taggedNumerators q y M V)

theorem sourcePrimeData {P p : ℕ} (hp : p∈sourcePrimes P) :
    p.Prime ∧ P<p ∧ p≤2*P := by
  obtain ⟨h,pr⟩ := mem_filter.mp hp
  exact ⟨pr,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

theorem tagData {q y M V p k : ℕ} (pp : 0<p) (hk : k∈tagNumerators q y M V p) :
    0<k ∧ M*V≤16*(p*k) ∧ 8*(p*k)≤M*V ∧ SmoothIntervals.smooth y k ∧ k.Coprime q := by
  obtain ⟨ml,sm,cp⟩ := mem_filter.mp hk
  obtain ⟨lo,hi⟩ := mem_Ioc.mp ml
  have lower := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<16) pp)).mp lo
  have upper := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) pp)).mp hi
  have kp := (Nat.zero_le _).trans_lt lo
  have l : k*(16*p)=16*(p*k) := by ring
  have u : k*(8*p)=8*(p*k) := by ring
  rw [l] at lower
  rw [u] at upper
  exact ⟨kp,by omega,upper,sm,cp⟩

theorem taggedDisjoint {q y M V P : ℕ} (above : y≤P) :
    (sourcePrimes P : Set ℕ).PairwiseDisjoint (taggedNumerators q y M V) := by
  intro p hp j hj different
  have pp := (sourcePrimeData hp).1
  have jp := (sourcePrimeData hj).1
  refine disjoint_left.mpr ?_
  intro n hn hnj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hn
  obtain ⟨l,hl,eq⟩ := mem_image.mp hnj
  have dv : p∣j*l := ⟨k,eq⟩
  rcases pp.dvd_mul.mp dv with d|d
  · exact different ((Nat.prime_dvd_prime_iff_eq pp jp).mp d)
  · have bound := Nat.mem_smoothNumbers'.mp (tagData jp.pos hl).2.2.2.1 p pp d
    have py := above.trans_lt (sourcePrimeData hp).2.1
    omega

theorem taggedCard {q y M V p : ℕ} (pp : 0<p) :
    (taggedNumerators q y M V p).card=(tagNumerators q y M V p).card := by
  apply card_image_iff.mpr
  exact fun k _ l _ h => Nat.eq_of_mul_eq_mul_left pp h

theorem pooledCard {q y M V P : ℕ} (above : y≤P) :
    (pooledNumerators q y M V P).card=∑p∈sourcePrimes P,(tagNumerators q y M V p).card := by
  rw [pooledNumerators,card_biUnion (taggedDisjoint above)]
  exact sum_congr rfl (fun p hp => taggedCard (sourcePrimeData hp).1.pos)

/-- At most the number of multiples of the incoming prime is removed
from any divided numerator interval. -/
theorem smoothPruning {q y l t : ℕ} (qp : q.Prime) :
    (((Ioc l t).filter (fun k => SmoothIntervals.smooth y k ∧ ¬k.Coprime q)).card:ℕ)≤t/q := by
  have cnt : (Icc 1 (t/q)).card=t/q := by simp [Nat.card_Icc]
  rw [←cnt]
  apply card_le_card_of_injOn (fun k => k/q)
  · intro k hk
    obtain ⟨hm,_,cop⟩ := mem_filter.mp hk
    have vp := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
    have dv : q∣k := by
      by_contra h
      exact cop (qp.coprime_iff_not_dvd.mpr h).symm
    have bot : 1≤k/q := Nat.succ_le_of_lt (Nat.div_pos (Nat.le_of_dvd vp dv) qp.pos)
    exact mem_Icc.mpr ⟨bot,Nat.div_le_div_right (mem_Ioc.mp hm).2⟩
  · intro i hi j hj eq
    have dv (k) (hk : k∈(Ioc l t).filter (fun k => SmoothIntervals.smooth y k ∧ ¬k.Coprime q)) : q∣k := by
      by_contra h
      exact (mem_filter.mp hk).2.2 (qp.coprime_iff_not_dvd.mpr h).symm
    exact (Nat.div_mul_cancel (dv i hi)).symm.trans
      ((congrArg (fun x : ℕ => x*q) eq).trans (Nat.div_mul_cancel (dv j hj)))

open PhysicalRationalHistogram OriginalRational

theorem tagMarginal {Q q y M V p : ℕ} [NeZero Q] [Fact q.Prime] (pp : p.Prime)
    (qp : q<p) (B : Finset ℕ) (s : (ZMod Q)ˣ×(ZMod q)ˣ) :
    marginal Q q (taggedNumerators q y M V p) B s=
      marginal Q q (tagNumerators q y M V p) B (s.1,s.2/unit q p) := by
  have pc := (primeCoprime Fact.out pp qp).symm
  simp only [asMarginal,DenominatorOrthogonality.count,taggedNumerators]
  congr 1
  rw [sum_image (fun v _ w _ eq => Nat.eq_of_mul_eq_mul_left pp.pos eq)]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro b _
  have kc := (tagData pp.pos hk).2.2.2.2
  have mul : unit q (p*k)=unit q p*unit q k := by
    apply Units.ext
    rw [unitVal (Nat.coprime_mul_iff_left.mpr ⟨pc,kc⟩),Units.val_mul,unitVal pc,unitVal kc,Nat.cast_mul]
  have cancel : (s.2/unit q p*unit q b)*unit q p=s.2*unit q b := by
    calc
      _ = (s.2/unit q p*unit q p)*unit q b := by ac_rfl
      _ = _ := by rw [div_mul_cancel]
  have phase : unit q (p*k)=s.2*unit q b ↔ unit q k=s.2/unit q p*unit q b := by
    rw [mul]
    constructor
    · intro h
      apply mul_right_cancel (b:=unit q p)
      rw [cancel,mul_comm]
      exact h
    · intro h
      rw [mul_comm,h,cancel]
  by_cases h : unit q (p*k)=s.2*unit q b
  · simp only [if_pos h,if_pos (phase.mp h)]
  · simp only [if_neg h,if_neg (mt phase.mpr h)]

theorem pooledMarginal {Q q y M V P : ℕ} [NeZero Q] [Fact q.Prime] (yp : y≤P)
    (qp : q≤P) (B : Finset ℕ) (s : (ZMod Q)ˣ×(ZMod q)ˣ) :
    marginal Q q (pooledNumerators q y M V P) B s=
      ∑p∈sourcePrimes P,marginal Q q (tagNumerators q y M V p) B (s.1,s.2/unit q p) := by
  calc
    _ = ∑p∈sourcePrimes P,marginal Q q (taggedNumerators q y M V p) B s := by
      simp only [asMarginal,DenominatorOrthogonality.count,←sum_div,pooledNumerators,
        sum_biUnion (taggedDisjoint yp)]
    _ = _ := sum_congr rfl (fun p hp => tagMarginal (sourcePrimeData hp).1
      (qp.trans_lt (sourcePrimeData hp).2.1) B s)

def sourceAllowance (C : ℝ) (q M V P Q : ℕ) : ℝ :=
  ∑p∈sourcePrimes P,OriginalSmoothRationalGrid.allowance C Q q ((M*V)/(8*p)) (V+1) (childDenominators V)

theorem basePrincipal {Q q y M V P : ℕ} (yp : y≤P) :
    OriginalSmoothRationalGrid.reference Q q (pooledNumerators q y M V P) (childDenominators V)=
      ∑p∈sourcePrimes P,OriginalSmoothRationalGrid.reference Q q (tagNumerators q y M V p)
        (childDenominators V) := by
  simp only [OriginalSmoothRationalGrid.reference,pooledCard yp,Nat.cast_sum,sum_mul,sum_div]

theorem sourcePrincipal (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(Q q y M V P : ℕ) [NeZero Q] [Fact q.Prime], y≤P → q≤P → q≤V/2 →
    ∀s : (ZMod Q)ˣ×(ZMod q)ˣ,
    |marginal Q q (pooledNumerators q y M V P) (childDenominators V) s-
      OriginalSmoothRationalGrid.reference Q q (pooledNumerators q y M V P) (childDenominators V)|≤
        sourceAllowance C q M V P Q := by
  obtain ⟨C,cz,charBound⟩ := SmoothDenominatorMarginal.fromGRH grh
  refine ⟨C,cz,?_⟩
  intro Q q y M V P Q0 qq yp qp qv s
  let B := childDenominators V
  have tag (p : ℕ) (hp : p∈sourcePrimes P) :
      |marginal Q q (tagNumerators q y M V p) B (s.1,s.2/unit q p)-
        OriginalSmoothRationalGrid.reference Q q (tagNumerators q y M V p) B|≤
          OriginalSmoothRationalGrid.allowance C Q q ((M*V)/(8*p)) (V+1) B := by
    have pp := (sourcePrimeData hp).1.pos
    have lo : (M*V-1)/(16*p)≤(M*V)/(8*p) :=
      (Nat.div_le_div_right (Nat.sub_le _ _)).trans
        (Nat.div_le_div_left (by omega) (Nat.mul_pos (by decide) pp))
    have strip : B⊆Ico 0 (0+(V+1)) := by
      intro b hb
      exact mem_Ico.mpr ⟨Nat.zero_le _,by
        simpa only [zero_add,Nat.lt_succ_iff] using denominatorLe hb⟩
    have cop (b : ℕ) (hb : b∈B) : b.Coprime q :=
      (primeCoprime qq.out (denominatorData hb).1 (qv.trans_lt (denominatorData hb).2.1)).symm
    have h := charBound Q q y ((M*V-1)/(16*p)) ((M*V)/(8*p)) 0 (V+1) B (s.1,s.2/unit q p) lo strip cop
    simpa [OriginalSmoothRationalGrid.reference,OriginalSmoothRationalGrid.allowance,tagNumerators,ZMod.card_units_eq_totient] using h
  rw [pooledMarginal yp qp,basePrincipal yp,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum tag)

theorem pooledData {q y M V P Q v : ℕ} [Fact q.Prime] (yp : y≤P) (qp : q≤P)
    (pr : Q.Prime) (high : 2*P<Q) (hv : v∈pooledNumerators q y M V P) :
    0<v ∧ M*V≤16*v ∧ 8*v≤M*V ∧ v.Coprime Q ∧ v.Coprime q := by
  obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨pp,pLow,pHi⟩ := sourcePrimeData hp
  obtain ⟨kp,lo,hi,sm,kq⟩ := tagData pp.pos hk
  have pQ := pHi.trans_lt high
  have yQ := yp.trans_lt (pLow.trans pQ)
  have kc : k.Coprime Q := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    have sz := Nat.mem_smoothNumbers'.mp sm Q pr d
    omega
  exact ⟨Nat.mul_pos pp.pos kp,lo,hi,Nat.coprime_mul_iff_left.mpr ⟨primeCoprime pp pr pQ,kc⟩,
    Nat.coprime_mul_iff_left.mpr ⟨(primeCoprime Fact.out pp (qp.trans_lt pLow)).symm,kq⟩⟩

def sourcePoints (q y M V P Q r : ℕ) (s : ZMod q) : Finset (ℕ×ℕ) :=
  RationalPointInverse.raw q Q r 1 V s (pooledNumerators q y M V P) (childDenominators V)

def sourceCount (q y M V P Q r : ℕ) (s : ZMod q) : ℕ := (sourcePoints q y M V P Q r s).card

theorem sourcePointGeometry {q y M V P Q r : ℕ} (s : ZMod q) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    0<v.1 ∧ v.1<v.2 ∧ v.1.Coprime v.2 ∧ 12*v.1≤11*v.2 ∧
      v.2∈childDenominators V ∧ (v.1:ZMod q)=s*(v.2:ZMod q) := by
  have height (i : ℕ) (hi : i∈pooledNumerators q y M V P) : M*V≤16*i ∧ 8*i≤M*V := by
    obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have rd := tagData (sourcePrimeData hp).1.pos hk
    exact ⟨rd.2.1,rd.2.2.1⟩
  have ⟨ap,ab,cp,strip⟩ := rawPointRange s hQ hr _ _ (subset_refl _) height hv
  have ⟨b,_,_,root⟩ := mem_filter.mp hv
  exact ⟨ap,ab,cp,strip,(mem_product.mp b).2,root⟩

def sourceDet (v w : ℕ×ℕ) : ℤ := (v.1:ℤ)*w.2-(w.1:ℤ)*v.2

theorem sourcePairDeterminant {q y M V P Q r : ℕ} (s : ZMod q) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) {v w : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s)
    (hw : w∈sourcePoints q y M V P Q r s) (vw : v≠w) :
    sourceDet v w≠0 ∧ (q:ℤ)∣sourceDet v w := by
  obtain ⟨_,vb,vc,_,_,x⟩ := sourcePointGeometry s hQ hr hv
  obtain ⟨_,_,wc,_,_,y₀⟩ := sourcePointGeometry s hQ hr hw
  constructor
  · intro hz
    have eq : v.1*w.2=w.1*v.2 := by
      have e := sub_eq_zero.mp hz
      exact_mod_cast e
    have d₁ : v.2∣w.2 := vc.symm.dvd_of_dvd_mul_left ⟨w.1,eq.trans (mul_comm _ _)⟩
    have d₂ : w.2∣v.2 := wc.symm.dvd_of_dvd_mul_left ⟨v.1,eq.symm.trans (mul_comm _ _)⟩
    have same := Nat.dvd_antisymm d₁ d₂
    rw [←same] at eq
    exact vw (Prod.ext (Nat.eq_of_mul_eq_mul_right ((Nat.zero_le _).trans_lt vb) eq) same)
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold sourceDet
    push_cast
    rw [x,y₀]
    ring

theorem sourceAngleRange {n q y M V P Q r : ℕ} (s : ZMod q) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) {v w : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s)
    (hw : w∈sourcePoints q y M V P Q r s) (vw : v≠w) :
    let α := (v.1:ℝ)/v.2
    let β := (w.1:ℝ)/w.2
    (EvaluationPlane.sine (EvaluationPlane.row (n+2) α) (EvaluationPlane.row (n+2) β))⁻¹≤
      8*(V:ℝ)^2/|(sourceDet v w:ℝ)| := by
  intro α β
  obtain ⟨_,vb,_,vs,vd,_⟩ := sourcePointGeometry s hQ hr hv
  obtain ⟨_,wb,_,ws,wd,_⟩ := sourcePointGeometry s hQ hr hw
  have bp : 0<(v.2:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt vb)
  have cp : 0<(w.2:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt wb)
  have vs' : (12:ℝ)*v.1≤11*v.2 := by exact_mod_cast vs
  have ws' : (12:ℝ)*w.1≤11*w.2 := by exact_mod_cast ws
  have bound (a b : ℕ) (bp : 0<(b:ℝ)) (h : (12:ℝ)*a≤11*b) : |(a:ℝ)/b|≤11/12 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ bp).mpr (by nlinarith only [h])
  have Δ := (sourcePairDeterminant s hQ hr hv hw vw).1
  have dn : (sourceDet v w:ℝ)≠0 := Int.cast_ne_zero.mpr Δ
  have ratio : α-β=(sourceDet v w:ℝ)/((v.2:ℝ)*(w.2:ℝ)) := by
    dsimp only [α,β,sourceDet]
    push_cast
    field_simp
  have ne : α≠β := fun h => (div_ne_zero dn (mul_pos bp cp).ne') (by rw [←ratio,h,sub_self])
  have den : (v.2:ℝ)*(w.2:ℝ)≤(V:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul (denominatorLe vd) (denominatorLe wd)
  have eq : |α-β|=|(sourceDet v w:ℝ)|/((v.2:ℝ)*(w.2:ℝ)) := by
    rw [ratio,abs_div,abs_of_pos (mul_pos bp cp)]
  calc
    _ ≤ 8/|α-β| := by
      rw [abs_sub_comm α β]
      exact EvaluationPlane.reciprocalSine n (bound _ _ bp vs') (bound _ _ cp ws') ne
    _ = 8*((v.2:ℝ)*(w.2:ℝ))/|(sourceDet v w:ℝ)| := by rw [eq,div_div_eq_mul_div]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left den (by norm_num)) (abs_nonneg _)

def sourcePrincipalValue (q y M V P Q : ℕ) [Fact q.Prime] (t : ℕ×ZMod q) : ℝ :=
  if h : Q=0 then 0 else
    letI : NeZero Q := ⟨h⟩
    marginal Q q (pooledNumerators q y M V P) (childDenominators V) (phaseUnit q M Q t)

theorem sourcePrincipalValueEq {q y M V P Q : ℕ} [Fact q.Prime] [NeZero Q] (t : ℕ×ZMod q) :
    sourcePrincipalValue q y M V P Q t=
      marginal Q q (pooledNumerators q y M V P) (childDenominators V) (phaseUnit q M Q t) := by
  unfold sourcePrincipalValue
  rw [dif_neg (NeZero.ne Q)]

def sourceResidualValue (q y M V P Q : ℕ) [Fact q.Prime] (t : ℕ×ZMod q) : ℝ :=
  (sourceCount q y M V P Q t.1 t.2:ℝ)-sourcePrincipalValue q y M V P Q t

def sourceResidualPrice (q y M V P : ℕ) : ℝ :=
  let T := productEnd M V
  ((M:ℝ)^2+4*Real.pi*(T+1))*(T.size*(pooledNumerators q y M V P).card*(childDenominators V).card)

set_option maxHeartbeats 1200000 in
/-- Apply the quadratic rational estimate directly to the disjoint
pooled numerator set and the actual incoming phases. -/
theorem sourceResidual {q y M V P : ℕ} [Fact q.Prime] (mp : 0<M) (yp : y≤P)
    (qv : q≤V/2) (vp : V≤P) (pm : 2*P≤3*M/4) :
    ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceResidualValue q y M V P Q t)^2)≤
      sourceResidualPrice q y M V P := by
  let A := pooledNumerators q y M V P
  let B := childDenominators V
  have qP : q≤P := qv.trans ((Nat.div_le_self _ _).trans vp)
  have qM : q≤3*M/4 := qP.trans (by omega)
  have vcap (Q : ℕ) (hQ : Q∈fieldPrimes M) (v : ℕ) (hv : v∈A) :
      0<v ∧ M*V≤16*v ∧ 8*v≤M*V ∧ v.Coprime Q ∧ v.Coprime q :=
    pooledData yp qP (fieldPrimeData hQ).1 (pm.trans_lt (fieldPrimeData hQ).2.1) hv
  have copB (Q : ℕ) (hQ : Q∈fieldPrimes M) (b : ℕ) (hb : b∈B) :
      b.Coprime Q ∧ b.Coprime q := by
    have bprime := (denominatorData hb).1
    exact ⟨primeCoprime bprime (fieldPrimeData hQ).1
      ((denominatorLe hb).trans_lt (vp.trans_lt (by
        have h := (fieldPrimeData hQ).2.1; omega))),
      (primeCoprime Fact.out bprime (qv.trans_lt (denominatorData hb).2.1)).symm⟩
  have rawPos (v : ℕ) (hv : v∈A) : 0<v ∧ 8*v≤M*V := by
    obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    have hd := tagData (sourcePrimeData hp).1.pos hk
    exact ⟨Nat.mul_pos (sourcePrimeData hp).1.pos hd.1,hd.2.2.1⟩
  have size (v : ℕ) (hv : v∈A) (b : ℕ) (hb : b∈B) : v*b≤productEnd M V := by
    have h := (rawPos v hv).2
    have hi : v≤numeratorEnd M V := by unfold numeratorEnd; omega
    exact Nat.mul_le_mul hi (denominatorLe hb)
  let zeroBin : Finset Unit := {()}
  have h := sampled q M (3*M/4) (productEnd M V) mp (fieldPrimes M) (offsets M) A B
    zeroBin zeroBin (fun _ => ()) (fun _ => ()) (fun _ _ => mem_singleton_self ())
    (fun _ _ => mem_singleton_self ()) (fun _ hQ => (fieldPrimeData hQ).1)
    (fun _ hQ => ⟨(fieldPrimeData hQ).2.1.le,(fieldPrimeData hQ).2.2⟩)
    (fun _ hQ _ hr => offsetLt hQ hr) size (fun v hv => (rawPos v hv).1)
    (fun _ hb => (denominatorData hb).1) (fun Q hQ v hv => (vcap Q hQ v hv).2.2.2)
    copB (fun _ => 1) (fun _ => 1) (fun Q => fieldUnit q M Q qM) (fun _ hQ => fieldUnitVal qM hQ)
  have all : ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,sampleSum q Q A B (offsets M) 1 1)≤
      sourceResidualPrice q y M V P := by
    simpa only [zeroBin,sum_singleton,cell,Finset.filter_true,sourceResidualPrice,A,B] using h
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun Q hQ => ?_)) (Nat.cast_nonneg _)) all
  letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
  let f := sampleCost Q q A B 1 1
  have nz (t : ℕ×ZMod q) : 0≤f t := sum_nonneg (fun _ _ => by split <;> first | exact sq_nonneg _ | exact le_rfl)
  rw [sampleSum,dif_neg (fieldPrimeData hQ).1.ne_zero]
  refine (sum_le_sum (g:=f) (fun t ht => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (fun _ ht => (mem_filter.mp ht).1) (fun t _ _ => nz t))
  have geo (v : ℕ) (hv : v∈A) (b : ℕ) (hb : b∈B) : 1*v≤t.1*b := by
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have rm : M≤2*t.1 := by have rt := (mem_Ioc.mp hr).1; omega
    have bv : V≤2*b := by have bt := (denominatorData hb).2.1; omega
    have prod := Nat.mul_le_mul rm bv
    have hi := (rawPos v hv).2
    nlinarith only [prod,hi,Nat.zero_le (t.1*b)]
  have sc := RationalPopulationResidual.signedCount q Q t.1 1 V t.2 A B 1 1 (phaseUnit q M Q t)
    (by decide) (primeCoprime Fact.out (fieldPrimeData hQ).1 (qM.trans_lt (fieldPrimeData hQ).2.1)).symm
    (fun _ hb => denominatorLe hb) geo (by simp) (by simp) (fun v hv => (vcap Q hQ v hv).2.2.2)
    (copB Q hQ) (phaseUnitCode hQ t ht)
  simpa only [sourceResidualValue,sourcePrincipalValueEq,sourceCount,sourcePoints,f,A,B] using sc.le

def sourceReference (q y M V P : ℕ) : ℝ :=
  ((pooledNumerators q y M V P).card:ℝ)*(childDenominators V).card/(q*M:ℝ)

theorem sourceReferenceCap {q y M V P Q : ℕ} [Fact q.Prime]
    (m4 : 4≤M) (hQ : Q∈fieldPrimes M) :
    OriginalSmoothRationalGrid.reference Q q (pooledNumerators q y M V P) (childDenominators V)≤
      4*sourceReference q y M V P := by
  have p := fieldPrimeData hQ
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr (by omega)
  have qo : q≤2*q.totient := by
    rw [Nat.totient_prime (Fact.out : q.Prime)]
    have e := (Fact.out : q.Prime).two_le
    omega
  have mo : M≤2*Q.totient := by
    rw [Nat.totient_prime p.1]
    omega
  have bn : (q*M:ℝ)≤((2:ℝ)*q.totient)*(2*Q.totient) := by
    exact_mod_cast Nat.mul_le_mul qo mo
  have den : (q*M:ℝ)/4≤(q.totient:ℝ)*(Q.totient:ℝ) := by
    nlinarith only [bn]
  rw [OriginalSmoothRationalGrid.reference,sourceReference,div_div]
  calc
    _ ≤ ((pooledNumerators q y M V P).card:ℝ)*(childDenominators V).card/((q*M:ℝ)/4) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos (mul_pos qp mp) (by norm_num)) den
    _ = _ := by ring

def sourceSquareMean (q y M V P : ℕ) [Fact q.Prime] : ℝ :=
  (∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceCount q y M V P Q t.1 t.2:ℝ)^2)/(envSize M*q)

theorem numberAdmissible {q M : ℕ} [NeZero q] :
    (∑Q∈fieldPrimes M,((allowedLabels q M Q).card:ℝ))≤envSize M*q := by
  have each (Q : ℕ) : (allowedLabels q M Q).card≤(offsets M).card*q := by
    exact (card_filter_le _ _).trans_eq (by simp [ZMod.card])
  calc
    _ ≤ ∑_Q∈fieldPrimes M,((offsets M).card:ℝ)*q := sum_le_sum (fun Q _ => by exact_mod_cast each Q)
    _ = _ := by simp [envSize,mul_assoc]

/-- Second moment of the actual pooled rational population, measured
before any exceptional field or rational environment is deleted. -/
theorem pooledSecondMoment (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(q y M V P : ℕ) [Fact q.Prime], 4≤M → 0<envSize M → y≤P →
      q≤V/2 → V≤P → 2*P≤3*M/4 →
      (∀Q∈fieldPrimes M,sourceAllowance C q M V P Q≤sourceReference q y M V P) →
      sourceSquareMean q y M V P≤50*(sourceReference q y M V P)^2+
        2*sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q) := by
  obtain ⟨C,cz,principal⟩ := sourcePrincipal grh
  refine ⟨C,cz,?_⟩
  intro q y M V P qq m4 ep yp qv vp pm allowance
  let m := sourceReference q y M V P
  let K := ((3*M/4:ℕ):ℝ)
  let den := envSize M*(q:ℝ)
  have kp : 0<K := Nat.cast_pos.mpr (by show 0<3*M/4; omega)
  have dp : 0<den := mul_pos ep (Nat.cast_pos.mpr qq.out.pos)
  have ct (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) :
      (sourceCount q y M V P Q t.1 t.2:ℝ)^2≤50*m^2+2*(sourceResidualValue q y M V P Q t)^2 := by
    letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
    let H := sourceResidualValue q y M V P Q t
    have main := sourceReferenceCap (q:=q) (y:=y) (V:=V) (P:=P) m4 hQ
    have qp : q≤P := qv.trans ((Nat.div_le_self _ _).trans vp)
    have pp := principal Q q y M V P yp qp qv (phaseUnit q M Q t)
    rw [←sourcePrincipalValueEq] at pp
    have cap := (abs_le.mp pp).2
    have raw : (sourceCount q y M V P Q t.1 t.2:ℝ)≤5*m+|H| := by
      have hh := le_abs_self (sourceResidualValue q y M V P Q t)
      dsimp only [sourceResidualValue] at hh
      dsimp only [H,sourceResidualValue,m]
      linarith only [hh,main,cap,allowance Q hQ]
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) raw 2
    nlinarith only [sq,sq_abs H,sq_nonneg (5*m-|H|)]
  let E := ∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceResidualValue q y M V P Q t)^2
  have energy : K*E≤sourceResidualPrice q y M V P := sourceResidual (by omega) yp qv vp pm
  have all : (∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceCount q y M V P Q t.1 t.2:ℝ)^2)≤
      50*m^2*den+2*E := by
    refine (sum_le_sum (fun Q hQ => sum_le_sum (fun t _ => ct Q hQ t))).trans ?_
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul,E]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right numberAdmissible
      (by positivity : 0≤(50:ℝ)*m^2)) _).trans_eq (by dsimp [den]; ring)
  calc
    _ ≤ (50*m^2*den+2*E)/den := div_le_div_of_nonneg_right all dp.le
    _ = 50*m^2+2*(K*E)/(K*den) := by field_simp [dp.ne',kp.ne'] <;> ring
    _ ≤ _ := by
      apply add_le_add_right
      have hz := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ)≤2))
        (mul_nonneg kp.le dp.le)
      simpa only [K,den,mul_assoc] using hz

def sourceMarkedSquare (u : Sampler) {d : ℕ} (q y M V P : ℕ) [Fact q.Prime]
    (f : ℕ→ℕ→Fin (d+1)→ℤ) : ℝ :=
  originalMean M (fun Q r => SamplerTransfer.vector u.mean (d-1) (fun xs => u.mean (fun z =>
    ∑s : ZMod q, if none∈xs then 0 else
      (sourceCount q y M V P Q r s:ℝ)^2 *
        rootTest ((baseForm q (f Q r)).eval s) (2*((Q:ZMod q)*s-r))
          (((higher xs).map (Int.castRingHom (ZMod q))).eval s) z)))

theorem rootZero {q Q r N d : ℕ} [Fact q.Prime] (F C : Polynomial (ZMod q))
    (uq : (Q:ZMod q)≠0) (oddq : (2:ZMod q)≠0) (un : (N:ZMod q)≠0)
    (anchor : (Q:ZMod q)^d*F.eval ((r:ZMod q)/Q)=N) (s : ZMod q) (h : ¬admissible q Q r s)
    (z : Option ℤ) : rootTest (F.eval s) (2*((Q:ZMod q)*s-r)) (C.eval s) z=0 := by
  have qr : (r:ZMod q)=(Q:ZMod q)*s := not_ne_iff.mp h
  have zz : 2*((Q:ZMod q)*s-r)=0 := by rw [←qr,sub_self,mul_zero]
  have nz := excludedSlope F uq oddq un anchor s zz
  cases z with
  | none => rfl
  | some a => simp [rootTest,zz,nz]

/-- The rational population's second moment under the true marked-root
coefficient law, including finite-sampler exhaustion. -/
theorem markedSourceSecondMoment (u : Sampler) {q y M V P A B d : ℕ} [Fact q.Prime]
    (q2 : 2<q) (wide : q≤u.σ) (small : (q:ℝ)≤exp ((u.j:ℝ)^2))
    (a : A.Prime) (b : B.Prime) (qa : q<A) (qb : q<B) (qM : q≤3*M/4)
    (f : ℕ→ℕ→Fin (d+1)→ℤ)
    (anchor : ∀Q∈fieldPrimes M,∀r∈offsets M,
      (∑i : Fin (d+1),f Q r i*(r:ℤ)^(i:ℕ)*(Q:ℤ)^(d-i.val))=(A*B:ℕ)) :
    sourceMarkedSquare u q y M V P f≤6*sourceSquareMean q y M V P := by
  have oddq : (2:ZMod q)≠0 := fun h => (not_le.mpr q2)
    (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have un : ((A*B:ℕ):ZMod q)≠0 := by
    rw [Nat.cast_mul]; exact mul_ne_zero (primeUnit a qa) (primeUnit b qb)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  let W (Q r : ℕ) (s : ZMod q) := (sourceCount q y M V P Q r s:ℝ)^2
  let g (Q r : ℕ) := (6/(q:ℝ))*(∑s : ZMod q,if admissible q Q r s then W Q r s else 0)
  have integral :
      sourceMarkedSquare u q y M V P f≤originalMean M g := by
    unfold sourceMarkedSquare
    apply originalMono
    intro Q hQ r hr
    have uq := primeUnit (fieldPrimeData hQ).1 (qM.trans_lt (fieldPrimeData hQ).2.1)
    let F := baseForm q (f Q r)
    have eq := baseAnchor (f Q r) r Q (A*B) uq (anchor Q hQ r hr)
    refine (FiniteGaussianRoot.listOrdered u.mean u.mono (d-1) _ (fun _ => g Q r) ?_).trans_eq
      (vectorConst u _ _)
    intro xs
    let C := (higher xs).map (Int.castRingHom (ZMod q))
    have row (s : ZMod q) :
        u.mean (fun z => if none∈xs then 0 else W Q r s*rootTest (F.eval s) (2*((Q:ZMod q)*s-r)) (C.eval s) z)≤
          (6/(q:ℝ))*(if admissible q Q r s then W Q r s else 0) := by
      by_cases h : admissible q Q r s
      · simp only [if_pos h]
        let step := 2*((Q:ZMod q)*s-r)
        let t := -(F.eval s+step*C.eval s)/step
        have dom := u.mono (fun z => if none∈xs then 0 else W Q r s*rootTest (F.eval s) step (C.eval s) z)
          (fun z => W Q r s*hit t z) (fun z => by
            by_cases fail : none∈xs
            · simp only [if_pos fail]
              exact mul_nonneg (sq_nonneg _) (isTest t z).1
            · simp only [if_neg fail]
              exact mul_le_mul_of_nonneg_left (rootResidue _ _ _ (excludedSlope F uq oddq un eq s) z) (sq_nonneg _))
        have bd := boundedCap t u.j u.σ u.large wide small u.w u.M u.capacity u.volume u.positive u.rounded
        rw [Sampler.mean,drawMul] at dom
        exact dom.trans ((mul_le_mul_of_nonneg_left ((le_div_iff₀ qp).mpr (by simpa only [mul_comm] using bd))
          (sq_nonneg _)).trans_eq (mul_comm _ _))
      · simp only [if_neg h]
        have zero (z : Option ℤ) :
            rootTest (F.eval s) (2*((Q:ZMod q)*s-r)) (C.eval s) z=0 :=
          rootZero F C uq oddq un eq s h z
        simp only [zero,mul_zero,ite_self,Sampler.mean,drawConst,le_refl]
    simp only [Sampler.mean,drawSum,g,mul_sum]
    exact sum_le_sum (fun s _ => row s)
  refine integral.trans_eq ?_
  have count (Q : ℕ) : (∑r∈offsets M,∑s : ZMod q,if admissible q Q r s then W Q r s else 0)=
      ∑t∈allowedLabels q M Q,W Q t.1 t.2 := by
    rw [allowedLabels,sum_filter,sum_product]
  dsimp only [g]
  rw [originalScale]
  unfold originalMean sourceSquareMean
  simp_rw [count]
  dsimp only [W]
  ring

end PooledSource

section CoefficientMoment

def drawCoordinate (xs : List (Option ℤ)) (i : ℕ) : ℤ := ((xs[i]?).join).getD 0

/-- Coefficients of the actual perturbation by twice the rational form
times the free form, with the constant coordinate first. -/
def sampledForm {d : ℕ} (Q r : ℕ) (f : Fin (d+1)→ℤ) (xs : List (Option ℤ)) : FieldIncidences.Form d :=
  fun i => f i+2*((Q:ℤ)*(if i.val=0 then 0 else drawCoordinate xs (i.val-1))-(r:ℤ)*drawCoordinate xs i.val)

theorem sampledFormValue {d Q r a b : ℕ} (f : Fin (d+1)→ℤ)
    (xs : List (Option ℤ)) (len : xs.length=d) :
    FieldIncidences.evaluation (sampledForm Q r f xs) (a,b)=
      FieldIncidences.evaluation f (a,b)+2*((Q:ℤ)*a-(r:ℤ)*b)*
        (∑i : Fin d,drawCoordinate xs i.val*(a:ℤ)^i.val*(b:ℤ)^(d-1-i.val)) := by
  let c := drawCoordinate xs
  let H := ∑i : Fin d,c i.val*(a:ℤ)^i.val*(b:ℤ)^(d-1-i.val)
  have last : c d=0 := by
    have noneAtEnd : xs[d]? = none := List.getElem?_eq_none (by omega)
    simp [c,drawCoordinate,noneAtEnd]
  have shiftLeft :
      (∑i : Fin (d+1),(if i.val=0 then 0 else c (i.val-1))*(a:ℤ)^i.val*(b:ℤ)^(d-i.val))=(a:ℤ)*H := by
    rw [Fin.sum_univ_succ]
    dsimp only [H]
    rw [mul_sum]
    simp only [Fin.val_zero,if_pos rfl,if_true,zero_mul,zero_add]
    apply sum_congr rfl
    intro i _
    have e : d-(i.val+1)=d-1-i.val := by omega
    simp only [Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [e,pow_succ]
    ring
  have shiftRight :
      (∑i : Fin (d+1),c i.val*(a:ℤ)^i.val*(b:ℤ)^(d-i.val))=(b:ℤ)*H := by
    rw [Fin.sum_univ_castSucc]
    dsimp only [H]
    rw [mul_sum]
    simp only [Fin.coe_castSucc,Fin.val_last,last,zero_mul,add_zero]
    apply sum_congr rfl
    intro i _
    have e : d-i.val=d-1-i.val+1 := by omega
    rw [e,pow_succ]
    ring
  have term (i : Fin (d+1)) :
      sampledForm Q r f xs i*(a:ℤ)^i.val*(b:ℤ)^(d-i.val)=
        f i*(a:ℤ)^i.val*(b:ℤ)^(d-i.val)+
        2*((Q:ℤ)*((if i.val=0 then 0 else c (i.val-1))*(a:ℤ)^i.val*(b:ℤ)^(d-i.val))-
          (r:ℤ)*(c i.val*(a:ℤ)^i.val*(b:ℤ)^(d-i.val))) := by
    dsimp only [sampledForm,c]
    ring
  unfold FieldIncidences.evaluation ProjectiveRoots.homogeneous
  simp_rw [term]
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib]
  rw [shiftLeft,shiftRight]
  change _= _+2*((Q:ℤ)*a-(r:ℤ)*b)*H
  ring

theorem sampledAnchor {d Q r : ℕ} (f : Fin (d+1)→ℤ)
    (xs : List (Option ℤ)) (len : xs.length=d) :
    FieldIncidences.evaluation (sampledForm Q r f xs) (r,Q)=FieldIncidences.evaluation f (r,Q) := by
  rw [sampledFormValue f xs len,mul_comm (Q:ℤ) r,sub_self,mul_zero,zero_mul,add_zero]

def sourcePointTest {d : ℕ} (q z Q r : ℕ) [NeZero q] (f : Fin (d+1)→ℤ)
    (s : ZMod q) (v : ℕ×ℕ) (xs : List (Option ℤ)) : ℝ :=
  let F := sampledForm Q r f xs
  let n := FieldIncidences.norm F v
  if none∉xs ∧ FieldIncidences.isRoot F q s.val ∧ q∣n ∧ SmoothIntervals.smooth z (n/q) then 1 else 0

theorem sourcePointUnit {d : ℕ} {q z Q r : ℕ} [NeZero q] (f : Fin (d+1)→ℤ)
    (s : ZMod q) (v : ℕ×ℕ) (xs : List (Option ℤ)) :
    0≤sourcePointTest q z Q r f s v xs ∧ sourcePointTest q z Q r f s v xs≤1 := by
  simp only [sourcePointTest]
  split <;> norm_num

theorem sourcePointIdempotent {d : ℕ} {q z Q r : ℕ} [NeZero q] (f : Fin (d+1)→ℤ)
    (s : ZMod q) (v : ℕ×ℕ) (xs : List (Option ℤ)) :
    sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s v xs=sourcePointTest q z Q r f s v xs := by
  simp only [sourcePointTest]
  split <;> norm_num

/-- The test already includes the actual root event. The diagonal uses
its own one-point bound, and every distinct pair uses its two-point bound. -/
theorem finiteSourcePairs (u : Sampler) {d : ℕ} {q z Q r : ℕ} [NeZero q]
    (σq : q≤u.σ) (dj : d≤u.j) (f : Fin (d+1)→ℤ) (s : ZMod q)
    (S : Finset (ℕ×ℕ)) {a c K : ℝ} (az : 0≤a) (cz : 0≤c) (cu : c≤1) (Kz : 0≤K)
    (finiteError : exp (-((u.j:ℝ)^10))≤c^2/(q:ℝ))
    (weights : (ℕ×ℕ)→List (Option ℤ)→ℝ)
    (weightCap : ∀v∈S,∀xs,0≤weights v xs ∧ weights v xs≤a)
    (diag : ∀v∈S,SamplerTransfer.vector (SamplerTransfer.ideal u.σ) d (sourcePointTest q z Q r f s v)≤K*c/q)
    (pair : ∀v∈S,∀w∈S,v≠w → SamplerTransfer.vector (SamplerTransfer.ideal u.σ) d
      (fun xs => sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs)≤K*c^2/q) :
    SamplerTransfer.vector u.mean d (fun xs => (∑v∈S,weights v xs*sourcePointTest q z Q r f s v xs)^2)≤
      (a^2*(K+1)/q)*(c*(S.card:ℝ)+c^2*(S.card:ℝ)^2) := by
  let F := sourcePointTest q z Q r f s
  let D := SamplerTransfer.vector u.mean d
  let I := SamplerTransfer.vector (SamplerTransfer.ideal u.σ) d
  let atom := fun v w xs => F v xs*F w xs
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have cp : c^2≤c := by nlinarith only [mul_nonneg cz (sub_nonneg.mpr cu)]
  have diff (v w : ℕ×ℕ) : D (atom v w)≤I (atom v w)+exp (-((u.j:ℝ)^10)) := by
    have test (xs : List (Option ℤ)) : 0≤atom v w xs ∧ atom v w xs≤1 := by
      obtain ⟨xz,xu⟩ := sourcePointUnit f s v xs
      obtain ⟨yz,yu⟩ := sourcePointUnit f s w xs
      exact ⟨mul_nonneg xz yz,(mul_le_mul xu yu yz zero_le_one).trans_eq (one_mul 1)⟩
    have err := FiniteGaussianCost.product u.j u.σ d u.large ((NeZero.pos q).trans_le σq) dj
      u.w u.M u.capacity u.volume u.positive u.rounded (atom v w) test
    have one := (abs_le.mp err).2
    change D (atom v w)-I (atom v w)≤_ at one
    linarith only [one]
  have estimate (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) :
      D (atom v w)≤(if v=w then (K+1)*c/q else 0)+(K+1)*c^2/q := by
    by_cases h : v=w
    · subst w
      have sq : atom v v=F v := funext (sourcePointIdempotent f s v)
      have localDiag : I (F v)≤K*c/q := diag v hv
      rw [←sq] at localDiag
      have cost := (diff v v).trans (add_le_add localDiag
        (finiteError.trans (div_le_div_of_nonneg_right cp qp.le)))
      rw [if_pos rfl]
      calc
        _ ≤ (K+1)*c/q := cost.trans_eq (by ring)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · rw [if_neg h,zero_add]
      exact ((diff v w).trans (add_le_add (pair v hv w hw h) finiteError)).trans_eq (by ring)
  have dom (xs : List (Option ℤ)) :
      (∑v∈S,weights v xs*F v xs)^2≤a^2*(∑v∈S,∑w∈S,atom v w xs) := by
    have sz : 0≤∑v∈S,weights v xs*F v xs := sum_nonneg (fun v hv =>
      mul_nonneg (weightCap v hv xs).1 (sourcePointUnit f s v xs).1)
    have cap : (∑v∈S,weights v xs*F v xs)≤a*(∑v∈S,F v xs) := by
      rw [mul_sum]
      exact sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right
        (weightCap v hv xs).2 (sourcePointUnit f s v xs).1)
    have sq := pow_le_pow_left₀ sz cap 2
    have unweighted : (∑v∈S,F v xs)^2=∑v∈S,∑w∈S,atom v w xs := by
      rw [pow_two,Finset.sum_mul_sum]
    exact sq.trans_eq (by rw [mul_pow,unweighted])
  have h := FiniteGaussianRoot.listOrdered u.mean u.mono d _ _ dom
  change _≤D (fun xs => a^2*(∑v∈S,∑w∈S,atom v w xs)) at h
  apply h.trans
  dsimp only [D]
  rw [vectorScale]
  simp_rw [vectorSum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun v hv => sum_le_sum (estimate v hv))) (pow_nonneg az 2)).trans_eq ?_
  have diagonal (v : ℕ×ℕ) (hv : v∈S) :
      (∑w∈S,if v=w then (K+1)*c/q else 0)=(K+1)*c/q := by
    rw [sum_eq_single v]
    · simp
    · intro b _ hb; simp only [if_neg (Ne.symm hb)]
    · exact fun h => (h hv).elim
  have all :
      (∑v∈S,∑w∈S,((if v=w then (K+1)*c/q else 0)+(K+1)*c^2/q))=
        (S.card:ℝ)*((K+1)*c/q+(S.card:ℝ)*((K+1)*c^2/q)) := by
    calc
      _ = ∑_v∈S,((K+1)*c/q+(S.card:ℝ)*((K+1)*c^2/q)) := by
        apply sum_congr rfl
        intro v hv
        simp only [sum_add_distrib,diagonal v hv,sum_const,nsmul_eq_mul]
      _ = _ := by simp; ring
  rw [all]
  ring

structure IdealSourcePairs (d q y z M V P : ℕ) [Fact q.Prime] (σ c K : ℝ)
    (f : ℕ→ℕ→Fin (d+1)→ℤ) : Prop where
  single : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,admissible q Q r s →
    ∀v∈sourcePoints q y M V P Q r s,
    SamplerTransfer.vector (SamplerTransfer.ideal σ) d (sourcePointTest q z Q r (f Q r) s v)≤K*c/q
  distinct : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,admissible q Q r s →
    ∀v∈sourcePoints q y M V P Q r s,∀w∈sourcePoints q y M V P Q r s,v≠w →
    SamplerTransfer.vector (SamplerTransfer.ideal σ) d
      (fun xs => sourcePointTest q z Q r (f Q r) s v xs*sourcePointTest q z Q r (f Q r) s w xs)≤K*c^2/q

def sourceCoefficientEnergy (u : Sampler) {d : ℕ} (q y z M V P : ℕ) [Fact q.Prime]
    (f : ℕ→ℕ→Fin (d+1)→ℤ) (w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ) : ℝ :=
  originalMean M (fun Q r => SamplerTransfer.vector u.mean d (fun xs =>
    ∑s : ZMod q,if admissible q Q r s then
      (∑v∈sourcePoints q y M V P Q r s,w Q r s v xs*sourcePointTest q z Q r (f Q r) s v xs)^2 else 0))

theorem sumAllowed {q M Q : ℕ} [NeZero q] (f : ℕ→ZMod q→ℝ) :
    (∑r∈offsets M,∑s : ZMod q,if admissible q Q r s then f r s else 0)=
      ∑t∈allowedLabels q M Q,f t.1 t.2 := by
  rw [allowedLabels,sum_filter,sum_product]

/-- Integrate the positive coefficient energy on the exact original
tape. The two local ideal-law inputs are indexed by all actual points
and distinct pairs, including those in exceptional rational draws. -/
theorem aggregateSourcePairs (u : Sampler) (d q y z M V P : ℕ) [Fact q.Prime]
    (ep : 0<envSize M) (σq : q≤u.σ) (dj : d≤u.j)
    (f : ℕ→ℕ→Fin (d+1)→ℤ) {a c K : ℝ} (az : 0≤a) (cz : 0≤c) (cu : c≤1) (Kz : 0≤K)
    (finiteError : exp (-((u.j:ℝ)^10))≤c^2/(q:ℝ))
    (w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ)
    (weightCap : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,
      ∀v∈sourcePoints q y M V P Q r s,∀xs,0≤w Q r s v xs ∧ w Q r s v xs≤a)
    (localBounds : IdealSourcePairs d q y z M V P u.σ c K f) :
    sourceCoefficientEnergy u q y z M V P f w≤a^2*(K+1)*(1+2*c^2*sourceSquareMean q y M V P) := by
  let G (Q r : ℕ) (s : ZMod q) := 1+2*c^2*(sourceCount q y M V P Q r s:ℝ)^2
  let H (Q r : ℕ) := ∑s : ZMod q,if admissible q Q r s then G Q r s else 0
  let A := a^2*(K+1)
  have az' : 0≤A := by dsimp [A]; positivity
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have integral : sourceCoefficientEnergy u q y z M V P f w≤originalMean M (fun Q r => (A/q)*H Q r) := by
    unfold sourceCoefficientEnergy
    apply originalMono
    intro Q hQ r hr
    rw [vectorSum]
    dsimp only [H]
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    by_cases h : admissible q Q r s
    · simp only [if_pos h]
      have bound := finiteSourcePairs u σq dj (f Q r) s (sourcePoints q y M V P Q r s) az cz cu Kz finiteError
        (w Q r s) (weightCap Q hQ r hr s) (localBounds.single Q hQ r hr s h) (localBounds.distinct Q hQ r hr s h)
      refine bound.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg az' qp.le))
      dsimp only [G,sourceCount]
      have e := sq_nonneg (c*((sourcePoints q y M V P Q r s).card:ℝ)-1/2)
      nlinarith only [e]
    · simp only [if_neg h,vectorConst,mul_zero,le_refl]
  let N : ℝ := ∑Q∈fieldPrimes M,((allowedLabels q M Q).card:ℝ)
  let B : ℝ := ∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceCount q y M V P Q t.1 t.2:ℝ)^2
  have amount :
      originalMean M (fun Q r => (A/q)*H Q r)=A*(N/(envSize M*q)+2*c^2*sourceSquareMean q y M V P) := by
    rw [originalScale]
    have sums : (∑Q∈fieldPrimes M,∑r∈offsets M,H Q r)=N+2*c^2*B := by
      dsimp only [H]
      simp_rw [sumAllowed]
      simp only [G,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum,N,B]
    unfold originalMean sourceSquareMean
    rw [sums]
    change A/(q:ℝ)*((N+2*c^2*B)/envSize M)=A*(N/(envSize M*q)+2*c^2*(B/(envSize M*q)))
    ring
  rw [amount] at integral
  exact integral.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    ((div_le_one (mul_pos ep qp)).mpr numberAdmissible) _) az')

/-- Dirichlet GRH supplies the rational part of the original-coefficient
second moment. The algebraic inputs remain the individual ideal
Gaussian one-point and distinct-pair estimates. -/
theorem positiveIncomingFromPairs (grh : CharacterAbel.GRH) : ∃ C : ℝ,0≤C ∧
    ∀(u : Sampler) (d q y z M V P : ℕ) [Fact q.Prime],
    4≤M → 0<envSize M → y≤P → q≤V/2 → V≤P → 2*P≤3*M/4 → q≤u.σ → d≤u.j →
    (∀Q∈fieldPrimes M,sourceAllowance C q M V P Q≤sourceReference q y M V P) →
    ∀(f : ℕ→ℕ→Fin (d+1)→ℤ) {a c K : ℝ},0≤a → 0≤c → c≤1 → 0≤K →
    exp (-((u.j:ℝ)^10))≤c^2/(q:ℝ) →
    ∀(w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ),
    (∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,
      ∀v∈sourcePoints q y M V P Q r s,∀xs,0≤w Q r s v xs ∧ w Q r s v xs≤a) →
    IdealSourcePairs d q y z M V P u.σ c K f →
    sourceCoefficientEnergy u q y z M V P f w≤
      a^2*(K+1)*(1+2*c^2*(50*(sourceReference q y M V P)^2+
        2*sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q))) := by
  obtain ⟨C,cz,rational⟩ := pooledSecondMoment grh
  refine ⟨C,cz,?_⟩
  intro u d q y z M V P qq m4 ep yp qv vp pm wide dj allowance f a c K az cz' cu Kz err w cap pairs
  have actual := aggregateSourcePairs u d q y z M V P ep wide dj f az cz' cu Kz err w cap pairs
  have raw := rational q y M V P m4 ep yp qv vp pm allowance
  exact actual.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left raw (by positivity)) _) (by positivity))

/-- The deterministic source normalization converts the finite bound
to a polynomial coefficient multiplying the inverse prime squared. -/
theorem scaledIncomingPrice {a c K m E B : ℝ} {q : ℕ}
    (az : 0≤a) (cz : 0≤c) (Kz : 0≤K) (mz : 0≤m)
    (expected : 1≤m*c) (residual : E≤m^2) (budget : a*(m*c)≤B/q) :
    a^2*(K+1)*(1+2*c^2*(50*m^2+2*E))≤105*(K+1)*(B/q)^2 := by
  have cap : (a*(m*c))^2≤(B/q)^2 :=
    pow_le_pow_left₀ (mul_nonneg az (mul_nonneg mz cz)) budget 2
  have line : 1+2*c^2*(50*m^2+2*E)≤105*(m*c)^2 := by
    have r := mul_le_mul_of_nonneg_left residual (sq_nonneg c)
    have u := one_le_pow₀ (n := 2) expected
    nlinarith only [r,u]
  calc
    _ ≤ a^2*(K+1)*(105*(m*c)^2) := mul_le_mul_of_nonneg_left line (by positivity)
    _ = 105*(K+1)*(a*(m*c))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (by positivity)

end CoefficientMoment

end FifthIncoming

#print axioms FifthIncoming.childPrimitive
#print axioms FifthIncoming.childBoxCount
#print axioms FifthIncoming.childResidual
#print axioms FifthIncoming.deficientProbability
#print axioms FifthIncoming.failureBoundExpanded
#print axioms FifthIncoming.actualDeficientOctave
#print axioms FifthIncoming.actualDeficientLevel
#print axioms FifthIncoming.pooledCard
#print axioms FifthIncoming.smoothPruning
#print axioms FifthIncoming.sourcePrincipal
#print axioms FifthIncoming.sourceResidual
#print axioms FifthIncoming.sourcePairDeterminant
#print axioms FifthIncoming.sourceAngleRange
#print axioms FifthIncoming.pooledSecondMoment
#print axioms FifthIncoming.markedSourceSecondMoment
#print axioms FifthIncoming.finiteSourcePairs
#print axioms FifthIncoming.sampledFormValue
#print axioms FifthIncoming.sampledAnchor
#print axioms FifthIncoming.aggregateSourcePairs
#print axioms FifthIncoming.positiveIncomingFromPairs
#print axioms FifthIncoming.scaledIncomingPrice
