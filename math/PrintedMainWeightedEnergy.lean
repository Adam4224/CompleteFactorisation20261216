module

public import NativeWeightedPooledCentre
public import MainInternalRationalLaw

@[expose] public section

/-! Astra 6.2. Original weighted ratio energy for the actual primitive
main internal boxes and the true denominator deletion at the root prime. -/
noncomputable section
namespace PrintedMainWeightedEnergy

open Filter Finset Real FifthIncoming FifthWindowCase RationalSampling OriginalRational
open PhysicalRationalHistogram NativeWeightedRationalPoints NativeWeightedRationalPrincipal
open NativeWeightedPooledCentre
open scoped Classical BigOperators Topology
set_option maxHeartbeats 7500000
set_option maxRecDepth 19000

theorem raw_eq_childBox {q y M V Q r : ℕ} [Fact q.Prime]
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
    RationalPointInverse.raw q Q r 1 V s (childNumerators q y M V) (childDenominatorsAt q V)=
      childBox q y M V Q r s := by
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

theorem onSample {q y M V : ℕ} [Fact q.Prime] (mp : 0<M)
    (ym : y≤3*M/4) (vm : V≤3*M/4) (qm : q≤3*M/4) (w : ℕ→ℝ) :
    let U := childNumerators q y M V
    let B := childDenominatorsAt q V
    ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,
      exposure q Q 1 V U B w (phaseUnit q M Q t) t)≤largeSievePrice M V U B w := by
  intro U B
  have denom (b : ℕ) (hb : b∈B) : b∈childDenominators V := (mem_filter.mp hb).1
  have cn (Q : ℕ) (hQ : Q∈fieldPrimes M) (v : ℕ) (hv : v∈U) :
      v.Coprime Q ∧ v.Coprime q :=
    ⟨numeratorCoprime hv (fieldPrimeData hQ).1 (ym.trans_lt (fieldPrimeData hQ).2.1),
      (numeratorData hv).2.2.2.2⟩
  have cb (Q : ℕ) (hQ : Q∈fieldPrimes M) (b : ℕ) (hb : b∈B) :
      b.Coprime Q ∧ b.Coprime q :=
    ⟨primeCoprime (denominatorData (denom b hb)).1 (fieldPrimeData hQ).1
      ((denominatorLe (denom b hb)).trans_lt (vm.trans_lt (fieldPrimeData hQ).2.1)),
      (mem_filter.mp hb).2⟩
  have atQ (Q : ℕ) (hQ : Q∈fieldPrimes M) : Q.Prime ∧ 3*M/4≤Q ∧ Q≤M ∧ Q.Coprime q := by
    obtain ⟨pr,lo,hi⟩ := fieldPrimeData hQ
    exact ⟨pr,lo.le,hi,(primeCoprime Fact.out pr (qm.trans_lt lo)).symm⟩
  have sz (v : ℕ) (hv : v∈U) (b : ℕ) (hb : b∈B) : v*b≤productEnd M V := by
    have e := (numeratorData hv).2.2.1
    have hi : v≤numeratorEnd M V := by unfold numeratorEnd;omega
    exact Nat.mul_le_mul hi (denominatorLe (denom b hb))
  exact integrated q 1 V M (3*M/4) (productEnd M V) mp (by decide) (fieldPrimes M) (offsets M)
    U B w (fun Q=>allowedLabels q M Q) (fun _=>1) (fun _=>1) (fun Q=>fieldUnit q M Q qm) (fun Q t=>phaseUnit q M Q t)
    atQ (fun _ hQ _ hr=>offsetLt hQ hr) sz (fun v hv=>(numeratorData hv).1)
    (fun b hb=>⟨(denominatorData (denom b hb)).1,denominatorLe (denom b hb)⟩)
    cn cb (fun _ hQ=>fieldUnitVal qm hQ) (fun _ _=>by simp) (fun _ _=>by simp)
    (fun _ _ _ ht=>(mem_product.mp (mem_filter.mp ht).1).1) (fun _ hQ t ht=>phaseUnitCode hQ t ht)
    (fun _ _ t ht v hv b hb=>by
      simpa only [one_mul] using numeratorTimesDenominator (mem_product.mp (mem_filter.mp ht).1).1 hv (denom b hb))

def prefixError (C : ℝ) (q M V : ℕ) : ℝ :=
  2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*(numeratorEnd M V:ℝ)^(1/2+SmoothPrefixTransfer.loss)

theorem weightedRaw (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ (q y M V : ℕ) [Fact q.Prime],4≤M → 0<envSize M →
      y≤3*M/4 → V≤3*M/4 → q≤3*M/4 → ∀w : ℕ→ℝ,
    let U := childNumerators q y M V
    let B := childDenominatorsAt q V
    let m := scale q M U B w
    let full := envSize M*(q:ℝ)
    let E := fun Q : ℕ=>(∑b∈B,|w b|)*prefixError C q M V / Q.totient
    FifthChildRationalGrid.markedMean q M
      (fun Q r s=>(weighted (childBox q y M V Q r s) w-m*primeBias M Q)^2)≤
      2*largeSievePrice M V U B w/(((3*M/4:ℕ):ℝ)*full)+
      2*FifthChildRationalGrid.markedMean q M (fun Q _ _=>(E Q)^2) := by
  obtain ⟨C,C0,principal⟩ := NativeWeightedRationalPrincipal.fromGRH grh
  refine ⟨C,C0,?_⟩
  intro q y M V pr M4 env ym vm qm w U B m full error
  have Mpos : 0<M := by omega
  have fullp : 0<full := mul_pos env (Nat.cast_pos.mpr (NeZero.pos q))
  have lop : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  let Rem := fun Q t=>exposure q Q 1 V U B w (phaseUnit q M Q t) t
  have places (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈allowedLabels q M Q) :
      (weighted (childBox q y M V Q t.1 t.2) w-m*primeBias M Q)^2≤2*Rem Q t+2*(error Q)^2 := by
    letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
    let x := weighted (childBox q y M V Q t.1 t.2) w
    let v := fraction Q q U B w (phaseUnit q M Q t)
    have err : |v-m*primeBias M Q|≤error Q := by
      have lt : (M*V-1)/16≤numeratorEnd M V := by
        unfold numeratorEnd
        have p := Nat.zero_le (M*V)
        omega
      have z := principal Q q y ((M*V-1)/16) (numeratorEnd M V) B w (phaseUnit q M Q t) lt
      change |v-reference Q q U B w|≤_ at z
      rw [factor Q q M Mpos,ZMod.card_units_eq_totient] at z
      exact z
    have cost : Rem Q t=(x-v)^2 := by
      dsimp only [Rem,exposure]
      rw [dif_neg (NeZero.ne Q),
        raw_eq_childBox hQ (mem_product.mp (mem_filter.mp ht).1).1 t.2 (mem_filter.mp ht).2]
    change (x-m*primeBias M Q)^2≤_
    rw [cost]
    have obs := pow_le_pow_left₀ (abs_nonneg _) err 2
    rw [sq_abs] at obs
    nlinarith only [obs,sq_nonneg ((x-v)-(v-m*primeBias M Q))]
  have a := sum_le_sum (fun Q hQ=>sum_le_sum (fun t ht=>places Q hQ t ht))
  simp only [sum_add_distrib,←mul_sum] at a
  simp only [FifthChildRationalGrid.markedMeanSum]
  apply (div_le_div_of_nonneg_right a fullp.le).trans
  rw [add_div]
  apply add_le_add
  · have energy := onSample Mpos ym vm qm w
    change ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,Rem Q t)≤_ at energy
    have k := mul_le_mul_of_nonneg_left ((le_div_iff₀ lop).mpr ((mul_comm _ _).le.trans energy)) (by norm_num : (0:ℝ)≤2)
    exact (div_le_div_of_nonneg_right k fullp.le).trans_eq (by ring)
  · exact (mul_div_assoc 2 _ _).le

end PrintedMainWeightedEnergy
#print axioms PrintedMainWeightedEnergy.weightedRaw
