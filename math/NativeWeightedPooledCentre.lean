module

public import NativeWeightedPooledPrincipal
public import MainRoutedPooled

@[expose] public section

/-! Astra 6.2. The deterministic denominator-weighted centre on the
actual pooled source octave, with the complete original offset/root law. -/
noncomputable section
namespace NativeWeightedPooledCentre

open Finset Real FifthIncoming FifthWindowCase RationalSampling OriginalRational
open PhysicalRationalHistogram NativeWeightedRationalPoints NativeWeightedRationalPrincipal
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000

def scale (q M : ℕ) (U B : Finset ℕ) (w : ℕ→ℝ) : ℝ :=
  (∑b∈B,w b)*((U.card:ℝ)/q.totient)/M

def primeBias (M Q : ℕ) : ℝ := (M:ℝ)/Q.totient

theorem factor (Q q M : ℕ) [NeZero Q] (mp : 0<M) (U B : Finset ℕ) (w : ℕ→ℝ) :
    reference Q q U B w=scale q M U B w*primeBias M Q := by
  have h : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr mp.ne'
  rw [reference,coefficient,ZMod.card_units_eq_totient,scale,primeBias]
  calc
    _ = ((∑b∈B,w b)*((U.card:ℝ)/q.totient)) / Q.totient := by ring
    _ = ((((∑b∈B,w b)*((U.card:ℝ)/q.totient))/M)*(M:ℝ))/Q.totient := by
      rw [div_mul_cancel₀ _ h]
    _ = _ := mul_div_assoc _ _ _

def largeSievePrice (M V : ℕ) (U B : Finset ℕ) (w : ℕ→ℝ) : ℝ :=
  ((M:ℝ)^2+4*Real.pi*(productEnd M V+1))*
    ((productEnd M V).size*((U.card:ℝ)*(∑b∈B,(w b)^2)))

theorem onSample {q y M V P : ℕ} [Fact q.Prime] (mp : 0<M) (yp : y≤P)
    (qv : q≤V/2) (qP : q≤P) (vm : V≤3*M/4) (pm : 2*P≤3*M/4) (w : ℕ→ℝ) :
    let U := pooledNumerators q y M V P
    let B := childDenominators V
    ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,
      exposure q Q 1 V U B w (phaseUnit q M Q t) t)≤largeSievePrice M V U B w := by
  intro U B
  have qM : q≤3*M/4 := qP.trans (by omega)
  have vcap (Q : ℕ) (hQ : Q∈fieldPrimes M) (v : ℕ) (hv : v∈U) :
      0<v ∧ M*V≤16*v ∧ 8*v≤M*V ∧ v.Coprime Q ∧ v.Coprime q :=
    pooledData yp qP (fieldPrimeData hQ).1 (pm.trans_lt (fieldPrimeData hQ).2.1) hv
  have copB (Q : ℕ) (hQ : Q∈fieldPrimes M) (b : ℕ) (hb : b∈B) : b.Coprime Q ∧ b.Coprime q := by
    have bprime := (denominatorData hb).1
    exact ⟨primeCoprime bprime (fieldPrimeData hQ).1
      ((denominatorLe hb).trans_lt (vm.trans_lt (fieldPrimeData hQ).2.1)),
      (primeCoprime Fact.out bprime (qv.trans_lt (denominatorData hb).2.1)).symm⟩
  have rawPos (v : ℕ) (hv : v∈U) : 0<v ∧ 8*v≤M*V := by
    obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    have hd := tagData (sourcePrimeData hp).1.pos hk
    exact ⟨Nat.mul_pos (sourcePrimeData hp).1.pos hd.1,hd.2.2.1⟩
  have size (v : ℕ) (hv : v∈U) (b : ℕ) (hb : b∈B) : v*b≤productEnd M V := by
    have h := (rawPos v hv).2
    have hi : v≤numeratorEnd M V := by unfold numeratorEnd;omega
    exact Nat.mul_le_mul hi (denominatorLe hb)
  have atQ (Q : ℕ) (hQ : Q∈fieldPrimes M) : Q.Prime ∧ 3*M/4≤Q ∧ Q≤M ∧ Q.Coprime q := by
    obtain ⟨pr,lo,hi⟩ := fieldPrimeData hQ
    exact ⟨pr,lo.le,hi,(primeCoprime Fact.out pr (qM.trans_lt lo)).symm⟩
  exact integrated q 1 V M (3*M/4) (productEnd M V) mp (by decide) (fieldPrimes M) (offsets M)
    U B w (fun Q=>allowedLabels q M Q) (fun _=>1) (fun _=>1) (fun Q=>fieldUnit q M Q qM) (fun Q t=>phaseUnit q M Q t)
    atQ (fun _ hQ _ hr=>offsetLt hQ hr) size (fun v hv=>(rawPos v hv).1)
    (fun _ hb=>⟨(denominatorData hb).1,denominatorLe hb⟩) (fun Q hQ v hv=>(vcap Q hQ v hv).2.2.2)
    copB (fun _ hQ=>fieldUnitVal qM hQ) (fun _ _=>by simp) (fun _ _=>by simp)
    (fun _ _ _ ht=>(mem_product.mp (mem_filter.mp ht).1).1) (fun _ hQ t ht=>phaseUnitCode hQ t ht)
    (fun _ _ t ht v hv b hb=>by
      have hr := (mem_product.mp (mem_filter.mp ht).1).1
      have rm : M≤2*t.1 := by have rt := (mem_Ioc.mp hr).1;omega
      have bv : V≤2*b := by have bt := (denominatorData hb).2.1;omega
      have prod := Nat.mul_le_mul rm bv
      have hi := (rawPos v hv).2
      nlinarith only [prod,hi,Nat.zero_le (t.1*b)])

theorem weightedRaw (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ (q y M V P : ℕ) [Fact q.Prime], 4≤M → 0<envSize M → y≤P →
      q≤V/2 → q≤P → V≤3*M/4 → 2*P≤3*M/4 → ∀w : ℕ→ℝ,
    let U := pooledNumerators q y M V P
    let B := childDenominators V
    let m := scale q M U B w
    let full := envSize M*(q:ℝ)
    let error := fun Q : ℕ=>(∑b∈B,|w b|) * NativeWeightedPooledPrincipal.allowance C q M V P / Q.totient
    (∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,
      (weighted (sourcePoints q y M V P Q t.1 t.2) w-m*primeBias M Q)^2)/full≤
      2*largeSievePrice M V U B w/(((3*M/4:ℕ):ℝ)*full)+
      2*(∑Q∈fieldPrimes M,∑_t∈allowedLabels q M Q,(error Q)^2)/full := by
  obtain ⟨C,C0,principal⟩ := NativeWeightedPooledPrincipal.fromGRH grh
  refine ⟨C,C0,?_⟩
  intro q y M V P pr M4 env yp qv qP vm pm w U B m full error
  have Mpos : 0<M := by omega
  have fullp : 0<full := mul_pos env (Nat.cast_pos.mpr (NeZero.pos q))
  have lop : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  let Rem := fun Q t=>exposure q Q 1 V U B w (phaseUnit q M Q t) t
  have places (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (_ht : t∈allowedLabels q M Q) :
      (weighted (sourcePoints q y M V P Q t.1 t.2) w-m*primeBias M Q)^2≤2*Rem Q t+2*(error Q)^2 := by
    letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
    let x := weighted (sourcePoints q y M V P Q t.1 t.2) w
    let v := fraction Q q U B w (phaseUnit q M Q t)
    have err : |v-m*primeBias M Q|≤error Q := by
      have z := principal Q q y M V P yp qP B w (phaseUnit q M Q t)
      rw [factor Q q M Mpos,ZMod.card_units_eq_totient] at z
      exact z
    have cost : Rem Q t=(x-v)^2 := by
      dsimp only [Rem,exposure]
      rw [dif_neg (NeZero.ne Q)]
      rfl
    change (x-m*primeBias M Q)^2≤_
    rw [cost]
    have obs := pow_le_pow_left₀ (abs_nonneg _) err 2
    rw [sq_abs] at obs
    nlinarith only [obs,sq_nonneg ((x-v)-(v-m*primeBias M Q))]
  have a := sum_le_sum (fun Q hQ=>sum_le_sum (fun t ht=>places Q hQ t ht))
  simp only [sum_add_distrib,←mul_sum] at a
  apply (div_le_div_of_nonneg_right a fullp.le).trans
  rw [add_div]
  apply add_le_add_left
  have energy := onSample Mpos yp qv qP vm pm w
  change ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,Rem Q t)≤_ at energy
  have k := mul_le_mul_of_nonneg_left ((le_div_iff₀ lop).mpr ((mul_comm _ _).le.trans energy)) (by norm_num : (0:ℝ)≤2)
  exact (div_le_div_of_nonneg_right k fullp.le).trans_eq (by ring)

end NativeWeightedPooledCentre
