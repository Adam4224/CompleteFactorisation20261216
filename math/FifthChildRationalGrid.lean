module

public import FifthChildRationalPopulation
public import ActualThinPairs

@[expose] public section

/-! Astra 6.2. All cells in the untagged first-child box under the
original rational environment and the independent prospective slope. -/
noncomputable section
namespace FifthChildRationalGrid
set_option maxRecDepth 1024
open Finset Filter Real FifthIncoming FifthChildRationalPopulation FifthOwnRationalPopulation
open RationalGridEnergy RationalSampling RationalPointInverse IntegerInputScales FifthWindowCase
open scoped Classical BigOperators Topology

def vkey (j M V : ℕ) := numeratorBin j M V 1
def bkey (j V : ℕ) := denominatorBin j V
def vHi (j M V i : ℕ) := min (numeratorEnd M V) (((i+1)*(M*V)-1)/j)
def vLo (j M V i : ℕ) := min (vHi j M V i) (max ((M*V-1)/16) ((i*(M*V)-1)/j))

theorem binWindow {D j n i : ℕ} (Dp : 0<D) (jp : 0<j) (np : 0<n) :
    bin j n D=i ↔ (i*D-1)/j<n ∧ n≤((i+1)*D-1)/j := by
  change j*n/D=i ↔ _
  rw [Nat.div_lt_iff_lt_mul jp,Nat.le_div_iff_mul_le jp]
  constructor
  · intro h
    have a := Nat.div_mul_le_self (j*n) D
    rw [h] at a
    have a' : i*D-1<n*j := by
      rw [mul_comm n j]
      by_cases z : i=0
      · simp only [z,zero_mul,Nat.zero_sub];exact Nat.mul_pos jp np
      · exact (Nat.sub_lt (Nat.mul_pos (Nat.pos_of_ne_zero z) Dp) (by decide : 0<1)).trans_le a
    have b : j*n<(i+1)*D := (Nat.div_lt_iff_lt_mul Dp).mp (by rw [h];omega)
    exact ⟨a',by rw [mul_comm n j];omega⟩
  · rintro ⟨a,b⟩
    have lo : i≤j*n/D := (Nat.le_div_iff_mul_le Dp).mpr (by rw [mul_comm n j] at a;omega)
    have hi : j*n/D< i+1 := (Nat.div_lt_iff_lt_mul Dp).mpr (by
      rw [mul_comm n j] at b
      have h := Nat.mul_pos (show 0< i+1 by omega) Dp
      omega)
    omega

theorem exactNumeratorCell {q y j M V i : ℕ} (jp : 0<j) (mv : 0<M*V) :
    cell (childNumerators q y M V) (vkey j M V) i=
      SmoothDenominatorMarginal.numerators q y (vLo j M V i) (vHi j M V i) := by
  ext n
  simp only [cell,childNumerators,SmoothDenominatorMarginal.numerators,mem_filter,mem_Ioc]
  have key : vkey j M V n=bin j n (M*V) := by simp [vkey,numeratorBin]
  rw [key]
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,sm,un⟩,lab⟩
    have np := (Nat.zero_le _).trans_lt lo
    obtain ⟨a,b⟩ := (binWindow mv jp np).mp lab
    exact ⟨⟨(min_le_right _ _).trans_lt (max_lt_iff.mpr ⟨lo,a⟩),le_min hi b⟩,sm,un⟩
  · rintro ⟨⟨lo,hi⟩,sm,un⟩
    have origLo : max ((M*V-1)/16) ((i*(M*V)-1)/j)<n := by
      rcases min_lt_iff.mp lo with h|h
      · exact False.elim ((not_lt_of_ge hi) h)
      · exact h
    obtain ⟨left,right⟩ := max_lt_iff.mp origLo
    have origHi : n≤numeratorEnd M V := hi.trans (min_le_left _ _)
    have upper : n≤((i+1)*(M*V)-1)/j := hi.trans (min_le_right _ _)
    exact ⟨⟨⟨left,origHi⟩,sm,un⟩,(binWindow mv jp ((Nat.zero_le _).trans_lt left)).mpr ⟨right,upper⟩⟩

theorem vLabels {q y j M V : ℕ} (jp : 0<j) :
    ∀v∈childNumerators q y M V,vkey j M V v∈range j := by
  intro v hv
  have h := numeratorData hv
  have a : v<M*V := by nlinarith only [h.1,h.2.2.1]
  simpa [vkey,numeratorBin] using inBin jp a

theorem bLabels {q j V : ℕ} (jp : 0<j) :
    ∀b∈childDenominatorsAt q V,bkey j V b∈range j := by
  intro b hb
  exact denominatorBins jp b (mem_filter.mp hb).1

def cellCount (q y j M V Q r i k : ℕ) (s : ZMod q) : ℕ :=
  (raw q Q r 1 V s (cell (childNumerators q y M V) (vkey j M V) i)
    (cell (childDenominatorsAt q V) (bkey j V) k)).card

def cellReference (q y j M V Q i k : ℕ) : ℝ := OriginalSmoothRationalGrid.reference Q q
  (cell (childNumerators q y M V) (vkey j M V) i) (cell (childDenominatorsAt q V) (bkey j V) k)

def cellAllowance (C : ℝ) (q j M V Q i : ℕ) (B : Finset ℕ) : ℝ :=
  OriginalSmoothRationalGrid.allowance C Q q (vHi j M V i) (V+1) B

def cellError (C : ℝ) (q y j M V Q r i k : ℕ) (s : ZMod q) : ℝ :=
  OriginalSmoothRationalGrid.excess C q Q 1 V (vHi j M V i) (V+1) (r,s)
    (cell (childNumerators q y M V) (vkey j M V) i) (cell (childDenominatorsAt q V) (bkey j V) k)

set_option maxHeartbeats 900000 in
theorem integratedCells (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(q y j M V : ℕ) [Fact q.Prime], 0<j → 0<M → 0<V → y≤3*M/4 → V≤3*M/4 → q≤3*M/4 →
    ((3*M/4:ℕ):ℝ)*(∑i∈range j,∑k∈range j,∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,
        (cellError C q y j M V Q t.1 i k t.2)^2)≤residualPrice q y M V := by
  obtain ⟨C,cz,integrated⟩ := OriginalSmoothRationalGrid.integrated (I:=ℕ) (J:=ℕ) grh
  refine ⟨C,cz,?_⟩
  intro q y j M V inst jp mp vp yM vM qM
  let A := childNumerators q y M V
  let B := childDenominatorsAt q V
  have primeQ (Q : ℕ) (hQ : Q∈fieldPrimes M) : Q.Prime ∧ 3*M/4≤Q ∧ Q≤M ∧ Q.Coprime q := by
    obtain ⟨pr,lo,hi⟩ := fieldPrimeData hQ
    exact ⟨pr,lo.le,hi,(primeCoprime inst.out pr (qM.trans_lt lo)).symm⟩
  have copV (Q : ℕ) (hQ : Q∈fieldPrimes M) (v : ℕ) (hv : v∈A) : v.Coprime Q ∧ v.Coprime q :=
    ⟨numeratorCoprime hv (fieldPrimeData hQ).1 (yM.trans_lt (fieldPrimeData hQ).2.1),
      (numeratorData hv).2.2.2.2⟩
  have copB (Q : ℕ) (hQ : Q∈fieldPrimes M) (b : ℕ) (hb : b∈B) : b.Coprime Q ∧ b.Coprime q := by
    obtain ⟨bmem,bc⟩ := mem_filter.mp hb
    exact ⟨primeCoprime (denominatorData bmem).1 (fieldPrimeData hQ).1
      ((denominatorLe bmem).trans_lt (vM.trans_lt (fieldPrimeData hQ).2.1)),bc⟩
  have numerBound (v : ℕ) (hv : v∈A) : v≤numeratorEnd M V := (mem_Ioc.mp (mem_filter.mp hv).1).2
  have h := integrated q 1 M (3*M/4) (productEnd M V) V y (fieldPrimes M) (offsets M) A B
    (range j) (range j) (vkey j M V) (bkey j V) (vLo j M V) (vHi j M V)
    (fun _ => 0) (fun _ => V+1) (fun _ => 1) (fun _ => 1) (fun Q => fieldUnit q M Q qM)
    (fun Q => allowedLabels q M Q) (fun Q t => phaseUnit q M Q t)
    mp (by decide) (vLabels jp) (bLabels jp)
    (fun _ _ => ⟨min_le_left _ _,exactNumeratorCell jp (Nat.mul_pos mp vp)⟩)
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
  simpa only [A,B,cellError,residualPrice,Prod.mk.eta] using h

def markedMean (q M : ℕ) [NeZero q] (f : ℕ→ℕ→ZMod q→ℝ) : ℝ :=
  originalMean M (fun Q r => ∑s : ZMod q,if admissible q Q r s then f Q r s else 0)/(q:ℝ)

theorem markedMeanSum (q M : ℕ) [NeZero q] (f : ℕ→ℕ→ZMod q→ℝ) :
    markedMean q M f=(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,f Q t.1 t.2)/(envSize M*(q:ℝ)) := by
  simp only [markedMean,originalMean,div_div,allowedLabels,sum_filter,sum_product]

theorem markedMono (q M : ℕ) [NeZero q] (f g : ℕ→ℕ→ZMod q→ℝ)
    (h : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s,admissible q Q r s → f Q r s≤g Q r s) :
    markedMean q M f≤markedMean q M g := by
  unfold markedMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply originalMono
  intro Q hQ r hr
  apply sum_le_sum;intro s _
  split
  · exact h Q hQ r hr s ‹_›
  · exact le_rfl

theorem markedAdd (q M : ℕ) [NeZero q] (f g : ℕ→ℕ→ZMod q→ℝ) :
    markedMean q M (fun Q r s => f Q r s+g Q r s)=markedMean q M f+markedMean q M g := by
  simp only [markedMeanSum,sum_add_distrib,add_div]

theorem markedScale (q M : ℕ) [NeZero q] (c : ℝ) (f : ℕ→ℕ→ZMod q→ℝ) :
    markedMean q M (fun Q r s => c*f Q r s)=c*markedMean q M f := by
  simp only [markedMeanSum,←mul_sum]
  ring

theorem markedConst (q M : ℕ) [NeZero q] (ep : 0<envSize M) {c : ℝ} (c0 : 0≤c) :
    markedMean q M (fun _ _ _ => c)≤c := by
  have qp : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have uf (Q r : ℕ) : (∑s : ZMod q,if admissible q Q r s then c else 0)≤q*c := by
    have l := sum_le_sum (s := (univ : Finset (ZMod q))) (fun s _ => show (if admissible q Q r s then c else 0)≤c by
      split <;> first | exact le_rfl | exact c0)
    simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] using l
  unfold markedMean
  have le := originalMono M _ _ (fun Q _ r _ => uf Q r)
  rw [meanConst M ep] at le
  exact (div_le_div_of_nonneg_right le qp.le).trans_eq (by field_simp)

def sumErrors (C : ℝ) (q y j M V Q r : ℕ) (s : ZMod q) : ℝ :=
  ∑i∈range j,∑k∈range j,(cellError C q y j M V Q r i k s)^2
def paidError (q y M V : ℕ) : ℝ :=
  residualPrice q y M V/(((3*M/4:ℕ):ℝ)*envSize M*(q:ℝ))

theorem normalizedCells {C : ℝ} {q y j M V : ℕ} [NeZero q]
    (lo : 0<3*M/4) (ep : 0<envSize M)
    (energy : ((3*M/4:ℕ):ℝ)*(∑i∈range j,∑k∈range j,∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,
        (cellError C q y j M V Q t.1 i k t.2)^2)≤residualPrice q y M V) :
    markedMean q M (sumErrors C q y j M V)≤paidError q y M V := by
  have p : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have l : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr lo
  have comm : (∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,sumErrors C q y j M V Q t.1 t.2)=
      ∑i∈range j,∑k∈range j,∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,
        (cellError C q y j M V Q t.1 i k t.2)^2 := by
    simp only [sumErrors]
    conv_lhs =>
      congr
      · rfl
      · ext Q
        rw [sum_comm (s:=allowedLabels q M Q) (t:=range j)]
        congr
        · rfl
        · ext i
          rw [sum_comm (s:=allowedLabels q M Q) (t:=range j)]
    rw [sum_comm (s:=fieldPrimes M) (t:=range j)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=fieldPrimes M) (t:=range j)]
  rw [markedMeanSum,comm,paidError]
  apply (div_le_div_iff₀ (mul_pos ep p) (mul_pos (mul_pos l ep) p)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right energy (mul_pos ep p).le]

theorem meshEq (N : ℕ) : mesh N=ShortDescent.angleBins N := rfl

theorem meshNegligible {K : ℝ} (Kp : 0<K) : ∀ᶠ N : ℕ in atTop,log (mesh N:ℝ)≤workScale N/K := by
  filter_upwards [geometry,ShortDescent.logarithmBudget 4 (by norm_num) 2 (by norm_num : (0:ℝ)<1/30),
    timeTop.eventually_ge_atTop (2*K)] with N g l h
  let d := D N
  let x := rootScale N
  let b := d^(1/6:ℝ)
  have d1 : 1≤d := g.1
  have dp := zero_lt_one.trans_le d1
  have x1 : 1≤x := Real.one_le_rpow d1 (by norm_num)
  have xp := zero_lt_one.trans_le x1
  have q := pow_le_pow_left₀ (zero_le_one.trans g.2.1) g.2.2.1 2
  have t : (lam N)^2≤d^(1/30:ℝ) := by nlinarith only [q,l]
  have z : meshExponent N≤x := by
    have step := mul_le_mul_of_nonneg_left t (rpow_nonneg dp.le (1/6:ℝ))
    change meshExponent N≤b*d^(1/30:ℝ) at step
    have eq : b*d^(1/30:ℝ)=d^(1/5:ℝ) := by dsimp only [b];rw [←rpow_add dp];norm_num
    exact step.trans (eq.le.trans (rpow_le_rpow_of_exponent_le d1 (by norm_num : (1/5:ℝ)≤1/3)))
  have s0 : 0≤meshExponent N := by unfold meshExponent;positivity
  have one : log 2≤1 := by have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);linarith only [a]
  have upper : log (mesh N:ℝ)≤meshExponent N+log 2 := (RoundedScoreCutoffs.ceilLog s0).2.2
  have lower : (2*K)*x≤workScale N := by
    change _≤x*H N
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left h xp.le
  apply (le_div_iff₀ Kp).mpr
  have gg : log (mesh N:ℝ)≤2*x := by linarith only [z,one,upper,x1]
  nlinarith only [mul_le_mul_of_nonneg_right gg Kp.le,lower]

theorem capNumeratorCells (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀q : Octave N,∀i : ℕ,
    ((cell (childNumerators q.val (Cutoff N) (Height N) (Width N)) (vkey (mesh N) (Height N) (Width N)) i).card:ℝ)≤
      2048*(childNumerators q.val (Cutoff N) (Height N) (Width N)).card/(mesh N:ℝ) := by
  obtain ⟨u0,h⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  filter_upwards [arithmetic,meshRanges,scaleTop.eventually_ge_atTop (4096*u0)] with N ar meshInfo big
  intro q i
  have g := ar q
  have up : u0≤U N := by linarith only [g.indexLower,big]
  obtain ⟨rlo,rhi⟩ := meshInfo.2.2 (U N) g.indexLower g.indexUpper
  have top : tops (Height N) (Width N) 1=X N := by simp [tops,X,numeratorEnd]
  have XP : 1≤tops (Height N) (Width N) 1 := top.symm ▸ g.numeratorPositive
  have vol : (tops (Height N) (Width N) 1:ℝ)=exp (U N*log (Cutoff N:ℝ)) := by rw [top,g.exactExponent]
  have a := h (U N) up (rationalBits N) (mesh N) (Height N) (Width N) 1 g.cutoffBits meshInfo.1
    (by decide) XP g.saddleLower g.saddleUpper vol rlo rhi i
  rw [numeratorSet (octData q).1 g.cutoffGuard]
  exact a

theorem capDenominatorCells (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀q : Octave N,∀k : ℕ,
    ((cell (childDenominatorsAt q.val (Width N)) (bkey (mesh N) (Width N)) k).card:ℝ)≤
      64*(childDenominatorsAt q.val (Width N)).card/(mesh N:ℝ) := by
  filter_upwards [arithmetic,meshRanges,childExponent,widthTop.eventually primePriceSmall,widthTop.eventually_ge_atTop 32,
      meshNegligible (by norm_num : (0:ℝ)<10000),workTop.eventually_ge_atTop 20000] with N ar meshInfo ex price V32 sml w
  intro q k
  let V : ℝ := Width N
  let J : ℝ := mesh N
  have Vp : 0<V := by dsimp only [V];exact_mod_cast (show 0<Width N from (by decide : 0<32).trans_le V32)
  have V1 : 1≤V := by dsimp only [V];exact_mod_cast (show 1≤Width N from (by decide : 1≤32).trans V32)
  have Jp : 0<J := by dsimp only [J];exact_mod_cast (show 0<mesh N from (by decide : 0<2).trans_le meshInfo.1)
  have margin : (32:ℝ)*J≤V^(1/4:ℝ) := (log_le_log_iff (mul_pos (by norm_num) Jp) (rpow_pos_of_pos Vp _)).mp (by
    rw [log_mul (by norm_num) Jp.ne',log_rpow Vp]
    have c := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    change log J≤workScale N/10000 at sml
    have vl : log (childY N:ℝ)/2≤log V := ex.2.2.1
    linarith only [c,sml,ex.1,vl,w])
  have hV : 32*J≤V := margin.trans ((rpow_le_rpow_of_exponent_le V1 (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one V))
  have jV : mesh N≤Width N := Nat.cast_le.mp (show J≤V by linarith only [hV,Jp])
  have bound : primePrice (Width N)≤V/(32*J) := price.trans ((le_div_iff₀ (mul_pos (by norm_num) Jp)).mpr (by
    have t := mul_le_mul_of_nonneg_left margin (rpow_nonneg Vp.le (3/4:ℝ))
    rw [←rpow_add Vp] at t
    norm_num at t
    exact t))
  rw [denominatorSet (octData q).1 (ar q).widthGuard]
  exact denominatorCell rh (by have := meshInfo.1;omega) jV V32 bound k

theorem capReferenceCell {q y j M V Q i k : ℕ} (M4 : 4≤M) (qp : q.Prime) (jp : 0<j)
    (hQ : Q∈fieldPrimes M)
    (capA : ((cell (childNumerators q y M V) (vkey j M V) i).card:ℝ)≤2048*(childNumerators q y M V).card/(j:ℝ))
    (capB : ((cell (childDenominatorsAt q V) (bkey j V) k).card:ℝ)≤64*(childDenominatorsAt q V).card/(j:ℝ)) :
    cellReference q y j M V Q i k≤524288*childReference q y M V/(j:ℝ)^2 := by
  have Qlo := (fieldPrimeData hQ).2.1
  have h : (M:ℝ)≤2*(Q.totient:ℝ) := by rw [Nat.totient_prime (fieldPrimeData hQ).1];exact_mod_cast (show M≤2*(Q-1) by omega)
  have kq : (q:ℝ)≤2*(q.totient:ℝ) := by rw [Nat.totient_prime qp];exact_mod_cast (show q≤2*(q-1) by have := qp.two_le;omega)
  have mP : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have qP : (0:ℝ)<q := Nat.cast_pos.mpr qp.pos
  have qT : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have QT : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
  have prod := mul_le_mul kq h mP.le (show 0≤2*(q.totient:ℝ) by positivity)
  have cap := mul_le_mul capA capB (Nat.cast_nonneg _) (by positivity)
  unfold cellReference OriginalSmoothRationalGrid.reference childReference
  rw [div_div]
  refine (div_le_div_of_nonneg_right cap (mul_nonneg qT.le QT.le)).trans ?_
  have top := div_le_div_of_nonneg_left (show 0≤(2048*(childNumerators q y M V).card/(j:ℝ))*(64*(childDenominatorsAt q V).card/(j:ℝ)) by positivity)
    (show 0<(q:ℝ)*M/4 by positivity) (show (q:ℝ)*M/4≤(q.totient:ℝ)*Q.totient by nlinarith only [prod])
  exact top.trans_eq (by ring)

theorem allowanceMono {C : ℝ} (C0 : 0≤C) {q j M V Q i k : ℕ} :
    cellAllowance C q j M V Q i (cell (childDenominatorsAt q V) (bkey j V) k)≤childAllowance C q M V Q := by
  let B := childDenominatorsAt q V
  have hb : ((cell B (bkey j V) k).card:ℝ)≤B.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hn : (vHi j M V i:ℝ)≤numeratorEnd M V := Nat.cast_le.mpr (min_le_left _ _)
  unfold cellAllowance childAllowance OriginalSmoothRationalGrid.allowance
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have p := Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by norm_num [SmoothPrefixTransfer.loss] : (0:ℝ)≤1/2+SmoothPrefixTransfer.loss)
  have a := mul_le_mul_of_nonneg_left p (show 0≤2*(C*(q:ℝ)^SmoothPrefixTransfer.loss) by positivity)
  have b := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hb (show 0≤1+((V+1:ℕ):ℝ)/(q:ℝ) by positivity))
  exact mul_le_mul a b (sqrt_nonneg _) (by positivity)

set_option maxHeartbeats 900000 in
theorem allowanceAtMesh (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀q : Octave N,∀Q∈fieldPrimes (Height N),
      childAllowance C q.val (Height N) (Width N) Q≤m N q.val/(4*(mesh N:ℝ)^2) := by
  let K := max C 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [arithmetic,countsFromRH rh,meshRanges,scaleTop.eventually_ge_atTop 1000,
    workTop.eventually_ge_atTop (100*log (256*K)),timeTop.eventually_ge_atTop 1] with N geom counts info xBig wBig H1
  intro q Q hQ
  have d := geom q
  obtain ⟨a,b⟩ := counts q
  let P := (q.val:ℝ)
  let E := (X N:ℝ)
  let J := (mesh N:ℝ)
  let B := (childDenominatorsAt q.val (Width N)).card
  have qp : 0<P := Nat.cast_pos.mpr (octData q).1.pos
  have Xp : 0<E := by dsimp only [E];exact_mod_cast (show 0<X N from d.numeratorPositive)
  have Jp : 0<J := by dsimp only [J];exact_mod_cast (show 0<mesh N from (by decide : 0<2).trans_le info.1)
  have Vp : 0<(Width N:ℝ) := by exact_mod_cast (show 0<Width N from (by decide : 0<32).trans_le d.widthLarge)
  have Vl : 0<log (Width N:ℝ) := log_pos (by exact_mod_cast (show 1<Width N from (by decide : 1<32).trans_le d.widthLarge))
  have Bp : 0<(B:ℝ) := (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)).trans_le b
  have B1 : 1≤B := Nat.cast_pos.mp Bp
  have wH : 1000*H N≤workScale N := mul_le_mul_of_nonneg_right xBig (by linarith only [H1])
  have Wp : 0<workScale N := by linarith only [wH,H1]
  have l : log (256*K*J^2)+(33/32:ℝ)*log P+(17/32:ℝ)*log E+3*H N≤log E := by
    rw [log_mul (mul_pos (by norm_num) Kp).ne' (pow_pos Jp 2).ne',log_pow,Nat.cast_ofNat]
    have jlog : log J≤workScale N/10000 := info.2.1
    linarith only [d.rootUpper,d.numeratorLower,wH,wBig,Wp,jlog]
  have power : 256*K*J^2*P^(33/32:ℝ)*E^(17/32:ℝ)*exp (3*H N)≤E := by
    have j := exp_le_exp.mpr l
    rw [exp_add,exp_add,exp_add,exp_log (mul_pos (mul_pos (by norm_num) Kp) (pow_pos Jp 2)),exp_log Xp] at j
    rw [Real.rpow_def_of_pos qp,Real.rpow_def_of_pos Xp]
    simpa only [mul_comm (log P),mul_comm (log E)] using j
  have cost : 32*(C*J^2)*P^(33/32:ℝ)*E^(17/32:ℝ)≤E*exp (-3*H N)/8 := by
    have aux := (le_div_iff₀ (exp_pos (3*H N))).mpr power
    have s := mul_le_mul_of_nonneg_right aux (by norm_num : (0:ℝ)≤(1/8:ℝ))
    have ident : (E/exp (3*H N))*(1/8:ℝ)=E*exp (-3*H N)/8 := by
      rw [show -3*H N=-(3*H N) by ring,exp_neg];ring
    rw [ident] at s
    have fp : 0≤32*J^2*P^(33/32:ℝ)*E^(17/32:ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg J)) (rpow_nonneg qp.le _)) (rpow_nonneg Xp.le _)
    have a := mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) fp
    calc
      _ = C*(32*J^2*P^(33/32:ℝ)*E^(17/32:ℝ)) := by ring
      _ ≤ K*(32*J^2*P^(33/32:ℝ)*E^(17/32:ℝ)) := a
      _ = (256*K*J^2*P^(33/32:ℝ)*E^(17/32:ℝ))*(1/8:ℝ) := by ring
      _ ≤ _ := s
  have before := allowanceBound (mul_nonneg C0 (sq_nonneg J)) d.heightLarge d.widthGuard hQ B1 (cost.trans a)
  have eq : childAllowance (C*J^2) q.val (Height N) (Width N) Q=
      childAllowance C q.val (Height N) (Width N) Q*J^2 := by
    unfold childAllowance OriginalSmoothRationalGrid.allowance
    ring
  rw [eq] at before
  change childAllowance C q.val (Height N) (Width N) Q*J^2≤m N q.val/4 at before
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos Jp 2))).mpr
  change childAllowance C q.val (Height N) (Width N) Q*(4*J^2)≤m N q.val
  linarith only [before,show childAllowance C q.val (Height N) (Width N) Q*(4*J^2)=
    4*(childAllowance C q.val (Height N) (Width N) Q*J^2) by ring]

theorem countLe {C : ℝ} {q y j M V Q r i k : ℕ} (s : ZMod q) :
    (cellCount q y j M V Q r i k s:ℝ)≤cellReference q y j M V Q i k+
      cellAllowance C q j M V Q i (cell (childDenominatorsAt q V) (bkey j V) k)+
      cellError C q y j M V Q r i k s := by
  unfold cellError OriginalSmoothRationalGrid.excess
  change _≤_+_+max (|(cellCount q y j M V Q r i k s:ℝ)-cellReference q y j M V Q i k|-
    cellAllowance C q j M V Q i (cell (childDenominatorsAt q V) (bkey j V) k)) 0
  generalize (cellCount q y j M V Q r i k s:ℝ)=n
  generalize cellReference q y j M V Q i k=c
  generalize cellAllowance C q j M V Q i (cell (childDenominatorsAt q V) (bkey j V) k)=a
  linarith only [le_abs_self (n-c),le_max_left (|n-c|-a) (0:ℝ)]

def actualCount (N q Q r i k : ℕ) (s : ZMod q) :=
  cellCount q (Cutoff N) (mesh N) (Height N) (Width N) Q r i k s
def actualError (C : ℝ) (N q Q r : ℕ) (s : ZMod q) : ℝ :=
  sumErrors C q (Cutoff N) (mesh N) (Height N) (Width N) Q r s
def gridBad (C : ℝ) (N q Q r : ℕ) (s : ZMod q) : Prop :=
  (m N q)^2/(mesh N:ℝ)^4<actualError C N q Q r s

theorem cellSqLeSum (C : ℝ) {q y j M V Q r i k : ℕ} (s : ZMod q) (hi : i∈range j) (hk : k∈range j) :
    (cellError C q y j M V Q r i k s)^2≤sumErrors C q y j M V Q r s := by
  let a := fun i k => (cellError C q y j M V Q r i k s)^2
  have first := single_le_sum (s:=range j) (f:=a i) (fun k _ => sq_nonneg (cellError C q y j M V Q r i k s)) hk
  have second := single_le_sum (s:=range j) (f:=fun i => ∑k∈range j,a i k)
    (fun i _ => sum_nonneg (fun k _ => sq_nonneg (cellError C q y j M V Q r i k s))) hi
  exact first.trans second

theorem sumErrorNonneg (C : ℝ) (q y j M V Q r : ℕ) (s : ZMod q) : 0≤sumErrors C q y j M V Q r s := by
  unfold sumErrors
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

set_option maxHeartbeats 900000 in
theorem originalGridLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ᶠ N : ℕ in atTop,∀q : Octave N,
      (by letI : Fact q.val.Prime := ⟨(octData q).1⟩
          exact markedMean q.val (Height N) (fun Q r s => if gridBad C N q.val Q r s then 1 else 0)≤
            exp (-workScale N/4000000)) ∧
      (∀Q∈fieldPrimes (Height N),∀r∈offsets (Height N),∀s : ZMod q.val,
        admissible q.val Q r s → ¬gridBad C N q.val Q r s →
        ∀i∈range (mesh N),∀k∈range (mesh N),
          (actualCount N q.val Q r i k s:ℝ)≤524290*m N q.val/(mesh N:ℝ)^2) ∧
      (by letI : Fact q.val.Prime := ⟨(octData q).1⟩
          exact markedMean q.val (Height N) (fun Q r s => ∑i∈range (mesh N),∑k∈range (mesh N),
              (actualCount N q.val Q r i k s:ℝ)^2)≤
            (2*(524289:ℝ)^2+2)*(m N q.val)^2/(mesh N:ℝ)^2) := by
  obtain ⟨C,C0,base⟩ := integratedCells grh
  refine ⟨C,C0,?_⟩
  filter_upwards [arithmetic,referenceFromRH rh,FifthChildRationalPopulation.primeMargins,capNumeratorCells rh,capDenominatorCells rh,
    allowanceAtMesh rh C0,explicitFailure rh,meshRanges,meshNegligible (by norm_num : (0:ℝ)<20000000),
    workTop.eventually_ge_atTop 1024] with N ar ref pm capA capB allowance fail meshInfo small big
  intro q
  letI : Fact q.val.Prime := ⟨(octData q).1⟩
  let j := mesh N
  let M := Height N
  let V := Width N
  let y := Cutoff N
  let W := workScale N
  let m₀ := m N q.val
  let D := paidError q.val y M V
  have d := ar q
  have jp : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have Mp : 0<M := (by decide : 0<32).trans_le d.heightLarge
  have mP : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have Vp : 0<V := (by decide : 0<32).trans_le d.widthLarge
  have jp' : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have mpos : 0<m₀ := (exp_pos _).trans_le (ref q).1
  have qp : 0<3*M/4 := (octData q).1.pos.trans_le d.modulusGuard
  have ml : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M from (by decide : 1<32).trans_le d.heightLarge))
  have env : 0<envSize M := (div_pos (pow_pos mP 2) (mul_pos (by norm_num) ml)).trans_le (envLower rh d.heightLarge pm.2.2)
  have energy := base q.val y j M V jp Mp Vp (d.cutoffGuard.le.trans d.modulusGuard)
    (d.widthGuard.le.trans d.modulusGuard) d.modulusGuard
  have actualMean : markedMean q.val M (actualError C N q.val)≤D := normalizedCells qp env energy
  have factor : D=Price N q.val*(m₀/4)^2 := by
    dsimp only [D,paidError,Price,failureBound]
    let d := ((3*M/4:ℕ):ℝ)*envSize M*(q.val:ℝ)
    let s := residualPrice q.val y M V
    change s/d=s/(d*(m₀/4)^2)*(m₀/4)^2
    rw [←div_div s d ((m₀/4)^2),div_mul_cancel₀ _ (show ((m₀/4)^2:ℝ)≠0 by positivity)]
  have price : D≤m₀^2*exp (-W/2000000) := by
    rw [factor]
    have a := mul_le_mul_of_nonneg_right (fail q) (sq_nonneg (m₀/4))
    have b : (m₀/4)^2≤m₀^2 := by nlinarith only [sq_nonneg m₀]
    exact a.trans ((mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq (by ring))
  have Wp : 0<W := by linarith only [big]
  have jPower : (j:ℝ)^4*exp (-W/2000000)≤exp (-W/4000000) := by
    have L : log ((j:ℝ)^4)≤W/5000000 := by
      rw [log_pow,Nat.cast_ofNat]
      change log (j:ℝ)≤W/20000000 at small
      linarith only [small]
    have top := exp_le_exp.mpr L
    rw [exp_log (pow_pos jp' 4)] at top
    apply (mul_le_mul_of_nonneg_right top (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith only [Wp]
  have jSq : exp (-W/2000000)≤1/(j:ℝ)^2 := by
    have L : log ((j:ℝ)^2)≤W/2000000 := by
      rw [log_pow,Nat.cast_ofNat]
      change log (j:ℝ)≤W/20000000 at small
      linarith only [small,Wp]
    have t := exp_le_exp.mpr L
    rw [exp_log (pow_pos jp' 2)] at t
    rw [show -W/2000000=-(W/2000000) by ring,exp_neg,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos jp' 2) t
  have cap (Q) (hQ : Q∈fieldPrimes M) (i k r : ℕ) (s : ZMod q.val) :
      (actualCount N q.val Q r i k s:ℝ)≤524289*m₀/(j:ℝ)^2+cellError C q.val y j M V Q r i k s := by
    have A := capReferenceCell (show 4≤M from (by decide : 4≤32).trans d.heightLarge) (octData q).1 jp hQ
      (capA q i) (capB q k)
    have B := (allowanceMono C0 (Q:=Q) (q:=q.val) (j:=j) (M:=M) (V:=V) (i:=i) (k:=k)).trans (allowance q Q hQ)
    have B' : m₀/(4*(j:ℝ)^2)≤m₀/(j:ℝ)^2 := div_le_div_of_nonneg_left mpos.le (pow_pos jp' 2) (by nlinarith only [sq_nonneg (j:ℝ)])
    have z := countLe (C:=C) (q:=q.val) (y:=y) (j:=j) (M:=M) (V:=V) (Q:=Q) (r:=r) (i:=i) (k:=k) s
    change (actualCount N q.val Q r i k s:ℝ)≤_ at z
    change cellReference q.val y j M V Q i k≤524288*m₀/(j:ℝ)^2 at A
    have t := add_le_add_left (add_le_add A (B.trans B')) (cellError C q.val y j M V Q r i k s)
    exact z.trans (t.trans_eq (by ring))
  have bad : markedMean q.val M (fun Q r s => if gridBad C N q.val Q r s then 1 else 0)≤exp (-W/4000000) := by
    let k : ℝ := (j:ℝ)^4/m₀^2
    have kp : 0≤k := by dsimp only [k];positivity
    have L := markedMono q.val M (fun Q r s => if gridBad C N q.val Q r s then 1 else 0)
      (fun Q r s => k*actualError C N q.val Q r s) (by
        intro Q _ r _ s _
        change (if gridBad C N q.val Q r s then (1:ℝ) else 0)≤k*actualError C N q.val Q r s
        split
        · rename_i g
          change m₀^2/(j:ℝ)^4<actualError C N q.val Q r s at g
          have p := (div_lt_iff₀ (pow_pos jp' 4)).mp g
          dsimp only [k]
          rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos mpos),one_mul]
          linarith only [p]
        · exact mul_nonneg kp (sumErrorNonneg C q.val y j M V Q r s))
    rw [markedScale] at L
    have cap := mul_le_mul_of_nonneg_left (actualMean.trans price) kp
    have eq : k*(m₀^2*exp (-W/2000000))=(j:ℝ)^4*exp (-W/2000000) := by
      dsimp only [k];field_simp [mpos.ne'] <;> ring
    exact L.trans (cap.trans (eq.le.trans jPower))
  refine ⟨bad,?_,?_⟩
  · intro Q hQ r _ s _ good i hi k hk
    have Sq : (cellError C q.val y j M V Q r i k s)^2≤actualError C N q.val Q r s := cellSqLeSum C s hi hk
    have good' : actualError C N q.val Q r s≤m₀^2/(j:ℝ)^4 := le_of_not_gt good
    have t := Sq.trans good'
    rw [show m₀^2/(j:ℝ)^4=(m₀/(j:ℝ)^2)^2 by ring] at t
    have top := (le_abs_self (cellError C q.val y j M V Q r i k s)).trans
      (abs_le_of_sq_le_sq t (div_nonneg mpos.le (sq_nonneg (j:ℝ))))
    have b := cap Q hQ i k r s
    linarith only [b,top,show 524289*m₀/(j:ℝ)^2+m₀/(j:ℝ)^2=524290*m₀/(j:ℝ)^2 by ring]
  · let F := fun Q r s => ∑i∈range j,∑k∈range j,(actualCount N q.val Q r i k s:ℝ)^2
    let K := 2*(524289:ℝ)^2*m₀^2/(j:ℝ)^2
    have p (Q r : ℕ) (hQ : Q∈fieldPrimes M) (s : ZMod q.val) : F Q r s≤K+2*actualError C N q.val Q r s := by
      let A := 524289*m₀/(j:ℝ)^2
      have b (i k : ℕ) : (actualCount N q.val Q r i k s:ℝ)^2≤2*A^2+2*(cellError C q.val y j M V Q r i k s)^2 := by
        have h := cap Q hQ i k r s
        have c := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ)≤(actualCount N q.val Q r i k s:ℝ)) h 2
        nlinarith only [c,sq_nonneg (A-cellError C q.val y j M V Q r i k s)]
      have sup := sum_le_sum (s:=range j) (fun i _ => sum_le_sum (s:=range j) (fun k _ => b i k))
      apply sup.trans_eq
      simp only [actualError,sumErrors,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
      dsimp only [A,K]
      field_simp [jp'.ne']
      ring
    have L := markedMono q.val M F (fun Q r s => K+2*actualError C N q.val Q r s) (fun Q hQ r _ s _ => p Q r hQ s)
    rw [markedAdd,markedScale] at L
    have cn := markedConst q.val M env (show 0≤K by positivity)
    have z := mul_le_mul_of_nonneg_left (actualMean.trans (price.trans (mul_le_mul_of_nonneg_left jSq (sq_nonneg m₀))))
      (by norm_num : (0:ℝ)≤2)
    change markedMean q.val M F≤_
    refine L.trans ((add_le_add cn z).trans_eq ?_)
    dsimp only [K];ring

theorem physicalBox {q y M V Q r : ℕ} [Fact q.Prime] (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
    raw q Q r 1 V s (childNumerators q y M V) (childDenominatorsAt q V)=childBox q y M V Q r s := by
  have le : raw q Q r 1 V s (childNumerators q y M V) (childDenominatorsAt q V)⊆childBox q y M V Q r s := by
    rintro ⟨a,b⟩ hv
    obtain ⟨_,lt,cp⟩ := childPrimitive s hQ hr hv
    obtain ⟨hb,hn,eq,root⟩ := mem_filter.mp hv
    obtain ⟨pos,lo,hi,sm,_⟩ := numeratorData hn
    have bd := (mem_filter.mp (mem_product.mp hb).2).1
    let n := PhysicalRationalHistogram.numerator Q r 1 (a,b)
    change Q*a+1*n=r*b at eq
    rw [one_mul] at eq
    have v : n=r*b-Q*a := by rw [←eq,Nat.add_sub_cancel_left]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (lt.trans_le (denominatorLe bd)),bd⟩,
      by change Q*a<r*b ∧ _; exact ⟨by omega,v ▸ lo,v ▸ hi,v ▸ sm,cp,root⟩⟩
  exact eq_of_subset_of_card_le le (childBoxCount hQ hr s hs).symm.le

def label (j M V Q r : ℕ) (v : ℕ×ℕ) : RootGridPairs.Cell :=
  (bkey j V v.2,vkey j M V (PhysicalRationalHistogram.numerator Q r 1 v))

theorem physicalCell {q y j M V Q r i k : ℕ} [Fact q.Prime] (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
    cellCount q y j M V Q r i k s=((childBox q y M V Q r s).filter (fun v => label j M V Q r v=(k,i))).card := by
  rw [←physicalBox hQ hr s hs,cellCount]
  congr 1
  ext v
  simp only [raw,cell,mem_filter,mem_product,label,Prod.mk.injEq]
  tauto

def pairPoint (v : ℕ×ℕ) : ActualThinPairs.Point := (v.1,v.2)

theorem boxGeometry {q y M V Q r : ℕ} [Fact q.Prime] (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : v∈childBox q y M V Q r s) :
    ActualThinPairs.Bounds r Q M V (pairPoint v) ∧
    ActualThinPairs.height r Q (pairPoint v)=(PhysicalRationalHistogram.numerator Q r 1 v:ℝ) := by
  rw [←physicalBox hQ hr s hs] at hv
  have ⟨_,ab,_,sl⟩ := rawPointRange s hQ hr _ _ (filter_subset _ _)
    (fun _ hn => ⟨(numeratorData hn).2.1,(numeratorData hn).2.2.1⟩) hv
  obtain ⟨mem,num,eq,_⟩ := mem_filter.mp hv
  have hb := (mem_filter.mp (mem_product.mp mem).2).1
  let z := PhysicalRationalHistogram.numerator Q r 1 v
  change Q*v.1+1*z=r*v.2 at eq
  rw [one_mul] at eq
  have er : (Q:ℝ)*v.1+(z:ℝ)=(r:ℝ)*v.2 := by exact_mod_cast eq
  have id : ActualThinPairs.height r Q (pairPoint v)=(z:ℝ) := by
    simp only [ActualThinPairs.height,pairPoint,Int.cast_natCast]
    linarith only [er]
  have low : (M:ℝ)*V≤16*(z:ℝ) := by exact_mod_cast (numeratorData num).2.1
  have high : 8*(z:ℝ)≤(M:ℝ)*V := by exact_mod_cast (numeratorData num).2.2.1
  obtain ⟨_,bl,bh⟩ := denominatorData hb
  have bL : (V:ℝ)≤2*(v.2:ℝ) := by exact_mod_cast (show V≤2*v.2 by omega)
  have bH : 4*(v.2:ℝ)≤3*V := by exact_mod_cast (show 4*v.2≤3*V by omega)
  have S : 12*(v.1:ℝ)≤11*(v.2:ℝ) := by exact_mod_cast sl
  have bP : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt ab)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,id⟩
  · change _≤(v.2:ℝ);linarith only [bL]
  · change (v.2:ℝ)≤_;linarith only [bH]
  · rw [id];linarith only [low]
  · rw [id];linarith only [high]
  · unfold ActualThinPairs.slope pairPoint
    simp only [Int.cast_natCast,abs_div,abs_of_nonneg (Nat.cast_nonneg v.1 : (0:ℝ)≤v.1),
      abs_of_nonneg (Nat.cast_nonneg v.2 : (0:ℝ)≤v.2)]
    exact (div_le_iff₀ bP).mpr (by linarith only [S])

theorem labelExact {j M V Q r : ℕ} (v : ℕ×ℕ)
    (height : ActualThinPairs.height r Q (pairPoint v)=(PhysicalRationalHistogram.numerator Q r 1 v:ℝ)) :
    ActualThinPairs.key j r Q M V (pairPoint v)=label j M V Q r v := by
  unfold ActualThinPairs.key ActualThinPairs.x ActualThinPairs.y label
  rw [height]
  simp only [pairPoint,Int.cast_natCast,←Nat.cast_mul,Nat.floor_div_eq_div,denominatorBin,numeratorBin,
    RationalGridEnergy.bin,bkey,vkey,one_mul]

def thin (q y n j M V Q r : ℕ) (s : ZMod q) (v : ℕ×ℕ) :=
  (childBox q y M V Q r s).filter (fun w => 16*(j:ℝ)<ActualThinPairs.angle n (pairPoint v) (pairPoint w))

theorem thinPhysical {q y n j M V Q r : ℕ} [Fact q.Prime] (jp : 0<j) (vp : 0<V)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
    (StrongConcentration.thinCount (childBox q y M V Q r s) (thin q y n j M V Q r s):ℝ)≤
      13*(j:ℝ)*∑i∈range j,∑k∈range j,(cellCount q y j M V Q r i k s:ℝ)^2 := by
  let P := childBox q y M V Q r s
  let key := label j M V Q r
  have mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have pos (v) (hv : v∈P) := ActualThinPairs.position jp (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr vp)
    (boxGeometry hQ hr s hs hv).1
  have keys (v) (hv : v∈P) := @labelExact j M V Q r v (boxGeometry hQ hr s hs hv).2
  have cover (v) (hv : v∈P) : key v∈RootGridPairs.grid j := by
    change label j M V Q r v∈RootGridPairs.grid j
    rw [←keys v hv];exact (pos v hv).1
  have edges (v) (hv : v∈P) (w) (hw : w∈P) (e : w∈thin q y n j M V Q r s v) :
      RootGridPairs.near j (key v) (key w) := by
    obtain ⟨a,ha,a1,a2⟩ := (pos v hv).2
    obtain ⟨b,hb,b1,b2⟩ := (pos w hw).2
    rw [keys v hv] at ha
    rw [keys w hw] at hb
    refine ⟨a,b,ha,hb,?_⟩
    rw [a1,a2,b1,b2]
    have dt := ActualThinPairs.determinantAtAngle jp (Nat.cast_pos.mpr vp)
      (boxGeometry hQ hr s hs hv).1 (boxGeometry hQ hr s hs hw).1 (mem_filter.mp e).2
    simp only [pairPoint,Int.cast_natCast] at dt
    simpa only [ActualThinPairs.x,ActualThinPairs.y,ActualThinPairs.height,pairPoint,Int.cast_natCast] using
      GridPointCounts.determinant v.1 v.2 w.1 w.2 r Q M V j (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr vp)
        (Nat.cast_pos.mpr jp) (Nat.cast_nonneg Q) (Nat.cast_le.mpr (fieldPrimeData hQ).2.2) dt
  have bound := GridPointCounts.thin P j jp key cover (thin q y n j M V Q r s) edges
  have exactCell (i k : ℕ) : GridPointCounts.population P key (k,i)=(cellCount q y j M V Q r i k s:ℝ) := by
    unfold GridPointCounts.population
    rw [physicalCell hQ hr s hs]
  simp only [RootGridPairs.grid,Finset.sum_product] at bound
  rw [Finset.sum_comm] at bound
  simpa only [exactCell,Nat.cast_mul,Nat.cast_ofNat] using bound

def actualThin (N q n Q r : ℕ) (s : ZMod q) : ℝ :=
  StrongConcentration.thinCount (childBox q (Cutoff N) (Height N) (Width N) Q r s)
    (thin q (Cutoff N) n (mesh N) (Height N) (Width N) Q r s)

set_option maxHeartbeats 900000 in
theorem actualThinOriginalLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ᶠ N : ℕ in atTop,∀q : Octave N,
      (by letI : Fact q.val.Prime := ⟨(octData q).1⟩
          exact markedMean q.val (Height N) (fun Q r s => if gridBad C N q.val Q r s then 1 else 0)≤
            exp (-workScale N/4000000)) ∧
      (∀n Q : ℕ,Q∈fieldPrimes (Height N) → ∀r∈offsets (Height N),∀s : ZMod q.val,
        admissible q.val Q r s → ¬gridBad C N q.val Q r s →
        actualThin N q.val n Q r s≤13*(524290:ℝ)^2*(m N q.val)^2/(mesh N:ℝ)) ∧
      (by letI : Fact q.val.Prime := ⟨(octData q).1⟩
          exact ∀n : ℕ,markedMean q.val (Height N) (actualThin N q.val n)≤
            13*(2*(524289:ℝ)^2+2)*(m N q.val)^2/(mesh N:ℝ)) := by
  obtain ⟨C,C0,g⟩ := originalGridLaw rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [g,arithmetic,meshRanges] with N law ar size
  intro q
  letI : Fact q.val.Prime := ⟨(octData q).1⟩
  let M := Height N
  let V := Width N
  let J := mesh N
  let ref := m N q.val
  have jp : 0<J := (by decide : 0<2).trans_le size.1
  have jpos : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have vp : 0<V := (by decide : 0<32).trans_le (ar q).widthLarge
  obtain ⟨bad,cap,moment⟩ := law q
  have thin (n Q r : ℕ) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q.val) (hs : admissible q.val Q r s) :
      actualThin N q.val n Q r s≤13*(J:ℝ)*∑i∈range J,∑k∈range J,(actualCount N q.val Q r i k s:ℝ)^2 :=
    thinPhysical (n:=n) jp vp hQ hr s hs
  refine ⟨bad,?_,?_⟩
  · intro n Q hQ r hr s hs good
    let K := 524290*ref/(J:ℝ)^2
    have l (i k : ℕ) (hi : i∈range J) (hk : k∈range J) :
        (actualCount N q.val Q r i k s:ℝ)^2≤K^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (cap Q hQ r hr s hs good i hi k hk) 2
    have h := sum_le_sum (s:=range J) (fun i hi => sum_le_sum (s:=range J) (fun k hk => l i k hi hk))
    have a := mul_le_mul_of_nonneg_left h (show 0≤13*(J:ℝ) by positivity)
    apply (thin n Q r hQ hr s hs).trans (a.trans_eq ?_)
    simp only [sum_const,card_range,nsmul_eq_mul,K]
    change _=13*(524290:ℝ)^2*ref^2/(J:ℝ)
    field_simp [jpos.ne']
  · intro n
    let F := fun Q r s => ∑i∈range J,∑k∈range J,(actualCount N q.val Q r i k s:ℝ)^2
    have a := markedMono q.val M (actualThin N q.val n) (fun Q r s => 13*(J:ℝ)*F Q r s)
      (fun Q hQ r hr s hs => thin n Q r hQ hr s hs)
    rw [markedScale] at a
    have b := mul_le_mul_of_nonneg_left moment (show 0≤13*(J:ℝ) by positivity)
    apply a.trans (b.trans_eq ?_)
    change 13*(J:ℝ)*((2*(524289:ℝ)^2+2)*ref^2/(J:ℝ)^2)=13*(2*(524289:ℝ)^2+2)*ref^2/(J:ℝ)
    field_simp [jpos.ne']

end FifthChildRationalGrid
#print axioms FifthChildRationalGrid.integratedCells
#print axioms FifthChildRationalGrid.originalGridLaw
#print axioms FifthChildRationalGrid.actualThinOriginalLaw
