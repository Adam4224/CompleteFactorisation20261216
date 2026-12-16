module

public import FifthIncoming
public import PhysicalSmoothShift

@[expose] public section

/-! Astra 6.2. The unrooted rational population for one specified fifth-source prime. -/
noncomputable section
namespace FifthOwnRationalPopulation
open Finset Real Filter FifthIncoming RationalGridEnergy RationalSampling RationalPointInverse
open PhysicalRationalHistogram OriginalRational
open scoped Classical BigOperators Topology

def tops (M V p : ℕ) := M*V/(8*p)
def nums (y M V p : ℕ) := tagNumerators 1 y M V p
def dens (V : ℕ) := childDenominators V
def points (y M V p Q r : ℕ) := raw 1 Q r p V 0 (nums y M V p) (dens V)

theorem pointTag {q Q r p cap : ℕ} (pp : 0<p) (s : ZMod q) (A B : Finset ℕ) :
    raw q Q r p cap s A B = raw q Q r 1 cap s (A.image (p * ·)) B := by
  ext x
  simp only [raw,mem_filter]
  let n := r*x.2-Q*x.1
  change (_ ∧ n/p∈A ∧ Q*x.1+p*(n/p)=r*x.2 ∧ _) ↔
    (_ ∧ n/1∈A.image (p*·) ∧ Q*x.1+1*(n/1)=r*x.2 ∧ _)
  rw [Nat.div_one,one_mul]
  constructor
  · rintro ⟨h,m,eq,c⟩
    have ne : n=p*(n/p) := by
      conv_lhs => dsimp only [n]; rw [←eq,Nat.add_sub_cancel_left]
    exact ⟨h,mem_image.mpr ⟨n/p,m,ne.symm⟩,by rw [ne];exact eq,c⟩
  · rintro ⟨h,m,eq,c⟩
    obtain ⟨t,ht,eqt⟩ := mem_image.mp m
    have key : n/p=t := by rw [←eqt,Nat.mul_div_cancel_left _ pp]
    exact ⟨h,key.symm ▸ ht,by rw [key,eqt];exact eq,c⟩

theorem physical {y M V p Q r : ℕ} (pp : 0<p) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) {v : ℕ×ℕ} (hv : v∈points y M V p Q r) :
    0<v.1 ∧ v.1<v.2 ∧ v.1.Coprime v.2 ∧ 12*v.1≤11*v.2 ∧
    v.2∈dens V ∧ ∃k∈nums y M V p, Q*v.1+p*k=r*v.2 := by
  obtain ⟨hb,hk,eq,_⟩ := mem_filter.mp hv
  have mem : v∈raw 1 Q r 1 V (0:ZMod 1) ((nums y M V p).image (p*·)) (dens V) := by
    rw [←pointTag pp]; exact hv
  have height (k : ℕ) (hk : k∈(nums y M V p).image (p*·)) : M*V≤16*k ∧ 8*k≤M*V := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
    exact ⟨(tagData pp ht).2.1,(tagData pp ht).2.2.1⟩
  obtain ⟨a,b,c,d⟩ := rawPointRange (0:ZMod 1) hQ hr _ _ (subset_refl _) height mem
  exact ⟨a,b,c,d,(mem_product.mp hb).2,_,hk,eq⟩

theorem physical_iff {y M V p Q r a b : ℕ} (pp : 0<p) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) : (a,b)∈points y M V p Q r ↔
      0<a ∧ a<b ∧ a.Coprime b ∧ b∈dens V ∧
      ∃k : ℕ,0<k ∧ SmoothIntervals.smooth y k ∧ M*V≤16*(p*k) ∧ 8*(p*k)≤M*V ∧ Q*a+p*k=r*b := by
  constructor
  · intro hv
    obtain ⟨ap,ab,cp,_,hb,k,hk,eq⟩ := physical pp hQ hr hv
    obtain ⟨kp,lo,hi,sm,_⟩ := tagData pp hk
    exact ⟨ap,ab,cp,hb,k,kp,sm,lo,hi,eq⟩
  · rintro ⟨_,ab,_,hb,k,kp,sm,lo,hi,eq⟩
    have rpos : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
    have dif : r*b-Q*a=p*k := by rw [←eq,Nat.add_sub_cancel_left]
    have q : numerator Q r p (a,b)=k := by change (r*b-Q*a)/p=k; rw [dif,Nat.mul_div_cancel_left _ pp]
    have mv : 0<M*V := (Nat.mul_pos (by decide : 0<8) (Nat.mul_pos pp kp)).trans_le hi
    have low : (M*V-1)/(16*p)<k := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<16) pp)).mpr (by
      have t : 16*(p*k)=k*(16*p) := by ring
      exact (Nat.sub_lt mv (by decide : 0<1)).trans_le (lo.trans_eq t))
    have high : k≤M*V/(8*p) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) pp)).mpr (by
      convert hi using 1;ring)
    have h : k∈nums y M V p := mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,high⟩,sm,by simp⟩
    have acap : a≤r*V := ab.le.trans ((denominatorLe hb).trans (Nat.le_mul_of_pos_left _ rpos))
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega),hb⟩,q.symm ▸ h,
      by change Q*a+p*numerator Q r p (a,b)=r*b;rw [q,eq],Subsingleton.elim _ _⟩

def baseline (Q : ℕ) (A B : Finset ℕ) : ℝ := (A.card:ℝ)*B.card/(Q.totient:ℝ)

theorem marginalOne (Q : ℕ) [NeZero Q] (A B : Finset ℕ)
    (u : (ZMod Q)ˣ × (ZMod 1)ˣ) : marginal Q 1 A B u=baseline Q A B := by
  have eq (a : ℕ×ℕ) : (ratio Q 1 a).2=u.2 := Units.ext (Subsingleton.elim _ _)
  simp only [marginal,RationalProjection.hist,eq,if_true,sum_const,card_product,nsmul_eq_mul,
    mul_one,Nat.cast_mul,ZMod.card_units_eq_totient,baseline]

def invP (p Q : ℕ) : (ZMod Q)ˣ := (OriginalRational.unit Q p)⁻¹
def atOffset (p Q r : ℕ) : (ZMod Q)ˣ × (ZMod 1)ˣ := (OriginalRational.unit Q r * invP p Q,1)

theorem codeOffset {p Q r : ℕ} (rc : r.Coprime Q) :
    code Q 1 (invP p Q) 1 (r,0)=embed Q 1 (atOffset p Q r) := by
  apply Prod.ext
  · change (r:ZMod Q)*(invP p Q:ZMod Q)=((OriginalRational.unit Q r*invP p Q : (ZMod Q)ˣ):ZMod Q)
    rw [Units.val_mul,unitVal rc]
  · exact Subsingleton.elim _ _

theorem inverseCast {p Q : ℕ} (pc : p.Coprime Q) : (invP p Q:ZMod Q)*p=1 := by
  rw [←unitVal pc]
  exact Units.inv_mul (OriginalRational.unit Q p)

theorem phaseDefault (Q : ℕ) : ((1:(ZMod 1)ˣ):ZMod 1)=Q := Subsingleton.elim _ _

theorem countProduct {y M V p v b : ℕ} (hv : v∈nums y M V p) (hb : b∈dens V) :
    v*b≤tops M V p*V := by
  have top := (mem_Ioc.mp (mem_filter.mp hv).1).2
  exact Nat.mul_le_mul top (denominatorLe hb)

theorem stripFit {y M V p v b r : ℕ} (pp : 0<p) (hv : v∈nums y M V p)
    (hb : b∈dens V) (hr : r∈offsets M) : p*v≤r*b := by
  have rL := (mem_Ioc.mp hr).1
  have bL := (denominatorData hb).2.1
  have a : M≤2*r := by omega
  have c : V≤2*b := by omega
  have m := Nat.mul_le_mul a c
  have h := (tagData pp hv).2.2.1
  nlinarith only [m,h]

theorem numeratorUnit {y M V p v Q : ℕ} (pp : 0<p) (hv : v∈nums y M V p)
    (hQ : Q∈fieldPrimes M) (short : y≤3*M/4) : v.Coprime Q := by
  have ⟨Qp,lo,_⟩ := fieldPrimeData hQ
  apply Nat.Coprime.symm
  apply Qp.coprime_iff_not_dvd.mpr
  intro dv
  have s := Nat.mem_smoothNumbers'.mp (tagData pp hv).2.2.2.1 Q Qp dv
  omega

theorem offsetUnit {M Q r : ℕ} (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) : r.Coprime Q := by
  apply Nat.Coprime.symm
  apply (fieldPrimeData hQ).1.coprime_iff_not_dvd.mpr
  exact fun d => (not_le.mpr (offsetLt hQ hr)) (Nat.le_of_dvd ((Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1) d)

def budget (y M V p : ℕ) : ℝ :=
  let T := tops M V p*V
  ((M:ℝ)^2+4*Real.pi*(T+1))*(T.size*(nums y M V p).card*(dens V).card)

def countError (p V Q r : ℕ) (A B : Finset ℕ) : ℝ :=
  ((raw 1 Q r p V 0 A B).card:ℝ)-baseline Q A B

theorem errorEnergy {I J : Type*} [DecidableEq I] [DecidableEq J] {y M V p : ℕ}
    (mp : 0<M) (pp : p.Prime) (short : max (max p y) V≤3*M/4)
    (vBins : Finset I) (bBins : Finset J) (vk : ℕ→I) (bk : ℕ→J)
    (hasV : ∀v∈nums y M V p,vk v∈vBins) (hasB : ∀b∈dens V,bk b∈bBins) :
    ((3*M/4:ℕ):ℝ)*(∑i∈vBins,∑j∈bBins,∑Q∈fieldPrimes M,∑r∈offsets M,
      (countError p V Q r (cell (nums y M V p) vk i) (cell (dens V) bk j))^2)≤budget y M V p := by
  have band := fun Q (hQ : Q∈fieldPrimes M) => fieldPrimeData hQ
  have part : p≤3*M/4 := (le_max_left _ _).trans ((le_max_left _ _).trans short)
  have pc Q hQ := primeCoprime pp (band Q hQ).1 (part.trans_lt (band Q hQ).2.1)
  have vunit (Q) (hQ : Q∈fieldPrimes M) (v) (hv : v∈nums y M V p) : v.Coprime Q ∧ v.Coprime 1 :=
    ⟨numeratorUnit pp.pos hv hQ ((le_max_right p y).trans ((le_max_left _ _).trans short)),by simp⟩
  have bunit (Q) (hQ : Q∈fieldPrimes M) (b) (hb : b∈dens V) : b.Coprime Q ∧ b.Coprime 1 :=
    ⟨primeCoprime (denominatorData hb).1 (band Q hQ).1
      ((denominatorLe hb).trans_lt (((le_max_right _ _).trans short).trans_lt (band Q hQ).2.1)),by simp⟩
  have all := sampled 1 M (3*M/4) (tops M V p*V) mp (fieldPrimes M) (offsets M)
    (nums y M V p) (dens V) vBins bBins vk bk hasV hasB (fun Q hQ => (band Q hQ).1)
    (fun Q hQ => ⟨(band Q hQ).2.1.le,(band Q hQ).2.2⟩) (fun _ hQ _ hr => offsetLt hQ hr)
    (fun _ hv _ hb => countProduct hv hb) (fun _ hv => (tagData pp.pos hv).1)
    (fun _ hb => (denominatorData hb).1) vunit bunit (invP p) (fun _ => 1) (fun _ => 1)
    (fun Q _ => phaseDefault Q)
  change _≤budget y M V p at all
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) all
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro Q hQ
  letI : NeZero Q := ⟨(band Q hQ).1.ne_zero⟩
  let A := cell (nums y M V p) vk i
  let B := cell (dens V) bk j
  change (∑r∈offsets M,(countError p V Q r A B)^2)≤sampleSum 1 Q A B (offsets M) (invP p Q) 1
  rw [sampleSum,dif_neg (band Q hQ).1.ne_zero,Finset.sum_product]
  apply sum_le_sum; intro r hr
  calc
    (countError p V Q r A B)^2 = sampleCost Q 1 A B (invP p Q) 1 (r,0) := by
      unfold countError
      rw [←marginalOne Q A B (atOffset p Q r)]
      exact RationalPopulationResidual.signedCount 1 Q r p V 0 A B (invP p Q) 1 (atOffset p Q r)
        pp.pos (by simp) (fun _ hb => denominatorLe (mem_filter.mp hb).1)
        (fun _ hv _ hb => stripFit pp.pos (mem_filter.mp hv).1 (mem_filter.mp hb).1 hr)
        (inverseCast (pc Q hQ)) (Subsingleton.elim _ _)
        (fun _ hv => vunit Q hQ _ (mem_filter.mp hv).1)
        (fun _ hb => bunit Q hQ _ (mem_filter.mp hb).1) (codeOffset (offsetUnit hQ hr))
    _ ≤ ∑s : ZMod 1,sampleCost Q 1 A B (invP p Q) 1 (r,s) := by
      rw [show (univ : Finset (ZMod 1))={0} by
        ext s; exact iff_of_true (mem_univ _) (mem_singleton.mpr (Subsingleton.elim _ _))]
      simp

def numeratorBin (j M V p v : ℕ) := bin j (p*v) (M*V)
def denominatorBin (j V b : ℕ) := bin j b V

theorem numeratorBins {j y M V p : ℕ} (jp : 0<j) (pp : 0<p) :
    ∀v∈nums y M V p,numeratorBin j M V p v∈range j := by
  intro v hv
  have h := tagData pp hv
  exact inBin jp (by nlinarith only [h.2.2.1,Nat.mul_pos pp h.1])

theorem denominatorBins {j V : ℕ} (jp : 0<j) : ∀b∈dens V,denominatorBin j V b∈range j := by
  intro b hb
  have h := (denominatorData hb).2.2
  have bp : 0<b := (denominatorData hb).1.pos
  apply inBin jp
  omega

def cellPoints (j y M V p Q r i k : ℕ) :=
  (points y M V p Q r).filter (fun x =>
    numeratorBin j M V p (numerator Q r p x)=i ∧ denominatorBin j V x.2=k)

theorem cellExact (j y M V p Q r i k : ℕ) :
    cellPoints j y M V p Q r i k=
      raw 1 Q r p V 0 (cell (nums y M V p) (numeratorBin j M V p) i)
        (cell (dens V) (denominatorBin j V) k) := by
  ext x
  simp only [cellPoints,points,raw,mem_filter,mem_product,cell]
  tauto

theorem wholeEnergy {y M V p : ℕ} (mp : 0<M) (pp : p.Prime) (short : max (max p y) V≤3*M/4) :
    ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑r∈offsets M,
      (countError p V Q r (nums y M V p) (dens V))^2)≤budget y M V p := by
  simpa [cell] using errorEnergy mp pp short ({0}:Finset ℕ) ({0}:Finset ℕ)
    (fun _ => 0) (fun _ => 0) (by simp) (by simp)

theorem gridEnergy {j y M V p : ℕ} (jp : 0<j) (mp : 0<M) (pp : p.Prime)
    (short : max (max p y) V≤3*M/4) :
    ((3*M/4:ℕ):ℝ)*(∑i∈range j,∑k∈range j,∑Q∈fieldPrimes M,∑r∈offsets M,
      (((cellPoints j y M V p Q r i k).card:ℝ)-baseline Q
        (cell (nums y M V p) (numeratorBin j M V p) i)
        (cell (dens V) (denominatorBin j V) k))^2)≤budget y M V p := by
  simpa only [cellExact,countError] using errorEnergy mp pp short (range j) (range j) _ _
    (numeratorBins jp pp.pos) (denominatorBins jp)

def reference (y M V p : ℕ) : ℝ := (nums y M V p).card*(dens V).card/(M:ℝ)
def paidError (y M V p : ℕ) : ℝ := budget y M V p/(((3*M/4:ℕ):ℝ)*envSize M)
def wholeError (y M V p Q r : ℕ) : ℝ := countError p V Q r (nums y M V p) (dens V)
def cellReference (j y M V p Q i k : ℕ) : ℝ := baseline Q
  (cell (nums y M V p) (numeratorBin j M V p) i) (cell (dens V) (denominatorBin j V) k)
def gridError (j y M V p Q r : ℕ) : ℝ :=
  ∑i∈range j,∑k∈range j,((cellPoints j y M V p Q r i k).card-cellReference j y M V p Q i k)^2
def bad (j y M V p Q r : ℕ) : Prop :=
  (reference y M V p)^2/4<(wholeError y M V p Q r)^2 ∨
    (reference y M V p)^2/(j:ℝ)^4<gridError j y M V p Q r

theorem meanConst (M : ℕ) (hm : 0<envSize M) (a : ℝ) : originalMean M (fun _ _ => a)=a := by
  unfold originalMean envSize at *
  simp only [sum_const,nsmul_eq_mul]
  apply (div_eq_iff hm.ne').mpr
  ring

theorem meanAdd (M : ℕ) (f g : ℕ→ℕ→ℝ) :
    originalMean M (fun Q r => f Q r+g Q r)=originalMean M f+originalMean M g := by
  simp only [originalMean,sum_add_distrib,add_div]

theorem normalized {j y M V p : ℕ} (jp : 0<j) (M4 : 4≤M) (pp : p.Prime)
    (short : max (max p y) V≤3*M/4) (env : 0<envSize M) :
    originalMean M (fun Q r => (wholeError y M V p Q r)^2)≤paidError y M V p ∧
    originalMean M (gridError j y M V p)≤paidError y M V p := by
  have l : (0:ℝ)<((3*M/4:ℕ):ℝ) := by exact_mod_cast (show 0<3*M/4 by omega)
  have result (f : ℕ→ℕ→ℝ)
      (h : ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑r∈offsets M,f Q r)≤budget y M V p) :
      originalMean M f≤paidError y M V p := by
    rw [originalMean,paidError,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h env.le]
  refine ⟨result _ (wholeEnergy (by omega) pp short),result _ ?_⟩
  have eq : (∑Q∈fieldPrimes M,∑r∈offsets M,gridError j y M V p Q r)=
      ∑i∈range j,∑k∈range j,∑Q∈fieldPrimes M,∑r∈offsets M,
      ((cellPoints j y M V p Q r i k).card-cellReference j y M V p Q i k)^2 := by
    simp only [gridError]
    simp_rw [sum_comm (s := offsets M) (t := range j)]
    rw [sum_comm (s := fieldPrimes M) (t := range j)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := fieldPrimes M) (t := range j)]
  rw [eq]
  exact gridEnergy jp (by omega) pp short

theorem principalBounds {M Q : ℕ} (M4 : 4≤M) (hQ : Q∈fieldPrimes M) (A B : Finset ℕ) :
    (A.card:ℝ)*B.card/M≤baseline Q A B ∧ baseline Q A B≤2*((A.card:ℝ)*B.card/M) := by
  have h := fieldPrimeData hQ
  have cmp : M≤2*(Q-1) := by omega
  have qp : (0:ℝ)<(Q-1:ℕ) := by exact_mod_cast (show 0<Q-1 by have := h.1.two_le; omega)
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  rw [baseline,Nat.totient_prime h.1]
  refine ⟨div_le_div_of_nonneg_left (by positivity) qp (by exact_mod_cast (Nat.sub_le Q 1).trans h.2.2),?_⟩
  rw [←mul_div_assoc,div_le_div_iff₀ qp mp]
  have pay := mul_le_mul_of_nonneg_left (by exact_mod_cast cmp : (M:ℝ)≤2*((Q-1:ℕ):ℝ))
    (show 0≤(A.card:ℝ)*B.card by positivity)
  convert pay using 1; ring

theorem acceptedBounds {j y M V p Q r : ℕ} (M4 : 4≤M) (jp : 0<j) (hQ : Q∈fieldPrimes M)
    (good : ¬bad j y M V p Q r) :
    reference y M V p/2≤(points y M V p Q r).card ∧
    (points y M V p Q r).card≤(5/2:ℝ)*reference y M V p ∧
    ∀i∈range j,∀k∈range j,
      |(cellPoints j y M V p Q r i k).card-cellReference j y M V p Q i k|≤reference y M V p/(j:ℝ)^2 := by
  have m0 : 0≤reference y M V p := by unfold reference; positivity
  have w := le_of_not_gt (fun h => good (Or.inl h))
  have g := le_of_not_gt (fun h => good (Or.inr h))
  have a : |wholeError y M V p Q r|≤reference y M V p/2 := by
    have e : (wholeError y M V p Q r)^2≤(reference y M V p/2)^2 := by linarith only [w]
    exact abs_le_of_sq_le_sq e (by positivity)
  have b := principalBounds M4 hQ (nums y M V p) (dens V)
  change reference y M V p≤_ ∧ _≤2*reference y M V p at b
  obtain ⟨l,u⟩ := abs_le.mp a
  change -(reference y M V p/2)≤(points y M V p Q r).card-baseline Q (nums y M V p) (dens V) at l
  change (points y M V p Q r).card-baseline Q (nums y M V p) (dens V)≤reference y M V p/2 at u
  refine ⟨by linarith only [l,b.1],by linarith only [u,b.2],?_⟩
  intro i hi k hk
  have gg : ((cellPoints j y M V p Q r i k).card-cellReference j y M V p Q i k)^2≤gridError j y M V p Q r :=
    (single_le_sum (fun k _ => sq_nonneg ((cellPoints j y M V p Q r i k).card-cellReference j y M V p Q i k)) hk).trans
    (single_le_sum (fun i _ => sum_nonneg (fun k _ => sq_nonneg ((cellPoints j y M V p Q r i k).card-
      cellReference j y M V p Q i k))) hi)
  have ge := gg.trans g
  rw [show (reference y M V p)^2/(j:ℝ)^4=(reference y M V p/(j:ℝ)^2)^2 by ring] at ge
  exact abs_le_of_sq_le_sq ge (by positivity)

def badChance (j y M V p : ℕ) : ℝ := originalMean M (fun Q r => if bad j y M V p Q r then 1 else 0)

theorem badChanceBound {j y M V p : ℕ} (jp : 0<j) (M4 : 4≤M) (pp : p.Prime)
    (short : max (max p y) V≤3*M/4) (env : 0<envSize M) (mPos : 0<reference y M V p) :
    badChance j y M V p≤(4+(j:ℝ)^4)*paidError y M V p/(reference y M V p)^2 := by
  let m := reference y M V p
  have z : 0<m^2 := by positivity
  have norm := normalized jp M4 pp short env
  have cap (Q r : ℕ) : (if bad j y M V p Q r then 1 else (0:ℝ))≤
      (4/m^2)*(wholeError y M V p Q r)^2+((j:ℝ)^4/m^2)*gridError j y M V p Q r := by
    have g0 : 0≤gridError j y M V p Q r := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    split
    · rename_i bh
      rcases bh with wh|gg
      · have t : (1:ℝ)≤(4/m^2)*(wholeError y M V p Q r)^2 := by
          rw [div_mul_eq_mul_div,le_div_iff₀ z,one_mul]
          linarith only [wh]
        exact t.trans (le_add_of_nonneg_right (by positivity))
      · have t : (1:ℝ)≤((j:ℝ)^4/m^2)*gridError j y M V p Q r := by
          rw [div_mul_eq_mul_div,le_div_iff₀ z,one_mul]
          have power : 0<(j:ℝ)^4 := pow_pos (Nat.cast_pos.mpr jp) _
          have hu := (div_lt_iff₀ power).mp gg
          linarith only [hu]
        exact t.trans (le_add_of_nonneg_left (by positivity))
    · positivity
  have bound := originalMono M _ _ (fun Q _ r _ => cap Q r)
  change badChance j y M V p≤_ at bound
  rw [meanAdd,originalScale,originalScale] at bound
  refine bound.trans ((add_le_add (mul_le_mul_of_nonneg_left norm.1 (by positivity : 0≤4/m^2))
    (mul_le_mul_of_nonneg_left norm.2 (by positivity : 0≤(j:ℝ)^4/m^2))).trans_eq ?_)
  ring

theorem wholeMoments {j y M V p : ℕ} (jp : 0<j) (M4 : 4≤M) (pp : p.Prime)
    (short : max (max p y) V≤3*M/4) (env : 0<envSize M) (mPos : 0<reference y M V p) :
    originalMean M (fun Q r => ((points y M V p Q r).card:ℝ)^2)≤
      8*(reference y M V p)^2+2*paidError y M V p ∧
    originalMean M (fun Q r => if bad j y M V p Q r then ((points y M V p Q r).card:ℝ)^2 else 0)≤
      (34+8*(j:ℝ)^4)*paidError y M V p := by
  let m := reference y M V p
  let f := fun Q r => 8*m^2+2*(wholeError y M V p Q r)^2
  have pt (Q r : ℕ) (hQ : Q∈fieldPrimes M) : ((points y M V p Q r).card:ℝ)^2≤f Q r := by
    let b := baseline Q (nums y M V p) (dens V)
    have b0 : 0≤b := by dsimp only [b,baseline]; positivity
    have bTop : b≤2*m := (principalBounds M4 hQ _ _).2
    have bPow := pow_le_pow_left₀ b0 bTop 2
    change ((points y M V p Q r).card:ℝ)^2≤8*m^2+2*((points y M V p Q r).card-b)^2
    nlinarith only [bPow,sq_nonneg ((points y M V p Q r).card-2*b)]
  have norm := (normalized jp M4 pp short env).1
  have w := originalMono M _ _ (fun Q hQ r _ => pt Q r hQ)
  dsimp only [f] at w
  rw [meanAdd,meanConst M env,originalScale] at w
  constructor
  · exact w.trans (by linarith only [norm])
  · have bound (Q r : ℕ) (hQ : Q∈fieldPrimes M) :
        (if bad j y M V p Q r then ((points y M V p Q r).card:ℝ)^2 else 0)≤
        (8*m^2)*(if bad j y M V p Q r then 1 else 0)+2*(wholeError y M V p Q r)^2 := by
      by_cases h : bad j y M V p Q r
      · simp only [if_pos h,mul_one]; exact pt Q r hQ
      · simp only [if_neg h,mul_zero,zero_add]; positivity
    have mom := originalMono M _ _ (fun Q hQ r _ => bound Q r hQ)
    rw [meanAdd,originalScale,originalScale] at mom
    have bp := badChanceBound jp M4 pp short env mPos
    change originalMean M _≤(8*m^2)*badChance j y M V p+2*originalMean M _ at mom
    apply mom.trans
    have bm := mul_le_mul_of_nonneg_left bp (by positivity : 0≤8*m^2)
    change _≤(8*m^2)*((4+(j:ℝ)^4)*paidError y M V p/m^2) at bm
    have m0 : m^2 ≠ 0 := pow_ne_zero _ mPos.ne'
    have scaled : (8*m^2)*((4+(j:ℝ)^4)*paidError y M V p/m^2)=8*(4+(j:ℝ)^4)*paidError y M V p := by
      calc
        _ = 8*(((4+(j:ℝ)^4)*paidError y M V p/m^2)*m^2) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ m0, mul_assoc]
    rw [scaled] at bm
    linarith only [bm,norm]

theorem gridMoment {j y M V p : ℕ} (jp : 0<j) (M4 : 4≤M) (pp : p.Prime)
    (short : max (max p y) V≤3*M/4) (env : 0<envSize M) {K : ℝ}
    (cellCap : ∀Q∈fieldPrimes M,∀i∈range j,∀k∈range j,
      cellReference j y M V p Q i k≤K*reference y M V p/(j:ℝ)^2) :
    originalMean M (fun Q r => ∑i∈range j,∑k∈range j,((cellPoints j y M V p Q r i k).card:ℝ)^2)≤
      2*K^2*(reference y M V p)^2/(j:ℝ)^2+2*paidError y M V p := by
  let m := reference y M V p
  have nz : (j:ℝ)≠0 := (Nat.cast_pos.mpr jp : (0:ℝ)<j).ne'
  have norm := (normalized jp M4 pp short env).2
  have b (Q r : ℕ) (hQ : Q∈fieldPrimes M) :
      (∑i∈range j,∑k∈range j,((cellPoints j y M V p Q r i k).card:ℝ)^2)≤
      2*K^2*m^2/(j:ℝ)^2+2*gridError j y M V p Q r := by
    have c (i k : ℕ) (hi : i∈range j) (hk : k∈range j) :
        ((cellPoints j y M V p Q r i k).card:ℝ)^2≤
        2*(K*m/(j:ℝ)^2)^2+2*((cellPoints j y M V p Q r i k).card-cellReference j y M V p Q i k)^2 := by
      have a := pow_le_pow_left₀ (by unfold cellReference baseline; positivity :
        0≤cellReference j y M V p Q i k) (cellCap Q hQ i hi k hk) 2
      nlinarith only [a,sq_nonneg ((cellPoints j y M V p Q r i k).card-2*cellReference j y M V p Q i k)]
    have res := sum_le_sum (s := range j) (fun i hi => sum_le_sum (s := range j) (fun k hk => c i k hi hk))
    apply res.trans_eq
    simp only [gridError,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
    field_simp [nz]
  have res := originalMono M _ _ (fun Q hQ r _ => b Q r hQ)
  rw [meanAdd,meanConst M env,originalScale] at res
  exact res.trans (by linarith only [norm])

section SmoothNumerator
open SmoothRatios

theorem intervalCard (y : ℕ) {a b : ℝ} (ab : a≤b) :
    (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (SmoothIntervals.smooth y)).card:ℝ)=Ψ y b-Ψ y a := by
  let A := Nat.smoothNumbersUpTo ⌊a⌋₊ (y+1)
  let B := Nat.smoothNumbersUpTo ⌊b⌋₊ (y+1)
  have h : A⊆B := by
    intro n hn
    obtain ⟨m,s⟩ := Nat.mem_smoothNumbersUpTo.mp hn
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨m.trans (Nat.floor_mono ab),s⟩
  have eq : (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (SmoothIntervals.smooth y)=B\A := by
    ext n
    rw [mem_filter,mem_Ioc,Finset.mem_sdiff,
      show n ∈ B ↔ n ≤ ⌊b⌋₊ ∧ n ∈ (y+1).smoothNumbers from Nat.mem_smoothNumbersUpTo,
      show n ∈ A ↔ n ≤ ⌊a⌋₊ ∧ n ∈ (y+1).smoothNumbers from Nat.mem_smoothNumbersUpTo]
    change (⌊a⌋₊ < n ∧ n ≤ ⌊b⌋₊) ∧ n ∈ (y+1).smoothNumbers ↔
      (n ≤ ⌊b⌋₊ ∧ n ∈ (y+1).smoothNumbers) ∧ ¬(n ≤ ⌊a⌋₊ ∧ n ∈ (y+1).smoothNumbers)
    by_cases sm : n∈(y+1).smoothNumbers
    · simp only [sm,and_true]; omega
    · simp [sm]
  rw [eq,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  rfl

theorem numeratorComparison {y M V p : ℕ} :
    Ψ y (tops M V p)-Ψ y ((tops M V p:ℝ)/2)≤(nums y M V p).card ∧
    (nums y M V p).card≤Ψ y (tops M V p) := by
  let X := tops M V p
  have X0 : (0:ℝ)≤X := by positivity
  have f : X/2≤⌊(X:ℝ)/2⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self X 2)
  have lo : (M*V-1)/(16*p)≤X/2 := by
    rw [show X/2=M*V/(16*p) by dsimp only [X,tops];rw [Nat.div_div_eq_div_mul];congr 1;ring]
    exact Nat.div_le_div_right (Nat.sub_le _ _)
  have sub : (Ioc ⌊(X:ℝ)/2⌋₊ ⌊(X:ℝ)⌋₊).filter (SmoothIntervals.smooth y)⊆nums y M V p := by
    intro n hn
    obtain ⟨⟨low,up⟩,sm⟩ := (mem_filter.mp hn).imp_left mem_Ioc.mp
    have up' : n≤X := by simpa using up
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(lo.trans f).trans_lt low,up'⟩,sm,by simp⟩
  have sub' : nums y M V p⊆Nat.smoothNumbersUpTo X (y+1) := by
    intro n hn
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn).1).2,(mem_filter.mp hn).2.1⟩
  refine ⟨?_,?_⟩
  · have c : (((Ioc ⌊(X:ℝ)/2⌋₊ ⌊(X:ℝ)⌋₊).filter (SmoothIntervals.smooth y)).card:ℝ)≤(nums y M V p).card :=
      Nat.cast_le.mpr (card_le_card sub)
    rw [intervalCard y (by linarith only [X0])] at c
    exact c
  · simpa [Ψ] using
      (Nat.cast_le.mpr (card_le_card sub') : (nums y M V p).card≤((Nat.smoothNumbersUpTo X (y+1)).card:ℝ))

theorem numeratorFromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀e M V p : ℕ,64≤e → u≤log (2^e:ℕ) → log (2^e:ℕ)≤u^4 →
      (tops M V p:ℝ)=exp (u*log (2^e:ℕ)) →
      Ψ (2^e) (tops M V p)/8≤(nums (2^e) M V p).card ∧
      (nums (2^e) M V p).card≤Ψ (2^e) (tops M V p) := by
  let K := TiltedCentralScale.errorConst+42
  filter_upwards [PhysicalSmoothShift.ratio rh,TiltedPhysicalBand.parameters,
      TiltedLimits.polylog (64*K) 12 (by norm_num : (0:ℝ)<1),eventually_ge_atTop (768:ℝ)] with u shifted par tiny large
  intro e M V p wide uy yu t
  let y : ℕ := 2^e
  let Y := log (y:ℝ)
  let β := saddle e (u*Y)
  have p0 : 0<u := by linarith only [large]
  have Y0 := p0.trans_le uy
  have sl := TiltedPhysicalPrefix.saddleAt e wide par.1 par.2.2 uy
  have rad : |log 2|≤Y*(TiltedPrimeBand.L u)^5/2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have z := log_nonneg (by norm_num : (1:ℝ)≤2)
    rw [abs_of_nonneg z]
    have po := one_le_pow₀ (n := 5) par.2.1
    have yL := mul_le_mul_of_nonneg_left po Y0.le
    linarith only [h,yL,uy,large]
  have E : 4*TiltedPrefix.tolerance u≤1/8 := by
    rw [Real.rpow_one] at tiny
    change 4*(K*(TiltedPrimeBand.L u)^12/u+9/u+3/u)≤1/8
    rw [←add_div,←add_div,←mul_div_assoc,div_le_iff₀ p0]
    have tiny' : K*(TiltedPrimeBand.L u)^12≤u/64 := (le_div_iff₀ (by norm_num)).mpr (by
      convert tiny using 1; ring)
    linarith only [tiny',large]
  have ratio := shifted e (log 2) wide uy yu rad
  have Xshift : exp (u*Y-log 2)=(tops M V p:ℝ)/2 := by
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2),t]
  change |Ψ y (exp (u*Y-log 2))/(Ψ y (exp (u*Y))*exp (-β*log 2))-1|≤_ at ratio
  rw [Xshift,←t] at ratio
  let P := Ψ y (tops M V p)
  have Pp : 0<P := SmoothRatios.positive (by rw [t];exact Real.one_le_exp (by positivity))
  have fac : exp (-β*log 2)≤3/4 := by
    have βHalf : (1/2:ℝ)≤β := by linarith only [sl.1]
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg βHalf)
      (log_nonneg (by norm_num : (1:ℝ)≤2)))
    apply h.trans
    rw [neg_mul,Real.exp_neg,mul_comm (1/2:ℝ),←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),←Real.sqrt_eq_rpow]
    have s : (4/3:ℝ)≤sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [←one_div,div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))]
    linarith only [s]
  have R := (abs_le.mp ratio).2.trans E
  have R' : Ψ y ((tops M V p:ℝ)/2)≤(9/8:ℝ)*(P*exp (-β*log 2)) := by
    apply (div_le_iff₀ (mul_pos Pp (exp_pos _))).mp
    linarith only [R]
  have cap := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fac Pp.le) (by norm_num : (0:ℝ)≤9/8)
  have w := @numeratorComparison y M V p
  change P-Ψ y ((tops M V p:ℝ)/2)≤(nums y M V p).card ∧ _≤P at w
  exact ⟨by linarith only [w.1,R',cap,Pp.le],w.2⟩

theorem commonBinSpread {D j v w : ℕ} (Dpos : 0<D) (eq : bin j v D=bin j w D) :
    j*v<j*w+D := by
  change j*v/D=j*w/D at eq
  have h : j*v<(j*w/D+1)*D :=
    (Nat.div_lt_iff_lt_mul Dpos).mp (by rw [eq];omega)
  rw [Nat.add_mul,one_mul] at h
  exact h.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

set_option maxHeartbeats 800000 in
theorem numeratorCellFit {j y M V p i : ℕ} (j2 : 2≤j) (pp : 0<p) (X1 : 1≤tops M V p)
    (nonempty : (cell (nums y M V p) (numeratorBin j M V p) i).Nonempty) :
    ∃a : ℝ,(tops M V p:ℝ)/4≤a ∧ a≤tops M V p ∧
      cell (nums y M V p) (numeratorBin j M V p) i⊆
        (Ioc ⌊a⌋₊ ⌊(1+128/(j:ℝ))*a⌋₊).filter (SmoothIntervals.smooth y) := by
  let X := tops M V p
  let A := cell (nums y M V p) (numeratorBin j M V p) i
  let w := A.min' nonempty
  let a := (w:ℝ)*(1-1/(j:ℝ))
  have hw := min'_mem A nonempty
  obtain ⟨wn,wb⟩ := mem_filter.mp hw
  have wf := tagData pp wn
  have wu : w≤X := (mem_Ioc.mp (mem_filter.mp wn).1).2
  have D0 : 0<M*V := by nlinarith only [Nat.mul_pos pp wf.1,wf.2.2.1]
  have J0 : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have P0 : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have Xp : 0<(X:ℝ) := by exact_mod_cast X1
  have wlow : X≤2*w := by
    have A₀ := Nat.div_mul_le_self (M*V) (8*p)
    change X*(8*p)≤M*V at A₀
    have A₁ := wf.2.1
    have t := A₀.trans A₁
    apply Nat.le_of_mul_le_mul_right (show X*(8*p)≤2*w*(8*p) by convert t using 1; ring) (by positivity)
  have wL : (X:ℝ)/2≤w := by
    have z : (X:ℝ)≤2*w := by exact_mod_cast wlow
    linarith only [z]
  have wU : (w:ℝ)≤X := Nat.cast_le.mpr wu
  have half : (1:ℝ)/j≤1/2 := by
    rw [div_le_div_iff₀ J0 (by norm_num)]
    simpa using (Nat.cast_le.mpr j2 : (2:ℝ)≤j)
  have aL : (X:ℝ)/4≤a := by
    dsimp only [a]
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤1-1/j by linarith only [half]) (by positivity : 0≤(w:ℝ))
    linarith only [h,wL]
  have aU : a≤X := (mul_le_of_le_one_right (by positivity : 0≤(w:ℝ))
    (sub_le_self (1:ℝ) (by positivity : (0:ℝ)≤1/j))).trans wU
  have aPos : 0<a := (div_pos Xp (by norm_num)).trans_le aL
  refine ⟨a,aL,aU,?_⟩
  intro v hv
  obtain ⟨vn,vb⟩ := mem_filter.mp hv
  have wv : (w:ℝ)≤v := Nat.cast_le.mpr (min'_le A v hv)
  have aw : a<w := by
    dsimp only [a]
    have w0 := (div_pos Xp (by norm_num : (0:ℝ)<2)).trans_le wL
    linarith only [mul_pos w0 (by positivity : (0:ℝ)<1/j)]
  have gap := commonBinSpread D0 (vb.trans wb.symm)
  have mv : (M:ℝ)*V<((X:ℝ)+1)*(8*p) := by
    have mm := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<8) pp)).mp (Nat.lt_succ_self X)
    exact_mod_cast mm
  have gg : (j:ℝ)*(p*v)<(j:ℝ)*(p*w)+(M:ℝ)*V := by exact_mod_cast gap
  have Xu : 1≤(X:ℝ) := by exact_mod_cast X1
  have qGap : (j:ℝ)*v<(j:ℝ)*w+16*X := by
    have b := mul_le_mul_of_nonneg_right (show (X:ℝ)+1≤2*X by linarith only [Xu]) (by positivity : (0:ℝ)≤8*p)
    apply (mul_lt_mul_iff_right₀ P0).mp
    nlinarith only [gg,mv,b]
  have top : (v:ℝ)≤(1+128/(j:ℝ))*a := by
    apply (mul_le_mul_iff_left₀ J0).mp
    rw [show (1+128/(j:ℝ))*a*j=a*j+128*a by field_simp [J0.ne'] <;> ring]
    have ar : a*(j:ℝ)=w*j-w := by
      dsimp only [a]
      field_simp [J0.ne'] <;> ring
    rw [ar]
    linarith only [qGap,aL,wU]
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt aPos.le).mpr (aw.trans_le wv),
    (Nat.le_floor_iff (by positivity)).mpr top⟩,(mem_filter.mp vn).2.1⟩

set_option maxHeartbeats 800000 in
theorem numeratorCellFromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e j M V p : ℕ),64≤e → 2≤j → 0<p → 1≤tops M V p →
      u≤log (2^e:ℕ) → log (2^e:ℕ)≤u^4 → (tops M V p:ℝ)=exp (u*log (2^e:ℕ)) →
      exp (-(TiltedLimits.eta u))≤128/(j:ℝ) → 128/(j:ℝ)≤1/u →
      ∀i : ℕ, ((cell (nums (2^e) M V p) (numeratorBin j M V p) i).card:ℝ)≤
        2048*(nums (2^e) M V p).card/(j:ℝ) := by
  filter_upwards [PhysicalSmoothWindow.fromRH rh,numeratorFromRH rh,TiltedPhysicalBand.parameters,
    TiltedLimits.polylog PhysicalSmoothWindow.constant 12 (by norm_num : (0:ℝ)<1)] with u window whole par prec
  intro e j M V p wide j2 pp xp uy yu eq ra rb i
  let y : ℕ := 2^e
  let X := tops M V p
  let A := cell (nums y M V p) (numeratorBin j M V p) i
  have Jp : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  by_cases empty : A.Nonempty
  · obtain ⟨a,low,high,cover⟩ := numeratorCellFit j2 pp xp empty
    let z := log ((X:ℝ)/a)
    have Xp : 0<(X:ℝ) := by exact_mod_cast xp
    have ap := (div_pos Xp (by norm_num : (0:ℝ)<4)).trans_le low
    have zp : 0≤z := log_nonneg ((le_div_iff₀ ap).mpr (by linarith only [high]))
    have zh : z≤log 4 := log_le_log (div_pos Xp ap) ((div_le_iff₀ ap).mpr (by linarith only [low]))
    have rpos : 0<(128:ℝ)/j := by positivity
    have zcap : |z|≤log (y:ℝ)*(TiltedPrimeBand.L u)^5 := by
      rw [abs_of_nonneg zp]
      have lh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 5) par.2.1) (by
        linarith only [uy,par.1] : 0≤log (y:ℝ))
      linarith only [h,lh,zh,uy,par.1]
    have sh : (X:ℝ)*exp (-z)=a := by
      rw [show z=log ((X:ℝ)/a) from rfl,exp_neg,exp_log (div_pos Xp ap)]
      field_simp [Xp.ne']
    have βp : 0≤saddle e (u*log (y:ℝ)) :=
      le_trans (by norm_num) (TiltedPhysicalPrefix.saddleAt e wide par.1 par.2.2 uy).1
    have h := window e (128/(j:ℝ)) z wide uy yu ra rb zcap
    rw [←eq,show (1+128/(j:ℝ))*(X:ℝ)*exp (-z)=(1+128/(j:ℝ))*a by rw [mul_assoc,sh],sh] at h
    have temp : PhysicalSmoothWindow.precision u≤1 := by
      unfold PhysicalSmoothWindow.precision
      rw [div_le_iff₀ (show 0<u by linarith only [par.1]),one_mul]
      simpa only [rpow_one] using prec
    have atMost := (abs_le.mp h.2).2.trans (mul_le_of_le_one_right h.1.le temp)
    have tilt : exp (-(saddle e (u*log (y:ℝ)))*z)≤1 := (exp_le_exp.mpr (by nlinarith only [mul_nonneg βp zp])).trans_eq exp_zero
    have e0 : 0≤(128/(j:ℝ))*Ψ y X := by unfold Ψ;positivity
    have top := mul_le_of_le_one_right e0 tilt
    have card := (Nat.cast_le.mpr (card_le_card cover) : (A.card:ℝ)≤_)
    rw [intervalCard y (by nlinarith only [mul_pos ap rpos])] at card
    have m := (whole e M V p wide uy yu eq).1
    have m' := mul_le_mul_of_nonneg_left (show Ψ y X≤8*(nums y M V p).card by linarith only [m]) rpos.le
    apply le_trans card
    linarith only [atMost,top,m',show 2*(128/(j:ℝ))*(8*(nums y M V p).card)=
      2048*(nums y M V p).card/(j:ℝ) by ring]
  · have z : A=∅ := not_nonempty_iff_eq_empty.mp empty
    change (A.card:ℝ)≤_
    rw [z,card_empty,Nat.cast_zero]
    positivity

end SmoothNumerator

section PrimeDenominators

def theta (S : Finset ℕ) : ℝ := ∑p∈S, log (p:ℝ)
def primes (a b : ℕ) := (Ioc a b).filter Nat.Prime
def primePrice (B : ℕ) : ℝ :=
  PrimeStripTransfer.W DiscStripSource.scale 0 B * sqrt B + sqrt B*(Nat.log 2 B:ℕ)*log (B:ℝ)

theorem thetaPrefix (rh : RiemannHypothesis) {n B : ℕ} (np : 0<n) (nb : n≤B) :
    |theta (primes 0 n)-n|≤primePrice B := by
  have h := PrimeStripTransfer.bandOfSource DiscStripSource.scaleNonneg
    (ArithmeticStripSource.principalStrip rh) (a:=1) (c:=B) (by decide : 0<1)
    (T:=0) (ξ:=0) (by simp) (mem_Icc.mpr ⟨np,nb⟩)
  have e := PrimePowerRemoval.error 0 np
  have eq : PrimePowerRemoval.partialSum (PrimePowerRemoval.ordinary 0) n= (theta (primes 0 n):ℂ) := by
    simp only [PrimePowerRemoval.partialSum,PrimePowerRemoval.ordinary,zero_mul,RoundedPrimePhases.wave,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,theta,Complex.ofReal_sum,primes,sum_filter]
    rw [show Icc 1 n=Ioc 0 n by ext k;simp;omega]
    apply sum_congr rfl
    intro p _
    split <;> simp
  have main : PrimeLogTransform.main 0 (n:ℝ)=(n:ℂ) := by
    simp [PrimeLogTransform.main,PrimeLogTransform.phase,PrimeLogTransform.slope,RoundedPrimePhases.wave]
  have rev : ‖PrimePowerRemoval.partialSum (PrimePowerRemoval.ordinary 0) n -
      PrimePowerRemoval.partialSum (PrimePowerRemoval.mangoldt 0) n‖≤
      sqrt (n:ℝ)*(Nat.log 2 n:ℕ)*log (n:ℝ) := by rw [norm_sub_rev]; exact e
  have res := (norm_sub_le_norm_sub_add_norm_sub (PrimePowerRemoval.partialSum (PrimePowerRemoval.ordinary 0) n)
    (PrimePowerRemoval.partialSum (PrimePowerRemoval.mangoldt 0) n) (PrimeLogTransform.main 0 (n:ℝ))).trans
    (add_le_add rev h)
  rw [eq,main,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at res
  have s := Real.sqrt_le_sqrt (Nat.cast_le.mpr nb : (n:ℝ)≤B)
  have ln := log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr nb)
  have nlog : (Nat.log 2 n:ℝ)≤(Nat.log 2 B:ℝ) := by exact_mod_cast Nat.log_mono_right nb
  have err := mul_le_mul (mul_le_mul s nlog (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) ln
    (log_natCast_nonneg n) (by positivity)
  have w := mul_le_mul_of_nonneg_left s (PrimeStripTransfer.Wnonneg DiscStripSource.scaleNonneg (show (0:ℝ)≤0 from le_rfl) B)
  exact res.trans ((add_le_add err w).trans_eq (by unfold primePrice;ring))

theorem thetaDifference {a b : ℕ} (ab : a≤b) :
    theta (primes 0 b)-theta (primes 0 a)=theta (primes a b) := by
  have dis : Disjoint (primes 0 a) (primes a b) := disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1)
  have un : primes 0 a∪primes a b=primes 0 b := by
    ext p
    simp only [primes,mem_union,mem_filter,mem_Ioc]
    by_cases h : p.Prime
    · simp only [h,and_true];omega
    · simp [h]
  conv_lhs => rw [←un]
  rw [theta,sum_union dis]
  unfold theta
  ring

theorem thetaBand (rh : RiemannHypothesis) {a b B : ℕ} (ap : 0<a) (ab : a≤b) (bB : b≤B) :
    |theta (primes a b)-((b:ℝ)-a)|≤2*primePrice B := by
  rw [←thetaDifference ab]
  have p1 := thetaPrefix rh ap (ab.trans bB)
  have p2 := thetaPrefix rh (ap.trans_le ab) bB
  have tri := abs_sub (theta (primes 0 b)-(b:ℝ)) (theta (primes 0 a)-(a:ℝ))
  rw [show theta (primes 0 b)-theta (primes 0 a)-((b:ℝ)-a)=
    (theta (primes 0 b)-(b:ℝ))-(theta (primes 0 a)-(a:ℝ)) by ring]
  linarith only [tri, p1,p2]

theorem thetaUpper {V : ℕ} (S : Finset ℕ) (h : ∀b∈S,0<b ∧ b≤V) :
    theta S≤(S.card:ℝ)*log (V:ℝ) := by
  unfold theta
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=S) (fun b hb =>
    log_le_log (Nat.cast_pos.mpr (h b hb).1) (Nat.cast_le.mpr (h b hb).2)))

theorem denominatorCount (rh : RiemannHypothesis) {V : ℕ} (V32 : 32≤V)
    (err : primePrice V≤(V:ℝ)/32) : (V:ℝ)/(8*log (V:ℝ))≤(dens V).card := by
  have Vl : 0<log (V:ℝ) := log_pos (by exact_mod_cast (show 1<V by omega))
  have band := thetaBand rh (a:=V/2) (b:=3*V/4) (B:=V) (by omega) (by omega) (by omega)
  change |theta (dens V)-(((3*V/4:ℕ):ℝ)-((V/2:ℕ):ℝ))|≤_ at band
  have ub := thetaUpper (dens V) (fun b hb => ⟨(denominatorData hb).1.pos,denominatorLe hb⟩)
  have range : (V:ℝ)/4-1≤((3*V/4:ℕ):ℝ)-((V/2:ℕ):ℝ) := by
    have l : (3:ℝ)*V≤4*((3*V/4:ℕ):ℝ)+4 := by exact_mod_cast (show 3*V≤4*(3*V/4)+4 by omega)
    have r : 2*((V/2:ℕ):ℝ)≤(V:ℝ) := by exact_mod_cast (show 2*(V/2)≤V by omega)
    linarith only [l,r]
  rw [div_le_iff₀ (mul_pos (by norm_num) Vl)]
  have V32r : (32:ℝ)≤V := by exact_mod_cast V32
  linarith only [(abs_le.mp band).1,ub,range,err,V32r]

theorem fieldCount (rh : RiemannHypothesis) {M : ℕ} (M32 : 32≤M)
    (err : primePrice M≤(M:ℝ)/32) : (M:ℝ)/(8*log (M:ℝ))≤(fieldPrimes M).card := by
  have Ml : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have band := thetaBand rh (a:=3*M/4) (b:=M) (B:=M) (by omega) (by omega) le_rfl
  change |theta (fieldPrimes M)-((M:ℝ)-((3*M/4:ℕ):ℝ))|≤_ at band
  have ub := thetaUpper (fieldPrimes M)
    (fun Q hQ => ⟨(fieldPrimeData hQ).1.pos,(fieldPrimeData hQ).2.2⟩)
  have range : 4*((3*M/4:ℕ):ℝ)≤3*(M:ℝ) := by exact_mod_cast (show 4*(3*M/4)≤3*M by omega)
  rw [div_le_iff₀ (mul_pos (by norm_num) Ml)]
  have M0 : (0:ℝ)≤M := by positivity
  linarith only [(abs_le.mp band).1,ub,range,err,M0]

theorem envLower (rh : RiemannHypothesis) {M : ℕ} (M32 : 32≤M) (err : primePrice M≤(M:ℝ)/32) :
    (M:ℝ)^2/(64*log (M:ℝ))≤envSize M := by
  have a : (M:ℝ)/8≤(offsets M).card := by
    rw [offsets,Nat.card_Ioc,Nat.cast_sub (by omega)]
    have h1 : 3*(M:ℝ)≤4*((3*M/4:ℕ):ℝ)+4 := by exact_mod_cast (show 3*M≤4*(3*M/4)+4 by omega)
    have h2 : 2*((M/2:ℕ):ℝ)≤(M:ℝ) := by exact_mod_cast (show 2*(M/2)≤M by omega)
    have h3 : (32:ℝ)≤M := by exact_mod_cast M32
    linarith only [h1,h2,h3]
  have m := mul_le_mul (fieldCount rh M32 err) a (by positivity : (0:ℝ)≤(M:ℝ)/8) (Nat.cast_nonneg _)
  unfold envSize
  convert m using 1; ring

set_option maxHeartbeats 800000 in
theorem denominatorCell (rh : RiemannHypothesis) {j V : ℕ} (jp : 0<j) (jV : j≤V) (V32 : 32≤V)
    (err : primePrice V≤(V:ℝ)/(32*j)) (k : ℕ) :
    ((cell (dens V) (denominatorBin j V) k).card:ℝ)≤64*(dens V).card/(j:ℝ) := by
  let B := cell (dens V) (denominatorBin j V) k
  have Jp : (0:ℝ)<j := Nat.cast_pos.mpr jp
  have Vp : (0:ℝ)<V := by exact_mod_cast (show 0<V by omega)
  have Vl : 0<log (V:ℝ) := log_pos (by exact_mod_cast (show 1<V by omega))
  have JV : (j:ℝ)≤V := Nat.cast_le.mpr jV
  have J1 : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
  have er := err.trans (div_le_div_of_nonneg_left Vp.le (by norm_num : (0:ℝ)<32)
    (by linarith only [J1] : (32:ℝ)≤32*j))
  have lower := denominatorCount rh V32 er
  by_cases ne : B.Nonempty
  · let w := B.min' ne
    obtain ⟨wmem,lab⟩ := mem_filter.mp (min'_mem B ne)
    have wPos : 0<w := (denominatorData wmem).1.pos
    have wLo : V/2<w := (denominatorData wmem).2.1
    have lo : 0<w-1 := by omega
    let c := min V (w+V/j+1)
    have wc : w≤c := le_min (denominatorLe wmem) ((Nat.le_add_right _ _).trans (Nat.le_succ _))
    have sub : B⊆primes (w-1) c := by
      intro b hb
      obtain ⟨bmem,lab'⟩ := mem_filter.mp hb
      have g := commonBinSpread (show 0<V by omega) (lab'.trans lab.symm)
      have gel := Nat.lt_mul_div_succ V jp
      have up : j*b<j*(w+V/j+1) := by nlinarith only [g,gel]
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.sub_lt wPos (by decide : 0<1)).trans_le (min'_le B b hb),
        le_min (denominatorLe bmem) (Nat.lt_of_mul_lt_mul_left up).le⟩,(denominatorData bmem).1⟩
    have top := (abs_le.mp (thetaBand rh lo ((Nat.sub_le w 1).trans wc) (min_le_left V _))).2
    have H : (c:ℝ)-(w-1:ℕ)≤(V:ℝ)/j+2 := by
      have cu : (c:ℝ)≤(w:ℝ)+(V/j:ℕ)+1 := by exact_mod_cast min_le_right V (w+V/j+1)
      have vj : ((V/j:ℕ):ℝ)≤(V:ℝ)/j := (le_div_iff₀ Jp).mpr (by exact_mod_cast Nat.div_mul_le_self V j)
      rw [Nat.cast_sub (by omega : 1≤w),Nat.cast_one]
      linarith only [cu,vj]
    have W : theta B≤4*(V:ℝ)/j := by
      have mono : theta B≤theta (primes (w-1) c) := sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => log_natCast_nonneg b)
      have a : (1:ℝ)≤(V:ℝ)/j := (le_div_iff₀ Jp).mpr (by simpa only [one_mul] using JV)
      rw [show (V:ℝ)/(32*j)=((V:ℝ)/j)/32 by ring] at err
      rw [mul_div_assoc]
      linarith only [mono,top,H,a,err]
    have H' : (B.card:ℝ)*(log (V:ℝ)/2)≤theta B := by
      unfold theta
      have s := sum_le_sum (s:=B) (fun b hb => show log (V:ℝ)/2≤log (b:ℝ) by
        have d := denominatorData (mem_filter.mp hb).1
        have sq : V≤b^2 := by
          have t : V≤2*b := by omega
          have bb : 2≤b := d.1.two_le
          nlinarith only [t,Nat.mul_le_mul_right b bb]
        have e := log_le_log Vp (show (V:ℝ)≤(b:ℝ)^2 by exact_mod_cast sq)
        rw [log_pow,Nat.cast_ofNat] at e
        linarith only [e])
      simpa only [sum_const,nsmul_eq_mul] using s
    have ub : (B.card:ℝ)≤8*(V:ℝ)/(j*log (V:ℝ)) := by
      rw [le_div_iff₀ (mul_pos Jp Vl)]
      have zz := mul_le_mul_of_nonneg_right (H'.trans W) Jp.le
      rw [div_mul_cancel₀ _ Jp.ne'] at zz
      nlinarith only [zz]
    have buf := mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ)≤64)
    have buf' := div_le_div_of_nonneg_right buf Jp.le
    exact ub.trans ((show 8*(V:ℝ)/(j*log (V:ℝ))=64*((V:ℝ)/(8*log (V:ℝ)))/j by ring).le.trans buf')
  · have eq := not_nonempty_iff_eq_empty.mp ne
    change (B.card:ℝ)≤_
    rw [eq,card_empty,Nat.cast_zero]
    positivity

end PrimeDenominators

theorem primePriceSmall : ∀ᶠ n : ℕ in atTop,primePrice n≤(n:ℝ)^(3/4:ℝ) := by
  let C := PrimeStripTransfer.constant DiscStripSource.scale
  let K := 5+2*C*(2+log 2)
  have C0 : 0≤C := by
    dsimp only [C,PrimeStripTransfer.constant]
    have := MangoldtStrip.dpos
    have := MangoldtStrip.growthPos
    have := DiscStripSource.scaleNonneg
    positivity
  have k := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop K
  have log := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
    (TiltedLimits.logBudget 1 (by norm_num : (0:ℝ)<1/16))
  filter_upwards [k,log,eventually_ge_atTop (1:ℕ)] with n top ln n1
  let x : ℝ := n
  have x1 : 1≤x := by change (1:ℝ)≤(n:ℝ);exact_mod_cast n1
  have x0 : 0<x := zero_lt_one.trans_le x1
  simp only [one_mul] at ln
  have lx0 := log_nonneg x1
  have log2 := RecognitionScale.log2count n
  have cost := mul_le_mul (log2.trans (mul_le_mul_of_nonneg_left ln (by norm_num : (0:ℝ)≤2))) ln lx0
    (by positivity : (0:ℝ)≤2*x^(1/16:ℝ))
  change (Nat.log 2 n:ℝ)*Real.log x≤2*x^(1/16:ℝ)*x^(1/16:ℝ) at cost
  rw [mul_assoc,←Real.rpow_add x0] at cost
  norm_num at cost
  have flat := Real.rpow_le_rpow_of_exponent_le x1 (show 3*MangoldtStrip.d≤(1/8:ℝ) by norm_num [MangoldtStrip.d,SmoothPrefixTransfer.eta])
  have s : (1:ℝ)≤x^(1/8:ℝ) := Real.one_le_rpow x1 (by norm_num)
  have d0 : 0≤2*C*(2+Real.log 2) := by positivity
  have bound : PrimeStripTransfer.W DiscStripSource.scale 0 n + (Nat.log 2 n:ℝ)*Real.log x≤K*x^(1/8:ℝ) := by
    change 3+2*C*(2+Real.log (2+0))*x^(3*MangoldtStrip.d)+_≤_
    rw [add_zero]
    have p := mul_le_mul_of_nonneg_left flat d0
    dsimp only [K]
    nlinarith only [cost,s,p]
  rw [primePrice,show PrimeStripTransfer.W DiscStripSource.scale 0 n * sqrt (n:ℝ)+
      sqrt (n:ℝ)*(Nat.log 2 n:ℕ)*Real.log (n:ℝ)=
      (PrimeStripTransfer.W DiscStripSource.scale 0 n+(Nat.log 2 n:ℝ)*Real.log (n:ℝ))*sqrt (n:ℝ) by ring]
  change _≤x^(3/4:ℝ)
  calc
    _ ≤ K*x^(1/8:ℝ)*sqrt x := mul_le_mul_of_nonneg_right bound (sqrt_nonneg _)
    _ ≤ x^(1/8:ℝ)*x^(1/8:ℝ)*sqrt x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right top (by positivity)) (sqrt_nonneg _)
    _ = x^(3/4:ℝ) := by rw [sqrt_eq_rpow,←rpow_add x0,←rpow_add x0];norm_num

set_option maxHeartbeats 800000 in
theorem relativeErrorFromRH (rh : RiemannHypothesis) {y M V p : ℕ} (M32 : 32≤M)
    (mPos : 0<reference y M V p) (priceM : primePrice M≤(M:ℝ)/32)
    (room : tops M V p*V≤M^2) : paidError y M V p/(reference y M V p)^2≤
      4224*log (M:ℝ)*((tops M V p*V).size:ℝ)/reference y M V p := by
  let m := reference y M V p
  let T := tops M V p*V
  let Ql := ((3*M/4:ℕ):ℝ)
  let E := envSize M
  let x : ℝ := M
  let l := log x
  have x1 : 1≤x := by change (1:ℝ)≤(M:ℝ);exact_mod_cast (show 1≤M by omega)
  have xp : 0<x := zero_lt_one.trans_le x1
  have lp : 0<l := log_pos (by change (1:ℝ)<(M:ℝ);exact_mod_cast (show 1<M by omega))
  have Ell : x^2/(64*l)≤E := envLower rh M32 priceM
  have qLo : x/2≤Ql := by
    have h : (M:ℝ)≤2*((3*M/4:ℕ):ℝ) := by exact_mod_cast (show M≤2*(3*M/4) by omega)
    linarith only [h]
  have qp : 0<Ql := (div_pos xp (by norm_num)).trans_le qLo
  have ep : 0<E := (by positivity : (0:ℝ)<x^2/(64*l)).trans_le Ell
  have den : x^3/(128*l)≤Ql*E := by
    convert mul_le_mul qLo Ell (by positivity : (0:ℝ)≤x^2/(64*l)) qp.le using 1; ring
  have T1 : (T:ℝ)≤x^2 := by dsimp only [T,x];exact_mod_cast room
  have pad : x^2+4*Real.pi*((T:ℝ)+1)≤33*x^2 := by
    have x2 : 1≤x^2 := one_le_pow₀ (n := 2) x1
    have pπ := mul_le_mul_of_nonneg_right Real.pi_le_four (show 0≤(T:ℝ)+1 by positivity)
    nlinarith only [T1,x2,pπ]
  have ref : (nums y M V p).card*(dens V).card=m*x := by
    change _=(_/x)*x
    rw [div_mul_cancel₀ _ xp.ne']
  have b : budget y M V p≤33*x^3*(T.size:ℝ)*m := by
    change (x^2+4*Real.pi*((T:ℝ)+1))*((T.size:ℝ)*(nums y M V p).card*(dens V).card)≤_
    rw [mul_assoc (T.size:ℝ),ref]
    exact (mul_le_mul_of_nonneg_right pad (by positivity)).trans_eq (by ring)
  have debt : paidError y M V p≤4224*l*(T.size:ℝ)*m := by
    change budget y M V p/(Ql*E)≤_
    rw [div_le_iff₀ (mul_pos qp ep)]
    have s := mul_le_mul_of_nonneg_left den (show 0≤4224*l*(T.size:ℝ)*m by positivity)
    apply b.trans _
    convert s using 1
    field_simp [lp.ne']
    ring
  change paidError y M V p/m^2≤4224*l*(T.size:ℝ)/m
  rw [div_le_div_iff₀ (by positivity) mPos]
  exact (mul_le_mul_of_nonneg_right debt mPos.le).trans_eq (by ring)

theorem principalCellCap {j y M V p Q i k : ℕ} (M4 : 4≤M) (jp : 0<j) (hQ : Q∈fieldPrimes M)
    (A : ((cell (nums y M V p) (numeratorBin j M V p) i).card:ℝ)≤2048*(nums y M V p).card/(j:ℝ))
    (B : ((cell (dens V) (denominatorBin j V) k).card:ℝ)≤64*(dens V).card/(j:ℝ)) :
    cellReference j y M V p Q i k≤262144*reference y M V p/(j:ℝ)^2 := by
  let C := cell (nums y M V p) (numeratorBin j M V p) i
  let D := cell (dens V) (denominatorBin j V) k
  have room := (principalBounds M4 hQ C D).2
  have both := mul_le_mul A B (Nat.cast_nonneg _) (by positivity)
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have cost := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right both mp.le) (by norm_num : (0:ℝ)≤2)
  exact room.trans (cost.trans_eq (by unfold reference;ring))

set_option maxHeartbeats 800000 in
theorem populationFromRH (rh : RiemannHypothesis) : ∀ᶠ u : ℝ in atTop,
    ∀e j M V p : ℕ,64≤e → 2≤j → 32≤M → 32≤V → j≤V → p.Prime →
    max (max p (2^e)) V≤3*M/4 → 1≤tops M V p →
    u≤log (2^e:ℕ) → log (2^e:ℕ)≤u^4 → (tops M V p:ℝ)=exp (u*log (2^e:ℕ)) →
    exp (-(TiltedLimits.eta u))≤128/(j:ℝ) → 128/(j:ℝ)≤1/u →
    primePrice M≤(M:ℝ)/32 → primePrice V≤(V:ℝ)/(32*j) →
    let y : ℕ := 2^e
    let m := reference y M V p
    let Δ := paidError y M V p
    0<m ∧
    (∀Q∈fieldPrimes M,∀r∈offsets M,¬bad j y M V p Q r →
        m/2≤(points y M V p Q r).card ∧ (points y M V p Q r).card≤(5/2:ℝ)*m ∧
        ∀i∈range j,∀k∈range j,((cellPoints j y M V p Q r i k).card:ℝ)≤262145*m/(j:ℝ)^2) ∧
    badChance j y M V p≤(4+(j:ℝ)^4)*Δ/m^2 ∧
    originalMean M (fun Q r => ((points y M V p Q r).card:ℝ)^2)≤8*m^2+2*Δ ∧
    originalMean M (fun Q r => if bad j y M V p Q r then ((points y M V p Q r).card:ℝ)^2 else 0)≤
      (34+8*(j:ℝ)^4)*Δ ∧
    originalMean M (fun Q r => ∑i∈range j,∑k∈range j,((cellPoints j y M V p Q r i k).card:ℝ)^2)≤
      2*(262144:ℝ)^2*m^2/(j:ℝ)^2+2*Δ := by
  filter_upwards [numeratorFromRH rh,numeratorCellFromRH rh] with u whole cells
  intro e j M V p e64 j2 M32 V32 jV pp short xp uy yu xeq ra rb pM pV y m Δ
  have jp : 0<j := by omega
  have M4 : 4≤M := by omega
  have Mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have Ml : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have Vp : (0:ℝ)<V := by exact_mod_cast (show 0<V by omega)
  have Vl : 0<log (V:ℝ) := log_pos (by exact_mod_cast (show 1<V by omega))
  have env := (show (0:ℝ)<(M:ℝ)^2/(64*log (M:ℝ)) by positivity).trans_le (envLower rh M32 pM)
  have J1 : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
  have primeV := pV.trans (div_le_div_of_nonneg_left Vp.le (by norm_num : (0:ℝ)<32)
    (by linarith only [J1] : (32:ℝ)≤32*j))
  have Bpos := (show (0:ℝ)<(V:ℝ)/(8*log (V:ℝ)) by positivity).trans_le (denominatorCount rh V32 primeV)
  have Apos := (div_pos (SmoothRatios.positive (y:=y) (by exact_mod_cast xp)) (by norm_num : (0:ℝ)<8)).trans_le
    (whole e M V p e64 uy yu xeq).1
  have mpos : 0<m := div_pos (mul_pos Apos Bpos) Mp
  have cap (Q : ℕ) (hQ : Q∈fieldPrimes M) (i : ℕ) (_ : i∈range j) (k : ℕ) (_ : k∈range j) :
      cellReference j y M V p Q i k≤262144*m/(j:ℝ)^2 :=
    principalCellCap M4 jp hQ (cells e j M V p e64 j2 pp.pos xp uy yu xeq ra rb i)
      (denominatorCell rh jp jV V32 pV k)
  have mom := wholeMoments jp M4 pp short env mpos
  refine ⟨mpos,?_,badChanceBound jp M4 pp short env mpos,mom.1,mom.2,gridMoment jp M4 pp short env cap⟩
  intro Q hQ r _ good
  obtain ⟨l,h,c⟩ := acceptedBounds M4 jp hQ good
  refine ⟨l,h,?_⟩
  intro i hi k hk
  have a := (abs_le.mp (c i hi k hk)).2
  have b := cap Q hQ i hi k hk
  linarith only [a,b,show (262144:ℝ)*m/(j:ℝ)^2+m/(j:ℝ)^2=262145*m/(j:ℝ)^2 by ring]

section ActualInputs
open FifthWindowCase IntegerInputScales

def rootScale (N : ℕ) := (D N)^(1/3:ℝ)
def workScale (N : ℕ) := rootScale N*H N
def fieldHeight (N : ℕ) := ⌊(N:ℝ)^(1/(mainDegree N:ℝ))⌋₊
def rationalBits (N : ℕ) := ⌈(1024:ℝ)*timeBits N/(83/100)⌉₊
def sourceUpper (N : ℕ) := 2^(25*topBits N/36)
def meshExponent (N : ℕ) := (D N)^(1/6:ℝ)*(lam N)^2
def mesh (N : ℕ) := ⌈exp (meshExponent N)⌉₊

theorem rootIdentity {N : ℕ} (g : 1≤D N) (l : 1≤lam N) :
    rootScale N*workScale N=log (N:ℝ) := by
  have cube : (rootScale N)^3=D N := by
    rw [←Real.rpow_natCast]
    unfold rootScale
    rw [←Real.rpow_mul (zero_le_one.trans g)]
    norm_num
  calc
    _ = (rootScale N)^3*lam N := by unfold workScale H rootScale;ring
    _ = log (N:ℝ) := by rw [cube,D,div_mul_cancel₀ _ (zero_lt_one.trans_le l).ne']

theorem scaleTop : Tendsto rootScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop

theorem timeTop : Tendsto H atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [scaleTop.eventually_ge_atTop c,geometry] with N g h
  exact g.trans (le_mul_of_one_le_right (rpow_nonneg (zero_le_one.trans h.1) _) h.2.1)

theorem workTop : Tendsto workScale atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [timeTop.eventually_ge_atTop c,geometry] with N g h
  exact g.trans (le_mul_of_one_le_left (mul_nonneg (rpow_nonneg (zero_le_one.trans h.1) _)
    (zero_le_one.trans h.2.1)) (Real.one_le_rpow h.1 (by norm_num)))

theorem floorExpLog {s : ℝ} (big : log 2≤s) :
    let n := ⌊exp s⌋₊
    0<n ∧ s-log 2≤log (n:ℝ) ∧ log (n:ℝ)≤s := by
  intro n
  have e : (2:ℝ)≤exp s := by
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr big
  have n1 : 1≤n := (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa only [Nat.cast_one] using one_le_two.trans e)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have a := Nat.lt_floor_add_one (exp s)
  have n2 : (n:ℝ)≥exp s/2 := by change exp s<(n:ℝ)+1 at a; linarith only [a,e]
  have low := log_le_log (div_pos (exp_pos _) (by norm_num : (0:ℝ)<2)) n2
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at low
  exact ⟨Nat.cast_pos.mp np,low,(log_le_log np (Nat.floor_le (exp_pos _).le)).trans_eq (log_exp s)⟩

set_option maxHeartbeats 800000 in
theorem mainRanges : ∀ᶠ N : ℕ in atTop,
    (3/5:ℝ)*workScale N≤(topBits N:ℝ)*log 2 ∧ (topBits N:ℝ)*log 2≤(4/5:ℝ)*workScale N ∧
    (3/10:ℝ)*workScale N≤log (parentV N:ℝ) ∧ log (parentV N:ℝ)≤(9/20:ℝ)*workScale N ∧
    workScale N≤log (fieldHeight N:ℝ) ∧ log (fieldHeight N:ℝ)≤(5/4:ℝ)*workScale N ∧
    1000*H N≤log ((2^rationalBits N:ℕ):ℝ) ∧ log ((2^rationalBits N:ℕ):ℝ)≤1100*H N := by
  have dL := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (lt_mem_nhds (by norm_num : (4/5:ℝ)<83/100))
  have dU := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<9/10))
  have tL := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (lt_mem_nhds (by norm_num : (82/100:ℝ)<83/100))
  have tU := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<84/100))
  filter_upwards [geometry,dL,dU,tL,tU,scaleTop.eventually_ge_atTop 1024,workTop.eventually_ge_atTop 1024,
    timeTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N g dgL dgU tmL tmU aa ww hh Np
  let a := rootScale N
  let W := workScale N
  let d : ℝ := mainDegree N
  let k : ℝ := kTop N
  let e : ℝ := topBits N
  have ap : 0<a := by linarith only [aa]
  have Wp : 0<W := by linarith only [ww]
  have Hpos : 0<H N := by linarith only [hh]
  have l0 : (0:ℝ)<log 2 := log_pos (by norm_num)
  have l1 : log 2≤1 := by have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);linarith only [z]
  have nlog := rootIdentity g.1 g.2.1
  change a*W=log (N:ℝ) at nlog
  have dlow : (4/5:ℝ)*a≤d := ((lt_div_iff₀ ap).mp dgL).le
  have dup : d≤(9/10:ℝ)*a := ((div_lt_iff₀ ap).mp dgU).le
  have dp : 0<d := (mul_pos (by norm_num : (0:ℝ)<4/5) ap).trans_le dlow
  have kRound : (359/415:ℝ)*d≤k ∧ k≤(359/415:ℝ)*d+1 := by
    have l : 359*mainDegree N≤415*kTop N := by unfold kTop;omega
    have r : 415*kTop N≤359*mainDegree N+415 := by unfold kTop;omega
    have l' : (359:ℝ)*d≤415*k := by dsimp only [d,k];exact_mod_cast l
    have r' : (415:ℝ)*k≤359*d+415 := by dsimp only [d,k];exact_mod_cast r
    exact ⟨by linarith only [l'],by linarith only [r']⟩
  have kL : (17/25:ℝ)*a≤k := by linarith only [kRound.1,dlow,ap]
  have kU : k≤(4/5:ℝ)*a := by linarith only [kRound.2,dup,aa]
  have eL : (N.size:ℝ)≤2*k*(e+2)+5 := by dsimp only [e,k];exact_mod_cast (topRounding N).2.2
  have eU : 2*k*e≤(N.size:ℝ) := by
    have p := Nat.div_mul_le_self (N.size-5) (2*kTop N)
    have q : topBits N≤(N.size-5)/(2*kTop N) := Nat.sub_le _ _
    have f : 2*kTop N*topBits N≤N.size := calc
      _≤2*kTop N*((N.size-5)/(2*kTop N)) := Nat.mul_le_mul_left _ q
      _≤N.size-5 := by simpa only [mul_comm] using p
      _≤N.size := Nat.sub_le _ _
    dsimp only [e,k]
    exact_mod_cast f
  have s := InputDegreeScale.disparity N Np
  have top1 : (3/5:ℝ)*W≤e*log 2 := by
    have pay := mul_le_mul_of_nonneg_right eL l0.le
    have top := mul_le_mul_of_nonneg_right kU (show 0≤2*(e*log 2) by positivity)
    have tail := mul_le_mul (mul_le_mul_of_nonneg_left kU (by norm_num : (0:ℝ)≤4)) l1 l0.le (by positivity)
    apply (mul_le_mul_iff_right₀ ap).mp
    have nn := mul_le_mul_of_nonneg_left ww ap.le
    nlinarith only [s.1,nlog,pay,top,tail,l1,nn,aa]
  have top2 : e*log 2≤(4/5:ℝ)*W := by
    have pay := mul_le_mul_of_nonneg_right eU l0.le
    have bot := mul_le_mul_of_nonneg_right kL (show 0≤2*(e*log 2) by positivity)
    apply (mul_le_mul_iff_right₀ ap).mp
    have b := mul_le_mul_of_nonneg_left ww ap.le
    nlinarith only [s.2,nlog,pay,bot,b,aa,l1]
  have tLow : (82/100:ℝ)*H N≤(timeBits N:ℝ)*log 2 := by
    have h : (82/100:ℝ)<((timeBits N:ℝ)*log 2)/H N := by
      simpa only [timeBits,mainDegree,Nat.cast_mul] using tmL
    exact ((lt_div_iff₀ Hpos).mp h).le
  have tHigh : (timeBits N:ℝ)*log 2≤(84/100:ℝ)*H N := by
    have h : ((timeBits N:ℝ)*log 2)/H N<(84/100:ℝ) := by
      simpa only [timeBits,mainDegree,Nat.cast_mul] using tmU
    exact ((div_lt_iff₀ Hpos).mp h).le
  have bUpper : (baseBits N:ℝ)*log 2≤2*H N := by
    have h := Nat.ceil_lt_add_one (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)
    change (baseBits N:ℝ)<_ at h
    have zw := mul_le_mul_of_nonneg_right h.le l0.le
    linarith only [zw,tHigh,hh,l1]
  have boxLo : (5001/10000:ℝ)*e≤boxBits (topBits N) (baseBits N) := by
    have l : (5001:ℝ)*e≤10000*(boxBits (topBits N) (baseBits N):ℝ) := by dsimp only [e];exact_mod_cast widthMargin (topBits N) (baseBits N)
    linarith only [l]
  have boxHi : (boxBits (topBits N) (baseBits N):ℝ)≤(5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+1 := by
    have h : 10000*boxBits (topBits N) (baseBits N)≤5001*topBits N+5099*baseBits N+10000 := by unfold boxBits;omega
    have h' : (10000:ℝ)*boxBits (topBits N) (baseBits N)≤5001*e+5099*baseBits N+10000 := by dsimp only [e];exact_mod_cast h
    linarith only [h']
  have logV : log (parentV N:ℝ)=(boxBits (topBits N) (baseBits N):ℝ)*log 2 := by simp [parentV,log_pow]
  have vL : (3/10:ℝ)*W≤log (parentV N:ℝ) := by
    have l := mul_le_mul_of_nonneg_right boxLo l0.le
    nlinarith only [l,logV,top1,Wp]
  have vU : log (parentV N:ℝ)≤(9/20:ℝ)*W := by
    have b := mul_le_mul_of_nonneg_right boxHi l0.le
    have room := mul_le_mul_of_nonneg_right aa Hpos.le
    change (1024:ℝ)*H N≤W at room
    nlinarith only [b,logV,top2,bUpper,l1,room,ww]
  let t := log (N:ℝ)/d
  have t1 : (10/9:ℝ)*W≤t := by
    apply (le_div_iff₀ dp).mpr
    have m := mul_le_mul_of_nonneg_left dup (show 0≤(10/9:ℝ)*W by positivity)
    nlinarith only [m,nlog]
  have t2 : t≤(5/4:ℝ)*W := by
    apply (div_le_iff₀ dp).mpr
    have m := mul_le_mul_of_nonneg_left dlow (show 0≤(5/4:ℝ)*W by positivity)
    nlinarith only [m,nlog]
  have tBig : log 2≤t := by linarith only [t1,ww,l1]
  have field : fieldHeight N=⌊exp t⌋₊ := by
    unfold fieldHeight
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr Np)]
    congr 1
    dsimp only [t,d]
    rw [one_div,div_eq_mul_inv]
  obtain ⟨_,m1,m2⟩ := floorExpLog tBig
  rw [←field] at m1 m2
  have r1 := Nat.le_ceil ((1024:ℝ)*timeBits N/(83/100))
  have r2 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1024)
    (Nat.cast_nonneg (timeBits N))) (by norm_num : (0:ℝ)≤83/100))
  change (1024:ℝ)*timeBits N/(83/100)≤rationalBits N at r1
  change (rationalBits N:ℝ)<_ at r2
  have rr1 := mul_le_mul_of_nonneg_right r1 l0.le
  have rr2 := mul_le_mul_of_nonneg_right r2.le l0.le
  have ry : log ((2^rationalBits N:ℕ):ℝ)=(rationalBits N:ℝ)*log 2 := by simp [log_pow]
  exact ⟨top1,top2,vL,vU,by linarith only [m1,t1,l1,ww],m2.trans t2,
    by nlinarith only [ry,rr1,tLow,hh],by nlinarith only [ry,rr2,tHigh,l1,hh]⟩

set_option maxHeartbeats 800000 in
theorem meshRanges : ∀ᶠ N : ℕ in atTop,
    2≤mesh N ∧ log (mesh N:ℝ)≤workScale N/10000 ∧
    ∀u : ℝ,rootScale N≤4096*u → u≤rootScale N →
      exp (-(TiltedLimits.eta u))≤128/(mesh N:ℝ) ∧ 128/(mesh N:ℝ)≤1/u := by
  have llog := Dtop.eventually (TiltedLimits.logBudget 1 (by norm_num : (0:ℝ)<1/12))
  have ll := Dtop.eventually (TiltedLimits.polylog 32768 2 (by norm_num : (0:ℝ)<1/30))
  have g12 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp Dtop).eventually_ge_atTop 128
  have g15 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp Dtop).eventually_ge_atTop 8192
  filter_upwards [geometry,ll,llog,g12,g15,timeTop.eventually_ge_atTop 20000] with N g lB lg G12 G15 hH
  let d := D N
  let x := rootScale N
  let j : ℝ := mesh N
  let S := meshExponent N
  let b := d^(1/6:ℝ)
  let c := d^(1/5:ℝ)
  have d1 : 1≤d := g.1
  have dp := zero_lt_one.trans_le d1
  have x1 : 1≤x := Real.one_le_rpow d1 (by norm_num)
  have xp := zero_lt_one.trans_le x1
  have b1 : 1≤b := Real.one_le_rpow d1 (by norm_num)
  have bp := zero_lt_one.trans_le b1
  have l1 : 1≤lam N := g.2.1
  have hL : L N≤TiltedPrimeBand.L d := log_le_log (by positivity : 0<2*d)
    (by linarith only [dp] : 2*d≤8*d)
  have sqL : (lam N)^2≤4*(TiltedPrimeBand.L d)^2 := by
    have p := pow_le_pow_left₀ (zero_le_one.trans l1) (g.2.2.1.trans (mul_le_mul_of_nonneg_left hL (by norm_num))) 2
    convert p using 1;ring
  have Sbig : b≤S := le_mul_of_one_le_right bp.le (one_le_pow₀ (n := 2) l1)
  have S0 : 0≤S := zero_le_one.trans (b1.trans Sbig)
  obtain ⟨jp,jlo,jup⟩ := RoundedScoreCutoffs.ceilLog S0
  change 0<mesh N at jp
  change S≤log j at jlo
  change log j≤S+log 2 at jup
  have jpos : 0<j := Nat.cast_pos.mpr jp
  have j2 : 2≤mesh N := by
    by_contra! h
    have eq : j=1 := by dsimp only [j];exact_mod_cast (show mesh N=1 by omega)
    rw [eq,log_one] at jlo
    linarith only [Sbig,b1,jlo]
  have log2 : log 2≤1 := by have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);linarith only [h]
  have mix : b*d^(1/30:ℝ)=c := by dsimp only [b,c];rw [←Real.rpow_add dp];norm_num
  have cap : 8192*S≤c := by
    have t := mul_le_mul_of_nonneg_right lB bp.le
    change 32768*(TiltedPrimeBand.L d)^2*b≤d^(1/30:ℝ)*b at t
    have v := mul_le_mul_of_nonneg_left sqL (show (0:ℝ)≤8192*b by positivity)
    change 8192*b*(lam N)^2≤8192*b*(4*(TiltedPrimeBand.L d)^2) at v
    change 8192*(b*(lam N)^2)≤c
    nlinarith only [t,v,mix]
  have clog : log j≤c/4096 := by
    change (8192:ℝ)≤c at G15
    linarith only [cap,jup,log2,G15]
  have cm : c≤x := Real.rpow_le_rpow_of_exponent_le d1 (by norm_num)
  have budget : log j≤workScale N/10000 := by
    have h : (20000:ℝ)*x≤workScale N := by
      change _≤x*H N
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hH xp.le
    linarith only [cm,clog,h,xp]
  refine ⟨j2,budget,?_⟩
  intro u lower upper
  have up : 0<u := pos_of_mul_pos_right (xp.trans_le lower) (by norm_num : (0:ℝ)≤4096)
  have cp : c≤4096*TiltedLimits.eta u := by
    have q := rpow_le_rpow xp.le lower (by norm_num : (0:ℝ)≤3/5)
    have eq : x^(3/5:ℝ)=c := by
      change (d^(1/3:ℝ))^(3/5:ℝ)=d^(1/5:ℝ)
      rw [←Real.rpow_mul dp.le]
      norm_num
    rw [eq,mul_rpow (by norm_num : (0:ℝ)≤4096) up.le] at q
    have C := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4096) (by norm_num : (3/5:ℝ)≤1)).trans_eq
      (rpow_one (4096:ℝ))
    exact q.trans (mul_le_mul_of_nonneg_right C (rpow_nonneg up.le _))
  constructor
  · have h : log j≤TiltedLimits.eta u := by linarith only [clog,cp]
    have ht := exp_le_exp.mpr h
    rw [exp_log jpos] at ht
    rw [exp_neg,←one_div]
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) jpos ht).trans
      (div_le_div_of_nonneg_right (by norm_num) jpos.le)
  · have xlog : log (128*x)≤b := by
      rw [log_mul (by norm_num) xp.ne',show log x=(1/3:ℝ)*log d from log_rpow dp (1/3:ℝ)]
      have c1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)
      have r : d^(1/12:ℝ)*d^(1/12:ℝ)=b := by dsimp only [b];rw [←Real.rpow_add dp];norm_num
      have rr := mul_le_mul_of_nonneg_right (show (128:ℝ)≤d^(1/12:ℝ) from G12) (rpow_nonneg dp.le (1/12:ℝ))
      change (128:ℝ)≤d^(1/12:ℝ) at G12
      simp only [one_mul] at lg
      change log d≤d^(1/12:ℝ) at lg
      nlinarith only [c1,lg,G12,r,rr]
    have h := mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ)≤128)
    have low := exp_le_exp.mpr (xlog.trans (Sbig.trans jlo))
    rw [exp_log (by positivity : 0<128*x),exp_log jpos] at low
    exact (div_le_div_iff₀ jpos up).mpr (by simpa only [one_mul] using h.trans low)

def rationalCutoff (N : ℕ) : ℕ := 2^rationalBits N
def cofactorTop (N p : ℕ) : ℕ := tops (fieldHeight N) (parentV N) p
def cofactorIndex (N p : ℕ) : ℝ := log (cofactorTop N p:ℝ)/log (rationalCutoff N:ℝ)

theorem topsFloor (M V p : ℕ) (pp : 0<p) : tops M V p=⌊(M:ℝ)*V/(8*p)⌋₊ := by
  have den : (0:ℝ)<8*p := mul_pos (by norm_num) (Nat.cast_pos.mpr pp)
  apply ((Nat.floor_eq_iff (by positivity : 0≤(M:ℝ)*V/(8*p))).mpr ⟨?_,?_⟩).symm
  · apply (le_div_iff₀ den).mpr
    exact_mod_cast Nat.div_mul_le_self (M*V) (8*p)
  · apply (div_lt_iff₀ den).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<8) pp)).mp (Nat.lt_succ_self (tops M V p))

set_option maxHeartbeats 900000 in
theorem actualRanges : ∀ᶠ N : ℕ in atTop, ∀p : ℕ,p.Prime → p≤sourceUpper N →
    let M := fieldHeight N
    let V := parentV N
    let y := rationalCutoff N
    let Y := log (y:ℝ)
    let X := cofactorTop N p
    let u := cofactorIndex N p
    let W := workScale N
    32≤M ∧ 32≤V ∧ 64≤rationalBits N ∧ max (max p y) V≤3*M/4 ∧
    1≤X ∧ X*V≤M^2 ∧ (2/5:ℝ)*W≤log (X:ℝ) ∧ log (X:ℝ)≤2*W ∧
    rootScale N≤4096*u ∧ u≤rootScale N ∧ u≤Y ∧ Y≤u^4 ∧ (X:ℝ)=exp (u*Y) ∧
    log ((M:ℝ)*(V:ℝ)/(8*p)) - log 2≤log (X:ℝ) ∧
    2*log (V:ℝ)-log (p:ℝ)≥(2/45:ℝ)*W := by
  filter_upwards [mainRanges,geometry,IntegerInputScales.powers 1,
    scaleTop.eventually_ge_atTop (max 4400 (2200*(4096:ℝ)^4)),workTop.eventually_ge_atTop 1024,
    timeTop.eventually_ge_atTop 1] with N ranges g Lx aa ww H1
  intro p pp pMax M V y Y X u W
  let x := rootScale N
  have xLarge : 4400≤x := (le_max_left _ _).trans aa
  have xHuge : 2200*(4096:ℝ)^4≤x := (le_max_right _ _).trans aa
  have xp : 0<x := by linarith only [xLarge]
  have Wp : 0<W := by linarith only [ww]
  have Hp : 0<H N := by linarith only [H1]
  have lg2 : log 2≤1 := by have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);linarith only [z]
  have lg8 : log 8≤7 := by have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8);linarith only [z]
  obtain ⟨_,top2,Vlo,Vhi,Mlo,Mhi,Ylo,Yhi⟩ := ranges
  change W≤log (M:ℝ) at Mlo
  change log (M:ℝ)≤(5/4:ℝ)*W at Mhi
  change (3/10:ℝ)*W≤log (V:ℝ) at Vlo
  change log (V:ℝ)≤(9/20:ℝ)*W at Vhi
  change 1000*H N≤Y at Ylo
  change Y≤1100*H N at Yhi
  have Vp : 0<(V:ℝ) := by dsimp only [V,parentV]; positivity
  have yp : 0<(y:ℝ) := by dsimp only [y,rationalCutoff]; positivity
  have Mp : 0<(M:ℝ) := by
    have h : M≠0 := by
      intro z
      rw [z,Nat.cast_zero,log_zero] at Mlo
      linarith only [Mlo,Wp]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have M32 : 32≤M := by
    have log32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    exact_mod_cast ((log_le_log_iff (by norm_num : (0:ℝ)<32) Mp).mp (by linarith only [Mlo,ww,log32]))
  have V32 : 32≤V := by
    have log32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    exact_mod_cast ((log_le_log_iff (by norm_num : (0:ℝ)<32) Vp).mp (by linarith only [Vlo,ww,log32]))
  have hs : Y=(rationalBits N:ℝ)*log 2 := by simp [Y,y,rationalCutoff,log_pow]
  have e64 : 64≤rationalBits N := by
    have q := mul_le_mul_of_nonneg_left lg2 (Nat.cast_nonneg (rationalBits N))
    exact_mod_cast (show (64:ℝ)≤rationalBits N by linarith only [q,hs,Ylo,H1])
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have pHi : log (p:ℝ)≤(5/9:ℝ)*W := by
    have a := log_le_log ppos (Nat.cast_le.mpr pMax)
    have b : (36:ℝ)*((25*topBits N/36:ℕ):ℝ)≤25*(topBits N:ℝ) := by
      exact_mod_cast (show 36*((25*topBits N)/36)≤25*topBits N by omega)
    have l := mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num : (1:ℝ)≤2))
    simp only [sourceUpper,Nat.cast_pow,Nat.cast_ofNat,log_pow] at a
    linarith only [a,l,top2]
  have room : max (max p y) V≤3*M/4 := by
    have h (n : ℕ) (np : 0<(n:ℝ)) (cap : log (n:ℝ)≤(3/5:ℝ)*W) : n≤3*M/4 := by
      have le := (log_le_log_iff np (div_pos Mp (by norm_num : (0:ℝ)<2))).mp (by
        rw [log_div Mp.ne' (by norm_num)]
        linarith only [cap,Mlo,ww,lg2])
      have n2 : n*2≤M := by exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp le
      omega
    have yH := mul_le_mul_of_nonneg_right xLarge Hp.le
    change 4400*H N≤W at yH
    exact max_le (max_le (h p ppos (by linarith only [pHi,Wp])) (h y yp (by
      change Y≤(3/5:ℝ)*W;linarith only [yH,Yhi,Hp])))
      (h V Vp (by linarith only [Vhi,Wp]))
  have logV2 : log ((V:ℝ)^2)≤log (M:ℝ) := by rw [log_pow,Nat.cast_ofNat];linarith only [Vhi,Mlo,Wp]
  have V2 : V^2≤M := by exact_mod_cast (log_le_log_iff (pow_pos Vp 2) Mp).mp logV2
  have TV : X*V≤M^2 := calc
    _ ≤ (M*V)*V := Nat.mul_le_mul_right V (Nat.div_le_self _ _)
    _ = M*V^2 := by ring
    _ ≤ M^2 := by simpa only [sq] using Nat.mul_le_mul_left M V2
  let t := log ((M:ℝ)*V/(8*p))
  have tId : t=log (M:ℝ)+log (V:ℝ)-log 8-log (p:ℝ) := by
    dsimp only [t]
    rw [log_div (mul_pos Mp Vp).ne' (mul_pos (by norm_num) ppos).ne',log_mul Mp.ne' Vp.ne',log_mul (by norm_num) ppos.ne'];ring
  have tl : (2/3:ℝ)*W≤t := by linarith only [tId,Mlo,Vlo,pHi,lg8,ww]
  have th : t≤2*W := by
    have pLog := log_natCast_nonneg p
    have l8 := log_nonneg (by norm_num : (1:ℝ)≤8)
    linarith only [tId,Mhi,Vhi,pLog,l8,Wp]
  have tBig : log 2≤t := by linarith only [tl,ww,lg2]
  have denPos : 0<(8:ℝ)*p := mul_pos (by norm_num) ppos
  have floor : X=⌊exp t⌋₊ := by
    rw [show X=tops M V p from rfl,topsFloor M V p pp.pos,show exp t=(M:ℝ)*V/(8*p) from exp_log (div_pos (mul_pos Mp Vp) denPos)]
  obtain ⟨X0,Xlo,Xhi⟩ := floorExpLog tBig
  rw [←floor] at X0 Xlo Xhi
  have Xl : (2/5:ℝ)*W≤log (X:ℝ) := by linarith only [tl,ww,Xlo,lg2]
  have Xu : log (X:ℝ)≤2*W := Xhi.trans th
  have Yp : 0<Y := (mul_pos (by norm_num) Hp).trans_le Ylo
  have YH : 1000*x*H N≤x*Y := by nlinarith only [mul_le_mul_of_nonneg_left Ylo xp.le]
  have ul : x≤4096*u := by
    change x≤4096*(log (X:ℝ)/Y)
    rw [←mul_div_assoc,le_div_iff₀ Yp]
    have b := mul_le_mul_of_nonneg_left Yhi xp.le
    change x*Y≤x*(1100*H N) at b
    change (2/5:ℝ)*(x*H N)≤log (X:ℝ) at Xl
    nlinarith only [b,Xl,mul_pos xp Hp]
  have uh : u≤x := by
    change log (X:ℝ)/Y≤x
    apply (div_le_iff₀ Yp).mpr
    change log (X:ℝ)≤2*(x*H N) at Xu
    nlinarith only [Xu,YH,mul_pos xp Hp]
  have uY : u≤Y := uh.trans (by
    have l := le_mul_of_one_le_right xp.le g.2.1
    change x≤H N at l
    linarith only [l,Ylo,Hp])
  have u4 : Y≤u^4 := by
    have yTop : Y≤2200*x^2 := by
      have l : lam N≤2*x := by
        rw [pow_one] at Lx
        change L N≤x at Lx
        linarith only [g.2.2.1,Lx]
      have tH := mul_le_mul_of_nonneg_left l xp.le
      change H N≤x*(2*x) at tH
      nlinarith only [Yhi,tH]
    have pow := pow_le_pow_left₀ xp.le ul 4
    have xSq : (2200:ℝ)*4096^4≤x^2 := xHuge.trans (by nlinarith only [xLarge,sq_nonneg (x-1)])
    have b := mul_le_mul_of_nonneg_right xSq (sq_nonneg x)
    nlinarith only [pow,b,yTop]
  have xExact : (X:ℝ)=exp (u*Y) := by
    change _=exp ((log (X:ℝ)/Y)*Y)
    rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr X0)]
  exact ⟨M32,V32,e64,room,by omega,TV,Xl,Xu,ul,uh,uY,u4,xExact,Xlo,
    by linarith only [Vlo,pHi]⟩

theorem natLeOfLog {a b : ℕ} (h : (a:ℝ)≤log (b:ℝ)) : a≤b := by
  by_cases z : b=0
  · subst b
    rw [Nat.cast_zero,log_zero] at h
    exact_mod_cast h
  · have l := log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))
    exact_mod_cast (show (a:ℝ)≤b by linarith only [h,l])

theorem fieldAndWidthTop : Tendsto fieldHeight atTop atTop ∧ Tendsto parentV atTop atTop := by
  constructor
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [mainRanges,workTop.eventually_ge_atTop (b:ℝ)] with N h w
    exact natLeOfLog (w.trans h.2.2.2.2.1)
  ·
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [mainRanges,workTop.eventually_ge_atTop (10*((b:ℝ)+1))] with N h w
    have ge := h.2.2.1
    have bz : (0:ℝ)≤b := Nat.cast_nonneg b
    exact natLeOfLog (show (b:ℝ)≤log (parentV N:ℝ) by linarith only [w,ge,bz])

theorem primeMargins : ∀ᶠ N : ℕ in atTop,
    mesh N≤parentV N ∧
    primePrice (fieldHeight N)≤(fieldHeight N:ℝ)/32 ∧
    primePrice (parentV N)≤(parentV N:ℝ)/(32*mesh N) := by
  filter_upwards [mainRanges,meshRanges,fieldAndWidthTop.1.eventually primePriceSmall,
    fieldAndWidthTop.2.eventually primePriceSmall,workTop.eventually_ge_atTop 1024] with N sizes meshInfo mPrice vPrice w
  let M : ℝ := fieldHeight N
  let V : ℝ := parentV N
  let j : ℝ := mesh N
  have jp : 0<j := by dsimp only [j];exact_mod_cast (show 0<mesh N by have := meshInfo.1;omega)
  have Wp : 0<workScale N := by linarith only [w]
  have Vp : 0<V := by dsimp only [V,parentV]; positivity
  have Mlo := sizes.2.2.2.2.1
  have Vlo := sizes.2.2.1
  have Mp : 0<M := by
    dsimp only [M]
    apply Nat.cast_pos.mpr
    exact Nat.pos_of_ne_zero (fun z => by rw [z,Nat.cast_zero,log_zero] at Mlo; linarith only [Mlo,Wp])
  have lg32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  have mj : (32:ℝ)≤M^(1/4:ℝ) := (log_le_log_iff (by norm_num) (rpow_pos_of_pos Mp _)).mp (by
    rw [log_rpow Mp];linarith only [Mlo,lg32,w])
  have vj : (32:ℝ)*j≤V^(1/4:ℝ) := (log_le_log_iff (mul_pos (by norm_num) jp) (rpow_pos_of_pos Vp _)).mp (by
    rw [log_rpow Vp,log_mul (by norm_num) jp.ne']
    linarith only [meshInfo.2.1,Vlo,lg32,w])
  have V1 : 1≤V := by
    by_contra! h
    have z := log_nonpos Vp.le h.le
    change log (parentV N:ℝ)≤0 at z
    linarith only [z,Vlo,Wp]
  have size : mesh N≤parentV N := by
    have r := vj.trans ((rpow_le_rpow_of_exponent_le V1 (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one V))
    exact Nat.cast_le.mp (show j≤V by linarith only [r,jp])
  refine ⟨size,mPrice.trans ?_,vPrice.trans ?_⟩
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr
    have r := mul_le_mul_of_nonneg_left mj (rpow_nonneg Mp.le (3/4:ℝ))
    rw [←rpow_add Mp] at r
    norm_num at r
    simpa [M,mul_comm] using r
  · apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<32) jp)).mpr
    have r := mul_le_mul_of_nonneg_left vj (rpow_nonneg Vp.le (3/4:ℝ))
    rw [←rpow_add Vp] at r
    norm_num at r
    exact r

def actualReference (N p : ℕ) := reference (rationalCutoff N) (fieldHeight N) (parentV N) p
def actualPaid (N p : ℕ) := paidError (rationalCutoff N) (fieldHeight N) (parentV N) p
def actualPoints (N p Q r : ℕ) := points (rationalCutoff N) (fieldHeight N) (parentV N) p Q r
def actualCells (N p Q r i k : ℕ) := cellPoints (mesh N) (rationalCutoff N) (fieldHeight N) (parentV N) p Q r i k
def actualBad (N p Q r : ℕ) := bad (mesh N) (rationalCutoff N) (fieldHeight N) (parentV N) p Q r
def actualBadChance (N p : ℕ) := badChance (mesh N) (rationalCutoff N) (fieldHeight N) (parentV N) p

structure ActualPopulation (N p : ℕ) : Prop where
  positive : 0<actualReference N p
  good : ∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),¬actualBad N p Q r →
    actualReference N p/2≤(actualPoints N p Q r).card ∧
      (actualPoints N p Q r).card≤(5/2:ℝ)*actualReference N p ∧
      ∀i∈range (mesh N),∀k∈range (mesh N),
        ((actualCells N p Q r i k).card:ℝ)≤262145*actualReference N p/(mesh N:ℝ)^2
  badMass : actualBadChance N p≤(4+(mesh N:ℝ)^4)*actualPaid N p/(actualReference N p)^2
  whole : originalMean (fieldHeight N) (fun Q r => ((actualPoints N p Q r).card:ℝ)^2)≤
    8*(actualReference N p)^2+2*actualPaid N p
  exceptional : originalMean (fieldHeight N)
    (fun Q r => if actualBad N p Q r then ((actualPoints N p Q r).card:ℝ)^2 else 0)≤
      (34+8*(mesh N:ℝ)^4)*actualPaid N p
  cells : originalMean (fieldHeight N)
      (fun Q r => ∑i∈range (mesh N),∑k∈range (mesh N),((actualCells N p Q r i k).card:ℝ)^2)≤
    2*(262144:ℝ)^2*(actualReference N p)^2/(mesh N:ℝ)^2+2*actualPaid N p

theorem actualFromRH (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p≤sourceUpper N → ActualPopulation N p := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (populationFromRH rh)
  filter_upwards [actualRanges,meshRanges,primeMargins,scaleTop.eventually_ge_atTop (4096*u0)] with N shapes mm pm up
  intro p pp bound
  obtain ⟨M32,V32,e64,short,X1,_,_,_,lower,upper,uy,yu,eq,_,_⟩ := shapes p pp bound
  obtain ⟨ra,rb⟩ := mm.2.2 (cofactorIndex N p) lower upper
  have large : u0≤cofactorIndex N p := by linarith only [up,lower]
  obtain ⟨positive,good,badMass,whole,exceptional,cells⟩ := valid _ large
    (rationalBits N) (mesh N) (fieldHeight N) (parentV N) p e64 mm.1 M32 V32 pm.1 pp short X1
    uy yu eq ra rb pm.2.1 pm.2.2
  exact ⟨positive,good,badMass,whole,exceptional,cells⟩

set_option maxHeartbeats 800000 in
theorem rationalLogDensity (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p≤sourceUpper N →
    -3*H N≤log (SmoothRatios.Ψ (rationalCutoff N) (cofactorTop N p)/(cofactorTop N p:ℝ)) := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  filter_upwards [actualRanges,geometry,scaleTop.eventually_ge_atTop (max 4400 (4096*u0)),
    lamTop.eventually_ge_atTop 530,timeTop.eventually_ge_atTop 1] with N shapes g scaleBig lamBig H1
  intro p pp bound
  obtain ⟨_,_,e64,_,_,_,_,_,low,hi,uy,yu,eq,_,_⟩ := shapes p pp bound
  let u := cofactorIndex N p
  let x := rootScale N
  have big : (4400:ℝ)≤x := (le_max_left _ _).trans scaleBig
  have low' : x≤4096*u := low
  have xp : 0<x := by linarith only [big]
  have up : 0<u := pos_of_mul_pos_right (xp.trans_le low') (by norm_num : (0:ℝ)≤4096)
  have Lpos : 0<TiltedPrimeBand.L u := log_pos (by change (1:ℝ)<8*u;linarith only [big,low'])
  have large : u0≤u := by
    have b := (le_max_right _ _).trans scaleBig
    change 4096*u0≤x at b
    linarith only [b,low']
  have nlog := rootIdentity g.1 g.2.1
  have xw : 8≤workScale N := by
    have h := mul_le_mul_of_nonneg_left H1 xp.le
    change x*1≤workScale N at h
    linarith only [h,big]
  have uLog : 8*u≤log (N:ℝ) := by
    rw [←nlog]
    have m := mul_le_mul_of_nonneg_left xw xp.le
    change x*8≤_ at m
    linarith only [m,show u≤x from hi]
  have l : TiltedPrimeBand.L u≤lam N := log_le_log (by positivity : (0:ℝ)<8*u) uLog
  have l' : log u≤lam N := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have LL : log (TiltedPrimeBand.L u)≤lam N := by
    have h := log_le_sub_one_of_pos Lpos
    linarith only [h,l]
  have hu : u*lam N≤H N := mul_le_mul_of_nonneg_right hi (zero_le_one.trans g.2.1)
  have first := mul_le_mul_of_nonneg_left l' up.le
  have second := mul_le_mul_of_nonneg_left LL up.le
  have third := mul_le_mul_of_nonneg_left lamBig up.le
  have h := valid u large (rationalBits N) e64 uy yu
  change |log (SmoothRatios.Ψ (rationalCutoff N) (exp (u*log (rationalCutoff N:ℝ)))/
    exp (u*log (rationalCutoff N:ℝ)))+u*log u|≤u*(530+log (TiltedPrimeBand.L u)) at h
  rw [←eq] at h
  linarith only [(abs_le.mp h).1,first,second,third,hu]

set_option maxHeartbeats 900000 in
theorem actualReferenceFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p≤sourceUpper N → exp (workScale N/100)≤actualReference N p := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [actualRanges,primeMargins,meshRanges,mainRanges,rationalLogDensity rh,geometry,
    scaleTop.eventually_ge_atTop (max 4400 (4096*u0)),timeTop.eventually_ge_atTop 1024] with
    N shapes pm meshInfo ranges densLog g xBig Hbig
  intro p pp bound
  obtain ⟨M32,V32,e64,_,X1,_,_,_,low,_,uy,yu,eq,shift,volume⟩ := shapes p pp bound
  let M := fieldHeight N
  let V := parentV N
  let y := rationalCutoff N
  let X := cofactorTop N p
  let u := cofactorIndex N p
  let A : ℝ := (nums y M V p).card
  let B : ℝ := (dens V).card
  let P := SmoothRatios.Ψ y X
  let m := actualReference N p
  have Mp : 0<(M:ℝ) := by dsimp only [M];exact_mod_cast (show 0<fieldHeight N by omega)
  have Vp : 0<(V:ℝ) := by dsimp only [V];exact_mod_cast (show 0<parentV N by omega)
  have Vl : 0<log (V:ℝ) := log_pos (by dsimp only [V];exact_mod_cast (show 1<parentV N by omega))
  have Xp : 0<(X:ℝ) := by dsimp only [X];exact_mod_cast (show 0<cofactorTop N p by omega)
  have Pp : 0<P := SmoothRatios.positive (by exact_mod_cast X1)
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have large : u0≤u := by
    have b := (le_max_right _ _).trans xBig
    change 4096*u0≤rootScale N at b
    change rootScale N≤4096*u at low
    linarith only [b,low]
  have ALo : P/8≤A := (valid _ large (rationalBits N) M V p e64 uy yu eq).1
  have J1 : (1:ℝ)≤mesh N := by exact_mod_cast (show 1≤mesh N from (by decide : 1≤2).trans meshInfo.1)
  have priceV : primePrice V≤(V:ℝ)/32 := pm.2.2.trans (div_le_div_of_nonneg_left Vp.le
    (by norm_num : (0:ℝ)<32) (by linarith only [J1] : (32:ℝ)≤32*mesh N))
  have BLo : (V:ℝ)/(8*log (V:ℝ))≤B := denominatorCount rh V32 priceV
  have Ap := (div_pos Pp (by norm_num : (0:ℝ)<8)).trans_le ALo
  have Bp := (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)).trans_le BLo
  have mp : 0<m := div_pos (mul_pos Ap Bp) Mp
  have a := log_le_log (div_pos Pp (by norm_num : (0:ℝ)<8)) ALo
  rw [log_div Pp.ne' (by norm_num)] at a
  have b := log_le_log (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)) BLo
  rw [log_div Vp.ne' (mul_pos (by norm_num : (0:ℝ)<8) Vl).ne',log_mul (by norm_num) Vl.ne'] at b
  have den := densLog p pp bound
  change -3*H N≤log (P/(X:ℝ)) at den
  rw [log_div Pp.ne' Xp.ne'] at den
  change log ((M:ℝ)*(V:ℝ)/(8*p))-log 2≤log (X:ℝ) at shift
  rw [log_div (mul_pos Mp Vp).ne' (mul_pos (by norm_num : (0:ℝ)<8) ppos).ne',
    log_mul Mp.ne' Vp.ne',log_mul (by norm_num) ppos.ne'] at shift
  have logForm : log m=log A+log B-log (M:ℝ) := by
    change log (A*B/(M:ℝ))=_
    rw [log_div (mul_pos Ap Bp).ne' Mp.ne',log_mul Ap.ne' Bp.ne']
  have lv : log (log (V:ℝ))≤lam N := by
    have h : log (V:ℝ)≤(9/20:ℝ)*workScale N := ranges.2.2.2.1
    have d1 : 1≤rootScale N := Real.one_le_rpow g.1 (by norm_num)
    have Wp : 0<workScale N := mul_pos (zero_lt_one.trans_le d1) (by linarith only [Hbig])
    have l := rootIdentity g.1 g.2.1
    have mm := mul_le_mul_of_nonneg_right d1 Wp.le
    rw [l,one_mul] at mm
    exact log_le_log Vl (by linarith only [mm,h,Wp])
  have lH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans g.2.1)
    (Real.one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3))
  have c8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have c2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have room : 4400*H N≤workScale N := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans xBig) (by linarith only [Hbig])
  have lg : workScale N/100≤log m := by
    linarith only [a,b,den,shift,logForm,lv,lH,c8,c2,volume,room,Hbig]
  simpa only [exp_log mp] using exp_le_exp.mpr lg

set_option maxHeartbeats 900000 in
theorem actualRelativeError (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p≤sourceUpper N →
      actualPaid N p/(actualReference N p)^2≤exp (-workScale N/125) := by
  filter_upwards [actualRanges,actualReferenceFloor rh,primeMargins,mainRanges,geometry,
    scaleTop.eventually_ge_atTop 4400,lamTop.eventually_ge_atTop 4230,workTop.eventually_ge_atTop 1024] with
    N shapes ref pm ranges g xBig lBig Wbig
  intro p pp bound
  obtain ⟨M32,V32,_,_,X1,TM,_,_,_,_,_,_,_,_,_⟩ := shapes p pp bound
  let M := fieldHeight N
  let V := parentV N
  let X := cofactorTop N p
  let T := X*V
  let m := actualReference N p
  let W := workScale N
  let F := 4224*log (M:ℝ)*(T.size:ℝ)
  have mpos : 0<m := (exp_pos _).trans_le (ref p pp bound)
  have Tp : 0<T := Nat.mul_pos (by dsimp only [X];omega) (by dsimp only [V];omega)
  have Tl : (T.size:ℝ)≤6*W := by
    have sz := logSize Tp
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ)≤(M:ℝ)^2 by dsimp only [T,X,M,V];exact_mod_cast TM)
    have top : log (M:ℝ)≤(5/4:ℝ)*W := ranges.2.2.2.2.2.1
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [sz,h,top,Wbig]
  have Ml : 0<log (M:ℝ) := by
    change 0<log (fieldHeight N:ℝ)
    linarith only [ranges.2.2.2.2.1,Wbig]
  have Wp : 0<W := by linarith only [Wbig]
  have Mlog : log (log (M:ℝ))≤lam N := by
    have t : log (M:ℝ)≤(5/4:ℝ)*W := ranges.2.2.2.2.2.1
    have r := mul_le_mul_of_nonneg_right xBig Wp.le
    change 4400*W≤rootScale N*workScale N at r
    rw [rootIdentity g.1 g.2.1] at r
    exact log_le_log Ml (by linarith only [r,t,Wp])
  have TWlog : log (T.size:ℝ)≤5+lam N := by
    have r := mul_le_mul_of_nonneg_right xBig Wp.le
    change 4400*W≤rootScale N*workScale N at r
    rw [rootIdentity g.1 g.2.1] at r
    have Tsp : 0<(T.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr Tp)
    have tz := log_le_log Tsp (show (T.size:ℝ)≤6*log (N:ℝ) by linarith only [r,Tl,Wp])
    have ln : 0<log (N:ℝ) := by linarith only [r,Wp]
    rw [log_mul (by norm_num) ln.ne'] at tz
    change log (T.size:ℝ)≤log 6+lam N at tz
    linarith only [tz,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have Fp : 0<F := mul_pos (mul_pos (by norm_num) Ml) (Nat.cast_pos.mpr (Nat.size_pos.mpr Tp))
  have Fl : log F≤W/500 := by
    dsimp only [F]
    rw [log_mul (mul_pos (by norm_num) Ml).ne' (Nat.cast_pos.mpr (Nat.size_pos.mpr Tp)).ne',
      log_mul (by norm_num) Ml.ne']
    have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4224)
    have lh : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans g.2.1)
      (Real.one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3))
    have s := mul_le_mul_of_nonneg_right xBig (zero_le_one.trans (g.2.1.trans lh))
    change 4400*H N≤W at s
    linarith only [a,lBig,Mlog,TWlog,lh,s]
  have Fb : F≤exp (W/500) := by simpa only [exp_log Fp] using exp_le_exp.mpr Fl
  have init := relativeErrorFromRH rh M32 mpos pm.2.1 TM
  change actualPaid N p/m^2≤F/m at init
  refine init.trans ((div_le_div₀ (exp_pos _).le Fb (exp_pos _) (ref p pp bound)).trans_eq ?_)
  rw [←exp_sub]
  congr 1
  ring

set_option maxHeartbeats 900000 in
theorem fifthSourceOriginalLaw (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p≤sourceUpper N →
    let m := actualReference N p
    let W := workScale N
    let j := mesh N
    ActualPopulation N p ∧ exp (W/100)≤m ∧ actualBadChance N p≤exp (-W/200) ∧
    originalMean (fieldHeight N) (fun Q r => ((actualPoints N p Q r).card:ℝ)^2)≤10*m^2 ∧
    originalMean (fieldHeight N) (fun Q r => if actualBad N p Q r then ((actualPoints N p Q r).card:ℝ)^2 else 0)≤
      m^2*exp (-W/200) ∧
    originalMean (fieldHeight N)
        (fun Q r => ∑i∈range j,∑k∈range j,((actualCells N p Q r i k).card:ℝ)^2)≤
      (2*(262144:ℝ)^2+2)*m^2/(j:ℝ)^2 := by
  filter_upwards [actualFromRH rh,actualReferenceFloor rh,actualRelativeError rh,meshRanges,
    workTop.eventually_ge_atTop 100000] with N pop ref debt mb big
  intro p pp bound m W j
  have a := pop p pp bound
  have b := ref p pp bound
  have d := debt p pp bound
  have mp := a.positive
  have W0 : 0≤W := by linarith only [big]
  have j1 : (1:ℝ)≤j := by dsimp only [j];exact_mod_cast (show 1≤mesh N from (by decide : 1≤2).trans mb.1)
  have jp := zero_lt_one.trans_le j1
  have jq : (1:ℝ)≤(j:ℝ)^4 := one_le_pow₀ (n := 4) j1
  have logFactor : log (42*(j:ℝ)^4)≤W/500 := by
    rw [log_mul (by norm_num) (pow_pos jp _).ne',log_pow,Nat.cast_ofNat]
    have q := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<42)
    linarith only [q,big,mb.2.1]
  have f : 42*(j:ℝ)^4*exp (-W/125)≤exp (-W/200) := by
    have le := exp_le_exp.mpr logFactor
    rw [exp_log (mul_pos (by norm_num) (pow_pos jp 4))] at le
    apply (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith only [W0]
  have d' : actualPaid N p≤exp (-W/125)*m^2 := (div_le_iff₀ (sq_pos_of_pos mp)).mp d
  have paid : actualPaid N p≤m^2 := d'.trans (mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (by linarith only [W0])))
  have paidCell : actualPaid N p≤m^2/(j:ℝ)^2 := by
    have tj : log ((j:ℝ)^2)≤W/125 := by
      rw [log_pow,Nat.cast_ofNat]
      linarith only [mb.2.1,W0]
    have upper := exp_le_exp.mpr tj
    rw [exp_log (pow_pos jp 2)] at upper
    have top : exp (-W/125)≤1/(j:ℝ)^2 := by
      rw [show -W/125=-(W/125) by ring,exp_neg,←one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos jp 2) upper
    exact d'.trans ((mul_le_mul_of_nonneg_right top (sq_nonneg m)).trans_eq (by ring))
  have bad : actualBadChance N p≤exp (-W/200) := by
    have h := mul_le_mul_of_nonneg_left d (show 0≤4+(j:ℝ)^4 by positivity)
    have k : (4+(j:ℝ)^4)*exp (-W/125)≤42*(j:ℝ)^4*exp (-W/125) :=
      mul_le_mul_of_nonneg_right (by linarith only [jq]) (exp_pos _).le
    exact a.badMass.trans ((show (4+(j:ℝ)^4)*actualPaid N p/(actualReference N p)^2=
      (4+(j:ℝ)^4)*(actualPaid N p/(actualReference N p)^2) by ring).le.trans (h.trans (k.trans f)))
  have exceptional : originalMean (fieldHeight N)
      (fun Q r => if actualBad N p Q r then ((actualPoints N p Q r).card:ℝ)^2 else 0)≤m^2*exp (-W/200) := by
    apply a.exceptional.trans
    have z := mul_le_mul d' (show 34+8*(j:ℝ)^4≤42*(j:ℝ)^4 by linarith only [jq])
      (by positivity : (0:ℝ)≤34+8*(j:ℝ)^4) (by positivity : (0:ℝ)≤exp (-W/125)*m^2)
    have q := mul_le_mul_of_nonneg_left f (sq_nonneg m)
    linarith only [z,q]
  refine ⟨a,b,bad,a.whole.trans (by linarith only [paid]),exceptional,a.cells.trans ?_⟩
  change 2*(262144:ℝ)^2*m^2/(j:ℝ)^2+2*actualPaid N p≤(2*(262144:ℝ)^2+2)*m^2/(j:ℝ)^2
  exact (add_le_add_right (mul_le_mul_of_nonneg_left paidCell (by norm_num : (0:ℝ)≤2)) _).trans_eq (by ring)

def windowUpperBits (N : ℕ) := 25*topBits N/36
def normTargetBits (N : ℕ) := (N.size-1)/2-2
def windowPrimeCount (N : ℕ) : ℕ := ⌈(1+1/(N.size.size:ℝ))*(25/55)*(normTargetBits N:ℝ)/windowUpperBits N⌉₊
def windowCentre (N : ℕ) : ℕ := ⌊(25/55:ℝ)*(normTargetBits N:ℝ)/windowPrimeCount N⌋₊
def windowRadius (N : ℕ) := windowUpperBits N/(N.size.size)^2
def printedWindow (N p : ℕ) : Prop :=
  p.Prime ∧ ∃s : ℕ,s∈Icc (windowCentre N-windowRadius N) (windowCentre N+windowRadius N) ∧
     p∈Ioc (2^(s-1)) (2^s)

theorem upperWindowArithmetic {a b k e : ℝ} (b2 : 2≤b) (eP : 0<e) (kP : 0<k)
    (h : (1+1/b)*a/e≤k) : a/k+e/b^2≤e := by
  have bp : 0<b := by linarith only [b2]
  have ep : 0<1+1/b := by positivity
  have u : a/k≤e/(1+1/b) := (div_le_div_iff₀ kP ep).mpr (by
    have g := (div_le_iff₀ eP).mp h
    linarith only [g,show (1+1/b)*a=a*(1+1/b) by ring,show k*e=e*k by ring])
  have bp1 : 0<b+1 := by positivity
  have bb : b+1≤b^2 := by nlinarith only [b2,sq_nonneg (b-2)]
  have v := div_le_div_of_nonneg_left eP.le bp1 bb
  have i : e/(1+1/b)=e-e/(b+1) := by field_simp [bp.ne',bp1.ne'] <;> ring
  linarith only [u,v,i]

theorem actualWindowCap : ∀ᶠ N : ℕ in atTop,∀p : ℕ,printedWindow N p → p≤sourceUpper N := by
  filter_upwards [mainRanges,workTop.eventually_ge_atTop 1024,InputDegreeScale.sizeTop.eventually_ge_atTop 9] with N g Wbig size
  intro p hp
  obtain ⟨_,s,hs,hp⟩ := hp
  let b : ℝ := N.size.size
  let e : ℝ := windowUpperBits N
  let a : ℝ := (25/55:ℝ)*normTargetBits N
  let k : ℝ := windowPrimeCount N
  have b2 : 2≤b := by
    have h : 1<N.size.size := Nat.lt_size.mpr (by omega : 2^1≤N.size)
    dsimp only [b]
    exact_mod_cast (show 2≤N.size.size by omega)
  have ap : 0<a := mul_pos (by norm_num) (Nat.cast_pos.mpr (by unfold normTargetBits;omega))
  have eP : 0<e := by
    have t := g.1
    have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (topBits N))
    have big : (2:ℝ)≤topBits N := by linarith only [t,l,Wbig]
    have big' : 2≤topBits N := by exact_mod_cast big
    exact Nat.cast_pos.mpr (by unfold windowUpperBits;omega)
  have kl : (1+1/b)*a/e≤k := by
    dsimp only [b,a,e,k,windowPrimeCount]
    simpa only [mul_assoc] using Nat.le_ceil ((1+1/(N.size.size:ℝ))*(25/55)*(normTargetBits N:ℝ)/windowUpperBits N)
  have bp : 0<b := by linarith only [b2]
  have kp : 0<k := (div_pos (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one bp.le)) ap) eP).trans_le kl
  have c : (windowCentre N:ℝ)≤a/k := Nat.floor_le (div_nonneg ap.le kp.le)
  have w : (windowRadius N:ℝ)≤e/b^2 := (le_div_iff₀ (pow_pos (by linarith only [b2] : 0<b) 2)).mpr (by
    dsimp only [e,b,windowRadius];exact_mod_cast Nat.div_mul_le_self (windowUpperBits N) ((N.size.size)^2))
  have top := upperWindowArithmetic b2 eP kp kl
  have bound : windowCentre N+windowRadius N≤windowUpperBits N := by
    have f : (windowCentre N:ℝ)+windowRadius N≤e := by linarith only [top,c,w]
    dsimp only [e] at f
    exact_mod_cast f
  exact (mem_Ioc.mp hp).2.trans (Nat.pow_le_pow_right (by decide : 0<2) ((mem_Icc.mp hs).2.trans bound))

theorem printedWindowOriginalLaw (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,printedWindow N p →
    let m := actualReference N p
    let W := workScale N
    let j := mesh N
    ActualPopulation N p ∧ exp (W/100)≤m ∧ actualBadChance N p≤exp (-W/200) ∧
    originalMean (fieldHeight N) (fun Q r => ((actualPoints N p Q r).card:ℝ)^2)≤10*m^2 ∧
    originalMean (fieldHeight N) (fun Q r => if actualBad N p Q r then ((actualPoints N p Q r).card:ℝ)^2 else 0)≤
      m^2*exp (-W/200) ∧
    originalMean (fieldHeight N)
        (fun Q r => ∑i∈range j,∑k∈range j,((actualCells N p Q r i k).card:ℝ)^2)≤
      (2*(262144:ℝ)^2+2)*m^2/(j:ℝ)^2 := by
  filter_upwards [fifthSourceOriginalLaw rh,actualWindowCap] with N h cap
  exact fun p w => h p w.1 (cap p w)

end ActualInputs

end FifthOwnRationalPopulation
#print axioms FifthOwnRationalPopulation.wholeEnergy
#print axioms FifthOwnRationalPopulation.gridEnergy
#print axioms FifthOwnRationalPopulation.populationFromRH
#print axioms FifthOwnRationalPopulation.actualFromRH
#print axioms FifthOwnRationalPopulation.fifthSourceOriginalLaw
#print axioms FifthOwnRationalPopulation.printedWindowOriginalLaw
