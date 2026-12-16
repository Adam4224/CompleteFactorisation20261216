module

public import PrimeWindowLower
public import PrimeWindowTail
public import RoundedProductSupport

@[expose] public section

/-! Astra 6.2. Apply the prime characteristic-function estimate to
integer logarithm bins, sum the actual cyclic spectrum, and count distinct
smooth numbers in the prescribed interval. -/
noncomputable section
namespace PrimeIntervalSupply
open Finset Complex CyclicPrimeWindow PrimeFrequencyWeights PrimeWindowTail RoundedPrimePhases
open RoundedProductSupport PrimeWindowLower PrimeTupleProducts
open scoped BigOperators Classical

def rep {M : ℕ+} (j : G M) : ℤ :=
  if 2*j.val≤(M:ℕ) then (j.val:ℤ) else (j.val:ℤ)-(M:ℕ)
theorem castRep {M : ℕ+} (j : G M) : (rep j:G M)=j := by
  unfold rep;split <;> push_cast <;> simp [ZMod.natCast_zmod_val,ZMod.natCast_self]
theorem mag {M : ℕ+} (j : G M) : |rep j|=(distance j:ℤ) := by
  have h := ZMod.val_lt j
  unfold rep distance
  split
  next yes =>
    rw [min_eq_left (by omega),_root_.abs_of_nonneg (Int.natCast_nonneg _)]
  next no =>
    have v : (j.val:ℤ)≤(M:ℕ) := by exact_mod_cast h.le
    rw [min_eq_right (by omega),Nat.cast_sub h.le,_root_.abs_of_nonpos (sub_nonpos.mpr v)]
    ring

def low (M : ℕ+) (t : ℕ) := univ.filter (fun j : G M => distance j≤t)
def high (M : ℕ+) (t : ℕ) := univ.filter (fun j : G M => t<distance j)
theorem lowCard (M : ℕ+) (t : ℕ) : (low M t).card≤2*t+1 := by
  have inS (j) (hj : j∈low M t) : rep j∈Icc (-(t:ℤ)) (t:ℤ) := by
    rw [mem_Icc,←abs_le,mag];exact_mod_cast (mem_filter.mp hj).2
  have b := card_le_card_of_injOn (@rep M) inS (fun a _ b _ eq => by
    simpa only [castRep] using congrArg (fun n : ℤ => (n:G M)) eq)
  apply b.trans
  rw [Int.card_Icc,show (t:ℤ)+1-(-(t:ℤ))=((2*t+1:ℕ):ℤ) by push_cast;ring]
  simp

def sinc (t : ℝ) : ℝ := if t=0 then 1 else Real.sin t/t
theorem sincBound (t : ℝ) : |sinc t|≤1 := by
  unfold sinc
  split
  · norm_num
  next ne =>
    rw [abs_div,div_le_one (_root_.abs_pos.mpr ne)]
    exact absSin t
theorem sincFall (t : ℝ) (ne : t≠0) : |sinc t|≤1/|t| := by
  rw [sinc,if_neg ne,abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (_root_.abs_nonneg t)

theorem frequencyMag {M : ℕ+} (j : G M) {L : ℝ} (lp : 0<L) :
    |frequency (rep j) L|=2*Real.pi*(distance j:ℝ)/L := by
  unfold frequency;rw [abs_div,abs_mul,_root_.abs_of_pos lp,_root_.abs_of_pos (by positivity : 0<2*Real.pi)]
  have h : |(rep j:ℝ)|=(distance j:ℝ) := by exact_mod_cast mag j
  rw [h]

variable {ι : Type*} [Fintype ι]
theorem roundedEstimates (M : ℕ+) (k l u : ℕ) (a t : ι→ℝ) (nz : ∀i,0≤a i)
    {L w e : ℝ} (lp : 0<L) (wp : 0<w) (ez : 0≤e) (lpos : 0<l) :
    let scale := fun h : ℕ => 2*Real.pi*(h:ℝ)/L
    let δ := stride M L
    let n := fun i => (rounded δ (t i):G M)
    let E := e+scale u*δ*(1+e)
    let B := (1/(w*scale l)+E)^k
    let Z := spectrum a n
    let f := fun j : G M => frequency (rep j) L
    (∀ξ : ℝ, |ξ|≤scale u → ‖(∑i,(a i:ℂ)*wave (ξ*t i))-(sinc (w*ξ):ℂ)‖≤e) →
    0≤E ∧ 1+e≤1+E ∧ (∀j,‖Z j‖≤1+e) ∧
    (∀j,distance j≤u → ‖Z j-(sinc (w*f j):ℂ)‖≤E) ∧
    (∀j,l<distance j → distance j≤u → ‖Z j‖^k≤B) := by
  intro scale δ n E B Z f estimate
  have dp : 0<δ := div_pos lp (Nat.cast_pos.mpr M.pos)
  have psc (i : ℕ) : 0≤scale i := by dsimp [scale];positivity
  have inc {i j : ℕ} (le : i≤j) : scale i≤scale j := by
    dsimp only [scale];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity)) lp.le
  have sp : 0<scale l := by dsimp only [scale];positivity
  have allz := sum_nonneg (s := univ) (fun i _ => nz i)
  have all : (∑i,a i)≤1+e := by
    have val := estimate 0 (by simpa using psc u)
    simp only [zero_mul,mul_zero,wave,Complex.ofReal_zero,Complex.exp_zero,mul_one,
      sinc,if_pos rfl,Complex.ofReal_one,←Complex.ofReal_sum,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at val
    simp only [if_true] at val
    linarith only [(abs_le.mp val).2]
  have Epos : 0≤E := by dsimp only [E];positivity
  let model := fun j => sinc (w*f j)
  have ξmag (j : G M) : |f j|=scale (distance j) := frequencyMag j lp
  have estimate' (j : G M) (hj : distance j≤u) : ‖Z j-(model j:ℂ)‖≤E := by
    have jf : |f j|≤scale u := (ξmag j).le.trans (inc hj)
    have r := sumRounding M lp a t nz (rep j)
    rw [castRep] at r
    have s := estimate (f j) jf
    apply (norm_sub_le_norm_sub_add_norm_sub (Z j) (∑i,(a i:ℂ)*wave (f j*t i)) (model j:ℂ)).trans
    apply (add_le_add r s).trans
    have v := mul_le_mul (mul_le_mul_of_nonneg_right jf dp.le) all allz (mul_nonneg (psc u) dp.le)
    dsimp only [E];linarith only [v]
  have absZ (j : G M) : ‖Z j‖≤1+e := by
    have x := norm_sum_le univ (fun i => (a i:ℂ)*char M (j*n i))
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,normChar,mul_one,
      _root_.abs_of_nonneg (nz _)] at x
    exact x.trans all
  have basic : 1+e≤1+E := by dsimp only [E];linarith only [mul_nonneg (mul_nonneg (psc u) dp.le) (by linarith : 0≤1+e)]
  refine ⟨Epos,basic,absZ,estimate',?_⟩
  intro j lo hi
  have pos : 0<w*|f j| := mul_pos wp (sp.trans_le ((inc lo.le).trans_eq (ξmag j).symm))
  have neq : w*f j≠0 := mul_ne_zero wp.ne' (_root_.abs_pos.mp (pos_of_mul_pos_right pos wp.le))
  have b := sincFall (w*f j) neq
  rw [abs_mul,_root_.abs_of_pos wp] at b
  have s := (norm_sub_le_norm_sub_add_norm_sub (Z j) (model j:ℂ) 0)
  simp only [sub_zero,Complex.norm_real,Real.norm_eq_abs] at s
  have q := one_div_le_one_div_of_le (mul_pos wp sp) (mul_le_mul_of_nonneg_left ((inc lo.le).trans_eq (ξmag j).symm) wp.le)
  apply pow_le_pow_left₀ (norm_nonneg _) _ k
  exact (s.trans (add_le_add (estimate' j hi) (b.trans q))).trans_eq (add_comm _ _)

theorem realMass (M : ℕ+) (m k l u : ℕ) (mp : 0<m) (hm : m≤(M:ℕ)) (even : Even k)
    (up : 0<u) (lu : l≤u) (a t : ι→ℝ) (nz : ∀i,0≤a i) {L w e : ℝ} (lp : 0<L) (wp : 0<w) (ez : 0≤e)
    (lpos : 0<l) :
    let scale := fun h : ℕ => 2*Real.pi*(h:ℝ)/L
    let δ := stride M L
    let n := fun i => (rounded δ (t i):G M)
    let E := e+scale u*δ*(1+e)
    let B := (1/(w*scale l)+E)^k
    let H := (1+e)^k
    (∀ξ : ℝ, |ξ|≤scale u → ‖(∑i,(a i:ℂ)*wave (ξ*t i))-(sinc (w*ξ):ℂ)‖≤e) →
    ((2*l+1:ℕ):ℝ)*((m:ℝ)/(M:ℕ))*((k:ℝ)*E*(1+E)^(k-1))+B+H*((M:ℕ)/(2*(m:ℝ)*u))≤
      ((m:ℝ)/(M:ℕ))/2 →
    ((m:ℝ)/(M:ℕ))/2≤weightedTuples (block M m) a n k := by
  intro scale δ n E B H estimate budget
  let A := block M m
  have ap : A.Nonempty := card_pos.mp (by rwa [show A.card=m from blockCard hm])
  have hz : coefficient A 0=(m:ℝ)/(M:ℕ) := by rw [coeffZero ap,blockCard hm]
  let f := fun j : G M => frequency (rep j) L
  let model := fun j => sinc (w*f j)
  obtain ⟨Epos,basic,absZ,approx,mid⟩ := roundedEstimates M k l u a t nz lp wp ez lpos estimate
  change 0≤E at Epos
  change 1+e≤1+E at basic
  have sp : 0<scale l := by dsimp only [scale];positivity
  have base : (0:G M)∈low M l := by simp [low,distance]
  have shape0 : model 0=1 := by simp [model,f,rep,frequency,sinc]
  have bpos : 0≤B := pow_nonneg (add_nonneg (one_div_nonneg.mpr (mul_pos wp sp).le) Epos) _
  have hpos : 0≤H := pow_nonneg (by positivity) _
  have x := spectralMass ap a n k even (low M l) (high M u) base model shape0
    (V := 1+E) (E := E) (B := B) (U := H) (by linarith) Epos bpos hpos
    (fun j hj => approx j ((mem_filter.mp hj).2.trans lu)) (fun j _ => (absZ j).trans basic)
    (fun j _ => (sincBound _).trans (by linarith))
    (fun j left right => by
      have lo : l<distance j := lt_of_not_ge (fun h => left (mem_filter.mpr ⟨mem_univ _,h⟩))
      have hi : distance j≤u := le_of_not_gt (fun h => right (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact mid j lo hi)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (absZ j) k)
  have tbound := PrimeWindowTail.high mp hm u up
  have ll : ((low M l).card:ℝ)≤(2*l+1:ℕ) := by exact_mod_cast lowCard M l
  have err : 0≤(k:ℝ)*E*(1+E)^(k-1) := by positivity
  have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ll (coeffNonneg A 0)) err
  have tail := mul_le_mul_of_nonneg_left tbound hpos
  change H*(∑j∈high M u,coefficient A j)≤_ at tail
  rw [hz] at x le
  linarith only [x,le,tail,budget]

end PrimeIntervalSupply
#print axioms PrimeIntervalSupply.realMass
