module

public import HasseSmoothCentres
public import HasseFrequencyTail
public import PrimeProductLower

@[expose] public section

/-! Astra 6.2. From a twisted von Mangoldt bound to an exceptional-set
bound for the actual odd smooth integers in all Hasse intervals of a band. -/
noncomputable section
namespace HassePrimeSupply
open Finset CyclicPrimeWindow PrimeFrequencyWeights PrimeIntervalSupply RoundedPrimePhases
open PrimePowerRemoval PrimeLogTransform PrimeCharacteristic PrimeIntervalCount
open HasseOffsetEnergy HasseSmoothCentres
open scoped BigOperators Classical

theorem finite (M : ℕ+) (m k t l u y : ℕ) (band : Finset ℕ) {X L b w W : ℝ}
    (x₁ : 1≤X) (lp : 1<L) (wp : 0<w) (wz : 0≤W)
    (centre : (k:ℝ)*b=Real.log X) (even : Even k) (two : 2≤k)
    (mp : 0<m) (hm : m≤(M:ℕ)) (tp : 0<t) (cut : 2*Real.pi*(t:ℝ)≤L) (lpos : 0<l) (lu : l≤u)
    (minPrime : 2≤Real.exp (b-w)) (maximum : Real.exp (b+w)<(y:ℝ)+1)
    (place : ∀p∈band,X≤(p:ℝ) ∧ (p:ℝ)≤2*X) :
    let a := ⌊Real.exp (b-w)⌋₊
    let c := ⌊Real.exp (b+w)⌋₊
    let e := (4*(W+(Nat.log 2 c:ℕ)*Real.log c)*PrimeAbel.recip a+3/(a:ℝ))/(2*w)
    let h := (m:ℝ)/(M:ℕ)
    let δ := stride M L
    let scale := fun v : ℕ => 2*Real.pi*(v:ℝ)/L
    let E := e+scale u*δ*(1+e)
    let B := (1/(w*scale l)+E)^k
    let fail := band.filter (fun p => ((orders y p).card:ℝ)*(k.factorial:ℝ)*((b+w)/(2*w))^k<h*X/4)
    (∀ξ : ℝ,|ξ|≤scale u → ∀n∈Icc a c,‖partialSum (mangoldt ξ) n-main ξ n‖≤W*Real.sqrt n) →
    16*X*δ≤1 → (k:ℝ)*(w+δ)+1+(m:ℝ)*δ≤(M:ℕ)*δ → ((m:ℝ)+k)*δ≤1/(16*Real.sqrt X) →
    ((2*l+1:ℕ):ℝ)*h*((k:ℝ)*E*(1+E)^(k-1))+
      (h*(1/w)^k)*((L/(2*Real.pi))^2*(2/(t:ℝ)))+h/8+
      (1+e)^k*((M:ℕ)/(2*(m:ℝ)*u))≤h/2 →
    (fail.card:ℝ)*h≤1024*X*L*B^2 := by
  intro a c e h δ scale E B fail source mesh room width budget
  let S := primes a c
  let n := fun p : S => (rounded δ (Real.log (p:ℕ)-b):G M)
  let P := spectrum (logWeight w) n
  let A := block M m
  let J := low M l
  let Q := low M u
  have Lpos := zero_lt_one.trans lp
  have dp : 0<δ := div_pos Lpos (Nat.cast_pos.mpr M.pos)
  have period : (M:ℕ)*δ=L := by dsimp [δ,stride];field_simp
  have ap : A.Nonempty := card_pos.mp (by rwa [show A.card=m from blockCard hm])
  have hz : coefficient A 0=h := by rw [coeffZero ap,blockCard hm]
  have hp : 0<h := div_pos (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr M.pos)
  obtain ⟨pr,sm,odd,bw,sz,wn,ez,est⟩ := PrimeProductLower.windowData y wp wz minPrime maximum (scale u) source
  obtain ⟨ep,vle,upper,approx,med⟩ := roundedEstimates M k l u (logWeight w) (fun p:S => Real.log (p:ℕ)-b) wn Lpos wp ez lpos est
  change 0≤E at ep
  change 1+e≤1+E at vle
  have nest : J⊆Q := fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans lu⟩
  have base : (0:G M)∈J := by simp [J,low,distance]
  have outerSet : univ\Q=high M u := by ext j;simp [Q,low,high]
  have bnd (j) (hj : j∈Q\J) : ‖P j‖^k≤B := by
    obtain ⟨hq,hj⟩ := mem_sdiff.mp hj
    exact med j (lt_of_not_ge (fun v => hj (mem_filter.mpr ⟨mem_univ _,v⟩))) (mem_filter.mp hq).2
  have ll : (J.card:ℝ)≤(2*l+1:ℕ) := by exact_mod_cast lowCard M l
  have err : 0≤(k:ℝ)*E*(1+E)^(k-1) := by positivity
  have lc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ll hp.le) err
  have modeled := mul_le_mul_of_nonneg_left (HasseFrequencyTail.cost (M:=M) J Lpos tp cut)
    (show 0≤h*(1/w)^k by positivity)
  have hi := mul_le_mul_of_nonneg_left (PrimeWindowTail.high mp hm u (lpos.trans_le lu)) (show 0≤(1+e)^k by positivity)
  change (1+e)^k*(∑j∈high M u,coefficient A j)≤_ at hi
  have res := HasseCentreFibres.count x₁ dp (lp.trans_eq period.symm) mesh ap (Q\J) P k
    (t:=h/8) (by positivity) bnd fail (fun p hp => place p (mem_filter.mp hp).1) (by
      intro p hfail z hmemb
      by_contra! good
      obtain ⟨inBand,deficient⟩ := mem_filter.mp hfail
      obtain ⟨pl,pu⟩ := place p inBand
      have phys := HasseCentreFibres.range x₁ dp pl pu hmemb
      have mass := HasseOffsetSpectrum.translated ap J Q nest base (logWeight w) n Lpos wp (z:ℤ)
        (by exact_mod_cast phys) even two (V:=1+E) (E:=E) (H:=(1+e)^k) (t:=h/8) (by linarith only [ep])
        (fun j hj => approx j ((mem_filter.mp hj).2.trans lu)) (fun j _ => (upper j).trans vle)
        (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (upper j) k) (by simpa only [Int.cast_natCast] using good)
      rw [hz,outerSet] at mass
      have ready := mass ((add_le_add (add_le_add_left (add_le_add lc modeled) (h/8)) hi).trans budget)
      have work := HasseSmoothCentres.supply (M:=M) (y:=y) x₁ dp pl pu hmemb pr sm odd wp bw centre sz room width
        (by simpa only [Int.cast_natCast] using ready)
      exact (not_lt_of_ge work) deficient)
  rw [hz] at res
  have den : 0<16*X*δ := by positivity
  have res' := mul_le_mul_of_nonneg_right res den.le
  rw [show (fail.card:ℝ)/(16*X*δ)*(h/8)^2*(16*X*δ)=(fail.card:ℝ)*h^2/64 by field_simp <;> ring] at res'
  have fact : (fail.card:ℝ)*h*h≤1024*X*L*B^2*h := by
    rw [←period]
    nlinarith only [res']
  exact (mul_le_mul_iff_left₀ hp).mp fact

end HassePrimeSupply
#print axioms HassePrimeSupply.finite
