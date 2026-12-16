module

public import PrimeStripTransfer

@[expose] public section

/-! Astra 6.2. A bound on the pole-cleared logarithmic derivative gives both finite recognition counts. -/
noncomputable section
namespace RecognitionFromStrip
open Finset PrimeIntervalCount HasseSmoothCentres RoundedPrimePhases
open scoped Classical BigOperators

theorem allCentres {C : ℝ} (cz : 0≤C) (src : PrincipalStrip.Source C) (M : ℕ+) (m k l u y : ℕ) {X r b w L : ℝ} (xp : 0<X) (wp : 0<w)
    (lp : 0<L) (center : (k:ℝ)*b=Real.log X) (even : Even k)
    (mp : 0<m) (mM : m≤(M:ℕ)) (lpos : 0<l) (lu : l≤u)
    (minPrime : 2≤Real.exp (b-w)) (maximum : Real.exp (b+w)<(y:ℝ)+1) :
    let a := ⌊Real.exp (b-w)⌋₊
    let c := ⌊Real.exp (b+w)⌋₊
    let W := PrimeStripTransfer.W C (2*Real.pi*(u:ℝ)/L) c
    let W' := W+(Nat.log 2 c:ℕ)*Real.log c
    let e := (4*W'*PrimeAbel.recip a+3/(a:ℝ))/(2*w)
    let δ := stride M L
    let scale := fun h : ℕ => 2*Real.pi*(h:ℝ)/L
    let E := e+scale u*δ*(1+e)
    (k:ℝ)*(w+δ)+(m:ℝ)*δ≤(M:ℕ)*δ → ((m:ℝ)+k)*δ≤r →
    ((2*l+1:ℕ):ℝ)*((m:ℝ)/(M:ℕ))*((k:ℝ)*E*(1+E)^(k-1))+(1/(w*scale l)+E)^k+
       (1+e)^k*((M:ℕ)/(2*(m:ℝ)*u))≤((m:ℝ)/(M:ℕ))/2 →
    ((m:ℝ)/(M:ℕ))/2*(X*Real.exp (-r))≤(integers y X r).card*(k.factorial:ℝ)*((b+w)/(2*w))^k := by
  intro a c W W' e δ scale E room width budget
  have ap : 0<a := by
    have q : (2:ℕ)≤a := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by exact_mod_cast minPrime)
    omega
  have pos : 0≤scale u := by dsimp [scale];positivity
  have wz := PrimeStripTransfer.Wnonneg cz pos c
  exact PrimeProductLower.lower M m k l u y xp wp lp wz center even mp mM lpos lu minPrime maximum
    (fun ξ ht n hn => PrimeStripTransfer.bandOfSource cz src ap ht hn) room width budget

theorem hasseCentres {C : ℝ} (cz : 0≤C) (src : PrincipalStrip.Source C) (M : ℕ+) (m k t l u y : ℕ) (band : Finset ℕ) {X L b w : ℝ}
    (x₁ : 1≤X) (lp : 1<L) (wp : 0<w)
    (centre : (k:ℝ)*b=Real.log X) (even : Even k) (two : 2≤k)
    (mp : 0<m) (hm : m≤(M:ℕ)) (tp : 0<t) (cut : 2*Real.pi*(t:ℝ)≤L) (lpos : 0<l) (lu : l≤u)
    (minPrime : 2≤Real.exp (b-w)) (maximum : Real.exp (b+w)<(y:ℝ)+1)
    (place : ∀p∈band,X≤(p:ℝ) ∧ (p:ℝ)≤2*X) :
    let a := ⌊Real.exp (b-w)⌋₊
    let c := ⌊Real.exp (b+w)⌋₊
    let W := PrimeStripTransfer.W C (2*Real.pi*(u:ℝ)/L) c
    let e := (4*(W+(Nat.log 2 c:ℕ)*Real.log c)*PrimeAbel.recip a+3/(a:ℝ))/(2*w)
    let h := (m:ℝ)/(M:ℕ)
    let δ := stride M L
    let scale := fun v : ℕ => 2*Real.pi*(v:ℝ)/L
    let E := e+scale u*δ*(1+e)
    let B := (1/(w*scale l)+E)^k
    let fail := band.filter (fun p => ((orders y p).card:ℝ)*(k.factorial:ℝ)*((b+w)/(2*w))^k<h*X/4)
    16*X*δ≤1 → (k:ℝ)*(w+δ)+1+(m:ℝ)*δ≤(M:ℕ)*δ → ((m:ℝ)+k)*δ≤1/(16*Real.sqrt X) →
    ((2*l+1:ℕ):ℝ)*h*((k:ℝ)*E*(1+E)^(k-1))+
      (h*(1/w)^k)*((L/(2*Real.pi))^2*(2/(t:ℝ)))+h/8+
      (1+e)^k*((M:ℕ)/(2*(m:ℝ)*u))≤h/2 →
    (fail.card:ℝ)*h≤1024*X*L*B^2 := by
  intro a c W e h δ scale E B fail mesh room width budget
  have ap : 0<a := by
    have q : (2:ℕ)≤a := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by exact_mod_cast minPrime)
    omega
  have pos : 0≤scale u := by dsimp [scale];positivity
  have wz := PrimeStripTransfer.Wnonneg cz pos c
  exact HassePrimeSupply.finite M m k t l u y band x₁ lp wp wz centre even two mp hm tp cut lpos lu minPrime maximum place
    (fun ξ ht n hn => PrimeStripTransfer.bandOfSource cz src ap ht hn) mesh room width budget

end RecognitionFromStrip
#print axioms RecognitionFromStrip.allCentres
#print axioms RecognitionFromStrip.hasseCentres
