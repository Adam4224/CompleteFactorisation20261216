module

public import RecognitionBudgets
public import RecognitionReady

@[expose] public section

/-! Astra 6.2. The ordinary Riemann hypothesis implies both recognition counts
at the actual even tuple length, rounded prime endpoints, and chosen mesh.
There are no prefix, strip, mesh or frequency assumptions in the eventual statements. -/
noncomputable section
namespace RecognitionIntervals
open Real Filter Finset RecognitionReady RecognitionSchedule RecognitionMesh RoundedPrimePhases
open HasseSmoothCentres PrimeIntervalCount DiscStripSource
open scoped Classical Topology

def factor (V Y : ℝ) : ℝ :=
  ((length V Y).factorial:ℝ)*((centre V Y+width V Y)/(2*width V Y))^(length V Y)

theorem parameters {V Y : ℝ} (p : Ready V Y scale) :
    let L := 8*V
    let l := low L (centre V Y)
    let u := high L V
    let t := oneBin L
    1<L ∧ 0<t ∧ 2*Real.pi*(t:ℝ)≤L ∧ 0<l ∧ l≤u := by
  intro L l u t
  have lb : 4*Real.pi≤L := by dsimp only [L];linarith only [Real.pi_lt_four,p.large]
  have bz : 0≤centre V Y := by linarith only [p.narrow,p.widthPos]
  obtain ⟨t₀,l₀,lu,_,_,_,_,_,cut⟩ := frequencies lb bz (RecognitionScale.separation p.large p.within)
  exact ⟨by dsimp only [L];linarith only [p.large],t₀,cut,l₀,lu⟩

theorem centred (rh : RiemannHypothesis) {V Y r : ℝ} (p : Ready V Y scale)
    (lo : Real.exp (-V/3)≤r) (hi : r≤1/10) :
    r/(64*V)*(Real.exp V*Real.exp (-r))≤
      ((integers ⌊Real.exp Y⌋₊ (Real.exp V) r).card:ℝ)*factor V Y := by
  let L := 8*V
  let M₀ := M V p.pos
  let δ := stride M₀ L
  let m := radiusBins δ r
  let k := length V Y
  let b := centre V Y
  let w := width V Y
  let l := low L b
  let u := high L V
  have lp : 0<L := by dsimp only [L];linarith only [p.pos]
  have range : Real.exp (-V/2)/16≤r := le_trans (div_le_self (Real.exp_pos _).le (by norm_num))
    ((Real.exp_le_exp.mpr (by linarith only [p.pos] : -V/2≤-V/3)).trans lo)
  obtain ⟨_,mp,mM,hmin,width,room⟩ := RecognitionGeometry.parameters p.large p.pos p.count p.equals p.narrow p.exponential range hi
  obtain ⟨_,_,_,lp',lu⟩ := parameters p
  have cost := (RecognitionBudgets.budgets p.large p.pos scaleNonneg p.count p.equals p.widthPos p.narrow p.within
    p.dominates p.exponential p.power range hi).1 lo
  have centreEq : (k:ℝ)*b=Real.log (Real.exp V) := by rw [Real.log_exp];exact p.equals
  have counted := ArithmeticStripSource.allCentres rh M₀ m k l u ⌊Real.exp Y⌋₊ (Real.exp_pos V)
    (show 0<w by linarith only [p.widthPos]) lp centreEq p.even mp mM lp' lu p.minPrime p.maxPrime
    (show (k:ℝ)*(w+δ)+(m:ℝ)*δ≤(M₀:ℕ)*δ by linarith only [room]) width cost
  have weight : r/(64*V)≤((m:ℝ)/(M₀:ℕ))/2 := by
    calc
      _ = (r/(4*L))/2 := by dsimp only [L];ring
      _ ≤ _ := div_le_div_of_nonneg_right hmin (by norm_num)
  exact (mul_le_mul_of_nonneg_right weight (by positivity)).trans (by simpa only [factor,mul_assoc] using counted)

theorem shifted (rh : RiemannHypothesis) {V Y : ℝ} (p : Ready V Y scale) (band : Finset ℕ)
    (place : ∀j∈band,Real.exp V≤(j:ℝ) ∧ (j:ℝ)≤2*Real.exp V) :
    let X := Real.exp V
    let r := 1/(16*Real.sqrt X)
    let L := 8*V
    let fail := band.filter (fun j => ((orders ⌊Real.exp Y⌋₊ j).card:ℝ)*factor V Y<r*X/(16*L))
    (fail.card:ℝ)≤65536*Real.exp (3*V/4) := by
  intro X r L fail
  let M₀ := M V p.pos
  let δ := stride M₀ L
  let m := radiusBins δ r
  let h := (m:ℝ)/(M₀:ℕ)
  let k := length V Y
  let b := centre V Y
  let w := width V Y
  let l := low L b
  let u := high L V
  let t := oneBin L
  have xp : 0<X := Real.exp_pos _
  have x₁ : 1≤X := Real.one_le_exp p.pos.le
  have sqrtId : Real.sqrt X=Real.exp (V/2) := by
    rw [Real.sqrt_eq_rpow,←Real.exp_mul];congr 1;ring
  have rad : r=Real.exp (-V/2)/16 := by
    dsimp only [r];rw [sqrtId,show -V/2= -(V/2) by ring,Real.exp_neg];ring
  have hi : r≤1/10 := by
    rw [rad];have e : Real.exp (-V/2)≤1 := Real.exp_le_one_iff.mpr (by linarith only [p.pos])
    linarith only [e]
  have lo := rad.ge
  obtain ⟨mesh,mp,mM,hmin,width,room⟩ := RecognitionGeometry.parameters p.large p.pos p.count p.equals p.narrow p.exponential lo hi
  obtain ⟨lp,tp,cut,lp',lu⟩ := parameters p
  have lp'₀ : 0<L := zero_lt_one.trans lp
  obtain ⟨_,cost,b₀,bm⟩ := RecognitionBudgets.budgets p.large p.pos scaleNonneg p.count p.equals p.widthPos p.narrow p.within
    p.dominates p.exponential p.power lo hi
  have eq : (k:ℝ)*b=Real.log X := by change _=Real.log (Real.exp V);rw [Real.log_exp];exact p.equals
  have count := ArithmeticStripSource.hasseCentres rh M₀ m k t l u ⌊Real.exp Y⌋₊ band x₁ lp
    (show 0<w by linarith only [p.widthPos]) eq p.even p.two mp mM tp cut lp' lu p.minPrime p.maxPrime place mesh room width cost
  let F := band.filter (fun j => ((orders ⌊Real.exp Y⌋₊ j).card:ℝ)*((k.factorial):ℝ)*((b+w)/(2*w))^k<h*X/4)
  have sub : fail⊆F := by
    intro j jh
    obtain ⟨jb,jv⟩ := mem_filter.mp jh
    apply mem_filter.mpr ⟨jb,?_⟩
    change _*factor V Y<r*X/(16*L) at jv
    simp only [factor,←mul_assoc] at jv
    apply jv.trans_le
    have s := mul_le_mul_of_nonneg_right hmin xp.le
    calc
      _ = (r/(4*L)*X)/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right s (by norm_num)
  let A := Real.exp (V/100)
  have powA (n : ℕ) : A^n=Real.exp ((n:ℝ)*V/100) := (RecognitionStripError.expScale V n).symm
  have eqX : X=A^100 := by rw [powA];change Real.exp V=_;congr 1;push_cast;ring
  have a50 : A^50=Real.sqrt X := by rw [powA,sqrtId];congr 1;push_cast;ring
  have hcap : 1/(64*L*A^50)≤h := calc
    _ = r/(4*L) := by rw [a50]; dsimp only [r]; field_simp [lp'₀.ne', (Real.sqrt_pos.2 xp).ne'] <;> ring
    _ ≤ h := hmin
  have bcap : Real.exp (-39*V/100)=1/A^39 := by rw [powA,one_div,←Real.exp_neg];congr 1;push_cast;ring
  have per : L^2≤A^3 := by rw [powA];exact p.period
  have bound := HasseExceptionBudget.power (Real.exp_pos (V/100)) lp'₀ (Nat.cast_nonneg F.card) b₀ eqX hcap
    (bm.trans_eq bcap) per count
  have a75 : A^75=Real.exp (3*V/4) := by rw [powA];congr 1;push_cast;ring
  rw [a75] at bound
  exact (Nat.cast_le.mpr (card_le_card sub)).trans bound

theorem eventuallyCentred (rh : RiemannHypothesis) :
    ∀ᶠ V : ℝ in atTop,∀Y : ℝ,root V≤Y → Y≤(root V)^2 → ∀r : ℝ,Real.exp (-V/3)≤r → r≤1/10 →
      r/(64*V)*(Real.exp V*Real.exp (-r))≤((integers ⌊Real.exp Y⌋₊ (Real.exp V) r).card:ℝ)*factor V Y := by
  filter_upwards [eventuallyReady scale] with V ready
  exact fun Y yl yu _ lo hi => centred rh (ready Y yl yu) lo hi

theorem eventuallyShifted (rh : RiemannHypothesis) :
    ∀ᶠ V : ℝ in atTop,∀Y : ℝ,root V≤Y → Y≤(root V)^2 → ∀band : Finset ℕ,
      (∀j∈band,Real.exp V≤(j:ℝ) ∧ (j:ℝ)≤2*Real.exp V) →
      ((band.filter (fun j => ((orders ⌊Real.exp Y⌋₊ j).card:ℝ)*factor V Y<
        (1/(16*Real.sqrt (Real.exp V)))*Real.exp V/(16*(8*V)))).card:ℝ)≤65536*Real.exp (3*V/4) := by
  filter_upwards [eventuallyReady scale] with V ready
  exact fun Y yl yu band place => shifted rh (ready Y yl yu) band place

end RecognitionIntervals
#print axioms RecognitionIntervals.eventuallyCentred
#print axioms RecognitionIntervals.eventuallyShifted
