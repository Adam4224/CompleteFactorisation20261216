module

public import EllipticKroneckerLocalSeries

@[expose] public section

/-! Astra 6.2. Every local correction required by the physical one-sided
elliptic endpoint follows from the exact prime-power counts. Only the actual
primitive Kronecker character construction is supplied to this bridge. -/

noncomputable section
namespace EllipticKroneckerEulerLaws
open EllipticKroneckerLocalSeries EllipticKroneckerPowers EllipticKroneckerRoots
open EllipticEpsteinTarget EllipticEpsteinEuler EllipticEpsteinResidue EllipticEpsteinPrimitive
open EllipticFundamentalDiscriminant EllipticClassNumberGRH CharacterPhases
open Finset Real Filter Set
open scoped Classical BigOperators Topology
set_option maxHeartbeats 7500000
set_option maxRecDepth 10000

def radial (p : ℕ) (s : ℝ) : ℝ := (p:ℝ)^(-s)

def baseEval (D : ℤ) (p : ℕ) (x : ℝ) : ℝ := 1+baseTail (primeSymbol D p) x

def ratio (D : ℤ) (p a : ℕ) (x : ℝ) : ℝ := modelEval D p a x/baseEval D p x

private theorem symbolCases (D : ℤ) (p : ℕ) :
    primeSymbol D p=1 ∨ primeSymbol D p=0 ∨ primeSymbol D p= -1 := by
  unfold primeSymbol
  split
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  · rcases jacobiSym.trichotomy D p with h|h|h <;> rw [h] <;> norm_num

private theorem unitRadial {p : ℕ} (p1 : 1<p) {s : ℝ} (s0 : 0<s) :
    0≤radial p s ∧ radial p s<1 := by
  have p' : (1:ℝ)<p := by exact_mod_cast p1
  unfold radial
  exact ⟨by positivity,rpow_lt_one_of_one_lt_of_neg p' (neg_lt_zero.mpr s0)⟩

private theorem radialCPow (p : ℕ) (s : ℝ) :
    (p:ℂ)^(-(s:ℂ))=(radial p s:ℂ) := by
  rw [radial,Complex.ofReal_cpow (Nat.cast_nonneg p),Complex.ofReal_natCast,Complex.ofReal_neg]

private theorem doubleRadial {p : ℕ} (p0 : 0<p) (s : ℝ) :
    radial p (2*s)=(radial p s)^2 := by
  rw [radial,radial,show -(2*s)= -s+ -s by ring,rpow_add (Nat.cast_pos.mpr p0),pow_two]

private theorem basePos (D : ℤ) (p : ℕ) {x : ℝ} (x0 : 0≤x) (x1 : x<1) :
    0<baseEval D p x := by
  unfold baseEval
  have h := (baseComparison (primeSymbol D p) x0 x1).1
  linarith only [h]

theorem baseAlgebra (D : ℤ) (p : ℕ) {x : ℝ} (x0 : 0≤x) (x1 : x<1) :
    baseEval D p x=(1+x)/(1-(primeSymbol D p:ℝ)*x) := by
  rcases symbolCases D p with s|r|i
  · simp only [baseEval,baseTail,s,if_true,Rat.cast_one,one_mul]
    field_simp [show 1-x≠0 by linarith only [x1]]
    ring
  · simp [baseEval,baseTail,r]
  · have r : 1+x≠0 := by linarith only [x0]
    norm_num [baseEval,baseTail,i,r]

theorem ratioAtOne (D : ℤ) (p a : ℕ) (p2 : 2≤p) (d : fundamental D) :
    1≤ratio D p a ((p:ℝ)⁻¹) := by
  have p1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have p0 := zero_lt_one.trans p1
  have r0 : 0≤((p:ℝ)⁻¹) := inv_nonneg.mpr p0.le
  have r1 : ((p:ℝ)⁻¹)<1 := by rw [←one_div,div_lt_one p0]; exact p1
  unfold ratio
  rw [le_div_iff₀ (basePos D p r0 r1),one_mul]
  exact limitingRatio D p a p2 d

private theorem rootFactorByCount {D : ℤ} (fd : fundamental D) {f : ℕ} (f0 : 0<f)
    (p : Nat.Primes) {s : ℝ} (s1 : 1<s) :
    rootFactor (D*(f:ℤ)^2) s p=(modelEval D p.1 (f.factorization p.1) (radial p.1 s):ℂ) := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  obtain ⟨r0,r1⟩ := unitRadial p.2.one_lt (zero_lt_one.trans s1)
  rw [←localSeries D p.1 (f.factorization p.1) p.2.one_le r0 r1]
  simp only [rootFactor,Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  have ne : p.1^k≠0 := pow_ne_zero _ p.2.ne_zero
  have w : (((p.1:ℝ)^k):ℝ)^(-s)=(radial p.1 s)^k := by
    unfold radial
    rw [←rpow_natCast,←rpow_mul (Nat.cast_nonneg _),mul_comm,rpow_mul (Nat.cast_nonneg _),rpow_natCast]
  rw [termReal,rootTerm,if_neg ne,allPowers fd f0 p.1 k,Nat.cast_pow,w]

private theorem isConductor {p : Nat.Primes} {f : ℕ} (f0 : 0<f) :
    p∈conductorPrimes f ↔ 0<f.factorization p.1 := by
  have raw : p∈conductorPrimes f ↔ p.1∈f.primeFactors := by
    unfold conductorPrimes
    constructor
    · rintro h
      obtain ⟨a,_am,eq⟩ := Finset.mem_map.mp h
      have e : a.1=p.1 := congrArg (fun q : Nat.Primes=>q.1) eq
      exact e ▸ a.2
    · intro hp
      exact Finset.mem_map.mpr ⟨⟨p.1,hp⟩,mem_attach _ _,Subtype.ext rfl⟩
  rw [raw,Nat.mem_primeFactors_of_ne_zero f0.ne']
  have h := p.2.pow_dvd_iff_le_factorization (k:=1) f0.ne'
  rw [pow_one] at h
  exact ⟨fun a=>h.mp a.2,fun h' =>⟨p.2,h.mpr h'⟩⟩

private theorem modelAtZero (D : ℤ) (p : ℕ) (x : ℝ) :
    modelEval D p 0 x=baseEval D p x := by
  simp [modelEval,shiftedEval,initialPoly,baseEval]

theorem correctionAlgebra {D : ℤ} (fd : fundamental D) {f : ℕ} (f0 : 0<f)
    {p : Nat.Primes} {s : ℝ} (s1 : 1<s) {χ : Character D.natAbs}
    (sym : χ (p.1:ZMod D.natAbs)=(primeSymbol D p.1:ℂ)) :
    rootFactor (D*(f:ℤ)^2) s p*zetaFactor (2*s) p =
      zetaFactor s p*characterFactor χ s p*
        (if p∈conductorPrimes f then (ratio D p.1 (f.factorization p.1) (radial p.1 s):ℂ) else 1) := by
  let x := radial p.1 s
  let c := (primeSymbol D p.1:ℝ)
  let a := f.factorization p.1
  obtain ⟨r0,r1⟩ := unitRadial p.2.one_lt (zero_lt_one.trans s1)
  have rne : 1-x≠0 := by linarith only [r1]
  have rplus : 1+x≠0 := by linarith only [r0]
  have r2 : 1-x^2≠0 := by nlinarith only [r1,r0]
  have h1 : c≤1 := by dsimp only [c]; exact_mod_cast primeSymbol_le D p.1
  have cx : c*x≤x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 r0
  have c0 : (1-c*x)≠0 := by linarith only [cx,r1]
  have eq : (if p∈conductorPrimes f then (ratio D p.1 a x:ℂ) else 1)=
      (ratio D p.1 a x:ℂ) := by
    by_cases yes : p∈conductorPrimes f
    · rw [if_pos yes]
    · have no : a=0 := by
        have := mt (isConductor f0).mpr yes
        omega
      rw [if_neg yes,ratio,no,modelAtZero,div_self (basePos _ _ r0 r1).ne',Complex.ofReal_one]
  have sym' : χ (p.1:ZMod D.natAbs)=(c:ℂ) := by rw [sym]; dsimp only [c]; norm_cast
  rw [rootFactorByCount fd f0 p s1,eq,zetaFactor,zetaFactor,characterFactor,sym',
    radialCPow p.1 (2*s),doubleRadial p.2.pos,radialCPow p.1 s]
  simp only [←Complex.ofReal_one,←Complex.ofReal_pow,←Complex.ofReal_sub,←Complex.ofReal_mul,
    ←Complex.ofReal_inv,Complex.ofReal_inj]
  change modelEval D p.1 a x*(1-x^2)⁻¹=(1-x)⁻¹*(1-c*x)⁻¹*ratio D p.1 a x
  rw [ratio,baseAlgebra _ _ r0 r1]
  have cancel (m u v : ℝ) (left : 1-u≠0) (right : 1+u≠0)
      (sq : 1-u^2≠0) (coef : 1-v*u≠0) :
      m*(1-u^2)⁻¹=(1-u)⁻¹*(1-v*u)⁻¹*(m/((1+u)/(1-v*u))) := by
    rw [mul_comm v u] at coef ⊢
    field_simp [left,right,sq,coef] <;> ring
  exact cancel (modelEval D p.1 a x) x c rne rplus r2 c0

private theorem continuousTail (D : ℤ) (p a : ℕ) {x : ℝ} (xne : x≠1) :
    ContinuousAt (modelEval D p a) x := by
  have non : 1-x≠0 := sub_ne_zero.mpr xne.symm
  have base : ContinuousAt (baseTail (primeSymbol D p)) x := by
    unfold baseTail
    split_ifs
    · exact (by fun_prop : ContinuousAt (fun x : ℝ=>2*x) x).div (by fun_prop) non
    · fun_prop
    · fun_prop
  have odd : ContinuousAt (dyadicTail D) x := by
    unfold dyadicTail
    by_cases h : D%8=1
    · simp only [h,if_true]
      exact (by fun_prop : ContinuousAt (fun y : ℝ=>y+2*y^2) x).add
        ((by fun_prop : ContinuousAt (fun y : ℝ=>4*y^3) x).div (by fun_prop) non)
    · simp only [h,if_false,add_zero]
      fun_prop
  have combine (q b : ℕ) (T : ℝ→ℝ) (cT : ContinuousAt T x) :
      ContinuousAt (fun y=>shiftedEval q b y (T y)) x := by
    have P : Continuous (initialPoly q b) := by
      unfold initialPoly
      exact continuous_finsetSum _ (fun _ _=>by fun_prop)
    have e : Continuous (fun y : ℝ=>(q:ℝ)^b*y^(2*b)) := by fun_prop
    exact P.continuousAt.add (e.continuousAt.mul cT)
  unfold modelEval
  split_ifs
  · exact combine _ _ _ odd
  · exact combine _ _ _ base

theorem ratioContinuous (D : ℤ) (p a : ℕ) {x : ℝ} (x0 : 0≤x) (x1 : x<1) :
    ContinuousAt (ratio D p a) x := by
  have ne : 1-x≠0 := by linarith
  have b : ContinuousAt (baseTail (primeSymbol D p)) x := by
    unfold baseTail
    split_ifs
    · exact (by fun_prop : ContinuousAt (fun x : ℝ=>2*x) x).div (by fun_prop) ne
    · fun_prop
    · fun_prop
  have bb : ContinuousAt (baseEval D p) x := continuousAt_const.add b
  exact (continuousTail D p a x1.ne).div bb (basePos D p x0 x1).ne'

def fromCharacter {D : ℤ} (fd : fundamental D) {f : ℕ} (f0 : 0<f)
    (χ : Character D.natAbs)
    (sym : ∀ p : ℕ,p.Prime → χ (p:ZMod D.natAbs)=(primeSymbol D p:ℂ)) :
    LocalFactors (D*(f:ℤ)^2) f χ where
  correction p s := (ratio D p.1 (f.factorization p.1) (radial p.1 s):ℂ)
  limitValue p := ratio D p.1 (f.factorization p.1) ((p.1:ℝ)⁻¹)
  each _ s1 p := correctionAlgebra fd f0 s1 (sym p.1 p.2)
  lower p _ := ratioAtOne D p.1 (f.factorization p.1) p.2.two_le fd
  tends p _ := by
    have hp : (0:ℝ)<p.1 := Nat.cast_pos.mpr p.2.pos
    have rad : Continuous (radial p.1) := by
      have eq : radial p.1=(fun s : ℝ=>exp (log (p.1:ℝ)*(-s))) := by
        ext s; rw [radial,rpow_def_of_pos hp]
      rw [eq]
      fun_prop
    have e : radial p.1 1=((p.1:ℝ)⁻¹) := rpow_neg_one _
    have lim : Tendsto (radial p.1) (𝓝[>] (1:ℝ)) (𝓝 ((p.1:ℝ)⁻¹)) := by
      rw [←e]
      exact rad.continuousAt.continuousWithinAt
    have h1 : ((p.1:ℝ)⁻¹)<1 := by
      rw [←one_div,div_lt_one hp]
      exact Nat.one_lt_cast.mpr p.2.one_lt
    have C := ratioContinuous D p.1 (f.factorization p.1) (inv_nonneg.mpr hp.le) h1
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (C.tendsto.comp lim))

/-- Only the usual primitive character construction and its prime Kronecker
values remain in this arithmetic interface. -/
def FundamentalCharacterLaw : Prop :=
  ∀ D : ℤ,fundamental D → ∃ χ : Character D.natAbs,χ≠1 ∧ DirichletCharacter.IsPrimitive χ ∧
    ∀ p : ℕ,p.Prime → χ (p:ZMod D.natAbs)=(primeSymbol D p:ℂ)

theorem primeLaw (characters : FundamentalCharacterLaw) : PrimePowerLaw := by
  apply lawFromDecomposition
  intro D f fd f0
  obtain ⟨χ,non,prim,e⟩ := characters D fd
  exact ⟨χ,non,prim,e,⟨fromCharacter fd f0 χ e⟩⟩

end EllipticKroneckerEulerLaws

#print axioms EllipticKroneckerEulerLaws.fromCharacter
#print axioms EllipticKroneckerEulerLaws.primeLaw
