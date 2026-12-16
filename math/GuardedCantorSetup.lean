module

public import GuardedCantorEndpoint
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.FieldTheory.Perfect

@[expose] public section

/-! Astra 6.2. The original eight inputs, monic change of coordinates,
and separation of the initial gcd checks on two prime components. -/
noncomputable section
namespace GuardedCantorSetup
open Polynomial CoefficientFibres GenusTwoCompositeDraw GuardedCantorArithmetic GuardedCantorStep
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {n p : ℕ}

def uCoeff (x : Tape n) : Fin 2→ZMod n := fun i => x ⟨i,by omega⟩
def vCoeff (x : Tape n) : Fin 2→ZMod n := fun i => x ⟨i+2,by omega⟩
def hCoeff (x : Tape n) : Fin 4→ZMod n := fun i => x ⟨i+4,by omega⟩

def rawPoint (x : Tape n) : Pair (ZMod n) := ⟨X^2+pack (uCoeff x),pack (vCoeff x)⟩
def rawCurve (x : Tape n) : (ZMod n)[X] := (rawPoint x).u*pack (hCoeff x)+(rawPoint x).v^2
def lead (x : Tape n) : ZMod n := x 7

private theorem rawPointMonic [NeZero n] [Fact (1<n)] (x : Tape n) : (rawPoint x).u.Monic := by
  exact (monic_X_pow 2).add_of_left (by simpa using packDegree (uCoeff x))

private theorem rawPointDegree [NeZero n] [Fact (1<n)] (x : Tape n) : (rawPoint x).u.natDegree=2 := by
  have h : (pack (uCoeff x)).degree<(X^2 : (ZMod n)[X]).degree := by
    simpa using packDegree (uCoeff x)
  change (X^2+pack (uCoeff x)).natDegree=2
  rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt h),natDegree_X_pow]

private theorem packBound {k : ℕ} (c : Fin (k+1)→ZMod n) : (pack c).natDegree≤k := by
  by_cases z : pack c=0
  · simp [z]
  · have h := packDegree c
    rw [degree_eq_natDegree z,Nat.cast_lt] at h
    omega

theorem rawCurveTop [NeZero n] [Fact (1<n)] (x : Tape n) (unit : IsUnit (lead x)) :
    (rawCurve x).natDegree=5 ∧ (rawCurve x).leadingCoeff=lead x := by
  have hc : (pack (hCoeff x)).coeff 3=lead x := packCoeff _ (3:Fin 4)
  have htop : (pack (hCoeff x)).natDegree=3 := by
    apply le_antisymm (packBound _)
    exact le_natDegree_of_ne_zero (hc ▸ unit.ne_zero)
  have hn : pack (hCoeff x)≠0 := fun z => unit.ne_zero (by rw [z,coeff_zero] at hc; exact hc.symm)
  have hlead : (pack (hCoeff x)).leadingCoeff=lead x := by
    rw [←coeff_natDegree,htop,hc]
  have md : ((rawPoint x).u*pack (hCoeff x)).natDegree=5 := by
    rw [(rawPointMonic x).natDegree_mul' hn,rawPointDegree,htop]
  have vd : ((rawPoint x).v^2).natDegree≤2 := natDegree_pow_le_of_le _ (packBound _)
  have lesser : ((rawPoint x).v^2).degree<((rawPoint x).u*pack (hCoeff x)).degree :=
    degree_lt_degree (by omega)
  have ld : ((rawPoint x).u*pack (hCoeff x)).leadingCoeff=lead x := by
    rw [leadingCoeff_monic_mul (rawPointMonic x),hlead]
  unfold rawCurve
  exact ⟨(natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt lesser)).trans md,
    by rw [add_comm,leadingCoeff_add_of_degree_lt lesser,ld]⟩

def scaled (A : ZMod n) (k : ℕ) (f : (ZMod n)[X]) : (ZMod n)[X] :=
  C (A^k)*(f.comp (C A⁻¹*X))

theorem scaledBound [NeZero n] [Fact (1<n)] {A : ZMod n} (unit : IsUnit A) (k : ℕ)
    (f : (ZMod n)[X]) :
    (scaled A k f).natDegree≤f.natDegree := by
  have ai := ZMod.inv_mul_of_unit A unit
  have an := left_ne_zero_of_mul_eq_one ai
  have d : (C A⁻¹*X : (ZMod n)[X]).natDegree=1 := natDegree_C_mul_X _ an
  have top : (scaled A k f).natDegree≤(C (A^k)).natDegree+(f.comp (C A⁻¹*X)).natDegree :=
    natDegree_mul_le
  have comp : (f.comp (C A⁻¹*X)).natDegree≤f.natDegree*(C A⁻¹*X).natDegree :=
    natDegree_comp_le
  rw [d,mul_one] at comp
  rw [natDegree_C,zero_add] at top
  exact top.trans comp

theorem scaledTop [NeZero n] [Fact (1<n)] {A : ZMod n} (unit : IsUnit A)
    (k d : ℕ) (f : (ZMod n)[X]) (df : f.natDegree=d)
    (e : A^k*(f.leadingCoeff*(A⁻¹)^d)=1) :
    (scaled A k f).Monic ∧ (scaled A k f).natDegree=d := by
  have an := left_ne_zero_of_mul_eq_one (ZMod.inv_mul_of_unit A unit)
  have d1 := natDegree_C_mul_X _ an
  have comp := coeff_comp_degree_mul_degree (p:=f) (q:=C A⁻¹*X) (by simp [d1])
  rw [d1,mul_one,df,leadingCoeff_C_mul_X] at comp
  have top : (scaled A k f).coeff d=1 := by
    rw [scaled,coeff_C_mul,comp,e]
  have equal := le_antisymm ((scaledBound unit k f).trans_eq df)
    (le_natDegree_of_ne_zero (top ▸ one_ne_zero))
  exact ⟨by rw [Monic,←coeff_natDegree,equal,top],equal⟩

def makeInput [NeZero n] [Fact (1<n)] (x : Tape n) (unit : IsUnit (lead x)) :
    GuardedCantorEndpoint.Input n := by
  let A := lead x
  have dt := rawCurveTop x unit
  have exp : A^4*((rawCurve x).leadingCoeff*(A⁻¹)^5)=1 := by
    rw [dt.2,←mul_assoc,←pow_succ,←mul_pow,ZMod.mul_inv_of_unit A unit,one_pow]
  have monic := scaledTop unit 4 5 (rawCurve x) dt.1 exp
  exact ⟨scaled A 4 (rawCurve x),⟨scaled A 2 (rawPoint x).u,scaled A 2 (rawPoint x).v⟩,monic.1,monic.2⟩

theorem makeInputPoint [NeZero n] [Fact (1<n)] (x : Tape n) (unit : IsUnit (lead x)) :
    (makeInput x unit).point.u.Monic ∧ (makeInput x unit).point.reduced ∧
      (makeInput x unit).point.u∣(makeInput x unit).f-(makeInput x unit).point.v^2 := by
  let A := lead x
  have exp : A^2*((rawPoint x).u.leadingCoeff*(A⁻¹)^2)=1 := by
    rw [(rawPointMonic x).leadingCoeff,one_mul,←mul_pow,ZMod.mul_inv_of_unit A unit,one_pow]
  have m := scaledTop unit 2 2 (rawPoint x).u (rawPointDegree x) exp
  change (scaled A 2 (rawPoint x).u).Monic ∧
    (Pair.mk (scaled A 2 (rawPoint x).u) (scaled A 2 (rawPoint x).v)).reduced ∧ _
  refine ⟨m.1,⟨m.2.le,?_⟩,?_⟩
  · change (scaled A 2 (rawPoint x).v).degree<(scaled A 2 (rawPoint x).u).degree
    apply degree_lt_degree
    rw [m.2]
    have b : (scaled A 2 (rawPoint x).v).natDegree≤1 :=
      (scaledBound unit 2 (rawPoint x).v).trans (packBound _)
    exact b.trans_lt (by decide)
  · change scaled A 2 (rawPoint x).u∣
      scaled A 4 (rawCurve x)-(scaled A 2 (rawPoint x).v)^2
    refine ⟨scaled A 2 (pack (hCoeff x)),?_⟩
    simp only [scaled,rawCurve,add_comp,mul_comp,pow_comp]
    rw [show A^4=A^2*A^2 by ring,map_mul]
    ring

theorem makeInputGoodAt [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (x : Tape n) (unit : IsUnit (lead x)) :
    GuardedCantorScalar.GoodAt hp (makeInput x unit).f (makeInput x unit).point := by
  have law := makeInputPoint x unit
  refine ⟨law.1,law.2.1,law.1.map _,?_⟩
  have d : (makeInput x unit).point.u.map (red hp)∣
      ((makeInput x unit).f-(makeInput x unit).point.v^2).map (red hp) :=
    _root_.map_dvd (Polynomial.mapRingHom (red hp)) law.2.2
  simpa only [Pair.map,Polynomial.map_sub,Polynomial.map_pow] using d

theorem guardAtUseful [NeZero n] (hp : p∣n) (a : ZMod n)
    (useful : red hp a≠0) :
    match test a with
    | .zero => False
    | .unit => IsUnit a
    | .factor d => proper n d := by
  have h := testSound a
  cases eq : test a with
  | zero =>
    rw [eq] at h
    exact useful (by rw [h,map_zero])
  | unit => rwa [eq] at h
  | factor d => rwa [eq] at h

theorem mapsPack {m k : ℕ} (hp : m∣n) (c : Fin k→ZMod n) :
    (pack c).map (red hp)=pack (fun j => red hp (c j)) := by
  simp only [pack,Polynomial.map_sum,map_monomial]

/-- The polynomials used for the actual original eight coordinates,
before the monic change, are the ones whose fibres are counted. -/
theorem rawMaps [Fact p.Prime] (hp : p∣n) (x : Tape n) :
    (rawPoint x).u.map (red hp)=CurveTuples.quad (fun i => red hp (uCoeff x i)) ∧
    (rawPoint x).v.map (red hp)=pack (fun i => red hp (vCoeff x i)) ∧
    (rawCurve x).map (red hp)=CurveTuples.curve
      (((fun i => red hp (uCoeff x i)),(fun i => red hp (vCoeff x i))),
        (fun j => red hp (hCoeff x j))) := by
  simp only [rawPoint,rawCurve,CurveTuples.quad,CurveTuples.curve,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_X,Polynomial.map_pow,mapsPack,and_self]

def sylvester {R : Type*} [CommRing R] (m k : ℕ) (f g : R[X]) :
    Matrix (Fin (k+m)) (Fin (k+m)) R :=
  fun i j => Fin.addCases (fun c : Fin k => (X^(c:ℕ)*f).coeff i)
    (fun c : Fin m => (X^(c:ℕ)*g).coeff i) j

def resultant {R : Type*} [CommRing R] (m k : ℕ) (f g : R[X]) : R :=
  (sylvester m k f g).det

theorem resultantMaps {R T : Type*} [CommRing R] [CommRing T] (φ : R→+*T)
    (m k : ℕ) (f g : R[X]) :
    φ (resultant m k f g)=resultant m k (f.map φ) (g.map φ) := by
  unfold resultant
  rw [φ.map_det]
  congr 1
  ext i j
  induction j using Fin.addCases with
  | left c =>
    simp only [sylvester,RingHom.mapMatrix_apply,Matrix.map_apply,Fin.addCases_left,←coeff_map,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  | right c =>
    simp only [sylvester,RingHom.mapMatrix_apply,Matrix.map_apply,Fin.addCases_right,←coeff_map,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]

private def leftPack {K : Type*} [Field K] {m k : ℕ} (v : Fin (k+m)→K) : K[X] :=
  pack (fun i : Fin k => v (Fin.castAdd m i))

private def rightPack {K : Type*} [Field K] {m k : ℕ} (v : Fin (k+m)→K) : K[X] :=
  pack (fun i : Fin m => v (Fin.natAdd k i))

private theorem sylvesterMul {K : Type*} [Field K] (m k : ℕ) (f g : K[X])
    (v : Fin (k+m)→K) (i : Fin (k+m)) :
    (sylvester m k f g).mulVec v i=(leftPack v*f+rightPack v*g).coeff i := by
  simp only [Matrix.mulVec, dotProduct,Fin.sum_univ_add,sylvester,Fin.addCases_left,
    Fin.addCases_right,leftPack,rightPack,pack,Finset.sum_mul,finsetSum_coeff,coeff_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    rw [←C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,mul_comm]

private theorem packDegreeBelow {K : Type*} [Field K] {k : ℕ} (k0 : 0<k)
    (v : Fin k→K) : (pack v).natDegree<k := by
  by_cases z : pack v=0
  · simpa [z]
  · exact (natDegree_lt_iff_degree_lt z).mpr (packDegree v)

private theorem sylvesterKernel {K : Type*} [Field K] (m k : ℕ) (m0 : 0<m) (k0 : 0<k)
    (f g : K[X]) (fd : f.natDegree≤m) (gd : g.natDegree≤k)
    (v : Fin (k+m)→K) :
    (sylvester m k f g).mulVec v=0 ↔ leftPack v*f+rightPack v*g=0 := by
  constructor
  · intro h
    have dl := packDegreeBelow k0 (fun j : Fin k => v (Fin.castAdd m j))
    have dr := packDegreeBelow m0 (fun j : Fin m => v (Fin.natAdd k j))
    have dh := natDegree_add_le (leftPack v*f) (rightPack v*g)
    have pl : (leftPack v*f).natDegree≤(leftPack v).natDegree+f.natDegree := natDegree_mul_le
    have pr : (rightPack v*g).natDegree≤(rightPack v).natDegree+g.natDegree := natDegree_mul_le
    change (leftPack v).natDegree<k at dl
    change (rightPack v).natDegree<m at dr
    have dv : (leftPack v*f+rightPack v*g).natDegree<k+m :=
      dh.trans_lt (max_lt (by omega) (by omega))
    ext i
    rw [coeff_zero]
    by_cases hi : i<k+m
    · have eq := congrFun h ⟨i,hi⟩
      simpa only [sylvesterMul,Pi.zero_apply] using eq
    · exact coeff_eq_zero_of_natDegree_lt (dv.trans_le (le_of_not_gt hi))
  · intro h
    funext i
    rw [sylvesterMul,h,coeff_zero,Pi.zero_apply]

theorem resultantCriterion {K : Type*} [Field K] {m k : ℕ}
    (m0 : 0<m) (k0 : 0<k) (f g : K[X]) (fd : f.natDegree=m) (gd : g.natDegree≤k) :
    resultant m k f g≠0 ↔ IsCoprime f g := by
  let A := sylvester m k f g
  have f0 : f≠0 := by
    intro z
    rw [z,natDegree_zero] at fd
    omega
  have kernel (v : Fin (k+m)→K) := sylvesterKernel m k m0 k0 f g fd.le gd v
  have lin : Function.Injective A.mulVec ↔ ∀ v, A.mulVec v=0 → v=0 := by
    constructor
    · intro h v hv
      apply h
      simpa using hv
    · intro h x y eq
      apply sub_eq_zero.mp
      apply h
      simp [Matrix.mulVec_sub,eq]
  change A.det≠0 ↔ IsCoprime f g
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit,lin]
  constructor
  · intro trivial
    obtain ⟨i,j,_l,_k,h⟩ := CantorIdealCore.four f g 0 0 (fun d hd hg _ _ => by
      by_contra hu
      obtain ⟨F,hF⟩ := hd
      obtain ⟨G,hG⟩ := hg
      have dn : d≠0 := left_ne_zero_of_mul (hF ▸ f0)
      have Fn : F≠0 := right_ne_zero_of_mul (hF ▸ f0)
      have dp : 0<d.natDegree := by
        by_contra! dz
        have c := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dz)
        have cn : d.coeff 0≠0 := fun h => dn (by simpa [h] using c)
        exact hu (c.symm ▸ (isUnit_iff_ne_zero.mpr cn).map C)
      have Fd : F.degree<(m:WithBot ℕ) := by
        have eq := (congrArg natDegree hF)
        rw [fd,natDegree_mul dn Fn] at eq
        exact (natDegree_lt_iff_degree_lt Fn).mp (by omega)
      have Gd : G.degree<(k:WithBot ℕ) := by
        by_cases Gn : G=0
        · rw [Gn,degree_zero]
          exact WithBot.bot_lt_coe _
        · have eq := congrArg natDegree hG
          rw [natDegree_mul dn Gn] at eq
          exact (natDegree_lt_iff_degree_lt Gn).mp (by omega)
      let v : Fin (k+m)→K := Fin.addCases (fun t : Fin k => G.coeff t)
        (fun t : Fin m => (-F).coeff t)
      have lv : leftPack v=G := by
        simpa only [leftPack,v,Fin.addCases_left] using packPolynomial k G Gd
      have rv : rightPack v=-F := by
        simpa only [rightPack,v,Fin.addCases_right] using packPolynomial m (-F) (by simpa using Fd)
      have nul : A.mulVec v=0 := (kernel v).mpr (by rw [lv,rv,hF,hG];ring)
      have zr := trivial v nul
      rw [zr,show rightPack (0 : Fin (k+m)→K)=0 by simp [rightPack,pack],zero_eq_neg] at rv
      exact Fn rv)
    exact ⟨i,j,by simpa using h⟩
  · intro cp v hv
    have e := (kernel v).mp hv
    have bv : f∣rightPack v := cp.dvd_of_dvd_mul_right
      ⟨-leftPack v,by linear_combination e⟩
    have bz : rightPack v=0 := by
      by_contra b
      have d := natDegree_le_of_dvd bv b
      have lt := packDegreeBelow m0 (fun j : Fin m => v (Fin.natAdd k j))
      change (rightPack v).natDegree<m at lt
      omega
    rw [bz,zero_mul,add_zero] at e
    have az := (mul_eq_zero.mp e).resolve_right f0
    funext i
    induction i using Fin.addCases with
    | left c =>
      have b := packCoeff (fun j : Fin k => v (Fin.castAdd m j)) c
      change (leftPack v).coeff c=v (Fin.castAdd m c) at b
      simpa only [az,coeff_zero,Pi.zero_apply] using b.symm
    | right c =>
      have b := packCoeff (fun j : Fin m => v (Fin.natAdd k j)) c
      change (rightPack v).coeff c=v (Fin.natAdd k c) at b
      simpa only [bz,coeff_zero,Pi.zero_apply] using b.symm

def guardScalars (x : Tape n) : List (ZMod n) :=
  [(lead x)⁻¹*resultant 5 4 (rawCurve x) (derivative (rawCurve x)),
    -resultant 2 1 (rawPoint x).u (derivative (rawPoint x).u),
    resultant 2 5 (rawPoint x).u (rawCurve x)]

def guardUnit [NeZero n] (a : ZMod n) : Result (PLift (IsUnit a)) :=
  match h : test a with
  | .zero => .invalid
  | .unit => .ok ⟨by have s := testSound a; rwa [h] at s⟩
  | .factor d => .factor d

theorem guardUnitSound [NeZero n] (hp : p∣n) (a : ZMod n) (useful : red hp a≠0) :
    sound n (fun _ => True) (guardUnit a) := by
  unfold guardUnit
  split
  next h =>
    have s := guardAtUseful hp a useful
    rw [h] at s
    exact s
  next => trivial
  next d h =>
    have s := guardAtUseful hp a useful
    rw [h] at s
    exact s

def guardList [NeZero n] : List (ZMod n)→Result Unit
  | [] => .ok ()
  | a::xs => (guardUnit a).bind (fun _ => guardList xs)

theorem guardListSound [NeZero n] (hp : p∣n) (xs : List (ZMod n))
    (useful : ∀ a∈xs,red hp a≠0) :
    sound n (fun _ => ∀ a∈xs,IsUnit a) (guardList xs) := by
  induction xs with
  | nil => simp [guardList,sound]
  | cons a xs ih =>
    rw [guardList]
    apply bindSound (guardUnitSound hp a (useful a List.mem_cons_self))
    rintro ⟨ha⟩ _
    have tail := ih (fun c hc => useful c (List.mem_cons_of_mem _ hc))
    generalize eq : guardList xs=r
    rw [eq] at tail
    cases r with
    | ok z =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact tail c hc
    | factor d => exact tail
    | invalid => exact tail

def setup [NeZero n] [Fact (1<n)] (x : Tape n) :
    Result (GuardedCantorEndpoint.Input n) :=
  (guardUnit (lead x)).bind fun u =>
  (guardList (guardScalars x)).bind fun _ => .ok (makeInput x u.down)

/-- Any useful prime precludes an inconclusive setup outcome.
Any successful setup has unit discriminants and resultant at every
prime, and the actual scaled Mumford relation in the composite ring. -/
theorem setupSound [NeZero n] [Fact (1<n)] (hp : p∣n) (x : Tape n)
    (head : red hp (lead x)≠0)
    (tail : IsUnit (lead x) → ∀ a∈guardScalars x,red hp a≠0) :
    sound n (fun w =>
      (∃ u : IsUnit (lead x), w=makeInput x u) ∧ ∀ a∈guardScalars x,IsUnit a)
      (setup x) := by
  unfold setup
  apply bindSound (guardUnitSound hp _ head)
  rintro ⟨u⟩ _
  apply bindSound (guardListSound hp _ (tail u))
  exact fun _ units => ⟨⟨u,rfl⟩,units⟩

theorem scaledMaps (hp : p∣n) {A : ZMod n} (u : IsUnit A) (k : ℕ) (f : (ZMod n)[X]) :
    (scaled A k f).map (red hp)=scaled (red hp A) k (f.map (red hp)) := by
  have inv : red hp A⁻¹=(red hp A)⁻¹ := by
    apply (ZMod.inv_eq_of_mul_eq_one p _ _ _).symm
    rw [←map_mul,ZMod.mul_inv_of_unit A u,map_one]
  simp only [scaled,Polynomial.map_mul,Polynomial.map_comp,map_C,map_pow,Polynomial.map_pow,
    Polynomial.map_X,inv]

theorem guardScalarsMaps (hp : p∣n) (x : Tape n) (u : IsUnit (lead x)) :
    (guardScalars x).map (red hp)=
      [(red hp (lead x))⁻¹*resultant 5 4 ((rawCurve x).map (red hp))
          (derivative ((rawCurve x).map (red hp))),
       -resultant 2 1 ((rawPoint x).u.map (red hp))
          (derivative ((rawPoint x).u.map (red hp))),
       resultant 2 5 ((rawPoint x).u.map (red hp)) ((rawCurve x).map (red hp))] := by
  have inv : red hp (lead x)⁻¹=(red hp (lead x))⁻¹ := by
    apply (ZMod.inv_eq_of_mul_eq_one p _ _ _).symm
    rw [←map_mul,ZMod.mul_inv_of_unit _ u,map_one]
  simp only [guardScalars,List.map_cons,List.map_nil,map_mul,map_neg,inv,resultantMaps,derivative_map]

def component (hp : p∣n) (x : Tape n) : Tape p := fun i => red hp (x i)

theorem rawComponent (hp : p∣n) (x : Tape n) :
    (rawPoint x).map (red hp)=rawPoint (component hp x) ∧
    (rawCurve x).map (red hp)=rawCurve (component hp x) := by
  simp only [rawPoint,rawCurve,Pair.map,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,mapsPack,uCoeff,vCoeff,hCoeff,component,and_self]
  exact ⟨rfl,rfl⟩

theorem guardsComponent (hp : p∣n) (x : Tape n) (u : IsUnit (lead x)) :
    (guardScalars x).map (red hp)=guardScalars (component hp x) := by
  rw [guardScalarsMaps hp x u,(rawComponent hp x).2]
  have e : (rawPoint x).u.map (red hp)=(rawPoint (component hp x)).u :=
    congrArg Pair.u (rawComponent hp x).1
  rw [e]
  rfl

def fieldValid [Fact p.Prime] (x : Tape p) : Prop :=
  lead x≠0 ∧ Squarefree (rawCurve x) ∧ Squarefree (rawPoint x).u ∧
    IsCoprime (rawPoint x).u (rawCurve x)

theorem fieldGuardCriterion [NeZero p] [Fact p.Prime] (x : Tape p) (a0 : lead x≠0) :
    (∀ a∈guardScalars x,a≠0) ↔ fieldValid x := by
  letI : Fact (1<p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have dom := rawCurveTop x (isUnit_iff_ne_zero.mpr a0)
  have quad := rawPointDegree x
  have fd : (derivative (rawCurve x)).natDegree≤4 :=
    (natDegree_derivative_le _).trans (by rw [dom.1])
  have ud : (derivative (rawPoint x).u).natDegree≤1 :=
    (natDegree_derivative_le _).trans (by rw [quad])
  have r1 := resultantCriterion (by decide : 0<5) (by decide : 0<4) _ _ dom.1 fd
  have r2 := resultantCriterion (by decide : 0<2) (by decide : 0<1) _ _ quad ud
  have r3 := resultantCriterion (by decide : 0<2) (by decide : 0<5) _ _ quad dom.1.le
  have s1 : IsCoprime (rawCurve x) (derivative (rawCurve x)) ↔ Squarefree (rawCurve x) :=
    (Polynomial.separable_def _).symm.trans PerfectField.separable_iff_squarefree
  have s2 : IsCoprime (rawPoint x).u (derivative (rawPoint x).u) ↔ Squarefree (rawPoint x).u :=
    (Polynomial.separable_def _).symm.trans PerfectField.separable_iff_squarefree
  simp only [guardScalars,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,mul_ne_zero_iff,true_and,neg_ne_zero,r1,r2,r3,fieldValid,s1,s2,a0]
  constructor
  · rintro ⟨⟨_,c⟩,d,e⟩
    exact ⟨a0,c,d,e⟩
  · rintro ⟨_,c,d,e⟩
    exact ⟨⟨left_ne_zero_of_mul_eq_one (ZMod.inv_mul_of_unit _ (isUnit_iff_ne_zero.mpr a0)),c⟩,d,e⟩

/-- The useful field criteria suffice for the actual initial
discriminant, resultant and leading-coefficient guards. -/
theorem setupFromUseful [NeZero n] [Fact (1<n)] [NeZero p] [Fact p.Prime]
    (hp : p∣n) (x : Tape n) (hx : fieldValid (component hp x)) :
    sound n (fun w =>
      (∃ u : IsUnit (lead x), w=makeInput x u) ∧ ∀ a∈guardScalars x,IsUnit a)
      (setup x) := by
  apply setupSound hp x hx.1
  intro unit a ha
  have e := List.mem_map_of_mem (f := red hp) ha
  rw [guardsComponent hp x unit] at e
  exact (fieldGuardCriterion _ hx.1).mpr hx _ e

theorem acceptedAt [NeZero n] [Fact (1<n)] [NeZero p] [Fact p.Prime] (hp : p∣n)
    (x : Tape n) (u : IsUnit (lead x)) (checks : ∀ a∈guardScalars x,IsUnit a) :
    fieldValid (component hp x) := by
  have a0 : lead (component hp x)≠0 := (u.map (red hp)).ne_zero
  apply (fieldGuardCriterion _ a0).mp
  intro b hb
  rw [←guardsComponent hp x u] at hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact ((checks a ha).map (red hp)).ne_zero

private theorem invertSubstitution {A : ZMod n} (u : IsUnit A) (b : (ZMod n)[X]) :
    (b.comp (C A⁻¹*X)).comp (C A*X)=b := by
  rw [comp_assoc,C_mul_comp,X_comp,←mul_assoc,←C_mul,ZMod.inv_mul_of_unit _ u,C_1,one_mul,comp_X]

theorem scaledSquarefree {A : ZMod n} (u : IsUnit A) (k : ℕ) {f : (ZMod n)[X]}
    (h : Squarefree f) : Squarefree (scaled A k f) := by
  intro b hb
  have u' : IsUnit (C (A^k)) := (u.pow k).map C
  have d : b*b∣f.comp (C A⁻¹*X) := u'.dvd_mul_left.mp hb
  have e : (b.comp (C A*X))*(b.comp (C A*X))∣f := by
    have q := _root_.map_dvd (compRingHom (C A*X)) d
    change (b*b).comp (C A*X)∣(f.comp (C A⁻¹*X)).comp (C A*X) at q
    rwa [invertSubstitution u,mul_comp] at q
  have c := (h _ e).map (compRingHom (C A⁻¹*X))
  change IsUnit ((b.comp (C A*X)).comp (C A⁻¹*X)) at c
  rw [comp_assoc,C_mul_comp,X_comp,←mul_assoc,←C_mul,ZMod.mul_inv_of_unit _ u,C_1,one_mul,comp_X] at c
  exact c

theorem scaledSpecialization [NeZero n] [Fact (1<n)] (hp : p∣n)
    (x : Tape n) (u : IsUnit (lead x)) :
    (makeInput x u).f.map (red hp)=scaled (lead (component hp x)) 4 (rawCurve (component hp x)) ∧
      (makeInput x u).point.map (red hp)=
        ⟨scaled (lead (component hp x)) 2 (rawPoint (component hp x)).u,
          scaled (lead (component hp x)) 2 (rawPoint (component hp x)).v⟩ := by
  have ueq : (rawPoint x).u.map (red hp)=(rawPoint (component hp x)).u :=
    congrArg Pair.u (rawComponent hp x).1
  have veq : (rawPoint x).v.map (red hp)=(rawPoint (component hp x)).v :=
    congrArg Pair.v (rawComponent hp x).1
  change (scaled (lead x) 4 (rawCurve x)).map (red hp)=_ ∧
    (⟨(scaled (lead x) 2 (rawPoint x).u).map (red hp),
       (scaled (lead x) 2 (rawPoint x).v).map (red hp)⟩ : Pair (ZMod p))=_
  simp only [scaledMaps hp u,(rawComponent hp x).2,ueq,veq]
  exact ⟨rfl,rfl⟩

theorem setupGoodCurve [NeZero n] [Fact (1<n)] [NeZero p] [Fact p.Prime] (hp : p∣n)
    (x : Tape n) (u : IsUnit (lead x)) (checks : ∀ a∈guardScalars x,IsUnit a) :
    Squarefree ((makeInput x u).f.map (red hp)) :=
  (scaledSpecialization hp x u).1.symm ▸
    scaledSquarefree (u.map (red hp)) 4 (acceptedAt hp x u checks).2.1

theorem invUnit {A : ZMod n} (u : IsUnit A) : IsUnit A⁻¹ :=
  IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ u)

theorem scaledInverse {A : ZMod n} (u : IsUnit A) (k : ℕ) (f : (ZMod n)[X]) :
    scaled A⁻¹ k (scaled A k f)=f := by
  have inv : (A⁻¹)⁻¹=A := ZMod.inv_eq_of_mul_eq_one n _ _ (ZMod.inv_mul_of_unit _ u)
  unfold scaled
  rw [inv,C_mul_comp,invertSubstitution u,←mul_assoc,←map_mul,←mul_pow,
    ZMod.inv_mul_of_unit _ u,one_pow,map_one,one_mul]

theorem scaledDegree [NeZero n] [Fact (1<n)] {A : ZMod n} (u : IsUnit A) (k : ℕ)
    (f : (ZMod n)[X]) : (scaled A k f).natDegree=f.natDegree :=
  le_antisymm (scaledBound u k f)
    (by simpa only [scaledInverse u] using scaledBound (invUnit u) k (scaled A k f))

theorem scaledMonic [NeZero n] [Fact (1<n)] {A : ZMod n} (u : IsUnit A) {f : (ZMod n)[X]}
    (m : f.Monic) : (scaled A f.natDegree f).Monic := by
  apply (scaledTop u _ _ f rfl ?_).1
  rw [m.leadingCoeff,one_mul,←mul_pow,ZMod.mul_inv_of_unit _ u,one_pow]

theorem scaledStrict [NeZero n] [Fact (1<n)] {A : ZMod n} (aU : IsUnit A)
    (k l : ℕ) (f g : (ZMod n)[X]) (h : f.degree<g.degree) :
    (scaled A k f).degree<(scaled A l g).degree := by
  have gn : g≠0 := fun z => not_lt_bot (z ▸ h)
  have gz : scaled A l g≠0 := by
    intro zero
    exact gn (by rw [←scaledInverse aU l g,zero,scaled,zero_comp,mul_zero])
  by_cases f0 : f=0
  · rw [f0,scaled,zero_comp,mul_zero,degree_zero]
    exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp gz)
  · have fz : scaled A k f≠0 := by
      intro zero
      exact f0 (by rw [←scaledInverse aU k f,zero,scaled,zero_comp,mul_zero])
    simpa only [degree_eq_natDegree fz,degree_eq_natDegree gz,scaledDegree aU] using
      (show (f.natDegree:WithBot ℕ)<g.natDegree by rwa [degree_eq_natDegree f0,degree_eq_natDegree gn] at h)

theorem scaledDivisor {A : ZMod n} (f u v : (ZMod n)[X]) {k : ℕ} (dk : k≤4)
    (du : u∣f-v^2) : scaled A k u∣scaled A 4 f-(scaled A 2 v)^2 := by
  obtain ⟨q,e⟩ := du
  refine ⟨scaled A (4-k) q,?_⟩
  have ep := congrArg (fun b : (ZMod n)[X] => b.comp (C A⁻¹*X)) e
  simp only [sub_comp,pow_comp,mul_comp] at ep
  unfold scaled
  have add : k+(4-k)=4 := by omega
  have den : C (A^k)*C (A^(4-k))=C (A^4) := by rw [←map_mul,←pow_add,add]
  have ss : (C (A^2))^2=C (A^4) := by rw [←map_pow,←pow_mul]
  rw [mul_pow,ss]
  linear_combination C (A^4)*ep-(u.comp (C A⁻¹*X))*(q.comp (C A⁻¹*X))*den

#print axioms rawMaps
#print axioms guardAtUseful
#print axioms makeInputGoodAt
#print axioms setupSound
#print axioms guardScalarsMaps
#print axioms resultantCriterion
#print axioms setupFromUseful
#print axioms acceptedAt
#print axioms scaledSpecialization
#print axioms setupGoodCurve
#print axioms scaledInverse
#print axioms scaledDivisor

end GuardedCantorSetup
