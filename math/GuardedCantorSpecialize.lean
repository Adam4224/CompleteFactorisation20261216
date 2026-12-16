module

public import GuardedCantorSetup
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Astra 6.2. A successful composite trace agrees with the
deterministic local trace, including Bézout coefficients. -/
noncomputable section
namespace GuardedCantorSpecialize
open Polynomial GenusTwoCompositeDraw GuardedCantorArithmetic GuardedCantorStep
open GuardedCantorScalar
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {n p : ℕ} [NeZero n] [Fact (1<n)] [NeZero p] [Fact p.Prime] [Fact (1<p)]

theorem bindOk {A B : Type*} {r : Result A} {f : A→Result B} {b : B}
    (e : r.bind f=.ok b) : ∃ a,r=.ok a ∧ f a=.ok b := by
  cases r with
  | ok a => exact ⟨a,rfl,e⟩
  | factor d => contradiction
  | invalid => contradiction

theorem testOfUnit {m : ℕ} [NeZero m] [Fact (1<m)] {a : ZMod m} (u : IsUnit a) :
    test a=.unit := by
  have ne : a≠0 := u.ne_zero
  have cop : a.val.Coprime m := by
    have h := (ZMod.isUnit_iff_coprime a.val m).mp (by simpa only [ZMod.natCast_zmod_val] using u)
    exact h
  simp only [test,if_neg ne,if_pos (Nat.coprime_iff_gcd_eq_one.mp cop)]

private theorem fieldNormalizeOk (f : (ZMod p)[X]) :
    GuardedCantorArithmetic.normalize f=.ok (fieldNormalize f) := by
  by_cases f0 : f=0
  · simp [f0,GuardedCantorArithmetic.normalize,test,fieldNormalize]
  · have u : IsUnit f.leadingCoeff := isUnit_iff_ne_zero.mpr (fun e => f0 (leadingCoeff_eq_zero.mp e))
    rw [GuardedCantorArithmetic.normalize,testOfUnit u,fieldNormalize,if_neg f0]

theorem normalizeSpecializes (hp : p∣n) {f g : (ZMod n)[X]} {c : ZMod n}
    (h : GuardedCantorArithmetic.normalize f=.ok (g,c)) :
    GuardedCantorArithmetic.normalize (f.map (red hp))=.ok (g.map (red hp),red hp c) := by
  rw [fieldNormalizeOk,normalizeMaps hp f g c h]

theorem exactSpecializes (hp : p∣n) {f g v : (ZMod n)[X]}
    (m : g.Monic) (h : exactDivide f g=.ok v) :
    exactDivide (f.map (red hp)) (g.map (red hp))=.ok (v.map (red hp)) := by
  have t := testSound (f %ₘ g).leadingCoeff
  unfold exactDivide at h
  generalize e : test (f %ₘ g).leadingCoeff=r at h
  rw [e] at t
  cases r with
  | unit => contradiction
  | factor d => contradiction
  | zero =>
    have zero := leadingCoeff_eq_zero.mp t
    cases h
    have rmap : f.map (red hp) %ₘ g.map (red hp)=0 := by
      rw [←map_modByMonic _ m,zero,Polynomial.map_zero]
    rw [exactDivide,rmap,←map_divByMonic _ m]
    simp [test]

private theorem normalizedZero (hp : p∣n) {f g : (ZMod n)[X]} {c : ZMod n}
    (h : GuardedCantorArithmetic.normalize f=.ok (g,c)) : g.map (red hp)=0 ↔ g=0 := by
  have t := normalizeSound f
  rw [h] at t
  have d := t.2.2
  cases d with
  | inl z => exact ⟨fun _ => z,fun e => by rw [e,Polynomial.map_zero]⟩
  | inr m => simp [m.ne_zero,(m.map (red hp)).ne_zero]

theorem euclidSpecializes (hp : p∣n) (fuel : ℕ) {f g : (ZMod n)[X]} {w : Bezout (ZMod n)}
    (h : euclid fuel f g=.ok w) :
    euclid fuel (f.map (red hp)) (g.map (red hp))=.ok (w.map (red hp)) := by
  induction fuel generalizing f g w with
  | zero => contradiction
  | succ fuel ih =>
    rw [euclid] at h ⊢
    obtain ⟨⟨g',c⟩,hg,h⟩ := bindOk h
    simp only [normalizeSpecializes hp hg,Result.bind]
    have z := normalizedZero hp hg
    by_cases hg0 : g'=0
    · simp only [hg0,if_true] at h
      simp only [if_pos (z.mpr hg0)]
      obtain ⟨⟨f',d⟩,hf,h⟩ := bindOk h
      rw [normalizeSpecializes hp hf]
      cases h
      simp only [Bezout.map,Polynomial.map_zero,map_C]
    · simp only [if_neg hg0] at h
      simp only [if_neg (mt z.mp hg0)]
      have m := normalizeSound g
      rw [hg] at m
      have monic : g'.Monic := m.2.2.resolve_left hg0
      obtain ⟨t,et,h⟩ := bindOk h
      have r := ih et
      rw [←map_modByMonic _ monic,←map_divByMonic _ monic,r]
      cases h
      simp only [Bezout.map,Polynomial.map_mul,Polynomial.map_sub,map_C]

theorem tripleSpecializes (hp : p∣n) {a b c : (ZMod n)[X]} {w : Bezout (ZMod n)×(ZMod n)[X]}
    (h : threeBezout a b c=.ok w) :
    threeBezout (a.map (red hp)) (b.map (red hp)) (c.map (red hp))=
      .ok (w.1.map (red hp),w.2.map (red hp)) := by
  unfold threeBezout at h ⊢
  obtain ⟨t,ht,h⟩ := bindOk h
  obtain ⟨s,hs,h⟩ := bindOk h
  rw [euclidSpecializes hp 4 ht,Result.bind]
  change (euclid 4 (t.d.map (red hp)) (c.map (red hp))).bind _=_
  rw [euclidSpecializes hp 4 hs,Result.bind]
  cases h
  simp only [Bezout.map,Polynomial.map_mul]

theorem composeSpecializes (hp : p∣n) {f : (ZMod n)[X]} {a b z : Pair (ZMod n)}
    (am : a.u.Monic) (bm : b.u.Monic) (br : b.u.natDegree≤2)
    (vd : (a.v+b.v).natDegree≤2) (h : compose f a b=.ok z) :
    compose (f.map (red hp)) (a.map (red hp)) (b.map (red hp))=.ok (z.map (red hp)) := by
  let φ := red hp
  unfold compose at h ⊢
  obtain ⟨t,ht,h⟩ := bindOk h
  obtain ⟨q,hq,h⟩ := bindOk h
  obtain ⟨r,hr,h⟩ := bindOk h
  obtain ⟨w,hw,h⟩ := bindOk h
  have tM := threeBezoutSound a.u b.u (a.v+b.v) am br vd
  rw [ht] at tM
  have monic : t.1.d.Monic := tM.2.2.2.2
  simp only [Pair.map]
  rw [←Polynomial.map_add,tripleSpecializes hp ht,Result.bind]
  change (exactDivide (a.u.map φ) (t.1.d.map φ)).bind _=_
  rw [exactSpecializes hp monic hq]
  change (exactDivide (b.u.map φ) (t.1.d.map φ)).bind _=_
  rw [exactSpecializes hp monic hr]
  have eq : numerator (f.map φ) (a.map φ) (b.map φ) (t.1.map φ,t.2.map φ)=
      (numerator f a b t).map φ := by
    simp [numerator,Pair.map,Bezout.map,Polynomial.map_add,Polynomial.map_mul]
  change (exactDivide (numerator (f.map φ) (a.map φ) (b.map φ) (t.1.map φ,t.2.map φ))
    (t.1.d.map φ)).bind _=_
  rw [eq,exactSpecializes hp monic hw]
  have monicQ : q.Monic := by
    have rem : a.u %ₘ t.1.d=0 := (modByMonic_eq_zero_iff_dvd monic).mpr tM.2.1
    have s := modByMonic_add_div a.u t.1.d
    rw [rem,zero_add] at s
    have eq : exactDivide a.u t.1.d=.ok (a.u /ₘ t.1.d) := by simp [exactDivide,rem,test]
    rw [hq] at eq
    cases eq
    exact monic.of_mul_monic_left (s.symm ▸ am)
  have monicR : r.Monic := by
    have rem : b.u %ₘ t.1.d=0 := (modByMonic_eq_zero_iff_dvd monic).mpr tM.2.2.1
    have s := modByMonic_add_div b.u t.1.d
    rw [rem,zero_add] at s
    have eq : exactDivide b.u t.1.d=.ok (b.u /ₘ t.1.d) := by simp [exactDivide,rem,test]
    rw [hr] at eq
    cases eq
    exact monic.of_mul_monic_left (s.symm ▸ bm)
  cases h
  simp only [Pair.map,map_modByMonic _ (monicQ.mul monicR),Polynomial.map_mul,Result.bind]

theorem reduceSpecializes (hp : p∣n) {f : (ZMod n)[X]} {a z : Pair (ZMod n)}
    (am : a.u.Monic) (zm : z.u.Monic) (h : reduce f a=.ok z) :
    reduce (f.map (red hp)) (a.map (red hp))=.ok (z.map (red hp)) := by
  unfold reduce at h ⊢
  rw [Pair.map,am.natDegree_map]
  by_cases b : a.u.natDegree≤2
  · rw [if_pos b] at h ⊢
    cases h
    rfl
  rw [if_neg b] at h ⊢
  obtain ⟨q,hq,h⟩ := bindOk h
  obtain ⟨⟨u,c⟩,hu,h⟩ := bindOk h
  have eq : f.map (red hp)-(a.v.map (red hp))^2=(f-a.v^2).map (red hp) := by
    rw [Polynomial.map_sub,Polynomial.map_pow]
  change (exactDivide (f.map (red hp)-(a.v.map (red hp))^2) (a.u.map (red hp))).bind _=_
  rw [eq,exactSpecializes hp am hq]
  change (GuardedCantorArithmetic.normalize (q.map (red hp))).bind _=_
  rw [normalizeSpecializes hp hu]
  cases h
  simp only [Result.bind,Pair.map,map_modByMonic _ zm,Polynomial.map_neg]

theorem addSpecializes (hp : p∣n) {f : (ZMod n)[X]} {a b z : Pair (ZMod n)}
    (fm : f.Monic) (fd : f.natDegree=5) (ha : GoodAt hp f a) (hb : GoodAt hp f b)
    (h : add f a b=.ok z) :
    GoodAt hp f z ∧ add (f.map (red hp)) (a.map (red hp)) (b.map (red hp))=.ok (z.map (red hp)) := by
  have ad := addSound hp f a b fm fd ha.monic hb.monic ha.reduced hb.reduced ha.valid hb.valid
  rw [h] at ad
  refine ⟨⟨ad.1,ad.2.1,ad.2.2.1⟩,?_⟩
  have vb (a : Pair (ZMod n)) (ha : a.reduced) : a.v.natDegree≤2 := by
    by_cases z : a.v=0
    · simp [z]
    · exact (natDegree_lt_natDegree z ha.2).le.trans ha.1
  have vD : (a.v+b.v).natDegree≤2 :=
    (natDegree_add_le _ _).trans (max_le (vb a ha.reduced) (vb b hb.reduced))
  unfold add at h ⊢
  obtain ⟨r,hr,h⟩ := bindOk h
  have cs := composeSound hp f a b ha.monic hb.monic hb.reduced.1 vD ha.valid hb.valid
  rw [hr] at cs
  rw [composeSpecializes hp ha.monic hb.monic hb.reduced.1 vD hr]
  exact reduceSpecializes hp cs.1 ad.1 h

theorem powerSpecializes (hp : p∣n) {f : (ZMod n)[X]} {a z : Pair (ZMod n)}
    (fm : f.Monic) (fd : f.natDegree=5) (ha : GoodAt hp f a) (k : ℕ)
    (h : power f a k=.ok z) :
    GoodAt hp f z ∧ power (f.map (red hp)) (a.map (red hp)) k=.ok (z.map (red hp)) := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    rw [power] at h ⊢
    by_cases k0 : k=0
    · rw [if_pos k0] at h ⊢
      cases h
      refine ⟨⟨monic_one,⟨by simp [identity],by simp [identity]⟩,?_⟩,?_⟩
      · exact ⟨by simp [Pair.map,identity],by simp [Pair.map,identity]⟩
      · simp [identity,Pair.map]
    rw [if_neg k0] at h ⊢
    obtain ⟨b,hb,h⟩ := bindOk h
    obtain ⟨d,hd,h⟩ := bindOk h
    obtain ⟨bg,be⟩ := ih k.div2 (Nat.binaryRec_decreasing k0) hb
    obtain ⟨dg,de⟩ := addSpecializes hp fm fd bg bg hd
    simp only [be,de,Result.bind]
    cases bit : k.bodd with
    | false =>
      simp only [bit,Bool.false_eq_true,if_false] at h ⊢
      cases h
      exact ⟨dg,rfl⟩
    | true =>
      simp only [bit,if_true] at h ⊢
      exact addSpecializes hp fm fd dg ha h

theorem stagesSpecializes (hp : p∣n) {f : (ZMod n)[X]} {a z : Pair (ZMod n)}
    (fm : f.Monic) (fd : f.natDegree=5) (ha : GoodAt hp f a) (ks : List ℕ)
    (h : stages f ks a=.ok z) :
    GoodAt hp f z ∧ stages (f.map (red hp)) ks (a.map (red hp))=.ok (z.map (red hp)) := by
  induction ks generalizing a with
  | nil =>
    rw [stages] at h ⊢
    cases h
    exact ⟨ha,rfl⟩
  | cons k ks ih =>
    rw [stages] at h ⊢
    obtain ⟨b,hb,h⟩ := bindOk h
    obtain ⟨bg,be⟩ := powerSpecializes hp fm fd ha k hb
    rw [be]
    exact ih bg h

theorem addTracking (hp : p∣n) {f : (ZMod n)[X]} {a b : Pair (ZMod n)}
    (fm : f.Monic) (fd : f.natDegree=5) (ha : GoodAt hp f a) (hb : GoodAt hp f b) :
    sound n (GoodAt hp f) (add f a b) := by
  have ad := addSound hp f a b fm fd ha.monic hb.monic ha.reduced hb.reduced ha.valid hb.valid
  generalize eq : add f a b=r
  rw [eq] at ad
  cases r with
  | ok z => exact ⟨ad.1,ad.2.1,ad.2.2.1⟩
  | factor d => exact ad
  | invalid => exact ad

theorem powerTracking (hp : p∣n) {f : (ZMod n)[X]} {a : Pair (ZMod n)}
    (fm : f.Monic) (fd : f.natDegree=5) (ha : GoodAt hp f a) (k : ℕ) :
    sound n (GoodAt hp f) (power f a k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [power]
    by_cases k0 : k=0
    · rw [if_pos k0]
      exact ⟨monic_one,⟨by simp [identity],by simp [identity]⟩,
        by simp [Pair.map,identity,admissible,monic_one]⟩
    rw [if_neg k0]
    apply bindSound (ih k.div2 (Nat.binaryRec_decreasing k0))
    intro b hb
    apply bindSound (addTracking hp fm fd hb hb)
    intro d hd
    cases bit : k.bodd
    · simpa only [bit,Bool.false_eq_true,if_false,sound] using hd
    · simpa only [bit,if_true] using addTracking hp fm fd hd ha

theorem stagesTracking (hp : p∣n) {f : (ZMod n)[X]} {a : Pair (ZMod n)}
    (fm : f.Monic) (fd : f.natDegree=5) (ha : GoodAt hp f a) (ks : List ℕ) :
    sound n (GoodAt hp f) (stages f ks a) := by
  induction ks generalizing a with
  | nil => exact ha
  | cons k ks ih =>
    rw [stages]
    apply bindSound (powerTracking hp fm fd ha k)
    exact fun _ h => ih h

def localFlag (ks : List ℕ) (x : Tape p) : Option Bool :=
  if h : GuardedCantorSetup.fieldValid x then
    let a := GuardedCantorSetup.makeInput x (isUnit_iff_ne_zero.mpr h.1)
    match stages a.f ks a.point with
    | .ok z => some (decide (z.u.natDegree=0))
    | _ => none
  else none

theorem localFlagTotal (ks : List ℕ) (x : Tape p) (hx : GuardedCantorSetup.fieldValid x) :
    ∃ b, localFlag ks x=some b := by
  unfold localFlag
  rw [dif_pos hx]
  let a := GuardedCantorSetup.makeInput x (isUnit_iff_ne_zero.mpr hx.1)
  have t := stagesTracking (dvd_refl p) a.monic a.degree
    (GuardedCantorSetup.makeInputGoodAt (dvd_refl p) x (isUnit_iff_ne_zero.mpr hx.1)) ks
  change ∃ b, (match stages a.f ks a.point with
    | .ok z => some (decide (z.u.natDegree=0))
    | _ => none) =some b
  generalize e : stages a.f ks a.point=r
  change sound p _ (stages a.f ks a.point) at t
  rw [e] at t
  cases r with
  | ok z => exact ⟨_,rfl⟩
  | invalid => exact t.elim
  | factor d =>
    have c : proper p d := t
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp c.2.2 with e | e
    · exact (ne_of_gt c.1 e).elim
    · exact (ne_of_lt c.2.1 e).elim

theorem localFlagSpecializes (hp : p∣n) (ks : List ℕ) (x : Tape n)
    (u : IsUnit (GuardedCantorSetup.lead x))
    (checks : ∀ a∈GuardedCantorSetup.guardScalars x,IsUnit a)
    (z : Pair (ZMod n))
    (h : stages (GuardedCantorSetup.makeInput x u).f ks (GuardedCantorSetup.makeInput x u).point=.ok z) :
    localFlag ks (GuardedCantorSetup.component hp x)=some (decide ((z.u.map (red hp)).natDegree=0)) := by
  let a := GuardedCantorSetup.makeInput x u
  have valid := GuardedCantorSetup.acceptedAt hp x u checks
  let ar := GuardedCantorSetup.makeInput (GuardedCantorSetup.component hp x)
    (isUnit_iff_ne_zero.mpr valid.1)
  have maps := GuardedCantorSetup.scaledSpecialization hp x u
  have eqf : a.f.map (red hp)=ar.f := maps.1
  have eqp : a.point.map (red hp)=ar.point := maps.2
  have e := (stagesSpecializes hp a.monic a.degree (GuardedCantorSetup.makeInputGoodAt hp x u) ks h).2
  unfold localFlag
  rw [dif_pos valid]
  change (match stages ar.f ks ar.point with
    | .ok r => some (decide (r.u.natDegree=0))
    | _ => none) = _
  rw [←eqf,←eqp,e]
  rfl

def verifiedSplit (ks : List ℕ) (x : Tape n) : Prop :=
  ∃ d, GuardedCantorEndpoint.trial GuardedCantorSetup.setup ks x=.factor d ∧ proper n d

/-- Original fair-bit block probability for the actual eight-coordinate
guarded program. The premise prices only the useful local tape fibres. -/
theorem actualBlockProbability {q : ℕ} [NeZero q] [Fact q.Prime] [Fact (1<q)]
    (h : p*q∣n) (cop : p.Coprime q) (ks : List ℕ) (G : Finset (Tape p))
    (useful : ∀ x∈G,GuardedCantorSetup.fieldValid x)
    (enough : ∀ b : Bool,G.card≤3*(G.filter (fun x=>(localFlag ks x).getD false=b)).card) :
    (G.card:ℝ)/(768*(p:ℝ)^8)≤
      (Nat.card {b : Bits n // inRange b ∧ verifiedSplit ks (fromBits b)}:ℝ)/((2:ℝ)^n.size)^8 := by
  refine checkedTerminalProbability h cop Fact.out Fact.out G
    (fun x=>(localFlag ks x).getD false) (localFlag ks) (verifiedSplit ks) enough ?_
  intro x hg no
  let hp : p∣n := (dvd_mul_right p q).trans h
  let hq : q∣n := (dvd_mul_left q p).trans h
  have up : GuardedCantorSetup.fieldValid (GuardedCantorSetup.component hp x) := useful _ hg
  have s := GuardedCantorSetup.setupFromUseful hp x up
  generalize eq : GuardedCantorSetup.setup x=r at s
  cases r with
  | invalid => exact s.elim
  | factor d =>
    exact (no ⟨d,by simp only [GuardedCantorEndpoint.trial,eq,Result.bind],s⟩).elim
  | ok a =>
    obtain ⟨⟨u,rfl⟩,checks⟩ := s
    let a := GuardedCantorSetup.makeInput x u
    have t := stagesTracking hp a.monic a.degree (GuardedCantorSetup.makeInputGoodAt hp x u) ks
    generalize er : stages a.f ks a.point=r at t
    cases r with
    | invalid => exact t.elim
    | factor d =>
      exact (no ⟨d,by simpa only [GuardedCantorEndpoint.trial,eq,Result.bind] using er,t⟩).elim
    | ok z =>
      have monic : z.u.Monic := t.monic
      refine ⟨z.u,monic,?_,?_⟩
      · change (localFlag ks (GuardedCantorSetup.component hp x)).getD false=_
        rw [localFlagSpecializes hp ks x u checks z er,Option.getD_some]
      · change localFlag ks (GuardedCantorSetup.component hq x)=_
        exact localFlagSpecializes hq ks x u checks z er

def primeStages (a z : ℕ) : List ℕ :=
  (((List.range (z+1)).filter fun l => decide (3≤l ∧ l.Prime)).map
    fun l => l^(Nat.log l (16*a^2)))

theorem primeStagesOdd (a z : ℕ) : Odd (primeStages a z).prod := by
  have oddEntries (l : ℕ) (h : l∈(List.range (z+1)).filter (fun l => decide (3≤l ∧ l.Prime))) :
      Odd (l^(Nat.log l (16*a^2))) := by
    obtain ⟨_,h⟩ := List.mem_filter.mp h
    have b := of_decide_eq_true h
    exact (b.2.odd_of_ne_two (by omega)).pow
  have oddProduct (is : List ℕ) (hh : ∀ l∈is,Odd l) : Odd is.prod := by
    induction is with
    | nil => exact odd_one
    | cons l is ih =>
      rw [List.prod_cons]
      exact (hh l List.mem_cons_self).mul
        (ih (fun x h => hh x (List.mem_cons_of_mem _ h)))
  apply oddProduct
  intro l hl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  exact oddEntries i hi

theorem primeStagesCover {a z m : ℕ} (mOdd : Odd m) (small : m≤16*a^2)
    (smooth : ∀ l,l.Prime → l∣m → l≤z) : m∣(primeStages a z).prod := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro l k lp div
  by_cases k0 : k=0
  · simp [k0]
  have pos : 0<m := by obtain ⟨r,hr⟩ := mOdd; omega
  have ld : l∣m := (dvd_pow_self l k0).trans div
  have ne2 : l≠2 := fun h => (Nat.not_even_iff_odd.mpr mOdd) (even_iff_two_dvd.mpr (h ▸ ld))
  have l3 : 3≤l := by have := lp.two_le; omega
  have lz := smooth l lp ld
  have cap := Nat.le_log_of_pow_le lp.one_lt ((Nat.le_of_dvd pos div).trans small)
  have inside : l∈(List.range (z+1)).filter (fun l => decide (3≤l ∧ l.Prime)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨l3,lp⟩⟩
  exact (pow_dvd_pow l cap).trans (List.dvd_prod (List.mem_map.mpr ⟨l,inside,rfl⟩))

theorem primeStagesLength (a z : ℕ) : (primeStages a z).length≤z+1 := by
  unfold primeStages
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (le_of_eq List.length_range)

theorem primeStagesBitBound {a z k : ℕ} (an : a≠0) (h : k∈primeStages a z) :
    k.size≤(16*a^2).size := by
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
  exact Nat.size_le_size (Nat.pow_log_le_self _ (mul_ne_zero (by decide) (pow_ne_zero _ an)))

theorem scheduledBlockProbability {q : ℕ} [NeZero q] [Fact q.Prime] [Fact (1<q)]
    (h : p*q∣n) (cop : p.Coprime q) (z : ℕ) (G : Finset (Tape p))
    (useful : ∀ x∈G,GuardedCantorSetup.fieldValid x)
    (enough : ∀ b : Bool,
      G.card≤3*(G.filter (fun x=>(localFlag (primeStages n z) x).getD false=b)).card) :
    (G.card:ℝ)/(768*(p:ℝ)^8)≤
      (Nat.card {b : Bits n // inRange b ∧ verifiedSplit (primeStages n z) (fromBits b)}:ℝ)/
        ((2:ℝ)^n.size)^8 :=
  actualBlockProbability h cop (primeStages n z) G useful enough

#print axioms normalizeSpecializes
#print axioms exactSpecializes
#print axioms euclidSpecializes
#print axioms composeSpecializes
#print axioms reduceSpecializes
#print axioms stagesSpecializes
#print axioms stagesTracking
#print axioms localFlagTotal
#print axioms actualBlockProbability
#print axioms scheduledBlockProbability
#print axioms primeStagesCover

end GuardedCantorSpecialize
