module

public import BitCantorStageCursor

@[expose] public section

/-! Width invariants on the dense lists at the actual genus-two call
boundaries. Polynomial degree alone would leave trailing zeros unchecked. -/
noncomputable section
namespace BitYPre

open Polynomial GuardedCantorArithmetic BitCantorDenseCoefficients
open BitCantorDenseDegree (trim trim_eq lc)
open BitCantorDenseStep (Pair pairImage)
open BitCantorDenseSetup (rawU rawV rawF)
open GuardedCantorScalar (GoodAt)
open scoped Polynomial

def Compact {R : Type*} [CommRing R] (p : Dense R) : Prop :=
  p=[] ∨ (poly p).coeff (p.length-1) ≠ 0

theorem trim_compact {R : Type*} [CommRing R] [DecidableEq R] (p : Dense R) : Compact (trim p) := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    unfold trim
    cases cut : trim p with
    | nil =>
      simp only
      split
      · exact Or.inl rfl
      · next nonzero => exact Or.inr (by simpa [poly] using nonzero)
    | cons b rest =>
      rw [cut] at ih
      have prev : (poly (b::rest)).coeff rest.length ≠ 0 := by
        simpa only [Compact,List.cons_ne_nil,false_or,List.length_cons,Nat.add_sub_cancel] using ih
      right
      simp only [List.length_cons,Nat.add_sub_cancel,poly,coeff_add,coeff_C,
        Nat.succ_ne_zero,ite_false,zero_add,Polynomial.coeff_X_mul]
      simpa only [poly,coeff_add,coeff_C] using prev

theorem compact_length {R : Type*} [CommRing R] {p : Dense R} (h : Compact p) :
    p.length ≤ (poly p).natDegree+1 := by
  rcases h with rfl|nz
  · exact Nat.zero_le _
  · have k := le_natDegree_of_ne_zero nz
    omega

theorem dense_add_length {R : Type*} [Add R] (a b : Dense R) :
    (add a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons a q ih =>
    cases b with
    | nil => simp [add]
    | cons b r => simp only [add,List.length_cons,ih]; omega

theorem dense_mul_length {R : Type*} [Add R] [Mul R] [Zero R] (a b : Dense R) :
    (mul a b).length ≤ a.length+b.length := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons a q ih =>
    simp only [mul,dense_add_length,scale,List.length_map,List.length_cons]
    exact max_le (by omega) (by omega)

theorem variableScale_length {R : Type*} [CommRing R] (c : R) (p : Dense R) :
    (BitCantorDenseSetup.variableScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a q ih => simp [BitCantorDenseSetup.variableScale,scale,ih]

theorem setup_raw_width {n : ℕ} (x : GenusTwoCompositeDraw.Tape n) :
    (BitCantorDenseSetup.rawF x).length ≤ 7 ∧ (BitCantorDenseSetup.rawU x).length ≤ 3 ∧
      (BitCantorDenseSetup.rawV x).length ≤ 2 := by
  have u : (rawU x).length ≤ 3 := by
    simp [rawU,dense_add_length,fromFn,BitCantorDenseCoefficients.monomial]
  have v : (rawV x).length ≤ 2 := by simp [rawV,fromFn]
  have f : (rawF x).length ≤ 7 := by
    unfold rawF
    rw [dense_add_length]
    refine max_le ((dense_mul_length _ _).trans ?_) ?_
    · simpa only [fromFn,List.length_ofFn] using Nat.add_le_add_right u 4
    · change (mul (mul [1] (rawV x)) (rawV x)).length ≤ 7
      have one := dense_mul_length [1] (rawV x)
      exact (dense_mul_length _ _).trans (by simp only [List.length_singleton] at one; omega)
  exact ⟨f,u,v⟩

theorem bind_ok {A B : Type*} {r : Result A} {k : A → Result B} {x : B}
    (h : r.bind k = .ok x) : ∃ a, r = .ok a ∧ k a = .ok x := by
  cases r with
  | ok a => exact ⟨a,rfl,h⟩
  | factor d => cases h
  | invalid => cases h

variable {n p : ℕ} [NeZero n] [Fact (1<n)]

theorem setup_dense_width {x : GenusTwoCompositeDraw.Tape n} {v : BitCantorDenseSetup.Prepared n}
    (hit : BitCantorDenseSetup.setup x = .ok v) : v.f.length ≤ 7 ∧ v.u.length ≤ 3 ∧ v.v.length ≤ 2 := by
  have hit' : (BitCantorDenseSetup.guard (GuardedCantorSetup.lead x)).bind (fun _ =>
      (BitCantorDenseSetup.guards (BitCantorDenseSetup.scalars x)).bind fun _ => .ok (BitCantorDenseSetup.prepared x)) = .ok v := hit
  obtain ⟨_,_,next⟩ := bind_ok hit'
  obtain ⟨_,_,last⟩ := bind_ok next
  have eq := Result.ok.inj last
  subst v
  simpa only [BitCantorDenseSetup.prepared,BitCantorDenseSetup.scaled,scale,List.length_map,
    variableScale_length] using setup_raw_width x

private theorem reference_setup_ok {x : GenusTwoCompositeDraw.Tape n} {v : GuardedCantorEndpoint.Input n}
    (h : GuardedCantorSetup.setup x = .ok v) : ∃ u : IsUnit (GuardedCantorSetup.lead x),
    GuardedCantorSetup.makeInput x u = v := by
  unfold GuardedCantorSetup.setup at h
  obtain ⟨unit,_,rest⟩ := bind_ok h
  obtain ⟨_,_,last⟩ := bind_ok rest
  exact ⟨unit.down,Result.ok.inj last⟩

theorem setup_good [Fact p.Prime] (hp : p∣n) {x : GenusTwoCompositeDraw.Tape n} {v : BitCantorDenseSetup.Prepared n}
    (hit : BitCantorDenseSetup.setup x = .ok v) :
    (poly v.f).Monic ∧ (poly v.f).natDegree = 5 ∧ GoodAt hp (poly v.f) (pairImage ⟨v.u,v.v⟩) := by
  have eq := BitCantorDenseSetup.setup_eq x
  rw [hit] at eq
  generalize ref : GuardedCantorSetup.setup x = r at eq
  cases r with
  | invalid => cases eq
  | factor d => cases eq
  | ok q =>
    obtain ⟨u,rfl⟩ := reference_setup_ok ref
    have e := Result.ok.inj eq
    have f := congrArg Prod.fst e
    have point := congrArg Prod.snd e
    change poly v.f = (GuardedCantorSetup.makeInput x u).f at f
    change pairImage ⟨v.u,v.v⟩ = (GuardedCantorSetup.makeInput x u).point at point
    rw [f,point]
    exact ⟨(GuardedCantorSetup.makeInput x u).monic,(GuardedCantorSetup.makeInput x u).degree,
      GuardedCantorSetup.makeInputGoodAt hp x u⟩

private theorem compose_compact {f : Dense (ZMod n)} {a b v : Pair n}
    (hit : BitCantorDenseStep.compose f a b = .ok v) : Compact v.u ∧ Compact v.v := by
  unfold BitCantorDenseStep.compose at hit
  obtain ⟨h,_,h₁⟩ := bind_ok hit
  obtain ⟨q,_,h₂⟩ := bind_ok h₁
  obtain ⟨r,_,h₃⟩ := bind_ok h₂
  obtain ⟨w,_,last⟩ := bind_ok h₃
  have eq := Result.ok.inj last
  subst v
  exact ⟨trim_compact _,trim_compact _⟩

private theorem normalize_compact {p : Dense (ZMod n)} {v : Dense (ZMod n) × ZMod n}
    (hit : BitCantorDenseEuclid.normalize p = .ok v) : Compact v.1 := by
  unfold BitCantorDenseEuclid.normalize at hit
  dsimp only at hit
  split at hit
  · have eq := Result.ok.inj hit
    subst v
    exact Or.inl rfl
  · have eq := Result.ok.inj hit
    subst v
    exact trim_compact _
  · cases hit

theorem add_compact {f : Dense (ZMod n)} {a b v : Pair n}
    (hit : BitCantorDenseStep.addPoint f a b = .ok v) : Compact v.u ∧ Compact v.v := by
  unfold BitCantorDenseStep.addPoint at hit
  obtain ⟨mid,headed,last⟩ := bind_ok hit
  unfold BitCantorDenseStep.reduce at last
  split at last
  · rw [← Result.ok.inj last]
    exact compose_compact headed
  · obtain ⟨_,_,next⟩ := bind_ok last
    obtain ⟨raw,norm,done⟩ := bind_ok next
    have eq := Result.ok.inj done
    subst v
    exact ⟨normalize_compact norm,trim_compact _⟩

theorem add_good [Fact p.Prime] (hp : p∣n) {f : Dense (ZMod n)} {a b v : Pair n}
    (fm : (poly f).Monic) (fd : (poly f).natDegree = 5) (ha : GoodAt hp (poly f) (pairImage a))
    (hb : GoodAt hp (poly f) (pairImage b)) (hit : BitCantorDenseStep.addPoint f a b = .ok v) :
    GoodAt hp (poly f) (pairImage v) ∧ v.u.length ≤ 3 ∧ v.v.length ≤ 2 := by
  have eq := BitCantorDenseStep.add_eq_reference f a b
  rw [hit] at eq
  have sound := GuardedCantorStep.addSound hp (poly f) (pairImage a) (pairImage b)
    fm fd ha.monic hb.monic ha.reduced hb.reduced ha.valid hb.valid
  rw [← eq] at sound
  obtain ⟨mono,reduced,valid,_⟩ := sound
  obtain ⟨uc,vc⟩ := add_compact hit
  have u := compact_length uc
  have v' := compact_length vc
  obtain ⟨ud,vd⟩ := reduced
  change (poly v.u).natDegree ≤ 2 at ud
  change (poly v.v).degree < (poly v.u).degree at vd
  have vb : (poly v.v).natDegree ≤ 1 := by
    by_cases hz : poly v.v = 0
    · simp [hz]
    · have lt := natDegree_lt_natDegree hz vd
      omega
  exact ⟨⟨mono,⟨ud,vd⟩,valid⟩,by omega,by omega⟩

def SmallPoint (hp : p∣n) (f : Dense (ZMod n)) (a : Pair n) : Prop :=
  GoodAt hp (poly f) (pairImage a) ∧ a.u.length ≤ 3 ∧ a.v.length ≤ 2

theorem setup_small [Fact p.Prime] (hp : p∣n) {x : GenusTwoCompositeDraw.Tape n} {v : BitCantorDenseSetup.Prepared n}
    (hit : BitCantorDenseSetup.setup x = .ok v) :
    v.f.length ≤ 7 ∧ (poly v.f).Monic ∧ (poly v.f).natDegree = 5 ∧ SmallPoint hp v.f ⟨v.u,v.v⟩ := by
  obtain ⟨fm,fd,g⟩ := setup_good hp hit
  have widths := setup_dense_width hit
  exact ⟨widths.1,fm,fd,g,widths.2.1,widths.2.2⟩

theorem identity_small [Fact p.Prime] (hp : p∣n) (f : Dense (ZMod n)) :
    SmallPoint hp f (BitCantorDenseScalar.identity n) := by
  have w : GoodAt hp (poly f) (pairImage (BitCantorDenseScalar.identity n)) := by
    rw [BitCantorDenseScalar.identity_eq]
    refine ⟨monic_one,⟨by simp [GuardedCantorScalar.identity],by simp [GuardedCantorScalar.identity]⟩,?_⟩
    simp only [GuardedCantorScalar.identity,GuardedCantorStep.Pair.map,GuardedCantorStep.admissible,
      Polynomial.map_one,Polynomial.map_zero]
    exact ⟨monic_one,one_dvd _⟩
  exact ⟨w,by simp [BitCantorDenseScalar.identity],by simp [BitCantorDenseScalar.identity]⟩

theorem add_small [Fact p.Prime] (hp : p∣n) {f : Dense (ZMod n)} {a b v : Pair n}
    (fm : (poly f).Monic) (fd : (poly f).natDegree = 5) (ha : SmallPoint hp f a)
    (hb : SmallPoint hp f b) (hit : BitCantorDenseStep.addPoint f a b = .ok v) : SmallPoint hp f v :=
  add_good hp fm fd ha.1 hb.1 hit

theorem scalar_small [Fact p.Prime] (hp : p∣n) {f : Dense (ZMod n)} {a v : Pair n}
    (fm : (poly f).Monic) (fd : (poly f).natDegree = 5) (ha : SmallPoint hp f a)
    (k : ℕ) (hit : BitCantorDenseScalar.power f a k = .ok v) : SmallPoint hp f v := by
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [BitCantorDenseScalar.power] at hit
    by_cases zero : k=0
    · rw [ite_eq_left zero] at hit
      rw [← Result.ok.inj hit]
      exact identity_small hp f
    · rw [ite_eq_right zero] at hit
      obtain ⟨b,first,haveDouble⟩ := bind_ok hit
      obtain ⟨d,db,last⟩ := bind_ok haveDouble
      have bs := ih k.div2 (Nat.binaryRec_decreasing zero) first
      have ds := add_small hp fm fd bs bs db
      split at last
      · exact add_small hp fm fd ds ha last
      · rwa [← Result.ok.inj last]

theorem stage_small [Fact p.Prime] (hp : p∣n) {f : Dense (ZMod n)} {a v : Pair n}
    (fm : (poly f).Monic) (fd : (poly f).natDegree = 5) (ha : SmallPoint hp f a)
    (l : ℕ) (hit : BitCantorStageCursor.advance f l a = .ok v) : SmallPoint hp f v := by
  unfold BitCantorStageCursor.advance at hit
  split at hit
  · exact scalar_small hp fm fd ha _ hit
  · rwa [← Result.ok.inj hit]

end BitYPre
