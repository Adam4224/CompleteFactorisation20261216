module

public import GenusTwoCompositeDraw
public import CantorReduction

@[expose] public section

/-! Astra 6.2. Guarded polynomial operations for the genus-two computation
over the original composite coefficient ring. -/
noncomputable section
namespace GuardedCantorArithmetic
open Polynomial GenusTwoCompositeDraw
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

inductive Result (A : Type*) where
  | ok (x : A)
  | factor (d : ℕ)
  | invalid

def proper (n d : ℕ) : Prop := 1<d ∧ d<n ∧ d∣n

def sound (n : ℕ) (P : A→Prop) : Result A→Prop
  | .ok x => P x
  | .factor d => proper n d
  | .invalid => False

def Result.bind (r : Result A) (f : A→Result B) : Result B :=
  match r with
  | .ok x => f x
  | .factor d => .factor d
  | .invalid => .invalid

theorem bindSound {n : ℕ} {P : A→Prop} {Q : B→Prop} {r : Result A}
    (h : sound n P r) {f : A→Result B} (step : ∀x,P x → sound n Q (f x)) :
    sound n Q (r.bind f) := by
  cases r with
  | ok x => exact step x h
  | factor d => exact h
  | invalid => exact h

variable {n p : ℕ}

/-- A globally nonzero polynomial that vanishes at even one prime
component exposes a proper divisor before it may be treated as zero. -/
theorem zeroAtOnePrimeFactor [NeZero n] (hp : p∣n) (pp : p.Prime)
    {f : (ZMod n)[X]} (vanishes : f.map (red hp)=0) (nz : f≠0) :
    GenusTwoCompositeDraw.test f.leadingCoeff=.factor (f.leadingCoeff.val.gcd n) := by
  have z : red hp f.leadingCoeff=0 := by
    change red hp (f.coeff f.natDegree)=0
    rw [←coeff_map,vanishes,coeff_zero]
  have non : f.leadingCoeff≠0 := fun h => nz (leadingCoeff_eq_zero.mp h)
  have fact := nonunitGcd hp pp _ z non
  unfold GenusTwoCompositeDraw.test
  rw [if_neg non,if_neg (ne_of_gt fact.1)]

def exactDivide (f g : (ZMod n)[X]) : Result ((ZMod n)[X]) :=
  match GenusTwoCompositeDraw.test (f %ₘ g).leadingCoeff with
  | .zero => .ok (f /ₘ g)
  | .unit => .invalid
  | .factor d => .factor d

theorem exactDivideSound [NeZero n] (hp : p∣n) (pp : p.Prime)
    (f g : (ZMod n)[X]) (monic : g.Monic) (divides : g.map (red hp)∣f.map (red hp)) :
    sound n (fun h => f=g*h ∧ h.map (red hp)=f.map (red hp) /ₘ g.map (red hp))
      (exactDivide f g) := by
  have rem : (f %ₘ g).map (red hp)=0 := by
    rw [map_modByMonic _ monic,(modByMonic_eq_zero_iff_dvd (monic.map _)).mpr divides]
  by_cases zero : f %ₘ g=0
  · have guard : GenusTwoCompositeDraw.test (f %ₘ g).leadingCoeff=.zero := by
      simp [GenusTwoCompositeDraw.test,zero]
    rw [exactDivide,guard]
    refine ⟨?_,map_divByMonic _ monic⟩
    have e := modByMonic_add_div f g
    rw [zero,zero_add] at e
    exact e.symm
  · rw [exactDivide,zeroAtOnePrimeFactor hp pp rem zero]
    apply nonunitGcd hp pp
    · change red hp ((f %ₘ g).coeff (f %ₘ g).natDegree)=0
      rw [←coeff_map,rem,coeff_zero]
    · exact fun e => zero (leadingCoeff_eq_zero.mp e)

/-- The scaling coefficient is kept for the Bézout update. The zero
polynomial is returned with scaling coefficient one. -/
def normalize (f : (ZMod n)[X]) : Result ((ZMod n)[X]×ZMod n) :=
  match GenusTwoCompositeDraw.test f.leadingCoeff with
  | .zero => .ok (0,1)
  | .unit => .ok (C f.leadingCoeff⁻¹*f,f.leadingCoeff⁻¹)
  | .factor d => .factor d

def normalized {n : ℕ} (f : (ZMod n)[X]) (a : (ZMod n)[X]×ZMod n) : Prop :=
  a.1=C a.2*f ∧ IsUnit a.2 ∧ (a.1=0 ∨ a.1.Monic)

theorem normalizeSound [NeZero n] [Fact (1<n)] (f : (ZMod n)[X]) :
    sound n (normalized f) (normalize f) := by
  unfold normalize
  generalize eq : GenusTwoCompositeDraw.test f.leadingCoeff=guard
  have s := testSound f.leadingCoeff
  rw [eq] at s
  cases guard with
  | zero =>
    change f.leadingCoeff=0 at s
    have f0 := leadingCoeff_eq_zero.mp s
    exact ⟨by simp [f0],isUnit_one,Or.inl rfl⟩
  | unit =>
    change IsUnit f.leadingCoeff at s
    have m := ZMod.inv_mul_of_unit f.leadingCoeff s
    refine ⟨rfl,IsUnit.of_mul_eq_one _ m,Or.inr ?_⟩
    unfold Monic
    rw [leadingCoeff_mul',leadingCoeff_C,m]
    rw [leadingCoeff_C,m]
    exact one_ne_zero
  | factor d => exact s

private theorem invMap [NeZero n] (hp : p∣n) {x : ZMod n} (u : IsUnit x) :
    red hp x⁻¹=(red hp x)⁻¹ := by
  apply (ZMod.inv_eq_of_mul_eq_one p _ _ _).symm
  rw [←map_mul,ZMod.mul_inv_of_unit _ u,map_one]

def fieldNormalize {K : Type*} [Field K] (f : K[X]) : K[X]×K :=
  if f=0 then (0,1) else (C f.leadingCoeff⁻¹*f,f.leadingCoeff⁻¹)

theorem normalizeMaps [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (f g : (ZMod n)[X]) (c : ZMod n) (h : normalize f=.ok (g,c)) :
    fieldNormalize (f.map (red hp))=(g.map (red hp),red hp c) := by
  unfold normalize at h
  generalize e : GenusTwoCompositeDraw.test f.leadingCoeff=x at h
  have t := testSound f.leadingCoeff
  rw [e] at t
  cases x with
  | zero =>
    have fg : f=0 := leadingCoeff_eq_zero.mp t
    cases h
    simp [fieldNormalize,fg]
  | unit =>
    change IsUnit f.leadingCoeff at t
    have unit : IsUnit (red hp f.leadingCoeff) := t.map _
    have ne : red hp f.leadingCoeff≠0 := unit.ne_zero
    have m0 : f.map (red hp)≠0 := fun h => ne (by
      rw [←leadingCoeff_map_of_leadingCoeff_ne_zero _ ne,h,leadingCoeff_zero])
    cases h
    simp only [fieldNormalize,if_neg m0,Polynomial.map_mul,map_C,
      leadingCoeff_map_of_leadingCoeff_ne_zero _ ne,invMap hp t]
  | factor d => contradiction

structure Bezout (R : Type*) [Semiring R] where
  d : R[X]
  s : R[X]
  t : R[X]

def certificate {R : Type*} [CommRing R] (f g : R[X]) (h : Bezout R) : Prop :=
  h.d=h.s*f+h.t*g ∧ h.d∣f ∧ h.d∣g ∧ (h.d=0 ∨ h.d.Monic)

def euclid : ℕ → (ZMod n)[X] → (ZMod n)[X] → Result (Bezout (ZMod n))
  | 0, _, _ => .invalid
  | fuel+1, f, g => (normalize g).bind fun z =>
    if z.1=0 then (normalize f).bind fun w => .ok ⟨w.1,C w.2,0⟩
    else
      let q := f /ₘ z.1
      let r := f %ₘ z.1
      (euclid fuel z.1 r).bind fun h => .ok ⟨h.d,h.t,(h.s-h.t*q)*C z.2⟩

def needed {n : ℕ} (g : (ZMod n)[X]) : ℕ :=
  if g=0 then 1 else g.natDegree+2

private theorem unscale {R : Type*} [CommRing R] {d g : R[X]} {c : R}
    (u : IsUnit c) (hd : d∣C c*g) : d∣g := by
  obtain ⟨v, hv⟩ := (u.map (C : R →+* R[X])).exists_left_inv
  have m := dvd_mul_of_dvd_right hd v
  rw [←mul_assoc,hv,one_mul] at m
  exact m

theorem euclidSound [NeZero n] [Fact (1<n)] (fuel : ℕ)
    (f g : (ZMod n)[X]) (enough : needed g≤fuel) :
    sound n (certificate f g) (euclid fuel f g) := by
  induction fuel generalizing f g with
  | zero =>
    unfold needed at enough
    split at enough <;> omega
  | succ fuel ih =>
    rw [euclid]
    apply bindSound (normalizeSound g)
    intro z zn
    obtain ⟨ze,zu,zm⟩ := zn
    by_cases z0 : z.1=0
    · rw [if_pos z0]
      apply bindSound (normalizeSound f)
      intro w wn
      rcases wn with ⟨we,wu,wm⟩
      have g0 : g=0 := by
        obtain ⟨v,hv⟩ := (zu.map (C : ZMod n →+* (ZMod n)[X])).exists_left_inv
        apply_fun (v * ·) at ze
        rw [z0,mul_zero,←mul_assoc,hv,one_mul] at ze
        exact ze.symm
      change certificate f g ⟨w.1,C w.2,0⟩
      refine ⟨by simpa using we,unscale wu (we ▸ dvd_refl w.1),?_,wm⟩
      rw [g0]
      exact dvd_zero _
    · rw [if_neg z0]
      have monic := zm.resolve_left z0
      have gn : g≠0 := fun g0 => z0 (by simp [ze,g0])
      have gdegree : z.1.natDegree≤g.natDegree := by
        rw [ze]
        simpa using (natDegree_mul_le :
          (C z.2*g).natDegree≤(C z.2).natDegree+g.natDegree)
      have left : 1≤fuel := by
        simp only [needed,if_neg gn] at enough
        omega
      have next : needed (f %ₘ z.1)≤fuel := by
        unfold needed
        split
        · exact left
        next r0 =>
          have strict := natDegree_lt_natDegree r0 (degree_modByMonic_lt f monic)
          simp only [needed,if_neg gn] at enough
          omega
      apply bindSound (ih z.1 (f %ₘ z.1) next)
      intro h hh
      rcases hh with ⟨he,hdz,hdr,hm⟩
      have rem := modByMonic_add_div f z.1
      have hf : h.d∣f := by
        rw [←rem]
        exact dvd_add hdr (dvd_mul_of_dvd_left hdz _)
      have hg : h.d∣g := unscale zu (ze ▸ hdz)
      change certificate f g ⟨h.d,h.t,(h.s-h.t*(f /ₘ z.1))*C z.2⟩
      refine ⟨?_,hf,hg,hm⟩
      calc
        h.d = h.s*z.1+h.t*(f %ₘ z.1) := he
        _ = h.t*((f %ₘ z.1)+z.1*(f /ₘ z.1))+
            (h.s-h.t*(f /ₘ z.1))*z.1 := by ring
        _ = h.t*f+(h.s-h.t*(f /ₘ z.1))*C z.2*g := by
            rw [rem,ze]
            ring

def Bezout.map {R S : Type*} [CommRing R] [CommRing S] (φ : R→+*S)
    (h : Bezout R) : Bezout S := ⟨h.d.map φ,h.s.map φ,h.t.map φ⟩

theorem certificateMap {R S : Type*} [CommRing R] [CommRing S] (φ : R→+*S)
    {f g : R[X]} {h : Bezout R} (cert : certificate f g h) :
    certificate (f.map φ) (g.map φ) (h.map φ) := by
  rcases cert with ⟨eq,hf,hg,hd⟩
  refine ⟨?_,map_dvd (mapRingHom φ) hf,map_dvd (mapRingHom φ) hg,?_⟩
  · change h.d.map φ=h.s.map φ*f.map φ+h.t.map φ*g.map φ
    rw [←Polynomial.map_mul,←Polynomial.map_mul,←Polynomial.map_add,←eq]
  · exact hd.elim (fun e => Or.inl (by simp [Bezout.map,e])) (fun e => Or.inr (e.map φ))

#print axioms exactDivideSound
#print axioms normalizeMaps
#print axioms euclidSound
#print axioms certificateMap

end GuardedCantorArithmetic
