module

public import GuardedCantorArithmetic

@[expose] public section

/-! Astra 6.2. The guarded Cantor composition and reduction operations
and their ordinary specializations over every useful prime. -/
noncomputable section
namespace GuardedCantorStep
open Polynomial GuardedCantorArithmetic
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {n p : ℕ}

structure Pair (R : Type*) [Semiring R] where
  u : R[X]
  v : R[X]

def Pair.map {R S : Type*} [CommRing R] [CommRing S] (φ : R→+*S)
    (a : Pair R) : Pair S := ⟨a.u.map φ,a.v.map φ⟩

def admissible {R : Type*} [CommRing R] (f : R[X]) (a : Pair R) : Prop :=
  a.u.Monic ∧ a.u∣f-a.v^2

def Pair.reduced {R : Type*} [CommRing R] (a : Pair R) : Prop :=
  a.u.natDegree≤2 ∧ a.v.degree<a.u.degree

def threeBezout (a b c : (ZMod n)[X]) : Result (Bezout (ZMod n) × (ZMod n)[X]) :=
  (euclid 4 a b).bind fun h =>
  (euclid 4 h.d c).bind fun k => .ok (⟨k.d,k.s*h.s,k.s*h.t⟩,k.t)

def tripleCert {R : Type*} [CommRing R] (a b c : R[X]) (hk : Bezout R × R[X]) : Prop :=
  hk.1.d=hk.1.s*a+hk.1.t*b+hk.2*c ∧
    hk.1.d∣a ∧ hk.1.d∣b ∧ hk.1.d∣c ∧ hk.1.d.Monic

theorem threeBezoutSound [NeZero n] [Fact (1<n)] (a b c : (ZMod n)[X])
    (ma : a.Monic) (db : b.natDegree≤2) (dc : c.natDegree≤2) :
    sound n (tripleCert a b c) (threeBezout a b c) := by
  have need (d : (ZMod n)[X]) (bound : d.natDegree≤2) : needed d≤4 := by
    unfold needed
    split <;> omega
  unfold threeBezout
  apply bindSound (euclidSound 4 a b (need b db))
  intro h hcert
  apply bindSound (euclidSound 4 h.d c (need c dc))
  intro k kcert
  rcases hcert with ⟨he,ha,hb,_⟩
  rcases kcert with ⟨ke,kh,kc,km⟩
  have ka := kh.trans ha
  have non : k.d≠0 := by
    intro zero
    rw [zero,zero_dvd_iff] at ka
    exact ma.ne_zero ka
  change tripleCert a b c (⟨k.d,k.s*h.s,k.s*h.t⟩,k.t)
  refine ⟨?_,ka,kh.trans hb,kc,km.resolve_left non⟩
  change k.d=(k.s*h.s)*a+(k.s*h.t)*b+k.t*c
  rw [ke,he]
  ring

def numerator {R : Type*} [CommRing R] (f : R[X]) (a b : Pair R)
    (h : Bezout R × R[X]) : R[X] :=
  h.1.s*a.u*b.v+h.1.t*b.u*a.v+h.2*(a.v*b.v+f)

def compose (f : (ZMod n)[X]) (a b : Pair (ZMod n)) : Result (Pair (ZMod n)) :=
  (threeBezout a.u b.u (a.v+b.v)).bind fun h =>
  (exactDivide a.u h.1.d).bind fun q =>
  (exactDivide b.u h.1.d).bind fun r =>
  (exactDivide (numerator f a b h) h.1.d).bind fun w =>
  .ok ⟨q*r,w %ₘ (q*r)⟩

def compositionAt {K : Type*} [Field K] (f : K[X]) (a b z : Pair K) : Prop :=
  admissible f z ∧ ∃ g : CantorComposition.Input K[X],
    g.f=f ∧ g.d*g.a=a.u ∧ g.d*g.b=b.u ∧ g.v₁=a.v ∧ g.v₂=b.v ∧
      z.u=g.a*g.b ∧ z.v=g.W %ₘ z.u

private theorem compositionFromData {K : Type*} [Field K]
    (f : K[X]) (a b : Pair K) (h : Bezout K × K[X]) (q r w : K[X])
    (af : admissible f a) (bf : admissible f b)
    (hc : tripleCert a.u b.u (a.v+b.v) h)
    (qe : a.u=h.1.d*q) (re : b.u=h.1.d*r)
    (we : numerator f a b h=h.1.d*w) :
    compositionAt f a b ⟨q*r,w %ₘ (q*r)⟩ := by
  obtain ⟨A,ae⟩ := af.2
  obtain ⟨B,be⟩ := bf.2
  rcases hc with ⟨he,_,_,⟨c,ce⟩,dm⟩
  have be1 : h.1.s*q+h.1.t*r+h.2*c=1 := by
    apply mul_left_cancel₀ dm.ne_zero
    linear_combination -he-h.1.s*qe-h.1.t*re-h.2*ce
  let g : CantorComposition.Input K[X] :=
    ⟨f,h.1.d,q,r,c,a.v,b.v,A,B,h.1.s,h.1.t,h.2,dm.ne_zero,ce,
      by rw [ae,qe],by rw [be,re],be1⟩
  have wEq : w=g.W := by
    apply mul_left_cancel₀ dm.ne_zero
    change h.1.d*w=h.1.d*(h.1.s*q*b.v+h.1.t*r*a.v+h.2*g.C)
    have ge : h.1.d*g.C=f+a.v*b.v := g.numerator
    unfold numerator at we
    linear_combination -we+h.1.s*b.v*qe+h.1.t*a.v*re-h.2*ge
  have qm : q.Monic := dm.of_mul_monic_left (qe ▸ af.1)
  have rm : r.Monic := dm.of_mul_monic_left (re ▸ bf.1)
  have mo := qm.mul rm
  have wd : q*r∣f-w^2 := by
    rw [wEq]
    exact ⟨_,g.polynomial⟩
  have ed := modByMonic_add_div w (q*r)
  have vd : q*r∣f-(w %ₘ (q*r))^2 := by
    obtain ⟨k,ke⟩ := wd
    refine ⟨k+(w /ₘ (q*r))*(w+(w %ₘ (q*r))),?_⟩
    linear_combination ke-(w+(w %ₘ (q*r)))*ed
  exact ⟨⟨mo,vd⟩,g,rfl,qe.symm,re.symm,rfl,rfl,rfl,by rw [wEq]⟩

theorem composeSound [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (f : (ZMod n)[X]) (a b : Pair (ZMod n)) (am : a.u.Monic) (bm : b.u.Monic)
    (bfuel : b.u.natDegree≤2) (vfuel : (a.v+b.v).natDegree≤2)
    (af : admissible (f.map (GenusTwoCompositeDraw.red hp)) (a.map (GenusTwoCompositeDraw.red hp)))
    (bf : admissible (f.map (GenusTwoCompositeDraw.red hp)) (b.map (GenusTwoCompositeDraw.red hp))) :
    sound n (fun z => z.u.Monic ∧
      z.u.natDegree≤a.u.natDegree+b.u.natDegree ∧ z.v.degree<z.u.degree ∧
      compositionAt (f.map (GenusTwoCompositeDraw.red hp)) (a.map (GenusTwoCompositeDraw.red hp))
        (b.map (GenusTwoCompositeDraw.red hp)) (z.map (GenusTwoCompositeDraw.red hp)))
      (compose f a b) := by
  let φ := GenusTwoCompositeDraw.red hp
  have prime := (Fact.out : p.Prime)
  unfold compose
  apply bindSound (threeBezoutSound a.u b.u (a.v+b.v) am bfuel vfuel)
  intro h hc
  rcases hc with ⟨he,ha,hb,hc,hm⟩
  apply bindSound (exactDivideSound hp prime a.u h.1.d hm (_root_.map_dvd (mapRingHom φ) ha))
  intro q hq
  apply bindSound (exactDivideSound hp prime b.u h.1.d hm (_root_.map_dvd (mapRingHom φ) hb))
  intro r hr
  have vn : h.1.d.map φ ∣ (a.v*b.v+f).map φ := by
    have a' : h.1.d.map φ ∣ (f-a.v^2).map φ := by
      apply (_root_.map_dvd (mapRingHom φ) ha).trans
      change a.u.map φ ∣ (f-a.v^2).map φ
      rw [Polynomial.map_sub, Polynomial.map_pow]
      exact af.2
    have plus : h.1.d.map φ∣(a.v+b.v).map φ := _root_.map_dvd (mapRingHom φ) hc
    have sum := dvd_add a' (dvd_mul_of_dvd_right plus (a.v.map φ))
    convert sum using 1
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow]
    ring
  have wd : h.1.d.map φ ∣ (numerator f a b h).map φ := by
    unfold numerator
    rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (_root_.map_dvd (mapRingHom φ) ha) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (_root_.map_dvd (mapRingHom φ) hb) _) _))
      (dvd_mul_of_dvd_right vn _)
  apply bindSound (exactDivideSound hp prime _ _ hm wd)
  intro w hw
  have qm : q.Monic := hm.of_mul_monic_left (hq.1 ▸ am)
  have rm : r.Monic := hm.of_mul_monic_left (hr.1 ▸ bm)
  have mo := qm.mul rm
  have qdegree : q.natDegree≤a.u.natDegree := by
    rw [hq.1,hm.natDegree_mul qm]
    omega
  have rdegree : r.natDegree≤b.u.natDegree := by
    rw [hr.1,hm.natDegree_mul rm]
    omega
  change (q*r).Monic ∧ (q*r).natDegree≤a.u.natDegree+b.u.natDegree ∧
    (w %ₘ (q*r)).degree<(q*r).degree ∧ _
  refine ⟨mo,natDegree_mul_le.trans (Nat.add_le_add qdegree rdegree),degree_modByMonic_lt w mo,?_⟩
  let h' : Bezout (ZMod p) × (ZMod p)[X] := (h.1.map φ,h.2.map φ)
  have image (i j : (ZMod n)[X]) (e : i=h.1.d*j) : i.map φ=h'.1.d*j.map φ := by
    rw [e,Polynomial.map_mul]
    rfl
  have ht : tripleCert (a.u.map φ) (b.u.map φ) (a.v.map φ+b.v.map φ) h' := by
    refine ⟨?_,_root_.map_dvd (mapRingHom φ) ha,_root_.map_dvd (mapRingHom φ) hb,?_,hm.map φ⟩
    · simpa only [h',Bezout.map,Polynomial.map_add,Polynomial.map_mul] using
        congrArg (Polynomial.map φ) he
    · have plus : h.1.d.map φ∣(a.v+b.v).map φ := _root_.map_dvd (mapRingHom φ) hc
      simpa only [h',Bezout.map,Polynomial.map_add] using plus
  change compositionAt (f.map φ) (a.map φ) (b.map φ)
    ⟨(q*r).map φ,(w %ₘ (q*r)).map φ⟩
  rw [Polynomial.map_mul,map_modByMonic φ mo,Polynomial.map_mul]
  apply compositionFromData (f.map φ) (a.map φ) (b.map φ) h' (q.map φ) (r.map φ) (w.map φ)
    af bf ht (image _ _ hq.1) (image _ _ hr.1)
  simpa only [numerator,h',Bezout.map,Pair.map,Polynomial.map_add,Polynomial.map_mul] using image _ _ hw.1

def reduce (f : (ZMod n)[X]) (a : Pair (ZMod n)) : Result (Pair (ZMod n)) :=
  if a.u.natDegree≤2 then .ok a
  else (exactDivide (f-a.v^2) a.u).bind fun q =>
    (normalize q).bind fun z => .ok ⟨z.1,(-a.v) %ₘ z.1⟩

def reductionAt {K : Type*} [Field K] (f : K[X]) (a z : Pair K) : Prop :=
  admissible f z ∧ (z=a ∨ ∃ l : K, IsUnit l ∧
    f-a.v^2=C l*a.u*z.u ∧ z.v=(-a.v) %ₘ z.u)

private theorem nonsquare {K : Type*} [Field K] (f v : K[X])
    (df : f.natDegree=5) : f-v^2≠0 := by
  intro h
  have e := congrArg natDegree (sub_eq_zero.mp h)
  by_cases vz : v=0
  · simp [vz,df] at e
  · have vd : (v^2).natDegree=2*v.natDegree :=
      natDegree_pow' (pow_ne_zero 2 (fun z => vz (leadingCoeff_eq_zero.mp z)))
    rw [df,vd] at e
    omega

theorem reduceSound [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (f : (ZMod n)[X]) (a : Pair (ZMod n)) (fm : f.Monic) (fd : f.natDegree=5)
    (am : a.u.Monic) (ad : a.u.natDegree≤4) (av : a.v.degree<a.u.degree)
    (af : admissible (f.map (GenusTwoCompositeDraw.red hp)) (a.map (GenusTwoCompositeDraw.red hp))) :
    sound n (fun z => z.u.Monic ∧ z.reduced ∧
      reductionAt (f.map (GenusTwoCompositeDraw.red hp)) (a.map (GenusTwoCompositeDraw.red hp))
        (z.map (GenusTwoCompositeDraw.red hp))) (reduce f a) := by
  let φ := GenusTwoCompositeDraw.red hp
  have prime := (Fact.out : p.Prime)
  unfold reduce
  by_cases alo : a.u.natDegree≤2
  · rw [if_pos alo]
    exact ⟨am,⟨alo,av⟩,af,Or.inl rfl⟩
  rw [if_neg alo]
  have dv : a.u.map φ∣(f-a.v^2).map φ := by
    simpa only [Pair.map,Polynomial.map_sub,Polynomial.map_pow] using af.2
  apply bindSound (exactDivideSound hp prime _ _ am dv)
  intro q hq
  apply bindSound (normalizeSound q)
  intro z hz
  rcases hz with ⟨ze,zu,zm⟩
  obtain ⟨l,lu⟩ := zu.exists_left_inv
  have raw : q=C l*z.1 := by
    rw [ze,←mul_assoc,←map_mul,lu,map_one,one_mul]
  have qn : q≠0 := by
    intro q0
    have e := congrArg (Polynomial.map φ) hq.1
    rw [q0,Polynomial.map_sub,Polynomial.map_pow,mul_zero,Polynomial.map_zero] at e
    exact nonsquare (f.map φ) (a.v.map φ) ((fm.natDegree_map φ).trans fd) e
  have zn : z.1≠0 := fun z0 => qn (by rw [raw,z0,mul_zero])
  have monic := zm.resolve_left zn
  have vd : a.v.natDegree<a.u.natDegree := by
    by_cases v0 : a.v=0
    · rw [v0,natDegree_zero]
      omega
    · exact natDegree_lt_natDegree v0 av
  have numDegree : (f-a.v^2).natDegree≤a.u.natDegree+2 := by
    have sq : (a.v^2).natDegree≤2*a.v.natDegree := natDegree_pow_le
    have top := natDegree_sub_le f (a.v^2)
    rw [fd] at top
    exact top.trans (max_le (by omega) (by omega))
  have qdegree : q.natDegree≤2 := by
    rw [hq.1,am.natDegree_mul' qn] at numDegree
    omega
  have zdegree : z.1.natDegree≤2 := by
    rw [ze]
    have a : (C z.2*q).natDegree≤(C z.2).natDegree+q.natDegree := natDegree_mul_le
    exact a.trans (by simpa using qdegree)
  have rel : f.map φ-(a.v.map φ)^2=C (φ l)*(a.u.map φ)*(z.1.map φ) := by
    have e := congrArg (Polynomial.map φ) hq.1
    rw [raw] at e
    simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,map_C] at e
    rw [e]
    ring
  have lu' : IsUnit (φ l) := (IsUnit.of_mul_eq_one _ lu).map φ
  have mr := monic.map φ
  let w := -(a.v.map φ)
  have mulDiv := modByMonic_add_div w (z.1.map φ)
  have vrel : z.1.map φ∣ f.map φ-(w %ₘ (z.1.map φ))^2 := by
    refine ⟨C (φ l)*(a.u.map φ)+(w /ₘ (z.1.map φ))*(w+w %ₘ (z.1.map φ)),?_⟩
    have rel' : f.map φ-w^2=C (φ l)*(a.u.map φ)*(z.1.map φ) := by
      simpa only [w,neg_sq] using rel
    linear_combination rel'-(w+w %ₘ (z.1.map φ))*mulDiv
  refine ⟨monic,⟨zdegree,degree_modByMonic_lt _ monic⟩,?_,?_⟩
  · refine ⟨mr, ?_⟩
    change z.1.map φ ∣ f.map φ - (((-a.v) %ₘ z.1).map φ)^2
    rw [map_modByMonic φ monic, Polynomial.map_neg]
    exact vrel
  · refine Or.inr ⟨φ l,lu',rel,?_⟩
    change ((-a.v) %ₘ z.1).map φ = -(a.v.map φ) %ₘ z.1.map φ
    rw [map_modByMonic φ monic, Polynomial.map_neg]

def add (f : (ZMod n)[X]) (a b : Pair (ZMod n)) : Result (Pair (ZMod n)) :=
  (compose f a b).bind (reduce f)

theorem addSound [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (f : (ZMod n)[X]) (a b : Pair (ZMod n)) (fm : f.Monic) (fd : f.natDegree=5)
    (am : a.u.Monic) (bm : b.u.Monic) (ar : a.reduced) (br : b.reduced)
    (af : admissible (f.map (GenusTwoCompositeDraw.red hp)) (a.map (GenusTwoCompositeDraw.red hp)))
    (bf : admissible (f.map (GenusTwoCompositeDraw.red hp)) (b.map (GenusTwoCompositeDraw.red hp))) :
    sound n (fun z => z.u.Monic ∧ z.reduced ∧
      admissible (f.map (GenusTwoCompositeDraw.red hp)) (z.map (GenusTwoCompositeDraw.red hp)) ∧
      ∃ w : Pair (ZMod p),
        compositionAt (f.map (GenusTwoCompositeDraw.red hp)) (a.map (GenusTwoCompositeDraw.red hp))
          (b.map (GenusTwoCompositeDraw.red hp)) w ∧
        reductionAt (f.map (GenusTwoCompositeDraw.red hp)) w (z.map (GenusTwoCompositeDraw.red hp)))
      (add f a b) := by
  have vb (x : Pair (ZMod n)) (r : x.reduced) : x.v.natDegree≤2 := by
    by_cases h : x.v=0
    · simp [h]
    · exact (natDegree_lt_natDegree h r.2).le.trans r.1
  have vs : (a.v+b.v).natDegree≤2 :=
    (natDegree_add_le _ _).trans (max_le (vb a ar) (vb b br))
  unfold add
  apply bindSound (composeSound hp f a b am bm br.1 vs af bf)
  intro w hw
  have wd : w.u.natDegree≤4 := hw.2.1.trans (Nat.add_le_add ar.1 br.1)
  have law := reduceSound hp f w fm fd hw.1 wd hw.2.2.1 hw.2.2.2.1
  generalize eq : reduce f w=r
  rw [eq] at law
  cases r with
  | ok z => exact ⟨law.1,law.2.1,law.2.2.1,_,hw.2.2.2,law.2.2⟩
  | factor d => exact law
  | invalid => exact law

#print axioms threeBezoutSound
#print axioms composeSound
#print axioms reduceSound
#print axioms addSound

end GuardedCantorStep
