module

public import GuardedCantorUsefulTapes
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

/-! Astra 6.2. The finite set deleted by the initial Mumford guards. -/
noncomputable section
namespace GuardedCantorDeletion
open Polynomial GuardedCantorStep GuardedCantorAffine GuardedCantorUsefulTapes
open scoped Polynomial Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]
abbrev F (p : ℕ) := ZMod p

private def ordinates (f : (F p)[X]) (r : F p) := {y : F p // y^2=f.eval r}

private theorem ordinatesFinite (f : (F p)[X]) (r : F p) : Finite (ordinates f r) :=
  Finite.of_injective (fun y : ordinates f r => y.1) Subtype.val_injective

private theorem ordinatesCount (f : (F p)[X]) (r : F p) : Nat.card (ordinates f r)≤2 := by
  let h : (F p)[X] := X^2-C (f.eval r)
  have hn := X_pow_sub_C_ne_zero (by decide : 0<2) (f.eval r)
  letI := ordinatesFinite f r
  letI : Fintype (ordinates f r) := Fintype.ofFinite _
  let encode (y : ordinates f r) : {x //x∈h.roots.toFinset} :=
    ⟨y.1,by
      rw [Multiset.mem_toFinset,mem_roots hn]
      simp [IsRoot,h,y.2]⟩
  have e := Fintype.card_le_of_injective encode
    (fun a b e => Subtype.ext (congrArg (fun z : {x //x∈h.roots.toFinset} => z.1) e))
  rw [Fintype.card_coe] at e
  exact (Nat.card_eq_fintype_card.trans_le e).trans
    ((Multiset.toFinset_card_le h.roots).trans (card_roots_X_pow_sub_C (by decide) _))

private def points (f : (F p)[X]) := Σ r : F p, ordinates f r

private theorem pointsFinite (f : (F p)[X]) : Finite (points f) := by
  letI (r : F p) := ordinatesFinite f r
  unfold points
  infer_instance

private theorem pointsCount (f : (F p)[X]) : Nat.card (points f)≤2*p := by
  unfold points
  letI (r : F p) := ordinatesFinite f r
  letI (r : F p) : Fintype (ordinates f r) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  calc
    _ ≤ ∑ _r : F p,2 := Finset.sum_le_sum (fun r _ => Nat.card_eq_fintype_card.symm.trans_le (ordinatesCount f r))
    _ = 2*p := by simp [F,ZMod.card,mul_comm]

private theorem pairEqual (a b : Pair (F p)) (u : a.u=b.u) (v : a.v=b.v) : a=b := by
  cases a
  cases b
  simp_all

private theorem vSmall (f : (F p)[X]) (z : Reduced f) (uz : z.1.u.natDegree≤2) :
    z.1.v.natDegree≤1 := by
  by_cases v0 : z.1.v=0
  · simp [v0]
  · have vd := natDegree_lt_natDegree v0 z.2.2.2
    omega

private theorem ordinateAt (f : (F p)[X]) (z : Reduced f) {r : F p}
    (ur : z.1.u.eval r=0) : (z.1.v.eval r)^2=f.eval r := by
  have h := eval_eq_zero_of_dvd_of_eval_eq_zero z.2.1.2 ur
  rw [eval_sub,eval_pow] at h
  exact (sub_eq_zero.mp h).symm

def degreeZero (f : (F p)[X]) := {z : Reduced f // z.1.u.natDegree=0}
def degreeOne (f : (F p)[X]) := {z : Reduced f // z.1.u.natDegree=1}
def repeated (f : (F p)[X]) := {z : Reduced f // z.1.u.natDegree=2 ∧ ¬Squarefree z.1.u}

theorem degreeZeroBound (f : (F p)[X]) : Nat.card (degreeZero f)≤1 := by
  have form (z : degreeZero f) : z.1.1=⟨1,0⟩ := by
    have eq : z.1.1.u = 1 := by
      have lc : z.1.1.u.coeff 0 = 1 :=
        by simpa only [leadingCoeff, z.2] using z.1.2.1.1.leadingCoeff
      rw [eq_C_of_natDegree_eq_zero z.2, lc, map_one]
    have h := z.1.2.2.2
    rw [eq,degree_one] at h
    exact pairEqual _ _ eq (degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp h))
  have e : Function.Injective (fun _ : degreeZero f => ()) := by
    intro a b _
    exact Subtype.ext (Subtype.ext ((form a).trans (form b).symm))
  have c := Nat.card_le_card_of_injective _ e
  simpa using c

theorem degreeOneBound (f : (F p)[X]) : Nat.card (degreeOne f)≤2*p := by
  have U (z : degreeOne f) : z.1.1.u=X-C (-z.1.1.u.coeff 0) := by
    simpa only [map_neg,sub_neg_eq_add] using z.1.2.1.1.eq_X_add_C z.2
  have V (z : degreeOne f) : z.1.1.v=C (z.1.1.v.coeff 0) := by
    apply eq_C_of_natDegree_eq_zero
    by_cases h : z.1.1.v=0
    · simp [h]
    · have v := natDegree_lt_natDegree h z.1.2.2.2
      have u := z.2
      omega
  let encode (z : degreeOne f) : points f :=
    ⟨-z.1.1.u.coeff 0,⟨z.1.1.v.coeff 0,by
      have ur : z.1.1.u.eval (-z.1.1.u.coeff 0)=0 := by
        have e := congrArg (eval (-z.1.1.u.coeff 0)) (U z)
        simpa using e
      have e := ordinateAt f z.1 ur
      rwa [V z,eval_C] at e⟩⟩
  have inj : Function.Injective encode := by
    intro a b eq
    have l := congrArg Sigma.fst eq
    have v := congrArg (fun t : points f => t.2.1) eq
    change -a.1.1.u.coeff 0 = -b.1.1.u.coeff 0 at l
    change a.1.1.v.coeff 0 = b.1.1.v.coeff 0 at v
    apply Subtype.ext
    apply Subtype.ext
    exact pairEqual _ _ ((U a).trans ((congrArg (fun r => X-C r) l).trans (U b).symm))
      ((V a).trans ((congrArg C v).trans (V b).symm))
  letI := pointsFinite f
  exact (Nat.card_le_card_of_injective encode inj).trans (pointsCount f)

private theorem repeatedShape {f : (F p)[X]} (z : repeated f) :
    ∃ r : F p, z.1.1.u=(X-C r)^2 := by
  have bad := z.2.2
  unfold Squarefree at bad
  push_neg at bad
  obtain ⟨d,dd,du⟩ := bad
  have d0 : d≠0 := by
    intro n
    rw [n,mul_zero,zero_dvd_iff] at dd
    exact z.1.2.1.1.ne_zero dd
  have dp : 0<d.natDegree := by
    by_contra! h
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have cn : d.coeff 0≠0 := fun cn => d0 (by rwa [cn,map_zero] at e)
    exact du (e.symm ▸ (isUnit_iff_ne_zero.mpr cn).map C)
  have dl := natDegree_le_of_dvd dd z.1.2.1.1.ne_zero
  rw [natDegree_mul d0 d0,z.2.1] at dl
  have d1 : d.natDegree=1 := by omega
  let a := d.leadingCoeff
  have an : a≠0 := fun h => d0 (leadingCoeff_eq_zero.mp h)
  let D := C a⁻¹*d
  have dm : D.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ an)
  have DN : D.natDegree=1 := by
    rw [show D=C a⁻¹*d from rfl,natDegree_mul (by simpa using inv_ne_zero an) d0,natDegree_C,zero_add,d1]
  obtain ⟨q,qe⟩ := dd
  have Dd : D^2∣z.1.1.u := by
    refine ⟨(C a)^2*q,?_⟩
    have e : d=C a*D := by
      rw [show D=C a⁻¹*d from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ an,map_one,one_mul]
    rw [qe]
    rw [e]
    ring
  have eq := eq_of_monic_of_dvd_of_natDegree_le (dm.pow 2) z.1.2.1.1 Dd (by
    rw [dm.natDegree_pow,DN,z.2.1])
  refine ⟨-D.coeff 0,?_⟩
  calc
    _ = D^2 := eq
    _ = (X+C (D.coeff 0))^2 := congrArg (·^2) (dm.eq_X_add_C DN)
    _ = _ := by rw [map_neg,sub_neg_eq_add]

private theorem expandedOrdinate {f : (F p)[X]} (z : Reduced f) (r : F p) :
    z.1.v=C (z.1.v.coeff 1)*(X-C r)+C (z.1.v.eval r) := by
  have low := vSmall f z z.2.2.1
  have e := eq_X_add_C_of_natDegree_le_one low
  have ev := congrArg (eval r) e
  simp only [eval_add,eval_mul,eval_C,eval_X] at ev
  calc
    _ = C (z.1.v.coeff 1)*X+C (z.1.v.coeff 0) := e
    _ = _ := by rw [ev,map_add,map_mul]; ring

private theorem repeatedSlope {f : (F p)[X]} (sq : Squarefree f)
    (z : repeated f) {r : F p} (rep : z.1.1.u=(X-C r)^2) :
    z.1.1.v.eval r≠0 ∧ 2*z.1.1.v.eval r*z.1.1.v.coeff 1=(derivative f).eval r := by
  obtain ⟨q,qe⟩ := z.1.2.1.2
  have deriv := congrArg (fun w : (F p)[X] => (derivative w).eval r) qe
  rw [rep] at deriv
  have v := expandedOrdinate z.1 r
  have slope : (derivative z.1.1.v).eval r=z.1.1.v.coeff 1 := by
    nth_rw 1 [v]
    simp
  simp only [derivative_sub,derivative_mul,derivative_pow,eval_sub,eval_mul,eval_pow,eval_natCast,
    eval_add,eval_C,eval_X,sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero,
    show 2-1=1 by decide,pow_one,slope] at deriv
  have e' : 2*z.1.1.v.eval r*z.1.1.v.coeff 1=(derivative f).eval r := by
    linear_combination -deriv
  refine ⟨?_,e'⟩
  intro vz
  rw [vz,mul_zero,zero_mul] at e'
  have ur : z.1.1.u.eval r=0 := by rw [rep]; simp
  have fz := ordinateAt f z.1 ur
  rw [vz,zero_pow (by decide : 2≠0)] at fz
  have se := PerfectField.separable_iff_squarefree.mpr sq
  obtain ⟨a,b,e⟩ := (separable_def _).mp se
  have ee := congrArg (eval r) e
  simp [fz.symm,e'.symm] at ee

theorem repeatedBound (f : (F p)[X]) (sq : Squarefree f) (two : (2:F p)≠0) :
    Nat.card (repeated f)≤2*p := by
  let r (z : repeated f) := Classical.choose (repeatedShape z)
  have fit (z : repeated f) : z.1.1.u=(X-C (r z))^2 := Classical.choose_spec (repeatedShape z)
  let encode (z : repeated f) : points f :=
    ⟨r z,⟨z.1.1.v.eval (r z),ordinateAt f z.1 (by rw [fit z]; simp)⟩⟩
  have inj : Function.Injective encode := by
    intro a b eq
    have eR := congrArg Sigma.fst eq
    have eV := congrArg (fun t : points f => t.2.1) eq
    change r a=r b at eR
    change a.1.1.v.eval (r a)=b.1.1.v.eval (r b) at eV
    have sa := repeatedSlope sq a (fit a)
    have sb := repeatedSlope sq b (fit b)
    have sb' : 2*a.1.1.v.eval (r a)*b.1.1.v.coeff 1=(derivative f).eval (r a) := by
      rw [eV,sb.2,eR]
    have cc := mul_left_cancel₀ (mul_ne_zero two sa.1) (sa.2.trans sb'.symm)
    apply Subtype.ext
    apply Subtype.ext
    apply pairEqual
    · rw [fit a,fit b,eR]
    · calc
        _ = C (a.1.1.v.coeff 1)*(X-C (r a))+C (a.1.1.v.eval (r a)) := expandedOrdinate a.1 (r a)
        _ = C (b.1.1.v.coeff 1)*(X-C (r b))+C (b.1.1.v.eval (r b)) := by rw [cc,eV,eR]
        _ = _ := (expandedOrdinate b.1 (r b)).symm
  letI := pointsFinite f
  exact (Nat.card_le_card_of_injective encode inj).trans (pointsCount f)

private def rootsOf (f : (F p)[X]) := {r : F p // f.eval r=0}
def mixed (f : (F p)[X]) :=
  {z : Reduced f // z.1.u.natDegree=2 ∧ Squarefree z.1.u ∧ ¬IsCoprime z.1.u f}
def hasSharedRoot (f : (F p)[X]) (z : mixed f) : Prop :=
  ∃ r : F p, f.eval r=0 ∧ z.1.1.u.eval r=0
def sharedLinear (f : (F p)[X]) := {z : mixed f // hasSharedRoot f z}
def sharedQuadratic (f : (F p)[X]) := {z : mixed f // ¬hasSharedRoot f z}

private theorem rootsCount {f : (F p)[X]} (fd : f.natDegree=5) : Nat.card (rootsOf f)≤5 := by
  have f0 : f≠0 := fun z => by rw [z,natDegree_zero] at fd; contradiction
  letI : Finite (rootsOf f) := Finite.of_injective (fun r : rootsOf f => r.1) Subtype.val_injective
  letI : Fintype (rootsOf f) := Fintype.ofFinite _
  let enc (r : rootsOf f) : {x //x∈f.roots.toFinset} :=
    ⟨r.1,(Multiset.mem_toFinset).mpr ((mem_roots f0).mpr r.2)⟩
  have e := Fintype.card_le_of_injective enc
    (fun a b eq => Subtype.ext (congrArg (fun x : {y //y∈f.roots.toFinset} => x.1) eq))
  rw [Fintype.card_coe] at e
  exact (Nat.card_eq_fintype_card.trans_le e).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq fd))

private theorem splitShape {f : (F p)[X]} (z : mixed f) (r : F p) (rz : z.1.1.u.eval r=0) :
    ∃ s : F p, z.1.1.u=(X-C r)*(X-C s) ∧ r≠s := by
  obtain ⟨q,eq⟩ := (dvd_iff_isRoot).mpr rz
  have qm := (monic_X_sub_C r).of_mul_monic_left (eq ▸ z.1.2.1.1)
  have d2 := z.2.1
  rw [eq,(monic_X_sub_C r).natDegree_mul qm,natDegree_X_sub_C] at d2
  have q1 : q.natDegree=1 := by omega
  let s := -q.coeff 0
  have qEq : q=X-C s := by simpa only [s,map_neg,sub_neg_eq_add] using qm.eq_X_add_C q1
  have e := eq.trans (congrArg ((X-C r)*·) qEq)
  refine ⟨s,e,?_⟩
  intro rs
  have div : (X-C r)*(X-C r)∣z.1.1.u := (e.trans (by rw [←rs])) ▸ dvd_refl _
  exact not_isUnit_X_sub_C _ (z.2.2.1 _ div)

theorem sharedLinearBound {f : (F p)[X]} (fd : f.natDegree=5) :
    Nat.card (sharedLinear f)≤10*p := by
  let r (z : sharedLinear f) : rootsOf f := ⟨Classical.choose z.2,(Classical.choose_spec z.2).1⟩
  have ru (z : sharedLinear f) : z.1.1.1.u.eval (r z).1=0 := (Classical.choose_spec z.2).2
  let s (z : sharedLinear f) := Classical.choose (splitShape z.1 (r z).1 (ru z))
  have shape (z : sharedLinear f) : z.1.1.1.u=(X-C (r z).1)*(X-C (s z)) ∧ (r z).1≠s z :=
    Classical.choose_spec (splitShape z.1 (r z).1 (ru z))
  have su (z : sharedLinear f) : z.1.1.1.u.eval (s z)=0 := by
    have eq := congrArg (eval (s z)) (shape z).1
    simpa only [eval_mul,eval_sub,eval_C,eval_X,sub_self,mul_zero] using eq
  have rv (z : sharedLinear f) : z.1.1.1.v.eval (r z).1=0 := by
    have eq := (ordinateAt f z.1.1 (ru z)).trans (r z).2
    by_contra nz
    exact pow_ne_zero 2 nz eq
  let enc (z : sharedLinear f) : rootsOf f × points f :=
    ⟨r z,⟨s z,⟨z.1.1.1.v.eval (s z),ordinateAt f z.1.1 (su z)⟩⟩⟩
  have inj : Function.Injective enc := by
    intro a b eq
    have re : (r a).1=(r b).1 := congrArg (fun x : rootsOf f × points f => x.1.1) eq
    have se : s a=s b := congrArg (fun x : rootsOf f × points f => x.2.1) eq
    have ye : a.1.1.1.v.eval (s a)=b.1.1.1.v.eval (s b) :=
      congrArg (fun x : rootsOf f × points f => x.2.2.1) eq
    have va (z : sharedLinear f) : z.1.1.1.v=C (z.1.1.1.v.coeff 1)*(X-C (r z).1) := by
      have e := expandedOrdinate z.1.1 (r z).1
      rwa [rv z,map_zero,add_zero] at e
    have ev (z : sharedLinear f) : z.1.1.1.v.eval (s z)=z.1.1.1.v.coeff 1*(s z-(r z).1) := by
      simpa only [eval_mul,eval_sub,eval_C,eval_X] using congrArg (eval (s z)) (va z)
    rw [ev a,ev b,←re,←se] at ye
    have c := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm (shape a).2)) ye
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply pairEqual
    · rw [(shape a).1,(shape b).1,re,se]
    · exact (va a).trans (by rw [re,c,←va b])
  have size : Nat.card (rootsOf f × points f)≤10*p := by
    rw [Nat.card_prod]
    exact (Nat.mul_le_mul (rootsCount fd) (pointsCount f)).trans_eq (by ring)
  letI : Finite (rootsOf f) := Finite.of_injective (fun r : rootsOf f => r.1) Subtype.val_injective
  letI := pointsFinite f
  exact (Nat.card_le_card_of_injective enc inj).trans size

private def quadraticDivisors (f : (F p)[X]) :=
  {u : (F p)[X] // u.Monic ∧ u.natDegree=2 ∧ Irreducible u ∧ u∣f}

private theorem quadraticShape {f : (F p)[X]} (z : sharedQuadratic f) :
    Irreducible z.1.1.1.u ∧ z.1.1.1.u∣f ∧ z.1.1.1.v=0 := by
  let u := z.1.1.1.u
  have uM : u.Monic := z.1.1.2.1.1
  have u2 : u.natDegree=2 := z.1.2.1
  have bad : ¬IsCoprime u f := z.1.2.2.2
  obtain ⟨d,di,du,df⟩ : ∃ d : (F p)[X], Irreducible d ∧ d∣u ∧ d∣f := by
    by_contra! no
    exact bad (isCoprime_of_irreducible_dvd (fun h => uM.ne_zero h.1) no)
  have dp : 0<d.natDegree := by
    by_contra! h
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have cn : d.coeff 0≠0 := fun h => di.ne_zero (by rwa [h,map_zero] at e)
    exact di.1 (e.symm ▸ (isUnit_iff_ne_zero.mpr cn).map C)
  have dd := (natDegree_le_of_dvd du uM.ne_zero).trans_eq u2
  have d2 : d.natDegree=2 := by
    by_contra ne
    have d1 : d.natDegree=1 := by omega
    obtain ⟨r,rd⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree di.ne_zero,d1]; rfl)
    have e := eval_eq_zero_of_dvd_of_eval_eq_zero df rd
    have e' := eval_eq_zero_of_dvd_of_eval_eq_zero du rd
    exact z.2 ⟨r,e,e'⟩
  have uf : u∣f := by
    obtain ⟨q,qe⟩ := du
    have qn : q≠0 := right_ne_zero_of_mul (qe ▸ uM.ne_zero)
    have q0 : q.natDegree=0 := by
      have e := congrArg natDegree qe
      rw [u2,natDegree_mul di.ne_zero qn,d2] at e
      omega
    have qu : IsUnit q := by
      have e := eq_C_of_natDegree_eq_zero q0
      have cn : q.coeff 0≠0 := fun h => qn (by rwa [h,map_zero] at e)
      exact e.symm ▸ (isUnit_iff_ne_zero.mpr cn).map C
    exact (qu.dvd_mul_right.mp (qe ▸ dvd_refl u)).trans df
  have ui : Irreducible u := by
    apply (uM.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [u2]) (by rw [u2]; decide)).mpr
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro r hr
    have ur := (mem_roots uM.ne_zero).mp hr
    exact z.2 ⟨r,eval_eq_zero_of_dvd_of_eval_eq_zero uf ur,ur⟩
  have vd : u∣z.1.1.1.v := by
    have e : u∣z.1.1.1.v^2 := by
      have w := dvd_sub uf z.1.1.2.1.2
      simpa only [sub_sub_cancel] using w
    exact ui.prime.dvd_of_dvd_pow e
  refine ⟨ui,uf,?_⟩
  by_contra vn
  have e := natDegree_le_of_dvd vd vn
  have e' := natDegree_lt_natDegree vn z.1.1.2.2.2
  exact (not_lt_of_ge e) e'

private theorem quadraticDivisorFinite (f : (F p)[X]) : Finite (quadraticDivisors f) := by
  have inj : Function.Injective (fun u : quadraticDivisors f => (u.1.coeff 0,u.1.coeff 1)) := by
    intro a b eq
    apply Subtype.ext
    ext j
    have e₀ := congrArg Prod.fst eq
    have e₁ := congrArg Prod.snd eq
    by_cases jl : j<2
    · interval_cases j <;> assumption
    · obtain rfl | jh := (eq_or_lt_of_le (le_of_not_gt jl))
      · have da := a.2.1.coeff_natDegree
        have db := b.2.1.coeff_natDegree
        rw [a.2.2.1] at da
        rw [b.2.2.1] at db
        exact da.trans db.symm
      · rw [coeff_eq_zero_of_natDegree_lt (a.2.2.1.trans_lt jh),
          coeff_eq_zero_of_natDegree_lt (b.2.2.1.trans_lt jh)]
  exact Finite.of_injective _ inj

private theorem quadraticDivisorBound {f : (F p)[X]} (fd : f.natDegree=5) :
    Nat.card (quadraticDivisors f)≤2 := by
  have f0 : f≠0 := fun e => by rw [e,natDegree_zero] at fd; contradiction
  letI := quadraticDivisorFinite f
  letI : Fintype (quadraticDivisors f) := Fintype.ofFinite _
  have cp : Pairwise (fun a b : quadraticDivisors f => IsCoprime a.1 b.1) := by
    intro a b neb
    apply a.2.2.2.1.coprime_iff_not_dvd.mpr
    intro div
    have e := eq_of_monic_of_dvd_of_natDegree_le a.2.1 b.2.1 div (by rw [a.2.2.1,b.2.2.1])
    exact neb (Subtype.ext e.symm)
  have div : (∏ a : quadraticDivisors f, a.1)∣f :=
    Fintype.prod_dvd_of_coprime cp (fun a => a.2.2.2.2)
  have hi := natDegree_le_of_dvd div f0
  rw [natDegree_prod_of_monic Finset.univ (fun a : quadraticDivisors f => a.1) (fun a _ => a.2.1),fd] at hi
  simp only [show ∀ a : quadraticDivisors f, a.1.natDegree=2 from fun a => a.2.2.1,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hi
  rw [Nat.card_eq_fintype_card]
  omega

theorem sharedQuadraticBound {f : (F p)[X]} (fd : f.natDegree=5) : Nat.card (sharedQuadratic f)≤2 := by
  let toDiv (z : sharedQuadratic f) : quadraticDivisors f :=
    ⟨z.1.1.1.u,z.1.1.2.1.1,z.1.2.1,(quadraticShape z).1,(quadraticShape z).2.1⟩
  have inj : Function.Injective toDiv := by
    intro a b e
    have u := congrArg (fun x : quadraticDivisors f => x.1) e
    exact Subtype.ext (Subtype.ext (Subtype.ext
      (pairEqual _ _ u ((quadraticShape a).2.2.trans (quadraticShape b).2.2.symm))))
  letI := quadraticDivisorFinite f
  exact (Nat.card_le_card_of_injective toDiv inj).trans (quadraticDivisorBound fd)

private abbrev categories (f : (F p)[X]) :=
  degreeZero f ⊕ degreeOne f ⊕ repeated f ⊕ sharedLinear f ⊕ sharedQuadratic f

private def underlying {f : (F p)[X]} : categories f→Reduced f
  | .inl z => z.1
  | .inr (.inl z) => z.1
  | .inr (.inr (.inl z)) => z.1
  | .inr (.inr (.inr (.inl z))) => z.1.1
  | .inr (.inr (.inr (.inr z))) => z.1.1

private def categorize {f : (F p)[X]} (z : rawExcluded f) : categories f :=
  if h0 : z.1.1.u.natDegree=0 then .inl ⟨z.1,h0⟩
  else if h1 : z.1.1.u.natDegree=1 then .inr (.inl ⟨z.1,h1⟩)
  else
    have u2 : z.1.1.u.natDegree=2 := by have h := z.1.2.2.1; omega
    if sf : Squarefree z.1.1.u then
      let m : mixed f := ⟨z.1,u2,sf,fun h => z.2 ⟨u2,sf,h⟩⟩
      if hh : hasSharedRoot f m then .inr (.inr (.inr (.inl ⟨m,hh⟩)))
      else .inr (.inr (.inr (.inr ⟨m,hh⟩)))
    else .inr (.inr (.inl ⟨z.1,u2,sf⟩))

private theorem underlyingCategorize {f : (F p)[X]} (z : rawExcluded f) :
    underlying (categorize z)=z.1 := by
  unfold categorize
  split
  · rfl
  next =>
    split
    · rfl
    next =>
      split
      · dsimp only
        split <;> rfl
      · rfl

/-- The finite deletion on the original raw quintic, including
the nonmonic raw models entering the LPP order fibres. -/
theorem rawExclusionBound (f : (F p)[X]) (fd : f.natDegree=5) (sq : Squarefree f) (two : (2:F p)≠0) :
    Nat.card (rawExcluded f)≤14*p+3 := by
  letI := reducedFinite f
  letI : Finite (degreeZero f) := Finite.of_injective (fun z : degreeZero f => z.1) Subtype.val_injective
  letI : Finite (degreeOne f) := Finite.of_injective (fun z : degreeOne f => z.1) Subtype.val_injective
  letI : Finite (repeated f) := Finite.of_injective (fun z : repeated f => z.1) Subtype.val_injective
  letI : Finite (mixed f) := Finite.of_injective (fun z : mixed f => z.1) Subtype.val_injective
  letI : Finite (sharedLinear f) := Finite.of_injective (fun z : sharedLinear f => z.1) Subtype.val_injective
  letI : Finite (sharedQuadratic f) := Finite.of_injective (fun z : sharedQuadratic f => z.1) Subtype.val_injective
  have i : Function.Injective (categorize (f:=f)) := by
    intro a b e
    exact Subtype.ext ((underlyingCategorize a).symm.trans ((congrArg underlying e).trans (underlyingCategorize b)))
  apply (Nat.card_le_card_of_injective categorize i).trans
  simp only [categories,Nat.card_sum]
  have z := degreeZeroBound f
  have o := degreeOneBound f
  have r := repeatedBound f sq two
  have l := sharedLinearBound fd
  have q := sharedQuadraticBound fd
  omega

/-- The quantitative finite-block bound on the exact guarded
recognizer. The remaining input is the selected raw curve orders. -/
theorem usefulBlockWithoutDeletion {a q : ℕ} [NeZero a] [Fact (1<a)] [NeZero q] [Fact q.Prime] [Fact (1<q)]
    (h : p*q∣a) (cop : p.Coprime q) (z : ℕ) (G : Finset (F p)[X]) (odd : IsUnit (2:F p))
    (curve : ∀ f∈G, UsefulCurve (p:=p) a z f) :
    ((∑ f∈G, (Nat.card (Reduced f)-(14*p+3)):ℕ):ℝ)/(768*(p:ℝ)^8)≤
      (Nat.card {b : GenusTwoCompositeDraw.Bits a // GenusTwoCompositeDraw.inRange b ∧
        GuardedCantorSpecialize.verifiedSplit (GuardedCantorSpecialize.primeStages a z)
          (GenusTwoCompositeDraw.fromBits b)}:ℝ)/((2:ℝ)^a.size)^8 :=
  actualUsefulBlock h cop z G odd curve
    (fun f hf => rawExclusionBound f (curve f hf).degree (curve f hf).squarefree odd.ne_zero)

#print axioms degreeZeroBound
#print axioms degreeOneBound
#print axioms repeatedBound
#print axioms sharedLinearBound
#print axioms sharedQuadraticBound
#print axioms rawExclusionBound
#print axioms usefulBlockWithoutDeletion

end GuardedCantorDeletion
