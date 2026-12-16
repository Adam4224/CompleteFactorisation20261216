module

public import CharacterPhases
public import PhysicalPhases
public import ScalarPopulations

@[expose] public section

/-! Astra 6.2. Divide the actual phase content before applying Dirichlet
character orthogonality. All interval endpoints are integers. -/
noncomputable section
namespace DividedCharacters
open Finset Complex CharacterPhases
open scoped BigOperators Classical

theorem quotientResidue {m a n t : ℕ} (tp : 0<t) (dm : t∣m) (da : t∣a) (dn : t∣n) :
    ((n/t:ℕ):ZMod (m/t))=((a/t:ℕ):ZMod (m/t)) ↔ n ≡ a [MOD m] := by
  rw [ZMod.natCast_eq_natCast_iff,←Nat.ModEq.mul_left_cancel_iff' (c := t) tp.ne']
  rw [Nat.mul_div_cancel' dn,Nat.mul_div_cancel' da,Nat.mul_div_cancel' dm]

theorem quotientUnit {m n t : ℕ} (tp : 0<t) (dm : t∣m) (dn : t∣n) :
    IsUnit ((n/t:ℕ):ZMod (m/t)) ↔ n.gcd m=t := by
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_iff_gcd_eq_one]
  have id : t*((n/t).gcd (m/t))=n.gcd m := by
    rw [←Nat.gcd_mul_left,Nat.mul_div_cancel' dn,Nat.mul_div_cancel' dm]
  rw [←id]
  exact ⟨fun e => by rw [e,Nat.mul_one],fun e => Nat.eq_of_mul_eq_mul_left tp (e.trans (Nat.mul_one _).symm)⟩

def multiples (x len t : ℕ) := (Ico x (x+len)).filter (t∣·)

theorem phaseError (x len m a : ℕ) (mp : 0<m) (f : ℕ→ℝ) {E : ℝ} (ez : 0≤E) :
    let t := a.gcd m
    let M := m/t
    let S := multiples x len t
    let P := ProgressionSieve.progression x len m a
    let F := PhasePooling.pool x len m t
    (∀χ : Character M,χ≠1 → ‖∑n∈S,(f n:ℂ)*χ ((n/t:ℕ):ZMod M)‖≤E) →
    |(∑n∈P,f n)-(∑n∈F,f n)/M.totient|≤E := by
  intro t M S P F bound
  have dm : t∣m := Nat.gcd_dvd_right _ _
  have da : t∣a := Nat.gcd_dvd_left _ _
  have tp : 0<t := Nat.gcd_pos_of_pos_right a mp
  letI : NeZero M := ⟨(Nat.div_pos (Nat.le_of_dvd mp dm) tp).ne'⟩
  let b : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_div_gcd tp)).unit
  have val : (b:ZMod M)=((a/t:ℕ):ZMod M) := IsUnit.unit_spec _
  let key (n : ℕ) : ZMod M := n/t
  have single : S.filter (fun n => key n=↑b)=P := by
    ext n;rw [val]
    simp only [S,multiples,P,ProgressionSieve.progression,mem_filter, and_assoc]
    apply and_congr_right;intro _
    constructor
    · rintro ⟨dn,eq⟩;exact (quotientResidue tp dm da dn).mp eq
    · intro h
      have dn : t∣n := by change a.gcd m∣n;rw [←h.gcd_eq];exact Nat.gcd_dvd_left n m
      exact ⟨dn,(quotientResidue tp dm da dn).mpr h⟩
  have pooled : S.filter (fun n => IsUnit (key n))=F := by
    ext n
    simp only [S,multiples,F,PhasePooling.pool,mem_filter,and_assoc]
    apply and_congr_right;intro _
    constructor
    · rintro ⟨dn,e⟩;exact (quotientUnit tp dm dn).mp e
    · intro e
      have dn : t∣n := e ▸ Nat.gcd_dvd_left n m
      exact ⟨dn,(quotientUnit tp dm dn).mpr e⟩
  have est := CharacterPhases.progression M b S key (fun n => (f n:ℂ)) ez bound
  rw [single,pooled] at est
  simpa only [←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] using est

theorem physicalMultiples (x len t : ℕ) (tp : 0<t) :
    multiples (x+1) len t=(Ioc (x/t) ((x+len)/t)).image (t*·) := by
  ext n;simp only [multiples,mem_filter,mem_Ico,mem_image,mem_Ioc]
  constructor
  · rintro ⟨⟨lo,hi⟩,dvd⟩
    have eq := Nat.mul_div_cancel' dvd
    refine ⟨n/t,⟨(Nat.div_lt_iff_lt_mul tp).mpr ?_,(Nat.le_div_iff_mul_le tp).mpr ?_⟩,eq⟩ <;>
      rw [Nat.mul_comm,eq] <;> omega
  · rintro ⟨j,⟨lo,hi⟩,rfl⟩
    have a := (Nat.div_lt_iff_lt_mul tp).mp lo
    have b := (Nat.le_div_iff_mul_le tp).mp hi
    rw [Nat.mul_comm j t] at a b
    exact ⟨⟨by omega,by omega⟩,dvd_mul_right _ _⟩

theorem physicalSum {β : Type*} [AddCommMonoid β] (x len t : ℕ) (tp : 0<t) (f : ℕ→ℕ→β) :
    (∑n∈multiples (x+1) len t,f n (n/t))=
    ∑j∈Ioc (x/t) ((x+len)/t),f (t*j) j := by
  rw [physicalMultiples x len t tp,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left tp e)]
  simp only [Nat.mul_div_cancel_left _ tp]

theorem smoothProduct (y a b : ℕ) :
    SmoothIntervals.smooth y (a*b) ↔ SmoothIntervals.smooth y a ∧ SmoothIntervals.smooth y b :=
  ⟨fun h => ⟨Nat.mem_smoothNumbers_of_dvd h (dvd_mul_right _ _),
    Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left _ _)⟩,fun h => Nat.mul_mem_smoothNumbers h.1 h.2⟩

def interval {m : ℕ} (χ : Character m) (y left right : ℕ) : ℂ :=
  ∑n∈Ioc left right,if SmoothIntervals.smooth y n then χ n else 0

theorem intervalDiff {m : ℕ} (χ : Character m) (y left right : ℕ) (order : left≤right) :
    interval χ y left right=interval χ y 0 right-interval χ y 0 left := by
  let f := fun n : ℕ => if SmoothIntervals.smooth y n then χ n else 0
  have eq : Ioc 0 left ∪ Ioc left right=Ioc 0 right := Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) order
  have dis : Disjoint (Ioc 0 left) (Ioc left right) :=
    disjoint_left.mpr (fun n h h' => Nat.not_le_of_gt (show left < n from (mem_Ioc.mp h').1) (mem_Ioc.mp h).2)
  have s := sum_union dis (f := f)
  rw [eq] at s
  change _=interval χ y 0 left+interval χ y left right at s
  change interval χ y 0 right=_ at s
  rw [s,add_sub_cancel_left]

theorem ordinaryTwist {m : ℕ} (χ : Character m) (x len y t : ℕ) (tp : 0<t) :
    (∑n∈multiples (x+1) len t,(ScalarPopulations.ordinary y n:ℂ)*χ ((n/t:ℕ):ZMod m))=
    if SmoothIntervals.smooth y t then interval χ y (x/t) ((x+len)/t) else 0 := by
  rw [physicalSum x len t tp (fun n j => (ScalarPopulations.ordinary y n:ℂ)*χ (j:ZMod m))]
  by_cases ht : SmoothIntervals.smooth y t
  · rw [if_pos ht,interval]
    apply sum_congr rfl;intro j _
    by_cases hj : SmoothIntervals.smooth y j <;> simp [ScalarPopulations.ordinary,smoothProduct,ht,hj]
  · rw [if_neg ht]
    exact sum_eq_zero (fun j _ => by simp [ScalarPopulations.ordinary,smoothProduct,ht])

theorem hitProduct (y p t j : ℕ) (pp : p.Prime) (above : y<p) :
    ScalarPopulations.hit y p (t*j) ↔
      (SmoothIntervals.smooth y t ∧ ScalarPopulations.hit y p j) ∨
      (ScalarPopulations.hit y p t ∧ SmoothIntervals.smooth y j) := by
  have no (a) (hp : p∣a) (sm : SmoothIntervals.smooth y a) : False := by
    have bound := Nat.mem_smoothNumbers'.mp sm p pp hp;omega
  by_cases pt : p∣t
  · have eq : (t*j)/p=(t/p)*j := by rw [Nat.mul_comm t j,Nat.mul_div_assoc j pt,Nat.mul_comm]
    simp only [ScalarPopulations.hit,pt,eq,smoothProduct,pt.trans (dvd_mul_right t j),true_and]
    exact ⟨Or.inr,fun h => h.elim (fun x => (no t pt x.1).elim) id⟩
  · by_cases pj : p∣j
    · have eq := Nat.mul_div_assoc t pj
      simp only [ScalarPopulations.hit,pt,pj,eq,smoothProduct,pj.trans (dvd_mul_left j t),
        true_and,false_and,or_false]
    · simp only [ScalarPopulations.hit,pt,pj,mt pp.dvd_mul.mp (not_or.mpr ⟨pt,pj⟩),false_and,
        and_false,or_false]

theorem bindParent {m : ℕ} (χ : Character m) (x len y p : ℕ) (pp : 0<p) :
    ∑n∈Ioc x (x+len),(if ScalarPopulations.hit y p n then χ n else 0)=
      χ p*interval χ y (x/p) ((x+len)/p) := by
  have eq : Ioc x (x+len)=Ico (x+1) ((x+1)+len) := by ext n;simp only [mem_Ioc,mem_Ico];omega
  have strip :
      (∑n∈Ioc x (x+len),if ScalarPopulations.hit y p n then χ n else 0)=
      ∑n∈multiples (x+1) len p,if SmoothIntervals.smooth y (n/p) then χ n else 0 := by
    rw [eq,multiples,sum_filter]
    apply sum_congr rfl;intro i _
    by_cases d : p∣i <;> simp [ScalarPopulations.hit,d]
  rw [strip,physicalSum x len p pp (fun n j => if SmoothIntervals.smooth y j then χ n else 0),interval,mul_sum]
  apply sum_congr rfl;intro i _
  by_cases s : SmoothIntervals.smooth y i <;> simp [s,map_mul]

theorem oneParent {m : ℕ} (χ : Character m) (x len y t p : ℕ) (tp : 0<t) (pp : p.Prime)
    (above : y<p) :
    (∑n∈multiples (x+1) len t,if ScalarPopulations.hit y p n then χ ((n/t:ℕ):ZMod m) else 0)=
      if SmoothIntervals.smooth y t then χ p*interval χ y (x/t/p) ((x+len)/t/p)
      else if ScalarPopulations.hit y p t then interval χ y (x/t) ((x+len)/t) else 0 := by
  rw [physicalSum x len t tp (fun n j => if ScalarPopulations.hit y p n then χ j else 0)]
  simp_rw [hitProduct y p t _ pp above]
  by_cases st : SmoothIntervals.smooth y t
  · have none : ¬ScalarPopulations.hit y p t := fun hit => by
      have b := Nat.mem_smoothNumbers'.mp st p pp hit.1;omega
    simp only [st,none,true_and,false_and,or_false,if_true]
    have order := Nat.div_le_div_right (c := t) (Nat.le_add_right x len)
    have id : x/t+((x+len)/t-x/t)=(x+len)/t := by omega
    simpa only [id] using bindParent χ (x/t) ((x+len)/t-x/t) y p pp.pos
  · simp only [st,false_and,false_or,if_false]
    by_cases ht : ScalarPopulations.hit y p t
    · simp only [ht,true_and,if_true,interval]
    · simp only [ht,false_and,if_false,sum_const_zero]

theorem completeBand {m : ℕ} (χ : Character m) (x len y t : ℕ) (tp : 0<t)
    (J : Finset ℕ) (w : ℕ→ℝ) (parents : ∀p∈J,p.Prime ∧ y<p) :
    (∑n∈multiples (x+1) len t,(ScalarPopulations.marked y J w n:ℂ)*χ ((n/t:ℕ):ZMod m))=
    if SmoothIntervals.smooth y t then ∑p∈J,(w p:ℂ)*χ p*interval χ y (x/t/p) ((x+len)/t/p)
    else (ScalarPopulations.marked y J w t:ℂ)*interval χ y (x/t) ((x+len)/t) := by
  let S := multiples (x+1) len t
  let z (n : ℕ) := χ ((n/t:ℕ):ZMod m)
  have exchange : (∑n∈S,(ScalarPopulations.marked y J w n:ℂ)*z n)=
      ∑p∈J,(w p:ℂ)*(∑n∈S,if ScalarPopulations.hit y p n then z n else 0) := by
    simp only [ScalarPopulations.marked,Complex.ofReal_sum,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro p _
    apply sum_congr rfl;intro n _
    by_cases hit : ScalarPopulations.hit y p n <;> simp [hit]
  change (∑n∈S,(ScalarPopulations.marked y J w n:ℂ)*z n)=_
  rw [exchange]
  by_cases st : SmoothIntervals.smooth y t
  · rw [if_pos st]
    apply sum_congr rfl;intro p hp
    have term := oneParent χ x len y t p tp (parents p hp).1 (parents p hp).2
    dsimp only [z,S];rw [term,if_pos st,mul_assoc]
  · rw [if_neg st,ScalarPopulations.marked,Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl;intro p hp
    have term := oneParent χ x len y t p tp (parents p hp).1 (parents p hp).2
    dsimp only [z,S];rw [term,if_neg st]
    by_cases hit : ScalarPopulations.hit y p t <;> simp [hit]

end DividedCharacters
#print axioms DividedCharacters.phaseError
#print axioms DividedCharacters.physicalSum
#print axioms DividedCharacters.ordinaryTwist
#print axioms DividedCharacters.completeBand
