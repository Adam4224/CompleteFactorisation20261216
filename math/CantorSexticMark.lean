module

public import CantorRawQuinticOrbit
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

/-! Astra 6.2. Moving an actual rational branch to infinity
preserves finite projective point counts in the even and odd charts. -/
noncomputable section
namespace CantorSexticMark
open Polynomial CantorPointCountBase CantorRawQuinticOrbit
open scoped Polynomial Classical BigOperators

variable {K L : Type*} [Field K] [Field L]

/-- Values on the two charts of the sextic cover. -/
def evenValue (f : K[X]) : Option K → K
  | none => f.leadingCoeff
  | some x => f.eval x

/-- Values on the affine chart and the single branch over infinity of a quintic. -/
def oddValue (f : K[X]) : Option K → K
  | none => 0
  | some x => f.eval x

abbrev SquareRoot (a : K) := {y : K // y^2=a}

abbrev EvenPoints (f : K[X]) := Σ x : Option K, SquareRoot (evenValue f x)
abbrev OddPoints (f : K[X]) := Σ x : Option K, SquareRoot (oddValue f x)

def shiftBy (r : K) : Move K := (1,1,r)
def shifted (f : K[X]) (r : K) := transform (shiftBy r) f

def mark (f : K[X]) (r : K) : K[X] := (shifted f r).reverse

theorem shifted_eval (f : K[X]) (r x : K) : (shifted f r).eval x=f.eval (x+r) := by
  simp [shifted,evalTransform,shiftBy]

theorem shifted_leading (f : K[X]) (r : K) : (shifted f r).leadingCoeff=f.leadingCoeff := by
  have d : natDegree (X+C r)=1 := natDegree_X_add_C r
  change (C ((1:K)^2)*f.comp (C 1*X+C r)).leadingCoeff=f.leadingCoeff
  rw [one_pow,C_1,one_mul,one_mul,leadingCoeff_comp (by omega : (X+C r).natDegree≠0)]
  simp

theorem shifted_map (i : K→+*L) (f : K[X]) (r : K) :
    (shifted f r).map i=shifted (f.map i) (i r) := by
  simp [shifted,transformMap,moveMap,shiftBy]

private theorem natDegree_reverse_of_coeff_zero_ne_zero {g : K[X]}
    (h : g.coeff 0≠0) : g.reverse.natDegree=g.natDegree := by
  rw [reverse_natDegree, (natTrailingDegree_eq_zero.mpr (Or.inr h)), Nat.sub_zero]

private theorem reverse_reverse_of_coeff_zero_ne_zero {g : K[X]}
    (h : g.coeff 0≠0) : g.reverse.reverse=g := by
  ext n
  rw [coeff_reverse,natDegree_reverse_of_coeff_zero_ne_zero h,coeff_reverse,revAt_invol]

private theorem reverse_squarefree {g : K[X]} (sq : Squarefree g)
    (g0 : g.coeff 0≠0) : Squarefree g.reverse := by
  intro a ad
  obtain ⟨b,bf⟩ := ad
  have a0 : a.coeff 0≠0 := by
    intro e
    have bad := congrArg (fun f : K[X] => f.coeff 0) bf
    simp only [coeff_zero_reverse,mul_coeff_zero,e,zero_mul] at bad
    exact g0 (by simp [leadingCoeff_eq_zero.mp bad])
  have revD : a.reverse*a.reverse ∣ g := by
    refine ⟨b.reverse,?_⟩
    rw [←reverse_reverse_of_coeff_zero_ne_zero g0,bf,reverse_mul_of_domain,reverse_mul_of_domain]
  have un := sq _ revD
  have d := natDegree_eq_zero_of_isUnit un
  rw [natDegree_reverse_of_coeff_zero_ne_zero a0] at d
  rw [eq_C_of_natDegree_eq_zero d]
  exact a0.isUnit.map C

theorem degree_and_squarefree {f : K[X]} {r : K}
    (fd : f.natDegree=6) (fs : Squarefree f) (fr : f.IsRoot r) :
    (mark f r).natDegree=5 ∧ Squarefree (mark f r) := by
  let g := shifted f r
  have gd : g.natDegree=6 := (degree (shiftBy r) f).trans fd
  have gs : Squarefree g := squarefree (shiftBy r) fs
  have gr : g.IsRoot 0 := by simpa [IsRoot,g,shifted_eval] using fr
  have rootDvd := dvd_iff_isRoot.mpr gr
  simp only [map_zero,sub_zero] at rootDvd
  obtain ⟨h,gh⟩ := rootDvd
  have hne : h≠0 := by
    intro e
    simp only [e,mul_zero,natDegree_zero] at gh gd ⊢
    rw [gh,natDegree_zero] at gd
    omega
  have hd : h.natDegree=5 := by
    rw [gh,natDegree_mul X_ne_zero hne,natDegree_X] at gd
    omega
  have hs := (show h ∣ g from ⟨X,gh.trans (mul_comm _ _)⟩)
  have h0 : h.coeff 0≠0 := by
    intro e
    have hz : h.IsRoot 0 := by simpa only [IsRoot,coeff_zero_eq_eval_zero] using e
    have dd := dvd_iff_isRoot.mpr hz
    simp only [map_zero,sub_zero] at dd
    obtain ⟨a,ha⟩ := dd
    have d : X*X ∣ g := ⟨a,by rw [gh,ha,mul_assoc]⟩
    exact (not_isUnit_of_natDegree_pos (X:K[X]) (by simp)) (gs _ d)
  change g.reverse.natDegree=5 ∧ Squarefree g.reverse
  rw [gh,reverse_X_mul]
  exact ⟨(natDegree_reverse_of_coeff_zero_ne_zero h0).trans hd,
    reverse_squarefree (Squarefree.squarefree_of_dvd hs gs) h0⟩

#print axioms degree_and_squarefree



theorem mark_map (i : K→+*L) (f : K[X]) (r : K) :
    (mark f r).map i=mark (f.map i) (i r) := by
  unfold mark
  rw [←shifted_map]
  ext n
  rw [coeff_map,coeff_reverse,coeff_reverse,natDegree_map_eq_of_injective i.injective,coeff_map]

theorem eval_reverse_at_ne_zero (f : K[X]) (x : K) (xn : x≠0) :
    f.reverse.eval x=x^f.natDegree*f.eval x⁻¹ := by
  letI : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero xn)
  have e := eval₂_reverse_mul_pow (RingHom.id K) (x⁻¹) f
  simp only [invOf_eq_inv,inv_inv,inv_pow] at e
  change f.reverse.eval x * (x^f.natDegree)⁻¹=f.eval x⁻¹ at e
  calc
    f.reverse.eval x = (f.reverse.eval x * (x ^ f.natDegree)⁻¹)*x^f.natDegree := by
      rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ xn),mul_one]
    _ = x^f.natDegree*f.eval x⁻¹ := by rw [e,mul_comm]

def scaledRoots (t : Kˣ) (a : K) : SquareRoot a ≃ SquareRoot ((t:K)^2*a) where
  toFun y := ⟨(t:K)*y.1,by rw [mul_pow,y.2]⟩
  invFun y := ⟨(t:K)⁻¹*y.1,by
    rw [mul_pow,y.2,←mul_assoc,←mul_pow,inv_mul_cancel₀ (Units.ne_zero t),one_pow,one_mul]⟩
  left_inv y := Subtype.ext (by
    change (t:K)⁻¹*((t:K)*y.1)=y.1
    rw [←mul_assoc,inv_mul_cancel₀ (Units.ne_zero t),one_mul])
  right_inv y := Subtype.ext (by
    change (t:K)*((t:K)⁻¹*y.1)=y.1
    rw [←mul_assoc,mul_inv_cancel₀ (Units.ne_zero t),one_mul])

def invIndex (K : Type*) [Field K] : Option K ≃ Option K :=
  (Equiv.optionCongr ((⟨(·⁻¹),(·⁻¹),inv_inv,inv_inv⟩ : K ≃ K))).trans
    (Equiv.swap none (some 0))

theorem invIndex_none : invIndex K none=some 0 := by
  simp [invIndex]

theorem invIndex_zero : invIndex K (some 0)=none := by
  change Equiv.swap none (some 0) (some ((0:K)⁻¹))=none
  simp

theorem invIndex_nonzero (x : K) (xn : x≠0) :
    invIndex K (some x)=some x⁻¹ := by
  have invn : x⁻¹≠0 := inv_ne_zero xn
  change Equiv.swap none (some 0) (some x⁻¹)=some x⁻¹
  apply Equiv.swap_apply_of_ne_of_ne
  · simp
  · exact fun h => invn (Option.some.inj h)

def reversePoints (f : K[X]) (fd : f.natDegree=6) (fr : f.IsRoot 0) :
    OddPoints f.reverse ≃ EvenPoints f := by
  refine Equiv.sigmaCongr (invIndex K) ?_
  intro i
  cases i with
  | none =>
    rw [invIndex_none]
    change SquareRoot 0 ≃ SquareRoot (f.eval 0)
    rw [show f.eval 0=0 from fr]
  | some x =>
    by_cases z : x=0
    · subst x
      rw [invIndex_zero]
      change SquareRoot (f.reverse.eval 0) ≃ SquareRoot f.leadingCoeff
      rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse]
    · rw [invIndex_nonzero x z]
      change SquareRoot (f.reverse.eval x) ≃ SquareRoot (f.eval x⁻¹)
      rw [eval_reverse_at_ne_zero f x z,fd,show x^6=(x^3)^2 by ring]
      exact (scaledRoots (Units.mk0 (x^3) (pow_ne_zero _ z)) (f.eval x⁻¹)).symm

def shiftPoints (f : K[X]) (r : K) : EvenPoints (shifted f r) ≃ EvenPoints f := by
  let t : K ≃ K :=
    { toFun := fun x => x+r
      invFun := fun x => x-r
      left_inv := fun x => add_sub_cancel_right x r
      right_inv := fun x => sub_add_cancel x r }
  refine Equiv.sigmaCongr (Equiv.optionCongr t) ?_
  intro i
  cases i with
  | none =>
    change SquareRoot (shifted f r).leadingCoeff ≃ SquareRoot f.leadingCoeff
    rw [shifted_leading]
  | some x =>
    change SquareRoot ((shifted f r).eval x) ≃ SquareRoot (f.eval (x+r))
    rw [shifted_eval]

def points (f : K[X]) (r : K) (fd : f.natDegree=6) (fr : f.IsRoot r) :
    OddPoints (mark f r) ≃ EvenPoints f := by
  have sd : (shifted f r).natDegree=6 := (degree (shiftBy r) f).trans fd
  have sr : (shifted f r).IsRoot 0 := by simpa [IsRoot,shifted_eval] using fr
  exact (reversePoints _ sd sr).trans (shiftPoints f r)

private def oddChart (f : K[X]) : OddPoints f ≃ AffinePoint f ⊕ Unit where
  toFun
    | ⟨none,_⟩ => Sum.inr ()
    | ⟨some x,y⟩ => Sum.inl ⟨(x,y.1),y.2⟩
  invFun
    | Sum.inl ⟨(x,y),h⟩ => ⟨some x,⟨y,h⟩⟩
    | Sum.inr _ => ⟨none,⟨0,by simp [oddValue]⟩⟩
  left_inv p := by
    rcases p with ⟨_|x,y⟩
    · have y0 : y.1=0 := eq_zero_of_pow_eq_zero (show y.1^2=0 from y.2)
      have yp : y=(⟨0,by simp [oddValue]⟩ : SquareRoot (oddValue f none)) := Subtype.ext y0
      cases yp
      rfl
    · rfl
  right_inv p := by
    rcases p with ⟨⟨x,y⟩,s⟩|_
    · rfl
    · rfl

theorem count [Fintype K] (f : K[X]) (r : K) (fd : f.natDegree=6) (fr : f.IsRoot r) :
    Nat.card (AffinePoint (mark f r))+1=Nat.card (EvenPoints f) := by
  rw [←Nat.card_congr (points f r fd fr),Nat.card_congr (oddChart _),Nat.card_sum,show Nat.card Unit=1 from Nat.card_unique]

#print axioms mark_map
#print axioms points
#print axioms count



private theorem squareRoot_card_even [Fintype K] {a : K} (an : a≠0) (two : (2:K)≠0) :
    Even (Fintype.card (SquareRoot a)) := by
  by_cases e : Nonempty (SquareRoot a)
  · obtain ⟨w⟩ := e
    let neg : SquareRoot a := ⟨-w.1,by simpa using w.2⟩
    let g : Bool→SquareRoot a := fun b => if b then w else neg
    have wd : w.1≠0 := by
      intro z
      exact an (by simpa [z] using w.2.symm)
    have nd : w≠neg := by
      intro eq
      have v := congrArg Subtype.val eq
      change w.1 = -w.1 at v
      have sum : w.1+w.1 = 0 := by
        calc
          w.1+w.1 = w.1 + -w.1 := congrArg (w.1 + ·) v
          _ = 0 := add_neg_cancel _
      rw [←two_mul] at sum
      exact (mul_ne_zero two wd) sum
    have inj : Function.Injective g := by
      intro b c eq
      cases b <;> cases c <;> simp [g,nd,Ne.symm nd] at eq ⊢
    have surj : Function.Surjective g := by
      intro x
      have xx : x.1^2=w.1^2 := x.2.trans w.2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp xx with yes | no
      · exact ⟨true,Subtype.ext yes.symm⟩
      · exact ⟨false,Subtype.ext no.symm⟩
    have card := Fintype.card_congr (Equiv.ofBijective g ⟨inj,surj⟩)
    rw [←card]
    decide
  · letI : IsEmpty (SquareRoot a) := not_nonempty_iff.mp e
    rw [Fintype.card_of_isEmpty]
    decide

theorem root_of_odd_count [Fintype K] (f : K[X]) (fd : f.natDegree=6)
    (two : (2:K)≠0) (odd : Odd (Nat.card (EvenPoints f))) : ∃ r, f.IsRoot r := by
  by_contra nr
  have fn : f≠0 := by
    intro z
    simp [z] at fd
  have sf : ∀ i, Even (Fintype.card (SquareRoot (evenValue f i))) := by
    intro x
    apply squareRoot_card_even _ two
    cases x with
    | none => exact leadingCoeff_ne_zero.mpr fn
    | some x => exact fun ex => nr ⟨x,ex⟩
  have e (s : Finset (Option K)) :
      Even (∑ i∈s,Fintype.card (SquareRoot (evenValue f i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s notin ih => rw [Finset.sum_insert notin]; exact (sf i).add ih
  have full := e Finset.univ
  rw [←Fintype.card_sigma] at full
  rw [Nat.card_eq_fintype_card] at odd
  exact (Nat.not_even_iff_odd.mpr odd) full

#print axioms root_of_odd_count



open CantorPointCountField CantorPointCountFibres

/-- The sextic chart and its marked quintic give the same actual point counts
over the prime field and its quadratic extension. -/
theorem primeCounts {p : ℕ} [Fact p.Prime] [NeZero p] {f : (Base p)[X]} {r : Base p}
    (fd : f.natDegree=6) (fr : f.IsRoot r) :
    projectiveCountOne (mark f r)=Nat.card (EvenPoints f) ∧
      projectiveCountTwo (mark f r)=Nat.card (EvenPoints (f.map (lift p))) := by
  constructor
  · exact count f r fd fr
  · unfold projectiveCountTwo CantorPointCountExtension.ExtPoint
    rw [mark_map]
    letI : Fintype (Ext p) := Fintype.ofFinite _
    exact count _ _ ((natDegree_map_eq_of_injective lift_injective f).trans fd)
      (by unfold IsRoot; simpa only [eval_lift,map_zero] using congrArg (lift p) fr)

theorem actual {p : ℕ} [Fact p.Prime] [NeZero p] {f : (Base p)[X]}
    (fd : f.natDegree=6) (fs : Squarefree f) (two : (2:Base p)≠0)
    (odd : Odd (Nat.card (EvenPoints f))) :
    ∃ r : Base p, f.IsRoot r ∧ (mark f r).natDegree=5 ∧ Squarefree (mark f r) ∧
      2*Nat.card (GuardedCantorAffine.Reduced (mark f r))+2*p =
        Nat.card (EvenPoints f)^2+Nat.card (EvenPoints (f.map (lift p))) := by
  obtain ⟨r,fr⟩ := root_of_odd_count f fd two odd
  obtain ⟨d,s⟩ := degree_and_squarefree fd fs fr
  obtain ⟨one,ext⟩ := primeCounts fd fr
  refine ⟨r,fr,d,s,?_⟩
  rw [←one,←ext]
  exact reduced_point_count_twice _ two s

#print axioms primeCounts
#print axioms actual
end CantorSexticMark
