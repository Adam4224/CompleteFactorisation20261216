module

public import BitGenusGeometricMark

@[expose] public section

/-! Extract a plane equation by linear algebra on the spaces of functions
with poles bounded by 5P and 10P. We only use upper bounds on dimensions.
The degree-two coordinate x has a double pole at P. -/
noncomputable section
namespace BitGenusThetaSections
open Polynomial Module
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K U : Type} [Field K] {x : U → K} {i : U → U}

abbrev Poly (K : Type) [Field K] (n : ℕ) := ↥(degreeLT K n)
def value {n : ℕ} (x : U → K) (a : Poly K n) (u : U) := a.val.eval (x u)

theorem dim (K : Type) [Field K] (n : ℕ) : finrank K (Poly K n) = n :=
  (degreeLTEquiv K n).finrank_eq.trans (finrank_fin_fun K)

local instance polyFinite (n : ℕ) : Module.Finite K (Poly K n) :=
  Module.Finite.of_surjective (degreeLTEquiv K n).symm.toLinearMap (degreeLTEquiv K n).symm.surjective

structure Spaces (x : U → K) (i : U → U) where
  V : Submodule K (U → K)
  W : Submodule K (U → K)
  finiteV : Module.Finite K V
  finiteW : Module.Finite K W
  boundV : finrank K V ≤ 4
  boundW : finrank K W ≤ 9
  quadratic : ∀ a : Poly K 3, value x a ∈ V
  quintic : ∀ a : Poly K 6, value x a ∈ W
  products : ∀ g ∈ V, ∀ h ∈ V, g*h ∈ W
  stable : ∀ g ∈ V, g ∘ i ∈ V
  separates : ∀ u, i u ≠ u → ∃ g ∈ V, g (i u) ≠ g u

structure Cover (x : U → K) (i : U → U) : Prop where
  onto : Function.Surjective x
  fibers : ∀ u v, x v = x u ↔ v = u ∨ v = i u
  square : Function.Involutive i
  five : Nat.card {u // i u = u} = 5

omit [Field K] in
theorem Cover.same (H : Cover x i) (u : U) : x (i u) = x u := (H.fibers u _).mpr (.inr rfl)

omit [Field K] in
theorem Cover.many [Infinite K] (H : Cover x i) :
    {t : K | ∃ u, x u = t ∧ i u ≠ u}.Infinite := by
  let : Finite {u // i u = u} := (Nat.card_ne_zero.mp (by rw [H.five]; decide)).2
  refine (Set.infinite_univ.sdiff (Set.finite_range (fun z : {u // i u = u} => x z.val))).mono ?_
  intro t ht
  obtain ⟨u,rfl⟩ := H.onto t
  exact ⟨u,rfl,fun e => ht.2 ⟨⟨u,e⟩,rfl⟩⟩

def small (x y : U → K) : Poly K 3 × K →ₗ[K] U → K where
  toFun z u := value x z.1 u + z.2 * y u
  map_add' z w := by
    funext u
    simp [value,add_mul,add_add_add_comm]
  map_smul' c z := by
    funext u
    simp [value,eval_smul,mul_add,mul_assoc]

def big (x y : U → K) : Poly K 6 × Poly K 3 →ₗ[K] U → K where
  toFun z u := value x z.1 u + value x z.2 u * y u
  map_add' z w := by
    funext u
    simp [value,add_mul,add_add_add_comm]
  map_smul' c z := by
    funext u
    simp [value,eval_smul,mul_add,mul_assoc]

variable [Infinite K] (H : Cover x i) (L : Spaces x i) (two : (2:K) ≠ 0)

include H L in
theorem choose_y : ∃ y ∈ L.V, y ≠ 0 ∧ ∀ u, y (i u) = -y u := by
  obtain ⟨_,u,_,hu⟩ := H.many.nonempty
  obtain ⟨g,hg,ne⟩ := L.separates u hu
  refine ⟨g ∘ i - g,L.V.sub_mem (L.stable _ hg) hg,fun h => ne ?_,fun v => ?_⟩
  · exact sub_eq_zero.mp (congrFun h u)
  · simp [H.square v]

include H two in
theorem even_odd {a : K[X]} {b y : U → K}
    (ev : ∀ u, b (i u) = b u) (neg : ∀ u, y (i u) = - y u)
    (eq : ∀ u, a.eval (x u) + b u * y u = 0) :
    a = 0 ∧ ∀ u, b u * y u = 0 := by
  have first : a = 0 := by
    apply Polynomial.funext
    intro t
    obtain ⟨u,rfl⟩ := H.onto t
    have e := eq (i u)
    rw [H.same,ev,neg] at e
    rw [eval_zero]
    apply mul_left_cancel₀ two
    linear_combination eq u + e
  exact ⟨first,fun u => by simpa only [first,eval_zero,zero_add] using eq u⟩

variable {y : U → K} (mem : y ∈ L.V) (nz : y ≠ 0) (neg : ∀ u, y (i u) = - y u)

include H L two mem nz neg in
theorem span_small : LinearMap.range (small x y) = L.V := by
  let : Module.Finite K L.V := L.finiteV
  have inj : Function.Injective (small x y) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,c⟩ e
    obtain ⟨ha,hc⟩ := even_odd H two (a := a.val) (b := fun _ => c) (fun _ => rfl)
      neg (fun u => congrFun e u)
    refine Prod.ext (Subtype.ext ha) ?_
    by_contra h
    exact nz (funext fun u => (mul_eq_zero.mp (hc u)).resolve_left h)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨⟨a,c⟩,rfl⟩
    exact L.V.add_mem (L.quadratic a) (L.V.smul_mem c mem)
  · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,dim,Module.finrank_self]
    exact L.boundV

include H L two mem nz neg in
theorem nonbranch (u : U) (ne : i u ≠ u) : y u ≠ 0 := by
  intro hy
  obtain ⟨g,hg,h⟩ := L.separates u ne
  rw [← span_small H L two mem nz neg] at hg
  obtain ⟨⟨a,c⟩,rfl⟩ := hg
  apply h
  change a.val.eval (x (i u)) + c * y (i u) = a.val.eval (x u) + c * y u
  rw [H.same,neg,hy,neg_zero]

include H L two mem nz neg in
theorem span_big : LinearMap.range (big x y) = L.W := by
  let : Module.Finite K L.W := L.finiteW
  have inj : Function.Injective (big x y) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ e
    obtain ⟨ha,hb⟩ := even_odd H two (a := a.val) (b := value x b)
      (fun u => by rw [value,value,H.same]) neg (fun u => congrFun e u)
    refine Prod.ext (Subtype.ext ha) (Subtype.ext ?_)
    change b.val = 0
    apply Polynomial.eq_of_infinite_eval_eq
    refine H.many.mono ?_
    rintro _ ⟨u,rfl,hu⟩
    exact (mul_eq_zero.mp (hb u)).resolve_right (nonbranch H L two mem nz neg u hu) |>.trans
      eval_zero.symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    exact L.W.add_mem (L.quintic a) (L.products _ (L.quadratic b) y mem)
  · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,dim,dim]
    exact L.boundW

include H L two mem nz neg in
theorem equation : ∃ a : Poly K 6, ∀ u, y u ^ 2 = a.val.eval (x u) := by
  have sq := L.products y mem y mem
  rw [← span_big H L two mem nz neg] at sq
  obtain ⟨⟨a,b⟩,he⟩ := sq
  have eq (u : U) : a.val.eval (x u) + b.val.eval (x u) * y u = y u * y u := congrFun he u
  refine ⟨a,fun u => ?_⟩
  have e := eq (i u)
  rw [H.same,neg] at e
  apply mul_left_cancel₀ two
  linear_combination -eq u - e

include H L two mem nz neg in
theorem anti_line {g : U → K} (hg : g ∈ L.V) (sg : ∀ u, g (i u) = - g u) :
    ∃ c : K, ∀ u, g u = c * y u := by
  rw [← span_small H L two mem nz neg] at hg
  obtain ⟨⟨a,c⟩,he⟩ := hg
  have eq (u : U) : a.val.eval (x u) + c * y u = g u := congrFun he u
  refine ⟨c,fun u => ?_⟩
  have e := eq (i u)
  rw [H.same,neg,sg] at e
  apply mul_left_cancel₀ two
  linear_combination e - eq u

omit [Infinite K] in
include H two nz neg in
theorem good [IsAlgClosed K] {a : Poly K 6} (eq : ∀ u, y u ^ 2 = a.val.eval (x u)) :
    a.val.natDegree = 5 ∧ Squarefree a.val := by
  have an : a.val ≠ 0 := by
    intro h
    apply nz
    funext u
    exact eq_zero_of_pow_eq_zero (by rw [eq,h,eval_zero] : y u ^ 2 = 0)
  have cap : a.val.natDegree < 6 := (natDegree_lt_iff_degree_lt an).mpr (mem_degreeLT.mp a.property)
  let : Finite {u // i u = u} := (Nat.card_ne_zero.mp (by rw [H.five]; decide)).2
  let : Fintype {u // i u = u} := Fintype.ofFinite _
  have roots (u : {z // i z = z}) : x u.val ∈ a.val.roots.toFinset := by
    have h := neg u.val
    rw [u.property] at h
    have zero : y u.val = 0 := (mul_eq_zero.mp
      ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp h))).resolve_left two
    rw [Multiset.mem_toFinset,mem_roots an,IsRoot.def,← eq,zero]
    norm_num
  let j : {z // i z = z} → ↥a.val.roots.toFinset := fun u => ⟨_,roots u⟩
  have inj : Function.Injective j := by
    intro u v e
    have h : x u.val = x v.val := congrArg Subtype.val e
    exact Subtype.ext (((H.fibers v.val u.val).mp h).elim id (fun t => t.trans v.property))
  have count := Fintype.card_le_of_injective j inj
  rw [Fintype.card_coe,← Nat.card_eq_fintype_card,H.five] at count
  have m := Multiset.toFinset_card_le a.val.roots
  have d := Polynomial.card_roots' a.val
  exact ⟨by omega, ((Polynomial.nodup_roots_iff_of_splits an (IsAlgClosed.splits a.val)).mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega))).squarefree⟩

include H L two mem nz neg in
theorem bijective {a : K[X]} (eq : ∀ u, y u ^ 2 = a.eval (x u)) :
    Function.Bijective (fun u => (⟨(x u,y u),eq u⟩ : CantorPointCountBase.AffinePoint a)) := by
  constructor
  · intro u v e
    have h : (x u,y u) = (x v,y v) := congrArg Subtype.val e
    rcases (H.fibers v u).mp (congrArg Prod.fst h) with he | rfl
    · exact he
    by_contra ne
    have s : y (i v) = y v := congrArg Prod.snd h
    exact nonbranch H L two mem nz neg v ne ((mul_eq_zero.mp
      ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp (s.symm.trans (neg v))))).resolve_left two)
  · rintro ⟨⟨t,z⟩,hz⟩
    obtain ⟨u,rfl⟩ := H.onto t
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((eq u).trans hz.symm) with h|h
    · exact ⟨u,Subtype.ext (Prod.ext rfl h)⟩
    · exact ⟨i u,Subtype.ext (Prod.ext (H.same u) ((neg u).trans (by rw [h,neg_neg])))⟩

end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.equation
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.good
