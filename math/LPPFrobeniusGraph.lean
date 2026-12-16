module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Relation

@[expose] public section

/-! Astra 6.2. The exact vector-space sequence behind the second proof
of LPP II 5.6. The incidence maps are the restrictions of embeddings
when this is specialized to reduced finite algebras. -/
noncomputable section
namespace LPPFrobeniusGraph
open scoped BigOperators
open Relation
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

structure Incidence (Edge Left Right : Type*) where
  left : Edge→Left
  right : Edge→Right

variable {E L R K : Type*} [Field K]

def edgeRel (G : Incidence E L R) (u v : L⊕R) : Prop :=
  ∃ e,u=Sum.inl (G.left e) ∧ v=Sum.inr (G.right e)

def componentsSetoid (G : Incidence E L R) : Setoid (L⊕R) where
  r := EqvGen (edgeRel G)
  iseqv := ⟨EqvGen.refl,fun h=>EqvGen.symm _ _ h,fun h₁ h₂=>EqvGen.trans _ _ _ h₁ h₂⟩

abbrev Components (G : Incidence E L R) := Quotient (componentsSetoid G)

def difference (G : Incidence E L R) : ((L⊕R)→K)→ₗ[K] (E→K) where
  toFun x e := x (Sum.inl (G.left e))-x (Sum.inr (G.right e))
  map_add' x y := funext (fun e=>by simp only [Pi.add_apply]; ring)
  map_smul' s x := funext (fun e=>by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring)

def fromComponents (G : Incidence E L R) : (Components G→K)→ₗ[K] LinearMap.ker (difference (K:=K) G) where
  toFun f := ⟨fun t=>f (Quotient.mk _ t),by
    apply LinearMap.mem_ker.mpr
    funext e
    change f (Quotient.mk _ (Sum.inl (G.left e)))-
      f (Quotient.mk _ (Sum.inr (G.right e)))=0
    exact sub_eq_zero.mpr (congrArg f (Quotient.sound (EqvGen.rel _ _ ⟨e,rfl,rfl⟩)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constant {G : Incidence E L R} (x : LinearMap.ker (difference (K:=K) G))
    {u v : L⊕R} (h : EqvGen (edgeRel G) u v) : (x:((L⊕R)→K)) u=x.1 v := by
  induction h with
  | rel _ _ h =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp x.property) e)
  | refl => rfl
  | symm _ _ _ eq => exact eq.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

def kernelEquiv (G : Incidence E L R) : (Components G→K)≃ₗ[K] LinearMap.ker (difference (K:=K) G) where
  toLinearMap := fromComponents (K:=K) G
  invFun x := Quotient.lift x.1 (fun _ _ h=>constant x h)
  left_inv f := by
    funext q
    exact Quotient.inductionOn q (fun _=>rfl)
  right_inv x := by rfl

theorem rank [Fintype E] [Fintype L] [Fintype R] (G : Incidence E L R) :
    Module.finrank K ((E→K) ⧸ LinearMap.range (difference (K:=K) G))+
      (Fintype.card L+Fintype.card R)=Fintype.card E+Nat.card (Components G) := by
  classical
  letI : Fintype (Components G) := Fintype.ofFinite _
  have hK := (kernelEquiv (K:=K) G).finrank_eq.symm
  rw [Module.finrank_fintype_fun_eq_card,←Nat.card_eq_fintype_card] at hK
  have hr := LinearMap.finrank_range_add_finrank_ker (difference (K:=K) G)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,hK] at hr
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (difference (K:=K) G))
  rw [Module.finrank_fintype_fun_eq_card] at hq
  have h := congrArg (fun n=>Module.finrank K ((E→K) ⧸ LinearMap.range (difference (K:=K) G))+n) hr
  rw [←Nat.add_assoc,hq] at h
  exact h.symm

structure Automorphism (G : Incidence E L R) where
  edge : Equiv.Perm E
  left : Equiv.Perm L
  right : Equiv.Perm R
  left_eq : ∀e,G.left (edge e)=left (G.left e)
  right_eq : ∀e,G.right (edge e)=right (G.right e)

def pullback {X : Type*} (f : X→X) : (X→K)→ₗ[K] (X→K) where
  toFun x i := x (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem commute {G : Incidence E L R} (a : Automorphism G) :
    (pullback (K:=K) a.edge).comp (difference (K:=K) G)=
      (difference (K:=K) G).comp (pullback (K:=K) (Equiv.sumCongr a.left a.right)) := by
  apply LinearMap.ext
  intro x
  funext e
  change x (Sum.inl (G.left (a.edge e)))-x (Sum.inr (G.right (a.edge e))) =
    x (Sum.inl (a.left (G.left e)))-x (Sum.inr (a.right (G.right e)))
  rw [a.left_eq,a.right_eq]

theorem keepRange {G : Incidence E L R} (a : Automorphism G) :
    LinearMap.range (difference (K:=K) G) ≤
      (LinearMap.range (difference (K:=K) G)).comap (pullback (K:=K) a.edge) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨pullback (K:=K) (Equiv.sumCongr a.left a.right) x,?_⟩
  exact (DFunLike.congr_fun (commute (K:=K) a) x).symm

def action {G : Incidence E L R} (a : Automorphism G) :
    ((E→K) ⧸ LinearMap.range (difference (K:=K) G))→ₗ[K]
      ((E→K) ⧸ LinearMap.range (difference (K:=K) G)) :=
  (LinearMap.range (difference (K:=K) G)).mapQ (LinearMap.range (difference (K:=K) G))
    (pullback (K:=K) a.edge) (keepRange (K:=K) a)

theorem pullback_pow {X : Type*} (e : Equiv.Perm X) (n : ℕ) :
    (pullback (K:=K) e)^n=pullback ((e^n:Equiv.Perm X):X→X) := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro x
    funext i
    rfl
  | succ n ih =>
    rw [pow_succ,pow_succ',ih]
    rfl

theorem finiteOrder [Finite E] {G : Incidence E L R} (a : Automorphism G) :
    ∃ n : ℕ,0<n ∧ (action (K:=K) a)^n=1 := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  let t := orderOf a.edge
  have P : (pullback (K:=K) a.edge)^t=1 := by
    rw [pullback_pow]
    dsimp only [t]
    rw [pow_orderOf_eq_one]
    rfl
  refine ⟨t,orderOf_pos a.edge,?_⟩
  unfold action
  rw [←Submodule.mapQ_pow]
  apply LinearMap.ext
  intro q
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (difference (K:=K) G)) q
  change Submodule.Quotient.mk (((pullback (K:=K) a.edge)^t) x)=Submodule.Quotient.mk x
  rw [P]
  rfl

end LPPFrobeniusGraph

set_option linter.hashCommand false in
#print axioms LPPFrobeniusGraph.rank
set_option linter.hashCommand false in
#print axioms LPPFrobeniusGraph.finiteOrder
