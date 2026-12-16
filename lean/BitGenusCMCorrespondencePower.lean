module

public import BitGenusCMMatchSections

@[expose] public section

/-! A common extension fixes the parameters of the projectivity. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open BitGenusThetaSections BitGenusCurveDescent

open Polynomial
open scoped Polynomial


theorem fixed_parameters (s : Finset (Closure p)) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ s, (frobenius (Closure p) p)^[n] a = a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨m,hm,h⟩ := ih
    obtain ⟨n,hn,e⟩ := periodic_closure x
    have eq : (frobenius (Closure p) p)^[n] x = x := by
      have r : ∀ i : ℕ, (frobenius (Closure p) p)^[i] x = x^(p^i) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih => rw [Function.iterate_succ_apply',ih,frobenius_def,pow_succ,pow_mul]
      rw [r,e]
    refine ⟨m*n,Nat.mul_pos hm hn,fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|v
    · rw [Nat.mul_comm,Function.iterate_mul,Function.iterate_fixed eq]
    rw [Function.iterate_mul,Function.iterate_fixed (h z v)]

omit [Fact p.Prime] in
theorem move_map {k : Type} [Field k] (σ : k →+* k) {s u v : k}
    (hs : σ s = s) (hu : σ u = u) (hv : σ v = v) (x) :
    (moveLine s u v x).map σ = moveLine s u v (x.map σ) := by
  cases x with
  | none => simp [moveLine,hs]
  | some t =>
    rw [moveLine,param_map σ (by simp [hs]),map_add,map_mul,hu,hv]
    rfl

theorem line_iter {C : Curve} (B : Line p (Closure p) C) (x : C.Point) (n : ℕ) :
    B.q (C.F^[n] x) = (B.q x).map ((frobenius (Closure p) p)^[n]) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',B.base,ih,Option.map_map,Function.iterate_succ']

variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
variable {e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S}

theorem projective_power (h : Corresponds P Q e) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, Q.line.q (e ((curve D I ord reg).F^[n] x)) =
      Q.line.q ((curve D J ord reg).F^[n] (e x)) := by
  obtain ⟨s,t,u,v,hu,m⟩ := h
  obtain ⟨n,hn,f⟩ := fixed_parameters ({s,t,u,v} : Finset (Closure p))
  let σ := (frobenius (Closure p) p)^[n]
  let g : Closure p →+* Closure p := {
    toFun := σ
    map_one' := Function.iterate_fixed (map_one _) n
    map_zero' := Function.iterate_fixed (map_zero _) n
    map_mul' := by
      intro x y
      unfold σ
      clear f hn
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_mul]
    map_add' := by
      intro x y
      unfold σ
      clear f hn
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add] }
  have r (x) (hx : x ∈ ({s,t,u,v} : Finset (Closure p))) : g x = x := f x hx
  refine ⟨n,hn,fun x => ?_⟩
  obtain ⟨a,ha⟩ := (move_bijective s v hu).surjective (P.line.q x)
  have e1 : P.line.q ((curve D I ord reg).F^[n] x) = moveLine s u v (a.map g) :=
    (line_iter P.line x n).trans ((congrArg (Option.map g) ha.symm).trans
      (move_map g (r s (by simp)) (r u (by simp)) (r v (by simp)) a))
  exact (m _ _ e1).trans ((line_iter Q.line (e x) n).trans
    ((congrArg (Option.map g) (m x a ha.symm)).trans
      (move_map g (r t (by simp)) (map_one _) (map_zero _) a))).symm

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.projective_power
