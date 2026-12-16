module

public import BitGenusCMLocalPowers

@[expose] public section

/-! A family of independent horizontal sections yields p² times as many independent sections in a controlled higher degree. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


variable {p : ℕ} [CharP (κ O) p] {I : Type} [Fintype I]

theorem amplify (x : I → Q L) (C : ∀ i, Patch N (x i)) {H : I → Fn L O}
    (flat : ∀ i, N.Flat n (H i)) (e : (n:κ O) = 0)
    (interp : ∀ i j, H i (x j) = if i = j then 1 else 0)
    (hm : Even m) (big : 64*p ≤ m) :
    LinearIndependent (κ O) (fun i : I × Multi p => H i.1 * (C i.1).term m i.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra ne
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  obtain ⟨i,hi,min⟩ := Finset.exists_min_image s (fun i => order i.2)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  let B := (C i.1).A
  let d := B.test (x i.1) (word i.2) (n+m)
  have a := congrArg d hc
  rw [map_sum,map_zero,Finset.sum_eq_single i] at a
  · rw [map_smul,smul_eq_mul] at a
    have nz := (Finset.mem_filter.mp hi).2
    apply mul_ne_zero nz _ a
    change B.test _ _ _ _ ≠ 0
    rw [B.constant _ _ (flat i.1).1 ((flat i.1).killed e B) ((C i.1).grade hm big i.2),
      interp,ite_eq_left rfl,one_mul]
    exact ((C i.1).detect hm big le_rfl).mpr rfl
  · intro r _ hri
    rw [map_smul]
    by_cases hr : c r = 0
    · rw [hr,zero_smul]
    apply smul_eq_zero.mpr
    right
    change B.test _ _ _ _ = 0
    rw [B.constant _ _ (flat r.1).1 ((flat r.1).killed e B) ((C r.1).grade hm big r.2),interp]
    by_cases he : r.1 = i.1
    · rw [ite_eq_left he,one_mul,he]
      exact not_ne_iff.mp (mt ((C i.1).detect hm big
        (min r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩))).mp
        (fun e' => hri (Prod.ext he e'.symm)))
    · rw [ite_eq_right he,zero_mul]
  · simp

theorem grade_bound (T : N.Frame) [NeZero k] (ek : Even k) (uk : O.valuation k = 1)
    {H : I → Fn L O} (g : ∀ i, L.Grade O (k^2) (H i))
    (li : LinearIndependent (κ O) H) : Fintype.card I ≤ k^4 := by
  choose F h e using fun i => (g i).2
  exact N.rank_bound T.two ek uk F h (show LinearIndependent (κ O) (fun i => L.image O (F i)) by
    simpa only [e] using li)

theorem flat_bound (T : N.Frame) (chart : ∀ x : Q L, Patch N x)
    {H : I → Fn L O} (flat : ∀ i, N.Flat n (H i)) (li : LinearIndependent (κ O) H)
    (hn : Even n) (e : (n:κ O) = 0) [NeZero k] (ek : Even k) (uk : O.valuation k = 1)
    (hm : Even m) (big : 64*p ≤ m) (total : n+m = k^2) :
    Fintype.card I * p^2 ≤ k^4 := by
  obtain ⟨J,inst,x,c,card,ev⟩ := interpolation li
  let G (j : J) := ∑ i, c j i • H i
  have gf (j) : N.Flat n (G j) := Flat.span hn flat _
  have gi (i j) : G i (x j) = if i = j then 1 else 0 := by
    simpa only [G,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using ev i j
  have h := amplify x (fun i => chart (x i)) gf e gi hm big
  have b := grade_bound T ek uk (fun i : J × Multi p => by
    rw [← total]
    exact (gf i.1).1.mul ((chart _).grade hm big i.2)) h
  simpa only [Multi,Fintype.card_prod,Fintype.card_fin,card,sq] using b

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.flat_bound
