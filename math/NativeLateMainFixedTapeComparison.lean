module

public import NativeLateMainFixedCount
public import NativeMainEarlyIncomingProxy
public import PhysicalLateCountArithmetic
public import OriginalFiniteCoefficientLaw

@[expose] public section

/-! Astra 6.2. Full-word count comparison including exhausted draws and
the rational denominator factor outcome. -/
noncomputable section
namespace NativeLateMainFixedTapeComparison

open Finset Real FifthIncoming
open NativeLateMainFixedCount
open FiniteExpectation OriginalFieldLaw
open NativeMainEarlyIncomingProxy (fails)
open PhysicalLateCountArithmetic (exceeds)
open OriginalFiniteCoefficientLaw (vectors)
open scoped Classical BigOperators
set_option maxRecDepth 20500
set_option maxHeartbeats 10000000

def complete (n : ℕ) (xs : List (Option ℤ)) :=
  xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)

theorem exhausted {n j σ : ℕ} (sp : 0<σ) (jp : 0<j) :
    let P:=vectors σ j sp jp (n+2)
    P.mean (fun xs=>if complete n xs then 0 else 1) =
      1-FifthOwnFieldCount.finiteMean σ j (n+2) (fun _=>1) := by
  intro P
  have c : P.mean (DyadicSearchLaw.completed (fun _ : Fin (n+2)→ℤ=>1))=
      FifthOwnFieldCount.finiteMean σ j (n+2) (fun _=>1) :=
    OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  have add := P.mean_add (DyadicSearchLaw.completed (fun _ : Fin (n+2)→ℤ=>1))
    (fun xs=>if complete n xs then 0 else 1)
  have e : (fun xs=>DyadicSearchLaw.completed (fun _ : Fin (n+2)→ℤ=>1) xs+
    (if complete n xs then 0 else 1))=(fun _=>1) := by
    funext xs
    unfold DyadicSearchLaw.completed complete
    split <;> simp_all
  rw [e,P.mean_const,c] at add
  linarith only [add]

theorem onTape {k N n : ℕ} [NeZero N] (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (c b : ℝ) (cp : 0<c) (b0 : 0≤b) (b2 : b≤2)
    (xs : List (Option ℤ)) :
    let S:=densitySum k N i p Q r
    let U:=proxySum k N i p Q r f
    let R:=remainder k N i p Q r f
    let Z:=observed (N:=N) k i p Q r f xs
    let W := if IsUnit (Q:ZMod N) then (0:ℝ) else 1
    let L := if complete n xs then (0:ℝ) else 1
    (Z/c-b)^2≤3*((1/c^2)*DyadicSearchLaw.completed (fun x=>(U x-S)^2) xs+
      (1/c^2)*DyadicSearchLaw.completed (fun x=>(R x)^2) xs+(S/c-b)^2)+4*(W+L) ∧
    exceeds (c/20) (Z-c*b)≤exceeds (1/100) (S/c-b)+
      DyadicSearchLaw.completed (fun x=>fails S (U x)) xs+
      (65536/c^2)*DyadicSearchLaw.completed (fun x=>(R x)^2) xs+W+L := by
  intro S U R Z W L
  have ln : 0≤L := by dsimp only [L];split <;> norm_num
  have rn : 0≤DyadicSearchLaw.completed (fun x=>(R x)^2) xs := by
    unfold DyadicSearchLaw.completed
    split
    · exact sq_nonneg _
    · exact le_rfl
  have un : 0≤DyadicSearchLaw.completed (fun x=>(U x-S)^2) xs := by
    unfold DyadicSearchLaw.completed
    split
    · exact sq_nonneg _
    · exact le_rfl
  have pr : 0≤DyadicSearchLaw.completed (fun x=>fails S (U x)) xs := by
    unfold DyadicSearchLaw.completed
    split
    · dsimp only
      unfold fails
      split <;> norm_num
    · exact le_rfl
  have et (x y : ℝ) : 0≤exceeds x y ∧ exceeds x y≤1 := by unfold exceeds;split <;> norm_num
  have br := pow_le_pow_left₀ b0 b2 2
  let E1 := (Z/c-b)^2≤3*((1/c^2)*DyadicSearchLaw.completed (fun x=>(U x-S)^2) xs+
    (1/c^2)*DyadicSearchLaw.completed (fun x=>(R x)^2) xs+(S/c-b)^2)+4*(W+L)
  let E2 := exceeds (c/20) (Z-c*b)≤exceeds (1/100) (S/c-b)+
    DyadicSearchLaw.completed (fun x=>fails S (U x)) xs+
    (65536/c^2)*DyadicSearchLaw.completed (fun x=>(R x)^2) xs+W+L
  have flat (h : Z=0) (debt : 1≤W+L) : E1∧E2 := by
    dsimp only [E1,E2]
    rw [h,zero_div,zero_sub,neg_sq]
    constructor
    · have a := mul_nonneg (one_div_nonneg.mpr (sq_nonneg c)) un
      have d := mul_nonneg (one_div_nonneg.mpr (sq_nonneg c)) rn
      nlinarith only [br,a,d,sq_nonneg (S/c-b),debt]
    · have a := mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤65536) (sq_nonneg c)) rn
      linarith only [(et (c/20) (0-c*b)).2,(et (1/100) (S/c-b)).1,a,pr,debt]
  by_cases hp : IsUnit (Q:ZMod N)
  · by_cases hx : complete n xs
    · have e : Z=U (PhysicalFiniteSampler.decode (n+2) xs)+R (PhysicalFiniteSampler.decode (n+2) xs) := by
        dsimp only [Z,observed]
        rw [if_pos hp,countTape]
        exact if_pos hx
      have debt : W+L=0 := by simp only [W,L,if_pos hp,if_pos hx,add_zero]
      have eW : W=0 := if_pos hp
      have eL : L=0 := if_pos hx
      have same (F : (Fin (n+2)→ℤ)→ℝ) :
          DyadicSearchLaw.completed F xs=F (PhysicalFiniteSampler.decode (n+2) xs) := if_pos hx
      simp_rw [same]
      rw [debt,mul_zero,add_zero,eW,eL,add_zero,add_zero]
      have E := PhysicalLateCountArithmetic.energy (m:=c) (S:=S) (b:=b) e
      have T := PhysicalLateCountArithmetic.threshold (S:=S) cp b2 e
      constructor
      · apply E.trans_eq
        rw [←sub_div,div_pow,div_pow]
        ring
      · apply T.trans_eq
        change _+fails S _+65536*(_/c)^2=_
        rw [div_pow]
        ring
    · have h : Z=0 := by
        dsimp only [Z,observed]
        rw [if_pos hp,countTape]
        exact if_neg hx
      exact flat h (by simp only [W,L,if_pos hp,if_neg hx,zero_add,le_refl])
  · have h : Z=0 := if_neg hp
    exact flat h (by simp only [W,if_neg hp];linarith only [ln])

theorem expected {k N n : ℕ} [NeZero N] (i : Fin 5) (p Q r j σ : ℕ)
    (f : FieldIncidences.Form (n+2)) (c b : ℝ) (cp : 0<c) (b0 : 0≤b) (b2 : b≤2)
    (sp : 0<σ) (jp : 0<j) :
    let P:=vectors σ j sp jp (n+2)
    let S:=densitySum k N i p Q r
    let U:=proxySum k N i p Q r f
    let R:=remainder k N i p Q r f
    let Z:=observed (N:=N) k i p Q r f
    let E:=FifthOwnFieldCount.finiteMean σ j (n+2)
    let W:=if IsUnit (Q:ZMod N) then (0:ℝ) else 1
    let L:=1-E (fun _=>1)
    P.mean (fun xs=>(Z xs/c-b)^2)≤3*((1/c^2)*E (fun x=>(U x-S)^2)+
      (1/c^2)*E (fun x=>(R x)^2)+(S/c-b)^2)+4*(W+L) ∧
    P.mean (fun xs=>exceeds (c/20) (Z xs-c*b))≤exceeds (1/100) (S/c-b)+
      E (fun x=>fails S (U x))+(65536/c^2)*E (fun x=>(R x)^2)+W+L := by
  intro P S U R Z E W L
  have boundary := exhausted (n:=n) sp jp
  have read (F : (Fin (n+2)→ℤ)→ℝ) : P.mean (DyadicSearchLaw.completed F)=E F :=
    OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  have a := P.mono (fun xs _ => (onTape (k:=k) (N:=N) (n:=n) i p Q r f c b cp b0 b2 xs).1)
  have tails := P.mono (fun xs _ => (onTape (k:=k) (N:=N) (n:=n) i p Q r f c b cp b0 b2 xs).2)
  change _≤P.mean (fun xs=>3*((1/c^2)*DyadicSearchLaw.completed (fun x=>(U x-S)^2) xs+
      (1/c^2)*DyadicSearchLaw.completed (fun x=>(R x)^2) xs+(S/c-b)^2)+
      4*(W+(if complete n xs then 0 else 1))) at a
  change _≤P.mean (fun xs=>exceeds (1/100) (S/c-b)+
      DyadicSearchLaw.completed (fun x=>fails S (U x)) xs+
      (65536/c^2)*DyadicSearchLaw.completed (fun x=>(R x)^2) xs+W+(if complete n xs then 0 else 1)) at tails
  rw [P.mean_add,P.mean_scale,P.mean_scale,P.mean_add,P.mean_add,P.mean_add,P.mean_scale,P.mean_scale,
    P.mean_const,P.mean_const,read,read,boundary] at a
  rw [P.mean_add,P.mean_add,P.mean_add,P.mean_add,P.mean_scale,P.mean_const,P.mean_const,
    read,read,boundary] at tails
  exact ⟨a,tails⟩

end NativeLateMainFixedTapeComparison
