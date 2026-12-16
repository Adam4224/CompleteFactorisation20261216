module

public import AuxiliaryPrintedFieldSupply
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. Independent draws from the original auxiliary field
law, before any pivot or private class is revealed. -/
noncomputable section
namespace OriginalAuxiliaryPool
open Finset Real Filter FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryCleanTape AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryPrintedFieldSupply
open PrivateVirtualUniform (indicator)
open scoped Classical BigOperators Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

abbrev FieldDraw := ℕ×ℕ×List (Option ℤ)
variable (u : Sampler) (M n : ℕ)

def one (f : FieldDraw→ℝ) := tapeMean u M n (fun Q r xs=>f (Q,r,xs))
def pool : ℕ→(List FieldDraw→ℝ)→ℝ
  | 0,f => f []
  | m+1,f => one u M n (fun a=>pool m (fun tail=>f (a::tail)))

private theorem one_mono {f g : FieldDraw→ℝ} (point : ∀x,f x≤g x) : one u M n f≤one u M n g :=
  mono u M n (fun Q _ r _ xs _=>point (Q,r,xs))

private theorem one_const (env : 0<envSize M) (c : ℝ) : one u M n (fun _=>c)=c :=
  (constantOnField u M n (fun _ _=>c)).trans (FifthOwnRationalPopulation.meanConst M env c)

theorem pool_mono (m : ℕ) {f g : List FieldDraw→ℝ} (h : ∀x,f x≤g x) : pool u M n m f≤pool u M n m g := by
  induction m generalizing f g with
  | zero => exact h []
  | succ m ih => exact one_mono u M n (fun a=>ih (fun l=>h (a::l)))

theorem pool_const (env : 0<envSize M) (m : ℕ) (c : ℝ) : pool u M n m (fun _=>c)=c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pool,ih,one_const u M n env]

theorem pool_sum {I : Type*} (J : Finset I) (m : ℕ) (f : I→List FieldDraw→ℝ) :
    pool u M n m (fun w=>∑i∈J,f i w)=∑i∈J,pool u M n m (f i) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [pool]
    have inside (a : FieldDraw) := ih (fun i w=>f i (a::w))
    simp_rw [inside]
    exact AuxiliaryCleanTape.sum u M n J _

theorem all_fail (env : 0<envSize M) (m : ℕ) (bad : FieldDraw→Prop) :
    pool u M n m (fun xs=>indicator (∀x∈xs,bad x))=(one u M n (fun x=>indicator (bad x)))^m := by
  induction m with
  | zero => simp [pool,indicator]
  | succ m ih =>
    rw [pool]
    have split (a : FieldDraw) : pool u M n m (fun tail=>indicator (∀x∈a::tail,bad x))=
        (one u M n (fun x=>indicator (bad x)))^m * indicator (bad a) := by
      by_cases ba : bad a
      · simpa [indicator,List.forall_mem_cons,ba] using ih
      · simp only [List.forall_mem_cons,ba,false_and,indicator,if_false,mul_zero]
        exact pool_const u M n env m 0
    simp_rw [split]
    exact (scale u M n _ _).trans (pow_succ _ _).symm

theorem simultaneous {I : Type*} (J : Finset I) (env : 0<envSize M) (m : ℕ) (bad : I→FieldDraw→Prop)
    (ρ : ℝ) (rate : ∀i∈J,one u M n (fun x=>indicator (bad i x))≤ρ) :
    pool u M n m (fun xs=>indicator (∃i∈J,∀x∈xs,bad i x))≤J.card*ρ^m := by
  have point (xs : List FieldDraw) :
      indicator (∃i∈J,∀x∈xs,bad i x)≤∑i∈J,indicator (∀x∈xs,bad i x) := by
    by_cases existsBad : ∃i∈J,∀x∈xs,bad i x
    · obtain ⟨i,inside,fails⟩ := existsBad
      have le := single_le_sum (f:=fun j=>indicator (∀x∈xs,bad j x))
        (fun j _=>PrivateVirtualUniform.indicator_nonneg _) inside
      simpa only [indicator,if_pos fails,if_pos (show ∃i∈J,∀x∈xs,bad i x from ⟨i,inside,fails⟩)] using le
    · simp only [indicator,if_neg existsBad]
      exact sum_nonneg (fun j _=>PrivateVirtualUniform.indicator_nonneg _)
  apply (pool_mono u M n m point).trans
  rw [pool_sum u M n J m (fun i xs=>indicator (∀x∈xs,bad i x))]
  simp_rw [all_fail u M n env]
  have h := sum_le_sum (s:=J) (fun i hi=>pow_le_pow_left₀
    (show 0≤one u M n (fun x=>indicator (bad i x)) by
      rw [←one_const u M n env 0]
      exact one_mono u M n (fun x=>PrivateVirtualUniform.indicator_nonneg _)) (rate i hi) m)
  simpa only [sum_const,nsmul_eq_mul] using h
end OriginalAuxiliaryPool
