module

public import NativeProbeFiniteCoupling
public import ProbeTuples

@[expose] public section

/-! Astra 6.2. Uniform finite subsets and their exact Cartesian powers.
The returned table indexes the same population as the verified tuple count. -/
noncomputable section
namespace NativeProbeFiniteSubsets

open PrivateVirtualUniform NativeProbeFiniteCoupling Finset
open scoped BigOperators Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000

theorem sub_prob {A : Type*} (S : Finset A) (test : A→Prop) [DecidablePred test] :
    prob (fun a : ↥S=>test a.val) = ((S.filter test).card:ℝ)/S.card := by
  let e : ↥S ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  have eq : ((univ : Finset (↥S)).filter (fun s => test s.val)).map e = S.filter test := by
    ext z
    rw [mem_map,mem_filter]
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s.property,(mem_filter.mp hs).2⟩
    · rintro ⟨hz,hy⟩
      exact ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  rw [prob_card,Fintype.card_coe,←eq,card_map]
  apply congrArg (fun z : ℝ=>z/S.card)
  apply congrArg (fun U : Finset (↥S)=>(U.card:ℝ))
  ext z
  simp only [mem_filter]

def tupleEquiv {A : Type*} (S : Finset A) (k : ℕ) :
    (Fin k→↥S) ≃ ↥(ProbeTuples.tuples S k) where
  toFun t := ⟨fun i=>(t i).val,Fintype.mem_piFinset.mpr (fun i=>(t i).property)⟩
  invFun t i := ⟨t.val i,Fintype.mem_piFinset.mp t.property i⟩
  left_inv t := funext (fun i=>Subtype.ext (show (t i).val=(t i).val from rfl))
  right_inv t := Subtype.ext (show (fun i=>t.val i)=t.val from rfl)

theorem tuple_prob {A : Type*} (S : Finset A) (k : ℕ) (test : (Fin k→A)→Prop) [DecidablePred test] :
    prob (fun t : Fin k→↥S=>test (fun i=>(t i).val)) =
      (((ProbeTuples.tuples S k).filter test).card:ℝ)/(ProbeTuples.tuples S k).card := by
  let e := tupleEquiv S k
  calc
    _ = prob (fun t : Fin k→↥S=>test (e t).val) := rfl
    _ = prob (fun t : ↥(ProbeTuples.tuples S k)=>test t.val) :=
      prob_equiv e (fun t : ↥(ProbeTuples.tuples S k)=>test t.val)
    _ = _ := sub_prob (ProbeTuples.tuples S k) test

theorem tuple_price {A : Type*} (S : Finset A) (k : ℕ) (test : (Fin k→A)→Prop)
    (hs : S.Nonempty) (price : ℕ) (hp : 0<price)
    (budget : price*((ProbeTuples.tuples S k).filter test).card≤(ProbeTuples.tuples S k).card) :
    prob (fun t : Fin k→↥S=>test (fun i=>(t i).val)) ≤ 1/(price:ℝ) := by
  have hp' : 0<(price:ℝ) := by exact_mod_cast hp
  have size : 0<((ProbeTuples.tuples S k).card:ℝ) := by
    rw [ProbeTuples.size]
    exact Nat.cast_pos.mpr (pow_pos (card_pos.mpr hs) _)
  rw [tuple_prob S k test]
  have h : (price:ℝ)*((ProbeTuples.tuples S k).filter test).card ≤ (ProbeTuples.tuples S k).card := by exact_mod_cast budget
  calc
    _ ≤ (((ProbeTuples.tuples S k).card:ℝ)/(price:ℝ))/(ProbeTuples.tuples S k).card :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hp').mpr (by rwa [mul_comm])) size.le
    _ = _ := by field_simp <;> ring

end NativeProbeFiniteSubsets
