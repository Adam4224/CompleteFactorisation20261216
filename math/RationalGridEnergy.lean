module

public import RationalSampling

@[expose] public section

/-! Astra 6.2. Cell residuals on the same original (Q,r,s) draws.
The cost summed over the full grid has the whole-box large-sieve bound. -/
noncomputable section
namespace RationalGridEnergy
open Finset OriginalRational RationalSampling
open scoped BigOperators Classical

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def cell (S : Finset ℕ) (label : ℕ → I) (i : I) :=
  S.filter (fun v => label v = i)

theorem sumCard (S : Finset ℕ) (bins : Finset I) (label : ℕ → I)
    (covered : ∀ v∈S, label v∈bins) :
    (∑ i∈bins, ((cell S label i).card : ℝ)) = S.card := by
  have eq (i : I) : ((cell S label i).card : ℝ) =
      ∑ _v∈S.filter (fun v => label v=i), (1:ℝ) := by simp [cell]
  simp_rw [eq]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (sum_fiberwise_of_maps_to covered (fun _ => (1:ℝ)))

def sampleSum (q Q : ℕ) [NeZero q] (vs bs rs : Finset ℕ)
    (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) : ℝ :=
  if h : Q=0 then 0 else
    haveI : NeZero Q := ⟨h⟩
    ∑ t∈rs ×ˢ (univ : Finset (ZMod q)), sampleCost Q q vs bs wQ wq t

theorem sample_le (q Q : ℕ) [NeZero q] (Qp : Q.Prime) (vs bs rs : Finset ℕ)
    (wQ : (ZMod Q)ˣ) (wq Qu : (ZMod q)ˣ) (qu : (Qu:ZMod q)=Q)
    (short : ∀r∈rs,r<Q) : sampleSum q Q vs bs rs wQ wq ≤ energy q vs bs Q := by
  letI : NeZero Q := ⟨Qp.ne_zero⟩
  unfold sampleSum
  rw [dif_neg Qp.ne_zero]
  exact sampledEnergy Q q vs bs wQ wq Qu qu rs short _ (fun t ht => (mem_product.mp ht).1)

/-- Both original sampling intervals and the whole marked residue space occur on
the left. Only the underlying integer ranges, primality and coprimality are inputs. -/
theorem sampled (q : ℕ) [NeZero q] (M lo T : ℕ) (mp : 0<M) (qs rs vs bs : Finset ℕ)
    (vsBins : Finset I) (bsBins : Finset J) (vkey : ℕ→I) (bkey : ℕ→J)
    (vBins : ∀v∈vs,vkey v∈vsBins) (bBins : ∀b∈bs,bkey b∈bsBins)
    (pr : ∀Q∈qs,Q.Prime) (band : ∀Q∈qs,lo≤Q ∧ Q≤M) (short : ∀Q∈qs,∀r∈rs,r<Q)
    (size : ∀v∈vs,∀b∈bs,v*b≤T) (pos : ∀v∈vs,0<v) (denPrime : ∀b∈bs,b.Prime)
    (vc : ∀Q∈qs,∀v∈vs,v.Coprime Q ∧ v.Coprime q)
    (bc : ∀Q∈qs,∀b∈bs,b.Coprime Q ∧ b.Coprime q)
    (wQ : ∀Q : ℕ,(ZMod Q)ˣ) (wq Qu : ℕ→(ZMod q)ˣ)
    (unit : ∀Q∈qs,((Qu Q):ZMod q)=Q) :
    (lo:ℝ)*(∑i∈vsBins,∑j∈bsBins,∑Q∈qs,
      sampleSum q Q (cell vs vkey i) (cell bs bkey j) rs (wQ Q) (wq Q)) ≤
      ((M:ℝ)^2+4*Real.pi*(T+1))*(T.size*(vs.card:ℝ)*bs.card) := by
  let C : ℝ := (M:ℝ)^2+4*Real.pi*(T+1)
  let nv := fun i => ((cell vs vkey i).card:ℝ)
  let nb := fun j => ((cell bs bkey j).card:ℝ)
  have per (i : I) (j : J) :
      (lo:ℝ)*(∑Q∈qs,sampleSum q Q (cell vs vkey i) (cell bs bkey j) rs (wQ Q) (wq Q))
      ≤ C*(T.size*nv i*nb j) := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun Q hQ =>
      sample_le q Q (pr Q hQ) _ _ rs (wQ Q) (wq Q) (Qu Q) (unit Q hQ) (short Q hQ)))
      (Nat.cast_nonneg lo : (0:ℝ)≤lo)).trans
    exact originalEnergy q M lo mp qs _ _ pr band T
      (fun v hv b hb => size v (mem_filter.mp hv).1 b (mem_filter.mp hb).1)
      (fun v hv => pos v (mem_filter.mp hv).1)
      (fun b hb => denPrime b (mem_filter.mp hb).1)
      (fun Q hQ v hv => vc Q hQ v (mem_filter.mp hv).1)
      (fun Q hQ b hb => bc Q hQ b (mem_filter.mp hb).1)
  calc
    _ = ∑i∈vsBins,∑j∈bsBins,(lo:ℝ)*∑Q∈qs,
        sampleSum q Q (cell vs vkey i) (cell bs bkey j) rs (wQ Q) (wq Q) := by
          simp only [mul_sum]
    _ ≤ ∑i∈vsBins,∑j∈bsBins,C*(T.size*nv i*nb j) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => per i j))
    _ = C*(T.size*(vs.card:ℝ)*bs.card) := by
      rw [←sumCard vs vsBins vkey vBins,←sumCard bs bsBins bkey bBins]
      dsimp only [nv,nb]
      simp only [mul_sum,sum_mul]
      exact sum_comm

def bin (mesh numerator denominator : ℕ) := mesh*numerator/denominator

theorem inBin {mesh v d : ℕ} (mp : 0<mesh) (vd : v<d) : bin mesh v d∈range mesh := by
  apply mem_range.mpr
  apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt vd)).mpr
  exact Nat.mul_lt_mul_of_pos_left vd mp

end RationalGridEnergy
#print axioms RationalGridEnergy.sampled
#print axioms RationalGridEnergy.inBin
