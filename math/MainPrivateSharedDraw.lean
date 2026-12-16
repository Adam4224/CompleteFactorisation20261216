module

public import MainPrivateSharedClass
public import MainPrivateScreenPrice

@[expose] public section

noncomputable section
namespace MainPrivateSharedDraw
open Finset KalaiClassLaw MainPrivateSharedClass
open scoped Classical BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def formMass {N K : ℕ} (hK : cap N≤2^K) (S : Finset (Reduced N)) :=
  ∑' t : ℕ, ∑ z ∈ S,(1-KalaiPhysicalFilter.physicalAcceptMass hK)^t*
    KalaiPhysicalFilter.physicalPairMass hK z

theorem exactMass {N K : ℕ} (pos : 0<N) (hK : cap N≤2^K) (S : Finset (Reduced N)) :
    formMass hK S = (S.card:ℝ)/Fintype.card (Reduced N) := by
  have h:=hasSum_sum (s:=S) (fun z _ => KalaiPhysicalFilter.completed_physical_pair pos hK z)
  simpa only [formMass,sum_const,nsmul_eq_mul,mul_one_div] using h.tsum_eq

variable {N K : ℕ} [IsDomain (Zsqrtd (disc N))]
abbrev G (N : ℕ) [IsDomain (Zsqrtd (disc N))] := ClassGroup (Zsqrtd (disc N))
def classMap (pos : 0<N) : Reduced N ≃ G N := KalaiClassSurjectivity.reduced_classes
  (neg_neg_of_pos (mul_pos (by norm_num) (Int.natCast_pos.mpr pos)))
def finiteClasses (pos : 0<N) : Fintype (G N) := Fintype.ofEquiv _ (classMap pos)

variable [Fintype (G N)]
def accepted (pos : 0<N) (S : Finset (Reduced N)) := S.map (classMap pos).toEmbedding
def good (pos : 0<N) (S : Finset (Reduced N)) :=
  (sufficient (accepted pos S)).map (classMap pos).symm.toEmbedding
def rows (pos : 0<N) (S : Finset (Reduced N)) (I : Reduced N) :=
  (hits (accepted pos S) ((classMap pos) I)).map (classMap pos).symm.toEmbedding

theorem rowTest (pos : 0<N) (S : Finset (Reduced N)) (I T : Reduced N) :
    T∈rows pos S I ↔ (classMap pos).symm ((classMap pos) I*((classMap pos) T)^2)∈S := by
  simp only [rows,accepted,hits,mem_map_equiv,Equiv.symm_symm,mem_filter,mem_univ,true_and]

theorem joint (pos : 0<N) (hK : cap N≤2^K) (S : Finset (Reduced N)) :
    1/((torsion (G N)).card:ℝ) ≤ formMass hK (good pos S) ∧
    ∀ I∈good pos S, formMass hK S ≤ formMass hK (rows pos S I) := by
  have sizes := Fintype.card_congr (classMap pos)
  have positive : (0:ℝ)<Fintype.card (Reduced N) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr (nonempty_reduced pos))
  have tn : (1 : G N) ∈ torsion (G N) := mem_filter.mpr ⟨mem_univ _,one_pow _⟩
  have tp : (0:ℝ)<(torsion (G N)).card := Nat.cast_pos.mpr (card_pos.mpr ⟨1,tn⟩)
  constructor
  · rw [exactMass pos hK,good,card_map,div_le_div_iff₀ tp positive,one_mul]
    exact_mod_cast sizes.le.trans (shared (accepted pos S))
  · intro I hi
    have data : (classMap pos) I∈sufficient (accepted pos S) := by
      simpa only [good,mem_map_equiv,Equiv.symm_symm] using hi
    have b := (mem_filter.mp data).2
    rw [exactMass pos hK,exactMass pos hK,rows,card_map]
    apply div_le_div_of_nonneg_right _ positive.le
    exact_mod_cast (show S.card≤(hits (accepted pos S) ((classMap pos) I)).card by
      simpa only [accepted,card_map] using b)

end MainPrivateSharedDraw
#print axioms MainPrivateSharedDraw.rowTest
#print axioms MainPrivateSharedDraw.joint
