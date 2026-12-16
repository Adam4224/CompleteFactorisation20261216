module

public import PhysicalFiniteSampler
public import GaussianErrorPrices
public import GaussianContent

@[expose] public section

/-! Astra 6.2. The exact probability of a finite set of residue
vectors under the normalized physical coefficient law. -/
noncomputable section
namespace ResidueVectorMass
open Real Finset RootLikelihood CoefficientLaw GaussianFibres BoundedGaussian
open scoped BigOperators Classical

def residues (m : ℕ) {d : ℕ} (c : Fin d→ℤ) (i : Fin d) : ZMod m := c i
def weight {d m : ℕ} (s : ℝ) (v : Fin d→ZMod m) (c : Fin d→ℤ) :=
  if residues m c=v then raw s c else 0

theorem summable {s : ℝ} (sp : 1≤s) {m d : ℕ} (v : Fin d→ZMod m) : Summable (weight s v) := by
  apply Summable.of_nonneg_of_le _ _ (CoefficientLaw.summable sp)
  · intro c;unfold weight;split <;> first | exact (exp_pos _).le | exact le_rfl
  · intro c;unfold weight;split <;> first | exact le_rfl | exact (exp_pos _).le

theorem atom {s : ℝ} (sp : 1≤s) {m : ℕ} (d : ℕ) (v : Fin d→ZMod m) :
    ∑'c,weight s v c=∏j,part s (v j) := by
  induction d with
  | zero =>
    let c₀ : Fin 0→ℤ := fun j => j.elim0
    rw [tsum_eq_single c₀ (fun c ne => (ne (funext (fun j => j.elim0))).elim)]
    have eq : residues m c₀=v := funext (fun j => j.elim0)
    simp [weight,eq,factor]
  | succ d ih =>
    let E := (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).symm
    let v' := fun i : Fin d => v i.succ
    let a := fun z : ℤ => if (z:ZMod m)=v 0 then gaussian s z else 0
    let F := fun p : ℤ×(Fin d→ℤ) => a p.1*weight s v' p.2
    have agree (c : Fin (d+1)→ℤ) : residues m c=v ↔ (c 0:ZMod m)=v 0 ∧ residues m (fun i => c i.succ)=v' := by
      constructor
      · intro h;exact ⟨congrFun h 0,funext (fun j => congrFun h j.succ)⟩
      · rintro ⟨z,rest⟩;funext i;exact Fin.cases z (fun j => congrFun rest j) i
    have split (c : Fin (d+1)→ℤ) : weight s v c=F (E c) := by
      have eq : E c=(c 0,fun i => c i.succ) := rfl
      rw [eq];dsimp only [F,a,weight]
      rw [if_congr (agree c) rfl rfl]
      by_cases h : (c 0:ZMod m)=v 0 <;> by_cases k : residues m (fun i => c i.succ)=v' <;> simp [h,k,factor,Fin.prod_univ_succ]
    have sf : Summable F := E.summable_iff.mp ((summable sp v).congr split)
    rw [tsum_congr split,E.tsum_eq F,sf.tsum_prod,Fin.prod_univ_succ]
    change (∑'z : ℤ,∑'c : Fin d→ℤ,a z*weight s v' c)=_
    simp only [tsum_mul_left,ih,tsum_mul_right]
    congr 1
    let Z := {z : ℤ | (z:ZMod m)=v 0}
    calc
      (∑'z : ℤ,a z) = ∑'z : ℤ,Z.indicator (fun y : ℤ => gaussian s y) z := by
        apply tsum_congr;intro z;by_cases hit : (z:ZMod m)=v 0 <;> simp [a,Z,Set.indicator,hit]
      _ = part s (v 0) := (_root_.tsum_subtype Z (fun z : ℤ => gaussian s z)).symm

theorem selected {s : ℝ} (sp : 1≤s) {m d : ℕ} (S : Finset (Fin d→ZMod m)) :
    (∑'c : Fin d→ℤ,raw s c*(S:Set (Fin d→ZMod m)).indicator (fun _ => (1:ℝ)) (residues m c))/(total s)^d=
      ∑v∈S,∏j,probability s (v j) := by
  have each (c : Fin d→ℤ) : raw s c*(S:Set (Fin d→ZMod m)).indicator (fun _ => (1:ℝ)) (residues m c)=
      ∑v∈S,weight s v c := by
    by_cases h : residues m c∈S
    · simp [weight,Set.indicator,h]
    · simp [weight,Set.indicator,h]
  have split (T : Finset (Fin d→ZMod m)) :
      ∑'c, ∑v∈T,weight s v c=∑v∈T,∑'c,weight s v c := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T fresh ih =>
      simp only [sum_insert fresh]
      rw [(summable sp v).tsum_add (summable_sum (s:=T) (fun t _ => summable sp t)),ih]
  rw [tsum_congr each,split,sum_div]
  apply sum_congr rfl
  intro v _
  rw [atom sp]
  simp [probability,prod_div_distrib]

theorem probability {s : ℝ} (sp : 1≤s) {m d : ℕ} (mp : 0<m) (S : Finset (Fin d→ZMod m)) (I : ℕ)
    (count : S.card*I=m^d) (flat : 2≤s/(m:ℝ))
    (width : log (1024*((d:ℝ)+1))≤Real.pi*(s/m)^2) :
    let P := (∑'c : Fin d→ℤ,raw s c*(S:Set (Fin d→ZMod m)).indicator (fun _ => (1:ℝ)) (residues m c))/(total s)^d
    1/(2*(I:ℝ))≤P ∧ P≤2/(I:ℝ) := by
  intro P
  have ss : 0<s/(m:ℝ) := by linarith only [flat]
  let e := thetaError (s/m)
  have e0 := thetaErrorNonneg ss
  have eh := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) flat).trans GaussianContent.flatTwo
  have e1 : e<1 := lt_of_le_of_lt eh (by norm_num)
  have lo : 0<1-e := sub_pos.mpr e1
  have up : 0<1+e := by linarith only [e0]
  have price := GaussianErrorPrices.tilted d (s/m) 0 ss le_rfl (by simpa using width)
  rw [neg_zero,exp_zero] at price
  have bound : ((1+e)/(1-e))^d≤2 := by rw [div_pow];linarith only [price]
  have denp := pow_pos (div_pos up lo) d
  have recip : 1/2≤((1-e)/(1+e))^d := by
    have invs := one_div_le_one_div_of_le denp bound
    simpa only [one_div,←inv_pow,inv_div] using invs
  have b := systemProbability mp s (zero_lt_one.trans_le sp) e1 S I count
  have actual := selected sp S
  change P=_ at actual
  rw [←actual] at b
  have ip : 0<I := by
    by_contra h
    have q : I=0 := by omega
    rw [q,mul_zero] at count;exact (pow_pos mp d).ne' count.symm
  have ir : (0:ℝ)<I := Nat.cast_pos.mpr ip
  constructor
  · apply (div_le_iff₀ (by linarith only [ir] : 0<2*(I:ℝ))).mpr
    nlinarith only [recip.trans b.1]
  · apply (le_div_iff₀ ir).mpr;linarith only [b.2.trans bound]

end ResidueVectorMass
#print axioms ResidueVectorMass.selected
#print axioms ResidueVectorMass.probability
