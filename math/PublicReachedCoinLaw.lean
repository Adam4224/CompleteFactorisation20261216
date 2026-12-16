module

public import MainPrivateThreeWayAverage
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. Fresh public continuation coins restricted to the actual
finite range of the stopped recorder. The range is a proof device. -/
noncomputable section
namespace PublicReachedCoinLaw
open Finset PrivateVirtualUniform
open scoped Classical BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

variable {A L : Type*} [Fintype A] (record : A→L)
def logs : Finset L := univ.image record

theorem reached (a : A) : record a∈logs record := mem_image.mpr ⟨a,mem_univ _,rfl⟩

variable (Tape : L→Type*) [∀ l,Fintype (Tape l)] [∀ l,Nonempty (Tape l)]
abbrev Book := (i : ↥(logs record))→Tape i.val

variable {Out : L→Type*} (code : (l : L)→Tape l→Out l) (stop : ∀ l,Out l)
def execute (coins : Book record Tape) (l : L) : Out l :=
  if h : l∈logs record then code l (coins ⟨l,h⟩) else stop l

theorem coordinate (a : A) (event : Out (record a)→Prop) :
    prob (fun b : Book record Tape => event (execute record Tape code stop b (record a)))=
    prob (fun z : Tape (record a) => event (code (record a) z)) := by
  simp only [execute,dif_pos (reached record a)]
  have line := prob_pi_at (A:=fun i : ↥(logs record)=>Tape i.val) ⟨record a,reached record a⟩ (fun z=>event (code (record a) z))
  exact (congrArg (fun F : Fintype (Book record Tape) => @prob _ F
    (fun b => event (code (record a) (b ⟨record a,reached record a⟩)))) (Subsingleton.elim _ _)).trans line

def weight {S : Type*} [Fintype S] (_ : S) : ℝ := 1/(Fintype.card S:ℝ)

theorem weight_nonneg {S : Type*} [Fintype S] (s : S) : 0≤weight s := by
  unfold weight
  positivity

theorem weight_sum {S : Type*} [Fintype S] [Nonempty S] : (∑ s : S,weight s)=1 := by
  have pos : (Fintype.card S:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [weight,sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self pos]

theorem event_weight {S : Type*} [Fintype S] (p : S→Prop) :
    (∑ s, if p s then weight s else 0)=prob p := by
  unfold prob
  rw [sum_div]
  apply sum_congr rfl
  intro s _
  by_cases h : p s <;> simp [h,indicator,weight]

theorem actual_weight (a : A) (event : Out (record a)→Prop) :
    (∑ b : Book record Tape, if event (execute record Tape code stop b (record a)) then weight b else 0)=
    prob (fun z : Tape (record a)=>event (code (record a) z)) := by
  rw [event_weight,coordinate]
end PublicReachedCoinLaw
