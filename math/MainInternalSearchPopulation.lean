module

public import MainMarkedGridException

@[expose] public section

/-! Astra 6.2. The actual recursive grid guard bounds the rational search population. -/
noncomputable section
namespace MainInternalSearchPopulation
open Real Finset Filter IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational
open FifthOwnRationalPopulation (mesh)
open scoped Classical BigOperators Topology
set_option maxRecDepth 11000
set_option maxHeartbeats 1800000

def slope (v : ℕ×ℕ) := (v.1:ℝ)/v.2

theorem bins {j : ℕ} (jp : 0<j) (S : Finset (ℕ×ℕ)) (m : ℝ) (mp : 0≤m)
    (sl : ∀v∈S,slope v<1)
    (near : ((FifthChildSlopeGrid.pairSet j S).card:ℝ)≤m^2) :
    (S.card:ℝ)≤(j:ℝ)*(m+1) := by
  let key (v : ℕ×ℕ) := ⌊(j:ℝ)*slope v⌋₊
  have jp' : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have pos (v : ℕ×ℕ) : 0≤(j:ℝ)*slope v :=
    mul_nonneg jp'.le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have cover (v) (hv : v∈S) : key v∈range j := by
    apply mem_range.mpr
    apply (Nat.floor_lt (pos v)).mpr
    simpa using mul_lt_mul_of_pos_left (sl _ hv) jp'
  have step (v w) (eq : key v=key w) : |slope w-slope v|<1/(j:ℝ) := by
    have a := Nat.floor_le (pos v)
    have b := Nat.floor_le (pos w)
    have c := Nat.lt_floor_add_one ((j:ℝ)*slope v)
    have d := Nat.lt_floor_add_one ((j:ℝ)*slope w)
    change (key v:ℝ)≤_ at a
    change (key w:ℝ)≤_ at b
    change _<(key v:ℝ)+1 at c
    change _<(key w:ℝ)+1 at d
    rw [eq] at a c
    apply (lt_div_iff₀ jp').mpr
    rw [←abs_of_pos jp',←abs_mul,abs_lt]
    constructor <;> nlinarith only [a,b,c,d]
  let F (i : ℕ) := S.filter (fun v=>key v=i)
  have each (i : ℕ) : ((F i).card:ℝ)≤m+1 := by
    have sub : (F i).offDiag ⊆ FifthChildSlopeGrid.pairSet j S := by
      intro x hx
      obtain ⟨v,w⟩ := x
      obtain ⟨hv,hw,ne⟩ := mem_offDiag.mp hx
      obtain ⟨a,b⟩ := mem_filter.mp hv
      obtain ⟨c,d⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a,c⟩,ne,step v w (b.trans d.symm)⟩
    have upper := (Nat.cast_le.mpr (card_le_card sub) : ((F i).offDiag.card:ℝ)≤_).trans near
    rw [offDiag_card] at upper
    by_cases hz : (F i).card=0
    · rw [hz,Nat.cast_zero];linarith only [mp]
    have one : 1≤(F i).card := Nat.one_le_iff_ne_zero.mpr hz
    have le := Nat.mul_le_mul_left (F i).card one
    rw [Nat.mul_one] at le
    rw [Nat.cast_sub le,Nat.cast_mul] at upper
    by_contra! gt
    have main := mul_pos (sub_pos.mpr gt) (show 0<((F i).card:ℝ)+m by linarith only [gt,mp])
    nlinarith only [main,upper,mp]
  have ident : (S.filter (fun v=>key v∈range j))=S := filter_true_of_mem cover
  have sum := sum_card_fiberwise_eq_card_filter S (range j) key
  rw [ident] at sum
  have bound := sum_le_sum (s:=range j) (fun i _=>each i)
  rw [sum_const,nsmul_eq_mul,card_range] at bound
  rw [←sum,Nat.cast_sum]
  exact bound

theorem actual {N e q Q r : ℕ} [NeZero q] (hQ : Q∈fieldPrimes (M N))
    (hr : r∈offsets (M N)) (s : ZMod q) (good : ¬MainMarkedGridException.bad N e q Q r s)
    (Jpos : 0<mesh N) (mp : 0≤childReference q (y N) (M N) (internalWidth N e)) :
    ((childBox q (y N) (M N) (internalWidth N e) Q r s).card:ℝ)≤
      (mesh N:ℝ)*(childReference q (y N) (M N) (internalWidth N e)+1) := by
  let m := childReference q (y N) (M N) (internalWidth N e)
  apply bins Jpos _ m mp
  · intro v hv
    have ht := (mem_filter.mp hv).2.1
    change Q*v.1<r*v.2 at ht
    have rq := offsetLt hQ hr
    have ab : v.1<v.2 := by
      by_contra! z
      exact (not_lt_of_ge ((Nat.mul_le_mul rq.le z).trans_eq rfl)) ht
    exact (div_lt_one (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt ab))).mpr (Nat.cast_lt.mpr ab)
  · have price : MainInternalRationalGrid.slopeClose N e q Q r s≤m^2/Real.sqrt (mesh N:ℝ) :=
      le_of_not_gt (fun z=>good (Or.inr z))
    have bound : 1≤Real.sqrt (mesh N:ℝ) := (Real.one_le_sqrt).mpr (by exact_mod_cast Jpos)
    exact price.trans (div_le_self (sq_nonneg _) bound)

end MainInternalSearchPopulation
#print axioms MainInternalSearchPopulation.actual
