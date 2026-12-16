module

public import RationalGridEnergy
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The near-determinant strip for the rational grid, in units
of one grid cell. All probabilities use the same grid on every rational draw. -/
noncomputable section
namespace RootGridPairs
open Finset
open scoped BigOperators Classical

abbrev Cell := ℕ × ℕ
structure Position (J : ℕ) where
  b : ℝ
  z : ℝ
  bLow : (J:ℝ)/2 ≤ b
  bHigh : b ≤ J
  zLow : 0 ≤ z
  zHigh : z ≤ b/4

def inCell (p : Position J) (i : Cell) : Prop :=
  (i.1:ℝ)≤p.b ∧ p.b≤ i.1+1 ∧ (i.2:ℝ)≤p.z ∧ p.z≤ i.2+1

def near (J : ℕ) (i j : Cell) : Prop :=
  ∃p v : Position J, inCell p i ∧ inCell v j ∧ |p.b*v.z-v.b*p.z|≤J

def grid (J : ℕ) := range J ×ˢ range J

theorem symmetric (h : near J i j) : near J j i := by
  obtain ⟨p,v,pi,vj,b⟩ := h
  exact ⟨v,p,vj,pi,(abs_sub_comm (v.b*p.z) (p.b*v.z)) ▸ b⟩

theorem unitInterval {x y b : ℝ} (hx : b≤x) (hx' : x≤b+1)
    (hy : b≤y) (hy' : y≤b+1) : |x-y|≤1 := by
  apply abs_le.mpr
  constructor <;> linarith

theorem rowDistance {J : ℕ} (jp : 0<J) {i j : Cell} (p₀ : Position J) (anchor : inCell p₀ i)
    (hit : near J i j) : |(j.2:ℝ)-(p₀.z/p₀.b)*j.1|≤6 := by
  obtain ⟨p,v,pi,vj,det⟩ := hit
  let ξ := p₀.z/p₀.b
  have jpos : (0:ℝ)<J := Nat.cast_pos.mpr jp
  have b₀ : 0<p₀.b := by linarith [p₀.bLow]
  have bp : 0<p.b := by linarith [p.bLow]
  have bv : 0≤v.b := by linarith [v.bLow]
  have ξz : 0≤ξ := div_nonneg p₀.zLow b₀.le
  have ξq : ξ≤1/4 := (div_le_iff₀ b₀).mpr (by linarith [p₀.zHigh])
  have base : ξ*p₀.b=p₀.z := div_mul_cancel₀ _ b₀.ne'
  have db := unitInterval pi.1 pi.2.1 anchor.1 anchor.2.1
  have dz := unitInterval pi.2.2.1 pi.2.2.2 anchor.2.2.1 anchor.2.2.2
  have mb : |ξ*(p.b-p₀.b)|≤1/4 := by
    rw [abs_mul,abs_of_nonneg ξz]
    simpa only [mul_one] using mul_le_mul ξq db (abs_nonneg _) (by norm_num)
  have miss : |p.z-ξ*p.b|≤5/4 := by
    rw [show p.z-ξ*p.b=(p.z-p₀.z)-ξ*(p.b-p₀.b) by rw [mul_sub,base];ring]
    linarith only [abs_sub (p.z-p₀.z) (ξ*(p.b-p₀.b)),dz,mb]
  have vmiss : |v.b*(p.z-ξ*p.b)|≤(J:ℝ)*(5/4) := by
    rw [abs_mul,abs_of_nonneg bv]
    exact mul_le_mul v.bHigh miss (abs_nonneg _) jpos.le
  have combo := abs_add_le (p.b*v.z-v.b*p.z) (v.b*(p.z-ξ*p.b))
  rw [show p.b*v.z-v.b*p.z+v.b*(p.z-ξ*p.b)=p.b*(v.z-ξ*v.b) by ring,
    abs_mul,abs_of_pos bp] at combo
  have target : |v.z-ξ*v.b|≤9/2 := by
    apply le_of_mul_le_mul_left _ bp
    nlinarith only [det,vmiss,combo,p.bLow]
  have dzj := unitInterval (le_refl (j.2:ℝ)) (by linarith : (j.2:ℝ)≤j.2+1) vj.2.2.1 vj.2.2.2
  have dbj := unitInterval vj.1 vj.2.1 (le_refl (j.1:ℝ)) (by linarith : (j.1:ℝ)≤j.1+1)
  have m : |ξ*(v.b-j.1)|≤1/4 := by
    rw [abs_mul,abs_of_nonneg ξz]
    simpa only [mul_one] using mul_le_mul ξq dbj (abs_nonneg _) (by norm_num)
  change |(j.2:ℝ)-ξ*j.1|≤6
  rw [show (j.2:ℝ)-ξ*j.1=(j.2-v.z)+(v.z-ξ*v.b)+ξ*(v.b-j.1) by ring]
  linarith only [abs_add_le ((j.2-v.z)+(v.z-ξ*v.b)) (ξ*(v.b-j.1)),
    abs_add_le (j.2-v.z) (v.z-ξ*v.b),dzj,target,m]

theorem rows {S : Finset ℕ} {x : ℝ} (bound : ∀k∈S, |(k:ℝ)-x|≤6) : S.card≤13 := by
  rcases S.eq_empty_or_nonempty with empty|nonempty
  · simp [empty]
  let a := S.min' nonempty
  have amin := S.min'_mem nonempty
  have included : S ⊆ Icc a (a+12) := by
    intro k hk
    have low := (abs_le.mp (bound a amin)).1
    have high := (abs_le.mp (bound k hk)).2
    have diff : (k:ℝ)≤(a:ℝ)+12 := by linarith only [low,high]
    exact mem_Icc.mpr ⟨S.min'_le k hk,by exact_mod_cast diff⟩
  have n := card_le_card included
  rw [Nat.card_Icc] at n
  omega

theorem degree {J : ℕ} (jp : 0<J) (i : Cell) : ((grid J).filter (near J i)).card ≤ 13*J := by
  by_cases some : ∃p : Position J, inCell p i
  · obtain ⟨anchor,ha⟩ := some
    have col (j : ℕ) : ((range J).filter (fun k => near J i (j,k))).card≤13 := by
      apply rows (x := anchor.z / anchor.b * (j : ℝ))
      intro k hk
      have close : near J i (j,k) := (mem_filter.mp hk).2
      exact rowDistance (i := i) (j := (j,k)) jp anchor ha close
    have eq : ((grid J).filter (near J i)).card =
        ∑j∈range J,((range J).filter (fun k => near J i (j,k))).card := by
      simp only [grid,card_eq_sum_ones,sum_filter,sum_product]
    rw [eq]
    calc
      _ ≤ ∑ _j∈range J, 13 := sum_le_sum (fun j _ => col j)
      _ = 13*J := by simp [Nat.mul_comm]
  · have empty : (grid J).filter (near J i)=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro j mem
      obtain ⟨p,_,h,_,_⟩ := (mem_filter.mp mem).2
      exact some ⟨p,h⟩)
    simp [empty]

theorem graphBound {α : Type*} [DecidableEq α] (S : Finset α) (edge : α→α→Prop) (f : α→ℝ)
    (D : ℕ) (symm : ∀i j,edge i j → edge j i)
    (bound : ∀i∈S,(S.filter (edge i)).card≤D) :
    (∑i∈S,∑j∈S.filter (edge i),f i*f j)≤(D:ℝ)*∑i∈S,(f i)^2 := by
  let B := ∑i∈S,∑j∈S.filter (edge i),(f i)^2
  have swap : (∑i∈S,∑j∈S.filter (edge i),(f j)^2)=B := by
    dsimp only [B]
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [show edge j i ↔ edge i j from ⟨symm j i,symm i j⟩]
  have maxB : B≤(D:ℝ)*∑i∈S,(f i)^2 := by
    dsimp only [B]
    rw [mul_sum]
    apply sum_le_sum;intro i hi
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound i hi) (sq_nonneg _)
  have two : 2*(∑i∈S,∑j∈S.filter (edge i),f i*f j)≤B+B := by
    calc
      _ = ∑i∈S,∑j∈S.filter (edge i),2*(f i*f j) := by simp only [mul_sum]
      _ ≤ ∑i∈S,∑j∈S.filter (edge i),((f i)^2+(f j)^2) :=
        sum_le_sum (fun i _ => sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (f i-f j)]))
      _ = B+B := by simp only [sum_add_distrib,swap,B]
  linarith only [two,maxB]

theorem thinCells {J : ℕ} (jp : 0<J) (count : Cell→ℝ) :
    (∑i∈grid J,∑j∈(grid J).filter (near J i),count i*count j)≤
     ((13*J:ℕ):ℝ)*∑i∈grid J,(count i)^2 :=
  graphBound _ _ _ _ (fun _ _ => symmetric) (fun i _ => degree jp i)

end RootGridPairs
#print axioms RootGridPairs.degree
#print axioms RootGridPairs.thinCells
