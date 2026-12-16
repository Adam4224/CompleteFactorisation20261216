module

public import BitYPrivatePack
public import BitYPrivateExtractPrice

@[expose] public section

/-! Reuse the extracted base pair when merging the fast residual tree.
Packing preserves the certified factors and each stored cofactor index. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallPart (Tree Factors value extract extractSound verified)
open FastEllipticMergedReport (mergeTree)
open BitYArithmetic (powCost powStepCost)
open FastEllipticMergedReport (join pack positive)

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

private theorem value_positive {y : ℕ} {f : Factors} (ok : verified y f) : 0<value f := by
  induction f with
  | nil => decide
  | cons p tail ih =>
    have hp := (ok p (List.mem_cons_self ..)).1.1
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)))

def packUnit (w : ℕ) : ℕ := w*powStepCost (w+1)+w*(64*w+60)+15*w+700

theorem pack_price_le {y w : ℕ} {xs : Factors} (ok : verified y xs) (size : (value xs).size≤w)
    (exponents : ∀ p∈xs, p.2.size≤w) : packPrice xs≤(xs.length+1)*packUnit w := by
  induction xs with
  | nil => simp only [packPrice,List.length_nil,Nat.zero_add,Nat.one_mul,packUnit]; omega
  | cons p tail ih =>
    have prime := (ok p (List.mem_cons_self ..)).1.1
    have pPos : 0<p.1^p.2 := Nat.pow_pos (by omega)
    have okTail : verified y tail := fun z hz => ok z (List.mem_cons_of_mem _ hz)
    have tailPos := value_positive okTail
    have sizeX : (p.1^p.2).size≤w := (Nat.size_le_size (Nat.le_mul_of_pos_right _ tailPos)).trans size
    have sizeT : (value tail).size≤w := (Nat.size_le_size (Nat.le_mul_of_pos_left _ pPos)).trans size
    have exp := exponents p (List.mem_cons_self ..)
    have next := ih okTail sizeT (fun z hz => exponents z (List.mem_cons_of_mem _ hz))
    have maxFit : max 1 (p.1^p.2).size≤w+1 := max_le (by omega) (by omega)
    have powFit : powCost p.1 p.2≤w*powStepCost (w+1)+18 := by
      unfold powCost powStepCost
      exact Nat.add_le_add_right (Nat.mul_le_mul exp (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul maxFit (Nat.add_le_add_right (Nat.mul_le_mul_left 64 maxFit) 60))) 77)) 18
    have mult := Nat.mul_le_mul sizeX (Nat.add_le_add_right (Nat.mul_le_mul_left 64 sizeT) 60)
    have unit : powCost p.1 p.2+15*p.2.size+(p.1^p.2).size*(64*(value tail).size+60)+620≤packUnit w := by
      unfold packUnit
      omega
    rw [packPrice,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def mergeBody : T :=
  let data := T.fst .arg
  let fast := T.snd .arg
  let packed := T.app (.mk (.literal packBody) (.literal .nil)) (.fst data)
  let closure := T.mk (.literal joinIndexed) (.mk (.snd data) fast)
  .app closure packed

theorem merge_counted {a base : ℕ} (prior : Tree a) (fast : Tree (extract base prior).2) (ρ : T) :
    Within mergeBody (.pair (.pair (reportPair base prior) (smallTree fast)) ρ)
      (smallTree (mergeTree base prior fast)) ((a.size+1)*packUnit a.size+455) := by
  let env := T.pair (.pair (reportPair base prior) (smallTree fast)) ρ
  have arg : Within .arg env (.pair (reportPair base prior) (smallTree fast)) 2 := Within.arg
  have data : Within (.fst .arg) env (reportPair base prior) 3 := arg.left
  have fs := data.left
  have rn := data.right
  have tail := arg.right
  have guards := extractSound base prior
  let packTree := pack base (extract base prior).1 guards.1
  have boxed := pack_counted base (extract base prior).1 guards.1 .nil
  have packed := Within.app (Within.mk (Within.literal (y := packBody)) (Within.literal (y := .nil))) fs boxed
  have out := Within.app (Within.mk (Within.literal (y := joinIndexed)) (Within.mk rn tail)) packed
    (join_indexed_counted packTree fast)
  unfold mergeTree
  rw [smallTree_cast]
  have w := extract_size base prior
  have pv : value (extract base prior).1≤a := Nat.le_of_dvd (positive prior) ⟨_,guards.2.symm⟩
  have cap := (pack_price_le guards.1 (Nat.size_le_size pv) w.2.2).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right w.1 1))
  exact out.mono (by omega)

end BitYPrivate
