module

public import PrintedDovetailRound

@[expose] public section

/-! Astra 6.2. Direct execution under a fixed deadline. A failed
attempt consumes one reset step. The price bound allows arbitrary
dependence of the time of an attempt on its returned value. -/
namespace FairRestartDeadline
open FairStoppedSuffix FairStoppedSuffix.Reader PrintedDovetailRound

inductive Epoch (α : Type*) where
  | finish (answer : Option α)
  | work (child : Epoch α)
  | flip (left right : Epoch α)

namespace Epoch
variable {α : Type*}
noncomputable def fail : Epoch α → ℝ
  | .finish x => miss x
  | .work e => e.fail
  | .flip l r => (l.fail+r.fail)/2

noncomputable def ticks : Epoch α → ℝ
  | .finish _ => 0
  | .work e => 1+e.ticks
  | .flip l r => 1+(l.ticks+r.ticks)/2

def resume (root : Epoch α) : ℕ→Epoch α→Reader (Option α)
  | 0,.finish x => .done x
  | 0,_ => .done none
  | _+1,.finish (some a) => .done (some a)
  | b+1,.finish none => resume root b root
  | b+1,.work e => resume root b e
  | b+1,.flip l r => .draw (resume root b l) (resume root b r)

noncomputable def price (root : Epoch α) := (root.ticks+root.fail)/(1-root.fail)
noncomputable def credit (root node : Epoch α) := node.ticks+node.fail*(1+price root)

theorem nonneg (e : Epoch α) : 0≤e.ticks ∧ 0≤e.fail := by
  induction e with
  | finish x => cases x <;> norm_num [ticks,fail,miss]
  | work _ ih => simp only [ticks,fail];constructor <;> linarith only [ih.1,ih.2]
  | flip _ _ ih jh => simp only [ticks,fail];constructor <;> linarith only [ih.1,ih.2,jh.1,jh.2]

theorem root_price (e : Epoch α) (ok : e.fail<1) : credit e e=price e := by
  unfold credit price
  field_simp [show 1-e.fail≠0 by linarith] <;> ring

theorem credit_nn (e n : Epoch α) (ok : e.fail<1) : 0≤credit e n := by
  have he:=nonneg e
  have hn:=nonneg n
  unfold credit price
  exact add_nonneg hn.1 (mul_nonneg hn.2 (add_nonneg zero_le_one (div_nonneg (add_nonneg he.1 he.2) (sub_nonneg.mpr ok.le))))

theorem markov (e : Epoch α) (ok : e.fail<1) (b : ℕ) (n : Epoch α) :
    (b:ℝ)*(resume e b n).mean miss≤credit e n := by
  induction b generalizing n with
  | zero => simpa only [Nat.cast_zero,zero_mul] using credit_nn e n ok
  | succ b ih =>
    cases n with
    | finish x =>
      cases x with
      | some a => simp [resume,mean,miss,credit,ticks,fail]
      | none =>
        have prev:=ih e
        rw [root_price e ok] at prev
        have bound:=(bounds (resume e b e)).2
        simp only [resume,credit,ticks,fail,miss,Option.isSome_none,Bool.false_eq_true,if_false,one_mul,zero_add,Nat.cast_succ]
        linarith only [prev,bound]
    | work t =>
      have prev:=ih t
      have bound:=(bounds (resume e b t)).2
      simp only [credit] at prev
      simp only [resume,credit,ticks,fail,Nat.cast_succ]
      linarith only [prev,bound]
    | flip l r =>
      have pl:=ih l
      have pr:=ih r
      have bl:=(bounds (resume e b l)).2
      have br:=(bounds (resume e b r)).2
      simp only [credit] at pl pr
      simp only [resume,mean,credit,ticks,fail,Nat.cast_succ]
      linarith only [pl,pr,bl,br]

theorem quarter (e : Epoch α) (ok : e.fail<1) {b : ℕ} (pos : 0<b) (space : 4*price e≤(b:ℝ)) :
    (resume e b e).mean miss≤1/4 := by
  have count:=markov e ok b e
  rw [root_price e ok] at count
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  have hp : (0:ℝ)<b := Nat.cast_pos.mpr pos
  exact le_of_mul_le_mul_left (a:=(b:ℝ)) (by nlinarith only [count,space]) hp

end Epoch
end FairRestartDeadline
set_option linter.hashCommand false in
#print axioms FairRestartDeadline.Epoch.quarter
