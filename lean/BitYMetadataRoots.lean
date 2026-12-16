module

public import BitYMetadataSigned
public import BitXCodeNatAdvanced

@[expose] public section

/-! Cubic bounds in the input bit width for the tree logarithm
and square root programs. -/
namespace BitYMetadata
open BitXCode BitXHeap.Tree BitYCost
open BitYArithmetic hiding Within
set_option maxRecDepth 5000

def rootStep (w : ℕ) := (w+3)*(160*w+300) + 100*w+200
def rootFee (w : ℕ) := (w+1)*rootStep w

theorem log_loop (cap : T) (b n W : ℕ) (hn : n.size ≤ W) :
    Within logBody (Frame logBody cap b n) (num (Nat.log b n)) ((n.size+1)*rootStep W) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have fb := first (body:=logBody) (ρ:=cap) (m:=b) (n:=n)
    have fn := second (body:=logBody) (ρ:=cap) (m:=b) (n:=n)
    have hb := half fb
    have fee : rootStep W = (W+3)*(160*W+300) + 100*W+200 := rfl
    rw [Nat.succ_mul]
    by_cases low : b≤1
    · rw [show b/2=0 by omega,num_zero] at hb
      rw [Nat.log_of_left_le_one low,num_zero]
      exact (Within.no (exact_cost hb) .literal).mono (by omega)
    obtain ⟨_,ht,test⟩ := lt_counted fn fb
    by_cases lt : n<b
    · rw [decide_eq_true lt] at test
      rw [Nat.log_of_lt lt,num_zero]
      exact ((exact_cost hb).positive (by omega) (Within.yes (exact_cost test) .literal)).mono
        (by omega)
    rw [decide_eq_false lt] at test
    have less : (n/b).size+1 ≤ n.size := by
      rw [half_size (by omega : 0 < n)]
      exact Nat.succ_le_succ (Nat.size_le_size (Nat.div_le_div_left (by omega) (by omega)))
    have recursive := ih (n/b) (Nat.div_lt_self (by omega) (by omega)) (by omega)
    have ihCost := Nat.mul_le_mul_right (rootStep W) less
    have hd : divCost n b ≤ (W+3)*(160*W+300) := by
      unfold divCost
      gcongr <;> omega
    have size := Nat.size_le_size ((Nat.log_le_self b (n/b)).trans (Nat.div_le_self n b))
    obtain ⟨_,hr,er⟩ := Within.app Within.self
      ((exact_cost fb).mk (div_counted fn fb)) recursive
    rw [Nat.log_of_one_lt_of_le (by omega : 1<b) (by omega : b≤n)]
    exact ((exact_cost hb).positive (by omega)
      (Within.no (exact_cost test) (succ_counted er))).mono (by omega)

variable {b n p q : ℕ} {x y ρ : T}

theorem log_counted (a : Within x ρ (num b) p) (v : Within y ρ (num n) q) :
    Within (.app (.app logCode x) y) ρ (num (Nat.log b n)) (p+q+rootFee n.size+13) := by
  obtain ⟨_,ha,ea⟩ := a
  obtain ⟨_,hv,ev⟩ := v
  exact Within.mono (binary_counted (fun c => log_loop c b n n.size le_rfl) ea ev)
    (by unfold rootFee; omega)

theorem clog_eq {b n : ℕ} (hb : 1 < b) (hn : 1 < n) :
    Nat.clog b n = Nat.log b (n-1)+1 := by
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow hb).mpr
    exact (show n=(n-1)+1 by omega).le.trans (Nat.lt_pow_succ_log_self hb (n-1))
  · apply Nat.succ_le_of_lt
    apply (Nat.log_lt_iff_lt_pow hb (show n-1≠0 by omega)).mpr
    exact lt_of_lt_of_le (by omega : n-1<n) (Nat.le_pow_clog hb n)

theorem clog_loop (cap : T) (b n : ℕ) :
    Within clogBody (Frame clogBody cap b n) (num (Nat.clog b n))
      (rootFee n.size+30*n.size+60) := by
  have fb := first (body:=clogBody) (ρ:=cap) (m:=b) (n:=n)
  have fn := second (body:=clogBody) (ρ:=cap) (m:=b) (n:=n)
  have hb := half fb
  have hn := half fn
  by_cases low : b≤1
  · rw [show b/2=0 by omega,num_zero] at hb
    rw [Nat.clog_of_left_le_one low,num_zero]
    exact (Within.no (exact_cost hb) .literal).mono (by omega)
  by_cases small : n≤1
  · rw [show n/2=0 by omega,num_zero] at hn
    rw [Nat.clog_of_right_le_one small,num_zero]
    exact ((exact_cost hb).positive (by omega) (Within.no (exact_cost hn) .literal)).mono (by omega)
  have bound := Nat.size_le_size (show n-1 ≤ n by omega)
  obtain ⟨_,le,ev⟩ := log_counted (exact_cost fb) (pred_counted fn)
  have cmp : rootFee (n-1).size ≤ rootFee n.size := by
    unfold rootFee rootStep
    gcongr
  have size := Nat.size_le_size (Nat.log_le_self b (n-1))
  rw [clog_eq (by omega : 1 < b) (by omega : 1 < n)]
  exact ((exact_cost hb).positive (by omega)
    ((exact_cost hn).positive (by omega) (succ_counted ev))).mono (by omega)

theorem clog_counted (a : Within x ρ (num b) p) (v : Within y ρ (num n) q) :
    Within (.app (.app clogCode x) y) ρ (num (Nat.clog b n))
      (p+q+rootFee n.size+30*n.size+73) := by
  obtain ⟨_,ha,ea⟩ := a
  obtain ⟨_,hv,ev⟩ := v
  exact Within.mono (binary_counted (fun c => clog_loop c b n) ea ev) (by omega)


theorem sqrt_loop (cap : T) (n W : ℕ) (hn : n.size ≤ W) :
    Within sqrtBody (.pair (num n) (.pair sqrtBody cap)) (num n.sqrt)
      ((n.size+1)*rootStep W) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have fee : rootStep W = (W+3)*(160*W+300) + 100*W+200 := rfl
    rw [Nat.succ_mul]
    by_cases hz : n=0
    · subst n
      rw [Nat.sqrt_zero,num_zero]
      exact (Within.no Within.arg .literal).mono (by omega)
    have less : (n/2/2).size+1 ≤ n.size := by
      rw [half_size (by omega : 0 < n)]
      exact Nat.succ_le_succ (Nat.size_le_size (by omega))
    have recur := ih (n/2/2) (by omega) (by omega)
    have ihCost := Nat.mul_le_mul_right (rootStep W) less
    let a := (n/2/2).sqrt
    let ctx := T.pair (num a) (.pair sqrtStep (.pair (num n) (.pair sqrtBody cap)))
    have hi : Counted .arg ctx (num a) 2 := .fst .env
    have trial : Counted (.mk (.literal (.bit true)) .arg) ctx (num (2*a+1)) 4 := by
      rw [num_odd]
      exact .mk .literal hi
    have input : Counted (.fst .outer) ctx (num n) 4 := .fst (.snd (.snd .env))
    have aW : a.size ≤ W := (Nat.size_le_size (Nat.sqrt_le_self (n/2/2))).trans (by omega)
    have width : (2*a+1).size ≤ W+3 := by
      apply (size_add _ _).trans
      have bound := size_mul 2 a
      rw [Nat.size_one]
      have : Nat.size 2 = 2 := by decide
      omega
    have sq : (2*a+1).size * (64*(2*a+1).size + 60) ≤ (W+3)*(160*W+300) := by
      exact Nat.mul_le_mul width (by omega)
    obtain ⟨_,hm,em⟩ := mul_counted trial trial
    obtain ⟨_,ht,test⟩ := le_counted em input
    have lo : 2*a≤n.sqrt := by
      rw [Nat.le_sqrt,Nat.mul_mul_mul_comm]
      have lower : a*a≤n/2/2 := Nat.sqrt_le _
      omega
    have upper : n.sqrt<2*(a+1) := by
      rw [Nat.sqrt_lt,Nat.mul_mul_mul_comm]
      have high : n/2/2<(a+1)*(a+1) := Nat.lt_succ_sqrt _
      omega
    have start : Counted .arg (.pair (num n) (.pair sqrtBody cap)) (num n) 2 := .fst .env
    have r := Within.app Within.self (exact_cost (half (half start))) recur
    by_cases ok : (2*a+1)*(2*a+1)≤n
    · have := Nat.le_sqrt.mpr ok
      rw [decide_eq_true ok] at test
      rw [show n.sqrt=2*a+1 by omega]
      exact (Within.arg.positive (by omega) (Within.app .lam r
        (Within.yes (exact_cost test) (exact_cost trial)))).mono (by omega)
    · have := Nat.sqrt_lt.mpr (Nat.lt_of_not_ge ok)
      rw [decide_eq_false ok] at test
      rw [show n.sqrt=2*a by omega]
      exact (Within.arg.positive (by omega) (Within.app .lam r
        (Within.no (exact_cost test) (double_counted hi)))).mono (by omega)

theorem sqrt_counted (v : Within y ρ (num n) q) :
    Within (.app sqrtCode y) ρ (num n.sqrt) (q+rootFee n.size+2) :=
  (Within.app .lam v (sqrt_loop _ _ _ le_rfl)).mono (by unfold rootFee; omega)

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.sqrt_counted
