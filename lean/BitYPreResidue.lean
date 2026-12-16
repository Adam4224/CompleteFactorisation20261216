module

public import BitYPrePrimitives
public import BitYArithmeticXgcd
public import BitYVisits
public import BitXCodeZModOps

@[expose] public section

/-! Count the positive-modulus branch of the exact primitives used by
the dense genus operations. Every output is the original residue. -/
namespace BitYPre

open BitXCode BitXHeap.Tree BitYCost
open BitYArithmetic (size_add size_mul divCost divCost_le xgcdCost coeffLimit intDivCost)

theorem within_value {p ρ x y : T} {c : ℕ} (run : Within p ρ x c) (reference : Eval p ρ y) :
    Within p ρ y c := by
  obtain ⟨i,le,work⟩ := run
  have eq := (BitYVisits.unique work (BitYVisits.reached reference)).1
  exact ⟨i,le,eq ▸ work⟩

theorem residue_pos {n : ℕ} (pos : 0<n) (a : ZMod n) : residue n a = num a.val := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem residue_width {n : ℕ} (pos : 0<n) (a : ZMod n) : a.val.size ≤ n.size := by
  letI : NeZero n := ⟨pos.ne'⟩
  exact Nat.size_le_size (ZMod.val_lt a).le

theorem sub_apply {p q ρ : T} {a b i j : ℕ} (x : Within p ρ (num a) i) (y : Within q ρ (num b) j) :
    Within (.app (.app subCode p) q) ρ (num (a-b)) (i+j+15*a.size+106*b.size+68) := by
  obtain ⟨s,hs,x⟩ := x
  obtain ⟨t,ht,y⟩ := y
  obtain ⟨c,hc,z⟩ := BitYArithmetic.sub_counted x y
  exact ⟨c,by omega,z⟩

theorem mul_apply {p q ρ : T} {a b i j : ℕ} (x : Within p ρ (num a) i) (y : Within q ρ (num b) j) :
    Within (.app (.app mulCode p) q) ρ (num (a*b)) (i+j+a.size*(64*b.size+60)+22) := by
  obtain ⟨s,hs,x⟩ := x
  obtain ⟨t,ht,y⟩ := y
  obtain ⟨c,hc,z⟩ := BitYArithmetic.mul_counted x y
  exact ⟨c,by omega,z⟩

def residueBasicCost (w : ℕ) : ℕ := 700*(w+1)^2

private theorem residue_caps (w : ℕ) :
    (2*w+1)*(159*w+192)+w*(64*w+60)+250*w+200 ≤ residueBasicCost w := by
  unfold residueBasicCost
  nlinarith

theorem mod_add_body {n : ℕ} {a b : ZMod n} {N A B ρ : T} {i j k : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) (hb : Within B ρ (residue n b) k) :
    Within (zmodAddBody N A B) ρ (residue n (a+b)) (i+i+j+k+residueBasicCost n.size) := by
  have answer : Eval (zmodAddBody N A B) ρ (residue n (a+b)) := zmodAdd_body (a:=a) (b:=b) hn.value ha.value hb.value
  rw [residue_pos pos] at ha hb
  have wa := residue_width pos a
  have wb := residue_width pos b
  have cap := residue_caps n.size
  have sum := size_add a.val b.val
  have w : (a.val+b.val).size ≤ 2*n.size+1 := by omega
  have m := divCost_le w (le_refl n.size)
  have run := Within.positive (a := .app (.app intAddCode A) B) hn pos (mod_apply (add_apply ha hb) hn)
  exact within_value (run.mono (by omega)) answer

theorem mod_mul_body {n : ℕ} {a b : ZMod n} {N A B ρ : T} {i j k : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) (hb : Within B ρ (residue n b) k) :
    Within (zmodMulBody N A B) ρ (residue n (a*b)) (i+i+j+k+residueBasicCost n.size) := by
  have answer : Eval (zmodMulBody N A B) ρ (residue n (a*b)) := zmodMul_body (a:=a) (b:=b) hn.value ha.value hb.value
  rw [residue_pos pos] at ha hb
  have wa := residue_width pos a
  have wb := residue_width pos b
  have cap := residue_caps n.size
  have prod := size_mul a.val b.val
  have w : (a.val*b.val).size ≤ 2*n.size+1 := by omega
  have m := divCost_le w (le_refl n.size)
  have p : a.val.size*(64*b.val.size+60) ≤ n.size*(64*n.size+60) := by gcongr
  have run := Within.positive (a := .app (.app intMulCode A) B) hn pos (mod_apply (mul_apply ha hb) hn)
  exact within_value (run.mono (by omega)) answer

theorem mod_sub_body {n : ℕ} {a b : ZMod n} {N A B ρ : T} {i j k : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) (hb : Within B ρ (residue n b) k) :
    Within (zmodSubBody N A B) ρ (residue n (a-b)) (i+i+i+j+k+residueBasicCost n.size) := by
  have answer : Eval (zmodSubBody N A B) ρ (residue n (a-b)) := zmodSub_body (a:=a) (b:=b) hn.value ha.value hb.value
  rw [residue_pos pos] at ha hb
  have wa := residue_width pos a
  have wb := residue_width pos b
  have cap := residue_caps n.size
  have diff := Nat.size_le_size (Nat.sub_le n b.val)
  have sum := size_add (n-b.val) a.val
  have w : (n-b.val+a.val).size ≤ 2*n.size+1 := by omega
  have m := divCost_le w (le_refl n.size)
  have run := Within.positive (a := .app (.app intSubCode A) B) hn pos (mod_apply (add_apply (sub_apply hn hb) ha) hn)
  exact within_value (run.mono (by omega)) answer

theorem mod_neg_body {n : ℕ} {a : ZMod n} {N A ρ : T} {i j : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) :
    Within (zmodNegBody N A) ρ (residue n (-a)) (i+i+i+j+residueBasicCost n.size) := by
  have answer : Eval (zmodNegBody N A) ρ (residue n (-a)) := zmodNeg_body (a:=a) hn.value ha.value
  rw [residue_pos pos] at ha
  have wa := residue_width pos a
  have cap := residue_caps n.size
  have diff := Nat.size_le_size (Nat.sub_le n a.val)
  have w : (n-a.val).size ≤ 2*n.size+1 := by omega
  have m := divCost_le w (le_refl n.size)
  have run := Within.positive (a := .app intNegCode A) hn pos (mod_apply (sub_apply hn ha) hn)
  exact within_value (run.mono (by omega)) answer

theorem mod_eq_body {n : ℕ} {a b : ZMod n} {N A B ρ : T} {i j k : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) (hb : Within B ρ (residue n b) k) :
    Within (zmodEqBody N A B) ρ (.bit (decide (a=b))) (i+j+k+residueBasicCost n.size) := by
  have answer : Eval (zmodEqBody N A B) ρ (.bit (decide (a=b))) := zmodEq_body (a:=a) (b:=b) hn.value ha.value hb.value
  rw [residue_pos pos] at ha hb
  have cap := residue_caps n.size
  have size : min a.val.size b.val.size ≤ n.size := (min_le_left _ _).trans (residue_width pos a)
  have run := Within.positive (a := .app (.app intEqCode A) B) hn pos (eq_apply ha hb)
  exact within_value (run.mono (by omega)) answer

def residueInvCost (w : ℕ) : ℕ := xgcdCost w+intDivCost (coeffLimit w) w+8

theorem mod_inv_body {n : ℕ} {a : ZMod n} {N A ρ : T} {i j : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) :
    Within (zmodInvBody N A) ρ (residue n a⁻¹) (i+i+i+i+j+residueInvCost n.size) := by
  have answer : Eval (zmodInvBody N A) ρ (residue n a⁻¹) := zmodInv_body (a:=a) hn.value ha.value
  rw [residue_pos pos] at ha
  obtain ⟨p,hp,modulus⟩ := hn
  obtain ⟨q,hq,arg⟩ := ha
  have small := residue_width pos a
  obtain ⟨r,hr,gcd⟩ := BitYArithmetic.xgcd_counted arg modulus small (le_refl n.size)
  have width := (BitYArithmetic.xgcd_body ρ a.val n n.size small (le_refl n.size)).2.1
  let rep : T := .mk (.literal (.bit false)) N
  have coeff : Counted (.fst (.app (.app xgcdCode A) N)) ρ (integer (Nat.gcdA a.val n)) (r+1) := .fst gcd
  have wrapped : Counted rep ρ (integer (n:ℤ)) (p+2) := by
    have h := Counted.mk (Counted.literal (v := .bit false)) modulus
    simpa [rep,integer,show 1+p+1=p+2 by omega] using h
  obtain ⟨s,hs,reduced⟩ := BitYArithmetic.intMod_counted coeff wrapped
  have cost : intDivCost (Nat.gcdA a.val n).natAbs.size (n:ℤ).natAbs.size ≤ intDivCost (coeffLimit n.size) n.size := by
    rw [Int.natAbs_natCast]
    unfold intDivCost
    gcongr
  have step := Within.positive (a := .app signCode A) (exact_cost modulus) pos
    (Within.positive (a := .fst (.app (.app xgcdCode A) N)) (exact_cost modulus) pos (Within.snd (exact_cost reduced)))
  exact within_value (step.mono (by unfold residueInvCost; omega)) answer

theorem curried_residue {N A B ρ x y z v : T} {i j k c : ℕ} {P : T → T → T → T}
    (n : Within N ρ x i) (a : Within A ρ y j) (b : Within B ρ z k)
    (h : ∀ env, Within (P (.fst (.snd (.snd .outer))) (.fst .outer) .arg)
      (.pair z (.pair (P (.fst (.snd (.snd .outer))) (.fst .outer) .arg)
        (.pair y (.pair (.lam (P (.fst (.snd (.snd .outer))) (.fst .outer) .arg))
          (.pair x (.pair (.lam (.lam (P (.fst (.snd (.snd .outer))) (.fst .outer) .arg))) env)))))) v c) :
    Within (.app (.app (.app (ternaryZ P) N) A) B) ρ v (i+j+k+c+6) := by
  exact (Within.app (Within.app (Within.app Within.lam n Within.lam) a Within.lam) b (h ρ)).mono (by omega)

theorem mod_add_counted {n : ℕ} {a b : ZMod n} {N A B ρ : T} {i j k : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) (hb : Within B ρ (residue n b) k) :
    Within (.app (.app (.app zmodAddCode N) A) B) ρ (residue n (a+b)) (i+j+k+residueBasicCost n.size+24) := by
  exact (curried_residue (P := zmodAddBody) hn ha hb (fun _ => mod_add_body pos
    Within.outer.right.right.left Within.outer.left Within.arg)).mono (by omega)

theorem mod_mul_counted {n : ℕ} {a b : ZMod n} {N A B ρ : T} {i j k : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) (hb : Within B ρ (residue n b) k) :
    Within (.app (.app (.app zmodMulCode N) A) B) ρ (residue n (a*b)) (i+j+k+residueBasicCost n.size+24) := by
  exact (curried_residue (P := zmodMulBody) hn ha hb (fun _ => mod_mul_body pos
    Within.outer.right.right.left Within.outer.left Within.arg)).mono (by omega)

theorem mod_sub_counted {n : ℕ} {a b : ZMod n} {N A B ρ : T} {i j k : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) (hb : Within B ρ (residue n b) k) :
    Within (.app (.app (.app zmodSubCode N) A) B) ρ (residue n (a-b)) (i+j+k+residueBasicCost n.size+30) := by
  exact (curried_residue (P := zmodSubBody) hn ha hb (fun _ => mod_sub_body pos
    Within.outer.right.right.left Within.outer.left Within.arg)).mono (by omega)

theorem mod_neg_counted {n : ℕ} {a : ZMod n} {N A ρ : T} {i j : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) :
    Within (.app (.app zmodNegCode N) A) ρ (residue n (-a)) (i+j+residueBasicCost n.size+19) := by
  exact (Within.app (Within.app Within.lam hn Within.lam) ha
    (mod_neg_body pos Within.outer.left Within.arg)).mono (by omega)

theorem mod_inv_counted {n : ℕ} {a : ZMod n} {N A ρ : T} {i j : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) :
    Within (.app (.app zmodInvCode N) A) ρ (residue n a⁻¹) (i+j+residueInvCost n.size+23) := by
  exact (Within.app (Within.app Within.lam hn Within.lam) ha
    (mod_inv_body pos Within.outer.left Within.arg)).mono (by omega)

theorem mod_eq_counted {n : ℕ} {a b : ZMod n} {N A B ρ : T} {i j k : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j) (hb : Within B ρ (residue n b) k) :
    Within (.app (.app (.app zmodEqCode N) A) B) ρ (.bit (decide (a=b))) (i+j+k+residueBasicCost n.size+18) := by
  exact (curried_residue (P := zmodEqBody) hn ha hb (fun _ => mod_eq_body pos
    Within.outer.right.right.left Within.outer.left Within.arg)).mono (by omega)

end BitYPre
