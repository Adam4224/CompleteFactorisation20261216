module

public import BitYReconstructArith

@[expose] public section

/-! Debit computation uses only the widths of the coefficients. The
auxiliary multiplication price is quadratic in the bit length of the
debit, so it also covers wide coefficients charged asymmetrically. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitPublicOrderClock (width addTicks mulTicks)
open BitPublicLiftClock (divideTicks)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

variable {a b A B i j k : ℕ} {x y m ρ : T}

theorem plus_small (u : Within x ρ (num a) i) (v : Within y ρ (num b) j)
    (ha : a.size≤B) (hb : b.size≤B) :
    Within (plus x y) ρ (num (a+b)) (i+j+80*B+24) := by
  exact (add_apply u v).mono (by omega)

theorem times_small (u : Within x ρ (num a) i) (v : Within y ρ (num b) j)
    (ha : a.size≤B) (hb : b.size≤B) :
    Within (times x y) ρ (num (a*b)) (i+j+B*(64*B+60)+22) := by
  have h : a.size*(64*b.size+60)≤B*(64*B+60) := by gcongr
  exact (mul_apply u v).mono (by omega)

theorem suc_small (u : Within x ρ (num a) i) (wa : a.size≤B) :
    Within (suc x) ρ (num (a+1)) (i+15*B+6) :=
  (succ_apply u).mono (by omega)

private theorem basic_ge (A : ℕ) : 16≤16*(A+1) :=
  Nat.le_mul_of_pos_right 16 (by omega)

private theorem input_le (A : ℕ) : A+1≤16*(A+1) :=
  Nat.le_mul_of_pos_left _ (by decide)

theorem add_debit {a b : ℤ} (hm : Within m ρ (num A) i)
    (hx : Within x ρ (integer a) j) (hy : Within y ρ (integer b) k)
    (B0 : (addTicks A a b).size≤B) :
    Within (addDebit m x y) ρ (num (addTicks A a b))
      (i+j+k+68*(width a+width b)+feeBook B) := by
  let t := 16*(A+1)
  let s := width a+width b+1
  have s0 : 0<s := by unfold s; omega
  have t0 : 0<t := by unfold t; positivity
  have tt : t≤addTicks A a b := Nat.le_mul_of_pos_right t s0
  have ss : s≤addTicks A a b := Nat.le_mul_of_pos_left s t0
  have w {n : ℕ} (h : n≤addTicks A a b) : n.size≤B := (Nat.size_le_size h).trans B0
  have wa : width a≤s := by unfold s; omega
  have wb : width b≤s := by unfold s; omega
  have wc : width a+width b≤s := by unfold s; omega
  have a' : A≤A+1 := by omega
  have left := times_small (Within.literal (y:=num 16))
    (suc_small hm (w (a'.trans ((input_le A).trans tt))))
    (w ((basic_ge A).trans tt)) (w ((input_le A).trans tt))
  have right := suc_small
    (plus_small (width_int hx) (width_int hy) (w (wa.trans ss)) (w (wb.trans ss)))
    (w (wc.trans ss))
  have res := times_small left right (w tt) (w ss)
  exact res.mono (by unfold feeBook; nlinarith)

theorem mul_debit {a b : ℤ} (hm : Within m ρ (num A) i)
    (hx : Within x ρ (integer a) j) (hy : Within y ρ (integer b) k)
    (B0 : (mulTicks A a b).size≤B) :
    Within (mulDebit m x y) ρ (num (mulTicks A a b))
      (i+j+k+68*(width a+width b)+feeBook B) := by
  let t := 16*(A+1)
  let u := width a+1
  let v := width b+1
  have u0 : 0<u := by unfold u; omega
  have v0 : 0<v := by unfold v; omega
  have t0 : 0<t := by unfold t; positivity
  have tu : t*u≤mulTicks A a b := Nat.le_mul_of_pos_right (t*u) v0
  have tt : t≤mulTicks A a b := (Nat.le_mul_of_pos_right t u0).trans tu
  have uu : u≤mulTicks A a b := (Nat.le_mul_of_pos_left u t0).trans tu
  have vv : v≤mulTicks A a b := Nat.le_mul_of_pos_left v (Nat.mul_pos t0 u0)
  have w {n : ℕ} (h : n≤mulTicks A a b) : n.size≤B := (Nat.size_le_size h).trans B0
  have a' : A≤A+1 := by omega
  have left := times_small (Within.literal (y:=num 16))
    (suc_small hm (w (a'.trans ((input_le A).trans tt))))
    (w ((basic_ge A).trans tt)) (w ((input_le A).trans tt))
  have u' := suc_small (width_int hx) (w ((Nat.le_succ _).trans uu))
  have v' := suc_small (width_int hy) (w ((Nat.le_succ _).trans vv))
  have res := times_small (times_small left u' (w tt) (w uu)) v' (w tu) (w vv)
  exact res.mono (by unfold feeBook; nlinarith)

theorem div_debit {a b : ℤ} (hm : Within m ρ (num A) i)
    (hx : Within x ρ (integer a) j) (hy : Within y ρ (integer b) k)
    (B0 : (divideTicks A a b).size≤B) :
    Within (divDebit m x y) ρ (num (divideTicks A a b))
      (i+j+j+k+k+136*(width a+width b)+feeBook B) := by
  let t := 16*(A+1)
  let s := width a+width b+1
  have s0 : 0<s := by unfold s; omega
  have t0 : 0<t := by unfold t; positivity
  have tt : t≤divideTicks A a b := Nat.le_mul_of_pos_right t (pow_pos s0 _)
  have sq : s*s≤divideTicks A a b := by
    change _≤t*s^2
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ t0
  have ss := (Nat.le_mul_of_pos_right s s0).trans sq
  have w {n : ℕ} (h : n≤divideTicks A a b) : n.size≤B := (Nat.size_le_size h).trans B0
  have wa : width a≤s := by unfold s; omega
  have wb : width b≤s := by unfold s; omega
  have wc : width a+width b≤s := by unfold s; omega
  have a' : A≤A+1 := by omega
  have left := times_small (Within.literal (y:=num 16))
    (suc_small hm (w (a'.trans ((input_le A).trans tt))))
    (w ((basic_ge A).trans tt)) (w ((input_le A).trans tt))
  have right := suc_small
    (plus_small (width_int hx) (width_int hy) (w (wa.trans ss)) (w (wb.trans ss)))
    (w (wc.trans ss))
  have res := times_small left (times_small right right (w ss) (w ss)) (w tt) (w sq)
  unfold divideTicks
  rw [pow_two]
  exact res.mono (by unfold feeBook; nlinarith)

end BitYReconstruct

#print axioms BitYReconstruct.mul_debit
