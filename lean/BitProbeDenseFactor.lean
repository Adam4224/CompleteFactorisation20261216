module

public import BitProbeDenseClock

@[expose] public section

/-! Meter one split, including a failed degree test, and the initial
extraction of the part dividing X^p − X. -/
namespace BitProbeDenseFactor
open BitProbeDenseClock BitProbeDenseLengths
open BitCantorDenseCoefficients (poly sub)
open BitCantorDenseDegree (degree trim)
open BitProbeDenseArithmetic (Word start split power monic gcd)
open BitProbeDenseDivisionPrice (meter)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {p : ℕ} [Fact p.Prime]

def factor (g a b : Word (p:=p)) (e : ℕ) : Word (p:=p) × ℕ :=
  let q := powRun g a e
  let r := euclid g.length g (sub q.1 b)
  let m := normalizeRun r.1
  (m.1, q.2+r.2+m.2+32*(g.length+q.1.length+b.length+1))

theorem factor_value (g a b : Word (p:=p)) (e : ℕ) :
    (factor g a b e).1 = monic (gcd g (sub (power g a e) b)) := by
  simp only [factor,pow_value,euclid_value,normalize_value,BitProbeDenseArithmetic.gcd]

def factorCap (n w : ℕ) :=
  (w+1)*powStep n+(1+n*euclidStep n w)+normalization n w+32*(n+n+n+1)

theorem factor_bound (g a b : Word (p:=p)) (e n w : ℕ) (hm : (poly g).Monic)
    (hg : g.length ≤ n) (ha : a.length ≤ n) (hb : b.length ≤ n) (hn : 1 ≤ n)
    (hw : p.size ≤ w) (he : e.size ≤ w) :
    (factor g a b e).1.length ≤ n ∧ (factor g a b e).2 ≤ factorCap n w := by
  have hq := (power_length g a e hm).trans hg
  have hs := (sub_length (power g a e) b).trans (max_le hq hb)
  have hr := (gcd_length g _).trans (max_le hg hs)
  constructor
  · rw [factor_value]
    exact (monic_length _).trans hr
  simp only [factor,pow_value,euclid_value,factorCap]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact (pow_bound _ _ _ _ hm hg ha hn).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right he _))
  · exact (euclid_bound _ _ _ _ _ hg hs hw).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _)
  · exact normalize_bound _ _ _ hr hw
  · omega

def initial (g : Word (p:=p)) := factor g [0,1] [0,1] p
theorem initial_value (g : Word (p:=p)) : (initial g).1 = start g := factor_value _ _ _ _
theorem initial_bound (g : Word (p:=p)) (n w : ℕ) (hm : (poly g).Monic)
    (hg : g.length ≤ n) (hn : 2 ≤ n) (hw : p.size ≤ w) :
    (initial g).2 ≤ factorCap n w :=
  (factor_bound g [0,1] [0,1] p n w hm hg hn hn (by omega) hw hw).2

def cut (g a : Word (p:=p)) : Option (Word (p:=p) × Word (p:=p)) × ℕ :=
  let f := factor g a [1] ((p-1)/2)
  let work := f.2+32*(g.length+f.1.length+1)
  if 0<degree f.1 ∧ degree f.1<degree g then
    let q := meter g f.1
    (some (f.1,trim q.1.1),work+q.2)
  else (none,work)

theorem cut_value (g a : Word (p:=p)) : (cut g a).1 = split g a := by
  simp only [cut,split,factor_value,BitProbeDenseDivisionPrice.value]
  split <;> rfl

def cutCap (n w : ℕ) := factorCap n w+32*(n+n+1)+BitProbeDenseDivisionPrice.cap n

theorem cut_bound (g a : Word (p:=p)) (n w : ℕ) (hm : (poly g).Monic)
    (hg : g.length ≤ n) (ha : a.length ≤ n) (hn : 2 ≤ n) (hw : p.size ≤ w) :
    (cut g a).2 ≤ cutCap n w := by
  have hn' : 1 ≤ n := by omega
  have h := factor_bound g a [1] ((p-1)/2) n w hm hg ha hn' hn' hw
    ((Nat.size_le_size (by omega : (p-1)/2 ≤ p)).trans hw)
  have d := BitProbeDenseDivisionPrice.bound g _ n hg h.1
  unfold BitProbeDenseDivisionPrice.bill at d
  simp only [cut,cutCap]
  split <;> dsimp only <;> omega

end BitProbeDenseFactor
