module

public import EllipticGaussReduction
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. Binary-fuel Gauss reduction for the actual integral form.
Each block makes up to three 3/4-decreasing swaps. One final centered
quarter-turn handles the short directions at the stable boundary. -/
namespace PrivateBoundedGauss
open EllipticGaussReduction EllipticReducedKronecker
set_option maxHeartbeats 3000000

abbrev first (q : Form) (B : Basis) := value q B.x B.y
abbrev second (q : Form) (B : Basis) := value q B.u B.v
abbrev mixed (q : Form) (B : Basis) := cross q B

def Centered (q : Form) (B : Basis) : Prop :=
  -first q B < mixed q B ∧ mixed q B ≤ first q B

def center (q : Form) (B : Basis) : Basis :=
  shear B (-((mixed q B + first q B - 1)/(2*first q B)))

theorem center_first (q : Form) (B : Basis) : first q (center q B)=first q B := rfl

theorem center_centered {q : Form} {B : Basis} (hp : 0<first q B) : Centered q (center q B) := by
  let a := first q B
  let b := mixed q B
  let u := b+a-1
  have den : 0<2*a := by change 0<2*first q B; omega
  have lo := Int.emod_nonneg u den.ne'
  have hi := Int.emod_lt_of_pos u den
  have div := Int.emod_add_mul_ediv u (2*a)
  change -a < mixed q (center q B) ∧ mixed q (center q B) ≤ a
  have eq : mixed q (center q B)=u%(2*a)-a+1 := by
    simp only [center,mixed,crossShear]
    change b+2*a* -(u/(2*a))=u%(2*a)-a+1
    dsimp [u] at div ⊢
    linarith only [div]
  rw [eq]
  constructor <;> omega

theorem quarter_first (q : Form) (B : Basis) : first q (quarter B)=second q B := rfl

theorem quarter_second (q : Form) (B : Basis) : second q (quarter B)=first q B :=
  valueNeg q B.x B.y

def Stable (q : Form) (B : Basis) : Prop := 3*first q B ≤ 4*second q B

instance (q : Form) (B : Basis) : Decidable (Stable q B) :=
  inferInstanceAs (Decidable (3*first q B ≤ 4*second q B))

def step (q : Form) (B : Basis) : Basis := if Stable q B then B else center q (quarter B)

theorem step_centered {q : Form} (p : 0<q.1) (d : disc q<0) {B : Basis}
    (hB : Centered q B) : Centered q (step q B) := by
  unfold step
  split
  · exact hB
  · exact center_centered (value_pos p d (first_nonzero (quarter B)))

def block (q : Form) (B : Basis) : Basis := step q (step q (step q B))

theorem block_halves {q : Form} (p : 0<q.1) (d : disc q<0) {B : Basis} (after : ¬Stable q (block q B)) :
    2*first q (block q B) < first q B := by
  have stays (C : Basis) (hc : Stable q C) : step q C=C := by simp [step,hc]
  have h0 : ¬Stable q B := by
    intro h
    exact after (by simpa only [block,stays _ h] using h)
  have h1 : ¬Stable q (step q B) := by
    intro h
    exact after (by simpa only [block,stays _ h] using h)
  have h2 : ¬Stable q (step q (step q B)) := by
    intro h
    exact after (by simpa only [block,stays _ h] using h)
  have decreases (C : Basis) (h : ¬Stable q C) :
      4*first q (step q C)<3*first q C := by
    rw [step,if_neg h,center_first,quarter_first]
    exact lt_of_not_ge h
  have d0 := decreases B h0
  have d1 := decreases _ h1
  have d2 := decreases _ h2
  -- The three factors give 27/64, with room to spare.
  have all : 64*first q (block q B)<27*first q B := by
    change 64*first q (step q (step q (step q B)))<27*first q B
    linarith only [d0,d1,d2]
  have pos := value_pos p d (first_nonzero (block q B))
  linarith only [all,pos]


def run (q : Form) : ℕ → Basis → Basis
  | 0, B => B
  | n+1, B => if Stable q B then B else run q n (block q B)

theorem run_centered {q : Form} (p : 0<q.1) (d : disc q<0)
    (n : ℕ) (B : Basis) (hB : Centered q B) : Centered q (run q n B) := by
  induction n generalizing B with
  | zero => exact hB
  | succ n ih =>
    rw [run]
    split
    · exact hB
    · exact ih _ (step_centered p d (step_centered p d (step_centered p d hB)))

theorem run_stable_of_stable {q : Form} (n : ℕ) {B : Basis} (hB : Stable q B) :
    Stable q (run q n B) := by
  cases n with
  | zero => exact hB
  | succ n => simpa only [run,if_pos hB] using hB

theorem run_stable {q : Form} (p : 0<q.1) (d : disc q<0)
    (n : ℕ) (B : Basis) (hB : first q B<(2:ℤ)^n) : Stable q (run q n B) := by
  induction n generalizing B with
  | zero =>
    have pos : 0<first q B := value_pos p d (first_nonzero B)
    simp only [pow_zero] at hB
    omega
  | succ n ih =>
    rw [run]
    split
    · assumption
    · by_cases h : Stable q (block q B)
      · exact run_stable_of_stable n h
      · apply ih
        have dec := block_halves p d h
        rw [pow_succ] at hB
        linarith only [dec,hB]

theorem second_shear (q : Form) (B : Basis) (k : ℤ) :
    second q (shear B k)=second q B+mixed q B*k+first q B*k^2 := by
  change value q (shear B k).u (shear B k).v=value q B.u B.v+cross q B*k+value q B.x B.y*k^2
  unfold value cross shear
  dsimp
  ring

theorem center_quarter_ordered {q : Form} {B : Basis}
    (hB : Centered q B) (stab : Stable q B) (ac : second q B<first q B)
    (c0 : 0<second q B) :
    first q (center q (quarter B))≤second q (center q (quarter B)) := by
  let a := first q B
  let b := mixed q B
  let c := second q B
  let k := -((-b+c-1)/(2*c))
  have hfirst : first q (center q (quarter B))=c := rfl
  have hs : center q (quarter B)=shear (quarter B) k := by
    dsimp only [center,k,b,c]
    change shear (quarter B) (-((cross q (quarter B)+first q (quarter B)-1)/
      (2*first q (quarter B))))=_
    rw [crossQuarter,quarter_first]
  have hc := center_centered (B:=quarter B) (show 0<first q (quarter B) from c0)
  rw [hs] at hc
  change -c < cross q (shear (quarter B) k) ∧ cross q (shear (quarter B) k) ≤ c at hc
  rw [crossShear,crossQuarter] at hc
  change -c < -b + 2*c*k ∧ -b + 2*c*k ≤ c at hc
  have hlo : -a<b := hB.1
  have hhi : b≤a := hB.2
  have hstab : 3*a≤4*c := stab
  have ca : c<a := ac
  have cp : 0<c := c0
  have two : a<2*c := by linarith only [hstab,cp]
  have ku : k≤1 := by
    by_contra! hk
    have m := mul_le_mul_of_nonneg_left (show (2:ℤ)≤k by omega) (show 0≤2*c by omega)
    linarith only [hc.2,m,hhi,two,cp]
  have kl : -1≤k := by
    by_contra! hk
    have m := mul_le_mul_of_nonneg_left (show k≤(-2:ℤ) by omega) (show 0≤2*c by omega)
    linarith only [hc.1,m,hlo,two,cp]
  rw [hfirst,hs,second_shear,quarter_second]
  change c ≤ a+cross q (quarter B)*k+c*k^2
  rw [crossQuarter]
  change c ≤ a+(-b)*k+c*k^2
  have kr : k=-1 ∨ k=0 ∨ k=1 := by omega
  rcases kr with hk|hk|hk
  · rw [hk]
    linarith only [hlo]
  · rw [hk]
    simpa using ca.le
  · rw [hk]
    linarith only [hhi]

def ordered (q : Form) (B : Basis) : Basis :=
  if second q B<first q B then center q (quarter B) else B

def fixTie (q : Form) (B : Basis) : Basis :=
  if first q B=second q B ∧ mixed q B<0 then quarter B else B

def reduce (q : Form) : Basis :=
  let B := center q identity
  let C := run q (first q B).toNat.size B
  fixTie q (ordered q C)

theorem canonicalChamber {q : Form} (p : 0<q.1) (d : disc q<0) :
    Centered q (reduce q) ∧ first q (reduce q)≤second q (reduce q) ∧
      (first q (reduce q)=second q (reduce q) → 0≤mixed q (reduce q)) := by
  let B := center q identity
  let C := run q (first q B).toNat.size B
  let O := ordered q C
  have bpos : 0<first q B := value_pos p d (first_nonzero B)
  have bcen : Centered q B := center_centered (value_pos p d (first_nonzero identity))
  have cen : Centered q C := run_centered p d _ B bcen
  have stab : Stable q C := by
    apply run_stable p d
    have bn := Nat.lt_size_self (first q B).toNat
    have bi : ((first q B).toNat:ℤ)<(2:ℤ)^(first q B).toNat.size := by exact_mod_cast bn
    rwa [Int.toNat_of_nonneg bpos.le] at bi
  have pO : Centered q O ∧ first q O≤second q O := by
    change Centered q (ordered q C) ∧ first q (ordered q C)≤second q (ordered q C)
    by_cases ac : second q C<first q C
    · rw [ordered,if_pos ac]
      have c0 := value_pos p d (first_nonzero (quarter C))
      exact ⟨center_centered c0,center_quarter_ordered cen stab ac c0⟩
    · rw [ordered,if_neg ac]
      exact ⟨cen,le_of_not_gt ac⟩
  change Centered q (fixTie q O) ∧ first q (fixTie q O)≤second q (fixTie q O) ∧
    (first q (fixTie q O)=second q (fixTie q O) → 0≤mixed q (fixTie q O))
  by_cases h : first q O=second q O ∧ mixed q O<0
  · rw [fixTie,if_pos h]
    change (-second q O < cross q (quarter O) ∧ cross q (quarter O) ≤ second q O) ∧
      second q O≤second q (quarter O) ∧
      (second q O=second q (quarter O) → 0≤cross q (quarter O))
    rw [quarter_second,crossQuarter,←h.1]
    have lo := pO.1.1
    have a0 := value_pos p d (first_nonzero O)
    exact ⟨⟨by linarith only [a0,h.2], by linarith only [lo]⟩,le_rfl,
      fun _ => neg_nonneg.mpr h.2.le⟩
  · rw [fixTie,if_neg h]
    exact ⟨pO.1,pO.2,fun eq=>le_of_not_gt (fun lt=>h ⟨eq,lt⟩)⟩

end PrivateBoundedGauss

set_option linter.hashCommand false in
#print axioms PrivateBoundedGauss.canonicalChamber
