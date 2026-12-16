module

public import AuxiliaryPrintedScales

@[expose] public section

/-! Astra 6.2. Exact source and internal auxiliary updates for the
limiting family, with the main degree at the common endpoint. -/
noncomputable section
namespace LateAuxiliarySchedule
open Filter Real IntegerInputScales ActualFieldDegree AuxiliaryPrintedScales
open FifthOwnRationalPopulation (workScale timeTop)
open scoped Topology
set_option maxRecDepth 10000
set_option maxHeartbeats 5500000

def mainD : ℝ := 83/100
def sourceCut : ℝ := 1024
def root : ℝ := (8/9:ℝ)^(1/3:ℝ)
def denominator (j : ℕ) : ℕ := 2^(3*j+1)
def baseDigit (j : ℕ) : ℕ := ⌊(denominator j:ℝ)*root⌋₊
def base (j : ℕ) : ℝ := (baseDigit j:ℝ)/denominator j
def epsilon (j : ℕ) : ℝ := 1/(2^j:ℕ)
def grid (j : ℕ) : ℝ := (epsilon j)^5
def reserve (j : ℕ) : ℝ := (epsilon j)^2
def du (j : ℕ) : ℝ := 3*base j/2
def charge (j : ℕ) : ℝ := base j+epsilon j
def rationalLoss (j : ℕ) : ℝ := 1/(3*du j*base j)
def lossDen (j : ℕ) : ℝ := 3*(charge j-rationalLoss j-reserve j)
def round (j : ℕ) (x : ℝ) : ℝ := (⌈x/grid j⌉₊:ℝ)*grid j
def sourceRaw (j : ℕ) : ℝ :=
  (1/du j+du j*(sourceCut+charge j+reserve j)/2)/(lossDen j-du j/2)
def sourceChild (j : ℕ) := round j (sourceRaw j)
def sourceWidth (j : ℕ) := round j ((sourceCut+sourceChild j+charge j+reserve j)/2)
def innerWidth (j : ℕ) (P : ℝ) := round j ((P+charge j+reserve j)/2)
def innerChild (j : ℕ) (P : ℝ) :=
  max (base j) (round j ((1/du j+du j*innerWidth j P)/lossDen j))

structure Row where
  parent : ℝ
  width : ℝ
  child : ℝ
  source : Bool

def first (j : ℕ) : Row := ⟨sourceCut,sourceWidth j,sourceChild j,true⟩

def innerRows (j : ℕ) : ℕ → ℝ → List Row
  | 0,_ => []
  | n+1,P => if P≤base j then [] else
      ⟨P,innerWidth j P,innerChild j P,false⟩::innerRows j n (innerChild j P)

def table (j : ℕ) : List Row :=
  first j :: innerRows j ((j+1)^2-1) (sourceChild j)

def baseCut (j N : ℕ) := alphabet mainD (base j) N
def fieldDegree (j N : ℕ) := degree (du j) N
def fieldHeight (j N : ℕ) := height (du j) N
def widthAt (j : ℕ) (r : Row) (N : ℕ) := alphabet (du j) r.width N
def parentAt (j : ℕ) (r : Row) (N : ℕ) :=
  alphabet (if r.source then mainD else du j) r.parent N
def childAt (j : ℕ) (r : Row) (N : ℕ) :=
  if r.child=base j then baseCut j N else alphabet (du j) r.child N

theorem cubeRoot : root^3=8/9 := by
  unfold root
  rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤8/9)]
  norm_num

theorem integerBase (j k : ℕ) :
    k≤baseDigit j ↔ 9*k^3≤8*(denominator j)^3 := by
  have d0 : 0<(denominator j:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have r0 : 0≤root := rpow_nonneg (by norm_num) _
  rw [baseDigit,Nat.le_floor_iff (mul_nonneg d0.le r0)]
  have eq : ((denominator j:ℝ)*root)^3=8*(denominator j:ℝ)^3/9 := by rw [mul_pow,cubeRoot];ring
  constructor
  · intro h
    have t := pow_le_pow_left₀ (Nat.cast_nonneg k) h 3
    rw [eq] at t
    exact_mod_cast (show 9*(k:ℝ)^3≤8*(denominator j:ℝ)^3 by linarith only [t])
  · intro h
    have t : 9*(k:ℝ)^3≤8*(denominator j:ℝ)^3 := by exact_mod_cast h
    apply le_of_not_gt
    intro bad
    have z := pow_lt_pow_left₀ bad (mul_nonneg d0.le r0) (by decide : (3:ℕ)≠0)
    rw [eq] at z
    linarith only [z,t]

theorem baseRange {j : ℕ} (late : 12≤j) : (95/100:ℝ)≤base j ∧ base j≤1 := by
  have r0 : 0≤root := rpow_nonneg (by norm_num) _
  have lo : (96/100:ℝ)≤root := by
    by_contra! s
    have z := pow_lt_pow_left₀ s r0 (by decide : (3:ℕ)≠0)
    rw [cubeRoot] at z
    norm_num at z
  have hi : root≤1 := by
    by_contra! s
    have z := pow_lt_pow_left₀ s (by norm_num : (0:ℝ)≤1) (by decide : (3:ℕ)≠0)
    rw [cubeRoot] at z
    norm_num at z
  have s : (1000:ℝ)≤denominator j := by
    exact_mod_cast (show 1000≤denominator j from (by decide : 1000≤2^10).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 10≤3*j+1)))
  have p : 0<(denominator j:ℝ) := by linarith only [s]
  have F := Nat.lt_floor_add_one ((denominator j:ℝ)*root)
  change (denominator j:ℝ)*root<(baseDigit j:ℝ)+1 at F
  have G := Nat.floor_le (mul_nonneg p.le r0)
  change (baseDigit j:ℝ)≤(denominator j:ℝ)*root at G
  constructor
  · apply (le_div_iff₀ p).mpr
    change (95/100:ℝ)*(denominator j:ℝ)≤(baseDigit j:ℝ)
    nlinarith only [F,mul_le_mul_of_nonneg_left lo p.le,s]
  · apply (div_le_iff₀ p).mpr
    simpa using G.trans (mul_le_mul_of_nonneg_left hi p.le)

theorem physicalFamily {j : ℕ} (late : 12≤j) :
    Tendsto (fun N => (fieldDegree j N:ℝ)/(D N)^(1/3:ℝ)) atTop (𝓝 (du j)) ∧
    Tendsto (fun N => log (fieldHeight j N:ℝ)/workScale N) atTop (𝓝 (1/du j)) ∧
    Tendsto (fun N => log (baseCut j N:ℝ)/H N) atTop (𝓝 (base j)) := by
  have a : 0<base j := (by norm_num : (0:ℝ)<95/100).trans_le (baseRange late).1
  have d : 0<du j := div_pos (mul_pos (by norm_num) a) (by norm_num)
  exact ⟨(ActualFieldDegree.scale d).1,heightScale _ d,alphabetScale _ _ (by norm_num [mainD]) a⟩

theorem firstInTable (j : ℕ) : first j∈table j := by
  simp [table]

theorem rowScales {j : ℕ} (late : 12≤j) (r : Row)
    (pp : 0<r.parent) (wp : 0<r.width) (tp : 0<r.child) :
    Tendsto (fun N => log (parentAt j r N:ℝ)/H N) atTop (𝓝 r.parent) ∧
    Tendsto (fun N => log (widthAt j r N:ℝ)/H N) atTop (𝓝 r.width) ∧
    Tendsto (fun N => log (childAt j r N:ℝ)/H N) atTop (𝓝 r.child) := by
  have hp : 0<base j := (by norm_num : (0:ℝ)<95/100).trans_le (baseRange late).1
  have dp : 0<du j := div_pos (mul_pos (by norm_num) hp) (by norm_num)
  have md : 0<mainD := by norm_num [mainD]
  refine ⟨alphabetScale _ _ (by split <;> assumption) pp,alphabetScale _ _ dp wp,?_⟩
  by_cases ce : r.child=base j
  · rw [ce]
    simpa only [childAt,if_pos ce] using (physicalFamily late).2.2
  · simpa only [childAt,if_neg ce] using alphabetScale (du j) r.child dp tp

theorem physicalDrop {j : ℕ} (late : 12≤j) (r : Row)
    (tp : 0<r.child) (drop : r.child<r.parent) (room : r.child<r.width) :
    ∀ᶠ N : ℕ in atTop, childAt j r N<parentAt j r N ∧ 2*childAt j r N<widthAt j r N := by
  obtain ⟨p,w,t⟩ := rowScales late r (tp.trans drop) (tp.trans room) tp
  have z : Tendsto (fun N : ℕ => log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have ts := t.add z
  rw [add_zero] at ts
  filter_upwards [t.eventually_lt p drop,ts.eventually_lt w room,timeTop.eventually_gt_atTop 0] with N h k H0
  have y0 : 0<(childAt j r N:ℝ) := by unfold childAt baseCut alphabet; split <;> positivity
  have p0 : 0<(parentAt j r N:ℝ) := by unfold parentAt alphabet; positivity
  have w0 : 0<(widthAt j r N:ℝ) := by unfold widthAt alphabet; positivity
  have p' := (div_lt_div_iff_of_pos_right H0).mp h
  have k' : log (2*(childAt j r N:ℝ))<log (widthAt j r N:ℝ) := by
    rw [log_mul (by norm_num) y0.ne']
    have k0 := (div_lt_div_iff_of_pos_right H0).mp (show
      (log (childAt j r N:ℝ)+log 2)/H N<log (widthAt j r N:ℝ)/H N by
      rw [add_div]; exact k)
    linarith only [k0]
  exact ⟨Nat.cast_lt.mp ((log_lt_log_iff y0 p0).mp p'),
    by exact_mod_cast ((log_lt_log_iff (mul_pos (by norm_num) y0) w0).mp k')⟩
end LateAuxiliarySchedule
#print axioms LateAuxiliarySchedule.integerBase
#print axioms LateAuxiliarySchedule.physicalFamily
#print axioms LateAuxiliarySchedule.physicalDrop
