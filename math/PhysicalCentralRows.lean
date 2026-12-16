module

public import PhysicalPhaseBudget
public import PhysicalPositiveLaw

@[expose] public section

/-! Astra 6.2. Uniform positive counts on the two reflected halves of a
central Gaussian row, including rows centred at or across zero. -/
noncomputable section
namespace PhysicalCentralRows
open Finset Real ScalarPopulations PhysicalSignedPhase ContentProjection PhysicalPhases PhasePooling
open scoped Classical BigOperators

def start (c d : ℝ) := ⌊c-d⌋₊-1
def length (d : ℝ) := ⌈2*d⌉₊+2

theorem contains {c d : ℝ} {n : ℕ} (np : 0<n) (inside : |(n:ℝ)-c|≤d) :
    n∈Ico (start c d+1) (start c d+1+length d) := by
  obtain ⟨a,b⟩ := abs_le.mp inside
  have below : ⌊c-d⌋₊≤n := by simpa using Nat.floor_mono (by linarith only [a] : c-d≤(n:ℝ))
  have f := Nat.lt_floor_add_one (c-d)
  have hi := Nat.le_ceil (2*d)
  have edges : ⌊c-d⌋₊≤start c d+1 := by unfold start;omega
  have e : (⌊c-d⌋₊:ℝ)≤(start c d:ℝ)+1 := by exact_mod_cast edges
  have u : (n:ℝ)<(start c d:ℝ)+1+((⌈2*d⌉₊+2:ℕ):ℝ) := by push_cast;linarith only [e,f,hi,b]
  refine mem_Ico.mpr ⟨?_,by exact_mod_cast u⟩
  unfold start;omega

theorem testZero {y : ℕ} (o : Test y) : o.read 0=0 := by
  have no : ¬SmoothIntervals.smooth y 0 := fun h => Nat.ne_zero_of_mem_smoothNumbers h rfl
  cases o with
  | ordinary => simp [Test.read,ordinary,no]
  | band P J w pp sub primes weights => simp [Test.read,marked,hit,no]

theorem phase (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧ ∀(y x len h k K b a : ℕ)
    (o : Test y) (M : ℝ),0≤M → 0<h*k → 2*(h*k)≤len → k=K*b → h.Coprime K → supportedOn b h → h.Coprime a →
    let m := h*k
    let F := CellPeriods.fibre x len h K (a.gcd K)
    let P := ProgressionSieve.progression (x+1) len m a
    average F o.read≤M →
    (∑n∈P,o.read n)≤(3*(len:ℝ)/(2*(m:ℝ))+2)*M+discrepancy o C m x len := by
  obtain ⟨C,cz,raw⟩ := rawPhase grh
  refine ⟨C,cz,?_⟩
  intro y x len h k K b a o M mz mp wide split hk sup unit m F P full
  have bounds := raw y x len m a o mp
  have normal := principal (x+1) len m a mp wide o.read bounds
  have eq : a.gcd m=a.gcd K := content split sup unit
  have poolEq : pool (x+1) len m (a.gcd m)=F := by rw [eq];exact poolIsFibre _ _ _ _ _ _ _ split hk sup (Nat.gcd_dvd_right _ _)
  rw [poolEq] at normal
  have avgz := PhysicalPhaseBudget.positive F _ (fun n => (o.unit n).1)
  rw [abs_of_nonneg avgz] at normal
  have prices := SignedPhases.cardinality (x+1) len m a mp wide
  have lp : 0<(len:ℝ) := Nat.cast_pos.mpr (by omega)
  have pr := (half_pos (div_pos lp (Nat.cast_pos.mpr mp))).trans_le prices.1
  have cap := (abs_le.mp normal).2
  have mul := (le_div_iff₀ pr).mp cap
  change (∑n∈P,o.read n)/(P.card:ℝ)-average F o.read≤_ at cap
  have unnorm : ((∑n∈P,o.read n)/(P.card:ℝ))*(P.card:ℝ)=∑n∈P,o.read n := div_mul_cancel₀ _ pr.ne'
  change (_/(P.card:ℝ)-average F o.read)*(P.card:ℝ)≤_ at mul
  rw [sub_mul,unnorm] at mul
  have size : (P.card:ℝ)≤3*(len:ℝ)/(2*(m:ℝ)) := prices.2.trans_eq (by ring)
  nlinarith only [mul,full,mul_le_mul full size (Nat.cast_nonneg P.card) mz]

def physical (v : ℤ) (m : ℕ) (i : ℤ) := v+(m:ℤ)*i
def residue (v : ℤ) (m : ℕ) := (v:ZMod m).val

theorem half {y m : ℕ} (o : Test y) (mp : 0<m) (v : ℤ) (S : Finset ℤ) (c d : ℝ)
    (pos : ∀i∈S,0<physical v m i) (cen : ∀i∈S,|((physical v m i:ℤ):ℝ)-c|≤d) :
    (∑i∈S,o.read (physical v m i).natAbs)≤
      ∑n∈ProgressionSieve.progression (start c d+1) (length d) m (residue v m),o.read n := by
  letI : NeZero m := ⟨mp.ne'⟩
  let f (i : ℤ) := (physical v m i).natAbs
  have cast (i) (hi : i∈S) : (f i:ℤ)=physical v m i := by rw [Int.natCast_natAbs,abs_of_pos (pos i hi)]
  have inj : Set.InjOn f S := by
    intro i hi j hj eq
    have fp : (f i:ℤ)=(f j:ℤ) := congrArg (fun n : ℕ => (n:ℤ)) eq
    rw [cast i hi,cast j hj] at fp
    exact (mul_right_inj' (Int.natCast_ne_zero.mpr mp.ne')).mp (add_left_cancel fp)
  have sub : S.image f⊆ProgressionSieve.progression (start c d+1) (length d) m (residue v m) := by
    intro n hn;obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have pr : 0<f i := Int.natAbs_pos.mpr (pos i hi).ne'
    have re : (f i:ℝ)=((physical v m i:ℤ):ℝ) := by exact_mod_cast cast i hi
    refine mem_filter.mpr ⟨contains pr (re ▸ cen i hi),?_⟩
    rw [←ZMod.natCast_eq_natCast_iff,residue,ZMod.natCast_zmod_val]
    have vmod := congrArg (fun a : ℤ => (a:ZMod m)) (cast i hi)
    simpa only [physical,Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using vmod
  calc _ = ∑n∈S.image f,o.read n := (sum_image inj).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => (o.unit n).1)

theorem reflected {y m : ℕ} (o : Test y) (mp : 0<m) (v : ℤ) (S : Finset ℤ) (c d : ℝ)
    (cen : ∀i∈S,|((physical v m i:ℤ):ℝ)-c|≤d) :
    (∑i∈S,o.read (physical v m i).natAbs)≤
      (∑n∈ProgressionSieve.progression (start c d+1) (length d) m (residue v m),o.read n)+
      ∑n∈ProgressionSieve.progression (start (-c) d+1) (length d) m (residue (-v) m),o.read n := by
  let P := S.filter (fun i => 0<physical v m i)
  let N := S.filter (fun i => physical v m i<0)
  let neg (i : ℤ) := -i
  have flip (i) : physical (-v) m (neg i) = -physical v m i := by dsimp only [physical,neg];ring
  have a := half o mp v P c d (fun _ hi => (mem_filter.mp hi).2) (fun i hi => cen i (mem_filter.mp hi).1)
  have positive (j) (hj : j∈N.image neg) : 0<physical (-v) m j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [flip];exact neg_pos.mpr (mem_filter.mp hi).2
  have central (j) (hj : j∈N.image neg) : |((physical (-v) m j:ℤ):ℝ)-(-c)|≤d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [flip,Int.cast_neg,neg_sub_neg,abs_sub_comm];exact cen i (mem_filter.mp hi).1
  have b := half o mp (-v) (N.image neg) (-c) d positive central
  have same : (∑i∈N.image neg,o.read (physical (-v) m i).natAbs)=∑i∈N,o.read (physical v m i).natAbs := by
    have inj : Set.InjOn neg N := fun _ _ _ _ e => neg_inj.mp e
    rw [sum_image inj]
    exact sum_congr rfl (fun i _ => by rw [flip,Int.natAbs_neg])
  rw [same] at b
  have split : (∑i∈S,o.read (physical v m i).natAbs)=
      (∑i∈P,o.read (physical v m i).natAbs)+∑i∈N,o.read (physical v m i).natAbs := by
    dsimp only [P,N];rw [sum_filter,sum_filter,←sum_add_distrib];apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (physical v m i) 0 with h|h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,testZero]
    · simp [h,not_lt.mpr h.le]
  exact split.le.trans (add_le_add a b)

theorem fromGRH (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧ ∀(y h k K b : ℕ) (o : Test y)
    (v : ℤ) (S : Finset ℤ) (c d M : ℝ),let m := h*k;let len := length d
    0≤M → 0<m → 2*m≤len → k=K*b → h.Coprime K → supportedOn b h →
    (∀i∈S,|((physical v m i:ℤ):ℝ)-c|≤d) →
    (∀(s : ℤ),s=1 ∨ s= -1 → let a := residue (s*v) m;let x := start ((s:ℝ)*c) d
      h.Coprime a ∧ average (CellPeriods.fibre x len h K (a.gcd K)) o.read≤M) →
    (∑i∈S,o.read (physical v m i).natAbs)≤
      2*(3*(len:ℝ)/(2*(m:ℝ))+2)*M+discrepancy o C m (start c d) len+discrepancy o C m (start (-c) d) len := by
  obtain ⟨C,cz,raw⟩ := phase grh
  refine ⟨C,cz,?_⟩
  intro y h k K b o v S c d M m len mz mp size split cop sup window data
  have p := data 1 (Or.inl rfl)
  have n := data (-1) (Or.inr rfl)
  simp only [Int.cast_one,one_mul] at p
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul] at n
  have a := raw y (start c d) len h k K b (residue v m) o M mz mp size split cop sup p.1 p.2
  have e := raw y (start (-c) d) len h k K b (residue (-v) m) o M mz mp size split cop sup n.1 n.2
  apply (reflected o mp v S c d window).trans
  apply (add_le_add a e).trans_eq
  ring

end PhysicalCentralRows
#print axioms PhysicalCentralRows.phase
#print axioms PhysicalCentralRows.reflected
#print axioms PhysicalCentralRows.fromGRH
