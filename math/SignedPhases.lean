module

public import FiniteExpectation
public import PhasePooling
public import DeterminantTransfer

@[expose] public section

/-! Astra 6.2. The determinant-content law of the actual arithmetic grids,
and signed products of two tests on the corresponding Cartesian cells. -/
noncomputable section
namespace SignedPhases
open Finset FiniteExpectation
open scoped BigOperators Classical

def key (a h K j : ℕ) := (a+h*j).gcd K

def affinePerm (a h K : ℕ) (kp : 0<K) (hk : h.Coprime K) : Equiv.Perm (Fin K) := by
  let f (j : Fin K) : Fin K := ⟨(a+h*j)%K,Nat.mod_lt _ kp⟩
  have inj : Function.Injective f := by
    intro i j e
    have m : a+h*(i:ℕ) ≡ a+h*(j:ℕ) [MOD K] := congrArg Fin.val e
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hk.symm.gcd_eq_one
      (Nat.ModEq.add_left_cancel' a m)).eq_of_lt_of_lt i.isLt j.isLt)
  exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

theorem onePeriod (a h K : ℕ) (kp : 0<K) (hk : h.Coprime K) (f : ℕ→ℝ) :
    (∑ j∈range K,f (key a h K j))=∑ t∈K.divisors,((K/t).totient:ℝ)*f t := by
  let e := affinePerm a h K kp hk
  have keyPerm (j : Fin K) : key a h K j=(e j:ℕ).gcd K :=
    (Nat.mod_modEq (a+h*j) K).gcd_eq.symm
  have perm : (∑ j∈range K,f (key a h K j))=∑ j∈range K,f (j.gcd K) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => f (key a h K j)) K,
      ← Fin.sum_univ_eq_sum_range (fun j => f (j.gcd K)) K]
    simp_rw [keyPerm]
    exact Equiv.sum_comp e (fun j : Fin K => f (j.val.gcd K))
  rw [perm]
  have maps (j) (_ : j∈range K) : j.gcd K∈K.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,kp.ne'⟩
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl;intro t ht
  have count : ((range K).filter (fun j => j.gcd K=t)).card=(K/t).totient := by
    simpa only [Nat.gcd_comm K] using (Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors ht)).symm
  calc
    _ = ∑ _j∈(range K).filter (fun j => j.gcd K=t),f t :=
      sum_congr rfl (fun j hj => congrArg f (mem_filter.mp hj).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,count]

theorem repeated (a h K n : ℕ) (f : ℕ→ℝ) :
    ∑ j∈range (n*K),f (key a h K j)=(n:ℝ)*∑ j∈range K,f (key a h K j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl;intro j _
    congr 1
    have mod : n*K+j ≡ j [MOD K] := by simp only [Nat.ModEq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
    exact ((mod.mul_left h).add_left a).gcd_eq

theorem phaseMean (a h K k : ℕ) (kp : 0<K) (jp : 0<k) (divides : K∣k) (hk : h.Coprime K) (f : ℕ→ℝ) :
    (∑ j∈range k,f (key a h K j))/(k:ℝ)=(∑ t∈K.divisors,((K/t).totient:ℝ)*f t)/(K:ℝ) := by
  obtain ⟨n,hn⟩ := divides
  have np : n≠0 := by intro zero;rw [hn,zero,mul_zero] at jp;omega
  rw [hn,Nat.mul_comm K n,repeated,onePeriod a h K kp hk]
  push_cast
  field_simp [show (K:ℝ)≠0 by exact_mod_cast kp.ne', show (n:ℝ)≠0 by exact_mod_cast np]

def uniform (k : ℕ) (kp : 0<k) : Law ℕ := Law.normalized (range k) (fun _ => 1)
  (fun _ _ => zero_le_one) (by simpa using (Nat.cast_pos.mpr kp : (0:ℝ)<k))

theorem uniformMean (k : ℕ) (kp : 0<k) (f : ℕ→ℝ) :
    (uniform k kp).mean f=(∑i∈range k,f i)/k := by
  change (∑i∈range k,(1/(∑ _j∈range k,(1:ℝ)))*f i)=_
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,one_div,←mul_sum,div_eq_inv_mul]

/-- Uniform phase averaging sees exactly the multiplicity phi(K/t)/K on each content. -/
theorem contentProduct (a h K k : ℕ) (kp : 0<K) (jp : 0<k) (divides : K∣k) (hk : h.Coprime K)
    (A B : ℕ→ℝ) :
    (uniform k jp).mean (fun j => |A (key a h K j)*B (key a h K j)|) ≤
      Real.sqrt ((∑t∈K.divisors,((K/t).totient:ℝ)*(A t)^2)/(K:ℝ))*
      Real.sqrt ((∑t∈K.divisors,((K/t).totient:ℝ)*(B t)^2)/(K:ℝ)) := by
  let p := uniform k jp
  let t := key a h K
  have cs := p.cs (fun j => |A (t j)|) (fun j => |B (t j)|)
  simp only [sq_abs,←abs_mul] at cs
  have shape (f : ℕ→ℝ) : p.mean (fun j => (f (t j))^2)=
      (∑t∈K.divisors,((K/t).totient:ℝ)*(f t)^2)/(K:ℝ) :=
    (uniformMean _ _ _).trans (phaseMean a h K k kp jp divides hk (fun v => (f v)^2))
  rw [shape A,shape B] at cs
  exact cs

def rectangular (X Y : Finset ℕ) (f g : ℕ→ℝ) :=
  ∑ v∈X×ˢY,f v.1*g v.2

theorem factor (X Y : Finset ℕ) (f g : ℕ→ℝ) :
    rectangular X Y f g=(∑i∈X,f i)*(∑j∈Y,g j) := by
  rw [rectangular,sum_product,sum_mul]
  exact sum_congr rfl (fun i _ => (mul_sum Y g (f i)).symm)

/-- The printed progression error is absolute one, so lengths of at least two
periods give uniform upper and lower bounds on every phase cardinality. -/
theorem cardinality (x len m a : ℕ) (mp : 0<m) (wide : 2*m≤len) :
    let scale := (len:ℝ)/m
    let n : ℝ := (ProgressionSieve.progression x len m a).card
    scale/2≤n ∧ n≤3*scale/2 := by
  intro scale n
  have mpos : 0<(m:ℝ) := by exact_mod_cast mp
  have scaleTwo : 2≤scale := (le_div_iff₀ mpos).mpr (by exact_mod_cast wide)
  have h := abs_le.mp (ProgressionSieve.phaseError x len m a mp)
  change -1≤n-scale ∧ n-scale≤1 at h
  constructor <;> linarith only [h.1,h.2,scaleTwo]

theorem productError {x y A B u v M N : ℝ} (ux : |x-A|≤u) (vy : |y-B|≤v)
    (aM : |A|≤M) (bN : |B|≤N) :
    |x*y|≤|A*B|+u*N+M*v+u*v := by
  have uz := (abs_nonneg _).trans ux
  have vz := (abs_nonneg _).trans vy
  have hx : |x|≤|A|+u := by
    have z := abs_add_le (x-A) A
    rw [sub_add_cancel] at z;linarith only [z,ux]
  have hy : |y|≤|B|+v := by
    have z := abs_add_le (y-B) B
    rw [sub_add_cancel] at z;linarith only [z,vy]
  rw [abs_mul,abs_mul]
  have pr := mul_le_mul hx hy (abs_nonneg _) (add_nonneg (abs_nonneg _) uz)
  have l := mul_le_mul_of_nonneg_left bN uz
  have r := mul_le_mul_of_nonneg_right aM vz
  nlinarith only [pr,l,r]

theorem rectangularAverage (X Y : Finset ℕ) (f g : ℕ→ℝ) :
    rectangular X Y f g=((X.card:ℝ)*(Y.card:ℝ))*(PhasePooling.average X f*PhasePooling.average Y g) := by
  by_cases xe : X=∅
  · simp [xe,factor]
  by_cases ye : Y=∅
  · simp [ye,factor]
  have xz : (X.card:ℝ)≠0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr xe)
  have yz : (Y.card:ℝ)≠0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ye)
  rw [factor,PhasePooling.average,PhasePooling.average]
  field_simp [xz,yz]

theorem signedCell (a h K k : ℕ) (kp : 0<K) (jp : 0<k) (divides : K∣k) (hk : h.Coprime K)
    (x₁ l₁ m₁ x₂ l₂ m₂ : ℕ) (m₁p : 0<m₁) (m₂p : 0<m₂) (wide₁ : 2*m₁≤l₁) (wide₂ : 2*m₂≤l₂)
    (a₁ a₂ : ℕ→ℕ) (f g A B : ℕ→ℝ) (u v M N : ℝ) :
    let t := key a h K
    let X := fun j => ProgressionSieve.progression x₁ l₁ m₁ (a₁ j)
    let Y := fun j => ProgressionSieve.progression x₂ l₂ m₂ (a₂ j)
    let J := range k
    (∀j∈J,|PhasePooling.average (X j) f-A (t j)|≤u ∧ |A (t j)|≤M) →
    (∀j∈J,|PhasePooling.average (Y j) g-B (t j)|≤v ∧ |B (t j)|≤N) →
    |(∑ j∈J,rectangular (X j) (Y j) f g)/(∑j∈J,((X j).card:ℝ)*((Y j).card:ℝ))| ≤
    9*(Real.sqrt ((∑t∈K.divisors,((K/t).totient:ℝ)*(A t)^2)/K)*
       Real.sqrt ((∑t∈K.divisors,((K/t).totient:ℝ)*(B t)^2)/K)+u*N+M*v+u*v) := by
  intro t X Y J left right
  let w (j) := ((X j).card:ℝ)*((Y j).card:ℝ)
  let W := ∑j∈J,w j
  let s₁ := (l₁:ℝ)/m₁
  let s₂ := (l₂:ℝ)/m₂
  let lo := s₁*s₂/4
  have mpos₁ : 0<(m₁:ℝ) := by exact_mod_cast m₁p
  have mpos₂ : 0<(m₂:ℝ) := by exact_mod_cast m₂p
  have jpos : 0<(k:ℝ) := by exact_mod_cast jp
  have s₁p : 0<s₁ := div_pos (by exact_mod_cast (show 0<l₁ by omega)) mpos₁
  have s₂p : 0<s₂ := div_pos (by exact_mod_cast (show 0<l₂ by omega)) mpos₂
  have lop : 0<lo := div_pos (mul_pos s₁p s₂p) (by norm_num)
  have lb (j) : lo≤w j := by
    have lj := (cardinality x₁ l₁ m₁ (a₁ j) m₁p wide₁).1
    have rj := (cardinality x₂ l₂ m₂ (a₂ j) m₂p wide₂).1
    have bound := mul_le_mul lj rj (show 0≤s₂/2 by positivity) (Nat.cast_nonneg _)
    change s₁/2*(s₂/2)≤w j at bound;dsimp only [lo];linarith only [bound]
  have ub (j) : w j≤9*lo := by
    have lj := (cardinality x₁ l₁ m₁ (a₁ j) m₁p wide₁).2
    have rj := (cardinality x₂ l₂ m₂ (a₂ j) m₂p wide₂).2
    have bound := mul_le_mul lj rj (Nat.cast_nonneg _) (show 0≤3*s₁/2 by positivity)
    change w j≤3*s₁/2*(3*s₂/2) at bound;dsimp only [lo];linarith only [bound]
  have total : (k:ℝ)*lo≤W := by
    have bound := sum_le_sum (s := J) (fun j _ => lb j)
    simpa only [J,W,sum_const,card_range,nsmul_eq_mul] using bound
  have wp : 0<W := (mul_pos jpos lop).trans_le total
  let cost (j) := |A (t j)*B (t j)|+u*N+M*v+u*v
  have phaseBound (j) (hj : j∈J) :
      |rectangular (X j) (Y j) f g|≤(9*lo)*cost j := by
    rw [rectangularAverage,abs_mul,abs_of_nonneg (show 0≤((X j).card:ℝ)*((Y j).card:ℝ) by positivity)]
    have b := productError (left j hj).1 (right j hj).1 (left j hj).2 (right j hj).2
    exact mul_le_mul (ub j) b (abs_nonneg _) (by linarith only [lop])
  have num : |∑j∈J,rectangular (X j) (Y j) f g|≤(9*lo)*(∑j∈J,cost j) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum phaseBound).trans_eq (mul_sum _ _ _).symm)
  have nonneg (j) (hj : j∈J) : 0≤cost j :=
    (abs_nonneg _).trans (productError (left j hj).1 (right j hj).1 (left j hj).2 (right j hj).2)
  have summed := sum_nonneg nonneg
  have ratio : |(∑ j∈J,rectangular (X j) (Y j) f g)/W|≤9*((∑j∈J,cost j)/k) := by
    rw [abs_div,abs_of_pos wp]
    calc
      _ ≤ (9*lo)*(∑j∈J,cost j)/((k:ℝ)*lo) :=
        div_le_div₀ (mul_nonneg (by linarith only [lop]) summed) num (mul_pos jpos lop) total
      _ = _ := by field_simp [lop.ne',jpos.ne'] <;> ring
  apply ratio.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have dist := contentProduct a h K k kp jp divides hk A B
  let p := uniform k jp
  have apply_const (f : ℕ→ℝ) (C : ℝ) : p.mean (fun j => f j+C)=p.mean f+C := by
    rw [p.mean_add f (fun _ => C),p.mean_const]
  have all : (∑j∈J,cost j)/(k:ℝ)=p.mean (fun j => |A (t j)*B (t j)|)+u*N+M*v+u*v := by
    rw [←uniformMean _ jp]
    change p.mean (fun j => |A (t j)*B (t j)|+u*N+M*v+u*v)=_
    rw [apply_const,apply_const,apply_const]
  rw [all]
  linarith only [dist]

end SignedPhases
#print axioms SignedPhases.phaseMean
#print axioms SignedPhases.contentProduct
#print axioms SignedPhases.factor
#print axioms SignedPhases.signedCell
