module

public import EllipticSquareDividedRoots

@[expose] public section

/-! Astra 6.2. Exact square roots of odd residues modulo powers of two.
This is the remaining core of the even, nonfundamental prime-power factor. -/

noncomputable section
namespace EllipticDyadicSquareRoots
open EllipticOddDiscriminantRoots Finset
open scoped Classical
set_option maxHeartbeats 6800000
set_option maxRecDepth 9000

private theorem squareOddModEight {x : ℤ} (odd : x%2≠0) : x^2%8=1 := by
  rw [pow_two,Int.mul_emod]
  have r : (x%8)%2=x%2 := Int.emod_emod_of_dvd x (by decide)
  have lo := Int.emod_nonneg x (by decide : (8:ℤ)≠0)
  have hi := Int.emod_lt_of_pos x (by decide : (0:ℤ)<8)
  interval_cases x%8 <;> norm_num at * <;> omega

private theorem modSquareTwo (x : ℤ) : x^2%2=x%2 := by
  rw [pow_two,Int.mul_emod]
  have lo := Int.emod_nonneg x (by decide : (2:ℤ)≠0)
  have hi := Int.emod_lt_of_pos x (by decide : (0:ℤ)<2)
  interval_cases x%2 <;> decide

private theorem cancelOdd (l : ℕ) {x t : ℤ} (odd : t%2≠0) (h : (2:ℤ)^l∣x*t) :
    (2:ℤ)^l∣x := by
  have notDvd : ¬(2:ℕ)∣t.natAbs := by
    intro v
    have w : (2:ℤ)∣t := Int.natAbs_dvd_natAbs.mp v
    exact odd (by omega)
  have cop : Nat.Coprime 2 t.natAbs := Nat.prime_two.coprime_iff_not_dvd.mpr notDvd
  have mul := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow,Int.natAbs_mul] at mul
  have divide := (cop.pow_left l).dvd_of_dvd_mul_right mul
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow]
  exact divide

private theorem coreCong {x : ℤ} {l : ℕ} (_l2 : 2≤l) (root : (2:ℤ)^(l+1)∣x^2-1) :
    (2:ℤ)^l∣x-1 ∨ (2:ℤ)^l∣x+1 := by
  have twoD : (2:ℤ)∣(2:ℤ)^(l+1) := dvd_pow_self _ (by omega)
  have square := twoD.trans root
  have px : x%2=1 := by
    have s : x^2%2=1 := by omega
    rwa [modSquareTwo] at s
  have rx : x%4=1 ∨ x%4=3 := by
    have h := Int.emod_emod_of_dvd x (show (2:ℤ)∣4 by decide)
    have lo := Int.emod_nonneg x (by decide : (4:ℤ)≠0)
    have hi := Int.emod_lt_of_pos x (by decide : (0:ℤ)<4)
    interval_cases x%4 <;> norm_num at * <;> omega
  let h : ℤ := 2^l
  have mod := Int.emod_add_mul_ediv x 4
  obtain ⟨r,rEq⟩ := root
  rw [show (2:ℤ)^(l+1)=2^l*2 by rfl] at rEq
  let t := 2*(x/4)+1
  have parity : t%2≠0 := by dsimp only [t]; omega
  rcases rx with h1|h3
  · left
    apply cancelOdd l parity
    have xEq : x+1=2*t := by dsimp only [t]; rw [h1] at mod; linarith only [mod]
    have id : x^2-1=2*((x-1)*t) := by
      calc
        _ = (x-1)*(x+1) := by ring
        _ = _ := by rw [xEq]; ring
    have out : ((x-1)*t)=h*r := by
      dsimp only [h]
      rw [id] at rEq
      linarith only [rEq]
    exact ⟨r,out⟩
  · right
    apply cancelOdd l parity
    have xEq : x-1=2*t := by dsimp only [t]; rw [h3] at mod; linarith only [mod]
    have id : x^2-1=2*((x+1)*t) := by
      calc
        _ = (x+1)*(x-1) := by ring
        _ = _ := by rw [xEq]; ring
    have out : ((x+1)*t)=h*r := by
      dsimp only [h]
      rw [id] at rEq
      linarith only [rEq]
    exact ⟨r,out⟩

private def explicit (h : ℤ) : Finset ℤ := {1,h+1,h-1,2*h-1}

private theorem integrals (h x : ℤ) (h4 : 4≤h) (x0 : 0≤x) (xh : x<2*h)
    (s : h∣x-1 ∨ h∣x+1) : x∈explicit h := by
  have hp : 0<h := by omega
  rcases s with ⟨u,e⟩|⟨u,e⟩
  · have u0 : 0≤u := by
      by_contra! h
      have w : u≤ -1 := by omega
      have p := mul_le_mul_of_nonneg_left w hp.le
      nlinarith only [x0,h4,e,p]
    have u1 : u≤1 := by
      by_contra! h
      have w : 2≤u := by omega
      have p := mul_le_mul_of_nonneg_left w hp.le
      nlinarith only [xh,e,p]
    have w : u=0 ∨ u=1 := by omega
    rcases w with w|w <;> rw [w] at e <;> simp [explicit] <;> omega
  · have u1 : 1≤u := by
      by_contra! h
      have p := mul_nonpos_of_nonneg_of_nonpos hp.le (show u≤0 by omega)
      nlinarith only [x0,e,p]
    have u2 : u≤2 := by
      by_contra! h
      have w : 3≤u := by omega
      have p := mul_le_mul_of_nonneg_left w hp.le
      nlinarith only [xh,h4,e,p]
    have w : u=1 ∨ u=2 := by omega
    rcases w with w|w <;> rw [w] at e <;> simp [explicit] <;> omega

private theorem leftBound (h x : ℤ) (h4 : 4≤h) (p : x∈explicit h) :
    0≤x ∧ x<2*h := by
  simp only [explicit,mem_insert,mem_singleton] at p
  rcases p with p|p|p|p <;> rw [p] <;> omega

private theorem literalSquare (h x : ℤ) (_h4 : 4≤h) (even : (2:ℤ)∣h)
    (p : x∈explicit h) : 2*h∣x^2-1 := by
  obtain ⟨u,e⟩ := even
  simp only [explicit,mem_insert,mem_singleton] at p
  rcases p with p|p|p|p
  · rw [p]; norm_num
  · rw [p]
    exact ⟨u+1,by linear_combination h*e⟩
  · rw [p]
    exact ⟨u-1,by linear_combination h*e⟩
  · rw [p]
    exact ⟨2*h-2,by ring⟩

theorem unitFour (l : ℕ) (l2 : 2≤l) : Nat.card (SquareRoots 1 (2^(l+1)))=4 := by
  let h : ℤ := 2^l
  have h4 : 4≤h := by
    dsimp only [h]
    have o := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) l2
    exact o
  have even : (2:ℤ)∣h := dvd_pow_self _ (by omega)
  have pow : ((2^(l+1):ℕ):ℤ)=2*h := by push_cast; dsimp only [h]; rw [pow_succ,mul_comm]
  letI : NeZero (2^(l+1)) := ⟨pow_ne_zero _ (by decide)⟩
  let f (x : SquareRoots 1 (2^(l+1))) : ↥(explicit h) := by
    have rt : (2:ℤ)^(l+1)∣(x.1.val:ℤ)^2-1 := by
      have dd : (((2^(l+1):ℕ):ℤ))∣(x.1.val:ℤ)^2-1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        push_cast
        rw [ZMod.natCast_zmod_val,x.2,Int.cast_one,sub_self]
      exact_mod_cast dd
    have bound : (x.1.val:ℤ)<2*h := by
      rw [←pow]
      exact_mod_cast (ZMod.val_lt x.1)
    exact ⟨x.1.val,integrals h _ h4 (Int.natCast_nonneg _) bound (coreCong l2 rt)⟩
  let E : SquareRoots 1 (2^(l+1)) ≃ ↥(explicit h) := by
    refine ⟨f,fun x=>⟨(x.1:ZMod (2^(l+1))),?_⟩,?_,?_⟩
    · have eq : ((2^(l+1):ℕ):ℤ)∣x.1^2-1 := by rw [pow]; exact literalSquare h _ h4 even x.2
      have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr eq
      push_cast at z
      simpa only [Int.cast_one] using sub_eq_zero.mp z
    · intro x
      apply Subtype.ext
      change (((x.1.val:ℤ)):ZMod (2^(l+1)))=x.1
      rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    · intro x
      apply Subtype.ext
      change (((x.1:ZMod (2^(l+1))).val:ℕ):ℤ)=x.1
      rw [ZMod.val_intCast,pow]
      exact Int.emod_eq_of_lt (leftBound h _ h4 x.2).1 (leftBound h _ h4 x.2).2
  have card : Nat.card ↥(explicit h)=(explicit h).card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Nat.card_congr E,card]
  unfold explicit
  have n1 : h-1≠2*h-1 := by omega
  have n2 : h+1∉({h-1,2*h-1}:Finset ℤ) := by simp; omega
  have n3 : (1:ℤ)∉({h+1,h-1,2*h-1}:Finset ℤ) := by simp; omega
  rw [card_insert_of_notMem n3,card_insert_of_notMem n2,
    card_insert_of_notMem (by simpa only [mem_singleton] using n1),card_singleton]

theorem liftOdd (D : ℤ) (d8 : D%8=1) (k : ℕ) (k3 : 3≤k) :
    ∃ x : ℤ,(2:ℤ)^k∣x^2-D := by
  induction k, k3 using Nat.le_induction with
  | base =>
    exact ⟨1,by norm_num; omega⟩
  | succ k hk ih =>
    obtain ⟨x,v,vE⟩ := ih
    have dx : (2:ℤ)∣x^2-D := (dvd_pow_self _ (by omega : k≠0)).trans ⟨v,vE⟩
    have ox : x%2=1 := by
      have sq : x^2%2=1 := by omega
      rwa [modSquareTwo] at sq
    by_cases even : v%2=0
    · have e : (2:ℤ)∣v := by omega
      obtain ⟨w,hw⟩ := e
      exact ⟨x,w,by rw [vE,hw,pow_succ]; ring⟩
    let H := (2:ℤ)^(k-1)
    let J := (2:ℤ)^(k-2)
    have se : (2:ℤ)^k=2*H := by
      dsimp only [H]
      rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)]
    have he : H=2*J := by
      dsimp only [H,J]
      rw [←pow_succ',show k-2+1=k-1 by omega]
    have je : (2:ℤ)∣J := dvd_pow_self _ (by omega)
    have sumEven : (2:ℤ)∣v+x+J := by
      obtain ⟨j,hj⟩ := je
      omega
    obtain ⟨w,hw⟩ := sumEven
    refine ⟨x+H,w,?_⟩
    rw [show (2:ℤ)^(k+1)=(2:ℤ)^k*2 by rfl,se]
    rw [se] at vE
    linear_combination vE+H*he+2*H*hw

private theorem oddUnit {D : ℤ} (odd : D%2≠0) {k : ℕ} (k0 : k≠0)
    (x : SquareRoots D (2^k)) : IsUnit x.1 := by
  letI : NeZero (2^k) := ⟨pow_ne_zero _ (by decide)⟩
  have dv : (((2^k:ℕ):ℤ))∣(x.1.val:ℤ)^2-D := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val,x.2,sub_self]
  have d : (2:ℤ)∣(x.1.val:ℤ)^2-D := by
    have ex : (2:ℤ)∣((2^k:ℕ):ℤ) := by exact_mod_cast (dvd_pow_self 2 k0)
    exact ex.trans dv
  have h : ((x.1.val:ℤ)^2)%2≠0 := by omega
  rw [modSquareTwo] at h
  have notDvd : ¬(2:ℕ)∣x.1.val := by
    intro e
    have eg : (2:ℤ)∣(x.1.val:ℤ) := by exact_mod_cast e
    exact h (Int.emod_eq_zero_of_dvd eg)
  have cop : Nat.Coprime 2 x.1.val := Nat.prime_two.coprime_iff_not_dvd.mpr notDvd
  have e := (ZMod.isUnit_iff_coprime _ _).mpr (cop.pow_left k).symm
  rwa [ZMod.natCast_zmod_val] at e

theorem splitCore {D : ℤ} (d8 : D%8=1) {k : ℕ} (k3 : 3≤k) :
    Nat.card (SquareRoots D (2^k))=4 := by
  obtain ⟨b,root⟩ := liftOdd D d8 k k3
  let x : SquareRoots D (2^k) := ⟨(b:ZMod (2^k)),by
    apply sub_eq_zero.mp
    rw [←Int.cast_pow,←Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast root)⟩
  have un := oddUnit (by omega : D%2≠0) (by omega : k≠0) x
  let u := un.unit
  have uv : (u:ZMod (2^k))=x.1 := un.unit_spec
  have su : (u:ZMod (2^k))^2=(D:ZMod (2^k)) := uv ▸ x.2
  let E : SquareRoots 1 (2^k) ≃ SquareRoots D (2^k) := by
    refine ⟨fun y=>⟨(u:ZMod (2^k))*y.1,?_⟩,fun y=>⟨(↑(u⁻¹):ZMod (2^k))*y.1,?_⟩,?_,?_⟩
    · rw [mul_pow,su,y.2,Int.cast_one,mul_one]
    · rw [mul_pow,y.2,←su,←mul_pow,←Units.val_mul,show u⁻¹*u=1 by simp,Units.val_one,one_pow,Int.cast_one]
    · intro y; apply Subtype.ext
      change (↑(u⁻¹):ZMod (2^k))*((u:ZMod (2^k))*y.1)=y.1
      rw [←mul_assoc,←Units.val_mul,show u⁻¹*u=1 by simp,Units.val_one,one_mul]
    · intro y; apply Subtype.ext
      change (u:ZMod (2^k))*((↑(u⁻¹):ZMod (2^k))*y.1)=y.1
      rw [←mul_assoc,←Units.val_mul,show u*u⁻¹=1 by simp,Units.val_one,one_mul]
  have h : k-1+1=k := Nat.sub_add_cancel (by omega)
  exact (Nat.card_congr E).symm.trans (by simpa only [h] using unitFour (k-1) (by omega))

theorem inertCore {D : ℤ} (d8 : D%8=5) {k : ℕ} (k3 : 3≤k) :
    Nat.card (SquareRoots D (2^k))=0 := by
  letI : IsEmpty (SquareRoots D (2^k)) := ⟨fun x=>by
    letI : NeZero (2^k) := ⟨pow_ne_zero _ (by decide)⟩
    have r : (((2^k:ℕ):ℤ))∣(x.1.val:ℤ)^2-D := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val,x.2,sub_self]
    have e : (8:ℤ)∣((2^k:ℕ):ℤ) := by exact_mod_cast (pow_dvd_pow 2 k3)
    have d := e.trans r
    have odd : ((x.1.val:ℤ)^2)%2≠0 := by omega
    rw [modSquareTwo] at odd
    have upper := squareOddModEight odd
    omega⟩
  letI : Fintype (SquareRoots D (2^k)) := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]

end EllipticDyadicSquareRoots

#print axioms EllipticDyadicSquareRoots.unitFour
#print axioms EllipticDyadicSquareRoots.splitCore
#print axioms EllipticDyadicSquareRoots.inertCore
