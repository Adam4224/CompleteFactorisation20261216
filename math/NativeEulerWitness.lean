module

public import NativeEulerLiar

@[expose] public section

/-! Astra 6.2. An odd composite has a unit Euler--Jacobi witness.
A repeated prime uses a square-zero residue, and a simple prime uses CRT. -/
noncomputable section
namespace NativeEulerWitness
open NativeEulerLiar
set_option maxHeartbeats 1200000

theorem square_zero_power {R : Type*} [CommRing R] (u : R) (sq : u*u=0) (n : ℕ) :
    (1+u)^n=1+(n:R)*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    calc
      _ = 1+((n:R)+1)*u+(n:R)*(u*u) := by ring
      _ = _ := by rw [sq,mul_zero,add_zero]

theorem not_halved_dvd {n p : ℕ} (odd : Odd n) (pr : p.Prime) (d : p∣n) :
    ¬p∣n/2 := by
  intro h
  have t : p∣(n/2)*2 := dvd_mul_of_dvd_left h _
  have e : n-(n/2)*2=1 := by have a := Nat.odd_iff.mp odd; omega
  have impossible := Nat.dvd_sub d t
  rw [e] at impossible
  exact pr.ne_one (Nat.dvd_one.mp impossible)

theorem repeated {p m : ℕ} (pr : p.Prime) (mp : 0<m) (odd : Odd (p*m)) (rep : p∣m) :
    ∀ [NeZero (p*m)], liars (p*m)≠⊤ := by
  intro inst
  let R := ZMod (p*m)
  let x : R := m
  have sq : x*x=0 := by
    change (m:R)*(m:R)=0
    rw [←Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (mul_dvd_mul_right rep m)
  have inc : (1+x)*(1-x)=1 := by
    calc
      _ = 1-x*x := by ring
      _ = _ := by rw [sq,sub_zero]
  let u : Rˣ := ⟨1+x,1-x,inc,by rw [mul_comm]; exact inc⟩
  intro total
  have mem : u∈liars (p*m) := by rw [total]; exact Subgroup.mem_top _
  have val := (mem_liars _ u).mp mem
  let a : ℤ := 1+(m:ℤ)
  have aa : (a:R)=(u:R) := by
    simp only [a,Int.cast_add,Int.cast_one,Int.cast_natCast]
    rfl
  have cp : (a:ZMod p)=1 := by
    have z := (ZMod.natCast_eq_zero_iff m p).mpr rep
    simp only [a,Int.cast_add,Int.cast_one,Int.cast_natCast,z,add_zero]
  have cm : (a:ZMod m)=1 := by simp [a]
  have j : jacobiSym a (p*m)=1 := by
    rw [jacobiSym.mul_right' a pr.ne_zero mp.ne',
      jacobi_congr (m:=p) (b:=1) (by simp only [Int.cast_one]; exact cp),
      jacobi_congr (m:=m) (b:=1) (by simp only [Int.cast_one]; exact cm),jacobiSym.one_left,
      jacobiSym.one_left,mul_one]
  rw [←aa,jacobiMap_int,j,Int.cast_one,aa] at val
  change (1+x)^((p*m)/2)=1 at val
  rw [square_zero_power _ sq] at val
  have val0 : (((p*m)/2:ℕ):R)*(m:R)=0 := by
    have t := add_left_cancel (show (1:R)+(((p*m)/2:ℕ):R)*x=1+0 by simpa only [add_zero] using val)
    exact t
  rw [←Nat.cast_mul] at val0
  have div := (ZMod.natCast_eq_zero_iff _ _).mp val0
  exact not_halved_dvd odd pr (dvd_mul_right p m) ((Nat.mul_dvd_mul_iff_right mp).mp div)

theorem odd_gt_one_not_neg_one {m : ℕ} (mo : Odd m) (m1 : 1<m) :
    (1:ZMod m)≠-1 := by
  intro h
  have e : (2:ZMod m)=0 := by linear_combination h
  have d := (ZMod.natCast_eq_zero_iff 2 m).mp e
  have le := Nat.le_of_dvd (by decide : 0<2) d
  have o := Nat.odd_iff.mp mo
  omega

theorem simple {p m : ℕ} (pr : p.Prime) (pOdd : Odd p) (mOdd : Odd m) (m1 : 1<m)
    (cop : p.Coprime m) : ∀ [NeZero (p*m)], liars (p*m)≠⊤ := by
  intro inst
  letI : Fact p.Prime := ⟨pr⟩
  have p2 : p≠2 := by have a := Nat.odd_iff.mp pOdd; omega
  have c2 : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; exact p2
  obtain ⟨w,hw⟩ := quadraticChar_exists_neg_one c2
  have wn : w≠0 := by intro e; simp [e] at hw
  let e := ZMod.chineseRemainder cop
  let y : ZMod p × ZMod m := (w,1)
  have yw : IsUnit y := ⟨MulEquiv.prodUnits.symm ((isUnit_iff_ne_zero.mpr wn).unit,1),by
    change (((isUnit_iff_ne_zero.mpr wn).unit : ZMod p),(1:ZMod m))=(w,1)
    rw [(isUnit_iff_ne_zero.mpr wn).unit_spec]⟩
  let x := e.symm y
  have xu : IsUnit x := yw.map e.symm.toMonoidHom
  let u := xu.unit
  have ux : (u:ZMod (p*m))=x := xu.unit_spec
  let a : ℤ := x.val
  have ax : (a:ZMod (p*m))=x := by simp only [a,Int.cast_natCast,ZMod.natCast_zmod_val]
  let el := (RingHom.fst (ZMod p) (ZMod m)).comp e.toRingHom
  let er := (RingHom.snd (ZMod p) (ZMod m)).comp e.toRingHom
  have elx : el x=w := by
    change (e (e.symm y)).1=w
    rw [e.apply_symm_apply]
  have erx : er x=1 := by
    change (e (e.symm y)).2=1
    rw [e.apply_symm_apply]
  have ep : (a:ZMod p)=w := (map_intCast el a).symm.trans ((congrArg el ax).trans elx)
  have em : (a:ZMod m)=1 := (map_intCast er a).symm.trans ((congrArg er ax).trans erx)
  have jl : jacobiSym a p = -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym]
    change quadraticChar (ZMod p) (a:ZMod p) = -1
    rw [ep,hw]
  have jr : jacobiSym a m = 1 := by
    rw [jacobi_congr (m:=m) (b:=1) (by simp only [Int.cast_one]; exact em),jacobiSym.one_left]
  intro total
  have mem : u∈liars (p*m) := by rw [total]; exact Subgroup.mem_top _
  have val := (mem_liars _ u).mp mem
  rw [ux,←ax,jacobiMap_int,jacobiSym.mul_right' a pr.ne_zero (by omega),jl,jr,mul_one,Int.cast_neg,Int.cast_one] at val
  have v := congrArg er val
  rw [map_pow,map_intCast,em,one_pow,map_neg,map_one] at v
  exact odd_gt_one_not_neg_one mOdd m1 v

theorem odd_composite {n : ℕ} (n2 : 2<n) (odd : Odd n) (np : ¬n.Prime)
    [NeZero n] : liars n≠⊤ := by
  obtain ⟨p,pr,m,rfl⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
  have m1 : 1<m := by
    have nz : m≠0 := by intro z; simp [z] at n2
    have n1 : m≠1 := by intro z; rw [z,mul_one] at np; exact np pr
    omega
  by_cases rep : p∣m
  · exact repeated pr (by omega) odd rep
  · obtain ⟨po,mo⟩ := Nat.odd_mul.mp odd
    exact simple pr po mo m1 (pr.coprime_iff_not_dvd.mpr rep)

end NativeEulerWitness
