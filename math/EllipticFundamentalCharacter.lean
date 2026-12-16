module

public import EllipticJacobiCharacter

@[expose] public section

/-! Astra 6.2. The actual primitive character of every negative fundamental
discriminant and its exact values at all primes. -/

noncomputable section
namespace EllipticFundamentalCharacter
open CharacterPhases EllipticCharacterCRT EllipticJacobiCharacter
open EllipticClassNumberGRH EllipticKroneckerEulerLaws ZMod
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 10000

def product {m n : ℕ} (χ : Character m) (ψ : Character n) : Character (m*n) :=
  DirichletCharacter.changeLevel (dvd_mul_right m n) χ *
    DirichletCharacter.changeLevel (dvd_mul_left n m) ψ

theorem productEval {m n : ℕ} (χ : Character m) (ψ : Character n) (a : ℕ) :
    product χ ψ (a:ZMod (m*n))=χ (a:ZMod m)*ψ (a:ZMod n) := by
  by_cases h : a.Coprime (m*n)
  · let u := ((ZMod.isUnit_iff_coprime a (m*n)).mpr h).unit
    have he : (u:ZMod (m*n))=a := ((ZMod.isUnit_iff_coprime a (m*n)).mpr h).unit_spec
    rw [←he,product,MulChar.mul_apply]
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd,DirichletCharacter.changeLevel_eq_cast_of_dvd]
    change χ (ZMod.castHom (dvd_mul_right m n) (ZMod m) u.1) *
      ψ (ZMod.castHom (dvd_mul_left n m) (ZMod n) u.1)=_
    have left : ZMod.castHom (dvd_mul_right m n) (ZMod m) u.1=(a:ZMod m) :=
      he.symm ▸ map_natCast (ZMod.castHom (dvd_mul_right m n) (ZMod m)) a
    have right : ZMod.castHom (dvd_mul_left n m) (ZMod n) u.1=(a:ZMod n) :=
      he.symm ▸ map_natCast (ZMod.castHom (dvd_mul_left n m) (ZMod n)) a
    rw [left,right]
  have notU := fun u => h ((ZMod.isUnit_iff_coprime a (m*n)).mp u)
  rw [(product χ ψ).map_nonunit notU]
  by_cases hm : a.Coprime m
  · have hn : ¬a.Coprime n := fun hn=>h (Nat.coprime_mul_iff_right.mpr ⟨hm,hn⟩)
    rw [ψ.map_nonunit (fun u=>hn ((ZMod.isUnit_iff_coprime a n).mp u)),mul_zero]
  · rw [χ.map_nonunit (fun u=>hm ((ZMod.isUnit_iff_coprime a m).mp u)),zero_mul]

def Realizes (D : ℤ) (n : ℕ) : Prop :=
  ∃ χ : Character n,χ≠1 ∧ DirichletCharacter.IsPrimitive χ ∧
    ∀ p : ℕ,p.Prime → χ (p:ZMod n)=(primeSymbol D p:ℂ)

private theorem nonprincipal {n : ℕ} {χ : Character n} (n1 : 1<n) (pr : DirichletCharacter.IsPrimitive χ) :
    χ≠1 := by
  intro eq
  letI : NeZero n := ⟨by omega⟩
  have e := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ:=χ)).mp eq
  rw [show χ.conductor=n from pr] at e
  omega

private theorem oddSwap {n p : ℕ} (n3 : n%4=3) (pOdd : Odd p) :
    jacobiSym (p:ℤ) n=jacobiSym (-(n:ℤ)) p := by
  have nOdd : n%2=1 := by omega
  have eq := jacobiSym.quadratic_reciprocity_if (a:=p) (b:=n) (Nat.odd_iff.mp pOdd) nOdd
  rw [jacobiSym.neg _ pOdd]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp pOdd) with p1|p3
  · rw [χ₄_nat_one_mod_four p1,one_mul]
    simpa [p1,n3] using eq.symm
  · rw [χ₄_nat_three_mod_four p3,neg_one_mul]
    simpa [p3,n3] using eq.symm

private theorem symbolOddTwo {n : ℕ} (n3 : n%4=3) :
    (jacobiSym (2:ℤ) n:ℂ)=(primeSymbol (-(n:ℤ)) 2:ℂ) := by
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  have odd' : (-(n:ℤ))%2≠0 := by omega
  have ee : ((-(n:ℤ))%8=1 ∨ (-(n:ℤ))%8=7) ↔ n%8=1 ∨ n%8=7 := by omega
  rw [jacobiSym.at_two odd,χ₈_nat_eq_if_mod_eight,if_neg (by omega : n%2≠0)]
  simp only [primeSymbol,if_pos rfl,if_neg odd',ee]
  split <;> push_cast <;> rfl

theorem oddFundamental (n : ℕ) [NeZero n] (sq : Squarefree n) (n3 : n%4=3) :
    Realizes (-(n:ℤ)) n := by
  have n1 : 1<n := by omega
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  have pr := jacobiPrimitive n sq odd
  refine ⟨jacobiCharacter n,nonprincipal n1 pr,pr,?_⟩
  intro p pp
  rw [atNat]
  by_cases p2 : p=2
  · subst p
    norm_num only [Nat.cast_ofNat]
    exact symbolOddTwo n3
  have po := pp.odd_of_ne_two p2
  rw [oddSwap n3 po,primeSymbol,if_neg p2]
  push_cast
  rfl

private theorem oddOfPrime {p : ℕ} (pp : p.Prime) (p2 : p≠2) : Odd p :=
  pp.odd_of_ne_two p2

private theorem stripFour (x : ℤ) {p : ℕ} (po : Odd p) :
    jacobiSym (4*x) p=jacobiSym x p := by
  have a := jacobiSym.div_four_left (a:=4*x) (b:=p) (by omega) (Nat.odd_iff.mp po)
  rw [show 4*x/4=x by omega] at a
  exact a.symm

private theorem evenFourTwo : evenFour (2:ZMod 4)=0 := by
  exact evenFour.map_nonunit (fun h=>by
    exact (by decide : ¬Nat.Coprime 2 4) ((ZMod.isUnit_iff_coprime 2 4).mp h))

private theorem evenEightTwo (b : Bool) : evenEight b (2:ZMod 8)=0 := by
  exact (evenEight b).map_nonunit (fun h=>by
    exact (by decide : ¬Nat.Coprime 2 8) ((ZMod.isUnit_iff_coprime 2 8).mp h))

private theorem coprimeFour {n : ℕ} (odd : Odd n) : Nat.Coprime 4 n := by
  rw [show (4:ℕ)=2^2 by decide,Nat.coprime_pow_left_iff (by decide : 0<(2:ℕ))]
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  exact fun h=>by have t := Nat.odd_iff.mp odd; omega

private theorem coprimeEight {n : ℕ} (odd : Odd n) : Nat.Coprime 8 n := by
  rw [show (8:ℕ)=2^3 by decide,Nat.coprime_pow_left_iff (by decide : 0<(3:ℕ))]
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  exact fun h=>by have t := Nat.odd_iff.mp odd; omega

theorem fourFundamental (n : ℕ) [NeZero n] (sq : Squarefree n) (n1 : n%4=1) :
    Realizes (4*(-(n:ℤ))) (4*n) := by
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  have cp := coprimeFour odd
  let χ := product evenFour (jacobiCharacter n)
  have pr : DirichletCharacter.IsPrimitive χ := productPrimitive cp evenFourPrimitive (jacobiPrimitive n sq odd)
  have size : 1<4*n := by omega
  refine ⟨χ,nonprincipal size pr,pr,?_⟩
  intro p pp
  show product evenFour (jacobiCharacter n) (p:ZMod (4*n))=_
  rw [productEval]
  by_cases p2 : p=2
  · subst p
    simp only [Nat.cast_ofNat,evenFourTwo,zero_mul,primeSymbol,if_pos rfl,
      if_pos (by omega : (4*(-(n:ℤ)))%2=0),if_true,Rat.cast_zero]
  have po := oddOfPrime pp p2
  rw [atNat,primeSymbol,if_neg p2,stripFour _ po,jacobiSym.neg _ po]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' po n1]
  change (χ₄ (p:ZMod 4):ℂ)*(jacobiSym (n:ℤ) p:ℂ)=_
  push_cast
  rfl

private theorem eightSymbol {n p : ℕ} (odd : Odd n) (po : Odd p) :
    (if n%4=1 then χ₈' (p:ZMod 8) else χ₈ (p:ZMod 8)) *
      jacobiSym (p:ℤ) n=jacobiSym (4*((-2:ℤ)*(n:ℤ))) p := by
  rw [stripFour _ po,jacobiSym.mul_left,jacobiSym.at_neg_two po]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp odd) with n1|n3
  · rw [if_pos n1,jacobiSym.quadratic_reciprocity_one_mod_four' po n1]
  · rw [if_neg (by omega : n%4≠1),oddSwap n3 po,jacobiSym.neg _ po]
    have E := χ₈'_int_eq_χ₄_mul_χ₈ (p:ℤ)
    simp only [Int.cast_natCast] at E
    rw [E]
    ring

theorem eightFundamental (n : ℕ) [NeZero n] (sq : Squarefree n) (odd : Odd n) :
    Realizes (4*((-2:ℤ)*(n:ℤ))) (8*n) := by
  let b : Bool := decide (n%4=1)
  have cp := coprimeEight odd
  let χ := product (evenEight b) (jacobiCharacter n)
  have pr : DirichletCharacter.IsPrimitive χ := productPrimitive cp (evenEightPrimitive b) (jacobiPrimitive n sq odd)
  have size : 1<8*n := by have np := Nat.pos_of_ne_zero (NeZero.ne n); omega
  refine ⟨χ,nonprincipal size pr,pr,?_⟩
  intro p pp
  show product (evenEight b) (jacobiCharacter n) (p:ZMod (8*n))=_
  rw [productEval]
  by_cases p2 : p=2
  · subst p
    simp only [Nat.cast_ofNat,evenEightTwo,zero_mul,primeSymbol,if_pos rfl,
      if_pos (by omega : (4*((-2:ℤ)*(n:ℤ)))%2=0),if_true,Rat.cast_zero]
  have po := oddOfPrime pp p2
  rw [atNat,primeSymbol,if_neg p2]
  have ev : evenEight b (p:ZMod 8)=(if n%4=1 then χ₈' (p:ZMod 8) else χ₈ (p:ZMod 8):ℤ) := by
    by_cases e : n%4=1 <;> simp [b,evenEight,fromInt,e]
  rw [ev]
  rw [←Int.cast_mul]
  simpa only [Rat.cast_intCast] using
    congrArg (fun z : ℤ => (z:ℂ)) (eightSymbol odd po)

theorem nativeCharacters : FundamentalCharacterLaw := by
  intro D h
  show Realizes D D.natAbs
  rcases h with ⟨neg,⟨d1,sq⟩ | ⟨d,rfl,dMod,sq⟩⟩
  · let n := D.natAbs
    have n0 : n≠0 := (Int.natAbs_pos.mpr neg.ne).ne'
    letI : NeZero n := ⟨n0⟩
    have s := Int.natCast_natAbs D
    rw [abs_of_neg neg] at s
    have t : D= -(n:ℤ) := by omega
    have n3 : n%4=3 := by omega
    change Realizes D n
    rw [t]
    exact oddFundamental n sq n3
  · have neg' : d<0 := by omega
    let a := d.natAbs
    have a0 : 0<a := Int.natAbs_pos.mpr neg'.ne
    have s := Int.natCast_natAbs d
    rw [abs_of_neg neg'] at s
    have t : d= -(a:ℤ) := by omega
    have absEq : (4*d).natAbs=4*a := by rw [Int.natAbs_mul]; rfl
    rcases dMod with d2|d3
    · let n := a/2
      have eq : a=2*n := by dsimp only [n]; omega
      have n0 : n≠0 := by omega
      letI : NeZero n := ⟨n0⟩
      have odd : Odd n := Nat.odd_iff.mpr (by omega)
      have div : n∣a := ⟨2,by omega⟩
      have sfn : Squarefree n := sq.squarefree_of_dvd div
      have K : d=(-2:ℤ)*(n:ℤ) := by omega
      rw [absEq,eq,K,show 4*(2*n)=8*n by omega]
      exact eightFundamental n sfn odd
    · letI : NeZero a := ⟨a0.ne'⟩
      have a1 : a%4=1 := by omega
      rw [absEq,t]
      exact fourFundamental a sq a1

end EllipticFundamentalCharacter

#print axioms EllipticFundamentalCharacter.oddFundamental
#print axioms EllipticFundamentalCharacter.fourFundamental
#print axioms EllipticFundamentalCharacter.eightFundamental
#print axioms EllipticFundamentalCharacter.nativeCharacters
