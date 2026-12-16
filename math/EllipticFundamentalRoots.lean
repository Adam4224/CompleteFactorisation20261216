module

public import EllipticDiscriminantHensel
public import EllipticOddDiscriminantRoots
public import EllipticFundamentalDiscriminant

@[expose] public section

/-! Astra 6.2. The actual fundamental discriminant coefficients at each
prime power, including the two distinct quadratic cases at two. -/

noncomputable section
namespace EllipticFundamentalRoots
open EllipticKroneckerRoots EllipticOddDiscriminantRoots EllipticDiscriminantHensel
open EllipticClassNumberGRH
open scoped Classical
set_option maxHeartbeats 5900000
set_option maxRecDepth 9000

private def transportSquare {D : ℤ} {m n : ℕ} (div : n∣m) (x : SquareRoots D m) :
    SquareRoots D n := by
  let f := ZMod.castHom div (ZMod n)
  refine ⟨f x.1,?_⟩
  have eq := congrArg f x.2
  change f (x.1^2)=f (D:ZMod m) at eq
  rw [map_pow,map_intCast] at eq
  exact eq

private theorem squareVal {D : ℤ} {n : ℕ} [NeZero n] (b : SquareRoots D n) :
    ((n:ℕ):ℤ)∣(b.1.val:ℤ)^2-D := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
  push_cast
  rw [ZMod.natCast_zmod_val,b.2,sub_self]

theorem oddRamified {D : ℤ} (disc : D%4=0 ∨ D%4=1)
    (p : ℕ) [Fact p.Prime] (p2 : p≠2) (mod0 : (D:ZMod p)=0)
    (ramifies : ¬(p:ℤ)^2∣D) {k : ℕ} (k2 : 2≤k) :
    Nat.card (ModRoots D (p^k))=0 := by
  have pr : p.Prime := Fact.out
  letI : NeZero (p^2) := ⟨pow_ne_zero _ pr.ne_zero⟩
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pr).mpr (fun e=>p2 e.symm)
  let E := squareEquiv disc (cop.pow_right k)
  letI : IsEmpty (SquareRoots D (p^k)) := ⟨fun b=>by
    let r := transportSquare (pow_dvd_pow p k2) b
    have v := squareVal r
    have cp : ((p:ℕ):ℤ)∣((p^2:ℕ):ℤ) := by exact_mod_cast (dvd_pow_self p (by decide : (2:ℕ)≠0))
    have hit := cp.trans v
    have s := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hit
    push_cast at s
    rw [mod0,sub_zero,sq_eq_zero_iff] at s
    have pD : ((p:ℕ):ℤ)∣(r.1.val:ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by exact_mod_cast s)
    have qD : ((p^2:ℕ):ℤ)∣(r.1.val:ℤ)^2 := by
      simpa only [Nat.cast_pow] using pow_dvd_pow_of_dvd pD 2
    have dd := dvd_sub qD v
    have dp : (p:ℤ)^2∣D := by
      rw [show (r.1.val:ℤ)^2-((r.1.val:ℤ)^2-D)=D by ring,Nat.cast_pow] at dd
      exact dd
    exact ramifies dp⟩
  letI : Fintype (SquareRoots D (p^k)) := Fintype.ofIsEmpty
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_eq_zero]

private theorem twoOddPolynomial {D : ℤ} (odd : D%4=1) (x : ZMod 2) :
    evaluate D x=(constant D:ZMod 2) := by
  have p : parity D=1 := by
    unfold parity
    omega
  rw [evaluate,p,Int.cast_one,one_mul]
  have e : x^2+x=0 := by fin_cases x <;> decide
  rw [e,zero_add]

theorem twoOdd {D : ℤ} (odd : D%4=1) (k : ℕ) (k0 : 0<k) :
    Nat.card (ModRoots D (2^k))=if D%8=1 then 2 else 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have dv : (D:ZMod 2)≠0 := by
    intro d
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp d
    omega
  rw [goodPrimePowers (Or.inr odd) 2 dv k k0]
  have C (v : ℤ) (e : D%8=v) : constant D= -(2*(D/8))+((1-v)/4) := by
    have p : parity D=1 := by unfold parity; omega
    unfold constant
    rw [p,one_pow]
    have h := Int.emod_add_mul_ediv D 8
    rw [e] at h
    omega
  by_cases r : D%8=1
  · rw [if_pos r]
    have cz : (constant D:ZMod 2)=0 := by
      rw [C 1 r]
      push_cast
      rw [show (2:ZMod 2)=0 by decide,zero_mul,neg_zero,zero_add]
    let E : ModRoots D 2 ≃ ZMod 2 :=
      ⟨Subtype.val,fun x=>⟨x,(twoOddPolynomial odd x).trans cz⟩,fun _=>rfl,fun _=>rfl⟩
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,ZMod.card]
  · rw [if_neg r]
    have r5 : D%8=5 := by
      have lo := Int.emod_nonneg D (by decide : (8:ℤ)≠0)
      have _hi := Int.emod_lt_of_pos D (by decide : (0:ℤ)<8)
      omega
    have cz : (constant D:ZMod 2)=1 := by
      rw [C 5 r5]
      push_cast
      rw [show (2:ZMod 2)=0 by decide,zero_mul,neg_zero,zero_add]
      decide
    letI : IsEmpty (ModRoots D 2) := ⟨fun x=>one_ne_zero (cz.symm.trans
        ((twoOddPolynomial odd x.1).symm.trans x.2))⟩
    letI : Fintype (ModRoots D 2) := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]

theorem evenPolynomial (d : ℤ) {R : Type*} [CommRing R] (x : R) :
    evaluate (4*d) x=x^2-(d:R) := by
  have P : parity (4*d)=0 := by unfold parity; omega
  have C : constant (4*d)= -d := by unfold constant; rw [P]; omega
  rw [evaluate,P,C,Int.cast_zero,Int.cast_neg,zero_mul,add_zero,sub_eq_add_neg]

theorem twoRamified (d : ℤ) (r : d%4=2 ∨ d%4=3) (k : ℕ) (k0 : 0<k) :
    Nat.card (ModRoots (4*d) (2^k))=if k=1 then 1 else 0 := by
  by_cases case1 : k=1
  · subst k
    simp only [pow_one,if_true]
    have s (x : ZMod 2) : x^2=x := by fin_cases x <;> rfl
    let E : ModRoots (4*d) 2 ≃ Unit :=
      ⟨fun _=>(),fun _=>⟨(d:ZMod 2),by rw [evenPolynomial,s,sub_self]⟩,
        fun x=>Subtype.ext (by
          have h := x.2
          rw [evenPolynomial,s] at h
          exact (sub_eq_zero.mp h).symm),fun _=>rfl⟩
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_unit]
  · rw [if_neg case1]
    letI : IsEmpty (ModRoots (4*d) (2^k)) := ⟨fun x=>by
      let f := ZMod.castHom (show (4:ℕ)∣2^k from pow_dvd_pow 2 (show 2≤k by omega)) (ZMod 4)
      have rd := congrArg f x.2
      change f (evaluate (4*d) x.1)=f 0 at rd
      rw [eval_map f,map_zero,evenPolynomial] at rd
      have square : (f x.1)^2=(d:ZMod 4) := sub_eq_zero.mp rd
      have v : ((d:ZMod 4).val:ℤ)=d%4 := ZMod.val_intCast d
      have possibilities (z : ZMod 4) : ((z^2).val:ℤ)=0 ∨ ((z^2).val:ℤ)=1 := by
        fin_cases z <;> decide
      have e := possibilities (f x.1)
      rw [square,v] at e
      omega⟩
    letI : Fintype (ModRoots (4*d) (2^k)) := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]

theorem fundamentalCong {D : ℤ} (f : fundamental D) : D%4=0 ∨ D%4=1 := by
  rcases f.2 with odd|⟨d,e,_⟩
  · exact Or.inr odd.1
  · exact Or.inl (by rw [e]; omega)

private theorem oddPrimeNoSquare {D : ℤ} (f : fundamental D) (p : ℕ) (pr : p.Prime)
    (p2 : p≠2) : ¬(p:ℤ)^2∣D := by
  intro h
  have v := Int.natAbs_dvd_natAbs.mpr h
  have eq : ((p:ℤ)^2).natAbs=p^2 := by rw [Int.natAbs_pow]; rfl
  rw [eq] at v
  rcases f.2 with ⟨_,sf⟩|⟨d,dEq,_,sf⟩
  · exact (Nat.squarefree_iff_prime_squarefree.mp sf) p pr (by simpa only [pow_two] using v)
  · rw [dEq,Int.natAbs_mul] at v
    have cp : Nat.Coprime p 2 := (Nat.coprime_primes pr Nat.prime_two).mpr p2
    have cd : Nat.Coprime (p^2) 4 := (cp.pow_left 2).pow_right 2
    have dv : p^2∣d.natAbs := cd.dvd_of_dvd_mul_left v
    exact (Nat.squarefree_iff_prime_squarefree.mp sf) p pr (by simpa only [pow_two] using dv)

def expected (D : ℤ) (p k : ℕ) : ℕ :=
  if k=0 then 1 else
    if primeSymbol D p=1 then 2 else
      if primeSymbol D p=0 ∧ k=1 then 1 else 0

/-- Actual root count at every prime power for a fundamental discriminant. -/
theorem fundamentalCount {D : ℤ} (f : fundamental D) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (ModRoots D (p^k))=expected D p k := by
  by_cases k0 : k=0
  · subst k
    rw [pow_zero,expected,if_pos rfl]
    let E : ModRoots D 1 ≃ Unit :=
      ⟨fun _=>(),fun _=>⟨0,Subsingleton.elim _ _⟩,fun x=>Subtype.ext (Subsingleton.elim _ _),
        fun x=>by cases x;rfl⟩
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_unit]
  by_cases p2 : p=2
  · subst p
    rcases f.2 with ⟨d1,_⟩|⟨d,e,r,_⟩
    · have p : D%2≠0 := by omega
      rw [twoOdd d1 k (Nat.pos_of_ne_zero k0),expected,primeSymbol,if_pos rfl,if_neg k0,if_neg p]
      by_cases core : D%8=1
      · simp [core]
      · have rr : D%8≠7 := by omega
        norm_num [core,rr]
    · have p : D%2=0 := by omega
      rw [show expected D 2 k=if k=1 then 1 else 0 by
        simp [expected,primeSymbol,p,k0]]
      rw [e]
      exact twoRamified d r k (Nat.pos_of_ne_zero k0)
  have pr : p.Prime := Fact.out
  have disc := fundamentalCong f
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pr).mpr (fun e=>p2 e.symm)
  have leg : primeSymbol D p=(quadraticChar (ZMod p) (D:ZMod p):ℚ) := by
    rw [primeSymbol,if_neg p2,←jacobiSym.legendreSym.to_jacobiSym]
    rfl
  by_cases mod0 : (D:ZMod p)=0
  · have sy : primeSymbol D p=0 := by rw [leg,mod0,quadraticChar_zero,Int.cast_zero]
    by_cases k1 : k=1
    · subst k
      rw [pow_one,expected,sy,if_neg (by decide : (1:ℕ)≠0),if_neg (by decide : (0:ℚ)≠1)]
      simpa only [if_pos (by decide : (0:ℚ)=0 ∧ (1:ℕ)=1),if_true,mod0,true_and] using
        (Nat.card_congr (squareEquiv disc cop)).trans (primeRootCard p p2 D)
    · rw [expected,if_neg k0,sy,if_neg (by decide : (0:ℚ)≠1),if_neg (fun a=>k1 a.2)]
      exact oddRamified disc p p2 mod0 (oddPrimeNoSquare f p pr p2) (by omega)
  rw [goodPrimePowers disc p mod0 k (Nat.pos_of_ne_zero k0),
    Nat.card_congr (squareEquiv disc cop),primeRootCard p p2 D,if_neg mod0,expected,if_neg k0]
  by_cases s : IsSquare (D:ZMod p)
  · have S : primeSymbol D p=1 := by rw [leg,(quadraticChar_one_iff_isSquare mod0).mpr s,Int.cast_one]
    simp [s,S]
  · have S : primeSymbol D p= -1 := by rw [leg,quadraticChar_neg_one_iff_not_isSquare.mpr s,Int.cast_neg,Int.cast_one]
    norm_num [s,S]

end EllipticFundamentalRoots

#print axioms EllipticFundamentalRoots.oddRamified
#print axioms EllipticFundamentalRoots.twoOdd
#print axioms EllipticFundamentalRoots.twoRamified
#print axioms EllipticFundamentalRoots.fundamentalCount
