module

public import EllipticKroneckerSquareScale
public import EllipticFundamentalRoots
public import EllipticDyadicSquareRoots
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! Astra 6.2. Explicit counts in every actual nonfundamental prime-power
root fibre, with the odd-core dyadic case included. -/

noncomputable section
namespace EllipticKroneckerPowers
open EllipticKroneckerRoots EllipticOddDiscriminantRoots EllipticSquareDividedRoots
open EllipticFundamentalRoots EllipticDyadicSquareRoots EllipticKroneckerSquareScale
open EllipticClassNumberGRH Finset
open scoped Classical
set_option maxHeartbeats 6300000
set_option maxRecDepth 9000

private def castSquareEquiv {D E : ℤ} {n : ℕ} (eq : (D:ZMod n)=(E:ZMod n)) :
    SquareRoots D n ≃ SquareRoots E n :=
  Equiv.subtypeEquivRight (fun x=>by rw [eq])

private theorem modOne (D : ℤ) : Nat.card (SquareRoots D 1)=1 := by
  let E : SquareRoots D 1 ≃ Unit :=
    ⟨fun _=>(),fun _=>⟨0,Subsingleton.elim _ _⟩,fun x=>Subtype.ext (Subsingleton.elim _ _),
      fun _=>rfl⟩
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_unit]

private theorem modPrimeZero (p : ℕ) [Fact p.Prime] : Nat.card (SquareRoots 0 p)=1 := by
  let E : SquareRoots 0 p ≃ Unit :=
    ⟨fun _=>(),fun _=>⟨0,by simp⟩,fun x=>Subtype.ext (by
      have eq : x.1^2=0 := by simpa only [Int.cast_zero] using x.2
      exact (sq_eq_zero_iff.mp eq).symm),fun _=>rfl⟩
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_unit]

theorem zeroCount (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (SquareRoots 0 (p^k))=p^(k/2) := by
  let a := p^(k/2)
  let C := p^(k%2)
  letI : NeZero a := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : NeZero C := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have eq : a^2*C=p^k := by
    dsimp only [a,C]
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have c : Nat.card (SquareRoots 0 C)=1 := by
    have hk : k%2=0 ∨ k%2=1 := by omega
    rcases hk with h|h
    · rw [show C=1 by simp [C,h],modOne]
    · rw [show C=p by simp [C,h],modPrimeZero]
  have h := shiftCard (a:=a) (q:=C) (0:ℤ)
  rw [mul_zero,eq,c,one_mul] at h
  exact h

def shifted (p a k : ℕ) (core : ℕ→ℕ) : ℕ :=
  if k≤2*a then p^(k/2) else p^a*core (k-2*a)

theorem shiftedSquares (p : ℕ) [Fact p.Prime] (D : ℤ) (a k : ℕ) :
    Nat.card (SquareRoots (((p:ℤ)^a)^2*D) (p^k))=
      shifted p a k (fun j=>Nat.card (SquareRoots D (p^j))) := by
  by_cases small : k≤2*a
  · rw [shifted,if_pos small,←zeroCount p k]
    have dvd : p^k∣(p^a)^2 := by rw [←pow_mul]; exact pow_dvd_pow p (by omega)
    have e : ((((p:ℤ)^a)^2:ℤ):ZMod (p^k))=0 := by
      have de := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
      push_cast at de ⊢
      exact de
    refine Nat.card_congr (castSquareEquiv ?_)
    push_cast at e ⊢
    rw [e,zero_mul]
  rw [shifted,if_neg small]
  let A := p^a
  let Q := p^(k-2*a)
  letI : NeZero A := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : NeZero Q := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have M : A^2*Q=p^k := by
    dsimp only [A,Q]
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have h := shiftCard (a:=A) (q:=Q) D
  rw [M] at h
  simpa only [A,Q,Nat.cast_pow] using h.trans (Nat.mul_comm _ _)

def oddCore (D : ℤ) (k : ℕ) : ℕ :=
  if k=0 then 1 else if k=1 then 1 else if k=2 then 2 else if D%8=1 then 4 else 0

theorem oddCoreCount {D : ℤ} (odd : D%4=1) (k : ℕ) :
    Nat.card (SquareRoots D (2^k))=oddCore D k := by
  by_cases k0 : k=0
  · subst k
    simpa only [pow_zero,oddCore,if_true] using modOne D
  by_cases k1 : k=1
  · subst k
    simp only [pow_one,oddCore,one_ne_zero,if_false,if_true]
    have sq (x : ZMod 2) : x^2=x := by fin_cases x <;> rfl
    let E : SquareRoots D 2 ≃ Unit :=
      ⟨fun _=>(),fun _=>⟨(D:ZMod 2),sq _⟩,fun x=>Subtype.ext (by
        have h := x.2
        rw [sq] at h
        exact h.symm),fun _=>rfl⟩
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_unit]
  by_cases k2 : k=2
  · subst k
    have eq : (D:ZMod 4)=1 := by
      apply (ZMod.intCast_eq_intCast_iff' D 1 4).mpr
      exact odd
    have shape (x : ZMod 4) : x^2=(1:ZMod 4) ↔ x=1 ∨ x=3 := by
      fin_cases x
      · change (0:ZMod 4)^2=1 ↔ (0:ZMod 4)=1 ∨ (0:ZMod 4)=3; decide
      · change (1:ZMod 4)^2=1 ↔ (1:ZMod 4)=1 ∨ (1:ZMod 4)=3; decide
      · change (2:ZMod 4)^2=1 ↔ (2:ZMod 4)=1 ∨ (2:ZMod 4)=3; decide
      · change (3:ZMod 4)^2=1 ↔ (3:ZMod 4)=1 ∨ (3:ZMod 4)=3; decide
    let w1 : SquareRoots D 4 := ⟨1,by rw [eq];decide⟩
    let w3 : SquareRoots D 4 := ⟨3,by rw [eq];decide⟩
    have ne : (3:ZMod 4)≠1 := by decide
    let E : SquareRoots D (2^2) ≃ Bool := by
      change SquareRoots D 4 ≃ Bool
      refine ⟨fun x=>if x.1=1 then false else true,fun b=>if b then w3 else w1,?_,?_⟩
      · intro x
        have r : x.1^2=(1:ZMod 4) := x.2.trans eq
        rcases (shape x.1).mp r with h|h
        · have e : w1=x := Subtype.ext h.symm
          simpa [h] using e
        · have e : w3=x := Subtype.ext h.symm
          simpa [h,ne] using e
      · intro b
        cases b <;> simp [w1,w3,ne]
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_bool]
    norm_num [oddCore]
  rw [oddCore,if_neg k0,if_neg k1,if_neg k2]
  have k3 : 3≤k := by omega
  by_cases r : D%8=1
  · rw [if_pos r]
    exact splitCore r k3
  · have d5 : D%8=5 := by omega
    rw [if_neg r]
    exact inertCore d5 k3

private def evenRoots (d : ℤ) (n : ℕ) : ModRoots (4*d) n ≃ SquareRoots d n :=
  Equiv.subtypeEquivRight (fun _=>by rw [evenPolynomial,sub_eq_zero])

def modelCounts (D : ℤ) (p a k : ℕ) : ℕ :=
  if p=2 ∧ D%2≠0 ∧ 0<a then shifted 2 (a-1) k (oddCore D)
  else shifted p a k (expected D p)

theorem atPower {D : ℤ} (fd : fundamental D) (p : ℕ) [Fact p.Prime] (a k : ℕ) :
    Nat.card (ModRoots (D*((p:ℤ)^a)^2) (p^k))=modelCounts D p a k := by
  let v := (p:ℤ)^a
  have eD : D*v^2=D*((p^a:ℕ):ℤ)^2 := by push_cast; rfl
  have cd : (D*v^2)%4=0 ∨ (D*v^2)%4=1 := by rw [eD]; exact scaledCong (fundamentalCong fd) (p^a)
  by_cases p2 : p=2
  · subst p
    by_cases d0 : D%2=0
    · have b : ∃ d : ℤ,D=4*d := by
        rcases fd.2 with odd|⟨d,e,_⟩
        · omega
        · exact ⟨d,e⟩
      obtain ⟨d,e⟩ := b
      have id : D*v^2=4*(d*v^2) := by rw [e]; ring
      change Nat.card (ModRoots (D*v^2) (2^k))=modelCounts D 2 a k
      rw [id,Nat.card_congr (evenRoots (d*v^2) (2^k))]
      have eq : d*v^2=((2:ℤ)^a)^2*d := by dsimp [v];ring
      rw [eq]
      have hx : Nat.card (SquareRoots (((2:ℤ)^a)^2*d) ((2:ℕ)^k))=
          shifted 2 a k (fun j=>Nat.card (SquareRoots d ((2:ℕ)^j))) := by
        simpa only [Nat.cast_ofNat] using shiftedSquares 2 d a k
      rw [hx]
      have pred (j : ℕ) : Nat.card (SquareRoots d (2^j))=expected D 2 j := by
        rw [←Nat.card_congr (evenRoots d (2^j)),←e]
        exact fundamentalCount fd 2 j
      simp_rw [pred]
      simp [modelCounts,d0]
    by_cases a0 : a=0
    · subst a
      by_cases h : k=0
      · have e := fundamentalCount fd 2 0
        simpa [modelCounts,shifted,expected,h] using e
      · simp [modelCounts,shifted,expected,fundamentalCount fd 2 k,h]
    have d1 : D%4=1 := by
      rcases fd.2 with odd|⟨d,e,_⟩
      · exact odd.1
      · exact (d0 (by rw [e]; omega)).elim
    have ex : a-1+1=a := Nat.sub_add_cancel (by omega)
    have pe : (2:ℤ)^a=(2:ℤ)^(a-1)*2 := by rw [←pow_succ,ex]
    have id : D*((2:ℤ)^a)^2=4*(((2:ℤ)^(a-1))^2*D) := by rw [pe]; ring
    change Nat.card (ModRoots (D*((2:ℤ)^a)^2) ((2:ℕ)^k))=modelCounts D 2 a k
    rw [id,Nat.card_congr (evenRoots _ (2^k))]
    have hx : Nat.card (SquareRoots (((2:ℤ)^(a-1))^2*D) ((2:ℕ)^k))=
        shifted 2 (a-1) k (fun j=>Nat.card (SquareRoots D ((2:ℕ)^j))) := by
      simpa only [Nat.cast_ofNat] using shiftedSquares 2 D (a-1) k
    rw [hx]
    simp_rw [oddCoreCount d1]
    simp [modelCounts,d0,Nat.pos_of_ne_zero a0]
  have cop : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr (fun e=>p2 e.symm)
  change Nat.card (ModRoots (D*v^2) (p^k))=modelCounts D p a k
  rw [Nat.card_congr (squareEquiv cd (cop.pow_right k)),mul_comm D,shiftedSquares]
  have E (j : ℕ) : Nat.card (SquareRoots D (p^j))=expected D p j := by
    rw [←Nat.card_congr (squareEquiv (fundamentalCong fd) (cop.pow_right j))]
    exact fundamentalCount fd p j
  simp_rw [E]
  simp [modelCounts,p2]

theorem factorOut (p f : ℕ) [Fact p.Prime] (f0 : 0<f) :
    ∃ u : ℕ, u.Coprime p ∧ f=p^(f.factorization p)*u := by
  have pr : p.Prime := Fact.out
  let a := f.factorization p
  have pow : p^a∣f := (pr.pow_dvd_iff_le_factorization f0.ne').mpr le_rfl
  obtain ⟨u,e⟩ := pow
  refine ⟨u,Nat.coprime_comm.mp (pr.coprime_iff_not_dvd.mpr ?_),e⟩
  intro q
  obtain ⟨b,w⟩ := q
  have dv : p^(a+1)∣f := by
    refine ⟨b,?_⟩
    rw [e,w,pow_succ,mul_assoc]
  have va := (pr.pow_dvd_iff_le_factorization f0.ne').mp dv
  dsimp only [a] at va
  omega

theorem allPowers {D : ℤ} (fd : fundamental D) {f : ℕ} (f0 : 0<f)
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (ModRoots (D*(f:ℤ)^2) (p^k))=modelCounts D p (f.factorization p) k := by
  obtain ⟨u,cop,e⟩ := factorOut p f f0
  let a := f.factorization p
  have eq : D*(f:ℤ)^2=(D*((p:ℤ)^a)^2)*(u:ℤ)^2 := by
    have v : (f:ℤ)=(p:ℤ)^a*u := by exact_mod_cast e
    rw [v]
    ring
  have fD : (D*((p:ℤ)^a)^2)%4=0 ∨ (D*((p:ℤ)^a)^2)%4=1 := by
    have e' : ((p:ℤ)^a)=((p^a:ℕ):ℤ) := by push_cast; rfl
    rw [e']
    exact scaledCong (fundamentalCong fd) (p^a)
  rw [eq,offConductor fD cop k,atPower fd]

end EllipticKroneckerPowers

#print axioms EllipticKroneckerPowers.shiftedSquares
#print axioms EllipticKroneckerPowers.oddCoreCount
#print axioms EllipticKroneckerPowers.allPowers
