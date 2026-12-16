module

public import EllipticEpsteinTarget
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section

/-! Astra 6.2. The fundamental discriminant decomposition and the local
primitive character at every odd prime are explicit arithmetic. -/

noncomputable section
namespace EllipticFundamentalDiscriminant
open EllipticClassNumberGRH EllipticEpsteinTarget EllipticEpsteinEuler CharacterPhases
open scoped Classical
set_option maxHeartbeats 3800000

theorem squarePart (n : ℕ) (n0 : 0<n) :
    ∃ a b : ℕ,0<a ∧ 0<b ∧ Squarefree a ∧ n=a*b^2 := by
  induction n using Nat.strong_induction_on with
  | ind n IH =>
    by_cases sf : Squarefree n
    · exact ⟨n,1,n0,by decide,sf,by simp⟩
    have ex : ∃ q : ℕ,q.Prime ∧ q*q∣n := by
      rw [Nat.squarefree_iff_prime_squarefree] at sf
      push_neg at sf
      exact sf
    obtain ⟨q,pr,k,eq⟩ := ex
    have k0 : 0<k := by
      by_contra! h
      have hz : k=0 := by omega
      rw [hz,mul_zero] at eq
      omega
    have qq : 1<q*q := by nlinarith only [pr.two_le,sq_nonneg ((q:ℤ)-2)]
    have small : k<n := by
      calc
        _ = 1*k := (one_mul k).symm
        _ < (q*q)*k := Nat.mul_lt_mul_of_pos_right qq k0
        _ = _ := eq.symm
    obtain ⟨a,b,ap,bp,asf,be⟩ := IH k small k0
    refine ⟨a,b*q,ap,Nat.mul_pos bp pr.pos,asf,?_⟩
    rw [eq,be]
    ring

private theorem signedPart (Δ : ℤ) (neg : Δ<0) :
    ∃ (d : ℤ) (b : ℕ),d<0 ∧ 0<b ∧ Squarefree d.natAbs ∧ Δ=d*(b:ℤ)^2 := by
  have ap := Int.natAbs_pos.mpr neg.ne
  obtain ⟨a,b,a0,b0,sf,e⟩ := squarePart Δ.natAbs ap
  let d := -(a:ℤ)
  have ha : (0:ℤ)<a := by exact_mod_cast a0
  have d0 : d<0 := neg_neg_of_pos ha
  have cast : (Δ.natAbs:ℤ)=(a:ℤ)*(b:ℤ)^2 := by exact_mod_cast e
  have abs := Int.natCast_natAbs Δ
  rw [abs_of_neg neg] at abs
  exact ⟨d,b,d0,b0,by simpa [d] using sf,by dsimp [d]; nlinarith only [cast,abs]⟩

private theorem oddSquare {b : ℤ} (odd : b%2≠0) : b^2%4=1 := by
  rw [pow_two,Int.mul_emod]
  have l : 0≤b%4 := Int.emod_nonneg _ (by decide)
  have h : b%4<4 := Int.emod_lt_of_pos _ (by decide)
  have cast : (b%4)%2=b%2 := Int.emod_emod_of_dvd b (by decide)
  interval_cases b%4 <;> norm_num at * <;> omega

theorem decomposition (Δ : ℤ) (neg : Δ<0) (cong : Δ%4=0 ∨ Δ%4=1) :
    ∃ (D : ℤ) (f : ℕ),fundamental D ∧ 0<f ∧ Δ=D*(f:ℤ)^2 := by
  obtain ⟨d,b,d0,b0,sf,eq⟩ := signedPart Δ neg
  by_cases good : d%4=1
  · exact ⟨d,b,⟨d0,Or.inl ⟨good,sf⟩⟩,b0,eq⟩
  have nz : d%4≠0 := by
    intro z
    have div : (4:ℤ)∣d := by omega
    have nd : (4:ℕ)∣d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr div
    exact (Nat.squarefree_iff_prime_squarefree.mp sf) 2 Nat.prime_two nd
  have lo := Int.emod_nonneg d (by decide : (4:ℤ)≠0)
  have _hi := Int.emod_lt_of_pos d (by decide : (0:ℤ)<4)
  have dMod : d%4=2 ∨ d%4=3 := by omega
  have ev : (b:ℤ)%2=0 := by
    by_contra x
    have square := oddSquare x
    have c : Δ%4=d%4 := by
      rw [eq,Int.mul_emod,square,mul_one,Int.emod_emod]
    omega
  have cev : b%2=0 := by exact_mod_cast ev
  let f := b/2
  have size : b=2*f := by
    have n := Nat.mod_add_div b 2
    rw [cev,zero_add] at n
    exact n.symm
  have f0 : 0<f := by omega
  have ef : (b:ℤ)=2*(f:ℤ) := by exact_mod_cast size
  refine ⟨4*d,f,⟨by omega,Or.inr ⟨d,rfl,dMod,sf⟩⟩,f0,?_⟩
  rw [eq,ef]
  ring

/-- A local prime-power theorem needs only the already decomposed fundamental
discriminant and conductor. The native decomposition supplies all inputs. -/
def FundamentalPrimePowers : Prop :=
  ∀ (D : ℤ) (f : ℕ),fundamental D → 0<f →
    ∃ χ : Character D.natAbs,χ≠1 ∧ DirichletCharacter.IsPrimitive χ ∧
      (∀ l : ℕ,l.Prime → χ (l:ZMod D.natAbs)=(primeSymbol D l:ℂ)) ∧
      Nonempty (LocalFactors (D*(f:ℤ)^2) f χ)

theorem lawFromDecomposition (powers : FundamentalPrimePowers) : PrimePowerLaw := by
  intro Δ neg cong
  obtain ⟨D,f,Df,f0,e⟩ := decomposition Δ neg cong
  refine ⟨D,f,Df,f0,e,?_⟩
  rw [e]
  exact powers D f Df f0

def primeCharacter (p : ℕ) [Fact p.Prime] : Character p where
  toFun a := (quadraticChar (ZMod p) a:ℂ)
  map_one' := by change (quadraticChar (ZMod p) 1:ℂ)=1; rw [map_one]; norm_num
  map_mul' a b := by
    change (quadraticChar (ZMod p) (a*b):ℂ)=(quadraticChar (ZMod p) a:ℂ)*(quadraticChar (ZMod p) b:ℂ)
    rw [map_mul,Int.cast_mul]
  map_nonunit' a h := by
    change (quadraticChar (ZMod p) a:ℂ)=0
    rw [(quadraticChar (ZMod p)).map_nonunit h,Int.cast_zero]

theorem primeNonprincipal (p : ℕ) [Fact p.Prime] (p2 : p≠2) : primeCharacter p≠1 := by
  have r : ringChar (ZMod p)≠2 := by simpa only [ZMod.ringChar_zmod_n] using p2
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one r
  have a0 : a≠0 := by
    intro z
    rw [z,quadraticChar_zero] at ha
    omega
  have h1 : (primeCharacter p) a= -1 := by change (quadraticChar (ZMod p) a:ℂ)= -1; rw [ha,Int.cast_neg,Int.cast_one]
  intro C
  have e : (primeCharacter p) a=1 := by rw [C]; exact MulChar.one_apply (Ne.isUnit a0)
  rw [e] at h1
  norm_num at h1

theorem primePrimitive (p : ℕ) [Fact p.Prime] (p2 : p≠2) :
    DirichletCharacter.IsPrimitive (primeCharacter p) := by
  have prime : p.Prime := Fact.out
  have d := DirichletCharacter.conductor_dvd_level (primeCharacter p)
  rcases (Nat.dvd_prime prime).mp d with h|h
  · letI : NeZero p := ⟨prime.ne_zero⟩
    have e := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ:=primeCharacter p)).mpr h
    exact (primeNonprincipal p p2 e).elim
  · exact h

end EllipticFundamentalDiscriminant

#print axioms EllipticFundamentalDiscriminant.decomposition
#print axioms EllipticFundamentalDiscriminant.lawFromDecomposition
#print axioms EllipticFundamentalDiscriminant.primePrimitive
