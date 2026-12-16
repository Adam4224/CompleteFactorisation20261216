module

public import LPPFiniteRingUnits
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Astra 6.2. An additive generator bound gives the concrete maximum
number of residue fields of each characteristic, and an elementary
conductor price for rank four and rank two quotient rings. -/
noncomputable section
namespace LPPFiniteRingRank
open LPPFiniteRingUnits
open scoped BigOperators
set_option maxHeartbeats 4500000

variable (A : Type*) [CommRing A]

def Generated (d : ℕ) : Prop :=
  ∃ v : Fin d → A,∀ a : A,∃ c : Fin d → ℤ,(∑ i, c i • v i)=a

abbrev charAt (m : LPPFiniteRingUnits.Max A) := ringChar (Residue A m)

theorem char_prime [Finite A] (m : LPPFiniteRingUnits.Max A) : (charAt A m).Prime :=
  CharP.char_is_prime (Residue A m) _

theorem char_dvd {n : ℕ} (hn : (n:A)=0) (m : LPPFiniteRingUnits.Max A) : charAt A m∣n := by
  have h := congrArg (Ideal.Quotient.mk m.val) hn
  exact ringChar.dvd (by simpa only [map_natCast,map_zero] using h)

abbrev At (l : ℕ) := {m : LPPFiniteRingUnits.Max A // charAt A m=l}

instance (l : ℕ) (m : At A l) : CharP (Residue A m.val) l :=
  ringChar.of_eq m.property

noncomputable instance [Finite A] (l : ℕ) : Fintype (At A l) := Fintype.ofFinite _

def residueProjection (l : ℕ) (x : A) (m : At A l) : Residue A m.val :=
  Ideal.Quotient.mk m.val.val x

theorem projection_surj [Finite A] (l : ℕ) :
    Function.Surjective (residueProjection A l) := by
  intro z
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective (I:=fun m : At A l=>m.val.val)
    (fun x y e=>Ideal.isCoprime_iff_sup_eq.mpr
      (x.val.property.coprime_of_ne y.val.property (fun h=>e (Subtype.ext (Subtype.ext h))))) z
  exact ⟨x,funext hx⟩

theorem sliceCard [Finite A] {l d : ℕ} (prime : l.Prime) (h : Generated A d) :
    Fintype.card (At A l)≤d := by
  classical
  obtain ⟨v,span⟩ := h
  let P := (m : At A l)→Residue A m.val
  let coeff (m : At A l) := ZMod.castHom (dvd_refl l) (Residue A m.val)
  let map (xs : Fin d → ZMod l) : P :=
    fun m=>∑ i,coeff m (xs i)*residueProjection A l (v i) m
  have onto : Function.Surjective map := by
    intro w
    obtain ⟨x,hx⟩ := projection_surj A l w
    obtain ⟨c,hc⟩ := span x
    refine ⟨fun i=>(c i:ZMod l),?_⟩
    funext m
    have h := congrArg (Ideal.Quotient.mk m.val.val) hc
    change (∑ i, coeff m (c i:ZMod l)*Ideal.Quotient.mk m.val.val (v i))=w m
    have h' := congrFun hx m
    rw [←h']
    change (∑ i,coeff m (c i:ZMod l)*Ideal.Quotient.mk m.val.val (v i))=Ideal.Quotient.mk m.val.val x
    rw [←h,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,zsmul_eq_mul,map_intCast]
  letI (m : At A l) : Fintype (Residue A m.val) := Fintype.ofFinite _
  letI : NeZero l := ⟨prime.ne_zero⟩
  have upper := Fintype.card_le_of_surjective map onto
  change Fintype.card ((m : At A l)→Residue A m.val)≤Fintype.card (Fin d→ZMod l) at upper
  rw [Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,ZMod.card] at upper
  have one (m : At A l) : l≤Fintype.card (Residue A m.val) := by
    have he := Fintype.card_le_of_injective (coeff m) (ZMod.castHom_injective (Residue A m.val))
    rwa [ZMod.card] at he
  have low : l^(Fintype.card (At A l))≤∏m : At A l,Fintype.card (Residue A m.val) := by
    rw [←Finset.card_univ,←Finset.prod_const]
    exact Finset.prod_le_prod' (fun m _=>one m)
  exact (pow_right_strictMono₀ prime.one_lt).le_iff_le.mp (low.trans upper)

theorem char_le_card [Finite A] (m : LPPFiniteRingUnits.Max A) :
    charAt A m≤Nat.card (Residue A m) := by
  let l := charAt A m
  letI : NeZero l := ⟨(char_prime A m).ne_zero⟩
  letI : CharP (Residue A m) l := ringChar.charP _
  let cast := ZMod.castHom (dvd_refl l) (Residue A m)
  have h := Nat.card_le_card_of_injective cast (ZMod.castHom_injective (Residue A m))
  rwa [Nat.card_zmod] at h

def fraction : ℝ := (Nat.card Aˣ:ℝ)/Nat.card A

theorem frac_nonneg : 0≤fraction A := by unfold fraction; positivity

theorem frac_pos [Finite A] : 0<fraction A :=
  div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

theorem frac_le_one [Finite A] : fraction A≤1 := by
  unfold fraction
  apply (div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mpr
  simpa only [one_mul] using (show (Nat.card Aˣ:ℝ)≤(Nat.card A:ℝ) by
    exact_mod_cast Nat.card_le_card_of_injective (fun x : Aˣ=>(x:A)) (fun _ _ h=>Units.ext h))

theorem frac_by_primes [Finite A] {n d : ℕ} (hn : 0<n) (annihilate : (n:A)=0)
    (h : Generated A d) :
    (∏ l∈n.primeFactors,(LPPConductorElementary.unitFactor l)^d)≤fraction A := by
  classical
  rw [fraction,exact_ratio]
  let f (m : LPPFiniteRingUnits.Max A) : ℝ := 1-1/(Nat.card (Residue A m):ℝ)
  change _ ≤ ∏ m : LPPFiniteRingUnits.Max A,f m
  rw [←Finset.prod_fiberwise_of_maps_to (s:=Finset.univ) (t:=n.primeFactors)
    (g:=charAt A) (fun m _=>Nat.mem_primeFactors.mpr ⟨char_prime A m,char_dvd A annihilate m,hn.ne'⟩) f]
  apply Finset.prod_le_prod₀
  · intro l hl
    have lo : (2:ℝ)≤l := by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).two_le
    have nn : 0≤LPPConductorElementary.unitFactor l := by
      unfold LPPConductorElementary.unitFactor
      have : (1:ℝ)/l≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    exact pow_nonneg nn _
  · intro l hl
    have prime := Nat.prime_of_mem_primeFactors hl
    let C := LPPConductorElementary.unitFactor l
    have lo : (2:ℝ)≤l := by exact_mod_cast prime.two_le
    have cl : 0≤C ∧ C≤1 := by
      dsimp [C,LPPConductorElementary.unitFactor]
      have upper : (1:ℝ)/l≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact ⟨by linarith,by have := one_div_nonneg.mpr (Nat.cast_nonneg l : (0:ℝ)≤l); linarith⟩
    rw [Finset.prod_subtype (p:=fun m=>charAt A m=l) _ (fun m=>by simp) f]
    change C^d≤∏m : At A l,f m.val
    calc
      _ ≤ C^(Fintype.card (At A l)) := pow_le_pow_of_le_one cl.1 cl.2 (sliceCard A prime h)
      _ = ∏ _m : At A l,C := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _=>cl.1) (fun m _=>by
        have bound : (l:ℝ)≤(Nat.card (Residue A m.val):ℝ) := by
          exact_mod_cast m.property ▸ char_le_card A m.val
        have frac := one_div_le_one_div_of_le (show (0:ℝ)<l by positivity) bound
        exact sub_le_sub_left frac _)

theorem frac_conductor [Finite A] {n d : ℕ} (hn : 0<n) (annihilate : (n:A)=0)
    (h : Generated A d) :
    ((1:ℝ)/(1+2*Real.log n))^d≤fraction A := by
  have p := LPPConductorElementary.actualPrimeProduct hn
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have q := pow_le_pow_left₀ (show (0:ℝ)≤1/(1+2*Real.log n) by
      exact one_div_nonneg.mpr (by linarith only [Real.log_nonneg hnR])) p d
  rw [←Finset.prod_pow] at q
  exact q.trans (frac_by_primes A hn annihilate h)

end LPPFiniteRingRank

set_option linter.hashCommand false in
#print axioms LPPFiniteRingRank.frac_conductor
