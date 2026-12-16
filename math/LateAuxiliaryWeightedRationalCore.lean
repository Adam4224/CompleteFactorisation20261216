module

public import NativeWeightedRationalPrincipal
public import AuxiliaryOriginalMoment

@[expose] public section

/-! Astra 6.2. The weighted large-sieve and Dirichlet projection terms for
the actual prescribed-tag auxiliary rational populations. -/
noncomputable section
namespace LateAuxiliaryWeightedRationalCore

open Finset Filter Real FifthIncoming FifthOwnRationalPopulation AuxiliaryTaggedPopulation
open AuxiliaryTaggedEnergy AuxiliaryOriginalMoment RationalSampling RationalGridEnergy
open NativeWeightedRationalPoints
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

def weightedCount (q p y M V Q : ℕ) (w : ℕ→ℝ) (t : ℕ×ZMod q) : ℝ :=
  weighted (AuxiliaryTaggedPoints.points q p y M V Q t.1 t.2) w

def projected (q p y M V Q : ℕ) [NeZero q] (w : ℕ→ℝ) (t : ℕ×ZMod q) : ℝ :=
  if h : Q=0 then 0 else
    letI : NeZero Q := ⟨h⟩
    fraction Q q (tagNumerators q y M V p) (keptDen V q p) w (phase q p Q t)

def qPrincipal (q p y M V Q : ℕ) (w : ℕ→ℝ) : ℝ :=
  (tagNumerators q y M V p).card*(∑ b∈keptDen V q p,w b)/
    ((Q.totient:ℝ)*(q.totient:ℝ))

def price (q p y M V : ℕ) (w : ℕ→ℝ) : ℝ :=
  let T := tops M V p*V
  ((M:ℝ)^2+4*Real.pi*(T+1))*(T.size*((tagNumerators q y M V p).card*(∑b∈keptDen V q p,(w b)^2)))

theorem integrated (q p y M V : ℕ) [NeZero q] (mp : 0<M) (pp : 0<p)
    (qp : q=1 ∨ q.Prime) (pc : p.Coprime q)
    (short : max (max p q) (max y V)≤3*M/4) (w : ℕ→ℝ) :
    ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈labels q M Q,
      (weightedCount q p y M V Q w t-projected q p y M V Q w t)^2)≤
      price q p y M V w := by
  let A := tagNumerators q y M V p
  let B := keptDen V q p
  obtain ⟨⟨pM,qM⟩,⟨yM,vM⟩⟩ := (max_le_iff.mp short).imp max_le_iff.mp max_le_iff.mp
  have one (Q : ℕ) (hQ : Q∈fieldPrimes M) (n : ℕ) (n0 : 0<n) (nM : n≤3*M/4) : n.Coprime Q := by
    have f := fieldPrimeData hQ
    exact Nat.Coprime.symm (f.1.coprime_iff_not_dvd.mpr (fun dv=>(not_le.mpr (nM.trans_lt f.2.1))
      (Nat.le_of_dvd n0 dv)))
  have nq := NeZero.pos q
  have numer (k : ℕ) (hk : k∈A) : k∈nums y M V p := by
    obtain ⟨l,sm,_⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨l,sm,by simp⟩
  have denset (b : ℕ) (hb : b∈B) := eraseCoprime qp hb
  have h := NativeWeightedRationalPoints.integrated q p V M (3*M/4) (tops M V p*V) mp pp
    (fieldPrimes M) (offsets M) A B w (fun Q=>labels q M Q)
    (invP p) (fun _=>invP p q) (fun Q=>OriginalRational.unit q Q) (fun Q=>phase q p Q)
    (fun Q hQ=>⟨(fieldPrimeData hQ).1,(fieldPrimeData hQ).2.1.le,(fieldPrimeData hQ).2.2,(one Q hQ q nq qM).symm⟩)
    (fun _ hQ _ hr=>offsetLt hQ hr)
    (fun k hk b hb=>countProduct (numer k hk) (denset b hb).1)
    (fun _ hk=>(tagData pp hk).1)
    (fun b hb=>⟨(denominatorData (denset b hb).1).1,denominatorLe (denset b hb).1⟩)
    (fun _ hQ k hk=>⟨numeratorUnit pp (numer k hk) hQ yM,(tagData pp hk).2.2.2.2⟩)
    (fun Q hQ b hb=>⟨one Q hQ b (denominatorData (denset b hb).1).1.pos
      ((denominatorLe (denset b hb).1).trans vM),(denset b hb).2⟩)
    (fun Q hQ=>OriginalRational.unitVal (one Q hQ q nq qM).symm)
    (fun Q hQ=>inverseCast (one Q hQ p pp pM)) (fun _ _=>inverseCast pc)
    (fun _ _ _ ht=>(mem_product.mp (mem_filter.mp ht).1).1) (fun _ hQ _ ht=>phaseCode hQ ht)
    (fun _ _ _ ht k hk b hb=>stripFit pp (numer k hk) (denset b hb).1
      (mem_product.mp (mem_filter.mp ht).1).1)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro Q hQ
  apply sum_le_sum
  intro t _
  unfold exposure projected
  rw [dif_neg (fieldPrimeData hQ).1.ne_zero,dif_neg (fieldPrimeData hQ).1.ne_zero]
  rfl

theorem principal (grh : CharacterAbel.GRH) : ∃ C : ℝ,0≤C ∧
    ∀ (q p y M V Q : ℕ) [NeZero q] (w : ℕ→ℝ) (t : ℕ×ZMod q),
    0<p → Q∈fieldPrimes M → (∀ b∈keptDen V q p,0≤w b) →
    |projected q p y M V Q w t-qPrincipal q p y M V Q w| ≤
      (∑b∈keptDen V q p,w b)*
        (2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*(tops M V p:ℝ)^(1/2+SmoothPrefixTransfer.loss))/(Q.totient:ℝ) := by
  obtain ⟨C,C0,law⟩ := NativeWeightedRationalPrincipal.fromGRH grh
  refine ⟨C,C0,?_⟩
  intro q p y M V Q instq w t pp hQ w0
  letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
  have lh : (M*V-1)/(16*p)≤tops M V p := by
    apply le_trans (Nat.div_le_div_right (Nat.sub_le (M*V) 1))
    exact Nat.div_le_div_left (Nat.mul_le_mul_right p (by decide : 8≤16)) (Nat.mul_pos (by decide) pp)
  have h := law Q q y ((M*V-1)/(16*p)) (tops M V p) (keptDen V q p) w (phase q p Q t) lh
  have e : (∑b∈keptDen V q p,|w b|)=(∑b∈keptDen V q p,w b) := by
    apply sum_congr rfl
    intro b bm
    exact abs_of_nonneg (w0 b bm)
  simp only [e,ZMod.card_units_eq_totient] at h
  unfold projected
  rw [dif_neg (fieldPrimeData hQ).1.ne_zero]
  have Aeq : SmoothDenominatorMarginal.numerators q y ((M*V-1)/(16*p)) (tops M V p) =
      tagNumerators q y M V p := rfl
  rw [Aeq] at h
  have eq : NativeWeightedRationalPrincipal.reference Q q (tagNumerators q y M V p)
      (keptDen V q p) w=qPrincipal q p y M V Q w := by
    simp only [qPrincipal,NativeWeightedRationalPrincipal.reference,
      NativeWeightedRationalPrincipal.coefficient,div_div,ZMod.card_units_eq_totient]
    ring
  rw [eq] at h
  exact h

end LateAuxiliaryWeightedRationalCore
#print axioms LateAuxiliaryWeightedRationalCore.integrated
#print axioms LateAuxiliaryWeightedRationalCore.principal
