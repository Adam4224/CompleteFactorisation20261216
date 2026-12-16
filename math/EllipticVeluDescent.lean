module

public import EllipticFrobeniusGroup
public import EllipticQuotientOrder

@[expose] public section

/-! Astra 6.2. Vélu's explicit finite sums on the actual stable kernel
have ground-field coefficients and commute with the actual Frobenius
at every point. The coefficient law includes the two-torsion terms. -/
noncomputable section
namespace EllipticVeluDescent
open GuardedEllipticArithmetic WeierstrassCurve.Affine
open EllipticFrobeniusGroup EllipticAffineFrobeniusPoints
open Finset
open scoped Classical BigOperators WeierstrassCurve.Affine
set_option autoImplicit false
set_option maxHeartbeats 8300000
set_option maxRecDepth 12000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p}

abbrev Points (K : Type*) [Field K] [Algebra (ZMod p) K] (a b : ZMod p) :=
  (baseChanged K a b).toAffine.Point

abbrev Stable (G : AddSubgroup (Points K a b)) :=
  ∀ P : Points K a b,P∈G → frob K a b P∈G

def permutation (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G) : Equiv.Perm G := by
  let f : G → G := fun x=>⟨frob K a b x.1,stable x.1 x.2⟩
  apply Equiv.ofBijective f
  apply Finite.injective_iff_bijective.mp
  intro P Q e
  apply Subtype.ext
  exact Point.map_injective (W' := (model a b).toAffine) (power (p:=p) K) (congrArg Subtype.val e)

private theorem permutation_val (G : AddSubgroup (Points K a b)) [Finite G]
    (stable : Stable G) (Q : G) : (permutation G stable Q).1 = frob K a b Q.1 := rfl

theorem membership (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
    (P : Points K a b) : frob K a b P∈G ↔ P∈G := by
  refine ⟨?_,stable P⟩
  intro h
  obtain ⟨Q,hq⟩ := (permutation G stable).surjective ⟨frob K a b P,h⟩
  have e : frob K a b Q.1=frob K a b P := by
    simpa only [permutation_val] using congrArg Subtype.val hq
  have eq := Point.map_injective (W' := (model a b).toAffine) (power (p:=p) K) e
  exact eq ▸ Q.2

def xCoord : RawPoint K → K
  | .infinity => 0
  | .affine x _ => x

def yCoord : RawPoint K → K
  | .infinity => 0
  | .affine _ y => y

def tWeight (A : K) : RawPoint K → K
  | .infinity => 0
  | .affine x _ => 3*x^2+A

def wWeight (A B : K) : RawPoint K → K
  | .infinity => 0
  | .affine x _ => 5*x^3+3*A*x+2*B

abbrev ObeysFrobenius (K : Type*) [Field K] [Algebra (ZMod p) K] (h : RawPoint K→K) :=
  ∀ v : RawPoint K,h (v.map (fun z=>z^p))=power (p:=p) K (h v)

theorem xObeys : ObeysFrobenius (p:=p) K xCoord := by
  intro P
  cases P
  · exact (map_zero (power (p:=p) K)).symm
  · rfl

theorem yObeys : ObeysFrobenius (p:=p) K yCoord := by
  intro P
  cases P
  · exact (map_zero (power (p:=p) K)).symm
  · rfl

theorem tObeys (a : ZMod p) : ObeysFrobenius (p:=p) K (tWeight (algebraMap (ZMod p) K a)) := by
  intro P
  cases P
  · exact (map_zero (power (p:=p) K)).symm
  · simp only [tWeight,RawPoint.map,map_add,map_mul,map_pow,map_ofNat,AlgHom.commutes]
    rfl

theorem wObeys (a b : ZMod p) :
    ObeysFrobenius (p:=p) K (wWeight (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)) := by
  intro P
  cases P
  · exact (map_zero (power (p:=p) K)).symm
  · simp only [wWeight,RawPoint.map,map_add,map_mul,map_pow,map_ofNat,AlgHom.commutes]
    rfl

local instance finiteFintype (G : AddSubgroup (Points K a b)) [Finite G] : Fintype G :=
  Fintype.ofFinite G

theorem sumFixed (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
    (h : RawPoint K→K) (obeys : ObeysFrobenius (p:=p) K h) :
    power (p:=p) K (∑ Q : G,h (coordinates Q.1))=∑ Q : G,h (coordinates Q.1) := by
  rw [map_sum]
  calc
    _ = ∑ Q : G,h (coordinates ((permutation G stable Q).1)) := by
      apply sum_congr rfl
      intro Q _
      rw [permutation_val]
      change power (p:=p) K (h (coordinates Q.1))=h (coordinates (frob K a b Q.1))
      rw [frobCoordinates,obeys]
    _ = _ := Equiv.sum_comp (permutation G stable) (fun Q => h (coordinates Q.1))

def coefficients (G : AddSubgroup (Points K a b)) [Finite G] : K×K :=
  let A := algebraMap (ZMod p) K a
  let B := algebraMap (ZMod p) K b
  (A-5*(∑ Q : G,tWeight A (coordinates Q.1)),
    B-7*(∑ Q : G,wWeight A B (coordinates Q.1)))

theorem coefficientsFixed (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G) :
    (power (p:=p) K (coefficients G).1=(coefficients G).1) ∧
    (power (p:=p) K (coefficients G).2=(coefficients G).2) := by
  constructor
  · simp only [coefficients,map_sub,map_mul,map_ofNat,AlgHom.commutes,sumFixed G stable _ (tObeys a)]
  · simp only [coefficients,map_sub,map_mul,map_ofNat,AlgHom.commutes,sumFixed G stable _ (wObeys a b)]

theorem ground (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G) :
    ∃ a' b' : ZMod p,
      algebraMap (ZMod p) K a'=(coefficients G).1 ∧
      algebraMap (ZMod p) K b'=(coefficients G).2 := by
  have A := (scalar_fixed (algebraMap (ZMod p) K) (coefficients G).1).mp
    (coefficientsFixed G stable).1
  have B := (scalar_fixed (algebraMap (ZMod p) K) (coefficients G).2).mp
    (coefficientsFixed G stable).2
  obtain ⟨a',ha⟩ := A
  obtain ⟨b',hb⟩ := B
  exact ⟨a',b',ha,hb⟩

def translationSum (G : AddSubgroup (Points K a b)) [Finite G] (h : RawPoint K→K)
    (P : Points K a b) : K :=
  ∑ Q : G,(h (coordinates (P+Q.1))-h (coordinates Q.1))

theorem translationFrobenius (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
    (h : RawPoint K→K) (obeys : ObeysFrobenius (p:=p) K h) (P : Points K a b) :
    translationSum G h (frob K a b P)=power (p:=p) K (translationSum G h P) := by
  unfold translationSum
  rw [map_sum]
  calc
    _ = ∑ Q : G,
        (h (coordinates (frob K a b P+(permutation G stable Q).1))-
          h (coordinates (permutation G stable Q).1)) :=
      (Equiv.sum_comp (permutation G stable)
        (fun Q => h (coordinates (frob K a b P+Q.1))-h (coordinates Q.1))).symm
    _ = _ := by
      apply sum_congr rfl
      intro Q _
      rw [permutation_val]
      change h (coordinates (frob K a b P+frob K a b Q.1))-
          h (coordinates (frob K a b Q.1))=
        power (p:=p) K (h (coordinates (P+Q.1))-h (coordinates Q.1))
      rw [←map_add,frobCoordinates,frobCoordinates,obeys,obeys,map_sub]

def raw (G : AddSubgroup (Points K a b)) [Finite G] (P : Points K a b) : RawPoint K :=
  if P∈G then .infinity else .affine (translationSum G xCoord P) (translationSum G yCoord P)

theorem rawInfinity (G : AddSubgroup (Points K a b)) [Finite G] (P : Points K a b) :
    (raw G P).isInfinity=true ↔ P∈G := by
  by_cases h : P∈G <;> simp [raw,h,RawPoint.isInfinity]

theorem translationCoset (G : AddSubgroup (Points K a b)) [Finite G]
    (h : RawPoint K→K) (P : Points K a b) (R : G) :
    translationSum G h (P+R.1)=translationSum G h P := by
  simp only [translationSum,sum_sub_distrib]
  congr 1
  calc
    _ = ∑ Q : G,h (coordinates (P+(Equiv.addLeft R Q).1)) := by
      apply sum_congr rfl
      intro Q _
      change h (coordinates ((P+R.1)+Q.1))=h (coordinates (P+(R.1+Q.1)))
      rw [add_assoc]
    _ = _ := Equiv.sum_comp (Equiv.addLeft R) (fun Q => h (coordinates (P+Q.1)))

theorem rawCoset (G : AddSubgroup (Points K a b)) [Finite G] (P : Points K a b) (R : G) :
    raw G (P+R.1)=raw G P := by
  have member : P+R.1∈G ↔ P∈G := by
    refine ⟨?_,fun h => G.add_mem h R.2⟩
    intro h
    have once : P+R.1-R.1∈G := G.sub_mem h R.2
    have eq : P+R.1-R.1=P := by abel
    rwa [eq] at once
  unfold raw
  by_cases h : P∈G
  · rw [if_pos h,if_pos (member.mpr h)]
  · rw [if_neg h,if_neg (fun h' => h (member.mp h')),translationCoset,translationCoset]

/-- A stable finite kernel makes the actual Vélu point formula
Frobenius equivariant, in both the affine and the infinity branches. -/
theorem rawFrobenius (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
    (P : Points K a b) :
    raw G (frob K a b P)=(raw G P).map (fun z=>z^p) := by
  unfold raw
  by_cases h : P∈G
  · rw [if_pos h,if_pos (stable P h)]
    rfl
  · rw [if_neg h,if_neg (fun f=>h ((membership G stable P).mp f))]
    rw [translationFrobenius G stable xCoord xObeys,translationFrobenius G stable yCoord yObeys]
    rfl

end EllipticVeluDescent
set_option linter.hashCommand false in
#print axioms EllipticVeluDescent.ground
set_option linter.hashCommand false in
#print axioms EllipticVeluDescent.rawFrobenius
