module

public import BitEllipticNaturalCharacteristic
public import Batteries.Tactic.OpenPrivate
import all BitEllipticGenericNaturalityDegree
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. The characteristic constant coefficient can be read
from an actual finite-degree pullback on the short function field.
For the Frobenius composite its value is p times that same degree. -/
noncomputable section
namespace BitEllipticPullbackCharacteristic
open GuardedEllipticArithmetic EllipticVeluDescent EllipticVeluAbscissa EllipticFrobeniusGroup
open EllipticShortFunctionField BitEllipticGenericDegree BitEllipticConstantPoints
open EllipticFrobeniusDegree
open EllipticVeluInvariance (generic incl)
open private generic_coordinates from EllipticVeluInvariance
open private fieldAt fieldAt_generic fieldAt_constant fieldAt_degree same_map from BitEllipticGenericNaturalityDegree
open scoped Classical WeierstrassCurve.Affine
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (source : (model a b).Δ≠0) (two : (2:K)≠0)
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "O" => Odd (a:=a) (b:=b) (K:=K)
local notation "GP" => Points T a b
local notation "KP" => Points K a b
local notation "pm" => EllipticVeluScalarExtension.pointMap (a:=a) (b:=b)
local notation "inc" => pm (incl (a:=a) (b:=b) (K:=K))
local notation "g" => generator (K:=K) source
local notation "D" => BitEllipticGenericDegree.degree two
attribute [local instance] EllipticVeluInvariance.lowAlgebra

theorem height (P : O) (f : T→ₐ[ZMod p]T)
    (constants : ∀ c : K,f (algebraMap K T c)=algebraMap K T c)
    (maps : pm f (g).val=P.val) :
    D P=Module.finrank f.toRingHom.fieldRange T := by
  have nonzero : D P≠0 := by
    intro h
    obtain ⟨R,hR⟩ := degree_zero_constant source two P h
    have x := congrArg pointX (maps.trans hR.symm)
    rw [x_map,x_map] at x
    change f (pointX (g).val)=algebraMap K T (pointX R) at x
    rw [←constants] at x
    have equal := f.injective x
    have gx : pointX (g).val=xField (W A B) :=
      congrArg xCoord (generic_coordinates (K:=K) source)
    rw [gx,←BitEllipticPullbackDegree.embed_x,←BitEllipticPullbackDegree.embed_constant] at equal
    have hRational := (embed A B).injective equal
    have e := congrArg RatFunc.intDegree hRational
    rw [RatFunc.intDegree_X,RatFunc.intDegree_C] at e
    exact (by decide : (1:ℤ)≠0) e
  have eq : f=fieldAt two P nonzero := by
    apply same_map source
    · intro c
      rw [constants,fieldAt_constant]
    · rw [maps,fieldAt_generic source two P nonzero]
  rw [eq,fieldAt_degree]

include two in
theorem two_equations (u : GP→+GP) (v : KP→+KP) (natural : BitEllipticNaturalCharacteristic.Natural u)
    (base : ∀ Q : KP,u (inc Q)=inc (v Q))
    (f : T→ₐ[ZMod p]T) (constants : ∀ c : K,f (algebraMap K T c)=algebraMap K T c)
    (atGeneric : pm f (g).val=u (g).val) {n : ℕ}
    (deg : Module.finrank f.toRingHom.fieldRange T=n) :
    (∃ s : ℤ,∀ Q : KP,v (v Q)-s • v Q+n • Q=0) ∧
    (∃ j : ℤ,∀ Q : KP,(frob K a b) (v ((frob K a b) (v Q)))-
       j • ((frob K a b) (v Q))+(p*n) • Q=0) := by
  let U := BitEllipticNaturalCharacteristic.onOdd u natural
  have genericDegree : D (U g)=n := (height source two (U g) f constants atGeneric).trans deg
  let u₂ := (frob T a b).comp u
  let v₂ := (frob K a b).comp v
  have natural₂ : BitEllipticNaturalCharacteristic.Natural u₂ := by
    intro j h P
    change pm j (frob T a b (u P))=frob T a b (u (pm j P))
    rw [map_frobenius,natural j h]
  have base₂ (P : KP) : u₂ (inc P)=inc (v₂ P) := by
    change frob T a b (u (inc P))=inc (frob K a b (v P))
    rw [base,map_frobenius]
  have eq : BitEllipticNaturalCharacteristic.onOdd u₂ natural₂ g= frobenius (U g) :=
    Subtype.ext rfl
  have secondDegree : D (BitEllipticNaturalCharacteristic.onOdd u₂ natural₂ g)=p*n := by
    rw [eq,degree_frobenius,genericDegree]
  constructor
  · obtain ⟨s,hs⟩ := BitEllipticNaturalCharacteristic.actual source two u v natural base
    refine ⟨s,fun P=>?_⟩
    have h := hs P
    change _+(D (U g):ℤ) • P=0 at h
    simpa only [genericDegree,natCast_zsmul] using h
  · obtain ⟨s,hs⟩ := BitEllipticNaturalCharacteristic.actual source two u₂ v₂ natural₂ base₂
    refine ⟨s,fun P=>?_⟩
    have h := hs P
    simpa only [secondDegree,natCast_zsmul,v₂,AddMonoidHom.comp_apply] using h

end BitEllipticPullbackCharacteristic

set_option linter.hashCommand false in
#print axioms BitEllipticPullbackCharacteristic.height
set_option linter.hashCommand false in
#print axioms BitEllipticPullbackCharacteristic.two_equations
