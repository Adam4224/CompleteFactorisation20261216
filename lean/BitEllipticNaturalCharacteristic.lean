module

public import BitEllipticGenericNaturalityDegree
public import BitEllipticDegreeQuadratic
public import Batteries.Tactic.OpenPrivate
import all BitEllipticFrobeniusReadback
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. A coefficient-natural generic action has a
characteristic equation on the original short curve. Its constant
coefficient is the actual generic degree, and the trace is obtained
from the degree of the difference with the identity. -/
noncomputable section
namespace BitEllipticNaturalCharacteristic
open GuardedEllipticArithmetic EllipticVeluDescent EllipticVeluAbscissa EllipticFrobeniusGroup
open EllipticShortFunctionField BitEllipticGenericDegree
open EllipticVeluInvariance (generic incl)
open BitEllipticGenericDegree (conjugate_const)
open private translation translated_generic translation_constants from BitEllipticFrobeniusReadback
open scoped Classical WeierstrassCurve.Affine
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 70000
set_option maxRecDepth 2700

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "O" => Odd (a:=a) (b:=b) (K:=K)
local notation "GP" => Points T a b
local notation "KP" => Points K a b
local notation "pm" => EllipticVeluScalarExtension.pointMap (a:=a) (b:=b)
local notation "inc" => pm (incl (a:=a) (b:=b) (K:=K))
attribute [local instance] EllipticVeluInvariance.lowAlgebra

def Natural (u : GP→+GP) : Prop :=
   ∀ f : T→ₐ[ZMod p]T, (∀ c : K,f (algebraMap K T c)=algebraMap K T c)→
     ∀ P : GP,pm f (u P)=u (pm f P)

def onOdd (u : GP→+GP) (natural : Natural u) : O→+O where
  toFun P := ⟨u P.val,by
    change pm (conjugate (a:=a) (b:=b) (K:=K)) (u P.val)= -(u P.val)
    rw [natural _ conjugate_const,show pm (conjugate (a:=a) (b:=b) (K:=K)) P.val= -P.val from P.property,map_neg]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add u P.val Q.val)

variable (source : (model a b).Δ≠0) (two : (2:K)≠0)
variable (u : Points (F (coefficient a K) (coefficient b K)) a b →+
    Points (F (coefficient a K) (coefficient b K)) a b)
variable (u₀ : Points K a b →+ Points K a b) (natural : Natural (p:=p) (K:=K) (a:=a) (b:=b) u)
local notation "g" => generator (K:=K) source
local notation "U" => onOdd u natural
local notation "D" => BitEllipticGenericDegree.degree two
local notation "N" => D (U g)

private theorem comp_degree (base : ∀ Q : KP,u (inc Q)=inc (u₀ Q)) : D (g-U (U g))=D (g-U g)*D (g+U g) := by
  let minus := AddMonoidHom.id GP-u
  let minus₀ := AddMonoidHom.id KP-u₀
  let minusOdd := AddMonoidHom.id O-U
  have minus_represent (P : O) : (minusOdd P).val=minus P.val := rfl
  have minus_base (Q : KP) : minus (inc Q)=inc (minus₀ Q) := by
    change inc Q-u (inc Q)=inc (Q-u₀ Q)
    rw [base,map_sub]
  have minus_natural : Natural minus := by
    intro f fixed P
    change pm f (P-u P)=pm f P-u (pm f P)
    rw [map_sub,natural f fixed]
  have eq := BitEllipticGenericNaturalityDegree.multiplicative source two minus minus₀ minusOdd
    minus_represent minus_base minus_natural (g+U g)
  change D ((g+U g)-U (g+U g))=D (g-U g)*D (g+U g) at eq
  rw [map_add,show (g+U g)-(U g+U (U g))=g-U (U g) by abel] at eq
  exact eq

private theorem mul_degree (base : ∀ Q : KP,u (inc Q)=inc (u₀ Q)) (P : O) : D (U P)=N*D P :=
  BitEllipticGenericNaturalityDegree.multiplicative source two u u₀ U (fun _=>rfl) base natural P

/-- The actual degree of the generic action is its characteristic
constant coefficient. The action on base-field points uses the same
integer trace. -/
theorem actual (base : ∀ Q : KP,u (inc Q)=inc (u₀ Q)) :
    ∃ s : ℤ,∀ Q : KP,u₀ (u₀ Q)-s • u₀ Q+(N:ℤ) • Q=0 := by
  let Dint (P : O) : ℤ := (D P:ℤ)
  have zero : Dint 0=0 := by
    dsimp only [Dint]
    exact_mod_cast BitEllipticGenericDegree.degree_zero (a:=a) (b:=b) two
  have pl (X Y : O) : Dint (X+Y)+Dint (X-Y)=2*(Dint X+Dint Y) := by
    dsimp only [Dint]
    exact_mod_cast degree_parallelogram source two X Y
  have scaling (X : O) : Dint (U X)=(N:ℤ)*Dint X := by
    dsimp only [Dint]
    exact_mod_cast mul_degree source two u u₀ natural base X
  have one : Dint g=1 := by
    dsimp only [Dint]
    exact_mod_cast degree_generator source two
  have compose : Dint (g-U (U g))=Dint (g-U g)*Dint (g+U g) := by
    dsimp only [Dint]
    exact_mod_cast comp_degree source two u u₀ natural base
  let s := (N:ℤ)+1-Dint (g-U g)
  let Gamma := U (U g)-s • U g+(N:ℤ) • g
  have h : Dint Gamma=0 :=
    BitEllipticDegreeQuadratic.characteristic_degree Dint zero pl U g N scaling one compose
  have h₀ : D Gamma=0 := by
    dsimp only [Dint] at h
    exact_mod_cast h
  obtain ⟨R,eqR⟩ := degree_zero_constant source two Gamma h₀
  let v : GP→+GP := u.comp u-s • u+(N:ℤ) • AddMonoidHom.id _
  let v₀ : KP→+KP := u₀.comp u₀-s • u₀+(N:ℤ) • AddMonoidHom.id _
  have v_base (Q : KP) : v (inc Q)=inc (v₀ Q) := by
    change u (u (inc Q))-s • u (inc Q)+(N:ℤ) • inc Q=
      inc (u₀ (u₀ Q)-s • u₀ Q+(N:ℤ) • Q)
    rw [base,base,map_add,map_sub,map_zsmul,map_zsmul]
  have v_natural (f : T→ₐ[ZMod p]T) (preserves : ∀ c : K,f (algebraMap K T c)=algebraMap K T c)
      (Q : GP) : pm f (v Q)=v (pm f Q) := by
    change pm f (u (u Q)-s • u Q+(N:ℤ) • Q)=u (u (pm f Q))-s • u (pm f Q)+(N:ℤ) • pm f Q
    simp only [map_add,map_sub,map_zsmul,natural f preserves]
  refine ⟨s,fun Q=>?_⟩
  change v₀ Q=0
  change inc R=v (generic (K:=K) source) at eqR
  let f := translation source Q
  have respects (c : K) : f (algebraMap K T c)=algebraMap K T c :=
    (EllipticShortTranslations.translation A B _ _).commutes c
  have e := v_natural f respects (generic (K:=K) source)
  change pm f (v (generic (K:=K) source))=
    v (pm (translation source Q) (generic (K:=K) source)) at e
  have translated : inc R = inc R + inc (v₀ Q) := calc
    inc R = pm f (inc R) := (translation_constants source Q R).symm
    _ = pm f (v (generic (K:=K) source)) := congrArg (pm f) eqR
    _ = v (pm (translation source Q) (generic (K:=K) source)) := e
    _ = v (generic (K:=K) source + inc Q) := congrArg v (translated_generic source Q)
    _ = v (generic (K:=K) source) + v (inc Q) := map_add v _ _
    _ = inc R + inc (v₀ Q) := congrArg₂ (· + ·) eqR.symm (v_base Q)
  have zeroV : inc (v₀ Q)=0 := by
    apply add_left_cancel (a:=inc R)
    rw [add_zero,←translated]
  apply pointMap_injective (incl (K:=K) (a:=a) (b:=b))
  rw [zeroV,map_zero]

end BitEllipticNaturalCharacteristic

set_option linter.hashCommand false in
#print axioms BitEllipticNaturalCharacteristic.actual
