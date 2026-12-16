module

public import PhysicalFieldSetup
public import PhysicalGuardCoordinate

@[expose] public section

/-! Astra 6.2. At a prime dividing the input, the actual leading
and derivative guards are single-residue tests on the displayed
free coordinates of the completed integer coefficient vector. -/
noncomputable section
namespace PhysicalGuardArithmetic
open Finset Polynomial PhysicalFieldSetup PhysicalGuardCoordinate
open FieldIncidences (Form evaluation)
open FifthIncoming (drawCoordinate sampledForm)
open MainParentChildIncidences (tapeForm)
open AuxiliaryPhysicalSetupGuard (perturbation polynomialPerturbation)
open PhysicalPublicPolynomial (polynomial)
open PhysicalFiniteSampler (inverse)
open VectorCoefficientLaw (listed)
open PublicAnchorGuards (point line)
open scoped Classical BigOperators
set_option maxHeartbeats 2300000

def built {n : ℕ} (Q r : ℕ) (f : Form (n+2)) (x : Fin (n+2)→ℤ) := tapeForm Q r f (listed x)

theorem full {n : ℕ} (Q r : ℕ) (f : Form (n+2)) (x : Fin (n+2)→ℤ) :
    built Q r f x=sampledForm Q r f (listed x) := by simp [built,tapeForm,inverse]

theorem lead {n : ℕ} (Q r : ℕ) (f : Form (n+2)) (x : Fin (n+2)→ℤ) :
    built Q r f x (Fin.last (n+2))=f (Fin.last (n+2))+2*(Q:ℤ)*x (Fin.last (n+1)) := by
  rw [full]
  have here (i : Fin (n+2)) : drawCoordinate (listed x) i.val=x i :=
    congrFun (inverse x) i
  have out : drawCoordinate (listed x) (n+2)=0 := by
    have len : (listed x).length=n+2 := List.length_ofFn
    have last : (listed x)[n+2]? = none := List.getElem?_eq_none len.le
    simp [drawCoordinate,last]
  simp only [sampledForm,Fin.val_last,Nat.succ_ne_zero,if_false,out,mul_zero,sub_zero]
  rw [show n+2-1=(Fin.last (n+1)).val by rfl,here]
  ring

theorem evalPerturb {N d : ℕ} (y : ZMod N) (x : Fin d→ℤ) :
    aeval y (perturbation (listed x))=∑i : Fin d,(x i:ZMod N)*y^i.val := by
  rw [perturbation,map_sum]
  simp only [listed,List.length_ofFn]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [aeval_monomial]
  have here : drawCoordinate (listed x) i.val=x i := congrFun (inverse x) i
  change (drawCoordinate (listed x) i.val:ZMod N)*y^i.val=_
  rw [here]

theorem derivative_value {N n : ℕ} (Q r : ℕ) (f : Form (n+2)) (x : Fin (n+2)→ℤ)
    (unit : IsUnit (Q:ZMod N)) :
    aeval (point N r Q) (derivative (polynomial (built Q r f x)))=
      aeval (point N r Q) (derivative (polynomial f))+
        2*(Q:ZMod N)*(∑i : Fin (n+2),(x i:ZMod N)*(point N r Q)^i.val) := by
  rw [full,polynomialPerturbation f _ (by simp [listed])]
  have dl : derivative (line (r:ℤ) (Q:ℤ))=C (Q:ℤ) := by simp [line,derivative_mul]
  have h2 : derivative (2:ℤ[X])=0 := by
    rw [show (2:ℤ[X])=C (2:ℤ) by norm_num,derivative_C]
  have anchor := PublicAnchorGuards.line_at_anchor (r:ℤ) (Q:ℤ) (by exact_mod_cast unit : IsUnit ((Q:ℤ):ZMod N))
  simp only [derivative_add,derivative_mul,h2,dl,map_add,map_mul,map_zero,map_ofNat,aeval_C,
    anchor,add_zero,zero_mul,mul_zero,zero_add,evalPerturb]
  change _ + 2 * ((Q:ℤ):ZMod N) * _ = _
  simp only [Int.cast_natCast]

def dcut {n p : ℕ} [Fact p.Prime] (base y unit : ZMod p) (t : Fin (n+1)→ZMod p) :=
  -(base+unit*(∑i : Fin (n+1), t i*y^(i.val+1)))/unit

theorem derivative_cut {N n p : ℕ} [Fact p.Prime] (dvd : p∣N)
    (Q r : ℕ) (f : Form (n+2)) (x : Fin (n+2)→ℤ) (u : IsUnit (Q:ZMod N)) (nz : 2*(Q:ZMod p)≠0) :
    let φ := ZMod.castHom dvd (ZMod p)
    let y := point N r Q
    φ (aeval y (derivative (polynomial (built Q r f x))))=0 ↔
      (x 0:ZMod p)=dcut (φ (aeval y (derivative (polynomial f)))) (φ y) (2*(Q:ZMod p)) (fun i=> x i.succ) := by
  intro φ y
  rw [derivative_value Q r f x u,dcut,eq_div_iff nz]
  simp only [map_add,map_mul,map_ofNat,map_natCast,map_sum,map_intCast,map_pow,Fin.sum_univ_succ,
    Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
  constructor <;> intro eq <;> linear_combination (norm := ring) eq

theorem lead_cut {N n p : ℕ} [Fact p.Prime] (dvd : p∣N)
    (Q r : ℕ) (f : Form (n+2)) (x : Fin (n+2)→ℤ) (nz : 2*(Q:ZMod p)≠0) :
    ZMod.castHom dvd (ZMod p) (built Q r f x (Fin.last (n+2)):ZMod N)=0 ↔
      (x (Fin.last (n+1)):ZMod p)= -(f (Fin.last (n+2)):ZMod p)/(2*(Q:ZMod p)) := by
  rw [lead,eq_div_iff nz]
  push_cast
  simp only [map_add,map_mul,map_ofNat,map_intCast,map_natCast]
  constructor <;> intro eq <;> linear_combination (norm := ring) eq
end PhysicalGuardArithmetic
