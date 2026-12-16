module

public import NativeProbeBinaryScalar
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! Astra 6.2. The raw prime address is a uniform binary word when the
printed upper window endpoint is a power of two. Pairing it with the root
index gives precisely the existing ideal raw address type. -/
noncomputable section
namespace NativeProbePrimeAddress

open PrivateVirtualUniform Finset
open scoped Classical

abbrev Choice (x : ℕ) := Fin (x-x/2)

def value {x : ℕ} (a : Choice x) : ℕ := x/2+1+a.val

theorem member {x : ℕ} (a : Choice x) : value a∈Ioc (x/2) x := by
  have lt := a.isLt
  exact mem_Ioc.mpr (by unfold value; omega)

theorem cards_power (e : ℕ) (he : 0<e) : 2^e-2^e/2=2^(e-1) := by
  have hv : e=e-1+1 := by omega
  have pow : 2^e=2^(e-1)*2 := (congrArg (fun k : ℕ=>2^k) hv).trans (pow_succ 2 (e-1))
  rw [pow]
  rw [Nat.mul_div_cancel _ (by decide : 0<2),Nat.mul_comm, two_mul, Nat.add_sub_cancel]

def rawEquiv (x d : ℕ) : (Choice x×Fin d) ≃ NativeProbeStoppedLaw.Raw x d where
  toFun a := ⟨(value a.1,a.2),mem_product.mpr ⟨member a.1,mem_univ _⟩⟩
  invFun a :=
    let b := mem_Ioc.mp (mem_product.mp a.property).1
    (⟨a.val.1-x/2-1,by omega⟩,a.val.2)
  left_inv a := by
    obtain ⟨u,v⟩ := a
    apply Prod.ext
    · apply Fin.ext
      change value u-x/2-1=u.val
      unfold value
      omega
    · rfl
  right_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · have b := mem_Ioc.mp (mem_product.mp a.property).1
      change x/2+1+(a.val.1-x/2-1)=a.val.1
      omega
    · rfl

theorem uniform_value (x d : ℕ) (test : NativeProbeStoppedLaw.Raw x d→Prop) :
    prob (fun a : Choice x×Fin d=>test (rawEquiv x d a))=prob test := prob_equiv _ _

def binary (e : ℕ) (he : 0<e) : NativeProbeBinaryScalar.Word (e-1) ≃ Choice (2^e) :=
  finCongr (cards_power e he).symm

@[simp] theorem binary_value (e : ℕ) (he : 0<e) (a : NativeProbeBinaryScalar.Word (e-1)) :
    (binary e he a).val=a.val := rfl

end NativeProbePrimeAddress
