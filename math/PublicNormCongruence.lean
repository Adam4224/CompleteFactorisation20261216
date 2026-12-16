module

public import ClassRepresentativeSwitch

@[expose] public section

/-! Astra 6.2. The evaluated relation between the public norm, the norm of
the fixed class representative and the actual private root. -/
noncomputable section
namespace PublicNormCongruence
open RamifiedTranslation PrivateLocalization PrivateIdealNorm PrivateRepresentative
open scoped nonZeroDivisors

theorem square {u v : ℕ} [IsDomain (R u v)] [Nontrivial (A u v)] (hd : -3*(u:ℤ)*(v:ℤ)≤ -2)
    {I T J : FI (R u v)} {D H C : Ideal (R u v)} {m n a : ℕ}
    (ri : (I:frac (R u v))=↑D) (rt : (T:frac (R u v))=↑H) (rj : (J:frac (R u v))=↑C)
    (mi : witness D m) (nt : witness H n) (aj : witness C a)
    (mu : IsUnit (m:A u v)) (nu : IsUnit (n:A u v)) (au : IsUnit (a:A u v))
    (x : (Local (eval u v))ˣ) (red : reduces (eval u v) I T J x) :
    (a:A u v)=(m:A u v)*(root x n)^2 := by
  let e := eval u v
  let P := I*T^2
  have pRep : (P:frac (R u v))=↑(D*H^2:Ideal (R u v)) := by
    dsimp only [P];rw [Units.val_mul,Units.val_pow_eq_pow_val,ri,rt,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow]
  have pow : witness (H^2) ((n:ℤ)^2) := by
    rw [pow_two,pow_two];exact multiply nt nt
  have pNorm : witness (D*H^2) ((m*n^2:ℕ):ℤ) := by
    push_cast;exact multiply mi pow
  have pUnit : IsUnit ((m*n^2:ℕ):A u v) := by
    push_cast;exact mu.mul (nu.pow 2)
  have eq : ClassGroup.mk _ P=ClassGroup.mk _ J := by
    apply ClassGroup.mk_eq_mk.mpr
    refine ⟨Units.map (fraction e).toMonoidHom x,?_⟩
    change P*(principal e x)=J
    exact (mul_comm P (principal e x)).trans red
  obtain ⟨z,id,norm⟩ := localOfClass pRep rj pNorm aj pUnit au eq
  have signs := PrivateLocalization.orderSigns hd e I T J (show reduces e I T J z from id) red
  push_cast at norm
  have same : (observe e (x:Local e))^2=(observe e (z:Local e))^2 := by
    rcases signs with h|h
    · rw [h]
    · rw [h,neg_sq]
  dsimp only [root]
  change (a:A u v)=(m:A u v)*(observe e (x:Local e)*(n:A u v))^2
  rw [mul_pow,same,←norm];ring

end PublicNormCongruence
#print axioms PublicNormCongruence.square
