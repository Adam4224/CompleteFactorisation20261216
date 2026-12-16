module

public import PhysicalRoughInputEpoch

@[expose] public section

/-! Astra 6.2. On the comparable prime-square family, turn every
proper split into the entire prime factorisation with public operations. -/
namespace BalancedPrimeSquareFinish
open BalancedPrimeSquare KalaiCompositeHalving
def finish (N z : ℕ) : ℕ×ℕ :=
  let w:=N/z
  let g:=Nat.gcd z w
  let a:=if 1<g then g else if z.sqrt^2=z then z.sqrt else w.sqrt
  (N/a^2,a)

theorem four {p q z : ℕ} (h : Input p q) (ok : proper (p*q^2) z) :
    z=p ∨ z=q ∨ z=q^2 ∨ z=p*q := by
  obtain ⟨d,e,dp,eq,de⟩:=Nat.dvd_mul.mp ok.2.2
  obtain ⟨i,cap,ei⟩:=(Nat.dvd_prime_pow h.qp).mp eq
  subst e
  rcases (Nat.dvd_prime h.pp).mp dp with one|prime
  · subst d
    simp only [one_mul] at de
    interval_cases i <;> simp_all [proper]
  · subst d
    interval_cases i <;> simp_all [proper]

private theorem divComplement (x d : ℕ) (dp : 0<d) : (x*d)/d=x := by simp [dp]

theorem complete {p q z : ℕ} (h : Input p q) (ok : proper (p*q^2) z) :
    finish (p*q^2) z=(p,q) := by
  have cop : p.Coprime q := h.pp.coprime_iff_not_dvd.mpr
    (fun e=>h.distinct ((Nat.prime_dvd_prime_iff_eq h.pp h.qp).mp e))
  have gg : Nat.gcd p (q^2)=1:=cop.pow_right 2
  have hh : Nat.gcd (q^2) p=1:=by rw [Nat.gcd_comm];exact gg
  have nonsq : ¬p.sqrt^2=p := fun e=>by have bad:=(h.pp.pow_eq_iff.mp e).2;omega
  have qbig:=h.qp.one_lt
  have P:=h.pp.pos
  have Q:=h.qp.pos
  have fs := divComplement p (q^2) (Nat.pow_pos Q)
  have fq : p*q^2/q=p*q := by rw [show p*q^2=(p*q)*q by ring];exact divComplement _ _ Q
  have fp : p*q^2/p=q^2 := by rw [mul_comm p];exact divComplement _ _ P
  have fpq : p*q^2/(p*q)=q := by rw [show p*q^2=q*(p*q) by ring];exact divComplement _ _ (Nat.mul_pos P Q)
  have gcdq : Nat.gcd q (p*q)=q := Nat.gcd_eq_left (dvd_mul_left q p)
  rcases four h ok with rfl|rfl|rfl|rfl
  · simp only [finish,fp,gg,lt_irrefl,if_false,nonsq,Nat.sqrt_eq',fs]
  · simp only [finish,fq,gcdq,if_pos qbig,fs]
  · simp only [finish,fs,hh,lt_irrefl,if_false,Nat.sqrt_eq',if_true]
  · simp only [finish,fpq,Nat.gcd_comm (p*q) q,gcdq,if_pos qbig,fs]

def result (N : ℕ) (split : Option {z : ℕ // proper N z}) : Option (ℕ×ℕ) :=
  split.map (fun z=>finish N z.val)

theorem everyReturn {p q : ℕ} (h : Input p q) (split : Option {z : ℕ // proper (p*q^2) z}) :
    (result (p*q^2) split=some (p,q)) ↔ split.isSome := by
  cases split with
  | none => simp [result]
  | some z => simp [result,complete h z.property]
end BalancedPrimeSquareFinish
#print axioms BalancedPrimeSquareFinish.everyReturn
