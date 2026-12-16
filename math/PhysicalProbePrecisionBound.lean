module

public import PhysicalProbeSourceLaw
public import Mathlib.Data.Nat.Size
import all NativeProbeMetadata

@[expose] public section

/-! Astra 6.2. The actual printed prime-window precision from the field
coefficients, coordinates, order discriminant and class bound. -/
noncomputable section
namespace PhysicalProbePrecisionBound
open NativeInitializedField NativeProbeParameters NativeProbePrintedBudget NativeProbeHeight
open Finset
open private bits_of_bound printed_H_bound pow_succ_two from NativeProbeMetadata
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

theorem height {N n : ℕ} (P : Proposal N n) (w : ℕ) (big : 64≤N.size) (d : n+2≤N.size)
    (coeff : ∀i,(P.form i).natAbs≤N) (width : w≤2^(2*N.size)) :
    V P w ≤ 2^(6*N.size^2) := by
  let b:=N.size
  have bp : 2≤b:=by omega
  have z : N<2^b:=Nat.lt_size_self _
  have A : 1+P.A.natAbs≤2^b:=by have h:=coeff (Fin.last (n+2));change P.A.natAbs≤N at h;omega
  have card : n+2+1≤2^b:=(Nat.add_le_add_right d 1).trans (pow_succ_two b)
  have total : coefficientMass P.form≤(n+2+1)*N:=by
    exact (sum_le_sum (s:=univ) (fun i _=>coeff i)).trans_eq (by simp)
  have c : coefficientMass P.form≤2^(b+b):=(total.trans (Nat.mul_le_mul card z.le)).trans_eq (pow_add _ _ _).symm
  have cb : 1+coefficientMass P.form≤2^(b+b+1):=by rw [pow_succ];have :=Nat.two_pow_pos (b+b);omega
  have wb : 1+w≤2^(2*b+1):=by rw [pow_succ];have :=Nat.two_pow_pos (2*b);change w≤2^(2*b) at width;omega
  have xp (k u : ℕ) (h : u≤2^k) : u^(n+2)≤2^(k*b):=
    (Nat.pow_le_pow_left h _).trans ((Nat.pow_le_pow_right (Nat.two_pow_pos _) d).trans_eq (pow_mul _ _ _).symm)
  have prod:=Nat.mul_le_mul (Nat.mul_le_mul (xp b _ A) cb) (xp _ _ wb)
  rw [←pow_add,←pow_add] at prod
  have h : b*b+(b+b+1)+(2*b+1)*b≤6*b^2:=by
    nlinarith only [bp,Nat.mul_le_mul_right b bp]
  exact prod.trans (Nat.pow_le_pow_right (by decide) h)

theorem precisionBound {N n : ℕ} (P : Proposal N n) (w : ℕ) (big : 64≤N.size)
    (half : 2*(n+2)≤N.size) (coeff : ∀i,(P.form i).natAbs≤N) (width : w≤2^(2*N.size)) :
    precision P w ≤ N.size^7 := by
  let b:=N.size
  have d : n+2≤b:=by omega
  have pos : 0<b:=by omega
  have db:=NativeProbeDeterminantHeight.native_D_size P big d coeff
  have gb:=NativeProbeOrderHeight.native_G_size P big half coeff
  have hb : H P≤2^(5*b^5):=by
    rw [show H P=HInteger (n+2) (D P) (G P) from by unfold H HInteger;rw [NativeProbeOrderDiscriminant.exact_ceiling P,show n+2-1=n+1 by omega]]
    exact printed_H_bound big d db gb
  have ds : Delta P≤2^(2*b^4+3*b+b^3*b):=by
    have dd:= (Nat.pow_le_pow_left db (n+2)).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) d)
    have gd:=Nat.pow_le_pow_left gb 2
    have ep : 8^(n+2)≤(2^3)^b:=by rw [show (2:ℕ)^3=8 by decide]; exact Nat.pow_le_pow_right (by decide) d
    have result:=Nat.mul_le_mul (Nat.mul_le_mul gd ep) dd
    rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add] at result
    simpa only [Delta,b,Nat.mul_comm (N.size^4) 2] using result
  let L:=6*b^5
  have hi {m k : ℕ} (given : m≤2^k) (exp : k≤L) : ProbeClassAllowance.bits (2*m)≤L+2:=by
    have g:=given.trans (Nat.pow_le_pow_right (by decide : 0<2) exp)
    have h : 2*m≤2^(L+1):=by rw [pow_succ,mul_comm];exact Nat.mul_le_mul_right _ g
    exact bits_of_bound h
  have pow {i : ℕ} (z : i≤5) : b^i≤b^5:=Nat.pow_le_pow_right pos z
  have k1 : b≤b^5:=by simpa only [pow_one] using pow (i:=1) (by decide)
  have d' : 2*b^4+3*b+b^3*b≤L:=by rw [show b^3*b=b^4 by ring];have :=pow (i:=4) (by decide);dsimp only [L];omega
  have hD:=hi db (show b^3≤L by have :=pow (i:=3) (by decide);dsimp only [L];omega)
  have hG:=hi gb (show b^4≤L by have :=pow (i:=4) (by decide);dsimp only [L];omega)
  have hH:=hi hb (show 5*b^5≤L by dsimp only [L];omega)
  have hV:=hi (height P w big d coeff width) (show 6*b^2≤L from Nat.mul_le_mul_left _ (pow (by decide)))
  have hΔ:=hi ds d'
  have hn:=hi (pow_succ_two b) (show b≤L by dsimp only [L];omega)
  have big6 : 64*b^5≤b^6:=by rw [pow_succ,mul_comm 64];exact Nat.mul_le_mul_left _ big
  have last : b^6≤b^7:=Nat.pow_le_pow_right pos (by decide)
  change 10+b+(n+2)+_+_+_+_+_+_≤b^7
  dsimp only [L] at hD hG hH hV hΔ hn
  change ProbeClassAllowance.bits (2*(N.size+1))≤6*b^5+2 at hn
  omega
end PhysicalProbePrecisionBound
#print axioms PhysicalProbePrecisionBound.precisionBound
