module

public import MainPhysicalSetupGuard
import all FifthIncomingDebit
import all FifthSourceUnit

@[expose] public section

/-! Astra 6.2. Physical setup uses an anchored, binary-corrected form
with strict integer coefficient bounds. -/
noncomputable section
namespace PhysicalFieldSetupCoefficients
open Filter Finset Polynomial
open FieldIncidences (Form evaluation)
open FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryPrintedScales AuxiliaryPrintedProfile ActualFieldDegree
open FifthIncomingNormalization (M)
open MainParentChildIncidences (tapeForm)
open PhysicalPublicPolynomial (polynomial)
open FiniteGaussianCost (radius)
open scoped Classical BigOperators Topology
open private decoded from FifthIncomingDebit
open private baseTop from FifthSourceUnit
set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

private theorem center {N n M Q r : ℕ} {b : (ZMod 2)[X]}
    (base : BaseFamily N n M b) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (point : (N:ℝ)/(Q:ℝ)^(n+2)≤M) (i : Fin (n+3)) :
    ((base.form Q r) i).natAbs≤(n+2+3)*M := by
  have q := fieldPrimeData hq
  obtain ⟨anchor,center,eb,_,_⟩ := base.valid Q hq r hr
  have h := FifthBaseCenter.parityHeight (base.c Q r) (base.e Q r) (n+2) N r Q M q.1.pos
    (offsetLt hq hr).le q.2.2 point anchor center eb i.val (Nat.le_of_lt_succ i.isLt)
  change |(((base.form Q r) i : ℤ):ℝ)|≤_ at h
  rw [←Int.cast_abs,←Nat.cast_natAbs] at h
  exact_mod_cast h

private theorem envelope {degree M Q r R : ℕ} (f : Form degree)
    (xs : List (Option ℤ)) (hq : Q≤M) (hr : r≤Q)
    (height : ∀i,(f i).natAbs≤(degree+3)*M)
    (support : ∀i,(drawCoordinate xs i).natAbs≤R) (i : Fin (degree+1)) :
    (sampledForm Q r f xs i).natAbs≤(degree+3)*M+4*(M*R) := by
  let x := if i.val=0 then 0 else drawCoordinate xs (i.val-1)
  have ux : x.natAbs≤R := by dsimp only [x]; split <;> first | exact Nat.zero_le _ | exact support _
  have uy := support i.val
  have within : ((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val).natAbs≤2*(M*R) := by
    calc
      _ ≤ ((Q:ℤ)*x).natAbs+((r:ℤ)*drawCoordinate xs i.val).natAbs := Int.natAbs_sub_le _ _
      _ ≤ M*R+M*R := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul hq ux) (Nat.mul_le_mul (hr.trans hq) uy)
      _ = _ := by ring
  have first := Int.natAbs_add_le (f i) (2*((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val))
  rw [Int.natAbs_mul] at first
  exact first.trans (Nat.add_le_add (height i) (by change 2*_≤4*(M*R); omega))

theorem main : ∀ᶠ N : ℕ in atTop,∀{n : ℕ},n+2=mainDegree N →
    ∀{b : (ZMod 2)[X]} (base : BaseFamily N n (M N) b),∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
    ∀xs : List (Option ℤ),xs.length=n+2 → none∉xs → MainExecutedNormHeight.Supported N xs →
      ∀i,(tapeForm Q r (base.form Q r) xs i).natAbs<N := by
  filter_upwards [MainExecutedNormHeight.scales,FifthBaseCenter.sampledPrice] with N info root
  intro n deg b base Q hQ r hr xs len complete sup i
  let m := M N
  let R := radius (ShortScorePhysicalWidth.sigma N) N.size
  obtain ⟨m5,d4,dm,rad⟩ := info
  obtain ⟨qp,low,upper⟩ := fieldPrimeData hQ
  have rootBox : 3*m<4*Q := by dsimp only [m]; omega
  have f := envelope (base.form Q r) xs upper (offsetLt hQ hr).le
    (center base hQ hr (deg ▸ root Q qp.pos rootBox)) sup i
  have m0 : 0<m := (by decide : 0<5).trans_le m5
  have o : Odd (mainDegree N) := (rounding _).1
  have d5 : 5≤mainDegree N := by
    obtain ⟨s,e⟩ := (show Odd (mainDegree N) from o)
    omega
  have bound : (n+2+3)*m+4*(m*R)≤m^4 := by
    have a := Nat.mul_le_mul_right m (show n+2+3≤m by rw [deg];exact dm)
    have mb := Nat.mul_le_mul_left (4*m) rad
    have c := Nat.mul_le_mul_right (m^3) m5
    have e : m^2≤m^3 := Nat.pow_le_pow_right m0 (by decide)
    dsimp only [m,R] at *
    nlinarith only [a,mb,c,e]
  have nBound : m^5≤N := (Nat.pow_le_pow_right m0 d5).trans (MainExecutedNormHeight.heightPow N)
  have strict : m^4<m^5 := by
    calc
      m^4 = m^4*1 := (mul_one _).symm
      _ < m^4*m := Nat.mul_lt_mul_of_pos_left ((by decide : 1<5).trans_le m5) (Nat.pow_pos m0)
      _ = m^5 := (pow_succ _ _).symm
  have full := (decoded len).mp complete
  unfold tapeForm
  rw [←full]
  exact f.trans_lt (bound.trans_lt (strict.trans_le nBound))

theorem auxiliary : ∀ᶠ N : ℕ in atTop,∀{n : ℕ},n+2=degree d N →
    ∀{b : (ZMod 2)[X]} (base : BaseFamily N n (height d N) b),∀Q∈fieldPrimes (height d N),
    ∀r∈offsets (height d N),∀xs : List (Option ℤ),xs.length=n+2 → none∉xs →
    AuxiliaryExecutedHeight.Supported N xs → ∀i,(tapeForm Q r (base.form Q r) xs i).natAbs<N := by
  filter_upwards [AuxiliaryExecutedHeight.radiusLe,AuxiliaryFixedCenter.sampled,AuxiliaryFixedCenter.scales,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 8] with N rad root scale m8
  intro n deg b base Q hQ r hr xs len complete sup i
  let m := height d N
  let R := radius (noise N) N.size
  have m0 : 0<m := (by decide : 0<8).trans_le m8
  obtain ⟨_,_,upper⟩ := fieldPrimeData hQ
  have f := envelope (base.form Q r) xs upper (offsetLt hQ hr).le
    (center base hQ hr (deg ▸ root Q hQ)) sup i
  have dk : degree d N+1≤m := (Nat.lt_two_pow_self (n := degree d N)).trans_le scale.1
  have d3 : 3≤degree d N := (rounding _).2.1
  have amount : n+2+3≤3*m := by dsimp only [m] at *; omega
  have bound : (n+2+3)*m+4*(m*R)≤7*m^2 := by
    have a := Nat.mul_le_mul_right m amount
    have b := Nat.mul_le_mul_left (4*m) rad
    dsimp only [m,R] at *
    nlinarith only [a,b]
  have strict : 7*m^2<m^3 := by
    rw [pow_succ m 2,mul_comm (m^2) m]
    exact Nat.mul_lt_mul_of_pos_right ((by decide : 7<8).trans_le m8) (Nat.pow_pos m0)
  have nBound := (Nat.pow_le_pow_right m0 d3).trans (AuxiliaryExecutedHeight.heightPow N)
  have full := (decoded len).mp complete
  unfold tapeForm
  rw [←full]
  exact f.trans_lt (bound.trans_lt (strict.trans_le nBound))

theorem fieldAnchor {N n M Q r : ℕ} {b : (ZMod 2)[X]}
    (base : BaseFamily N n M b) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (xs : List (Option ℤ)) : evaluation (tapeForm Q r (base.form Q r) xs) (r,Q)=(N:ℤ) := by
  unfold tapeForm
  rw [sampledFormValue _ _ (by simp [VectorCoefficientLaw.listed])]
  have hz : (Q:ℤ)*r-(r:ℤ)*Q=0 := by ring
  have anchor : evaluation (base.form Q r) (r,Q)=(N:ℤ) := (base.valid Q hq r hr).2.2.2.1
  simp only [anchor,hz,mul_zero,zero_mul,add_zero]

theorem reduction {n Q r : ℕ} (f : Form (n+2)) (xs : List (Option ℤ)) :
    baseForm 2 (tapeForm Q r f xs)=baseForm 2 f := by
  unfold tapeForm baseForm
  apply sum_congr rfl
  intro i _
  dsimp only [sampledForm]
  push_cast
  rw [show (2:ZMod 2)=0 by decide,zero_mul,add_zero]

theorem leadingNonzero {N n M Q r : ℕ} {b : (ZMod 2)[X]}
    (bm : b.Monic) (bd : b.natDegree=n+2)
    (base : BaseFamily N n M b) (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (xs : List (Option ℤ)) :
    tapeForm Q r (base.form Q r) xs (Fin.last (n+2))≠0 := by
  have f : baseForm 2 (base.form Q r)=b := (base.valid Q hq r hr).2.2.2.2
  have observed : (baseForm 2 (tapeForm Q r (base.form Q r) xs)).coeff (n+2) = 1 := by
    rw [reduction,f,←bd]
    exact bm
  rw [baseTop] at observed
  intro zero
  rw [zero,Int.cast_zero] at observed
  exact zero_ne_one observed

end PhysicalFieldSetupCoefficients
#print axioms PhysicalFieldSetupCoefficients.main
#print axioms PhysicalFieldSetupCoefficients.auxiliary
#print axioms PhysicalFieldSetupCoefficients.fieldAnchor
#print axioms PhysicalFieldSetupCoefficients.leadingNonzero
