module

public import BitYLocalSigned
public import BitYLocalResidue

@[expose] public section

/-! Hensel digit arithmetic on a nonnegative representative.
Both D and the representatives fit in W bits. The scratch window
also accommodates the square, difference, quotient and derivative. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Hensel
open KalaiHenselRoot (digit step lift)
open BitYArithmetic (size_add size_mul)
variable [Fact p.Prime] {r : ℕ}

theorem sqWidth (h : r.size ≤ W) : (r^2).size ≤ 2*W := by
  rw [pow_two]
  have := size_mul r r
  omega

theorem diffWidth (hd : D.natAbs.size ≤ W) (h : r.size ≤ W) :
    (D-(r:ℤ)^2).natAbs.size ≤ window W := by
  refine (Nat.size_le_size (Int.natAbs_sub_le _ _)).trans ((size_add _ _).trans ?_)
  rw [← Nat.cast_pow,Int.natAbs_natCast]
  have := sqWidth h
  unfold window
  omega

theorem prodWidth (h : n.size ≤ W) (k : m.size ≤ W) :
    ((n:ℤ)*(m:ℤ)).natAbs.size ≤ window W := by
  rw [← Nat.cast_mul,Int.natAbs_natCast]
  have := size_mul n m
  unfold window
  omega

noncomputable def digitCode := YPrograms.code.KalaiHenselRoot.digit
noncomputable def stepCode := YPrograms.code.KalaiHenselRoot.step

theorem digit_run (hp : p.size ≤ W) (he : e ≤ W) (hpw : (p^e).size ≤ W)
    (hd : D.natAbs.size ≤ W) (hr : r.size ≤ W)
    {x y z v ρ : T} {i j k l : ℕ}
    (a : Within x ρ (num p) i) (b : Within y ρ (num e) j)
    (d : Within z ρ (integer D) k) (w : Within v ρ (integer r) l) :
    Within ((((digitCode.app x).app y).app z).app v) ρ (residue p (digit p e D r))
      (i+j+k+l+11*unitCost W+500) := by
  let m := put [num p,num e,integer D,integer r] digitCode ρ
  have pos := (Fact.out : p.Prime).pos
  have h2 := (Nat.size_le_size (Fact.out : p.Prime).two_le).trans hp
  have hpow : ((p:ℤ)^e).natAbs.size ≤ window W := by
    rw [← Nat.cast_pow,Int.natAbs_natCast]
    exact relax hpw
  have hs : (r^2).size ≤ window W := by have := sqWidth hr; unfold window; omega
  have hs' : ((r:ℤ)^2).natAbs.size ≤ window W := by
    rw [← Nat.cast_pow,Int.natAbs_natCast]
    exact hs
  have pn := idx 3 (num p) (env:=m) rfl
  have en := idx 2 (num e) (env:=m) rfl
  have dn := idx 1 (integer D) (env:=m) rfl
  have rn := idx 0 (integer r) (env:=m) rfl
  have pwr := zPow (relax hpw) (small he) (castWrap pn) en
  have sq := zPow hs (twoSmall W) rn Within.literal
  have sub := zSub (relax hd) hs' dn sq
  have diff := diffWidth hd hr
  have quo := zDiv diff hpow sub pwr
  have hq := (Nat.size_le_size (Int.natAbs_ediv_le_natAbs (D-(r:ℤ)^2) ((p:ℤ)^e))).trans diff
  have u := zCast (relax hp) hq pn quo
  have der := zMul (A:=↑(2:ℕ)) (B:=↑r) (relax h2) (relax hr) (wrap Within.literal) rn
  have g := inv pos (relax hp) pn (zCast (relax hp) (prodWidth h2 hr) pn der)
  have t := multiply pos (relax hp) pn u g
  exact (Within.app (.app (.app (.app .lam a .lam) b .lam) d .lam) w t).mono (by omega)

theorem step_run (hp : p.size ≤ W) (he : e ≤ W) (hpw : (p^e).size ≤ W)
    (hd : D.natAbs.size ≤ W) (hr : r.size ≤ W)
    {x y z v ρ : T} {i j k l : ℕ}
    (a : Within x ρ (num p) i) (b : Within y ρ (num e) j)
    (d : Within z ρ (integer D) k) (w : Within v ρ (integer r) l) :
    Within ((((stepCode.app x).app y).app z).app v) ρ (integer (step p e D r))
      (i+j+k+l+15*unitCost W+800) := by
  let m := put [num p,num e,integer D,integer r] stepCode ρ
  have pos := (Fact.out : p.Prime).pos
  have pn := idx 3 (num p) (env:=m) rfl
  have en := idx 2 (num e) (env:=m) rfl
  have dn := idx 1 (integer D) (env:=m) rfl
  have rn := idx 0 (integer r) (env:=m) rfl
  have pwr := zPow (relax hpw) (small he) (castWrap pn) en
  have dv := castWrap (value pos pn (digit_run hp he hpw hd hr pn en dn rn))
  have vwidth := (Nat.size_le_size (digit p e D r).val_lt.le).trans hp
  rw [← Nat.cast_pow] at pwr
  have prod := zMul (A:=↑(p^e:ℕ)) (B:=↑(digit p e D r).val) (relax hpw) (relax vwidth) pwr dv
  have z := zAdd (A:=↑r) (relax hr) (prodWidth hpw vwidth) rn prod
  rw [Nat.cast_pow] at z
  exact (Within.app (.app (.app (.app .lam a .lam) b .lam) d .lam) w z).mono (by omega)

end Hensel
end BitYLocal
#print axioms BitYLocal.Hensel.step_run
