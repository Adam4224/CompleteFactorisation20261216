module

public import BitYSlotAction
public import BitYFlagSlope
public import BitYRetainGaussRule

@[expose] public section

/-! The installed scalar uses the emitted integer/modular choice twice.
Count both tests, the determinant and inverse on the actual two vectors. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYRetainGauss (Tiny vector times_run mul_limit areaCost width fee)
open BitYFlagLaunch (selected)
open BitYPre (residue_cast_counted mod_inv_counted)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {N W j k i l m : ℕ} {P Q D X Y ρ : T} {d : ℤ} {z w : Zsqrtd d}

noncomputable def detBody := YPrograms.code.ConcretePrivateMultiplier.index.right.right.right

theorem det_run (hz : Tiny W z) (hw : Tiny W w)
    (hd : Within D ρ (integer d) i)
    (h : Within X ρ (vector z) j) (g : Within Y ρ (vector w) k) :
    Within (((YPrograms.code.ConcretePrivateMultiplier.index.app D).app X).app Y) ρ
      (integer (ConcretePrivateMultiplier.index z w)) (i+j+k+areaCost W+100) := by
  let e := put [integer d,vector z,vector w] (curry 3 detBody) ρ
  have x := idx 1 (vector z) (env:=e) rfl
  have y := idx 0 (vector w) (env:=e) rfl
  have xr := Within.app .lam x Within.arg.left
  have xi := Within.app .lam x Within.arg.right.left
  have yr := Within.app .lam y Within.arg.left
  have yi := Within.app .lam y Within.arg.right.left
  obtain ⟨_,p,a⟩ := times_run hz.1 hw.2 xr yi
  obtain ⟨_,q,b⟩ := times_run hz.2 hw.1 xi yr
  have cap := mul_limit hz.1 hw.2
  have cap' := mul_limit hz.2 hw.1
  have r : Within detBody e (integer (ConcretePrivateMultiplier.index z w)) (areaCost W+85) :=
    Within.mono (BitYArithmetic.intSub_counted a b) (by unfold areaCost; omega)
  exact (Within.app (.app (.app .lam hd .lam) h .lam) g r).mono (by omega)

noncomputable def scalarBody := YPrograms.code.PrivateChronological.readScalar.right.right.right.right.right

def scalarFee (N : ℕ) := BitYRetainGauss.price N + 60*N.size + 900

theorem scalar_run (I J : Reduced N) :
    let o := PairCode.reduce (KalaiClassLaw.disc N) (.ofAccepted I) (.ofAccepted J)
    let z := o.2.1
    let w := o.2.2
    Within P ρ (num N) i → Within Q ρ (num J.a) j →
    Within D ρ (integer (KalaiClassLaw.disc N)) k →
    Within X ρ (vector z) l → Within Y ρ (vector w) m →
    Within (((((YPrograms.code.PrivateChronological.readScalar.app P).app Q).app D).app X).app Y)
      ρ (residue N (PrivateChronological.readScalar N J.a z w)) (i+j+k+l+m+scalarFee N) := by
  intro o z w hn hq hd hx hy
  obtain ⟨_,_,zr,zi,wr,wi,det⟩ := BitYRetainGauss.endpoint I J
  have neg := BitYRetainGauss.disc_negative I
  unfold KalaiClassLaw.disc at neg
  have pos : 0<N := by omega
  have sq : J.a^2≤4*N := J.leading_square_bound
  have ht := (Nat.size_le_size (show J.a≤4*N by nlinarith)).trans (BitYArithmetic.size_mul 4 N)
  rw [show Nat.size 4=3 from rfl] at ht
  have hj : J.a.size≤width N := by unfold width; omega
  let e := put [num N,num J.a,integer (KalaiClassLaw.disc N),vector z,vector w] (curry 5 scalarBody) ρ
  have n := idx 4 (num N) (env:=e) rfl
  have q := idx 3 (num J.a) (env:=e) rfl
  have d := idx 2 (integer (KalaiClassLaw.disc N)) (env:=e) rfl
  have x := idx 1 (vector z) (env:=e) rfl
  have y := idx 0 (vector w) (env:=e) rfl
  have val := BitYRetainGauss.signed zr n (Within.app .lam x Within.arg.left)
  have ar := det_run (W:=width N) ⟨zr,zi⟩ ⟨wr,wi⟩ d x y
  have inv := mod_inv_counted pos n (BitYRetainGauss.signed det n ar)
  have total := selected pos n (selected pos n val inv) (residue_cast_counted pos n q)
  have div := BitYArithmetic.divCost_le hj (le_refl N.size)
  exact (Within.app (.app (.app (.app (.app .lam hn .lam) hq .lam) hd .lam) hx .lam) hy total).mono
    (by unfold scalarFee BitYRetainGauss.price fee; omega)

theorem scalar_rate {X : ℕ→Type} : BitYBackend.Rate (X:=X) 0 (fun N _=>scalarFee N) :=
  ((BitYRetainGauss.price_rate X).add
    ((BitYBackend.Rate.c 60).left BitYBackend.Rate.bits)).add (BitYBackend.Rate.c 900)
end
end BitYSlotControl
#print axioms BitYSlotControl.scalar_run
