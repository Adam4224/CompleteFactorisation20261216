module

public import BitYGuardedCapture
public import BitYFixedOps
public import BitYPreAuto

@[expose] public section

/-! The accepted ideal stores its leading coefficient and signed root
as a pair. The discriminant computation is evaluated before projecting. -/
namespace BitYGuarded
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {n i j : ℕ} {x y ρ u : T}

def discFee (n : ℕ) := 200*n.size+600

theorem disc (h : Within x ρ (num n) i) :
    Within (YPrograms.code.KalaiClassLaw.disc.app x) ρ (integer (KalaiClassLaw.disc n))
      (i+discFee n) := by
  let e := push (num n) YPrograms.code.KalaiClassLaw.disc.right ρ
  have l : Within (ofNatCode.app (num 3).literal) e (integer 3) 7 :=
    .app .lam .literal (.mk .literal .arg)
  have r : Within ((ofNatCode.app (index 0)).lam.app (index 0)) e (integer (n:ℤ)) 14 :=
    (Within.app .lam .arg (.app .lam .arg (.mk .literal .arg))).mono (by decide)
  obtain ⟨_,a,x⟩ := l
  obtain ⟨_,b,y⟩ := r
  obtain ⟨_,d,z⟩ := BitYArithmetic.intMul_counted x y
  have m : (3*(n:ℤ)).natAbs.size≤2+n.size := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,show (3:ℤ).natAbs=3 by decide]
    exact BitYArithmetic.size_mul 3 n
  have t := BitYArithmetic.intNeg_counted z
  unfold BitYArithmetic.intMulCost at d
  rw [Int.natAbs_natCast,show (3:ℤ).natAbs.size=2 by decide] at d
  exact (Within.app .lam h t).mono (by unfold discFee; omega)

def pairOf (u : T) := T.pair u.left (.pair u.right.left .nil)

theorem convert (h : Within x ρ (num n) i) (b : Within y ρ u j) :
    Within ((YPrograms.code.PrivateCanonicalProduct.PairCode.ofAccepted.app
      (YPrograms.code.KalaiClassLaw.disc.app x)).app y) ρ (pairOf u) (i+discFee n+j+30) := by
  exact (Within.app (.app .lam (disc h) .lam) b
    ((Within.app .lam .arg Within.arg.fst).mk
      ((Within.app .lam .arg Within.arg.snd.fst).mk .literal))).mono (by omega)

end
end BitYGuarded
#print axioms BitYGuarded.convert
