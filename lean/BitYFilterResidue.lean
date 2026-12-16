module

public import BitYFilterSquare
public import BitYGuardCost

@[expose] public section

noncomputable section
namespace BitYFilter
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYSeedBuild (put curry)
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000
variable {x y ρ : T} {i j : ℕ}

theorem residue_run {n : ℕ} {a : ZMod n} (pos : 0<n) (hx : Within x ρ (num n) i)
    (hy : Within y ρ (residue n a) j) :
    Within ((zmodValMinAbsCode.app x).app y) ρ (integer a.valMinAbs) (i+j+400*n.size+400) := by
  cases n with
  | zero => omega
  | succ n =>
    let e := put [num (n+1),residue (n+1) a] zmodValMinAbsCode ρ
    have u : Within T.outer.fst e (num (n+1)) 4 := Within.outer.left
    have v : Within T.arg e (num a.val) 2 := Within.arg
    have h := BitYPre.le_apply v (half_run u)
    have ha := Nat.size_le_size (ZMod.val_lt a).le
    have vz : Within (T.mk (.literal (.bit false)) T.arg) e (integer a.val) 4 := .mk .literal v
    have uz : Within (T.mk (.literal (.bit false)) T.outer.fst) e (integer (n+1:ℕ)) 6 := .mk .literal u
    rw [ZMod.valMinAbs]
    split
    · rename_i t
      rw [decide_eq_true t] at h
      exact (Within.app (.app .lam hx .lam) hy (u.positive pos (h.yes vz))).mono (by omega)
    · rename_i t
      rw [decide_eq_false t] at h
      exact (Within.app (.app .lam hx .lam) hy (u.positive pos (h.no (sub vz uz)))).mono
        (by simp only [Int.natAbs_natCast]; omega)

theorem cast {p : ℕ} (h : Within x ρ (num p) i) :
    Within (ofNatCode.app x) ρ (integer p) (i+6) :=
  (Within.app .lam h (.mk .literal .arg)).mono (by omega)

theorem wrap {p : ℕ} (h : Within x ρ (num p) i) :
    Within ((ofNatCode.app (index 0)).lam.app x) ρ (integer p) (i+10) :=
  (Within.app .lam h (cast .arg)).mono (by omega)

end BitYFilter
#print axioms BitYFilter.residue_run
