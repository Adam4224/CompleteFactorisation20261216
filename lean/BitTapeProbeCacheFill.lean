module

public import BitTapeProbeCacheRead
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Enumerate a dependent family with a countdown. Each call sees the
original index. The accumulator puts the entries in increasing order. -/
noncomputable section
namespace BitTape.Probe.Cache
open BitXCode (T num predCode)
open BitYCost (Within Call)
open BitYProbeCount (access)
open BitYFamily (slot Lookups)
open NativeMixedLedger (FieldSlot)
open TreeIO (width)
set_option maxHeartbeats 2200000
set_option maxRecDepth 38000
set_option synthInstance.maxSize 32000
variable {k N m b : ℕ}

variable {p v z ρ : T} {a c : ℕ}
def down := T.app predCode (.fst .arg)
def fill := T.branch (.fst .arg) (.snd .arg) (.app .self
  (.mk down (.mk (.literal dispatch) (.mk (.app .outer down) (.snd .arg)))))
def assemble (f n : T) := T.app (.mk (.literal fill) f) (.mk n (.literal .nil))
def fee (m b : ℕ) := m*(b+30*m+40)+7

theorem fill_cost (m b : ℕ) : fee m b+(b+30*(m+1).size+40) ≤ fee (m+1) b := by
  have s : (m+1).size ≤ m+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h := Nat.mul_le_mul_left m (show b+30*m+40 ≤ b+30*(m+1)+40 by omega)
  rw [fee,fee,Nat.succ_mul m]
  omega

theorem full (g : Fin m → T) (calls : ∀ i : Fin m, Call z (num i.val) (g i) b)
    (xs : T) : Within fill (.pair (.pair (num m) xs) (.pair fill z))
      ((List.ofFn g).foldr cons xs) (fee m b) := by
  induction m generalizing xs with
  | zero =>
    rw [List.ofFn_zero,List.foldr_nil]
    exact (Within.no Within.arg.left Within.arg.right).mono (by unfold fee;omega)
  | succ m ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldr_append,List.foldr_cons,List.foldr_nil]
    have t := ih (fun i => g i.castSucc) (fun i => calls i.castSucc) (cons (g (Fin.last m)) xs)
    have h := calls (Fin.last m)
    rw [Fin.val_last] at h
    let ρ := T.pair (.pair (num (m+1)) xs) (.pair fill z)
    have n : Within (.fst .arg) ρ (num (m+1)) 3 := Within.arg.left
    have d := BitYProbeCount.pred n
    have r := h.run Within.outer d
    have y := Within.mk d (Within.mk (Within.literal (y:=dispatch)) (r.mk Within.arg.right))
    have l := fill_cost m b
    exact (n.positive (Nat.succ_pos _) (Within.app Within.self y t)).mono (by omega)

theorem build (f : Within p ρ z a) (n : Within v ρ (num m) c)
    (g : Fin m → T) (calls : ∀ i : Fin m, Call z (num i.val) (g i) b) :
    Within (assemble p v) ρ (vec g) (a+c+fee m b+5) := by
  exact (Within.app (Within.mk Within.literal f) (n.mk Within.literal)
    (full g calls .nil)).mono (by omega)

theorem fee_mono {m' b' : ℕ} (le : m≤m') (h : b≤b') : fee m b ≤ fee m' b' :=
  Nat.add_le_add_right (Nat.mul_le_mul le (by omega)) _

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.build
