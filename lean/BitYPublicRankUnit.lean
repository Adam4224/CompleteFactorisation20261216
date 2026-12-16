module

public import BitYPublicArguments
public import BitYPreAuto
public import BitYPreCutoff

@[expose] public section

/-! Count the emitted mode selectors and the unit price per floor
operation, including repeated subexpressions in the nested maxima. -/
noncomputable section
namespace BitYPublic.Transaction
open BitXCode BitYCost BitYPre
open BitXCode (index)
open BitYSparseCode (idx push)
open BitPublicPaidPivot
open BitPrivateBudgetedRank (Strip width floorUnitPrice)
open Floor.Strip (RStrip)
open AuxiliaryExecutedFrame (Mode)
open Mounted (RMode Child)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (atRank)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
variable {s : Strip} {m : Mode} {a b c x y z t u ρ : T} {i j k l n q r : ℕ}

theorem tag_read {n : ℕ} (h : u.left=.tag n) (ev : Within a ρ u i) :
    Within (.fst a) ρ (.tag n) (i+1) := h ▸ ev.fst

theorem tag_counted (h : RMode m u) (ev : Within a ρ u i) :
    Within (.app YPrograms.code.AuxiliaryExecutedFrame.Mode.tag a) ρ (num m.tag) (i+300) := by
  cases m with
  | source p =>
    have t := within_eval% (T.app YPrograms.code.AuxiliaryExecutedFrame.Mode.tag a) at ρ using
      [ev,tag_read (show u.left=.tag 0 from h.1)]
    change Within _ _ (num p) _
    rw [←show u.right.left=num p from h.2.1]
    exact t.mono (by omega)
  | internal p v =>
    have t := within_eval% (T.app YPrograms.code.AuxiliaryExecutedFrame.Mode.tag a) at ρ using
      [ev,tag_read (show u.left=.tag 1 from h.1)]
    exact t.mono (by omega)

theorem parent_counted (h : RMode m u) (ev : Within a ρ u i) :
    Within (.app YPrograms.code.AuxiliaryExecutedFrame.Mode.parent a) ρ (num m.parent) (i+300) := by
  cases m with
  | source p =>
    have t := within_eval% (T.app YPrograms.code.AuxiliaryExecutedFrame.Mode.parent a) at ρ using
      [ev,tag_read (show u.left=.tag 0 from h.1)]
    exact t.mono (by omega)
  | internal p v =>
    have t := within_eval% (T.app YPrograms.code.AuxiliaryExecutedFrame.Mode.parent a) at ρ using
      [ev,tag_read (show u.left=.tag 1 from h.1)]
    change Within _ _ (num p) _
    rw [←show u.right.left=num p from h.2.1]
    exact t.mono (by omega)

def maxCost (n i j : ℕ) := 2*i+2*j+38*n.size+38

theorem maximum (ha : Within a ρ (num n) i) (hb : Within b ρ (num q) j) :
    Within (.branch (.app (.app leCode a) b) a b) ρ (num (max n q)) (maxCost n i j) := by
  have h := le_apply ha hb
  have := min_le_left n.size q.size
  by_cases v : n≤q
  · rw [decide_eq_true v] at h
    rw [max_eq_right v]
    exact (Within.yes h hb).mono (by unfold maxCost; omega)
  · rw [decide_eq_false v] at h
    rw [max_eq_left (le_of_not_ge v)]
    exact (Within.no h ha).mono (by unfold maxCost; omega)

def sizeFee (n : ℕ) := 38*n.size+30
def widthFee (s : Strip) :=
  maxCost s.q.size (sizeFee s.q)
    (maxCost s.M.size (sizeFee s.M)
      (maxCost s.V.size (sizeFee s.V)
        (maxCost s.Q.size (sizeFee s.Q) (maxCost s.r.size (sizeFee s.r) (sizeFee s.slope)))))+2

theorem width_counted (h : RStrip s t) (ev : Within a ρ t i) :
    Within (.app YPrograms.code.BitPrivateBudgetedRank.width a) ρ (num (width s)) (i+widthFee s) := by
  let e := push t YPrograms.code.BitPrivateBudgetedRank.width.right ρ
  have w := idx 0 t (env:=e) rfl
  have a0 : Within (.app sizeCode (.app (.lam (index 0).fst) (index 0))) e
      (num s.q.size) (sizeFee s.q) := by
    have u := (Within.app .lam w (Within.arg.fst))
    rw [show t.left=num s.q from h.1] at u
    exact (size_apply u).mono (by unfold sizeFee; omega)
  have a1 : Within (.app sizeCode (.app (.lam (index 0).snd.fst) (index 0))) e
      (num s.M.size) (sizeFee s.M) := by
    have u := (Within.app .lam w (Within.arg.snd.fst))
    rw [show t.right.left=num s.M from h.2.1] at u
    exact (size_apply u).mono (by unfold sizeFee; omega)
  have a2 : Within (.app sizeCode (.app (.lam (index 0).snd.snd.fst) (index 0))) e
      (num s.V.size) (sizeFee s.V) := by
    have u := (Within.app .lam w (Within.arg.snd.snd.fst))
    rw [show t.right.right.left=num s.V from h.2.2.1] at u
    exact (size_apply u).mono (by unfold sizeFee; omega)
  have a3 : Within (.app sizeCode (.app (.lam (index 0).snd.snd.snd.fst) (index 0))) e
      (num s.Q.size) (sizeFee s.Q) := by
    have u := (Within.app .lam w (Within.arg.snd.snd.snd.fst))
    rw [show t.right.right.right.left=num s.Q from h.2.2.2.1] at u
    exact (size_apply u).mono (by unfold sizeFee; omega)
  have a4 : Within (.app sizeCode (.app (.lam (index 0).snd.snd.snd.snd.fst) (index 0))) e
      (num s.r.size) (sizeFee s.r) := by
    have u := (Within.app .lam w (Within.arg.snd.snd.snd.snd.fst))
    rw [show t.right.right.right.right.left=num s.r from h.2.2.2.2.1] at u
    exact (size_apply u).mono (by unfold sizeFee; omega)
  have a5 : Within (.app sizeCode (.app (.lam (index 0).snd.snd.snd.snd.snd.fst) (index 0))) e
      (num s.slope.size) (sizeFee s.slope) := by
    have u := (Within.app .lam w (Within.arg.snd.snd.snd.snd.snd.fst))
    rw [show t.right.right.right.right.right.left=num s.slope from h.2.2.2.2.2.1] at u
    exact (size_apply u).mono (by unfold sizeFee; omega)
  have run := maximum a0 (maximum a1 (maximum a2 (maximum a3 (maximum a4 a5))))
  exact (Within.app .lam ev run).mono (by unfold widthFee; omega)

def unitFee (s : Strip) :=
  widthFee s+15*(width s).size+(16:ℕ).size*(64*(width s+1).size+60)+
    BitYArithmetic.powCost (16*(width s+1)) 2+
    (64:ℕ).size*(64*((16*(width s+1))^2).size+60)+200

theorem unit_counted (h : RStrip s t) (ev : Within a ρ t i) :
    Within (.app YPrograms.code.BitPrivateBudgetedRank.floorUnitPrice a) ρ
      (num (floorUnitPrice s)) (i+unitFee s) := by
  let e := push t YPrograms.code.BitPrivateBudgetedRank.floorUnitPrice.right ρ
  have w := width_counted h (idx 0 t (env:=e) rfl)
  have y := mul_apply (Within.literal (y:=num 16)) (add_apply w (Within.literal (y:=num 1)))
  have run := mul_apply (Within.literal (y:=num 64)) (pow_apply y (Within.literal (y:=num 2)))
  have v : (1:ℕ).size = 1 := by decide
  exact (Within.app .lam ev run).mono (by unfold unitFee; omega)

end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.unit_counted
