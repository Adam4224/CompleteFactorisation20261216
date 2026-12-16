module

public import BitYFamily
public import BitTapeTreeRead

@[expose] public section

/-! Fully serialized finite functions. Each cell is a closed procedure
whose captured environment consists of its value and the next cell.
No transcript, reader stack or probe closure is retained. -/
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

def dispatch := T.branch .arg (.fst .outer) (.app (.snd .outer) (.app predCode .arg))
def choose := T.branch .arg (.fst .outer) (.app (.snd .outer) (.fst .arg))
def cons (x xs : T) := T.pair dispatch (.pair x xs)
def vec (f : Fin m → T) := (List.ofFn f).foldr cons .nil
def bank (f : FieldSlot m → T) := T.pair choose (.pair (f none) (vec fun i => f (some i)))

theorem read_vec (f : Fin m → T) (i : Fin m) :
    Call (vec f) (num i.val) (f i) (access m) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have e : vec f=cons (f 0) (vec fun j => f j.succ) := by
      rw [vec,List.ofFn_succ];rfl
    rw [e]
    have room := BitYProbeCount.access_succ m
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Call.body ((Within.no Within.arg Within.outer.left).mono (by omega))
    · have h := ih (fun l => f l.succ) j
      have sz := Nat.size_le_size (show j.val+1 ≤ m+1 by omega)
      rw [Fin.val_succ]
      exact Call.body ((Within.arg.positive (Nat.succ_pos j.val)
        (h.run Within.outer.right (BitYProbeCount.pred Within.arg))).mono (by omega))

theorem read_bank (f : FieldSlot m → T) (i : FieldSlot m) :
    Call (bank f) (slot i) (f i) (access m+15) := by
  cases i with
  | none => exact Call.body ((Within.no Within.arg Within.outer.left).mono (by omega))
  | some j =>
    have h := read_vec (fun l => f (some l)) j
    exact Call.body ((Within.yes Within.arg (h.run Within.outer.right Within.arg.left)).mono (by omega))

def span (m b : ℕ) := m*(width dispatch+b+2)+1
def space (m b : ℕ) := width choose+b+span m b+2

theorem vec_width (f : Fin m → T) (h : ∀ i, width (f i) ≤ b) :
    width (vec f) ≤ span m b := by
  induction m with
  | zero => simp [vec,span]
  | succ m ih =>
    have e : vec f=cons (f 0) (vec fun j => f j.succ) := by
      rw [vec,List.ofFn_succ];rfl
    have r := ih (fun j => f j.succ) (fun j => h j.succ)
    rw [e,cons,TreeIO.pair_width,TreeIO.pair_width,span,Nat.succ_mul]
    unfold span at r
    have := h 0
    omega

theorem bank_width (f : FieldSlot m → T) (h : ∀ i, width (f i) ≤ b) :
    width (bank f) ≤ space m b := by
  have r := vec_width (fun j => f (some j)) (fun j => h (some j))
  rw [bank,TreeIO.pair_width,TreeIO.pair_width,space]
  have := h none
  omega

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.read_bank
