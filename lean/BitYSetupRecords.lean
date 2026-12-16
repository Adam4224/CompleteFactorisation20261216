module

public import BitYProbeCountFamily
public import BitChargedSetup

@[expose] public section

/-! Projection from the exact initialized records. Only the field closures
are needed by the physical reader. The metadata are computed by the
integer determinant program from that same record. -/
namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section

abbrev Row (n : ℕ) : Rel (Accepted n) := fun a =>
  more (RN a.Q) (more (RN a.r) (more (RL (RO RI) a.coefficients)
    (more (Arrow (RF (n+2+1)) (fun _ => RI) a.field) (fun _ => True))))
abbrev Rows (n m : ℕ) := RP (Row n) (RL (Row m))

def nthBody : T := .branch (.fst .arg) (.fst (.snd .arg))
  (.app .self (.mk (.app predCode (.fst .arg)) (.snd (.snd .arg))))

theorem nth {α : Type} {R : Rel α} {l : List α} {x : T} (hl : RL R l x)
    (j : ℕ) (hj : j < l.length) :
    ∃ v, (∀ ρ, Within nthBody (.pair (.pair (num j) x) (.pair nthBody ρ)) v (access j+8)) ∧
      R l[j] v := by
  induction j generalizing l x with
  | zero =>
    cases l with
    | nil => cases hj
    | cons a l =>
      obtain ⟨u,w,rfl,h,_⟩ := hl
      rw [num_zero]
      exact ⟨u,fun _ => (Within.no Within.arg.left Within.arg.right.left).mono (by decide),h⟩
  | succ j ih =>
    cases l with
    | nil => cases hj
    | cons a l =>
      obtain ⟨u,w,rfl,_,h⟩ := hl
      obtain ⟨v,e,r⟩ := ih h (Nat.lt_of_succ_lt_succ hj)
      have limit := access_succ j
      refine ⟨v,fun ρ => ?_,r⟩
      exact (Within.arg.left.positive (Nat.succ_pos j) (Within.app Within.self
        ((pred Within.arg.left).mk Within.arg.right.right) (e ρ))).mono (by omega)

def σ (N n m : ℕ) (r : T) : T := .pair (num N) (.pair (num n) (.pair (num m) r))
def degree : T := .branch .arg (.fst (.snd .outer)) (.fst (.snd (.snd .outer)))
def absent : T := .literal .nil
def rows : T := .snd (.snd (.snd .outer))
def select : T := .branch .arg (.fst rows)
  (.app (.lam nthBody) (.mk (.fst .arg) (.snd rows)))
def form : T := .fst (.snd (.snd (.snd select)))
def metadata : T := .app (.app (.app (.app BitYMetadata.code (.fst .outer)) degree) form)
  (.app (BitYSeed.unary widthFast) (.fst .outer))

variable {N n m : ℕ} {p : Records n m} {r : T}

theorem dim (r z : T) (i : FieldSlot N.size) :
    Within degree (.pair (slot i) (.pair z (σ N n m r))) (num (levels n m i)) 10 := by
  cases i with
  | none => exact (Within.no Within.arg Within.outer.right.left).mono (by decide)
  | some j => exact (Within.yes Within.arg Within.outer.right.right.left).mono (by decide)

def Forms (p : Records n m) (size : p.2.length=N.size) (r : T) (K : ℕ) :=
  ∀ i, ∃ v, (∀ z, Within form (.pair (slot i) (.pair z (σ N n m r))) v (access N.size+40)) ∧
    ∀ j, Call v (num j.val) (integer (recordForm p size i j)) K

theorem forms (size : p.2.length=N.size) (h : Rows n m p r) : ∃ K, Forms p size r K := by
  obtain ⟨u,w,rfl,hm,ha⟩ := h
  have each (i : FieldSlot N.size) : ∃ K v, (∀ z, Within form
      (.pair (slot i) (.pair z (σ N n m (.pair u w)))) v (access N.size+40)) ∧
      ∀ j, Call v (num j.val) (integer (recordForm p size i j)) K := by
    cases i with
    | none =>
      obtain ⟨K,c⟩ := BitYMetadata.oracle hm.2.2.2.1
      refine ⟨K,_,?_,c⟩
      intro z
      exact ((Within.no Within.arg Within.outer.right.right.right.left).snd.snd.snd.fst).mono
        (by omega)
    | some i =>
      have ht : i.val < p.2.length := size.symm ▸ i.isLt
      obtain ⟨x,e,hx⟩ := nth ha i.val ht
      obtain ⟨K,c⟩ := BitYMetadata.oracle hx.2.2.2.1
      refine ⟨K,_,?_,c⟩
      intro z
      have mon : access i.val ≤ access N.size := by
        unfold access
        exact Nat.mul_le_mul i.isLt.le (by have := Nat.size_le_size i.isLt.le; omega)
      exact ((Within.yes Within.arg (Within.app .lam
        (Within.arg.left.mk Within.outer.right.right.right.right) (e _))).snd.snd.snd.fst).mono (by omega)
  choose K v hv hv' using each
  exact ⟨Finset.univ.sup K,fun i => ⟨v i,hv i,fun j => (hv' i j).mono
    (Finset.le_sup (f:=K) (Finset.mem_univ i))⟩⟩

end
end BitYSetup
#print axioms BitYSetup.forms
