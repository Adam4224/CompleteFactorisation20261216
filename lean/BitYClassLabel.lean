module

public import BitYClassBind
public import BitYCertifiedClass
public import BitYProbeCountReady
public import BitYResumeAux

@[expose] public section

/-! The mounted class-label draw constructs the list once, chooses a
bounded index, and walks to that entry. It retains the actual suffix. -/
namespace BitYClassLabel
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYClassGrid (pairs represents)
open BitYProbeCount (access evaluation_unique)
open KalaiBinaryClassCursor (rectangles label)
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

noncomputable def pick := ((pairCode.app ((getListCall.lam.lam.app (index 2)).app (index 1))).app (index 0))
noncomputable def assemble := (BitYClassBind.body.lam.lam.lam.app
  ((BitYClassIndex.code.app (sizeOfListBody.lam.app (index 0))).app (index 1))).app pick.lam.lam
noncomputable def init := assemble.lam.app (BitYClassGrid.code.app (index 1))

theorem installed : YPrograms.code.KalaiBinaryClassCursor.label = init.lam.lam := rfl

noncomputable def env (k b : ℕ) (ρ : T) :=
  push (pairs (rectangles k)) assemble (push (num b) init (push (num k) init.lam ρ))

noncomputable def cursor (k b : ℕ) (ρ : T) :=
  let e := env k b ρ
  BitYClassBind.saved (BitYClassIndex.saved e (rectangles k).length b) (.pair pick.lam e) e

variable {α : Type} {R : Rel α} {xs : List α} {x : T}
def measure (n : ℕ) := n*(15*n.size+16)+6

theorem size_run (rx : RL R xs x) (ρ : T) :
    Within sizeOfListBody (push x sizeOfListBody ρ) (num xs.length) (measure xs.length) := by
  unfold measure
  induction xs generalizing x with
  | nil =>
    change x=.nil at rx
    subst x
    exact (Within.arg.no .literal).mono (by simp)
  | cons a xs ih =>
    obtain ⟨v,y,rfl,_,hy⟩ := rx
    have arg : Within .arg (push (.pair v y) sizeOfListBody ρ) (.pair v y) 2 := .arg
    have d := Nat.size_le_size (show xs.length ≤ xs.length+1 by omega)
    have h := Nat.mul_le_mul_left xs.length
      (show 15*xs.length.size+16≤15*(xs.length+1).size+16 by omega)
    rw [List.length_cons,Nat.succ_mul xs.length]
    exact (arg.yes (BitYProbeCount.succ (Within.app Within.self arg.right (ih hy)))).mono (by omega)


def setup (k : ℕ) := BitYClassGrid.price k + measure (rectangles k).length + 80

theorem ready {p q ρ : T} {k b i j : ℕ} (a : Within p ρ (num k) i) (h : Within q ρ (num b) j) :
    Within ((YPrograms.code.KalaiBinaryClassCursor.label.app p).app q) ρ (cursor k b ρ)
      (i+j+setup k) := by
  let r := push (num b) init (push (num k) init.lam ρ)
  let e := env k b ρ
  have g := Within.app Within.lam (idx 1 (num k) (env:=r) rfl) (BitYClassGrid.counted k r)
  have s := Within.app Within.lam (idx 0 (pairs (rectangles k)) (env:=e) rfl)
    (size_run (represents (rectangles k)) e)
  have d : Within ((BitYClassIndex.code.app (sizeOfListBody.lam.app (index 0))).app (index 1)) e
      (BitYClassIndex.saved e (rectangles k).length b) (measure (rectangles k).length+20) :=
    (Within.app (.app .lam s .lam) (idx 1 (num b) (env:=e) rfl) .lam).mono (by omega)
  have u := BitYClassBind.start d (Within.lam (p:=pick.lam))
  rw [installed]
  exact (Within.app (.app .lam a .lam) h (.app .lam g u)).mono (by unfold setup; omega)

def value (o : Option (ℕ×ℕ)) : T :=
  match o with
  | none => .nil
  | some (i,j) => .pair (.pair (num i) (num j)) .nil

theorem lookup (ls : List (ℕ×ℕ)) (i : ℕ) (lt : i<ls.length) (ρ : T) :
    Within getListBody (.pair (.pair (pairs ls) (num i)) (.pair getListBody ρ))
      (value ls[i]?) (access ls.length+20) := by
  obtain ⟨u,h⟩ := BitYResume.at_index (represents ls) i lt ρ
  obtain ⟨v,ev,rep⟩ := getList_eval (represents ls) i ρ
  obtain rfl := evaluation_unique h.value ev
  have le : access i ≤ access ls.length := Nat.mul_le_mul lt.le
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size lt.le)) _)
  rw [List.getElem?_eq_getElem lt] at rep ⊢
  obtain ⟨t,rfl,a,b,rfl,rfl,rfl⟩ := rep
  exact h.mono (by omega)


noncomputable def pickAt (e : T) (i : ℕ) :=
  T.pair pick (push (num i) pick.lam e)

theorem picked (k b i : ℕ) (ρ : T) (lt : i<(rectangles k).length) (t : List Bool) :
    Call (pickAt (env k b ρ) i) (.bits t)
      (.pair (value (rectangles k)[i]?) (.bits t)) (access (rectangles k).length+100) := by
  let e := T.pair (.bits t) (pickAt (env k b ρ) i)
  let d := push (num i) getListCall (push (pairs (rectangles k)) getListCall.lam e)
  have a := idx 2 (pairs (rectangles k)) (env:=e) rfl
  have l := idx 1 (num i) (env:=e) rfl
  have arg : Within .arg d (num i) 2 := .arg
  have xs : Within T.outer.fst d (pairs (rectangles k)) 4 := Within.outer.left
  have get : Within getListCall d (value (rectangles k)[i]?) _ :=
    Within.app .lam (xs.mk arg) (lookup _ i lt d)
  have call := Within.app (.app .lam a .lam) l get
  have last := idx 0 (.bits t) (env:=e) rfl
  exact Call.body ((Within.app (.app .lam call .lam) last
    (Within.outer.left.mk Within.arg)).mono (by omega))

def price (k b : ℕ) :=
  BitYClassIndex.price (rectangles k).length b + access (rectangles k).length + 500

theorem run (k b : ℕ) (ρ : T) (w : List Bool) :
    Call (cursor k b ρ) (.bits w) (.pair (value (label k b w).1) (.bits (label k b w).2))
      (price k b) := by
  let ls := rectangles k
  let e := env k b ρ
  have d := BitYClassIndex.counted ls.length b w e
  change Call _ _ (.pair (value (KalaiBinaryClassCursor.bind (BitYClassIndex.draw ls.length b)
    (fun i t => (ls[i]?,t)) w).1) (.bits (KalaiBinaryClassCursor.bind (BitYClassIndex.draw ls.length b)
    (fun i t => (ls[i]?,t)) w).2)) _
  unfold KalaiBinaryClassCursor.bind
  cases eq : BitYClassIndex.draw ls.length b w with
  | mk a t =>
    rw [eq] at d
    cases a with
    | none => exact (BitYClassBind.stop d (.pair pick.lam e) e).mono (by unfold price; dsimp only [ls]; omega)
    | some i =>
      have lt := KalaiFactoredBits.readIndex_lt ls.length b w (congrArg Prod.fst eq)
      have find : Call (.pair pick.lam e) (num i) (pickAt e i) 1 := Call.body .lam
      exact (BitYClassBind.success d find (picked k b i ρ lt t) e).mono (by unfold price; dsimp only [ls]; omega)

theorem legal_label {k b i j : ℕ} {w : List Bool} (h : (label k b w).1 = some (i,j)) :
    2*i+j≤k := by
  apply KalaiBinaryClassCursor.legal.mp
  unfold label KalaiBinaryClassCursor.bind at h
  cases v : KalaiBinaryClassCursor.index (rectangles k).length b w with
  | mk o t =>
    dsimp only at h
    rw [v] at h
    cases o with
    | none => cases h
    | some n => exact List.mem_of_getElem? h

end
end BitYClassLabel
#print axioms BitYClassLabel.run
