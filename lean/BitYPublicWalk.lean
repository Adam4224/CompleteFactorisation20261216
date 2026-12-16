module

public import BitYPublicData
public import BitYSparseOrder

@[expose] public section

/-! Collect every rational label from the retained log. An accumulator
holds the suffix, so nested rows never need repeated append scans. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSparseMount BitYSparseCode
open LiteralLatePivotPhase (snapshot)
open RetainedPivotQueue (occurrences)
open BitPublicDemandClock (structural keyWidth select)
open BitPublicPivotDebit (needed)


def yieldBody (p : T) := T.mk p (.snd .arg)
def loop (p proj : T) : T :=
  .branch (.fst .arg) (.snd .arg)
    (.app (.lam p) (.mk proj (.app .self (.mk (.snd (.fst .arg)) (.snd .arg)))))

def cost (i : ℕ) := 60*i+8
def Walk {α : Type} (R : Rel α) (f : α → List ℕ) (debit : ℕ → α → ℕ) (p : T) :=
  ∀ (xs : List α) (v : T), RL R xs v → ∀ (tail : List ℕ) (ρ : T) (i : ℕ),
    Within p (push (.pair v (data id tail)) p ρ) (data id (xs.flatMap f ++ tail))
      (cost (xs.foldl debit i - i))

def element := T.fst (.fst .arg)

theorem walk_list {α : Type} {R : Rel α} {f : α → List ℕ}
    {debit : ℕ → α → ℕ} (p proj : T)
    (inc : ∀ i a, i+1≤debit i a)
    (step : ∀ (a : α) (x : T), R a x → ∀ (v w ρ : T), ∃ y,
      Within proj (push (.pair (.pair x v) w) (loop p proj) ρ) y 10 ∧
      ∀ (tail : List ℕ) (z : T) (i : ℕ),
        Within p (push (.pair y (data id tail)) p z) (data id (f a ++ tail))
          (cost (debit i a - (i+1)))) :
    Walk R f debit (loop p proj) := by
  have mono (xs : List α) (i : ℕ) : i≤xs.foldl debit i := by
    induction xs generalizing i with
    | nil => exact le_rfl
    | cons a xs ih => exact (Nat.le_succ i).trans ((inc i a).trans (ih _))
  intro xs v hv tail ρ i
  induction xs generalizing v i with
  | nil =>
    change v=.nil at hv
    subst v
    exact (Within.no Within.arg.left Within.arg.right).mono (by simp [cost])
  | cons a xs ih =>
    obtain ⟨x,y,rfl,hx,hy⟩ := hv
    have r := ih y hy (debit i a)
    obtain ⟨t,b,c⟩ := step a x hx y (data id tail) ρ
    have l := inc i a
    have m := mono xs (debit i a)
    rw [List.flatMap_cons,List.append_assoc,List.foldl_cons]
    refine (Within.yes Within.arg.left (Within.app .lam
      (b.mk (Within.app .self (Within.arg.left.right.mk Within.arg.right) r))
      (c _ _ i))).mono ?_
    unfold cost
    omega

def wordBody := loop (yieldBody (.fst (.fst .arg))) element
def atomBody := loop wordBody (.fst (.snd (.snd element)))
def recordBody := loop atomBody (.snd element)
def logBody := loop recordBody (.snd element)

theorem labels_walk : Walk RPair (fun x => [x.1]) (fun i _ => i+1) wordBody := by
  apply walk_list _ _ (fun i _ => le_rfl)
  rintro ⟨a,b⟩ _ ⟨_,_,rfl,rfl,rfl⟩ v w ρ
  exact ⟨_,(Within.arg.left.left).mono (by decide),fun tail z i =>
    ((Within.arg.left.left).mk Within.arg.right).mono (by simp [cost])⟩

theorem atom_walk : Walk RAtom (fun a => a.rational.map Prod.fst)
    (fun i a => i+a.rational.length+1) atomBody := by
  apply walk_list _ _ (fun i a => by omega)
  intro a x h v w ρ
  refine ⟨_,Within.arg.left.left.snd.snd.fst.mono (by decide),?_⟩
  intro tail z i
  have t := labels_walk a.rational _ h.2.2.1 tail z 0
  have eq (l : List (ℕ×ℕ)) (i : ℕ) :
      l.foldl (fun i _ => i+1) i = i+l.length := by
    induction l generalizing i with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons,List.length_cons,ih]; omega
  have flat (l : List (ℕ×ℕ)) : l.flatMap (fun x => [x.1]) = l.map Prod.fst := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.map_cons,ih,List.singleton_append]
  rw [eq,flat] at t
  exact t.mono (by unfold cost; omega)

theorem record_walk : Walk (RP RPair RWord) (fun r => r.2.flatMap (fun a => a.rational.map Prod.fst))
    (fun i r => r.2.foldl (fun i a => i+a.rational.length+1) (i+1)) recordBody := by
  apply walk_list
  · intro i r
    generalize r.2 = l
    generalize i+1 = j
    induction l generalizing j with
    | nil => exact le_rfl
    | cons a l ih => rw [List.foldl_cons]; exact le_trans (by omega) (ih (j+a.rational.length+1))
  · rintro r _ ⟨u,x,rfl,_,h⟩ v w ρ
    exact ⟨_,Within.arg.left.left.right.mono (by decide),fun tail z i => atom_walk _ _ h tail z (i+1)⟩

theorem log_walk {s : ℕ} (xs : Returned s) {v : T} (h : RRows s xs v) (ρ : T) :
    Within logBody (push (.pair v .nil) logBody ρ)
      (data id (occurrences (snapshot xs))) (cost (structural (snapshot xs))) := by
  have l : Walk (RP (RF s) RRecords)
      (fun r => r.2.flatMap (fun b => b.2.flatMap (fun a => a.rational.map Prod.fst)))
      (fun i r => r.2.foldl (fun i b =>
        b.2.foldl (fun i a => i+a.rational.length+1) (i+1)) (i+1)) logBody := by
    apply walk_list
    · intro i r
      generalize r.2 = l
      generalize i+1 = j
      induction l generalizing j with
      | nil => exact le_rfl
      | cons a l ih =>
        rw [List.foldl_cons]
        refine le_trans ?_ (ih _)
        generalize a.2 = w
        suffices ∀ b : ℕ, b≤w.foldl (fun i a => i+a.rational.length+1) b from
          (Nat.le_succ j).trans (this _)
        intro b
        induction w generalizing b with
        | nil => exact le_rfl
        | cons a w hi => rw [List.foldl_cons]; exact le_trans (by omega) (hi _)
    · rintro r _ ⟨u,x,rfl,_,ok⟩ v w ρ
      exact ⟨_,Within.arg.left.left.right.mono (by decide),fun tail z i =>
        record_walk _ _ ok tail z (i+1)⟩
  have t := l xs v h [] ρ 1
  rw [List.append_nil] at t
  exact t.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)

end BitYPublic
#print axioms BitYPublic.log_walk
