module

public import BitTapePackSurveyRun
public import BitYPublicDemand

@[expose] public section

/-! Extract and filter rational labels within one private row. Both
the cost of traversal and the emitted row width are charged directly
against the physical encoding read at this step. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open BitTape.Private
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word)
open Survey (wr state largest)
open BitPublicDemandClock (select)
noncomputable section
namespace Demand
variable {n M k N : ℕ}

open BitYPublic (recordBody record_walk cost)
open BitYPublic.Demand (filterBody filter_run filterCost)
open BitYSparseMount (data)
open BitYSparseCode (push)

def fromWord (xs : Word) := xs.flatMap (fun a=>a.rational.map Prod.fst)
def fromRecords (xs : Records) := xs.flatMap fun r=>fromWord r.2
def selected (b : ℕ) (xs : Records) := select b (fromRecords xs)

theorem list_cons {A : Type} (src : A → T) (x : A) (xs : List A) :
    listTree src (x::xs)=.pair (src x) (listTree src xs) := rfl

theorem wr_append (xs ys : List ℕ) : wr (xs++ys) ≤ wr xs + wr ys := by
  unfold wr
  induction xs with
  | nil => simp [listTree]
  | cons x xs ih =>
    simp only [List.cons_append,list_cons,TreeIO.pair_width]
    omega

theorem wr_select (b : ℕ) (xs : List ℕ) : wr (select b xs) ≤ wr xs := by
  unfold select wr
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons]
    split <;> simp only [list_cons,TreeIO.pair_width] <;> omega

theorem factors (xs : List (ℕ×ℕ)) :
    wr (xs.map Prod.fst) ≤ width (Log.factorsTree xs) := by
  unfold wr Log.factorsTree
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,list_cons,Log.pointTree,BitYPrivate.pairTree,TreeIO.pair_width] at ih ⊢
    omega

def wordSteps (xs : Word) (i : ℕ) :=
  xs.foldl (fun j a=>j+a.rational.length+1) i
def visits (xs : Records) (i : ℕ) :=
  xs.foldl (fun j r=>wordSteps r.2 (j+1)) i

theorem word (xs : Word) (i : ℕ) :
    wr (fromWord xs) ≤ width (Log.wordTree xs) ∧ wordSteps xs i ≤ i+width (Log.wordTree xs) := by
  induction xs generalizing i with
  | nil => exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  | cons a xs ih =>
    have c := factors a.rational
    have e : a.rational.length ≤ width (Log.factorsTree a.rational) := (list_width Log.pointTree a.rational).1
    have r := wr_append (a.rational.map Prod.fst) (fromWord xs)
    have t := ih (i+a.rational.length+1)
    rw [show fromWord (a::xs)=a.rational.map Prod.fst++fromWord xs from rfl,
      show wordSteps (a::xs) i=wordSteps xs (i+a.rational.length+1) from rfl,
      show Log.wordTree (a::xs)=T.pair (Log.atomTree a) (Log.wordTree xs) from rfl]
    simp only [Log.atomTree,TreeIO.pair_width,TreeIO.nil_width]
    omega

theorem records (xs : Records) (i : ℕ) :
    wr (fromRecords xs) ≤ width (Log.recordsTree xs) ∧ visits xs i ≤ i+width (Log.recordsTree xs) := by
  induction xs generalizing i with
  | nil => exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  | cons r xs ih =>
    have c := word r.2 (i+1)
    have t := ih (wordSteps r.2 (i+1))
    have a := wr_append (fromWord r.2) (fromRecords xs)
    rw [show fromRecords (r::xs)=fromWord r.2++fromRecords xs from rfl,
      show visits (r::xs) i=visits xs (wordSteps r.2 (i+1)) from rfl,
      show Log.recordsTree (r::xs)=T.pair (Log.recordTree r) (Log.recordsTree xs) from rfl]
    simp only [Log.recordTree,BitYPrivate.pairTree,TreeIO.pair_width]
    omega

theorem repr (xs : List ℕ) : data id xs=listTree num xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (T.pair (num x)) ih

def resident (b : ℕ) := T.pair (num b) .nil
def code := T.pair (.app (.lam filterBody)
  (.mk (.fst (.fst .arg)) (.app (.lam recordBody) (.mk (.snd (.snd .arg)) (.literal .nil))))) .nil
def clock (M : ℕ) := cost M+filterCost M M+24

theorem eval (b : ℕ) (hb : b.size≤M) (r : Fin n×Records) (h : width (privateTree r) ≤ M) :
    wr (selected b r.2) ≤ M ∧
    Call code (.pair (resident b) (privateTree r)) (listTree num (selected b r.2)) (clock M) := by
  have head : width (Log.recordsTree r.2) ≤ M := by
    rw [privateTree,TreeIO.pair_width] at h
    omega
  obtain ⟨w,t⟩ := records r.2 0
  have len := (list_width num (fromRecords r.2)).1.trans (w.trans head)
  refine ⟨(wr_select _ _).trans (w.trans head),?_⟩
  rw [←repr]
  let ρ := T.pair (.pair (resident b) (privateTree r)) code
  have a : Within .arg ρ (.pair (T.pair (num b) .nil) (T.pair (num r.1.val) (Log.recordsTree r.2))) 2 :=
    Within.arg
  have l := record_walk r.2 _ (Log.records_repr r.2) [] ρ 0
  rw [List.append_nil] at l
  have start := Within.app Within.lam (a.right.right.mk (Within.literal (y:=.nil))) l
  have bound : filterCost (fromRecords r.2).length b.size ≤ filterCost M M := by
    unfold filterCost
    gcongr
  refine Call.body ((Within.app .lam (a.left.left.mk start) (filter_run b (fromRecords r.2) ρ)).mono ?_)
  change 1+(4+(1+(4+1+1)+cost (visits r.2 0-0)+1)+1)+filterCost (fromRecords r.2).length b.size+1 ≤ clock M
  unfold clock cost
  omega

end Demand
end
end BitTape.Packing
#print axioms BitTape.Packing.Demand.eval
