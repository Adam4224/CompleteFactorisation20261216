module

public import RetainedPivotQueue
public import MainInternalFreshTape

@[expose] public section

/-! Astra 6.2. On a covering tuple, the public pivot loop tries the
fields in order for each prime read from the retained main rows.
A proper gcd stops the loop and the word carries its field index. -/
noncomputable section
namespace RetainedPivotExecution
open Finset KalaiAdaptiveTranscript PrivateWordProduct MainInternalRequestLoop MainInternalChildLoop
open RetainedPivotQueue MainInternalFreshTape
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

variable {N n : ℕ} {Obs Result : Type*} {F : Type} [Fintype F]
variable (T : ℕ→F→Type) [∀p f,Fintype (T p f)]
variable (source : (p : ℕ)→(f : F)→T p f→Outcome N Word)

def firstWord (p : ℕ) (bits : ∀ f,T p f) : List F → Outcome N (F×Word)
  | [] => .failed
  | f::fields => match source p f (bits f) with
    | .factor d hd => .factor d hd
    | .row W => .row (f,W)
    | .failed => firstWord p bits fields

theorem failed_witness (p : ℕ) (bits : ∀f,T p f) (fields : List F) (f : F)
    (inside : f∈fields) (bad : (firstWord T source p bits fields).failedFlag=true) :
    (source p f (bits f)).failedFlag=true := by
  induction fields with
  | nil => simp at inside
  | cons g gs ih =>
    cases eq : source p g (bits g) with
    | failed =>
      rcases List.mem_cons.mp inside with same | later
      · subst f; rw [eq]; rfl
      · exact ih later (by simpa only [firstWord,eq] using bad)
    | row w => simp only [firstWord,eq,Outcome.failedFlag,Bool.false_eq_true] at bad
    | factor d h => simp only [firstWord,eq,Outcome.failedFlag,Bool.false_eq_true] at bad

/-- The list of retained pivots also certifies each word's field binding. -/
theorem returns_source (p : ℕ) (bits : ∀f,T p f) (fields : List F) (f : F) (W : Word)
    (done : firstWord T source p bits fields=.row (f,W)) : f∈fields ∧ source p f (bits f)=.row W := by
  induction fields with
  | nil => contradiction
  | cons g gs ih =>
    cases e : source p g (bits g) with
    | failed =>
      obtain ⟨inside,r⟩ := ih (by simpa only [firstWord,e] using done)
      exact ⟨List.mem_cons_of_mem _ inside,r⟩
    | row w =>
      simp only [firstWord,e,Outcome.row.injEq,Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      exact ⟨List.mem_cons_self,e⟩
    | factor d h => simp [firstWord,e] at done

theorem field_price (scale p : ℕ) (fields : List F) (f : F) (member : f∈fields)
    (localRate : scale*((univ : Finset (T p f)).filter (fun t=>(source p f t).failedFlag=true)).card≤Fintype.card (T p f)) :
    scale*((univ : Finset (∀i,T p i)).filter (fun bits=>(firstWord T source p bits fields).failedFlag=true)).card≤
      Fintype.card (∀i,T p i) := by
  have native := coordinatePrice (A:=T p) f scale (fun u=>(source p f u).failedFlag=true) localRate
  apply le_trans (Nat.mul_le_mul_left scale (card_le_card ?_)) native
  intro bits inSet
  exact mem_filter.mpr ⟨mem_univ _,failed_witness T source p bits fields f member (mem_filter.mp inSet).2⟩

def tasks (L : Log Obs Records Result n) := (demanded N L).map (fun p=>(p,1))
abbrev Tape (L : Log Obs Records Result n) := PrivateFactorSearchLoop.Coins (fun p=>(f : F)→T p f) (tasks (N:=N) L)

def run (fields : List F) (L : Log Obs Records Result n) (bits : Tape (N:=N) T L) :=
  PrivateFactorSearchLoop.run (fun p=>(f : F)→T p f) (fun p u=>firstWord T source p u fields) (tasks (N:=N) L) bits

theorem requested (fields : List F) (L : Log Obs Records Result n) (bits : Tape (N:=N) T L)
    {out : List ((ℕ×ℕ)×(F×Word))} (ret : run T source fields L bits=.row out) :
    out.map (fun r=>r.1.1)=demanded N L ∧ (out.map (fun r=>r.1.1)).Nodup := by
  have h := PrivateFactorSearchLoop.recorded _ _ _ bits out ret
  have eq := congrArg (List.map Prod.fst) h
  simp only [tasks,List.map_map,Function.comp_def,List.map_id'] at eq
  exact ⟨eq,eq ▸ unique N L⟩

theorem completed_count (scale : ℕ) (fields : List F) (L : Log Obs Records Result n)
    (witness : ∀p∈demanded N L,∃f∈fields,scale*((univ : Finset (T p f)).filter
      (fun z=>(source p f z).failedFlag=true)).card≤Fintype.card (T p f)) :
    scale*((univ : Finset (Tape (N:=N) T L)).filter (fun z=>(run T source fields L z).failedFlag=true)).card≤
      (demanded N L).length*Fintype.card (Tape (N:=N) T L) := by
  have price (pe) (hp : pe∈tasks (N:=N) L) :
      scale*((univ : Finset (∀i,T pe.1 i)).filter (fun b=>(firstWord T source pe.1 b fields).failedFlag=true)).card≤
        Fintype.card (∀i,T pe.1 i) := by
    obtain ⟨p,m,eq⟩ := List.mem_map.mp hp
    subst pe
    obtain ⟨f,h,b⟩ := witness p m
    exact field_price T source scale p fields f h b
  have total := PrivateFactorSearchLoop.debit (fun p=>(f : F)→T p f)
    (fun p u=>firstWord T source p u fields) scale (tasks (N:=N) L) price
  simpa only [tasks,List.length_map] using! total

end RetainedPivotExecution
