module

public import RetainedPivotExecution
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. The existing ordered field search and private factor-loop
entry on an explicitly supplied list of retained pivot tasks. -/
noncomputable section
namespace RetainedPivotTasks
open Finset RetainedPivotExecution
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {N : ℕ} {I : Type} [Fintype I]
variable (T : ℕ→I→Type) [∀p f,Fintype (T p f)]
variable (source : (p : ℕ)→(f : I)→T p f→Outcome N Word)

def tasks (demand : List ℕ) := demand.map (fun p=>(p,1))

abbrev Tape (demand : List ℕ) := PrivateFactorSearchLoop.Coins (fun p=>(f : I)→T p f) (tasks demand)

def run (fields : List I) (demand : List ℕ) (bits : Tape T demand) :=
  PrivateFactorSearchLoop.run (fun p=>(f : I)→T p f) (fun p u=>firstWord T source p u fields) (tasks demand) bits

theorem requested (fields : List I) (demand : List ℕ) (bits : Tape T demand)
    {out : List ((ℕ×ℕ)×(I×Word))} (ret : run T source fields demand bits=.row out) :
    out.map (fun r=>r.1.1)=demand := by
  have h := PrivateFactorSearchLoop.recorded _ _ _ bits out ret
  have eq := congrArg (List.map Prod.fst) h
  simpa only [tasks,List.map_map,Function.comp_def,List.map_id'] using eq

theorem completed_count (scale : ℕ) (fields : List I) (demand : List ℕ)
    (witness : ∀p∈demand,∃f∈fields,scale*((univ : Finset (T p f)).filter
      (fun z=>(source p f z).failedFlag=true)).card≤Fintype.card (T p f)) :
    scale*((univ : Finset (Tape T demand)).filter (fun z=>(run T source fields demand z).failedFlag=true)).card≤
      demand.length*Fintype.card (Tape T demand) := by
  have price (pe : ℕ×ℕ) (hp : pe∈tasks demand) :
      scale*((univ : Finset (∀i,T pe.1 i)).filter
        (fun b=>(firstWord T source pe.1 b fields).failedFlag=true)).card≤Fintype.card (∀i,T pe.1 i) := by
    obtain ⟨p,m,eq⟩ := List.mem_map.mp hp
    subst pe
    obtain ⟨f,h,b⟩ := witness p m
    exact field_price T source scale p fields f h b
  have total := PrivateFactorSearchLoop.debit (fun p=>(f : I)→T p f)
    (fun p u=>firstWord T source p u fields) scale (tasks demand) price
  simpa only [tasks,List.length_map] using! total

theorem failPrice [∀p f,Nonempty (T p f)] {scale : ℕ} (sp : 0<scale)
    (fields : List I) (demand : List ℕ)
    (witness : ∀p∈demand,∃f∈fields,scale*((univ : Finset (T p f)).filter
      (fun z=>(source p f z).failedFlag=true)).card≤Fintype.card (T p f)) :
    PrivateVirtualUniform.prob (fun a : Tape T demand=>(run T source fields demand a).failedFlag=true)≤
      (demand.length:ℝ)/scale := by
  let bad := (univ : Finset (Tape T demand)).filter (fun a=>(run T source fields demand a).failedFlag=true)
  apply PrivateVirtualUniform.prob_le_card_data _ bad (by intro a; simp [bad])
  have bound := completed_count T source scale fields demand witness
  have h : (scale:ℝ)*((((univ : Finset (Tape T demand)).filter
      (fun a=>(run T source fields demand a).failedFlag=true)).card):ℝ)≤
      (demand.length:ℝ)*Fintype.card (Tape T demand) := by exact_mod_cast bound
  have active : Nonempty (Tape T demand) := PrivateFactorSearchLoop.liveCoins _ _
  have pos := @Fintype.card_pos _ _ active
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr sp)).mpr
  simpa only [mul_comm (scale:ℝ)] using h

end RetainedPivotTasks
set_option linter.hashCommand false in
#print axioms RetainedPivotTasks.failPrice
