module

public import BitTapePackQueueLap
public import BitPublicPivotCursor

@[expose] public section

/-! The queue uses the suffix left by each field search as the input to
the next search. No outcome certificate is demanded from an unreached
suffix, even if there are many pending labels on an early exit. -/
namespace BitTape.Packing.Queue
open BitXCode (T num)
open TreeIO (tape width state)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open ReachedAuxiliaryPivot (Returned)
open BitTape.Compact (bin)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 56000
variable {N s : ℕ}

open BitPublicPivotCursor (fields queue)
open SmallFactorStreamedTrials (thenRead ret transform)
open PrivateFactorSearchLoop (consReturned)
variable {P : Draw.Block Pair.Port} {ctx : T} {M K n : ℕ} {bits tail : List Bool}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {S : BitAuxiliaryNumberSchedule.Schedule}
  {xs : List LateAuxiliaryOrderedPivot.Draw}
  {setup : Fin xs.length→Outcome N (FieldIncidences.Form (n+2))}
  {bad : Fin xs.length→ℤ} {ps : List ℕ} {o : Returned N xs.length}

def charge (M K n : ℕ) := n*(unit M K+(M+1))

theorem shift (M K n : ℕ) :
    charge M K (n+1)=charge M K n+(unit M K+(M+1)) := Nat.succ_mul _ _

theorem covers (M K n : ℕ) : n*(M+1) ≤ charge M K n :=
  Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem travel (short : width ctx≤M) (next : ∀ p∈ps,width (num p)≤M)
    (paid : ∀ p∈ps,∀ w v rest,fields rh grh N S xs setup bad p w=some (v,rest) →
      ∃ a,w=a++rest ∧ Paid P ctx M K p v a)
    (run : queue rh grh N S xs setup bad ps bits=some (o,tail)) (y : L) :
    ∃ a,bits=a++tail ∧ Valid M ps.length o ∧
      (lap P).Travel .src (place ctx (batch num ps) y)
        (terminal ctx y o) a (charge M K ps.length+y.length) := by
  induction ps generalizing bits o y with
  | nil =>
    change some ((.row [] : Returned N xs.length),bits) = some (o,tail) at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
    refine ⟨[],rfl,⟨Nat.zero_le _,?_⟩,?_⟩
    · intro ws e r h;cases e;cases h
    · exact (Draw.Runs.refl _ _).mono (Nat.zero_le _)
  | cons p ps ih =>
    have ne := fun j (hj : j∈ps)=>next j (List.mem_cons_of_mem p hj)
    have rest := fun j (hj : j∈ps)=>paid j (List.mem_cons_of_mem p hj)
    rw [queue] at run
    unfold thenRead at run
    cases g : fields rh grh N S xs setup bad p bits with
    | none => rw [g] at run;cases run
    | some u =>
      obtain ⟨v,t⟩ := u
      rw [g] at run
      obtain ⟨a,ha,c⟩ := paid p List.mem_cons_self bits v t g
      have first := step c short (batch num ps) y
      have left := (batch_length num ps ne).trans (covers M K ps.length)
      cases v with
      | failed =>
        change some ((.failed : Returned N xs.length),t)=some (o,tail) at run
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
        refine ⟨a,ha,⟨Nat.zero_le _,fun ws e=>by cases e⟩,first.mono ?_⟩
        rw [List.length_cons,shift,disposal];omega
      | factor d hd =>
        change some ((.factor d hd : Returned N xs.length),t)=some (o,tail) at run
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
        have b := c.2.1
        rw [replyTree,TreeIO.pair_width] at b
        refine ⟨a,ha,⟨?_,fun ws e=>by cases e⟩,first.mono ?_⟩
        · rw [List.length_cons,Finish.size,Nat.succ_mul]
          have := dwidth d
          omega
        · rw [List.length_cons,shift,disposal];omega
      | row w =>
        change transform (queue rh grh N S xs setup bad ps) (consReturned (p,1) w) t=some (o,tail) at run
        unfold transform thenRead at run
        cases e : queue rh grh N S xs setup bad ps t with
        | none => rw [e] at run;cases run
        | some q =>
          obtain ⟨r,u⟩ := q
          rw [e] at run
          change some (consReturned (p,1) w r,u)=some (o,tail) at run
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
          obtain ⟨b,hb,valid,walk⟩ := ih ne rest e ((segment (pivotTree ((p,1),w))).reverse++y)
          rw [retained] at walk
          have m := step_size c
          refine ⟨a++b,by rw [ha,hb,List.append_assoc],longer valid m,(first.trans walk).mono ?_⟩
          rw [List.length_cons,shift,disposal,List.length_append,List.length_reverse,segment,
            List.length_append,TreeIO.tape_len,List.length_singleton]
          omega

end BitTape.Packing.Queue
#print axioms BitTape.Packing.Queue.travel
