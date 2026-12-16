module

public import BitTapeQuota

@[expose] public section

/-! Execute exactly the allowed number of ticks, with idle padding at
an inner halt. There is no requirement that the interrupted configuration
have valid data. Recover every on-time, valid candidate. -/
namespace BitTape.Quota
open BitTape.Compact (Stack bin setup source)
open BitXHeap (encode Safe)
open Draw (Covers)
open Arena (tally)
variable (B : Draw.Block Stack)
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

abbrev Bank := Stack ⊕ B.Aux
abbrev Port := Option (Bank B)

def keep : Port B → Bool
  | some (.inl .d) => true
  | _ => false

def program : Draw.Block (Port B) :=
  ((Sweep.identity _).drawCall (rule B.rule) (some B.start) none (stopped B.rule)).seq
    (Sweep.program (keep B)).draw

def entry (N j b : ℕ) := Block.fill B.Aux (source N j b)
def last (x : List Cell) : Store (Port B) Cell :=
  fun i => if keep B i then x else []

def Win (N j b : ℕ) (w : Stream) : Prop :=
  ∃ s xs d, Draw.Runs B.rule B.start (entry B N j b) B.done s xs b ∧
    Covers w 0 xs ∧ Safe N d ∧ s (.inl .d)=bits (encode N.size d)

def cost (N j b : ℕ) := 2*(b+1)+(N.size+j.size+b.size+b)+2

theorem result (N j b : ℕ) (w : Stream) :
    ∃ x xs, (program B).Exec (mount b (entry B N j b)) (last B x) xs (cost N j b) ∧
      Covers w 0 xs ∧ x.length ≤ b+1 ∧
      (Win B N j b w → ∃ d, Safe N d ∧ x=bits (encode N.size d)) := by
  obtain ⟨r,s,xs,a,h,e⟩ := run B.stopped B.start (entry B N j b) b 0 w
  have z := (Sweep.identity _).drawInvoke (m:=mount b (entry B N j b)) (s:=mount 0 s)
    (stopped B.rule) a (fun _ => rfl) (fun _ => rfl) (by intro i e;cases e)
  refine ⟨s (.inl .d),xs,?_,h,?_,?_⟩
  · apply z.sweep (keep B) (b:=N.size+j.size+b.size+b)
    · intro i _
      rcases i with _|(j'|aux)
      · simp [mount,fill]
      · cases j' <;> simp [mount,fill,entry,Block.fill,source,setup] <;> omega
      · exact Nat.zero_le _
    · funext i
      rcases i with _|(_|_)
      · rfl
      · rename_i a;cases a <;> rfl
      · rfl
  · simpa only [Nat.zero_add] using
      (show (s (.inl .d)).length ≤ 0+(b+1) from a.width (some (.inl .d)))
  · rintro ⟨t,ys,d,g,c,safe,out⟩
    have a := g.halts B.stopped 0 w c
    obtain ⟨stop,u,le,eq,_⟩ := a
    have t' : ((Draw.compile B.rule B.done).next w)^[2*b] (enter B.start (entry B N j b) 0)=
        enter B.done t (0+ys.length) := by
      rw [←Nat.sub_add_cancel le,Function.iterate_add_apply,eq,Machine.fixed stop]
    have same := congrArg State.tapes (e.symm.trans t')
    have v : s (.inl .d)=t (.inl .d) :=
      Draw.load_injective (congrFun same (.inl .d))
    exact ⟨d,safe,v.trans out⟩

end BitTape.Quota
#print axioms BitTape.Quota.result
