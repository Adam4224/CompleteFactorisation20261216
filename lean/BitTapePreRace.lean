module

public import BitTapePreAttempt

@[expose] public section

noncomputable section
namespace BitTape.Pre
open BitTape.Compact (bin)
open SmallFactorBranch (Divisor)
open BitXHeap (Safe)
open SmallDivisor (out)
open PreHit (packet z trials)
open BitCantorBudgetedTrial (execute)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 16384
variable {N Z i : ℕ} {w t : List Bool}

def curves := attempt.seek .d

def Reached (N Z : ℕ) (w : List Bool) (k : ℕ) : Prop :=
  ∃ d u, Safe N d ∧ u <+: w ∧ curves.Exec (ready N Z) (found N Z d) u k

theorem stop {d : ℕ} (h : Safe N d) :
    curves.Exec (found N Z d) (found N Z d) [] 1 :=
  Draw.Block.seek_stop _ _ _ (nonempty (show d≠0 by have := h.1;omega))

theorem first (pos : 0<N) (big : 1<N) {b : GenusTwoCompositeDraw.Bits N}
    (h : packet N w=some (b,t)) {d : Divisor N} (e : execute N Z pos big b=some d) :
    Reached N Z w (price N Z+2+1) := by
  obtain ⟨u,rfl,r⟩ := attempt_exec (Z:=Z) pos big h
  rw [e] at r
  change attempt.Exec _ (found N Z d.val) _ _ at r
  have s := Draw.Block.Exec.seek_step (P:=attempt) (i:=Port.d) r rfl (stop (Z:=Z) d.property)
  rw [List.append_nil] at s
  exact ⟨d.val,u,d.property,⟨_,rfl⟩,s⟩

theorem Reached.mono {m r : ℕ} (h : Reached N Z w m) (le : m≤r) : Reached N Z w r := by
  obtain ⟨d,u,h,l,e⟩ := h
  exact ⟨d,u,h,l,e.mono le⟩

theorem race (pos : 0<N) (big : 1<N) {b : GenusTwoCompositeDraw.Bits N}
    (h : packet N (w.drop (i*(8*N.size)))=some (b,t)) (e : (execute N Z pos big b).isSome=true) :
    Reached N Z w ((i+1)*(price N Z+2)+1) := by
  induction i generalizing w with
  | zero =>
    simp only [Nat.zero_mul,List.drop_zero] at h
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp e
    rw [Nat.one_mul]
    exact first pos big h hd
  | succ i ih =>
    have hlen : 8*N.size≤w.length := by
      obtain ⟨u,l,r,_⟩ := PreHit.tuple_fixed N.size 8 h
      have hh := congrArg List.length r
      rw [List.length_drop,List.length_append] at hh
      omega
    obtain ⟨a,v,g⟩ := tuple_total hlen
    cases ha : execute N Z pos big a with
    | some d =>
      exact (first pos big g ha).mono (by rw [Nat.succ_mul (i+1)];omega)
    | none =>
      obtain ⟨u,eq,r⟩ := attempt_exec (Z:=Z) pos big g
      rw [ha] at r
      change attempt.Exec _ (ready N Z) _ _ at r
      have hv := PreHit.Fixed.drop (PreHit.tuple_fixed N.size 8) g
      have j : packet N (v.drop (i*(8*N.size)))=some (b,t) := by
        rw [←hv,List.drop_drop,Nat.add_comm]
        rw [Nat.succ_mul] at h
        exact h
      obtain ⟨d,u',hd,⟨c,hc⟩,s⟩ := ih j
      refine ⟨d,u++u',hd,⟨c,by rw [List.append_assoc,hc,eq]⟩,?_⟩
      have m := Draw.Block.Exec.seek_step (P:=attempt) (i:=Port.d) r rfl s
      exact m.mono (by rw [Nat.succ_mul (i+1)];omega)

theorem complete (pos : 0<N) (big : 1<N) (h : PreHit.hit pos big w) :
    Reached N (z N) w (trials N*(price N (z N)+2)+1) := by
  obtain ⟨i,l,b,t,r,e⟩ := h
  exact (race pos big r e).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)

end BitTape.Pre
#print axioms BitTape.Pre.complete
