module

public import BitYSlotCredit

@[expose] public section

namespace BitYSlotControl
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000
variable {x y z ρ f w u v r b c t d g a p e cap : T} {i j k l K n : ℕ}
open BitYPrivate (rowTree pairCodeTree)
open KalaiClassLaw (Reduced disc)
open PrivateCanonicalProduct (PairCode)
open PrivateChronological (Row Slot)
variable {N M P A D R W B : ℕ}
variable {V : Credit}

def Answered (f y : T) (K : ℕ) :=
  y=.nil ∨ ∃ x t, y=.pair (.pair x t) .nil ∧ Finish f x t K

theorem used (q : Within query (push r screenBody ρ) v i) (call : Call v w y j)
    (tape : Within tailBits (push r screenBody ρ) w 20)
    (paid : Answered (replyFn ρ r) y K) :
    ∃ out, Within screenBody (push r screenBody ρ) out (i+j+K+600) := by
  let env := push r screenBody ρ
  have h : ∃ out, Within useBody (tryEnv env v (replyFn ρ r) w) out (j+K+500) := by
    rcases paid with rfl | ⟨x,t,rfl,h⟩
    · obtain ⟨o,u⟩ := missing env (replyFn ρ r) call
      exact ⟨o,u.mono (by omega)⟩
    exact present_reply env call h
  obtain ⟨out,h⟩ := h
  refine ⟨out,?_⟩
  conv => arg 1; rw [screen_eq]
  exact (Within.app (.app (.app .lam q .lam) .lam .lam) tape h).mono (by omega)

def state (M : ℕ) (V : Credit) : Invariant := fun n b c f w P =>
  ∃ (s W L : ℕ) (bits : List Bool), b=num s ∧ s+n=M ∧ w=.bits bits ∧ V c W ∧ Saved f L ∧ P=W+L

noncomputable def previous (d g a p e cap : T) (n : ℕ) :=
  table zero (positive live) (ctx zero (positive live) d g a p e) cap n

variable {s L : ℕ}

theorem saved_reply (cont : Continue d g a p e cap R M.size A n (state M V))
    (full : s+(n+1)=M) (credit : V c P) (saved : Saved f L) {bits : List Bool} :
    Resume (previous d g a p e cap n) s c f (.bits bits)
      (charge R M.size A n (P+L)+15*M.size+52) := by
  obtain ⟨_,h,u⟩ := cont (num (s+1)) c f (.bits bits) (P+L)
    ⟨s+1,P,L,bits,rfl,by omega,rfl,credit,saved,rfl⟩
  exact ⟨_,_,_,h,u,by omega⟩

noncomputable def frameAt (d g a p e cap : T) (n s : ℕ) (c f w u t : T) :=
  entry d g a p e cap n (num s) c f w u t

theorem later (cont : Continue d g a p e cap R M.size A n (state M V))
    (full : s+(n+1)=M) (saved : Saved f L) (reply : Spent V y B) (r : T) :
    Answered (replyFn (frameAt d g a p e cap n s c f w u t) r) y
      (charge R M.size A n (B+L)+30*M.size+2400) := by
  let env := frameAt d g a p e cap n s c f w u t
  let prev := previous d g a p e cap n
  have rows : ∀ x, Tagged x → Saved (savedFn env r x) (L+1300) :=
    fun _ hx => save (fun _ => idx 7 f rfl) saved hx
  have ss : s.size ≤ M.size := Nat.size_le_size (by omega)
  cases reply with
  | empty => exact Or.inl rfl
  | @halt B z bits =>
    have h := dispatch_ended (w:=T.bits bits) env r z (rows (ended z) ⟨2,by decide,_,rfl⟩)
    obtain ⟨_,_,_,_,m,p,q⟩ := h
    exact Or.inr ⟨_,_,rfl,_,_,_,_,m,p,by unfold charge; omega⟩
  | @drop B c' bits P credit le =>
    let q := push c' (jump 0) (replying env r (gone c'))
    have resume := saved_reply (bits:=bits) cont full credit (rows (gone c') ⟨0,by decide,_,rfl⟩)
    have z := jump_run (off:=0) (by decide) (idx 7 prev (env:=q) rfl)
      (idx 10 (num s) (env:=q) rfl) (idx 0 c' (env:=q) rfl) (idx 1 _ (env:=q) rfl) resume
    obtain ⟨_,_,_,_,m,p,l⟩ := dispatch_gone env r c' z
    exact Or.inr ⟨_,_,rfl,_,_,_,_,m,p,by unfold charge at *; omega⟩
  | @keep B c' z bits P credit le =>
    let q := push z (jump 1) (push c' (jump 1).lam (replying env r (kept c' z)))
    have resume := saved_reply (bits:=bits) cont full credit (rows (kept c' z) ⟨1,by decide,_,rfl⟩)
    have step := jump_run (off:=1) (by decide) (idx 8 prev (env:=q) rfl)
      (idx 11 (num s) (env:=q) rfl) (idx 1 c' (env:=q) rfl) (idx 2 _ (env:=q) rfl) resume
    obtain ⟨_,_,_,_,m,p,l⟩ := dispatch_kept env r c' z step
    exact Or.inr ⟨_,_,rfl,_,_,_,_,m,p,by unfold charge at *; omega⟩
end
end BitYSlotControl
#print axioms BitYSlotControl.later
