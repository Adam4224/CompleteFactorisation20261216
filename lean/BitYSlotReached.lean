module

public import BitYSlotContinue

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
variable {V : Credit} {s L : ℕ} {bits : List Bool}

theorem screen_step (ready : Ready g N B R V)
    (cont : Continue d g a p e cap R M.size A n (state M V))
    (full : s+(n+1)=M) (credit : V c P) (saved : Saved f L)
    (room : ∃ m, c.right.right.left=num m ∧ m<R) (row : Row N)
    (ok : 0<row.endpoint.a ∧ row.endpoint.a≤N ∧ row.endpoint.a.gcd N=1) :
    ∃ out, Within screenBody (push (rowTree row) screenBody
      (frameAt d g a p e cap n s c f w u (.bits bits))) out
      (charge R M.size A n (P+L)+30*M.size+B+3200) := by
  let env := frameAt d g a p e cap n s c f w u (.bits bits)
  let q := push (rowTree row) screenBody env
  obtain ⟨y,i,b,h,reply,pay⟩ := ready.pay c P credit room s row.endpoint.a ok.1 ok.2.1 ok.2.2 bits
  obtain ⟨v,j,k,t,call,bound⟩ := queried h (idx 16 g (env:=q) rfl) (idx 7 (num s) (env:=q) rfl)
    (idx 6 c (env:=q) rfl) (idx 0 (rowTree row) (env:=q) rfl) rfl
  have word : Within tailBits q (.bits bits) 20 :=
    (Within.app .lam (idx 2 (.pair (.pair u .nil) (.bits bits)) (env:=q) rfl) Within.arg.right).mono (by decide)
  obtain ⟨out,l⟩ := used t call word (later cont full saved reply (rowTree row))
  exact ⟨out,l.mono (by unfold charge; omega)⟩

def perSlot (N M B : ℕ) := operationFee N + 15*M.size + B + 5200

theorem next_action (I J : Reduced N) (big : 4≤N) (installed : Installed)
    (ready : Ready g N B R V)
    (cont : Continue d g a (pairCodeTree (.ofAccepted I)) e cap R M.size A n (state M V))
    (full : s+(n+1)=M) (credit : V c P) (saved : Saved f L)
    (room : ∃ m, c.right.right.left=num m ∧ m<R)
    (ans : BitYClassRetry.answer J u)
    (hn : Within (index 35) (frameAt d g a (pairCodeTree (.ofAccepted I)) e cap n s c f w u (.bits bits)) (num N) 72) :
    ∃ out, Within participate (frameAt d g a (pairCodeTree (.ofAccepted I)) e cap n s c f w u (.bits bits))
      out (charge R M.size A n (P+L)+15*M.size+perSlot N M B-550) := by
  let p := pairCodeTree (.ofAccepted I)
  let env := frameAt d g a p e cap n s c f w u (.bits bits)
  let slot := PrivateChronological.step N (.ofAccepted I) (.ofAccepted J)
  have op := paid_draw I J installed hn (idx 13 p (env:=env) rfl) (idx 0 u (env:=env) rfl) ans
  let K := charge R M.size A n (P+L)+30*M.size+B+3200
  have endgame (j : ℕ) (_ : slot=.factor j) : Finish f (factored (num j) (num s)) (.bits bits) K := by
    have l : L ≤ K := by unfold K charge; omega
    exact saved.mono l _ _ ⟨0,by decide,_,rfl⟩
  obtain ⟨v,h⟩ := action slot op endgame (fun row hit =>
    screen_step ready cont full credit saved room row (valid_row I J big hit))
  exact ⟨v,h.mono (by unfold K perSlot; omega)⟩
end
end BitYSlotControl
#print axioms BitYSlotControl.next_action
