module

public import BitYSlotContract
public import BitYSlotUse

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
def jump (off : ℕ) :=
  ((((T.arg.app T.nil.literal).lam.app (index (7+off))).app
    ((addCode.app (index (10+off))).app (num 1).literal)).app (index off)).app (index (1+off))

def Resume (x : T) (b : ℕ) (c f w : T) (K : ℕ) :=
  ∃ y i j, Call x .nil y i ∧ Applies y (num (b+1)) c f w j ∧ i+j≤K

theorem jump_run {off : ℕ} (small : off≤1)
    (h : Within (index (7+off)) ρ x (2*(7+off)+2))
    (u : Within (index (10+off)) ρ (num n) (2*(10+off)+2))
    (v : Within (index off) ρ c (2*off+2))
    (a : Within (index (1+off)) ρ f (2*(1+off)+2))
    (next : Resume x n c f w K) :
    ∃ y z i j, Within (jump off) ρ y i ∧ Call y w z j ∧ i+j≤K+15*n.size+240 := by
  obtain ⟨_,i,j,p,⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,b⟩,d⟩ := next
  have inc := BitYPre.add_apply u (Within.literal (y:=num 1))
  have get := Within.app .lam h (p.run .arg .literal)
  have q := h₃.run (h₂.run (h₁.run get inc) v) a
  exact ⟨_,_,_,_,q,h₄,by rw [show Nat.size 1=1 by decide]; omega⟩

noncomputable def replyFn (ρ r : T) := T.pair replyBody (push r screenBody ρ)
def endedBody := ((index 1).app ((T.tag 2).literal.mk (T.nil.literal.mk (T.nil.literal.mk ((index 0).mk (T.nil.literal.mk T.nil.literal))))))
def finalData (t : T) := T.pair (.tag 2) (.pair .nil (.pair .nil (.pair t (.pair .nil .nil))))

theorem dispatch_gone (ρ r c : T) (h :
    ∃ y z i j, Within (jump 0) (push c (jump 0) (replying ρ r (gone c))) y i ∧ Call y w z j ∧ i+j≤K) :
    Finish (replyFn ρ r) (gone c) w (K+500) := by
  obtain ⟨y,z,i,j,u,v,t⟩ := h
  have p := within_eval% nextSlot at (replying ρ r (gone c)) using [u]
  exact ⟨y,z,_,j,Call.body (Within.app .lam .lam p),v,by omega⟩

theorem dispatch_kept (ρ r c t : T) (h :
    ∃ y z i j, Within (jump 1) (push t (jump 1) (push c (jump 1).lam (replying ρ r (kept c t)))) y i ∧
      Call y w z j ∧ i+j≤K) : Finish (replyFn ρ r) (kept c t) w (K+500) := by
  obtain ⟨y,z,i,j,u,v,q⟩ := h
  have p := within_eval% nextSlot at (replying ρ r (kept c t)) using [u]
  exact ⟨y,z,_,j,Call.body (Within.app .lam .lam p),v,by omega⟩

theorem dispatch_ended (ρ r t : T) (h : Saved (savedFn ρ r (ended t)) K) :
    Finish (replyFn ρ r) (ended t) w (K+500) := by
  let env := push t endedBody (replying ρ r (ended t))
  obtain ⟨y,z,i,j,u,v,q⟩ := h (finalData t) w ⟨2,by decide,_,rfl⟩
  have a := idx 1 (savedFn ρ r (ended t)) (env:=env) rfl
  have l : Within endedBody env y (i+40) :=
    (u.run a (.mk .literal (.mk .literal (.mk .literal (.mk .arg (.mk .literal .literal)))))).mono (by omega)
  have p := within_eval% nextSlot at (replying ρ r (ended t)) using [l]
  exact ⟨y,z,_,j,Call.body (Within.app .lam .lam p),v,by omega⟩
end
end BitYSlotControl
#print axioms BitYSlotControl.dispatch_kept
