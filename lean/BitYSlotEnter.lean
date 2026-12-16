module

public import BitYSlotControl

@[expose] public section

/-! Call the actual delayed recurrence on the saved slot environment.
All dictionary and cursor arguments are obtained by fixed projections. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYDelayed (smaller)
open BitYDelayCost (enter number)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

def fn (z u : T) :=
  (((((step z u).lam.lam.lam.lam.lam.lam.lam.lam.lam.app (index 7)).app (index 6)).app (index 5)).app (index 4))
def recCall (z u : T) :=
  (((BitYDelayed.call BitYDelayed.smaller).lam.lam.app (index 3)).app (fn z u))
def ctrl (z u : T) := ((((recCall z u).app (index 2)).app (index 1)).app (index 0))

def args (z u d g a p : T) (n : ℕ) (b c f ρ : T) :=
  put [d,g,a,p,num n,b,c,f] (curry 8 (ctrl z u)) ρ

def ctx (z u d g a p e : T) := put [d,g,a,p] (curry 9 (step z u)) e

def capture (n : ℕ) (e : T) := BitYDelayCost.closure smaller (num n) e

variable {z u d g a p b c f ρ w r e : T} {n B : ℕ}

theorem start (h : Within (index 3) e (num n) 8)
    (q : Within (fn z u) e (handler z u r) 72) :
    Within (recCall z u) e (ready z u r (capture n e) n) (15*n.size+160) := by
  cases n with
  | zero =>
    exact (enter h q (BitYDelayCost.stop smaller _ _) (Call.body .lam)
      (Call.body .lam)).mono (by omega)
  | succ n =>
    exact (enter h q (number n _ _) (Call.body .lam) (Call.body .lam)).mono (by omega)

theorem invoke (z u d g a p : T) (n : ℕ) (b c f ρ : T)
    (h : let e := args z u d g a p n b c f ρ
         Run z u (ctx z u d g a p e) (capture n e) n b c f w B) :
    let e := args z u d g a p n b c f ρ
    ∃ v y i j, Within (ctrl z u) e v i ∧ Call v w y j ∧ i+j≤B+15*n.size+200 := by
  let e := args z u d g a p n b c f ρ
  let r := ctx z u d g a p e
  have h7 := idx 7 d (env:=e) rfl
  have h6 := idx 6 g (env:=e) rfl
  have h5 := idx 5 a (env:=e) rfl
  have h4 := idx 4 p (env:=e) rfl
  have h3 := idx 3 (num n) (env:=e) rfl
  have h2 := idx 2 b (env:=e) rfl
  have h1 := idx 1 c (env:=e) rfl
  have h0 := idx 0 f (env:=e) rfl
  have handler_ok : Within (fn z u) e (handler z u r) 72 :=
    (Within.app (.app (.app (.app .lam h7 .lam) h6 .lam) h5 .lam) h4 .lam).mono (by decide)
  have beginRun := start h3 handler_ok
  obtain ⟨_,_,v,y,i,j,k,l,t1,t2,t3,t4,le⟩ := arguments h
  have o := t3.run (t2.run (t1.run beginRun h2) h1) h0
  exact ⟨v,y,_,l,o,t4,by omega⟩
end
end BitYSlotControl
#print axioms BitYSlotControl.invoke
