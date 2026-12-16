module

public import BitYPacketStep
public import BitYSetupBase
public import BitYDelayCost

@[expose] public section

/-! A delayed natural recursion with the three live arguments of private
capture. Preparing one predecessor does not evaluate the table below it. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYDelayed (smaller delay)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

def step (z u : T) :=
  ((((((((((BitYChoices.natCases.app (index 5)).app ((((index 1).app (index 4)).app (index
    3)).app (index 2))).app (((((index 1).app (index 0)).app (index 5)).app (index 4)).app (index
    3)).lam).lam.lam.lam.lam.lam.lam.app (index 4)).app (index 2)).app (index 1)).app (index
    0)).app z.lam.lam.lam.lam.lam).app u.lam.lam.lam.lam.lam).app (index
    3))

def setup (z u e : T) (n : ℕ) (t : T) :=
  push t (step z u).lam.lam.lam (push (num n) (step z u).lam.lam.lam.lam e)

def work (z u e : T) (n : ℕ) (t b c f : T) :=
  let d := step z u
  push f d (push c d.lam (push b d.lam.lam (setup z u e n t)))

def base (z u e b c f : T) : T :=
  let r := work z u e 0 .nil b c f
  .pair z (push .nil z.lam (push f z.lam.lam (push c z.lam.lam.lam (push b z.lam.lam.lam.lam r))))

def more (z u e : T) (n : ℕ) (t b c f : T) :=
  let r := work z u e (n+1) t b c f
  push t u (push f u.lam (push c u.lam.lam (push b u.lam.lam.lam
    (push (num n) u.lam.lam.lam.lam r))))

variable {z u e t b c f v : T} {n j : ℕ}

theorem end_run (z u e b c f : T) :
    Within (step z u) (work z u e 0 .nil b c f) (base z u e b c f) 500 := by
  have d := within_eval% (step z u) at (work z u e 0 .nil b c f) using []
  exact d.mono (by decide)

theorem more_run (h : Within u (more z u e n t b c f) v j) :
    Within (step z u) (work z u e (n+1) t b c f) v (15*(n+1).size+j+500) := by
  have d := within_eval% (step z u) at (work z u e (n+1) t b c f) using [h,@BitYReaders.successor]
  exact d.mono (by omega)

open BitYDelayCost (head enter number)
def handler (z u e : T) := T.pair (step z u).lam.lam.lam.lam e
def table (z u e cap : T) (n : ℕ) := delay smaller (num n) (handler z u e) cap

def before (z u e cap : T) : ℕ → T
  | 0 => .nil
  | n+1 => table z u e cap n

def ready (z u e cap : T) (n : ℕ) :=
  T.pair (step z u).lam.lam (setup z u e n (before z u e cap n))

theorem table_cost (z u e cap : T) (n : ℕ) :
    Call (table z u e cap n) .nil (ready z u e cap n) (15*n.size+50) := by
  cases n with
  | zero =>
    exact (head (BitYDelayCost.stop smaller (handler z u e) cap)
      (Call.body .lam) (Call.body .lam)).mono (by omega)
  | succ n =>
    exact (head (number n (handler z u e) cap) (Call.body .lam) (Call.body .lam)).mono (by omega)

def Run (z u e cap : T) (n : ℕ) (b c f bits : T) (K : ℕ) :=
  ∃ v y i j, Within (step z u) (work z u e n (before z u e cap n) b c f) v i ∧
    Call v bits y j ∧ i+j≤K

def Applies (r b c f bits : T) (K : ℕ) :=
  ∃ g h v y i j k l, Call r b g i ∧ Call g c h j ∧ Call h f v k ∧ Call v bits y l ∧
    i+j+k+l≤K

variable {cap bits : T} {K : ℕ}

theorem arguments (h : Run z u e cap n b c f bits K) :
    Applies (ready z u e cap n) b c f bits (K+2) := by
  obtain ⟨v,y,i,j,r,a,l⟩ := h
  exact ⟨_,_,v,y,1,1,i,j,Call.body .lam,Call.body .lam,Call.body r,a,by omega⟩

theorem run_zero (h : ∃ y, Call (base z u e b c f) bits y K) :
    Run z u e cap 0 b c f bits (K+500) := by
  obtain ⟨y,a⟩ := h
  exact ⟨_,y,_,_,end_run z u e b c f,a,by omega⟩

def Positive (u ctx bits : T) (K : ℕ) :=
  ∃ v y i j, Within u ctx v i ∧ Call v bits y j ∧ i+j≤K

theorem run_succ (h : Positive u (more z u e n (table z u e cap n) b c f) bits K) :
    Run z u e cap (n+1) b c f bits (15*(n+1).size+K+500) := by
  obtain ⟨v,y,i,j,r,a,l⟩ := h
  exact ⟨_,y,_,_,more_run r,a,by omega⟩

end
end BitYSlotControl
#print axioms BitYSlotControl.more_run
