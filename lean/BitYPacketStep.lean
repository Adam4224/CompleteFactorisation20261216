module

public import BitYPacketJoin
public import BitYPreLogic

@[expose] public section

/-! The handler of the emitted delayed natural-number recursion.
Only the immediate predecessor is requested, once per accepted packet. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

open BitYDelayed (smaller delay)
open BitYDelayCost (Prepare)

noncomputable def getOne := (index 6).app (index 1)
noncomputable def rest := ((T.arg.app T.nil.literal).lam.app (index 4)).app (index 1)
noncomputable def loop := shell getOne joinAux rest
noncomputable def step :=
  ((((((((BitYChoices.natCases.app (index 3)).app ((index 1).app (index 2))).app (((index
    1).app (index 0)).app (index 3)).lam).lam.lam.lam.lam.app (index 2)).app (index 0)).app
    ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((T.tag 1).literal.mk (T.nil.literal.mk
    T.nil.literal))).app (index 1))).lam.lam).app loop.lam.lam.lam).app (index
    1))
noncomputable def handler := curry 4 step
noncomputable def ctx4 (f : T) (n : ℕ) (p : T) (w : List Bool) (ρ : T) :=
  put [f,num n,p,.bits w] handler ρ
noncomputable def atLoop (f : T) (n : ℕ) (p : T) (w : List Bool) (ρ : T) :=
  put [num n,.bits w,p] (curry 3 loop) (ctx4 f (n+1) p w ρ)

theorem base (f p : T) (w : List Bool) (ρ : T) :
    Reads step (ctx4 f 0 p w ρ) 500 := by
  have r := within_eval% step at (ctx4 f 0 p w ρ) using [@BitYPre.nat_case_zero]
  exact ⟨_,r.mono (by decide),.inr ⟨_,w,rfl,.inr (.inl rfl)⟩⟩

theorem successor {P L H ρ l h y aCap : T} {n i j k a : ℕ}
    (test : Within P ρ (num (n+1)) i) (no : Within L ρ l j)
    (yes : Within H ρ (.pair h aCap) k)
    (chosen : Within h (.pair (num n) (.pair h aCap)) y a) :
    Within (.app (.app (.app BitYChoices.natCases P) L) H) ρ y (i+j+k+15*(n+1).size+a+28) :=
  BitYPre.nat_case_succ test no yes (Call.body chosen)

theorem more {f p ρ : T} {w : List Bool} {n i : ℕ}
    (h : Reads loop (atLoop f n p w ρ) i) :
    Reads step (ctx4 f (n+1) p w ρ) (i+15*(n+1).size+500) := by
  obtain ⟨_,h,v⟩ := h
  have r := within_eval% step at (ctx4 f (n+1) p w ρ) using [h,@successor]
  exact ⟨_,r.mono (by omega),v⟩

end
end BitYReaders
#print axioms BitYReaders.base
#print axioms BitYReaders.more
