module

public import BitYBaseCalls
public import BitYSeedPair

@[expose] public section

/-! The charged closure contracts hold on the two values actually
bound in the initialization frame. -/
namespace BitYBaseCalls
open BitXCode BitYCost BitYSparseCode BitYSeedBuild BitYSeed BitYVisits
open BitSeedSelection.IntegerSchedule
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 28000

def c := T.lam digitBody
def e := T.lam fixBody
def Coefficients (N n : ℕ) (x : T) :=
  let f := x.right.right.right.right.left
  BaseC N n f.left ∧ BaseE N n f.right.left

variable {A B H U K ρ y : T} {N n h i j l k : ℕ}

theorem seed (a : Within A ρ (num N) i) (b : Within B ρ (num n) j)
    (height : Within H ρ (num h) l) :
    ∃ v, Within (makeSeed c e A B H) ρ v (i+j+l+BitYSeedBuild.price (n+2)) ∧ Coefficients N n v := by
  have t := within_eval% (makeSeed c e A B H) at ρ using
    [a,b,height,@offset_cost,@BitYBinary.word_counted,@BitYBinaryPoly.compiled]
  have le := charge_mono (BitYBinary.bounded (n+2))
  refine ⟨_,t.mono (by unfold BitYSeedBuild.price; omega),?_⟩
  exact ⟨⟨_,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl,_,rfl,rfl,rfl⟩⟩

theorem left (hk : Within K ρ (num k) i) (hn : Within U ρ (num N) j)
    (hit : Eval (closure (primary c e) K U) ρ y) :
    Coefficients N (mainDegree N-2) y := by
  let t := frame (primary c e) k N ρ
  have v := idx 1 (num N) (env:=t) rfl
  have deg := BitYDispatch.takeTwo (unary_count fast_mainDegree v)
  have ht := unary_count fast_mainHeight v
  obtain ⟨x,b,good⟩ := seed v deg ht
  have step := within_eval% (closure (primary c e) K U) at ρ using [hk,hn,b]
  rw [(unique (reached hit) (reached step.value)).1]
  exact good

theorem right (hk : Within K ρ (num k) i) (hn : Within U ρ (num N) j)
    (hit : Eval (closure (secondary c e) K U) ρ y) :
    Coefficients N (auxiliaryDegree k N-2) y := by
  let t := frame (secondary c e) k N ρ
  have v := idx 1 (num N) (env:=t) rfl
  have u := idx 2 (num k) (env:=t) rfl
  have deg := BitYDispatch.takeTwo (binary_count fast_auxiliaryDegree u v)
  have ht := binary_count fast_auxiliaryHeight u v
  obtain ⟨x,b,good⟩ := seed v deg ht
  have step := within_eval% (closure (secondary c e) K U) at ρ using [hk,hn,b]
  rw [(unique (reached hit) (reached step.value)).1]
  exact good

end
end BitYBaseCalls
set_option linter.hashCommand false in
#print axioms BitYBaseCalls.left
set_option linter.hashCommand false in
#print axioms BitYBaseCalls.right
