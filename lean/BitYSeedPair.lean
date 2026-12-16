module

public import BitYSeedBuild

@[expose] public section

/-! Cost of preparing both closures at the actual initialization
degrees. Each contributes coefficient zero to the logarithmic rate. -/
namespace BitYSeedBuild
open BitXCode BitYCost BitYSparseCode BitYDispatch BitYSeed
open BitSeedSelection.IntegerSchedule
open BitYBackend (Rate)
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 20000

def primary (c e : T) := T.app (.lam (ix 0))
  (makeSeed c e (ix 1) (subTwo (.app (unary fast_mainDegree) (ix 1)))
    (.app (unary fast_mainHeight) (ix 1)))
def secondary (c e : T) := T.app (.lam (ix 0))
  (makeSeed c e (ix 1) (subTwo (.app (.app (BitYSeed.binary fast_auxiliaryDegree) (ix 2)) (ix 1)))
    (.app (.app (BitYSeed.binary fast_auxiliaryHeight) (ix 2)) (ix 1)))

def closure (p K U : T) := T.app (.app (.app (.lam (.lam (.lam p))) K) U) z
def frame (p : T) (k N : ℕ) (ρ : T) :=
  push .nil p (push (num N) (.lam p) (push (num k) (.lam (.lam p)) ρ))

def opening (k N : ℕ) :=
  setup k N + (N.size+2)^BitYSeed.exp fast_mainHeight +
    (k+N.size+2)^BitYSeed.exp fast_auxiliaryHeight

def total (k N : ℕ) := opening k N + opening k N + price (mainDegree N) + price (auxiliaryDegree k N) + 200

variable {K U ρ : T} {k N i j : ℕ}

theorem primary_count (c e : T) (hk : Within K ρ (num k) i) (hn : Within U ρ (num N) j) :
    ∃ y, Within (closure (primary c e) K U) ρ y
      (i+j+opening k N+price (mainDegree N)) := by
  let t := frame (primary c e) k N ρ
  have v := idx 1 (num N) (env:=t) rfl
  have deg := takeTwo (unary_count fast_mainDegree v)
  have ht := unary_count fast_mainHeight v
  obtain ⟨y,b⟩ := build_seed c e v deg ht
  have step := within_eval% (closure (primary c e) K U) at ρ using [hk,hn,b]
  have cap : 2 ≤ mainDegree N := by unfold mainDegree degree; omega
  rw [Nat.sub_add_cancel cap] at step
  exact ⟨_,step.mono (by unfold opening setup; omega)⟩

theorem secondary_count (c e : T) (hk : Within K ρ (num k) i) (hn : Within U ρ (num N) j) :
    ∃ y, Within (closure (secondary c e) K U) ρ y
      (i+j+opening k N+price (auxiliaryDegree k N)) := by
  let t := frame (secondary c e) k N ρ
  have v := idx 1 (num N) (env:=t) rfl
  have u := idx 2 (num k) (env:=t) rfl
  have deg := takeTwo (binary_count fast_auxiliaryDegree u v)
  have ht := binary_count fast_auxiliaryHeight u v
  obtain ⟨y,b⟩ := build_seed c e v deg ht
  have step := within_eval% (closure (secondary c e) K U) at ρ using [hk,hn,b]
  have cap : 2 ≤ auxiliaryDegree k N := by unfold auxiliaryDegree degree; omega
  rw [Nat.sub_add_cancel cap] at step
  exact ⟨_,step.mono (by unfold opening setup; omega)⟩

theorem total_rate (X : ℕ → Type) (late : 15 ≤ k) :
    Rate (X:=X) 0 (fun N _ => total k N) := by
  let C := Rate.c (X:=X)
  have n := Rate.bits (X:=X)
  obtain ⟨m,f⟩ := small_setup k
  have s : Rate (X:=X) 0 (fun N _ => setup k N) :=
    ((n.add (C 2)).pow m).mono (Filter.Eventually.of_forall fun _ _ => f _)
  have u := (s.add ((n.add (C 2)).pow (BitYSeed.exp fast_mainHeight))).add
    ((((C k).add n).add (C 2)).pow (BitYSeed.exp fast_auxiliaryHeight))
  have t := ((C 2).left (n.add (C 1))).add (C 3)
  have a : Rate (X:=X) 0 (fun N _ => mainDegree N) :=
    t.mono (Filter.Eventually.of_forall fun _ _ => degree_cap _ _ _)
  have b : Rate (X:=X) 0 (fun N _ => auxiliaryDegree k N) :=
    t.mono (Filter.Eventually.of_forall fun _ _ => degree_cap _ _ _)
  exact (((u.add u).add (price_rate a (BitYBinary.main X))).add
    (price_rate b (BitYBinary.auxiliary X (by omega)))).add (C 200)

end
end BitYSeedBuild
set_option linter.hashCommand false in
#print axioms BitYSeedBuild.total_rate
