module

public import BitYExecuteLink
public import BitYRowsRate

@[expose] public section

/-! Complete argument list for the installed charged setup callback.
All lookups and application nodes are charged in this bound. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000
open BitYSetup (get Produced RSeed)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open RoughFieldProbeComposition (Records)
open NativeLiteralPrimeTest (test)
open BitYVisits (unique reached)

noncomputable def rest (γ : T) := T.pair (curry 6 next) γ
noncomputable def chargedEnv (k N n m : ℕ) (x y r : T) (t : List Bool) (γ : T) :=
  put [num k,num N,num n,num m,.nil,x,y,.nil,.nil,.nil,.nil,.nil,.nil,.nil,
    r,.nil,num 0,.bits t,rest γ] YPrograms.code.BitChargedSetup.charged γ

noncomputable def save (ρ r : T) (t : List Bool) (u : T) :=
  push u (.app (.lam (.fst .arg)) cost) (cap hook r (.bits t) ρ)

structure Loaded (k N n m : ℕ) (x y ρ : T) : Prop where
  config : get ρ 13 = num k
  input : get ρ 12 = num N
  main : get ρ 6 = num n
  aux : get ρ 5 = num m
  left : get ρ 1 = x
  right : get ρ 0 = y

variable {k N n m i : ℕ} {x y r ρ : T} {t : List Bool}

theorem layout (k N n m : ℕ) (x y r : T) (t : List Bool) (γ : T) :
    BitYSetup.Layout N n m r 0 t (rest γ) (chargedEnv k N n m x y r t γ) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem charge (h : Loaded k N n m x y ρ) {u v : T}
    (a : Within dataExpr (cap hook r (.bits t) ρ) u 3000)
    (b : Within BitYSetup.body (chargedEnv k N n m x y r t (save ρ r t u)) v i) :
    Visits hook (cap hook r (.bits t) ρ) (i+3500) := by
  let z := save ρ r t u
  have k₀ := idx 17 (num k) (env:=z) h.config
  have N₀ := idx 16 (num N) (env:=z) h.input
  have n₀ := idx 10 (num n) (env:=z) h.main
  have m₀ := idx 9 (num m) (env:=z) h.aux
  have xx := idx 5 x (env:=z) h.left
  have yy := idx 4 y (env:=z) h.right
  have rr := idx 3 r (env:=z) rfl
  have tt := idx 2 (.bits t) (env:=z) rfl
  have q : Within cost z v (i+400) := by
    exact ((Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
      (.app (.app (.app (.app (.app (.app .lam k₀ .lam) N₀ .lam) n₀ .lam) m₀ .lam) .literal .lam) xx
      .lam) yy .lam) .literal .lam) .literal .lam) .literal .lam) .literal .lam) .literal .lam) .literal
      .lam) .literal .lam) rr .lam) .literal .lam) .literal .lam) tt .lam) .lam b).mono (by
      omega))
  exact ⟨_,(Within.app .lam a (Within.app .lam q Within.arg.fst)).mono (by omega)⟩

end
end BitYExecute
#print axioms BitYExecute.charge
