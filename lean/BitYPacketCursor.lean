module

public import BitYPacketPool
public import BitYPacketWidth

@[expose] public section

/-! The complete nine-argument numerical reader in the certified
program. Its charge is polynomial even for exhausted or rejected tapes. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
open BitYBaseCalls (Coefficients)
open BitYSeed (unary_count binary_count fast_mainHeight fast_mainScale fast_auxiliaryHeight fast_auxScale)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainDegree auxiliaryDegree)
open BitNumericalSetupCursor (mainScale auxScale)
open BitYArithmetic (primeCode)

noncomputable def mainExpr := (((((((YPrograms.code.BitNumericalSetupCursor.main.app (index 8)).app (index 7)).app (index
    6)).app T.nil.literal).app (index 3)).app (index 2)).app (index 0))
noncomputable def auxExpr := ((((((YPrograms.code.BitNumericalSetupCursor.auxiliary.app (index 12)).app (index 11)).app
    (index 9)).app T.nil.literal).app (index 7)).app (index 5))
noncomputable def poolExpr :=
  T.app (.app (.app pool auxExpr) (.app sizeCode (index 11))) (index 1)
noncomputable def reader := shell mainExpr joinAll poolExpr

theorem reader_eq : YPrograms.code.BitNumericalSetupCursor.run = curry 9 reader := rfl

noncomputable def context (k N n m : ℕ) (τ x y : T) (w : List Bool) (ρ : T) :=
  put [num k,num N,num n,num m,.nil,.pair primeCode.right τ,x,y,.bits w]
    YPrograms.code.BitNumericalSetupCursor.run ρ

noncomputable def total (k N n m : ℕ) :=
  mainPrice k N n + bill (auxiliaryPrice k N m) N.size N.size + 53*N.size + 4000

theorem run {k N n m : ℕ} [NeZero N] {x y : T} (a : Coefficients N n x)
    (b : Coefficients N m y) (τ : T) (w : List Bool) (ρ : T) :
    Reads reader (context k N n m τ x y w ρ) (total k N n m) := by
  let e := context k N n m τ x y w ρ
  obtain ⟨v,h,tag⟩ := mainCall k a τ e w
  have start : Reads mainExpr e (mainPrice k N n+100) := by
    have lk := idx 8 (num k) (env:=e) rfl
    have lN := idx 7 (num N) (env:=e) rfl
    have ln := idx 6 (num n) (env:=e) rfl
    have lt := idx 3 (.pair primeCode.right τ) (env:=e) rfl
    have lx := idx 2 x (env:=e) rfl
    have lw := idx 0 (.bits w) (env:=e) rfl
    refine ⟨_,?_,tag⟩
    exact (h.run (.app (.app (.app (.app (.app (.app .lam lk .lam) lN .lam)
      ln .lam) .literal .lam) lt .lam) lx .lam) lw).mono (by omega)
  let fee := bill (auxiliaryPrice k N m) N.size N.size + 53*N.size + 400
  refine Reads.mono (route (b:=joinAll) (c:=poolExpr) (j:=fee) (k:=1500)
    start ?_ (fun _ _ => joinAll_cost _)) (by unfold fee total; omega)
  intro z t
  let r := frame joinAll poolExpr (.pair (.tag 1) z) (.bits t) e
  have lk := idx 12 (num k) (env:=r) rfl
  have lN := idx 11 (num N) (env:=r) rfl
  have lm := idx 9 (num m) (env:=r) rfl
  have lt := idx 7 (.pair primeCode.right τ) (env:=r) rfl
  have ly := idx 5 y (env:=r) rfl
  have lw := idx 1 (.bits t) (env:=r) rfl
  have paced : Paced (closure6 YPrograms.code.BitNumericalSetupCursor.auxiliary k N m τ y r)
      (auxiliaryPrice k N m) := auxiliaryCall k b τ r
  have value : Within auxExpr r
      (closure6 YPrograms.code.BitNumericalSetupCursor.auxiliary k N m τ y r) 125 := by
    exact (Within.app (.app (.app (.app (.app (.app .lam lk .lam) lN .lam)
      lm .lam) .literal .lam) lt .lam) ly .lam).mono (by omega)
  exact (pool_counted paced value (BitYPre.size_apply lN) lw).mono (by unfold fee; omega)

theorem total_small (k : ℕ) : Small Nat.size (fun N =>
    total k N (mainDegree N-2) (auxiliaryDegree k N-2)) := by
  let C := Small.const (w:=Nat.size)
  have n := Small.scale (w:=Nat.size)
  have sum := ((secondary_small k).add ((C 30).mul n)).add (C 4000)
  exact (((primary_small k).add ((n.mul sum).add (C 500))).add ((C 53).mul n)).add (C 4000)

end
end BitYReaders
#print axioms BitYReaders.reader_eq
#print axioms BitYReaders.run
#print axioms BitYReaders.total_small
