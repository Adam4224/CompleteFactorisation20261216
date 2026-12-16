module

public import BitYSparseLive
public import BitYArithmeticCompare

@[expose] public section

/-! The complete core bound has only the dimensions and the stored
incidence count as parameters. Comparing the packet mark descends
through at most the bit length of the row count, even for a malformed
out-of-range mark. -/
namespace BitYSparseCore
open BitXCode BitYCost BitYSparseCode
open BitSparseCorePrice (Packed Vector)
open BitSparseLiveReserve (Mounted)
open BitSparsePackedPacket (Packet Buffer load loadCost)
open BitSparsePaidMounted (core coreBudget)
open SparseSolverField (width)
open SparseSequentialProducts (edges)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {m c n w i j k : ℕ} {x y z p q r ρ : T}
variable {M : Mounted m c} {a : Packet m c (width m)}
open BitSparseSeedClock (seed)
open BitSparsePaidTrial (trial)
open BitSparsePaidRecover (Good)
open SparseBitPolynomial (Word)

noncomputable section
open BitYSparseSeed (widthFast seedBody)

def coreReady : T := .app (.lam liveBody)
  (.mk (.mk (.fst (index 2)) (.mk .arg (degVal (index 1))))
    (.mk (.snd (index 2)) (.snd (index 1))))
def coreSeed : T := .branch (.fst .arg)
  (receipt (lit 0) (plus (.snd .arg) (lit 4)))
  (.app (.lam coreReady) (.app (BitYSeed.unary widthFast) (.fst (.fst (index 1)))))
def coreBody : T :=
  .branch (.app (.app ltCode (.fst (argV .arg))) (.fst (.fst .arg)))
    (receipt (lit 0) (lit 2))
    (.app (.lam coreSeed) (.app (.lam seedBody) (.fst (.fst .arg))))

def coreCost (m c S : ℕ) :=
  38*m.size+BitYSparseSeed.cost m+(m.size+2)^BitYSeed.exp widthFast+
    liveCost m c S (width m)+tick (coreBudget m c S (width m))+192

theorem core_counted : CoreSpec coreBody coreCost := by
  intro m c M a x y hm hp ρ
  let args := T.pair (.pair (num m) (num c)) (.pair x y)
  let env := push args coreBody ρ
  have cap : Within .arg env args 2 := Within.arg
  have mark := cap.right.right.fst
  rw [show y.left=num a.mark from hp.1] at mark
  have test : Within (.app (.app ltCode (.fst (argV .arg))) (.fst (.fst .arg)))
      env (.bit (decide (a.mark<m))) (38*m.size+46) := by
    obtain ⟨_,le,h⟩ := mark
    obtain ⟨_,lt,g⟩ := cap.left.left
    exact Within.mono (BitYArithmetic.lt_counted h g) (by omega)
  by_cases inside : a.mark<m
  · rw [decide_eq_true inside] at test
    obtain ⟨r,er,hr⟩ := BitYSparseSeed.seed_counted (Nat.zero_lt_of_lt inside) env
    have run := Within.lam.app cap.left.left er
    cases eq : (seed m).1 with
    | none =>
      rw [eq] at hr
      change r=.nil at hr
      subst r
      obtain ⟨val,work⟩ := core_none M a inside eq
      have ok : (seed m).2+4≤coreBudget m c M.visits (width m) :=
        work.symm.le.trans (core M a).fits
      rw [val,work]
      refine ⟨.nil,(test.yes (Within.lam.app run (Within.arg.left.no
        (paid_eval .literal (plusB Within.arg.right .literal ok))))).mono ?_,rfl⟩
      unfold coreCost
      omega
    | some f =>
      rw [eq] at hr
      obtain ⟨u,rfl,hu⟩ := hr
      let seedResult := T.pair (.pair u .nil) (num (seed m).2)
      let sub := push seedResult coreSeed env
      have sz := BitYSeed.unary_count widthFast (idx 1 args (env:=sub) rfl).left.left
      let ready := push (num (width m)) coreReady sub
      have s := idx 1 seedResult (env:=ready) rfl
      have pair := idx 2 args (env:=ready) rfl
      have input := (pair.left.mk (Within.arg.mk s.left.left)).mk (pair.right.mk s.right)
      obtain ⟨t,et,ht⟩ := live_counted hm hp hu inside eq ready
      have body := Within.lam.app input et
      refine ⟨_,(test.yes (Within.lam.app run
        (Within.arg.left.yes (Within.lam.app sz body)))).mono ?_,ht⟩
      unfold coreCost
      omega
  · rw [decide_eq_false inside] at test
    obtain ⟨val,work⟩ := core_stop M a inside
    rw [val,work]
    exact ⟨.nil,(test.no (paid_eval .literal .literal)).mono (by unfold coreCost; omega),rfl⟩

end

end BitYSparseCore
set_option linter.hashCommand false in
#print axioms BitYSparseCore.core_counted
