module

public import BitYPublicCoeff

@[expose] public section

/-! Build the list of frames using a charged traversal of the k-only
plan. The input N affects the bit operations in each frame. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible
open BitYSeed (Bounded)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree auxiliaryHeight)
open BitAuxiliaryNumberSchedule (Schedule Frame Row)
open BitYProbeCount (frame lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
namespace Plan
open BitYSeed (binary fast_auxiliaryHeight binary_count)
variable {k N : ℕ} {a b c x ρ : T} {i j l : ℕ}

def row (k n t : T) := T.mk (term k n (.fst t))
  (.mk (term k n (.fst (.snd t))) (.mk (term k n (.snd (.snd t))) (.literal .nil)))
def rowCost (k N : ℕ) (t : Line) := price k N t.1 + price k N t.2.1 + price k N t.2.2 + 22

theorem row_run {t : Line} (hk : Within a ρ (num k) i) (hn : Within b ρ (num N) j)
    (ht : Within c ρ (lineTree t) l) :
    ∃ y, Within (row a b c) ρ y (3*(i+j+l)+rowCost k N t) ∧ RFrame (frameAt k N t) y := by
  have u := run hk hn ht.left
  have v := run hk hn ht.right.left
  have w := run hk hn ht.right.right
  exact ⟨_,(u.mk (v.mk (w.mk Within.literal))).mono (by unfold rowCost; omega),
    rfl,rfl,rfl,trivial⟩

def rowsBody : T :=
  .branch (.snd (.snd .arg)) (.literal .nil)
    (.mk (row (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))))
      (.app .self (.mk (.fst .arg) (.mk (.fst (.snd .arg)) (.snd (.snd (.snd .arg)))))))

def rowsCost (k N : ℕ) : List Line → ℕ
  | [] => 6
  | t::ts => rowCost k N t + rowsCost k N ts + 65

theorem rows_run (ts : List Line) (ρ : T) :
    ∃ y, Within rowsBody (frame (.pair (num k) (.pair (num N) (listTree ts))) rowsBody ρ)
      y (rowsCost k N ts) ∧ RL RFrame (ts.map (frameAt k N)) y := by
  induction ts with
  | nil => exact ⟨_,Within.arg.right.right.no .literal,rfl⟩
  | cons t ts ih =>
    let e := frame (.pair (num k) (.pair (num N) (listTree (t::ts)))) rowsBody ρ
    have arg : Within .arg e (.pair (num k) (.pair (num N) (listTree (t::ts)))) 2 := .arg
    obtain ⟨z,hz,rz⟩ := row_run (t:=t) arg.left arg.right.left arg.right.right.left
    obtain ⟨w,hw,rw⟩ := ih
    have s := Within.app Within.self (arg.left.mk (arg.right.left.mk arg.right.right.right)) hw
    exact ⟨_,(arg.right.right.yes (hz.mk s)).mono (by rw [rowsCost]; omega),_,_,rfl,rz,rw⟩

def schedule : T :=
  let k := index 2
  let n := index 1
  let t := T.snd .arg
  .mk (.app (.app (binary fast_auxiliaryHeight) k) n)
    (.mk (term k n (.fst t))
      (.mk (term k n (.fst (.snd t)))
        (.mk (row k n (.fst (.snd (.snd t))))
          (.mk (.app (.lam rowsBody) (.mk k (.mk n (.snd (.snd (.snd t))))))
            (.literal .nil)))))

def scheduleCost (k N : ℕ) (p : Plan) :=
  (k+N.size+2)^BitYSeed.exp fast_auxiliaryHeight + price k N p.2.1 + price k N p.2.2.1 +
    rowCost k N p.2.2.2.1 + rowsCost k N p.2.2.2.2 + 160

theorem schedule_run {p : Plan}
    (hk : Within (index 2) ρ (num k) 6) (hn : Within (index 1) ρ (num N) 4)
    (ht : Within .arg ρ (planTree p) 2) :
    ∃ y, Within schedule ρ y (scheduleCost k N p) ∧ RSchedule (build k N p) y := by
  have h := binary_count fast_auxiliaryHeight hk hn
  have b := run hk hn ht.right.left
  have c := run hk hn ht.right.right.left
  obtain ⟨z,hz,rz⟩ := row_run hk hn ht.right.right.right.left
  obtain ⟨w,hw,rw⟩ := rows_run (N:=N) (k:=k) p.2.2.2.2 ρ
  have e := Within.app .lam (hk.mk (hn.mk ht.right.right.right.right)) hw
  exact ⟨_,(h.mk (b.mk (c.mk (hz.mk (e.mk Within.literal))))).mono (by unfold scheduleCost; omega),
    rfl,rfl,rfl,rz,rw,trivial⟩

end Plan
end BitYPublic
#print axioms BitYPublic.Plan.schedule_run
