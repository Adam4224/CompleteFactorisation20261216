module

public import BitYLastEarly

@[expose] public section

/-! Projection-based forms of the branch rules. Erased constructor
tails may be arbitrary, and a zero tag may even be read from nil. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Project
variable {a b c d x y z ρ w u v f g p : T} {i j k : ℕ}

theorem tag (eq : v.left = z) (n : ℕ) {γ : T} {r : ℕ} (h : Within (index n) γ v r) :
    Within (index n).fst γ z (r+1) := eq ▸ h.fst

theorem found {N l : ℕ} (h : BitYSetup.get (.pair v ρ) 12 = num N)
    (eq : v.left = .tag 0) (el : v.right.left = num l) :
    ∃ u, WithinCall (whole test a b c) (.pair v ρ) w
      (.pair (.pair u w) .nil) (checkPrice N l+1500) := by
  let e := put [v.right.left,v.right.right.left] (curry 2 early) (.pair v ρ)
  obtain ⟨u,t⟩ := check (idx 14 (num N) (env:=e) h) (idx 1 (num l) (env:=e) el)
  have z := within_eval% (T.app (whole test a b c) (.literal w)) at (.pair v ρ)
    using [t,tag eq 3]
  exact ⟨_,(splitCall z).mono (by omega)⟩

theorem exhausted (eq : v.left = .tag 1) :
    WithinCall (whole d a b c) (.pair v ρ) w (.pair (.pair .nil w) .nil) 1500 := by
  have r := within_eval% (T.app (whole d a b c) (.literal w)) at (.pair v ρ) using [tag eq 3]
  exact (splitCall r).mono (by decide)

def rest (v : T) := v.right.right.right
noncomputable def entered (a b c v ρ : T) :=
  rowEnv a b c v.right.left v.right.right.left (rest v).left (rest v).right.left (.pair v ρ)

theorem rows (eq : v.left = .tag 2) (ex : (rest v).left.left = .tag 0)
    (h : WithinCall (branch a b c) (entered a b c v ρ) w u i) :
    WithinCall (whole d a b c) (.pair v ρ) w u (i+1500) := by
  obtain ⟨_,_,_,s,t,l⟩ := h
  have r := within_eval% (whole d a b c) at (.pair v ρ) using [s,tag eq 3,tag ex 4]
  exact ⟨_,_,_,r,t,by omega⟩

theorem halt1 (eq : v.left = .tag 2) (ex : (rest v).left.left = .tag 1)
    (h : Within (branch a b c) (entered a b c v ρ) f i) :
    WithinCall (whole d a b c) (.pair v ρ) w
      (.pair (.pair .nil w) .nil) (i+1500) := by
  have r := within_eval% (T.app (whole d a b c) (.literal w)) at
    (.pair v ρ) using [h,tag eq 3,tag ex 4]
  exact (splitCall r).mono (by omega)

theorem halt2 (eq : v.left = .tag 2) (ex : (rest v).left.left = .tag 2)
    (h : Within (branch a b c) (entered a b c v ρ) f i) :
    WithinCall (whole d a b c) (.pair v ρ) w
      (.pair (.pair .nil w) .nil) (i+1500) := by
  have r := within_eval% (T.app (whole d a b c) (.literal w)) at
    (.pair v ρ) using [h,tag eq 3,tag ex 4]
  exact (splitCall r).mono (by omega)

theorem halt3 (eq : v.left = .tag 2) (ex : (rest v).left.left = .tag 3)
    (h : Within (branch a b c) (entered a b c v ρ) f i) :
    WithinCall (whole d a b c) (.pair v ρ) w
      (.pair (.pair (.pair (rest v).left.right.left .nil) w) .nil) (i+1500) := by
  have r := within_eval% (T.app (whole d a b c) (.literal w)) at
    (.pair v ρ) using [h,tag eq 3,tag ex 4]
  exact (splitCall r).mono (by omega)

end Project
end
end BitYLast
#print axioms BitYLast.Project.rows
