module

public import BitYLastControl

@[expose] public section

/-! Charge every exit of the private-result case analysis, including
slot failure. The rows arm is prepared eagerly for every returned result.
Only the selected closure is applied to the random tape. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

variable {a b c d x y z ρ w u v f g p : T} {i j k : ℕ}

theorem splitCall (h : Within (.app p (.literal w)) ρ y i) :
    WithinCall p ρ w y i := by
  obtain ⟨_,le,h⟩ := h
  cases h with
  | app q r t =>
    cases r
    exact ⟨_,_,_,exact_cost q,Call.body (exact_cost t),by omega⟩

theorem miss (h : Within a ρ .nil i) :
    WithinCall (branch a b c) ρ w (.pair (.pair .nil w) .nil) (i+1200) := by
  have r := within_eval% (T.app (branch a b c) (.literal w)) at ρ using [h]
  exact (splitCall r).mono (by omega)

theorem hit (h : Within a ρ (.pair x .nil) i)
    (q : WithinCall (applyTo b c) (push x (applyTo b c) ρ) w y j) :
    WithinCall (branch a b c) ρ w y (i+j+1200) := by
  obtain ⟨_,_,_,s,t,l⟩ := q
  have r := within_eval% (branch a b c) at ρ using [h,s]
  exact ⟨_,_,_,r,t,by omega⟩

noncomputable def retEnv (a b c x y z v ρ : T) :=
  put [x,y,z,v] (curry 4 (returned a b c)) ρ
noncomputable def rowEnv (a b c x y z v ρ : T) :=
  push .nil (branch a b c) (retEnv a b c x y z v ρ)
def four (x y z v : T) :=
  T.pair (.tag 2) (.pair x (.pair y (.pair z (.pair v .nil))))

theorem rows (h : WithinCall (branch a b c) (rowEnv a b c x y (.pair (.tag 0) z) v
      (.pair (four x y (.pair (.tag 0) z) v) ρ)) w u i) :
    WithinCall (whole d a b c) (.pair (four x y (.pair (.tag 0) z) v) ρ) w u (i+1500) := by
  obtain ⟨_,_,_,s,t,l⟩ := h
  have r := within_eval% (whole d a b c) at (.pair (four x y (.pair (.tag 0) z) v) ρ) using [s]
  exact ⟨_,_,_,r,t,by omega⟩

theorem halt1 (h : Within (branch a b c) (rowEnv a b c x y (.pair (.tag 1) z) v
      (.pair (four x y (.pair (.tag 1) z) v) ρ)) f i) :
    WithinCall (whole d a b c) (.pair (four x y (.pair (.tag 1) z) v) ρ) w
      (.pair (.pair .nil w) .nil) (i+1500) := by
  have r := within_eval% (T.app (whole d a b c) (.literal w)) at
    (.pair (four x y (.pair (.tag 1) z) v) ρ) using [h]
  exact (splitCall r).mono (by omega)

theorem halt2 (h : Within (branch a b c) (rowEnv a b c x y (.pair (.tag 2) z) v
      (.pair (four x y (.pair (.tag 2) z) v) ρ)) f i) :
    WithinCall (whole d a b c) (.pair (four x y (.pair (.tag 2) z) v) ρ) w
      (.pair (.pair .nil w) .nil) (i+1500) := by
  have r := within_eval% (T.app (whole d a b c) (.literal w)) at
    (.pair (four x y (.pair (.tag 2) z) v) ρ) using [h]
  exact (splitCall r).mono (by omega)

theorem halt3 (h : Within (branch a b c) (rowEnv a b c x y (.pair (.tag 3) z) v
      (.pair (four x y (.pair (.tag 3) z) v) ρ)) f i) :
    WithinCall (whole d a b c) (.pair (four x y (.pair (.tag 3) z) v) ρ) w
      (.pair (.pair (.pair z.left .nil) w) .nil) (i+1500) := by
  have r := within_eval% (T.app (whole d a b c) (.literal w)) at
    (.pair (four x y (.pair (.tag 3) z) v) ρ) using [h]
  exact (splitCall r).mono (by omega)

theorem exhausted :
    WithinCall (whole d a b c) (.pair (.pair (.tag 1) x) ρ) w
      (.pair (.pair .nil w) .nil) 1500 := by
  have r := within_eval% (T.app (whole d a b c) (.literal w)) at
    (.pair (.pair (.tag 1) x) ρ) using []
  exact (splitCall r).mono (by decide)

end
end BitYLast
#print axioms BitYLast.rows
