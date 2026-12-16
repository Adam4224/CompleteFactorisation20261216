module

public import BitYVisitLookup

@[expose] public section

namespace BitYVisit
open BitXCode BitYCost
open BitXCode (index)
open MainPrivateScreenScan (Counts bumpVisit)
set_option maxRecDepth 12000
set_option maxHeartbeats 2700000
variable {t ρ x y : T} {i j : Fin 5} {c : Counts} {W K : ℕ}
def refill (i : Fin 5) : T :=
  let old := T.app (index 1).fst (.literal (num i.val))
  .branch (.app (.app eqCode .arg) (.literal (num i.val))) old (.app succCode old)

def body : T :=
  let vals := (refill 0).mk ((refill 1).mk ((refill 2).mk ((refill 3).mk (refill 4))))
  .mk (.mk (.literal select) vals) (index 1).snd

def code := body.lam.lam
def frame (t : T) (j : Fin 5) (ρ : T) := T.pair (num j.val) (.pair body (.pair t (.pair body.lam ρ)))
def price (W K : ℕ) := 5*(K+15*W+500)+30

theorem refill_run (h : Reads c.visits t.left K) (w : (c.visits i).size ≤ W) :
    Within (refill i) (frame t j ρ) (num ((bumpVisit c j).visits i)) (K+15*W+500) := by
  let e := frame t j ρ
  have u : Within (index 1) e t 4 := Within.outer.left
  have val := (h i).run u.fst (Within.literal (y:=num i.val))
  have touched := BitYPre.eq_apply (show Within T.arg e (num j.val) 2 from .arg)
    (Within.literal (y:=num i.val))
  have bound := Nat.size_le_size (show j.val≤4 by omega)
  rw [show Nat.size 4=3 by decide] at bound
  by_cases eq : j=i
  · subst j
    rw [decide_eq_true rfl] at touched
    simp only [bumpVisit,Function.update_self]
    exact (touched.yes (BitYPre.succ_apply val)).mono (by omega)
  · rw [decide_eq_false (fun h => eq (Fin.ext h))] at touched
    simp only [bumpVisit,Function.update_of_ne (Ne.symm eq)]
    exact (touched.no val).mono (by omega)

theorem filled (h : Reads c.visits t.left K) (w : ∀ i, (c.visits i).size≤W) :
    Within body (frame t j ρ) (updated c j t) (price W K) := by
  have f := fun i => refill_run (j:=j) (ρ:=ρ) h (w i)
  have row := (f 0).mk ((f 1).mk ((f 2).mk ((f 3).mk (f 4))))
  exact (Within.mk (.mk .literal row) Within.outer.left.snd).mono (by unfold price; omega)

abbrev Rule := Arrow CountR (fun _ => Arrow (RF 5) (fun _ => CountR))

theorem rule (ρ : T) : Realizes Rule bumpVisit code ρ := by
  apply Realizes.lam
  intro c t h
  apply Realizes.lam
  rintro i _ rfl
  obtain ⟨k,l⟩ := reads_of h
  have u (i : Fin 5) : (c.visits i).size ≤ Finset.univ.sup (fun j => (c.visits j).size) :=
    Finset.le_sup (f:=fun j => (c.visits j).size) (Finset.mem_univ i)
  exact ⟨_,(filled (ρ:=ρ) (j:=i) l u).value,repr h⟩

end BitYVisit
#print axioms BitYVisit.rule
