module

public import BitTapeMergeCore

@[expose] public section

/-! Each rewind pops a cell per tick, including the final blank check.
The heads left on the inputs point to the unvisited suffixes. -/
namespace BitTape.Merge
set_option autoImplicit false
set_option maxRecDepth 4096
variable {e x a b o y : List Cell}


theorem rewindEdges_run (e x a b o y : List Cell) :
    Runs rule .rewindEdges (bank e x a b o y)
      .rewindValues (bank (a.reverse++e) x [] b o y) (a.length+1) := by
  induction a generalizing e with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d a ih =>
    have h := ih (d::e)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem rewindValues_run (e x a b o y : List Cell) :
    Runs rule .rewindValues (bank e x a b o y)
      .rewindBuffer (bank e (b.reverse++x) a [] o y) (b.length+1) := by
  induction b generalizing x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d b ih =>
    have h := ih (d::x)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem rewindBuffer_run (e x a b o y : List Cell) :
    Runs rule .rewindBuffer (bank e x a b o y)
      .done (bank e x a b [] (o.reverse++y)) (o.length+1) := by
  induction o generalizing y with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d o ih =>
    have h := ih (d::y)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem rewind_run (e x a b o y : List Cell) (stop : e=[] ∨ x=[]) :
    Runs rule .start (bank e x a b o y)
      .done (setup (a.reverse++e) (b.reverse++x) (o.reverse++y))
      (a.length+b.length+o.length+4) := by
  have h : Runs rule .start (bank e x a b o y) .rewindEdges (bank e x a b o y) 1 := by
    rcases stop with rfl|rfl
    · exact .one rfl (by intro i; cases i <;> rfl)
    cases e with
    | nil => exact .one rfl (by intro i; cases i <;> rfl)
    | cons u e => cases u <;> exact .one rfl (by intro i; cases i <;> rfl)
  have p := rewindEdges_run e x a b o y
  have q := rewindValues_run (a.reverse++e) x [] b o y
  have r := rewindBuffer_run (a.reverse++e) (b.reverse++x) [] [] o y
  exact (((h.trans p).trans q).trans r).mono (by omega)

end BitTape.Merge
#print axioms BitTape.Merge.rewind_run
