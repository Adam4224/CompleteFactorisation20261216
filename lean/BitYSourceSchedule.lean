module

public import BitYSourceMount
public import BitYSetupTape

@[expose] public section

/-! Source ABI for the initialized private epoch. Function arguments
are ordinary closures. Only reached levels require quantitative calls. -/
namespace BitYSource
open BitXCode BitYCost
open BitPrivateRecursiveInput (Schedule Level)
open BitPrivateTopInput (Params)
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev RTop : Rel Params := fun t=>
  more (RN t.fieldSize) (more (RN t.width) (more (RN t.rational)
    (more (RN t.base) (more (RN t.target) (more (RN t.raw)
      (more (RN t.algebraic) (more (RN t.candidates) (fun _=>True))))))))

abbrev RFrame : Rel BitPrivateInternalInput.Params := fun t=>
  more (RN t.fieldSize) (more (RN t.width) (more (RN t.rational)
    (more (RN t.lower) (more (RN t.upper) (more (RN t.cut) (more (RB t.high)
      (more (RN t.room) (more (RN t.raw) (more (RN t.algebraic)
        (more (RN t.candidates) (fun _=>True)))))))))))

abbrev RLevel : Rel Level := fun t=>more (RN t.bits) (more (RFrame t.frame) (fun _=>True))
abbrev RSchedule : Rel Schedule := fun t=>
  more (RN t.terminal) (more (RN t.maxLabel) (more ((Arrow RN fun _=>RLevel) t.atLevel) (fun _=>True)))
abbrev RTable := Arrow (RF 5) fun _=>RTop

structure TopWidth (t : Params) (M : ℕ) : Prop where
  fieldSize : t.fieldSize.size ≤ M
  width : t.width.size ≤ M
  rational : t.rational.size ≤ M
  base : t.base.size ≤ M
  target : t.target.size ≤ M
  raw : t.raw.size ≤ M
  algebraic : t.algebraic.size ≤ M
  candidates : t.candidates.size ≤ M

structure FrameWidth (t : BitPrivateInternalInput.Params) (M : ℕ) : Prop where
  fieldSize : t.fieldSize.size ≤ M
  width : t.width.size ≤ M
  rational : t.rational.size ≤ M
  lower : t.lower ≤ M
  upper : t.upper ≤ M
  cut : t.cut ≤ M
  raw : t.raw.size ≤ M
  algebraic : t.algebraic.size ≤ M
  candidates : t.candidates.size ≤ M

structure Widths (N : ℕ) (top : Fin 5 → Params) (s : Schedule) (M : ℕ) : Prop where
  topWidth : ∀ i, TopWidth (top i) M
  terminal : s.terminal ≤ M
  maxLabel : s.maxLabel ≤ M
  level : ∀ j ≤ N.size.size+5, (s.atLevel j).bits ≤ M ∧ FrameWidth (s.atLevel j).frame M

structure Tables (N : ℕ) (top : Fin 5 → Params) (s : Schedule) (u v : T) (M : ℕ) : Prop where
  table : ∀ i : Fin 5, ∃ z, Call u (num i.val) z M ∧ RTop (top i) z
  schedule : RSchedule s v
  level : ∀ j ≤ N.size.size+5, ∃ z, Call v.right.right.left (num j) z M ∧ RLevel (s.atLevel j) z
  widths : Widths N top s M

structure Field {n : ℕ} (N Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (g t : T) (M : ℕ) : Prop where
  degree : n ≤ M
  qSize : Q.size ≤ M
  rSize : r.size ≤ M
  bound : ∀ j, (f j).natAbs.size ≤ M
  lookup : ∀ j : Fin (n+2+1), Call g (num j.val) (integer (f j)) M
  length : xs.length ≤ M
  coord : ∀ i, (BitYSetup.Field.Guard.read xs i).natAbs.size ≤ M
  rep : RL (RO RI) xs t
  badSize : bad.natAbs.size ≤ N.size^3+1

end BitYSource
