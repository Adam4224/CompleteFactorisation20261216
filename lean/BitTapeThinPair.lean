module

public import BitTapeThin

@[expose] public section

/-! One- and two-bit variants of the same thinning pass. Both
restore the tested word and emit just the all-zero success marker. -/
namespace BitTape.Thin

def shortRule (twice : Bool) : Draw.Rule Stack Cell PC
  | .start ok,v =>
    match v .word with
    | some c => if twice then (true,fun b => (.last (ok && !b),idle))
      else (true,fun b => (.start (ok && !b),bank .pop (.push c) .stay))
    | none => Draw.pureStep .restore (bank .stay .stay (if ok then .push .mark else .stay))
  | q,v => rule q v

theorem shortStopped (twice : Bool) : Draw.Stopped (shortRule twice) .done := fun _ => rfl

abbrev ShortRun (twice : Bool) := Draw.Runs (shortRule twice)

theorem shortRestore (twice : Bool) (x y f : L) :
    ShortRun twice .restore (bank x y f) .done (bank (y.reverse++x) [] f) [] (y.length+1) := by
  induction y generalizing x with
  | nil => exact .single false rfl
  | cons b y ih =>
    have h : ShortRun twice .restore (bank x (b::y) f) .restore (bank (b::x) y f) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _)).mono (by omega)

def count (twice : Bool) : ℕ := if twice then 2 else 1

theorem shortScan (twice ok : Bool) (x y : L) (w : List Bool)
    (size : w.length=count twice*x.length) :
    ShortRun twice (.start ok) (bank x y []) .restore
      (bank [] (x.reverse++y) (mark (ok && wins w))) w (2*x.length+1) := by
  induction x generalizing ok y w with
  | nil =>
    simp at size
    subst w
    cases ok <;> exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons c x ih =>
    cases twice
    · change w.length=1*(c::x).length at size
      rcases w with _|⟨a,w⟩ <;> simp only [List.length_nil,List.length_cons] at size
      · omega
      have p : ShortRun false (.start ok) (bank (c::x) y []) (.start (ok && !a))
          (bank x (c::y) []) [a] 1 := .one a rfl rfl (by intro i;cases i <;> rfl)
      have h := p.trans (ih _ _ w (by change _=1*x.length;omega))
      simp only [List.reverse_cons,List.append_assoc,List.length_cons,
        wins,List.all_cons,Bool.and_assoc,List.cons_append,List.nil_append] at h ⊢
      exact h.mono (by omega)
    · change w.length=2*(c::x).length at size
      rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp only [List.length_nil,List.length_cons] at size
      all_goals try omega
      have p : ShortRun true (.start ok) (bank (c::x) y []) (.last (ok && !a))
          (bank (c::x) y []) [a] 1 := .one a rfl rfl (by intro i;cases i <;> rfl)
      have q : ShortRun true (.last (ok && !a)) (bank (c::x) y []) (.start (ok && !a && !b))
          (bank x (c::y) []) [b] 1 := .one b rfl rfl (by intro i;cases i <;> rfl)
      have h := (p.trans q).trans (ih _ _ w (by change _=2*x.length;omega))
      simp only [List.reverse_cons,List.append_assoc,List.length_cons,
        wins,List.all_cons,Bool.and_assoc,List.cons_append,List.nil_append] at h ⊢
      exact h.mono (by omega)

def shortBlock (twice : Bool) :=
  port.drawCall (shortRule twice) (.start true) .done (shortStopped twice)

theorem short_exec (twice : Bool) (x : L) (w : List Bool) (size : w.length=count twice*x.length) :
    (shortBlock twice).Exec (setup x []) (setup x (mark (wins w))) w (4*x.length+2) := by
  have a := shortScan twice true x [] w size
  simp only [Bool.true_and,List.append_nil] at a
  have b := a.trans (shortRestore twice [] x.reverse _)
  rw [List.reverse_reverse,List.append_nil,List.append_nil,List.length_reverse] at b
  apply port.drawInvoke (shortStopped twice) (b.mono (show _≤4*x.length+2 by omega))
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i h;cases i <;> cases h

def one : Draw.Block Bool := shortBlock false
def two : Draw.Block Bool := shortBlock true

theorem one_exec (x : L) (w : List Bool) (size : w.length=1*x.length) :
    one.Exec (setup x []) (setup x (mark (wins w))) w (4*x.length+2) :=
  short_exec false x w size

theorem two_exec (x : L) (w : List Bool) (size : w.length=2*x.length) :
    two.Exec (setup x []) (setup x (mark (wins w))) w (4*x.length+2) :=
  short_exec true x w size

end BitTape.Thin
#print axioms BitTape.Thin.one_exec
#print axioms BitTape.Thin.two_exec
