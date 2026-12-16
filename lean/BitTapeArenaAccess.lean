module

public import BitTapeArenaTable

@[expose] public section

namespace BitTape.Arena
variable {r : ℕ}
set_option maxHeartbeats 1500000

def memLink (f : Slot) : Link Memory.Stack (Stack r) where
  toSlot
    | .src => some (.mem f)
    | .addr => some .addr
    | .data => some .data
    | .stash => none
  fromSlot
    | .mem j => if j=f then some .src else none
    | .addr => some .addr
    | .data => some .data
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> simp
  backward := by
    intro j i h
    cases j <;> simp at h
    all_goals first | (subst i; rfl) | (obtain ⟨e,rfl⟩ := h; subst_vars; rfl)

def access (f : Slot) (mode : Bool) (q : Memory.PC) : Block (Stack r) :=
  (memLink f).call (Memory.rule mode) q .done (Memory.stopped mode)

variable {m s : Store (Stack r) Cell} {a x d : L}

theorem access_exec (f : Slot) {mode : Bool} {q : Memory.PC} {k : ℕ} {y z : L}
    (h : Memory.Run mode q (Memory.setup x a d) .done (Memory.setup y [] z) k)
    (mx : m (.mem f)=x) (ma : m .addr=a) (md : m .data=d)
    (sy : s (.mem f)=y) (sa : s .addr=[]) (sz : s .data=z)
    (same : ∀ j, j≠.mem f → j≠.addr → j≠.data → m j=s j) :
    (access f mode q).Exec m s k := by
  apply (memLink f).invoke (Memory.stopped mode) h
  · intro i; cases i
    · exact mx.symm
    · exact ma.symm
    · exact md.symm
    · rfl
  · intro i; cases i
    · exact sy.symm
    · exact sa.symm
    · exact sz.symm
    · rfl
  · intro j hj
    exact same j (by intro e; simp [e,memLink] at hj)
      (by intro e; simp [e,memLink] at hj) (by intro e; simp [e,memLink] at hj)

theorem duplicate {i j : Stack r} (ne : i≠j) (mi : m i=x) (mj : m j=[]) :
    (Block.copy i j ne).Exec m (changeAt m j x) (3*x.length+4) :=
  Block.copy_exec i j ne mi mj (changed _ _ _) (fun _ h => (other _ h _).symm)

theorem clean {i : Stack r} (mi : m i=x) :
    (Block.clear i).Exec m (changeAt m i []) (x.length+2) :=
  Block.clear_exec i mi (changed _ _ _) (fun _ h => (other _ h _).symm)

def assign (i j : Stack r) : Block (Stack r) :=
  if h : i=j then Block.clear .tmp else (Block.clear i).seq (Block.copy j i (Ne.symm h))

theorem assign_exec (i j : Stack r) (mi : m i=x) (mj : m j=a) (mt : m .tmp=[])
    (si : s i=a) (same : ∀ t, t≠i → m t=s t) :
    (assign i j).Exec m s (x.length+3*a.length+7) := by
  unfold assign
  split
  next h =>
    subst j
    have e : m=s := funext fun t => by
      by_cases p : t=i
      · subst t; exact mj.trans si.symm
      · exact same t p
    subst s
    exact (Block.clear_exec (m:=m) (s:=m) .tmp mt mt (by intros; rfl)).mono (by simp)
  next h =>
    have c := clean mi
    have b := Block.copy_exec j i (Ne.symm h) ((other m (Ne.symm h) []).trans mj)
      (changed m i []) si (by intro t ht; exact (other m ht []).trans (same _ ht))
    exact (c.seq b).mono (by omega)

theorem extend_exec (f : Slot) (mx : m (.mem f)=x) (a0 : m .addr=[]) (d0 : m .data=[]) :
    (access f false .append).Exec m (changeAt m (.mem f) (x++[.last])) (2*x.length+2) :=
  access_exec f (Memory.append_run x) mx a0 d0 (changed _ _ _)
    ((other _ (by nofun) _).trans a0) ((other _ (by nofun) _).trans d0)
    (fun _ h _ _ => (other _ h _).symm)

end BitTape.Arena
#print axioms BitTape.Arena.assign_exec
