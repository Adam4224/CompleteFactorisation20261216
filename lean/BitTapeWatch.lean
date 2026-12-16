module

public import BitTapeWatchHistory

@[expose] public section

/-! Bound every run including interruptions midway through any tape
operation. The cap is on physical transitions of M. It may be zero. -/
namespace BitTape.Watch
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool) (w : Stream)
    (x : Inner I Q)

def start (n : ℕ) := active x n []
def result (n : ℕ) := finish (restored M accept x (M.after x n w)) n

theorem cap_witness (n : ℕ) :
    ∃ t, M.stop (M.after x t w).control=true ∨ t=n := ⟨n,.inr rfl⟩

noncomputable def ticks (n : ℕ) := Nat.find (cap_witness M w x n)

theorem ticks_le (n : ℕ) : ticks M w x n ≤ n :=
  Nat.find_min' (cap_witness M w x n) (.inr rfl)

theorem ticks_live (n : ℕ) : live M w x (ticks M w x n) := by
  intro t lt
  exact Bool.eq_false_iff.mpr (fun e => Nat.find_min (cap_witness M w x n) lt (.inl e))

theorem ticks_exit (n : ℕ) :
    M.stop (M.after x (ticks M w x n) w).control=true ∨ ticks M w x n=n :=
  Nat.find_spec (cap_witness M w x n)

theorem ticks_eq (n : ℕ) :
    M.after x (ticks M w x n) w = M.after x n w := by
  rcases ticks_exit M w x n with h | e
  · have le := ticks_le M w x n
    have a := Machine.fixed (w:=w) (M:=M) (x:=M.after x (ticks M w x n) w) h
      (n-ticks M w x n)
    unfold Machine.after at a ⊢
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel le] at a
    exact a.symm
  · rw [e]

theorem cap (n : ℕ) :
    (machine M accept).Halts w (start x n) (result M accept w x n)
      (cost (ticks M w x n)) := by
  have live := ticks_live M w x n
  have last := (ticks_exit M w x n).imp_right (fun e => Nat.sub_eq_zero_of_le e.ge)
  have h := halts M accept w x (ticks M w x n) (n-ticks M w x n) live last
  rw [Nat.add_sub_of_le (ticks_le M w x n),ticks_eq] at h
  exact h

theorem cost_mono {a b : ℕ} (h : a≤b) : cost a ≤ cost b := by unfold cost;omega

theorem bounded (n : ℕ) :
    (machine M accept).Halts w (start x n) (result M accept w x n) (cost n) := by
  obtain ⟨stop,t,le,rest⟩ := cap M accept w x n
  exact ⟨stop,t,le.trans (cost_mono (ticks_le M w x n)),rest⟩

theorem result_cursor (n : ℕ) : (result M accept w x n).cursor=(M.after x n w).cursor := rfl

theorem result_surface (n : ℕ) :
    (result M accept w x n).tapes =
      surface (if keep M accept (M.after x n w).control then (M.after x n w).tapes else x.tapes) n [] :=
  rfl

theorem timeout (n : ℕ) (late : M.stop (M.after x n w).control=false) :
    ticks M w x n=n ∧
    (machine M accept).Halts w (start x n)
      (finish {M.after x n w with tapes:=x.tapes} n) (cost n) := by
  have h := bounded M accept w x n
  have e : keep M accept (M.after x n w).control=false := by simp [keep,late]
  unfold result restored at h
  rw [ite_eq_right (by rw [e];decide)] at h
  refine ⟨?_,h⟩
  rcases ticks_exit M w x n with exit|exit
  · rw [ticks_eq,late] at exit;contradiction
  · exact exit

theorem on_halt {y : Inner I Q} {n t : ℕ} (done : M.Halts w x y t) (early : t≤n) :
    (machine M accept).Halts w (start x n) (finish (restored M accept x y) n) (cost t) := by
  obtain ⟨stop,u,le,eq,h⟩ := done
  have enough := le.trans early
  have live : live M w x u := h
  change M.after x u w=y at eq
  have z := halts M accept w x u (n-u) live (.inl (by rw [eq];exact stop))
  rw [eq,Nat.add_sub_of_le enough] at z
  obtain ⟨a,r,b,c⟩ := z
  exact ⟨a,r,b.trans (cost_mono le),c⟩

theorem accepted {y : Inner I Q} {n t : ℕ} (done : M.Halts w x y t) (early : t≤n)
    (good : accept y.control=true) :
    (machine M accept).Halts w (start x n) (finish y n) (cost t) := by
  have h := on_halt M accept w x done early
  simpa [restored,keep,done.1,good] using h

theorem rejected {y : Inner I Q} {n t : ℕ} (done : M.Halts w x y t) (early : t≤n)
    (bad : accept y.control=false) :
    (machine M accept).Halts w (start x n) (finish {y with tapes:=x.tapes} n) (cost t) := by
  have h := on_halt M accept w x done early
  simpa [restored,keep,bad] using h

end BitTape.Watch
#print axioms BitTape.Watch.cap
#print axioms BitTape.Watch.accepted
#print axioms BitTape.Watch.timeout
