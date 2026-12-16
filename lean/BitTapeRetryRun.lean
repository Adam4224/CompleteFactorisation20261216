module

public import BitTapeRetryBody

@[expose] public section

/-! A retry pays at most one extra transition on a failed attempt and
can only halt on an accepted output of an actual guarded execution. -/
namespace BitTape.Retry
open Watch
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool)
    (x : Watch.Inner I Q) (n : ℕ)

noncomputable def duration (w : Stream) (d : ℕ) :=
  ticks (machine M accept x.control) w (start x n) d

theorem duration_le (w : Stream) (d : ℕ) : duration M accept x n w d ≤ d :=
  ticks_le _ _ _ _

theorem wins (w : Stream) (h : good M accept x n w) (d : ℕ) :
    duration M accept x n w d ≤ cost (ticks M w x n) := by
  apply ticks_min
  rw [attempt]
  exact pass M accept _ w x n h

theorem losses (zero : x.cursor=0) (w : Stream) (h : ¬good M accept x n w) (d : ℕ) :
    duration M accept x n w d ≤ cost (ticks M w x n)+1+
      duration M accept x n (nextStream M x n w) d := by
  let r := duration M accept x n (nextStream M x n w) d
  by_cases early : r<d
  · rw [Nat.add_comm]
    apply ticks_min
    rw [resumed M accept w x n zero h]
    exact ticks_early _ _ _ early
  · have a := duration_le M accept x n w d
    change _ ≤ _+r
    omega

theorem alive (w : Stream) (u : ℕ) (le : u < cost (ticks M w x n)) :
    (machine M accept x.control).stop
      ((machine M accept x.control).after (start x n) u w).control=false := by
  rw [through M accept _ w x n _ le.le]
  have e := (exact_time M accept w x n).2 u le
  generalize (Watch.machine M accept).after (start x n) u w=z at *
  rcases z with ⟨(_|_)|(_|_|_),_,_⟩ <;> first | rfl | contradiction

/-- A returned state is the mounted output of a genuine successful
attempt on the suffix at some finite cursor. -/
theorem witness (zero : x.cursor=0) (w : Stream) (u : ℕ)
    (hit : (machine M accept x.control).stop
      ((machine M accept x.control).after (start x n) u w).control=true) :
    ∃ p : ℕ, ∃ y : Watch.Inner I Q, M.Halts (Fair.drop p w) x y n ∧ accept y.control=true ∧
      (machine M accept x.control).after (start x n) u w = (finish y n).offset p := by
  let R := machine M accept x.control
  induction u using Nat.strong_induction_on generalizing w with
  | ind u ih =>
    let t := cost (ticks M w x n)
    have room : t ≤ u := by
      by_contra! bad
      rw [alive M accept x n w u bad] at hit
      contradiction
    have reach : R.after (start x n) t w = result M accept w x n :=
      attempt M accept x.control w x n
    by_cases g : good M accept x n w
    · let y := M.after x n w
      obtain ⟨halt,ok⟩ := Bool.and_eq_true_iff.mp (show (M.stop y.control && accept y.control) = true from g)
      have out : result M accept w x n=finish y n := by
        unfold result restored
        rw [ite_eq_left (show keep M accept (M.after x n w).control=true from g)]
      refine ⟨0,y,?_,ok,?_⟩
      · rw [show Fair.drop 0 w=w by funext i;simp [Fair.drop]]
        exact Machine.AtMost.halts ⟨n,le_rfl,rfl⟩ halt
      · have stay := Machine.fixed (M:=R) (x:=result M accept w x n) (w:=w)
          (pass M accept x.control w x n g) (u-t)
        change R.after _ _ _=_
        unfold Machine.after at reach ⊢
        rw [←Nat.sub_add_cancel room,Function.iterate_add_apply,reach,stay,out]
        simp [State.offset]
    · have neq : u≠t := by
        intro e
        rw [e,reach] at hit
        exact g hit
      let b := (M.after x n w).cursor
      let v := nextStream M x n w
      have sub : u-(t+1)<u := by omega
      have tail : R.after (start x n) u w =
          (R.after (start x n) (u-(t+1)) v).offset b := by
        conv_lhs => rw [←Nat.sub_add_cancel (show t+1≤u by omega)]
        exact resumed M accept w x n zero g _
      change R.stop (R.after _ _ _).control=true at hit
      rw [tail] at hit
      obtain ⟨p,y,ret,ok,eq⟩ := ih _ sub v hit
      refine ⟨b+p,y,?_,ok,?_⟩
      · rw [show Fair.drop (b+p) w=Fair.drop p v by
          funext i; simp only [v,b,nextStream,Fair.drop,Nat.add_assoc]]
        exact ret
      · change R.after _ _ _=_
        rw [tail]
        change R.after _ _ _=_ at eq
        rw [eq]
        simp [State.offset,Nat.add_assoc]

end BitTape.Retry
#print axioms BitTape.Retry.witness
#print axioms BitTape.Retry.losses
