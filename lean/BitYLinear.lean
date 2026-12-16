module

public import BitYList

@[expose] public section

/-! Costs linear in the number of candidates, up to a polynomial in
the word width. Only the body of a list fold must have polynomial cost. -/
namespace BitYSparseSeed
open BitXCode BitYCost BitYFeasible BitYList
set_option maxHeartbeats 3100000
variable {S : Type} {w f : S → ℕ} {e x y : S → T}

def Linear (e : S → T) (w : S → ℕ) (x : S → T) :=
  ∃ (p : T) (b : S → ℕ), Small w b ∧ ∀ s c, Within p (.pair (e s) c) (x s) (2^w s*b s)

theorem lift (h : Fast e w x) : Linear e w x := by
  obtain ⟨p,b,hb,hp⟩ := h
  exact ⟨p,b,hb,fun s c => (hp s c).mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))⟩

namespace Linear

theorem pair (a : Linear e w x) (b : Linear e w y) :
    Linear e w (fun s => .pair (x s) (y s)) := by
  obtain ⟨p,_,hp,u⟩ := a
  obtain ⟨q,_,hq,v⟩ := b
  refine ⟨.mk p q,_,(hp.add hq).add (.const 1),fun s c => ((u s c).mk (v s c)).mono ?_⟩
  have : 0 < 2^w s := Nat.pow_pos (by decide)
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem bind (a : Linear e w x) (b : Fast x w y) : Linear e w y := by
  obtain ⟨p,_,hp,u⟩ := a
  obtain ⟨q,_,hq,v⟩ := lift b
  refine ⟨.app (.lam q) p,_,(hp.add hq).add (.const 2),fun s c =>
    (Within.app .lam (u s c) (v s _)).mono ?_⟩
  have : 0 < 2^w s := Nat.pow_pos (by decide)
  simp only [Nat.mul_add]
  omega

theorem iterate {t : S → ℕ → T} (steps : Num e w f) (limit : Small w f)
    (init : Fast e w (fun s => t s 0))
    (step : Linear (inputs e f t) (fun u => w u.1) (fun u => t u.1 (u.2.val+1))) :
    Linear e w (fun s => t s (f s)) := by
  obtain ⟨b,_,hb,eb⟩ := steps.fast
  obtain ⟨z,_,hz,ez⟩ := init
  obtain ⟨p,_,⟨d,hd⟩,ep⟩ := step
  have cpu := ((Small.scale (w:=w)).add (.const 2)).pow d
  have rest := ((hb.add hz).add (.const 11)).add
    (limit.mul (((Small.const 30).mul steps.width).add (.const 32)))
  refine ⟨.app (.lam (BitYFeasible.loop z p)) b,_,rest.add (limit.mul cpu),?_⟩
  intro s c
  have each (i : ℕ) (hi : i < f s) (r : T) :
      Within p (.pair (stepInput (e s) i (t s i)) r) (t s (i+1)) (2^w s*(w s+2)^d) :=
    (ep ⟨s,i,hi⟩ r).mono (Nat.mul_le_mul_left _ (hd _))
  refine (Within.app .lam (eb s c)
    (count (v:=t s) (n:=f s) (ez s) each c _ le_rfl)).mono ?_
  rw [Nat.mul_add (2^w s)]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) _)
  exact le_of_eq (by ring)

section
variable {α β : Type} {f : S → List α} {pack : α → T} {val : S → β → T}
  {step : S → α → β → β} {start : S → β}

theorem fold (len : ∀ s, (f s).length ≤ 2^w s)
    (source : Linear e w (fun s => tree pack (f s)))
    (init : Linear e w (fun s => val s (start s)))
    (next : Fast (ctx (f:=f) e pack val step start) (fun u => w u.s)
      (fun u => val u.s (step u.s u.x (u.xs.foldr (step u.s) (start u.s))))) :
    Linear e w (fun s => val s ((f s).foldr (step s) (start s))) := by
  obtain ⟨a,_,ha,run⟩ := source
  obtain ⟨z,b,hb,hz⟩ := init
  obtain ⟨p,_,⟨j,hj⟩,hp⟩ := next
  have price := (((Small.scale (w:=w)).add (.const 2)).pow j).add (.const 24)
  refine ⟨.app (.lam (BitYList.loop z p)) a,_,((ha.add ((hb.add (.const 10)).add
    price)).add (.const 2)),?_⟩
  intro s c
  let env := T.pair (e s) c
  have all (xs : List α) (sub : xs <:+ f s) :
      Within (BitYList.loop z p) (.pair (tree pack xs) (.pair (BitYList.loop z p) env))
        (val s (xs.foldr (step s) (start s)))
        (2^w s*b s+10+xs.length*((w s+2)^j+24)) := by
    induction xs with
    | nil =>
      exact (Within.no .arg (Within.app .lam Within.outer.left (hz s _))).mono
        (by simp; omega)
    | cons x xs ih =>
      let u : Node f := ⟨s,x,xs,sub⟩
      have tail := ih ((List.suffix_cons x xs).trans sub)
      have last : ∀ t, Within p (.pair (ctx e pack val step start u) t)
          (val s (step s x (xs.foldr (step s) (start s)))) ((w s+2)^j) :=
        fun t => (hp u t).mono (hj u)
      refine (Within.yes Within.arg (Within.app .lam
        (Within.outer.left.mk (Within.arg.left.mk (Within.app .self Within.arg.right tail))) (last _))).mono ?_
      rw [List.length_cons,Nat.succ_mul]
      omega
  refine (Within.app .lam (run s c) (all (f s) (List.suffix_refl _))).mono ?_
  have h := Nat.mul_le_mul_right ((w s+2)^j+24) (len s)
  have pos : 0 < 2^w s := Nat.pow_pos (by decide)
  simp only [Nat.mul_add]
  simp only [Nat.mul_add] at h
  omega

end
end Linear
end BitYSparseSeed
set_option linter.hashCommand false in
#print axioms BitYSparseSeed.Linear.fold
