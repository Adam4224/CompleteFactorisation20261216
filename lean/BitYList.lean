module

public import BitYUniform
public import BitYProbeCountRecur

@[expose] public section

/-! A right fold with one recursive call per list cell. Both the code and
the polynomial bound are shared by all the reached tails. -/
namespace BitYList
open BitXCode BitYCost BitYFeasible
set_option maxHeartbeats 2700000
variable {α β S : Type} {e : S → T} {w : S → ℕ} {f : S → List α}
  {pack : α → T} {val : S → β → T} {step : S → α → β → β} {start : S → β}

def tree (pack : α → T) : List α → T
  | [] => .nil
  | x::xs => .pair (pack x) (tree pack xs)

structure Node (f : S → List α) where
  s : S
  x : α
  xs : List α
  mem : (x::xs) <:+ f s

def ctx (e : S → T) (pack : α → T) (val : S → β → T)
    (step : S → α → β → β) (start : S → β) (u : Node f) : T :=
  .pair (e u.s) (.pair (pack u.x) (val u.s (u.xs.foldr (step u.s) (start u.s))))

def loop (z p : T) : T :=
  .branch .arg (.app (.lam z) (.fst .outer))
    (.app (.lam p) (.mk (.fst .outer) (.mk (.fst .arg) (.app .self (.snd .arg)))))

theorem fold (len : Small w (fun s => (f s).length))
    (source : Fast e w (fun s => tree pack (f s)))
    (init : Fast e w (fun s => val s (start s)))
    (next : Fast (ctx (f:=f) e pack val step start) (fun u => w u.s)
      (fun u => val u.s (step u.s u.x (u.xs.foldr (step u.s) (start u.s))))) :
    Fast e w (fun s => val s ((f s).foldr (step s) (start s))) := by
  obtain ⟨a,_,ha,run⟩ := source
  obtain ⟨z,b,hb,hz⟩ := init
  obtain ⟨p,_,⟨j,hj⟩,hp⟩ := next
  have price := (((Small.scale (w:=w)).add (.const 2)).pow j).add (.const 24)
  refine ⟨.app (.lam (loop z p)) a,_,((ha.add ((hb.add (.const 10)).add
    (len.mul price))).add (.const 2)),?_⟩
  intro s c
  let env := T.pair (e s) c
  have all (xs : List α) (sub : xs <:+ f s) :
      Within (loop z p) (.pair (tree pack xs) (.pair (loop z p) env))
        (val s (xs.foldr (step s) (start s)))
        (b s+10+xs.length*((w s+2)^j+24)) := by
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
  exact (Within.app .lam (run s c) (all (f s) (List.suffix_refl _))).mono (by omega)

theorem front :
    Fast (ctx (f:=f) e pack val step start) (fun u => w u.s) (fun u => pack u.x) :=
  Fast.left (y:=fun u => val u.s (u.xs.foldr (step u.s) (start u.s)))
    (Fast.right (x:=fun u => e u.s) Fast.input)

theorem previous :
    Fast (ctx (f:=f) e pack val step start) (fun u => w u.s)
      (fun u => val u.s (u.xs.foldr (step u.s) (start u.s))) :=
  Fast.right (x:=fun u => pack u.x) (Fast.right (x:=fun u => e u.s) Fast.input)

theorem original :
    Fast (ctx (f:=f) e pack val step start) (fun u => w u.s) (fun u => e u.s) :=
  Fast.left (y:=fun u => T.pair (pack u.x) (val u.s (u.xs.foldr (step u.s) (start u.s)))) Fast.input

theorem equal {x y : S → T} (a : Fast e w x) (eq : ∀ s, x s = y s) : Fast e w y :=
  funext eq ▸ a

end BitYList
set_option linter.hashCommand false in
#print axioms BitYList.fold
