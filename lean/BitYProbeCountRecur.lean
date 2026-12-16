module

public import BitYFeasibleNat

@[expose] public section

/-! A stack discipline for polynomially bounded descent. Each return
sees the previous argument and one answer. The recursive computation
is evaluated exactly once, regardless of how many fields are reused. -/
namespace BitYFeasible
open BitXCode BitYCost
variable {S U : Type} {w v : S → ℕ} {e x : S → T}

theorem Small.rescale (a : Small w v) {g : S → ℕ} (s : Small g w) : Small g v := by
  obtain ⟨i,l⟩ := a
  exact ((s.add (.const 2)).pow i).mono l

theorem Fast.rescale (a : Fast e w x) (s : Small v w) : Fast e v x := by
  obtain ⟨p,c,b,d⟩ := a
  exact ⟨p,c,b.rescale s,d⟩

theorem Fast.adapt {o : U → T} {g : U → ℕ} (h : Fast e w x) (r : U → S)
    (b : Small g (fun u => w (r u))) (a : Fast o g (fun u => e (r u))) :
    Fast o g (fun u => x (r u)) := by
  obtain ⟨p,c,d,h⟩ := h
  obtain ⟨q,f,t,l⟩ := a
  exact ⟨.app (.lam p) q,_,(((Small.const 1).add t).add ((d.pull r).rescale b)).add (.const 1),
    fun u ρ => .app .lam (l u ρ) (h (r u) _)⟩

def descendBody (check stop go back : T) : T :=
  .branch check stop (.app (.lam back) (.mk .arg (.app .self go)))

theorem Fast.descend (active : S → Bool) (next : {s // active s=true} → S)
    (depth : S → ℕ) (size : Small w depth)
    (decr : ∀ s, depth (next s) < depth s.val)
    (limit : ∀ s, w (next s) ≤ w s.val)
    (check : Fast e w (fun s => .bit (active s)))
    (stop : Fast (fun s : {s // active s=false} => e s.val)
      (fun s => w s.val) (fun s => x s.val))
    (go : Fast (fun s : {s // active s=true} => e s.val)
      (fun s => w s.val) (fun s => e (next s)))
    (back : Fast (fun s : {s // active s=true} => .pair (e s.val) (x (next s)))
      (fun s => w s.val) (fun s => x s.val)) :
    Fast e w x := by
  obtain ⟨p,f,⟨i,hf⟩,hp⟩ := check
  obtain ⟨q,a,⟨j,ha⟩,hq⟩ := stop
  obtain ⟨r,b,⟨k,hb⟩,hr⟩ := go
  obtain ⟨t,c,⟨l,hc⟩,ht⟩ := back
  let body := descendBody p q r t
  let round : S → ℕ := fun s => (w s+2)^i+(w s+2)^j+(w s+2)^k+(w s+2)^l+20
  have base : Small w (fun s => w s+2) := Small.scale.add (.const 2)
  have sm : Small w round := ((((base.pow i).add (base.pow j)).add
    (base.pow k)).add (base.pow l)).add (.const 20)
  have iter : ∀ (d : ℕ) s, depth s ≤ d → ∀ ρ, Within body (.pair (e s) (.pair body ρ))
      (x s) ((d+1)*round s) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro s hd ρ
      have test := hp s (.pair body ρ)
      dsimp only at test
      have h := hf s
      rw [Nat.succ_mul d]
      cases eq : active s with
      | false =>
        rw [eq] at test
        have u := ha ⟨s,eq⟩
        exact (Within.no test (hq ⟨s,eq⟩ _)).mono (by dsimp only [round] at *; omega)
      | true =>
        rw [eq] at test
        let u : {s // active s=true} := ⟨s,eq⟩
        have lt : depth (next u) < d := lt_of_lt_of_le (decr u) hd
        have prev := ih _ lt _ le_rfl ρ
        have rd : round (next u) ≤ round s := by
          have cap : w (next u) ≤ w s := limit u
          unfold round
          gcongr
        have total := Nat.mul_le_mul (show depth (next u)+1 ≤ d from lt) rd
        have h1 : b u ≤ (w s+2)^k := hb u
        have h2 : c u ≤ (w s+2)^l := hc u
        exact (Within.yes test (Within.app .lam
          (Within.arg.mk (Within.app Within.self (hr u _) prev)) (ht u _))).mono
            (by dsimp only [round] at *; omega)
  exact ⟨.app (.lam body) .arg,_,(((Small.const 1).add (.const 2)).add
    ((size.add (.const 1)).mul sm)).add (.const 1),fun s _ => .app .lam .arg (iter _ s le_rfl _)⟩

end BitYFeasible
#print axioms BitYFeasible.Fast.descend
