module

public import BitYProbeCountDraw
public import BitYProbeCountSample

@[expose] public section

/-! Realize all scalar reads in one bounded table. This does not debit
the input stream again. Each entry calls the certified packed tape closure. -/
namespace BitYProbeCount
open BitXCode BitYFeasible BitYCost BitYPre
open NativeProbeLazyRoots (Rank Address ScalarNode ScalarTree WordTape read)
open NativeProbeBinaryScalar (width draw)
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {S U : Type} {e : S → T} {w p d b k K : S → ℕ} {f : S → T}

theorem request {x y : S → T} (func : Fast e w f) (arg : Fast e w x)
    (cost : Small w K) (calls : ∀ s, Call (f s) (x s) (y s) (K s)) :
    Fast e w y := by
  obtain ⟨a,_,ha,t⟩ := func
  obtain ⟨i,_,hi,u⟩ := arg
  exact ⟨.app a i,_,((ha.add hi).add cost).add (.const 1),
    fun s c => (calls s).run (t s c) (u s c)⟩

def RootCalls {k d b : ℕ} (v : WordTape k d b b d) (f : T) (K : ℕ) :=
  ∀ a, ∃ t, Call f (addrTree a) t K ∧
    ∀ j : Fin b, Call t (num j.val) (num (v a j).val) K

structure Reader (e : S → T) (w p d b k : S → ℕ)
    (v : ∀ s, WordTape (k s) (d s) (b s) (b s) (d s)) (f : S → T) (K : S → ℕ) : Prop where
  modulus : Num e w p
  degree : Num e w d
  cycles : Num e w b
  sd : Small w d
  sb : Small w b
  sk : Small w k
  budget : Small w K
  root : Fast e w f
  calls : ∀ s, RootCalls (v s) (f s) (K s)

variable {v : ∀ s, WordTape (k s) (d s) (b s) (b s) (d s)}

theorem Reader.pull {o : U → T} (h : Reader e w p d b k v f K)
    (r : U → S) (src : Fast o (fun u => w (r u)) (fun u => e (r u))) :
    Reader o (fun u => w (r u)) (fun u => p (r u)) (fun u => d (r u)) (fun u => b (r u))
      (fun u => k (r u)) (fun u => v (r u)) (fun u => f (r u)) (fun u => K (r u)) :=
  ⟨h.modulus.bind r src,h.degree.bind r src,h.cycles.bind r src,h.sd.pull r,h.sb.pull r,
    h.sk.pull r,h.budget.pull r,Fast.bind r src h.root,fun u => h.calls (r u)⟩

theorem Reader.scalar (h : Reader e w p d b k v f K)
    (hp : ∀ s, Fact (p s).Prime) (ok : ∀ s, width (p s) ≤ k s)
    (a : ∀ s, Address (d s) (b s) (d s)) (arg : Fast e w (fun s => addrTree (a s))) :
    Fast e w (fun s => maybe (residue (p s))
      (@read (p s) (hp s) (k s) (d s) (b s) (b s) (d s) (ok s) (v s) (a s).1 (a s).2.1 (a s).2.2)) := by
  choose code get lookup using fun s => h.calls s (a s)
  have t := draw_call h.modulus h.cycles h.sb ok (fun s => v s (a s)) h.sk
    (request h.root arg h.budget get) h.budget lookup
  refine fastAgree t fun s => ?_
  let _ := hp s
  unfold NativeProbeLazyRoots.read
  simp only [Prod.mk.eta]
  cases draw (p s) (k s) (b s) (ok s) (v s (a s)) with
  | none => rfl
  | some i =>
    simp only [maybe,Option.map_some,residue_pos (hp s).out.pos,ZMod.val_natCast,
      Nat.mod_eq_of_lt i.isLt]

theorem rowInput (e : S → T) (w n : S → ℕ) : Fast (rowIn e n) (fun u => w u.1)
    (fun u => .pair (e u.1) (num u.2.val)) := .input

theorem Reader.attempt (h : Reader e w p d b k v f K)
    (hp : ∀ s, Fact (p s).Prime) (ok : ∀ s, width (p s) ≤ k s)
    (i : ∀ s, Fin (d s)) (j : ∀ s, Fin (b s))
    (hi : Fast e w (fun s => num (i s).val)) (hj : Fast e w (fun s => num (j s).val)) :
    Fast e w (fun s => scalarTree
      (@read (p s) (hp s) (k s) (d s) (b s) (b s) (d s) (ok s) (v s) (i s) (j s))) := by
  have lo := h.scalar hp ok (fun s => (i s,j s,.inr false))
    (hi.pair (hj.pair (.const (.pair (.bit true) (.bit false)))))
  have high := h.scalar hp ok (fun s => (i s,j s,.inr true))
    (hi.pair (hj.pair (.const (.pair (.bit true) (.bit true)))))
  apply lo.pair
  apply high.pair
  let n := fun s => d s-2
  have r := rowInput e w n
  apply tabulate _ (h.degree.sub (.const 2)) (h.sd.mono fun _ => Nat.sub_le _ _)
  let u := fun z : Index n => z.1
  exact (h.pull u r.left).scalar (fun z => hp (u z)) (fun z => ok (u z))
    (fun z => (i (u z),j (u z),.inl z.2))
    ((Fast.bind u r.left hi).pair ((Fast.bind u r.left hj).pair
      ((Fast.const (.bit false)).pair r.right)))

theorem Reader.forest (h : Reader e w p d b k v f K)
    (hp : ∀ s, Fact (p s).Prime) (ok : ∀ s, width (p s) ≤ k s) :
    Fast e w (fun s => forestTree
      (@read (p s) (hp s) (k s) (d s) (b s) (b s) (d s) (ok s) (v s))) := by
  unfold forestTree nodeTree
  apply tabulate _ h.degree h.sd
  let r := fun u : Index d => u.1
  have a := rowInput e w d
  have g := h.pull r a.left
  apply tabulate _ g.cycles g.sb
  let q := fun z : Index (fun u => b (r u)) => z.1
  have t := rowInput (rowIn e d) (fun u => w (r u)) (fun u => b (r u))
  exact (g.pull q t.left).attempt (fun z => hp (r (q z))) (fun z => ok (r (q z)))
    (fun z => (q z).2) (fun z => z.2) (Fast.bind q t.left a.right) t.right

end BitYProbeCount
#print axioms BitYProbeCount.Reader.forest
