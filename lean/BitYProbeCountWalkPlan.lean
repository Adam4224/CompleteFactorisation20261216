module

public import BitYProbeCountNodePlan

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open NativeProbeLazyRoots (ScalarNode ScalarTree)
open BitProbeDenseNode (Fits)
open BitProbeDenseForest (walk Ready stepFee push_ready)
open BitProbeDenseTree (State push)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def pendingTree {p : ℕ} (a : List (Dense (ZMod p))) :=
  a.foldr (fun g t => T.pair (denseTree g) t) T.nil
def stateTree {p : ℕ} (x : State p) := T.pair (pendingTree x.pending) (denseTree x.found)
def leafTree {p : ℕ} (z : Option (List (ZMod p)) × ℕ) :=
  T.pair (maybe denseTree z.1) (num z.2)

structure Walk where
  p : ℕ
  prime : Fact p.Prime
  d : ℕ
  b : ℕ
  n : ℕ
  k : ℕ
  s : State p
  t : ScalarTree p d b k
  ready : @Ready p prime s n
  hd : d+2 ≤ n
  hk : k ≤ d

namespace Walk
variable (u : Walk)
def input := T.pair (num u.p) (.pair (num u.d) (.pair (num u.b)
  (.pair (num u.n) (.pair (num u.k) (.pair (stateTree u.s) (forestTree u.t))))))
def scale := u.p.size+u.d+u.b+u.n
def result := @walk u.p u.prime u.d u.b u.n u.k u.s u.t
def output := leafTree u.result
def live := decide (u.k ≠ 0 ∧ u.s.pending ≠ [])
abbrev Active := {s : Walk // s.live=true}
abbrev Done := {s : Walk // s.live=false}

theorem large : 1<u.p := u.prime.out.one_lt
theorem ns : Small scale n := Small.scale.mono (by intro u; unfold scale; omega)
theorem ds : Small scale d := Small.scale.mono (by intro u; unfold scale; omega)
theorem bs : Small scale b := Small.scale.mono (by intro u; unfold scale; omega)
theorem fuel : Small scale k := ds.mono (fun u => u.hk)
theorem width : Small scale (fun u => u.p.size) := Small.scale.mono (by intro u; unfold scale; omega)

theorem fee : Small scale (fun s => s.result.2) := by
  have extra : Small scale (fun s => stepFee s.n) := (Small.const 64).mul (ns.add (.const 1))
  have v := ((Small.const 1).add (bs.mul (attempt_small ds bs ns width))).add extra
  exact ((Small.const 1).add (fuel.mul v)).mono
    (fun u => @BitProbeDenseForest.walk_bound u.p u.prime u.d u.b u.n u.p.size u.k u.s u.t
      u.ready u.hd le_rfl)

theorem valid (x : Active) : x.val.k ≠ 0 ∧ x.val.s.pending ≠ [] := of_decide_eq_true x.property
def top (x : Active) := x.val.s.pending.head (valid x).2
def rest (x : Active) : State x.val.p := ⟨x.val.s.pending.tail,x.val.s.found⟩

theorem showPending (x : Active) :
    pendingTree x.val.s.pending = .pair (denseTree (top x)) (pendingTree (rest x).pending) :=
  congrArg pendingTree (List.cons_head_tail (valid x).2).symm

theorem topFits (x : Active) : @Fits x.val.p x.val.prime (top x) x.val.n :=
  x.val.ready _ (List.head_mem (valid x).2)

theorem restReady (x : Active) : @Ready x.val.p x.val.prime (rest x) x.val.n :=
  fun g h => x.val.ready g (List.mem_of_mem_tail h)

def node (x : Active) : Node :=
  let u := x.val
  ⟨u.p,u.prime,u.d,u.b,u.n,u.b,top x,u.t ⟨0,Nat.pos_of_ne_zero (valid x).1⟩,
    topFits x,u.hd,le_rfl⟩
def nextState (x : Active) : State x.val.p :=
  let _ := x.val.prime
  match (node x).result.1 with
  | none => ⟨[],[]⟩
  | some (l,r) => push l (push r (rest x))

theorem children (x : Active) {l r : Dense (ZMod x.val.p)}
    (eq : (node x).result.1 = some (l,r)) :
    @Fits x.val.p x.val.prime l x.val.n ∧ @Fits x.val.p x.val.prime r x.val.n :=
  @BitProbeDenseNode.children x.val.p x.val.prime (top x) x.val.d x.val.b x.val.n x.val.b
    (node x).t (topFits x) l r eq

theorem nextReady (x : Active) : @Ready x.val.p x.val.prime (nextState x) x.val.n := by
  let _ := x.val.prime
  unfold nextState
  split
  · simp [Ready]
  · rename_i l r h
    have fit := children x h
    exact push_ready fit.1 (push_ready fit.2 (restReady x))

def child (x : Active) : Walk :=
  let u := x.val
  ⟨u.p,u.prime,u.d,u.b,u.n,u.k-1,nextState x,(fun j => u.t ⟨j.val+1,by omega⟩),
    nextReady x,u.hd,(Nat.sub_le _ _).trans u.hk⟩

theorem view (x : Active) : forestTree x.val.t =
    .pair (nodeTree (node x).t) (forestTree (child x).t) :=
  Node.tab_head _ (valid x).1

theorem terminal (x : Done) : result x.val =
    (if x.val.s.pending.isEmpty then some x.val.s.found else none,1) := by
  have wrong := of_decide_eq_false (show decide (x.val.k ≠ 0 ∧ x.val.s.pending ≠ [])=false from x.property)
  rcases x with ⟨⟨p,hp,d,b,n,k,⟨todo,roots⟩,t,ready,hd,hk⟩,h⟩
  change ¬(k≠0 ∧ todo≠[]) at wrong
  cases k <;> cases todo <;> first | rfl | exact (wrong ⟨by simp,by simp⟩).elim

theorem advance (x : Active) : result x.val =
    let q := (node x).result
    let price := q.2+stepFee x.val.n
    if q.1.isSome then ((child x).result.1,(child x).result.2+price) else (none,price) := by
  have ok := valid x
  rcases x with ⟨⟨p,hp,d,b,n,k,⟨todo,roots⟩,t,ready,hd,hk⟩,h⟩
  change k≠0 ∧ todo≠[] at ok
  cases k with
  | zero => exact (ok.1 rfl).elim
  | succ k =>
    cases todo with
    | nil => exact (ok.2 rfl).elim
    | cons g gs =>
      let _ := hp
      simp only [result,node,Node.result,child,nextState,rest,top,List.head_cons,List.tail_cons]
      rw [walk]
      simp only [show (⟨0,Nat.succ_pos k⟩ : Fin (k+1)) = 0 by rfl]
      cases q : (BitProbeDenseNode.run g d b n b (t 0)).1 with
      | none => rfl
      | some v =>
        obtain ⟨l,r⟩ := v
        rfl

end Walk
end BitYProbeCount
#print axioms BitYProbeCount.Walk.advance
