module

public import BitYProbeCountForestRead
public import BitProbeDenseForest

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open NativeProbeLazyRoots (ScalarNode Rank)
open BitProbeDenseNode (Fits attemptCap sample access)
open BitProbeDenseFactor (cut cutCap)
open BitProbeDenseClock (powStep euclidStep reduction normalization productCost)
open BitProbeDenseDivisionPrice (cap)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem attempt_small {S : Type} {w d b n p : S → ℕ}
    (dd : Small w d) (bb : Small w b) (nn : Small w n) (pp : Small w p) :
    Small w (fun s => attemptCap (d s) (b s) (n s) (p s)) := by
  have a : Small w (fun s => access (d s) (b s) (n s)) :=
    (((Small.const 64).mul (dd.add (.const 2))).mul (bb.add (.const 1))).mul
      ((dd.add nn).add (.const 2))
  have d1 : Small w (fun s => cap (n s)) :=
    (Small.const 1000).mul ((nn.add (.const 2)).pow 3)
  have d2 : Small w (fun s => cap (3*n s)) :=
    (Small.const 1000).mul ((((Small.const 3).mul nn).add (.const 2)).pow 3)
  have h : Small w (fun s => normalization (n s) (p s)) := (Small.const 32).mul
    ((nn.add (((Small.const 2).mul pp).add (.const 3))).add (.const 1))
  have scan := (Small.const 32).mul ((nn.add nn).add (.const 1))
  have eu : Small w (fun s => euclidStep (n s) (p s)) := (scan.add h).add d1
  have red : Small w (fun s => reduction (n s)) :=
    d2.add ((Small.const 32).mul ((((Small.const 3).mul nn).add nn).add (.const 1)))
  have prod : Small w (fun s => productCost (2*n s) (n s)) :=
    (Small.const 32).mul (((((Small.const 2).mul nn).add nn).add (.const 1)).pow 2)
  have pow : Small w (fun s => powStep (n s)) :=
    (red.add ((Small.const 2).mul prod)).add (.const 16)
  have fac : Small w (fun s => BitProbeDenseFactor.factorCap (n s) (p s)) :=
    ((((pp.add (.const 1)).mul pow).add ((Small.const 1).add (nn.mul eu))).add h).add
      ((Small.const 32).mul (((nn.add nn).add nn).add (.const 1)))
  exact a.add ((fac.add scan).add d1)

structure Node where
  p : ℕ
  prime : Fact p.Prime
  d : ℕ
  b : ℕ
  n : ℕ
  k : ℕ
  g : Dense (ZMod p)
  t : ScalarNode p d k
  hg : @Fits p prime g n
  hd : d+2 ≤ n
  hk : k ≤ b

namespace Node
variable (s : Node)
def input := T.pair (num s.p) (.pair (num s.d) (.pair (num s.b)
  (.pair (num s.n) (.pair (num s.k) (.pair (denseTree s.g) (nodeTree s.t))))))
def scale := s.p.size+s.d+s.b+s.n
def result := @BitProbeDenseNode.run s.p s.prime s.g s.d s.b s.n s.k s.t
def live := decide (s.k ≠ 0)
abbrev Active := {s : Node // s.live=true}
abbrev Done := {s : Node // s.live=false}

theorem large : 1<s.p := s.prime.out.one_lt
theorem ns : Small scale n := Small.scale.mono (by intro u; unfold scale; omega)
theorem ds : Small scale d := Small.scale.mono (by intro u; unfold scale; omega)
theorem bs : Small scale b := Small.scale.mono (by intro u; unfold scale; omega)
theorem fuel : Small scale k := bs.mono (fun s => s.hk)
theorem width : Small scale (fun s => s.p.size) := Small.scale.mono (by intro u; unfold scale; omega)

theorem fee : Small scale (fun s => s.result.2) :=
  ((Small.const 1).add (fuel.mul (attempt_small ds bs ns width))).mono
    (fun u => @BitProbeDenseNode.bound u.p u.prime u.g u.d u.b u.n u.p.size u.k u.t u.hg u.hd le_rfl)

theorem valid (u : Active) : u.val.k ≠ 0 := of_decide_eq_true u.property
def first (u : Active) := u.val.t ⟨0,Nat.pos_of_ne_zero (valid u)⟩
def trial (u : Active) := @sample u.val.p u.val.prime u.val.g u.val.d (first u)
def child (u : Active) : Node :=
  let s := u.val
  ⟨s.p,s.prime,s.d,s.b,s.n,s.k-1,s.g,(fun j => s.t ⟨j.val+1,by omega⟩),s.hg,s.hd,
    (Nat.sub_le _ _).trans s.hk⟩

theorem tab_head {m : ℕ} (f : Fin m → T) (nz : m ≠ 0) : tab f =
    .pair (f ⟨0,Nat.pos_of_ne_zero nz⟩)
      (tab (fun j : Fin (m-1) => f ⟨j.val+1, by omega⟩)) := by
  cases m with
  | zero => exact (nz rfl).elim
  | succ k =>
    rw [tab,List.ofFn_succ]
    rfl

theorem view (u : Active) : nodeTree u.val.t =
    .pair (scalarTree (first u)) (nodeTree (child u).t) :=
  tab_head _ (valid u)

theorem terminal (u : Done) : result u.val = (none,1) := by
  have zero := not_not.mp (of_decide_eq_false (show decide (u.val.k ≠ 0)=false from u.property))
  rcases u with ⟨⟨p,hp,d,b,n,k,g,t,hg,hd,hk⟩,h⟩
  change k=0 at zero
  subst k
  rfl

theorem advance (u : Active) : result u.val =
    let work := access u.val.d u.val.b u.val.n
    match trial u with
    | none => (none,work)
    | some a =>
      let z := @cut u.val.p u.val.prime u.val.g a
      match z.1 with
      | some qr => (some qr,work+z.2)
      | none => ((child u).result.1,(child u).result.2+(work+z.2)) := by
  have nz := valid u
  rcases u with ⟨⟨p,hp,d,b,n,k,g,t,hg,hd,hk⟩,h⟩
  change k≠0 at nz
  cases k with
  | zero => exact (nz rfl).elim
  | succ k =>
    let _ := hp
    simp only [result,trial,first,child]
    rw [BitProbeDenseNode.run,show (⟨0,Nat.succ_pos k⟩ : Fin (k+1)) = 0 by rfl]
    cases seen : sample g d (t 0) with
    | none => rfl
    | some a =>
      cases pair : (cut g a).1 <;> simp only [pair] <;> rfl

end Node
end BitYProbeCount
#print axioms BitYProbeCount.Node.advance
