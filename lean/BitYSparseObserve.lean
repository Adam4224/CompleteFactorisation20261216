module

public import BitYSparseCombine

@[expose] public section

/-! Observe the Krylov sequence with one advance and one dot product
per step. The induction tracks the actual work stored with the sequence. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

variable {fw : Table m (List (Fin c))} {bw : Table c (List (Fin m))}
    {d v : Vector m w} {e : Vector c w}
open BitSparsePaidKrylov (observe replay dot combine step)
variable {u : Vector m w} {B : ℕ}

theorem observe_zero (hf : f.length≤w+1) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (u v : Vector m w) :
    (observe f hf fw bw d e u 0 v).work=1 := by
  rw [observe]
  exact work_mpr _ (BitSparsePaidFold.charge ([] : List (Packed w)) 1) rfl (by simp)

theorem observe_next (hf : f.length≤w+1) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (u v : Vector m w) (n : ℕ) :
    (observe f hf fw bw d e u (n+1) v).work=
      (advance f hf fw bw d e v).work+((dot f hf u v).work+
        ((observe f hf fw bw d e u n (BitSparseCorePrice.advance f fw bw d e v).1).work+4)) := by
  rw [observe]
  change (advance f hf fw bw d e v).work+((dot f hf u v).work+
    ((observe f hf fw bw d e u n (advance f hf fw bw d e v).value).work+4))=_
  rw [(advance f hf fw bw d e v).agrees]

def observeOut : T :=
  receipt (.mk (.fst .arg) (.fst (index 1)))
    (plus (fee (index 2)) (plus (fee .arg) (plus (fee (index 1)) (lit 4))))
def observeDot : T :=
  .app (.lam observeOut) (dotCode
    (.fst (.fst (.fst (.fst (.fst (index 2))))))
    (.fst (.snd (.fst (.fst (.fst (index 2))))))
    (.snd (.snd (.fst (.fst (.fst (index 2))))))
    (.snd (.fst (index 2))) (.snd (.snd (index 2))))
def observeStep : T :=
  .app (.lam observeDot)
    (.app (.snd .outer)
      (.mk (.fst (index 1)) (.mk (.app predCode (.fst (.snd (index 1)))) (.fst .arg))))
def observeBody : T :=
  .branch (.fst (.snd .arg)) (receipt (lit 0) (lit 1))
    (.app (.lam observeStep) (advCode (.fst (.fst .arg)) (.snd (.snd .arg))))

def observeCost (m c w S L B : ℕ) :=
  advCost m c w S L+dotCost m w+4*tick B+136

theorem observe_body (hf : f.length≤w+1) (h : Ready f fw bw d e x)
    (hu : RVector m w u y) (hv : RVector m w v z)
    (hn : n≤B) (ok : (observe f hf fw bw d e u n v).work≤B) (ρ : T) :
    ∃ t,Within observeBody (push (.pair (.pair x y) (.pair (num n) z)) observeBody ρ)
      (paid t (observe f hf fw bw d e u n v).work)
      ((n+1)*observeCost m c w (edges fw.get).length (edges bw.get).length B) ∧
      RL (RPacked w) (BitSparseCorePrice.observe f fw bw d e u n v).1 t := by
  induction n generalizing v z with
  | zero =>
    rw [num_zero,observe_zero]
    exact ⟨.nil,(Within.arg.right.left.no (paid_eval .literal .literal)).mono
      (by rw [zero_add,one_mul]; unfold observeCost; omega),rfl⟩
  | succ n ih =>
    rw [observe_next] at ok ⊢
    let A := (advance f hf fw bw d e v).work
    let D := (dot f hf u v).work
    let R := (observe f hf fw bw d e u n (BitSparseCorePrice.advance f fw bw d e v).1).work
    change A+(D+(R+4))≤B at ok
    let args := T.pair (.pair x y) (.pair (num (n+1)) z)
    let env := push args observeBody ρ
    have cap : Within (.fst (.fst .arg)) env x 4 := Within.arg.left.left
    obtain ⟨a,ea,ha⟩ := advance_counted hf h hv cap Within.arg.right.right
    let step := push (paid a A) observeStep env
    have args' := idx 1 args (env:=step) rfl
    have pred := predB args'.right.left hn
    have self : Within (.snd .outer) step (.pair observeBody ρ) 4 := Within.outer.right
    obtain ⟨r,er,hr⟩ := ih ha (by omega) (show R≤B by omega)
    have recd := self.app (args'.left.mk (pred.mk Within.arg.left)) er
    let inner := push (paid r R) observeDot step
    have first := idx 2 args (env:=inner) rfl
    have s := first.left.left
    obtain ⟨j,ej,hj⟩ := dot_counted hf h.hf hu hv (h.em s) (h.ew s)
      s.fst.snd.snd first.left.right first.right.right
    let out := push (paid j D) observeOut inner
    have result := idx 1 (paid r R) (env:=out) rfl
    have total := plusB result.right.left .literal (show R+4≤B by omega)
    have subtotal := plusB Within.arg.right.left total (show D+(R+4)≤B by omega)
    have bill := plusB (idx 2 (paid a A) (env:=out) rfl).right.left subtotal ok
    have ret := paid_eval (Within.arg.left.mk result.left) bill
    refine ⟨_,(Within.arg.right.left.positive (Nat.succ_pos n) (Within.lam.app ea
      (Within.lam.app recd (Within.lam.app ej ret)))).mono ?_,_,_,rfl,hj,hr⟩
    rw [Nat.succ_mul (n+1) (observeCost _ _ _ _ _ _)]
    unfold observeCost
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.observe_body
