module

public import BitYSparseObserve

@[expose] public section

/-! Replay descends through the actual coefficient list. Each step uses
one resident transition and one update of the accumulating vector. -/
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
variable {xs : List (Packed w)}

theorem replay_zero (hf : f.length≤w+1) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (v : Vector m w) :
    (replay f hf fw bw d e [] v).work=(∑ _i:Fin m,(w+1))+4*m := by
  rw [replay]
  simp only [BitSparsePaidFold.widen,BitSparsePaidFold.tab,BitSparsePaidFold.charge,
    BitSparseIndexed.get_tabulate,←List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem replay_next (hf : f.length≤w+1) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (v : Vector m w)
    (a : Packed w) (xs : List (Packed w)) :
    (replay f hf fw bw d e (a::xs) v).work=
      (advance f hf fw bw d e v).work+
        ((replay f hf fw bw d e xs (BitSparseCorePrice.advance f fw bw d e v).1).work+
        ((combine f hf a v (BitSparseCorePrice.replay f fw bw d e xs
          (BitSparseCorePrice.advance f fw bw d e v).1).1).work+4)) := by
  rw [replay]
  change (advance f hf fw bw d e v).work+
    ((replay f hf fw bw d e xs (advance f hf fw bw d e v).value).work+
      ((combine f hf a v (replay f hf fw bw d e xs
        (advance f hf fw bw d e v).value).value).work+4))=_
  rw [(advance f hf fw bw d e v).agrees,(replay f hf fw bw d e xs _).agrees]

def replayOut : T :=
  receipt (.fst .arg)
    (plus (fee (index 2)) (plus (fee (index 1)) (plus (fee .arg) (lit 4))))
def replayAdd : T :=
  .app (.lam replayOut) (combineCode
    (.fst (.fst (.fst (.fst (index 2)))))
    (.fst (.snd (.fst (.fst (index 2)))))
    (.snd (.snd (.fst (.fst (index 2)))))
    (.fst (.fst (.snd (index 2)))) (.snd (.snd (index 2))) (.fst .arg))
def replayStep : T :=
  .app (.lam replayAdd)
    (.app (.snd .outer)
      (.mk (.fst (index 1)) (.mk (.snd (.fst (.snd (index 1)))) (.fst .arg))))
def zeroEntry : T :=
  receipt (zeroPacked (.fst (.snd (.fst (.fst (index 1))))))
    (inc (.fst (.snd (.fst (.fst (index 1))))))
def replayBody : T :=
  .branch (.fst (.snd .arg)) (tab (.fst (.fst (.fst (.fst .arg)))) zeroEntry)
    (.app (.lam replayStep) (advCode (.fst .arg) (.snd (.snd .arg))))
def replayBase (m w B : ℕ) :=
  m*(packCost w+tick B+20)+tabCost m B+16
def replayCost (m c w S L B : ℕ) :=
  advCost m c w S L+combineCost m w+3*tick B+144

theorem replay_body (hf : f.length≤w+1) (h : Ready f fw bw d e x)
    (hl : RL (RPacked w) xs y) (hv : RVector m w v z)
    (ok : (replay f hf fw bw d e xs v).work≤B) (ρ : T) :
    ∃ t,Within replayBody (push (.pair x (.pair y z)) replayBody ρ)
      (paid t (replay f hf fw bw d e xs v).work)
      (xs.length*replayCost m c w (edges fw.get).length (edges bw.get).length B+replayBase m w B) ∧
      RVector m w (BitSparseCorePrice.replay f fw bw d e xs v).1 t := by
  induction xs generalizing y v z with
  | nil =>
    change y=.nil at hl
    subst y
    rw [replay_zero] at ok ⊢
    let args := T.pair x (.pair .nil z)
    let env := push args replayBody ρ
    have cap : Within (.fst .arg) env x 3 := Within.arg.left
    have each (l : Fin m) : ∃ t, Within zeroEntry (push (num l.val) zeroEntry env)
        (paid t (w+1)) (packCost w+tick B+20) ∧ RPacked w (BitSparseCorePrice.pack 0) t := by
      have room : w+1≤B :=
        (Finset.single_le_sum (f:=fun _ : Fin m=>w+1) (fun _ _=>Nat.zero_le _)
          (Finset.mem_univ l)).trans ((Nat.le_add_right _ _).trans ok)
      let sub := push (num l.val) zeroEntry env
      have ew := h.ew (idx 1 args (env:=sub) rfl).left
      obtain ⟨t,et,ht⟩ := zero_packed ew
      exact ⟨_,(paid_eval et (inc_eval ew room)).mono (by omega),ht⟩
    obtain ⟨t,et,ht⟩ := tab_eval (h.em cap) (work:=fun _=>w+1) (C:=fun _=>packCost w+tick B+20)
      (R:=RPacked w) (f:=fun _=>BitSparseCorePrice.pack 0) each ok
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at et ⊢
    exact ⟨_,(Within.arg.right.left.no et).mono
      (by rw [List.length_nil,zero_mul,zero_add]; unfold replayBase; omega),ht⟩
  | cons a xs ih =>
    obtain ⟨l,y,rfl,hl,hy⟩ := hl
    rw [replay_next] at ok ⊢
    let A := (advance f hf fw bw d e v).work
    let after := (BitSparseCorePrice.advance f fw bw d e v).1
    let R := (replay f hf fw bw d e xs after).work
    let D := (combine f hf a v (BitSparseCorePrice.replay f fw bw d e xs after).1).work
    change A+(R+(D+4))≤B at ok
    let args := T.pair x (.pair (.pair l y) z)
    let env := push args replayBody ρ
    have cap : Within (.fst .arg) env x 3 := Within.arg.left
    obtain ⟨u,eu,hu⟩ := advance_counted hf h hv cap Within.arg.right.right
    let step := push (paid u A) replayStep env
    have args' := idx 1 args (env:=step) rfl
    have self : Within (.snd .outer) step (.pair replayBody ρ) 4 := Within.outer.right
    obtain ⟨r,er,hr⟩ := ih hy hu (show R≤B by omega)
    have recd := self.app (args'.left.mk (args'.right.left.right.mk Within.arg.left)) er
    let inner := push (paid r R) replayAdd step
    have first := idx 2 args (env:=inner) rfl
    have s := first.left
    obtain ⟨j,ej,hj⟩ := combine_counted hf h.hf hl hv hr (h.em s) (h.ew s)
      s.fst.snd.snd first.right.left.left first.right.right Within.arg.left
    let out := push (paid j D) replayOut inner
    have total := plusB (Within.arg (x:=paid j D) (f:=.pair replayOut inner)).right.left .literal
      (show D+4≤B by omega)
    have sub := plusB (idx 1 (paid r R) (env:=out) rfl).right.left total (show R+(D+4)≤B by omega)
    have bill := plusB (idx 2 (paid u A) (env:=out) rfl).right.left sub ok
    have ret := paid_eval Within.arg.left bill
    refine ⟨_,(Within.arg.right.left.yes (Within.lam.app eu
      (Within.lam.app recd (Within.lam.app ej ret)))).mono ?_,hj⟩
    rw [List.length_cons,Nat.succ_mul xs.length (replayCost _ _ _ _ _ _)]
    unfold replayCost
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.replay_body
