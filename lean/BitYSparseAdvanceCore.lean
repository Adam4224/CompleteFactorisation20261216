module

public import BitYSparseSetup

@[expose] public section

/-! One full Krylov transition. The input setup is retained while two
matrix applications and two packed diagonal scalings are sequenced. -/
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

def advOut : T :=
  receipt (.fst .arg)
    (plus (.fst (.snd (index 3)))
      (plus (.fst (.snd (index 2))) (plus (.fst (.snd (index 1))) (.fst (.snd .arg)))))
def advLast : T :=
  .app (.lam advOut) (diagCode
    (.fst (.fst (.fst (.fst (index 3)))))
    (.fst (.snd (.fst (.fst (index 3)))))
    (.snd (.snd (.fst (.fst (index 3)))))
    (.fst (.snd (.snd (.fst (index 3)))))
    (.fst .arg))
def advForward : T :=
  .app (.lam advLast) (matrixCall
    (.fst (.fst (.fst (.fst (index 2)))))
    (.snd (.fst (.fst (.fst (index 2)))))
    (.fst (.snd (.fst (.fst (index 2)))))
    (.fst (.fst (.snd (.fst (index 2)))))
    (.fst .arg))
def advFirst : T :=
  .app (.lam advForward) (diagCode
    (.snd (.fst (.fst (.fst (index 1)))))
    (.fst (.snd (.fst (.fst (index 1)))))
    (.snd (.snd (.fst (.fst (index 1)))))
    (.snd (.snd (.snd (.fst (index 1)))))
    (.fst .arg))
def advBody : T :=
  .app (.lam advFirst) (matrixCall
    (.snd (.fst (.fst (.fst .arg))))
    (.fst (.fst (.fst (.fst .arg))))
    (.fst (.snd (.fst (.fst .arg))))
    (.snd (.fst (.snd (.fst .arg))))
    (.snd .arg))

def advCode (s x : T) : T := walk advBody s x

theorem advance_counted {p q : T} {i j : ℕ} (hf : f.length≤w+1)
    (h : Ready f fw bw d e x) (hv : RVector m w v y)
    (ep : Within p ρ x i) (eq : Within q ρ y j) :
    ∃ t,Within (advCode p q) ρ (paid t (advance f hf fw bw d e v).work)
        (i+j+advCost m c w (edges fw.get).length (edges bw.get).length) ∧
      RVector m w (BitSparseCorePrice.advance f fw bw d e v).1 t := by
  let B := advBound m c w ((edges fw.get).length+(edges bw.get).length)
  let a := (BitSparseCorePrice.applyMatrix bw v).1
  let b := BitSparseCorePrice.diagonal f e a
  let z := (BitSparseCorePrice.applyMatrix fw b).1
  let A := (matrix bw v).work
  let D := (diag f hf e a).work
  let F := (matrix fw b).work
  let G := (diag f hf d z).work
  have bill : (advance f hf fw bw d e v).work=A+(D+(F+G)) := advance_work hf fw bw d e v
  have ok : A+(D+(F+G))≤B := bill.symm.le.trans (advance f hf fw bw d e v).fits
  let args := T.pair x y
  let env := push args advBody ρ
  have s : Within (.fst .arg) env x 3 := Within.arg.left
  obtain ⟨ua,ea,ha,ca⟩ := matrix_eval h.hbw hv (h.ec s) (h.em s) (h.ew s)
    s.snd.fst.snd Within.arg.right
  let first := push ua advFirst env
  have u := (idx 1 args (env:=first) rfl).left
  obtain ⟨ud,ed,hd⟩ := diag_counted hf h.hf h.he ha (h.ec u) (h.ew u)
    u.fst.snd.snd u.snd.snd.snd Within.arg.fst
  let fwd := push (paid ud D) advForward first
  have r := (idx 2 args (env:=fwd) rfl).left
  obtain ⟨uf,ef,hf',cf⟩ := matrix_eval h.hfw hd (h.em r) (h.ec r) (h.ew r)
    r.snd.fst.fst Within.arg.left
  let last := push uf advLast fwd
  have l := (idx 3 args (env:=last) rfl).left
  obtain ⟨ug,eg,hg⟩ := diag_counted hf h.hf h.hd hf' (h.em l) (h.ew l)
    l.fst.snd.snd l.snd.snd.fst Within.arg.fst
  let out := push (paid ug G) advOut last
  have ac := (idx 3 ua (env:=out) rfl).snd.fst
  have dc := (idx 2 (paid ud D) (env:=out) rfl).right.left
  have fc := (idx 1 uf (env:=out) rfl).snd.fst
  rw [ca] at ac
  rw [cf] at fc
  have fg := plusB fc Within.arg.right.left (show F+G≤B by omega)
  have dfg := plusB dc fg (show D+(F+G)≤B by omega)
  have total := plusB ac dfg ok
  rw [←bill] at total
  have run := Within.lam.app (ep.mk eq) (Within.lam.app ea
    (Within.lam.app ed (Within.lam.app ef (Within.lam.app eg (paid_eval Within.arg.left total)))))
  exact ⟨ug,run.mono (by unfold advCost B; omega),hg⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.advance_counted
