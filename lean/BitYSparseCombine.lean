module

public import BitYSparseDot

@[expose] public section

/-! The materialized replay update, with the exact observed charges
of the multiplications and a fixed add fee per output coefficient. -/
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

open BitSparsePaidKrylov (combine combineBudget)
open BitSparsePaidFold (mul)
variable {a : Packed w} {b d : Vector m w}

def combineOut : T :=
  receipt (addPacked (.snd (.fst (.fst (index 2)))) (.fst .arg)
    (get (.snd (.snd (index 2))) (index 1)))
    (plus (fee .arg) (plus (addFee (.snd (.fst (.fst (index 2))))) (lit 3)))
def combineEntry : T :=
  .app (.lam combineOut)
    (productCode (.snd (.fst (.fst (index 1)))) (.fst (.snd (.fst (index 1))))
      (.snd (.snd (.fst (index 1)))) (get (.fst (.snd (index 1))) .arg))
def combineBody : T := tab (.fst (.fst (.fst .arg))) combineEntry
def combineCode (m w f a b d : T) : T :=
  .app (.lam combineBody) (.mk (.mk (.mk m w) (.mk f a)) (.mk b d))
def combineCost (m w : ℕ) :=
  m*dotStep m w (combineBudget m w)+tabCost m (combineBudget m w)+12

theorem combine_work (hf : f.length≤w+1) (a : Packed w) (b d : Vector m w) :
    (combine f hf a b d).work=
      (∑ i:Fin m,((mul f hf a (b.get i)).work+(8*(w+1)+3)))+4*m := by
  simp only [combine,BitSparsePaidVector.overhead,BitSparsePaidFold.next,BitSparsePaidFold.plus,
    BitSparsePaidFold.charge,BitSparsePaidFold.widen,BitSparsePaidFold.tab,
    BitSparseIndexed.get_tabulate,←List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_def,id_eq]

theorem combine_counted {p q r u v s : T} {i j k l g o : ℕ}
    (hf : f.length≤w+1) (h : RW f x) (ha : RPacked w a y)
    (hb : RVector m w b z) (hd : RVector m w d t)
    (em : Within p ρ (num m) i) (ew : Within q ρ (num w) j) (ef : Within r ρ x k)
    (ea : Within u ρ y l) (eb : Within v ρ z g) (ed : Within s ρ t o) :
    ∃ l',Within (combineCode p q r u v s) ρ (paid l' (combine f hf a b d).work)
      (i+j+k+l+g+o+combineCost m w) ∧ RVector m w (BitSparseCorePrice.combine f a b d) l' := by
  let B := combineBudget m w
  let args := T.pair (.pair (.pair (num m) (num w)) (.pair x y)) (.pair z t)
  let env := push args combineBody ρ
  let work := fun r : Fin m=>(mul f hf a (b.get r)).work+(8*(w+1)+3)
  have ok : (∑ r,work r)+4*m≤B :=
    (combine_work hf a b d).symm.le.trans (combine f hf a b d).fits
  let fn := fun r=>BitSparseCorePrice.add (BitSparseCorePrice.product f a (b.get r)) (d.get r)
  have each (r : Fin m) : ∃ t, Within combineEntry (push (num r.val) combineEntry env)
      (paid t (work r)) (dotStep m w B) ∧ RPacked w (fn r) t := by
    let sub := push (num r.val) combineEntry env
    have cap := idx 1 args (env:=sub) rfl
    have le : work r≤B :=
      (Finset.single_le_sum (f:=work) (fun _ _=>Nat.zero_le _) (Finset.mem_univ r)).trans
        ((Nat.le_add_right _ _).trans ok)
    obtain ⟨u,eu,hu⟩ := get_eval hb cap.right.left r .arg
    obtain ⟨v,ev,hv⟩ := product_counted hf h ha hu cap.left.left.right cap.left.right.left
      cap.left.right.right eu
    let out := push (paid v (mul f hf a (b.get r)).work) combineOut sub
    have pair := idx 2 args (env:=out) rfl
    obtain ⟨e,ee,he⟩ := get_eval hd pair.right.right r (idx 1 (num r.val) rfl)
    obtain ⟨j,ej,hj⟩ := add_packed hv he pair.left.left.right Within.arg.left ee
    unfold work at le
    have fee := fee_eval pair.left.left.right (show 8*(w+1)≤B by omega)
    have step := plusB fee .literal (show 8*(w+1)+3≤B by omega)
    have bill := plusB Within.arg.right.left step le
    exact ⟨_,(Within.lam.app ev (paid_eval ej bill)).mono (by unfold dotStep; omega),hj⟩
  have size : Within (.fst (.fst (.fst .arg))) env (num m) 5 := Within.arg.left.left.left
  obtain ⟨u,eu,hu⟩ := tab_eval size (C:=fun _=>dotStep m w B)
    (work:=work) (R:=RPacked w) (f:=fn) each ok
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at eu
  rw [show (∑ r,work r)+4*m=(combine f hf a b d).work from (combine_work hf a b d).symm] at eu
  exact ⟨_,(Within.lam.app (((em.mk ew).mk (ef.mk ea)).mk (eb.mk ed)) eu).mono
    (by unfold combineCost B; omega),hu⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.combine_counted
