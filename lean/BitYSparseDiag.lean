module

public import BitYSparseProduct

@[expose] public section

/-! A resident diagonal scaling needs a single packed multiplication
per output. The cost includes both vector reads and the resulting trie. -/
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


def diagOverhead : T := receipt (.fst .arg) (plus (.fst (.snd .arg)) (lit 2))
def diagEntry : T := .app (.lam diagOverhead)
  (productCode (.fst (.snd (.fst (index 1)))) (.snd (.snd (.fst (index 1))))
    (get (.fst (.snd (index 1))) .arg) (get (.snd (.snd (index 1))) .arg))
def diagBody : T := tab (.fst (.fst .arg)) diagEntry
def diagCode (n w f a b : T) : T := .app (.lam diagBody) (.mk (.mk n (.mk w f)) (.mk a b))

def diagBound (n w : ℕ) := n*(50*(w+1)^2+2)+4*n
def diagDigit (n w : ℕ) := 44*n.size+productCost w+tick (diagBound n w)+112
def diagCost (n w : ℕ) := n*diagDigit n w+tabCost n (diagBound n w)+10

theorem diag_work (f : Word) (hf : f.length≤w+1) (a b : Vector n w) :
    (diag f hf a b).work=(∑ i:Fin n,((BitSparsePaidFold.mul f hf (a.get i) (b.get i)).work+2))+4*n := by
  simp only [diag,BitSparsePaidVector.overhead,BitSparsePaidFold.widen,BitSparsePaidFold.tab,
    BitSparseIndexed.get_tabulate,←List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_def,id_eq]

theorem diag_counted {a b : Vector n w} {p q r u v : T} {i j k l g : ℕ}
    (hf : f.length≤w+1) (h : RW f x) (ha : RVector n w a y) (hb : RVector n w b z)
    (en : Within p ρ (num n) i) (ew : Within q ρ (num w) j) (ef : Within r ρ x k)
    (ea : Within u ρ y l) (eb : Within v ρ z g) :
    ∃ t,Within (diagCode p q r u v) ρ (paid t (diag f hf a b).work)
      (i+j+k+l+g+diagCost n w) ∧ RVector n w (BitSparseCorePrice.diagonal f a b) t := by
  let B := diagBound n w
  let args := T.pair (.pair (num n) (.pair (num w) x)) (.pair y z)
  let env := push args diagBody ρ
  let work := fun d : Fin n=>(BitSparsePaidFold.mul f hf (a.get d) (b.get d)).work+2
  have ok : (∑ d,work d)+4*n≤B := (diag_work f hf a b).symm.le.trans (diag f hf a b).fits
  have each (d : Fin n) : ∃ t, Within diagEntry (push (num d.val) diagEntry env)
      (paid t (work d)) (diagDigit n w) ∧
      RPacked w (BitSparseCorePrice.product f (a.get d) (b.get d)) t := by
    let sub := push (num d.val) diagEntry env
    have cap := idx 1 args (env:=sub) rfl
    have le : work d≤B :=
      (Finset.single_le_sum (f:=work) (fun _ _=>Nat.zero_le _) (Finset.mem_univ d)).trans
        ((Nat.le_add_right _ _).trans ok)
    obtain ⟨u,eu,hu⟩ := get_eval ha cap.right.left d .arg
    obtain ⟨v,ev,hv⟩ := get_eval hb cap.right.right d .arg
    obtain ⟨r,er,hr⟩ := product_counted hf h hu hv cap.left.right.left cap.left.right.right eu ev
    refine ⟨_,(Within.lam.app er (paid_eval Within.arg.left
      (plusB Within.arg.right.left .literal le))).mono ?_,hr⟩
    unfold diagDigit B
    omega
  have size : Within (.fst (.fst .arg)) env (num n) 4 := Within.arg.left.left
  obtain ⟨t,et,ht⟩ := tab_eval size (C:=fun _=>diagDigit n w) (work:=work)
    (R:=RPacked w) (f:=fun d=>BitSparseCorePrice.product f (a.get d) (b.get d)) each ok
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at et
  rw [show (∑ d,work d)+4*n=(diag f hf a b).work from (diag_work f hf a b).symm] at et
  exact ⟨_,(Within.lam.app ((en.mk (ew.mk ef)).mk (ea.mk eb)) et).mono
    (by unfold diagCost B; omega),ht⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.diag_counted
