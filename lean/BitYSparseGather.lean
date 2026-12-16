module

public import BitYSparseMulMod

@[expose] public section

/-! Marshal between trie-backed words and linked coefficient lists.
Gathering accumulates the observed traversal lengths for every digit. -/
namespace BitYSparseCode
open BitXCode BitYCost BitSparseScalarSlotTrace
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {B n m i j k w : ℕ} {x y z t p q r ρ : T} {a b f : Word}

open BitSparseCorePrice (Packed unpack)
open BitYTrie (listOfFnCode generate_call Tabulated)

def unpackDigit : T := get (.snd (index 1)) .arg
def unpackBody : T := .app (.app listOfFnCode (.fst .arg)) (.lam unpackDigit)
def unpackCode (w a : T) : T := .app (.lam unpackBody) (.mk w a)
def unpackCost (w : ℕ) := w*(22*w.size+30)+w*(15*w.size+40)+32

theorem unpack_eval {v : Packed w} (hv : RPacked w v x)
    (ew : Within p ρ (num w) i) (ea : Within q ρ x j) :
    ∃ t,Within (unpackCode p q) ρ t (i+j+unpackCost w) ∧
      RW (SparseBitField.ofBlock (unpack v)) t := by
  let env := push (.pair (num w) x) unpackBody ρ
  have each : Tabulated (RZ 2) (unpack v) (.pair unpackDigit env)
      (fun _=>22*w.size+30) := by
    intro l
    let sub := push (num l.val) unpackDigit env
    have cap := idx 1 (.pair (num w) x) (env:=sub) rfl
    obtain ⟨u,⟨c,le,ec⟩,hu⟩ := get_eval hv cap.right l .arg
    exact ⟨_,unpackDigit,env,c,rfl,ec,hu,by change c ≤ 22*w.size+30; omega⟩
  obtain ⟨u,c,ec,hu,le⟩ := generate_call each BitYTrie.generateCall
    (.pair (.lam BitYTrie.generateCall) env)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at le
  have list : Within unpackBody env u (1+3+1+1+1+c+1) :=
    (Within.lam.app Within.arg.left .lam).app .lam (exact_cost ec)
  exact ⟨_,(Within.lam.app (ew.mk ea) list).mono (by unfold unpackCost; omega),hu⟩

def embed : T := receipt (.fst .arg) (.snd .arg)
def gatherDigit : T := .app (.lam embed) (walk lookupBody .arg (.snd (index 1)))
def gatherBody : T := tab (.fst .arg) gatherDigit
def gatherCode (w a : T) : T := .app (.lam gatherBody) (.mk w a)
def gatherCost (w B : ℕ) := w*(steps B B+24)+tabCost w B+6

theorem gather_eval (ha : RW a x) (hw : w≤B) (ok : (gather w a).2+4*w≤B)
    (ew : Within p ρ (num w) i) (ea : Within q ρ x j) :
    ∃ t,Within (gatherCode p q) ρ (paid t ((gather w a).2+4*w)) (i+j+gatherCost w B) ∧
      RPacked w (gather w a).1 t := by
  let env := push (.pair (num w) x) gatherBody ρ
  let work := fun l : Fin w=>(getRun l.val a).2
  have each (l : Fin w) : ∃ t, Within gatherDigit (push (num l.val) gatherDigit env)
      (paid t (work l)) (steps B B+24) ∧ RZ 2 (getRun l.val a).1 t := by
    let sub := push (num l.val) gatherDigit env
    have cap := idx 1 (.pair (num w) x) (env:=sub) rfl
    have le : work l≤B :=
      (Finset.single_le_sum (f:=work) (fun _ _=>Nat.zero_le _) (Finset.mem_univ l)).trans
        ((Nat.le_add_right _ _).trans ok)
    have small : steps B (getRun l.val a).2≤steps B B :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
    obtain ⟨t,et,ht⟩ := lookup_word ha (l.isLt.le.trans hw) le Within.arg cap.right
    exact ⟨t,(Within.lam.app et (paid_eval Within.arg.left Within.arg.right)).mono
      (by omega),ht⟩
  have width : Within (.fst .arg) env (num w) 3 := Within.arg.left
  obtain ⟨t,et,ht⟩ := tab_eval width (C:=fun _=>steps B B+24)
    (work:=work) (R:=RZ 2) (f:=fun l=>(getRun l.val a).1) each ok
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at et
  exact ⟨_,(Within.lam.app (ew.mk ea) et).mono (by unfold gatherCost; omega),ht⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.gather_eval
