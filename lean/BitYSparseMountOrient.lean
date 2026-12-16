module

public import BitYSparseMountBuckets
public import BitMountPrepare

@[expose] public section

/-! Counted construction of the mounted sparse matrix. -/
namespace BitYSparseMount
open BitXCode BitYCost BitYSparseCode
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {α : Type} {m n i j w : ℕ} {x y ρ p q : T}

open SparseSupportTranspose (Table columns)
open BitSparseIndexed (tabulate)
open BitSparseLiveReserve (fromSupports)
open BitYSparseCore (RMount)
variable {S : ℕ}

def rows (rs : Fin m→List (Fin n)) := vec numList (List.ofFn rs)
def input (m n S : ℕ) (t : T) := T.pair (num m) (.pair (num n) (.pair (num S) t))

def cell : T := .app (.lam bucketBody)
   (.mk .arg (.mk (finList (.fst (index 1))) (.snd (.snd (.snd (index 1))))))
def cells (m n S : ℕ) := S*perEdge n+m*56+finCost m+36

theorem numList_ok (xs : List (Fin n)) : RL (RF n) xs (numList xs) :=
  represents _ _ (fun _=>rfl)

theorem cell_run (rs : Fin m→List (Fin n)) (len : (List.ofFn rs).flatten.length=S)
    (j : Fin n) (body ρ : T) :
    let env := push (input m n S (rows rs)) body ρ
    let sub := push (num j.val) cell env
    ∃ t,Within cell sub t (cells m n S) ∧ RL (RF m) ((columns rs).get j) t := by
  let env := push (input m n S (rows rs)) body ρ
  let sub := push (num j.val) cell env
  have h := idx 1 (input m n S (rows rs)) (env:=sub) rfl
  obtain ⟨u,eu,hu⟩ := fin_list h.left
  have run := bucket_run rs j (List.finRange m) hu sub
  rw [←List.ofFn_eq_map,len,List.length_finRange] at run
  have arg : Within .arg sub (num j.val) 2 := .arg
  exact ⟨_,(Within.app .lam (arg.mk (eu.mk h.right.right.right)) run).mono
    (by unfold cells; omega),numList_ok _⟩

def orientBody : T :=
  .mk (.mk (.app BitYTrie.fromListCode (.snd (.snd (.snd .arg)))) (.literal .nil))
    (.mk (make (.fst (.snd .arg)) cell)
      (.mk (plus (.fst (.snd (.snd .arg))) (.fst (.snd (.snd .arg)))) (.literal .nil)))

def orientCost (m n S : ℕ) :=
  m*(56*m.size+64)+n*cells m n S+n*(71*n.size+104)+80*S.size+160

theorem orient_run (rs : Fin m→List (Fin n)) (len : (List.ofFn rs).flatten.length=S) (ρ : T) :
    ∃ v, Within orientBody (push (input m n S (rows rs)) orientBody ρ) v (orientCost m n S) ∧
      RMount m n (fromSupports rs) v := by
  let env := push (input m n S (rows rs)) orientBody ρ
  have h : Within .arg env (input m n S (rows rs)) 2 := .arg
  have repr : RL (RL (RF n)) (List.ofFn rs) (rows rs) := represents _ _ numList_ok
  have sub := h.right.right.right
  obtain ⟨_,ls,es⟩ := sub
  obtain ⟨fw,k,ef,hf,lf⟩ := BitYTrie.from_list_counted repr es
  rw [List.length_ofFn] at lf
  rw [←Array.toList_ofFn,Array.toArray_toList] at hf
  obtain ⟨bw,eb,hb⟩ := make_eval (R:=RL (RF m)) (f:=(columns rs).get)
    h.right.left (fun j=>cell_run rs len j orientBody ρ)
  rw [eta] at hb
  have ev := plus_eval h.right.right.left h.right.right.left
  have read := ((exact_cost ef).mk (Within.literal (y:=.nil))).mk
    (eb.mk (ev.mk (Within.literal (y:=.nil))))
  refine ⟨_,read.mono (by unfold orientCost; omega),?_⟩
  rw [←BitMountPrepare.reference]
  have total : (SparseSequentialProducts.edges (tabulate rs).get).length=S := by
    simp only [SparseSequentialProducts.edges_length,BitSparseIndexed.get_tabulate]
    rw [←List.ofFn_eq_map]
    rw [List.length_flatten,List.map_ofFn] at len
    exact len
  refine ⟨⟨hf,rfl,trivial⟩,?_,?_,rfl,trivial⟩
  · change RSupport n m (columns (tabulate rs).get) bw
    rw [show (tabulate rs).get=rs from funext (BitSparseIndexed.get_tabulate rs)]
    exact hb
  · change num (S+S)=num (2*(SparseSequentialProducts.edges (tabulate rs).get).length)
    rw [total,two_mul]

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.orient_run
