module

public import BitYCost
public import BitSparsePaidVector
public import BitYTrieGenerate
public import BitYArithmeticAdd
public import BitXCodeZMod
public import BitXStruct

@[expose] public section

/-! Tree representations compatible with the Y compiler. Lookups of
sparse supports and vectors read just one binary key in a trie. -/
namespace BitYSparseCode
open BitXCode BitXHeap.Tree BitYCost
open BitYTrie (RA read getBody get_counted frame_counted Tabulated)
open BitSparsePaidFold (Paid)
open SparseSupportTranspose (Table)
open BitSparseCorePrice (Packed Vector)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

variable {α : Type} {R : Rel α} {n m w : ℕ} {p q x y ρ : T} {i j : ℕ}

def RT (n : ℕ) (R : Rel α) : Rel (Table n α) := fun v=>
  more (RA R v.data) (more (Erased (v.data.size=n) v.exactSize) (fun _=>True))

def RR (R : Rel α) {z : α} {b : ℕ} : Rel (Paid z b) := fun v=>
  more (R v.value) (more (RN v.work)
    (more (Erased (v.value=z) v.agrees) (more (Erased (v.work≤b) v.fits) (fun _=>True))))

abbrev RPacked (w : ℕ) := RT w (RZ 2)
abbrev RVector (n w : ℕ) := RT n (RPacked w)
abbrev RSupport (m n : ℕ) := RT m (RL (RF n))

def paid (value : T) (work : ℕ) : T := .pair value (.pair (num work) .nil)

theorem paid_rep {z : α} {b : ℕ} (r : Paid z b) (h : R z x) :
    RR R r (paid x r.work) := by
  have u : R r.value x := by rw [r.agrees]; exact h
  exact ⟨u,rfl,rfl,rfl,trivial⟩

def receipt (p q : T) := T.mk p (.mk q (.literal .nil))
theorem paid_eval (h : Within p ρ x i) (g : Within q ρ (num n) j) :
    Within (receipt p q) ρ (paid x n) (i+(j+1+1)+1) :=
  h.mk (g.mk .literal)

def plus (p q : T) : T := .app (.app addCode p) q

theorem plus_eval (h : Within p ρ (num n) i) (g : Within q ρ (num m) j) :
    Within (plus p q) ρ (num (n+m)) (i+j+15*n.size+64*m.size+24) := by
  obtain ⟨_,le,e⟩ := h
  obtain ⟨_,lt,f⟩ := g
  exact Within.mono (BitYArithmetic.add_counted e f) (by omega)

def times (p q : T) : T := .app (.app mulCode p) q

theorem times_eval (h : Within p ρ (num n) i) (g : Within q ρ (num m) j) :
    Within (times p q) ρ (num (n*m)) (i+j+n.size*(64*m.size+60)+22) := by
  obtain ⟨_,le,e⟩ := h
  obtain ⟨_,lt,f⟩ := g
  exact Within.mono (BitYArithmetic.mul_counted e f) (by omega)

theorem idx (d : ℕ) (v : T) {env : T}
    (h : ((fun t : T=>t.right.right)^[d] env).left=v) :
    Within (index d) env v (2*d+2) := exact_cost (frame_counted d v h)

def get (a k : T) : T := .fst (.app (.lam getBody) (.mk (.fst a) k))

theorem get_eval {v : Table n α} (h : RT n R v x) (a : Within p ρ x i)
    (k : Fin n) (b : Within q ρ (num k.val) j) :
    ∃ t,Within (get p q) ρ t (i+j+22*n.size+23) ∧ R (v.get k) t := by
  have ev := (Within.lam.app (a.fst.mk b) (exact_cost (get_counted x.left k.val (.pair getBody ρ)))).fst
  have le := Nat.size_le_size k.isLt.le
  exact ⟨_,ev.mono (by omega),h.1.get (by rw [v.exactSize]; exact k.isLt)⟩

def make (n body : T) : T :=
  .mk (.app (.app BitYTrie.arrayOfFnCode n) (.lam body)) (.literal .nil)

theorem make_eval {f : Fin n→α} {body : T} {c : ℕ}
    (hn : Within p ρ (num n) i)
    (h : ∀ k : Fin n, ∃ t,Within body (.pair (num k.val) (.pair body ρ)) t c ∧ R (f k) t) :
    ∃ x, Within (make p body) ρ x (i+n*c+n*(71*n.size+104)+37) ∧
      RT n R (BitSparseIndexed.tabulate f) x := by
  have callback : Tabulated R f (.pair body ρ) (fun _=>c) := by
    intro k
    obtain ⟨t,⟨d,le,e⟩,r⟩ := h k
    exact ⟨t,body,ρ,d,rfl,e,r,le⟩
  obtain ⟨_,le,e⟩ := hn
  obtain ⟨t,d,ev,r,b⟩ := BitYTrie.array_ofFn_counted callback e .lam
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at b
  exact ⟨_,((exact_cost ev).mk Within.literal).mono (by omega),r,rfl,trivial⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.make_eval
