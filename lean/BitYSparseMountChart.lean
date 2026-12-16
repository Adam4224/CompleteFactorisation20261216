module

public import BitYSparseMountOrient
public import BitYSparseMountRows
public import BitYSparseMountList

@[expose] public section

/-! Counted construction of the mounted sparse matrix. -/
namespace BitYSparseMount
open BitXCode BitYCost BitYSparseCode
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {α : Type} {m n i j w : ℕ} {x y ρ p q : T}

open LatePublicSparseErasure (keys supports)
open BitSparseLiveReserve (fromSupports)
open BitYSparseCore (RMount)
variable (code : α→ℕ)

def assemble : T :=
  let src := BitXCode.index 3
  let value := T.app (.lam gridBody) (.mk (.snd src) (index 1))
  .mk (.fst .arg) (.app (.lam orientBody)
    (.mk (.fst src) (.mk (.fst .arg) (.mk (.snd .arg) value))))

def sizeBody : T := .app (.lam assemble)
  (.mk (.app (.lam lengthBody) .arg) (.app (.lam lengthBody) (index 1)))
def indexBody : T := .app (.lam sizeBody) (.app (.lam sortBody) .arg)
def chartBody : T := .app (.lam indexBody) (.app (.lam flatBody) (.snd .arg))

def chartCost (m n S w : ℕ) :=
  S*22+m*24+sortCost S w+2*(S*(tick S+15))+gridCost m S S w+orientCost m n S+152

theorem chart (rs : List (List α)) (len : rs.length=m) (inj : Function.Injective code)
    (h : ∀ y∈rs.flatten,(code y).size≤w) (ρ : T) :
    let c := (keys code rs).length
    let S := rs.flatten.length
    ∃ v, Within chartBody (push (.pair (num m) (vec (data code) rs)) chartBody ρ)
        (.pair (num c) v) (chartCost m c S w) ∧
      RMount m c (fromSupports (supports code rs m)) v := by
  let S := rs.flatten.length
  let cs := keys code rs
  let arg := T.pair (num m) (vec (data code) rs)
  let e := push arg chartBody ρ
  let e1 := push (data code rs.flatten) indexBody e
  let e2 := push (data code cs) sizeBody e1
  let e3 := push (.pair (num cs.length) (num S)) assemble e2
  have orig : Within .arg e arg 2 := .arg
  have flat := flat_run (num ∘ code) rs e
  rw [len] at flat
  have start := Within.app Within.lam orig.right flat
  have ordered := order_run code inj rs.flatten h e1
  have sorted := Within.app Within.lam Within.arg ordered
  have left := length_run (num ∘ code) cs (BitMountTraffic.key_count code rs) e2
  have right := length_run (num ∘ code) rs.flatten le_rfl e2
  have both := (Within.app Within.lam Within.arg left).mk
    (Within.app Within.lam (idx 1 (data code rs.flatten) (env:=e2) rfl) right)
  obtain ⟨g,l⟩ := forward code rs len inj h e3
  have src := idx 3 arg (env:=e3) rfl
  have u : Within .arg e3 (.pair (num cs.length) (num S)) 2 := .arg
  have vals := Within.app Within.lam (src.right.mk (idx 1 (data code cs) (env:=e3) rfl)) g
  obtain ⟨v,read,repr⟩ := orient_run _ l e3
  have ass := u.left.mk (Within.app .lam (src.left.mk (u.left.mk (u.right.mk vals))) read)
  have save := Within.app Within.lam both ass
  have sub := Within.app Within.lam sorted save
  exact ⟨v,(Within.app Within.lam start sub).mono
    (by unfold chartCost; omega),repr⟩

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.chart
