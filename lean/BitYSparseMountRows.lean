module

public import BitYSparseMountForward
public import BitMountTraffic

@[expose] public section

/-! Counted construction of the mounted sparse matrix. -/
namespace BitYSparseMount
open BitXCode BitYCost BitYSparseCode
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {α : Type} {m n i j w : ℕ} {x y ρ p q : T}

open LatePublicSparseErasure (keys supports)
open SparseOrderedColumns (ordered sorted_ordered mem_ordered)
variable (code : α→ℕ) {B : ℕ}
def gridBody : T :=
  .branch (.fst .arg) (.literal .nil)
    (.mk (.app (.lam forwardBody) (.mk (.fst (.fst .arg)) (.snd .arg)))
      (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))))

def gridCost (r B S w : ℕ) := S*(B*per B w+32)+r*40+6

theorem grid_run (xs : List α) (ok : xs.Pairwise (fun a b=>code a<code b))
    (len : xs.length≤B) (rs : List (List α)) (h : ∀ y∈rs.flatten,y∈xs ∧ (code y).size≤w) (ρ : T) :
    Within gridBody (push (.pair (vec (data code) rs) (data code xs)) gridBody ρ)
      (vec numList (rs.map (number code xs))) (gridCost rs.length B rs.flatten.length w) ∧
      (rs.map (number code xs)).flatten.length=rs.flatten.length := by
  induction rs with
  | nil =>
    constructor
    · exact (Within.no Within.arg.left Within.literal).mono (by simp [gridCost])
    · rfl
  | cons ys rs ih =>
    rw [List.flatten_cons] at h
    obtain ⟨next,len'⟩ := ih (fun b hb=>h b (List.mem_append_right _ hb))
    let t := data code ys
    let e := push (.pair (.pair t (vec (data code) rs)) (data code xs)) gridBody ρ
    have u : Within .arg e (.pair (.pair t (vec (data code) rs)) (data code xs)) 2 := .arg
    obtain ⟨one,le⟩ := forward_run code xs ok len ys (fun b hb=>h b (List.mem_append_left _ hb)) e
    have value := Within.app Within.lam (u.left.left.mk u.right) one
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,len',le,and_true]
    apply (u.left.yes (value.mk (Within.app .self (u.left.right.mk u.right) next))).mono
    unfold gridCost
    rw [Nat.add_mul,Nat.succ_mul]
    omega

theorem grid_eq (rs : List (List α)) (len : rs.length=m) :
    rs.map (number code (keys code rs))=List.ofFn (supports code rs m) := by
  subst m
  apply List.ext_getElem
  · simp
  intro i a b
  rw [List.getElem_map,List.getElem_ofFn]
  unfold number supports
  simp only [List.getElem?_toArray,getElem?_pos rs i (by simpa using a : i<rs.length),Option.getD_some]
  congr 1
  funext u
  unfold locate
  simp only [List.getElem_toArray,List.getElem_map,List.get_eq_getElem]

theorem forward (rs : List (List α)) (len : rs.length=m) (inj : Function.Injective code)
    (h : ∀ y∈rs.flatten,(code y).size≤w) (ρ : T) :
    let cols := keys code rs
    let ys := List.ofFn (supports code rs m)
    Within gridBody (push (.pair (vec (data code) rs) (data code cols)) gridBody ρ)
      (vec numList ys) (gridCost m rs.flatten.length rs.flatten.length w) ∧
      ys.flatten.length=rs.flatten.length := by
  obtain ⟨e,g⟩ := grid_run code (keys code rs) (sorted_ordered _ _)
    (BitMountTraffic.key_count code rs) rs
    (fun y hy=>⟨(mem_ordered code inj _ _).mpr hy,h y hy⟩) ρ
  rw [grid_eq code rs len,len] at e
  rw [grid_eq code rs len] at g
  exact ⟨e,g⟩

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.forward
