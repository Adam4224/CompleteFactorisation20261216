module

public import BitYSparseFinish

@[expose] public section

/-! Account for the two stopping points before binary projection and
for the branch that continues to final validation. -/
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

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparsePaidCheck (check Budget)
variable {v : Vector m w} {d : Fin w} {bw : Table c (List (Fin m))} {a : Fin m}

def seekOut : T := .branch (.fst .arg)
  (receipt (lit 0) (plus (plus (.snd (index 1)) (fee .arg)) (lit 8)))
  (.app (.lam finishBody) (.mk (.fst (index 1)) (.mk (.fst (.fst .arg))
    (plus (.snd (index 1)) (fee .arg)))))
def seekBody : T := .app (.lam seekOut)
  (findCode (argW (.fst .arg)) (get (argV (.fst .arg)) (argA (.fst .arg))))
def seekCost (m c S w B : ℕ) :=
  findCost w+22*m.size+finishCost m c S w B+2*tick B+96

theorem seek_counted {n : ℕ} (h : Registered bw a v x)
    (ok : (seekCheck bw a v n).2≤B) (ρ : T) :
    n≤B ∧ Checked seekBody (push (.pair x (num n)) seekBody ρ)
      (seekCheck bw a v n) (seekCost m c (edges bw.get).length w B) := by
  let hit := firstOne (v.get a) (List.finRange w)
  let args := T.pair x (num n)
  let env := push args seekBody ρ
  have cap : Within (.fst .arg) env x 3 := Within.arg.left
  obtain ⟨t,et,ht⟩ := get_eval h.hv cap.snd.snd a (h.ea cap)
  have run := find_counted ht (h.ew cap) et
  unfold seekCheck at ok ⊢
  simp only at ok ⊢
  cases eq : (firstOne (v.get a) (List.finRange w)).value with
  | none =>
    rw [eq] at run ok
    change n+hit.work+8≤B at ok
    let out := push (paid .nil hit.work) seekOut env
    have total := plusB (idx 1 args (env:=out) rfl).right Within.arg.right.left
      (show n+hit.work≤B by omega)
    exact ⟨by omega,.nil,(Within.lam.app run (Within.arg.left.no
      (paid_eval .literal (plusB total .literal ok)))).mono (by unfold seekCost; omega),rfl⟩
  | some d =>
    rw [eq] at run ok
    change (finishCheck bw a v d (n+hit.work)).2≤B at ok
    have sub : n+hit.work≤B := by
      unfold finishCheck at ok
      simp only at ok
      omega
    let out := push (paid (.pair (num d.val) .nil) hit.work) seekOut env
    have prev := idx 1 args (env:=out) rfl
    have total := plusB prev.right Within.arg.right.left sub
    obtain ⟨u,eu,hu⟩ := finish_counted h ok out
    have more := Within.lam.app (prev.left.mk (Within.arg.left.left.mk total)) eu
    exact ⟨by omega,_,(Within.lam.app run (Within.arg.left.yes more)).mono
      (by unfold seekCost; omega),hu⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.seek_counted
