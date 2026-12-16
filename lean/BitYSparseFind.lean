module

public import BitYSparseBinary

@[expose] public section

/-! Search for the first marked coefficient, stopping as soon as
the selected vector entry yields a one. -/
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

def firstOne (v : Packed w) (xs : List (Fin w)) :=
  BitSparsePaidValidation.find (fun j : Fin w=>charge (decide (v.get j=1)) 3) xs

def location : Option (Fin w)→T
  | none => .nil
  | some j => .pair (num j.val) .nil

theorem first_nil (v : Packed w) :
    (firstOne v []).value=none ∧ (firstOne v []).work=1 := by
  constructor
  · exact (firstOne v []).agrees
  · unfold firstOne
    rw [BitSparsePaidValidation.find]
    exact work_mpr _ (charge (none : Option (Fin w)) 1) rfl (by simp)

theorem first_miss (v : Packed w) (l : Fin w) (xs : List (Fin w)) (h : v.get l=0) :
    (firstOne v (l::xs)).value=(firstOne v xs).value ∧
    (firstOne v (l::xs)).work=3+(firstOne v xs).work+3 := by
  unfold firstOne
  rw [BitSparsePaidValidation.find]
  split
  · rename_i z; simp [charge,h] at z
  · exact ⟨rfl,rfl⟩

theorem first_hit (v : Packed w) (l : Fin w) (xs : List (Fin w)) (h : v.get l=1) :
    (firstOne v (l::xs)).value=some l ∧ (firstOne v (l::xs)).work=6 := by
  unfold firstOne
  rw [BitSparsePaidValidation.find]
  split
  · exact ⟨rfl,rfl⟩
  · rename_i z; simp [charge,h] at z

def findTail : T := receipt (.fst .arg) (plus (plus (lit 3) (fee .arg)) (lit 3))
def findBody : T := .branch (.snd .arg) (receipt (lit 0) (lit 1))
  (.branch (get (.fst .arg) (.fst (.snd .arg)))
    (.app (.lam findTail) (.app .self (.mk (.fst .arg) (.snd (.snd .arg)))))
    (receipt (.mk (.fst (.snd .arg)) (lit 0)) (lit 6)))
def findStep (w B : ℕ) := 22*w.size+2*tick B+72

variable {v : Packed w}

theorem find_body {xs : List (Fin w)} (hv : RPacked w v x) (hl : RL (RF w) xs y)
    (ok : (firstOne v xs).work≤B) (ρ : T) :
    Within findBody (push (.pair x y) findBody ρ)
      (paid (location (firstOne v xs).value) (firstOne v xs).work) ((xs.length+1)*findStep w B) := by
  induction xs generalizing y with
  | nil =>
    change y=.nil at hl
    subst y
    rw [(first_nil v).1,(first_nil v).2,List.length_nil,zero_add,one_mul]
    exact (Within.arg.right.no (paid_eval .literal .literal)).mono (by unfold findStep; omega)
  | cons l xs ih =>
    obtain ⟨a,y,rfl,ha,hy⟩ := hl
    change a=num l.val at ha
    subst a
    let env := push (.pair x (.pair (num l.val) y)) findBody ρ
    have ex : Within (.fst .arg) env x 3 := Within.arg.left
    obtain ⟨t,et,ht⟩ := get_eval hv ex l Within.arg.right.left
    conv => arg 4; rw [List.length_cons,Nat.succ_mul (xs.length+1) (findStep w B)]
    rcases bits_cases (v.get l) with no|yes
    · rw [no] at ht
      change t=.nil at ht
      subst t
      rw [(first_miss v l xs no).1,(first_miss v l xs no).2]
      rw [(first_miss v l xs no).2] at ok
      have recd := Within.app Within.self (ex.mk Within.arg.right.right) (ih hy (by omega))
      apply (Within.arg.right.yes (et.no (Within.lam.app recd (paid_eval Within.arg.left
        (plusB (plusB .literal Within.arg.right.left (show 3+(firstOne v xs).work≤B by omega))
          .literal ok))))).mono
      unfold findStep
      omega
    · rw [yes] at ht
      change t=num 1 at ht
      subst t
      rw [(first_hit v l xs yes).1,(first_hit v l xs yes).2]
      apply (Within.arg.right.yes (et.positive (by decide)
        (paid_eval (Within.arg.right.left.mk .literal) .literal))).mono
      unfold findStep
      omega

def findCode (w v : T) := walk findBody v (finList w)
def findCost (w : ℕ) := finCost w+(w+1)*findStep w (w*(3+3)+1)+3

theorem find_counted (hv : RPacked w v x) (ew : Within p ρ (num w) i) (ev : Within q ρ x j) :
    Within (findCode p q) ρ
      (paid (location (firstOne v (List.finRange w)).value) (firstOne v (List.finRange w)).work)
      (i+j+findCost w) := by
  obtain ⟨u,eu,hu⟩ := fin_list ew
  have le := (firstOne v (List.finRange w)).fits
  simp only [List.length_finRange] at le
  have test := find_body hv hu le ρ
  simp only [List.length_finRange] at test
  exact (Within.lam.app (ev.mk eu) test).mono (by unfold findCost; omega)

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.find_counted
