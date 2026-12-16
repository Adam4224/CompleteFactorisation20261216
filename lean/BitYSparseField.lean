module

public import BitYSparseAll

@[expose] public section

/-! Early-exit zero tests on the field vector and binary projection. -/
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

def fieldEntry : T :=
  zeroCode (.snd (.fst (index 1))) (get (.snd (index 1)) .arg)
def fieldBody : T := allCode (.fst (.fst .arg)) fieldEntry
def fieldCode (c w v : T) := walk fieldBody (.mk c w) v
def fieldCost (c w : ℕ) :=
  allCost c (c*(8*(w+1)+3)+1) (22*c.size+zeroCost w+36)+8

theorem field_counted {v : Vector c w} (hv : RVector c w v x)
    (ec : Within p ρ (num c) i) (ew : Within q ρ (num w) j) (ev : Within r ρ x k) :
    Within (fieldCode p q r) ρ (paid (.bit (fieldZero v).value) (fieldZero v).work)
      (i+j+k+fieldCost c w) := by
  let args := T.pair (.pair (num c) (num w)) x
  let env := push args fieldBody ρ
  let g := fun d : Fin c=>zero (v.get d)
  have each (d : Fin c) : Within fieldEntry (push (num d.val) fieldEntry env)
      (paid (.bit (g d).value) (g d).work) (22*c.size+zeroCost w+36) := by
    let sub := push (num d.val) fieldEntry env
    have a := idx 1 args (env:=sub) rfl
    obtain ⟨t,et,ht⟩ := get_eval hv a.right d .arg
    exact (zero_counted ht a.left.right et).mono (by omega)
  have numc : Within (.fst (.fst .arg)) env (num c) 4 := Within.arg.left.left
  have h := all_counted (g:=g) each (fieldZero v).fits numc
  conv at h => arg 3; arg 1; rw [←(BitSparsePaidValidation.all g (List.finRange c)).agrees]
  exact (Within.lam.app ((ec.mk ew).mk ev) h).mono (by unfold fieldCost; omega)

def binEntry : T :=
  receipt (.branch (get (.snd (index 1)) .arg) (flag true) (flag false)) (lit 2)
def binBody : T := allCode (.fst .arg) binEntry
def binTestCost (c : ℕ) := allCost c (c*(2+3)+1) (22*c.size+37)+6

theorem bit_test {b : ZMod 2} (h : RZ 2 b x) (e : Within p ρ x i) :
    Within (.branch p (flag true) (flag false)) ρ (.bit (decide (b=0))) (i+2) := by
  rcases bits_cases b with rfl|rfl
  · change x=.nil at h
    subst x
    exact e.no .literal
  · change x=num 1 at h
    subst x
    exact e.positive (by decide) .literal

theorem bin_test {v : Table c (ZMod 2)} (hv : RPacked c v x)
    (ec : Within p ρ (num c) i) (ev : Within r ρ x k) :
    Within (walk binBody p r) ρ (paid (.bit (binZero v).value) (binZero v).work)
      (i+k+binTestCost c) := by
  let args := T.pair (num c) x
  let env := push args binBody ρ
  let g := fun d : Fin c=>charge (decide (v.get d=0)) 2
  have each (d : Fin c) : Within binEntry (push (num d.val) binEntry env)
      (paid (.bit (g d).value) (g d).work) (22*c.size+37) := by
    let sub := push (num d.val) binEntry env
    have a := idx 1 args (env:=sub) rfl
    obtain ⟨t,et,ht⟩ := get_eval hv a.right d .arg
    exact (paid_eval (bit_test ht et) .literal).mono (by omega)
  have numc : Within (.fst .arg) env (num c) 3 := Within.arg.left
  have h := all_counted (g:=g) each (binZero v).fits numc
  conv at h => arg 3; arg 1; rw [←(BitSparsePaidValidation.all g (List.finRange c)).agrees]
  exact (Within.lam.app (ec.mk ev) h).mono (by unfold binTestCost; omega)

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.bin_test
