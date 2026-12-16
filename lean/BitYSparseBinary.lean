module

public import BitYSparseField

@[expose] public section

/-! Binary sparse validation follows the incidence lists exactly. Each
output is materialized for later indexed tests. -/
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
variable {v : Table m (ZMod 2)} {bw : Table c (List (Fin m))}

theorem binary_empty (v : Table m (ZMod 2)) : (binRow v []).work=1 := by
  rw [binRow]
  exact work_mpr _ (charge (0 : ZMod 2) 1) rfl (by simp)

theorem binary_next (v : Table m (ZMod 2)) (i : Fin m) (xs : List (Fin m)) :
    (binRow v (i::xs)).work=(binRow v xs).work+6 := rfl

def binaryOut : T :=
  receipt (xorCode (get (.fst (index 1)) (.fst (.snd (index 1)))) (.fst .arg))
    (plus (fee .arg) (lit 6))
def binaryBody : T :=
  .branch (.snd .arg) (receipt (lit 0) (lit 1))
    (.app (.lam binaryOut) (.app .self (.mk (.fst .arg) (.snd (.snd .arg)))))
def binaryStep (m B : ℕ) := 22*m.size+tick B+96

theorem binary_row {xs : List (Fin m)} (hv : RPacked m v x) (hx : RL (RF m) xs y)
    (ok : (binRow v xs).work≤B) (ρ : T) :
    ∃ t, Within binaryBody (push (.pair x y) binaryBody ρ)
      (paid t (binRow v xs).work) ((xs.length+1)*binaryStep m B) ∧
      RZ 2 (BitSparseIndexed.row v xs).1 t := by
  induction xs generalizing y with
  | nil =>
    change y=.nil at hx
    subst y
    rw [binary_empty,List.length_nil,zero_add,one_mul]
    exact ⟨.nil,(Within.arg.right.no (paid_eval .literal .literal)).mono
      (by unfold binaryStep; omega),rfl⟩
  | cons l xs ih =>
    obtain ⟨u,y,rfl,hu,hy⟩ := hx
    change u=num l.val at hu
    subst u
    rw [binary_next] at ok ⊢
    obtain ⟨r,er,hr⟩ := ih hy (by omega)
    let args := T.pair x (.pair (num l.val) y)
    let env := push args binaryBody ρ
    let out := push (paid r (binRow v xs).work) binaryOut env
    have pair := idx 1 args (env:=out) rfl
    obtain ⟨v,ev,hv⟩ := get_eval hv pair.left l pair.right.left
    have val := xor_eval hv hr ev Within.arg.left
    have ret := paid_eval val (plusB Within.arg.right.left .literal ok)
    have recd := (Within.self (x:=args)).app (Within.arg.left.mk Within.arg.right.right) er
    refine ⟨_,(Within.arg.right.yes (Within.lam.app recd ret)).mono ?_,rfl⟩
    rw [List.length_cons,Nat.succ_mul (xs.length+1) (binaryStep m B)]
    unfold binaryStep
    omega

def binaryEntry : T :=
  walk binaryBody (.snd (index 1)) (get (.snd (.fst (index 1))) .arg)
def binaryTable : T := tab (.fst (.fst .arg)) binaryEntry
def binaryCode (c bw v : T) := walk binaryTable (.mk c bw) v
def binaryCost (c m S : ℕ) :=
  let B := S*6+c+4*c
  (S+c)*binaryStep m B+c*(22*c.size+40)+tabCost c B+8

theorem binary_work (bw : Table c (List (Fin m))) (v : Table m (ZMod 2)) :
    (binMatrix bw v).work=(∑ i:Fin c,(binRow v (bw.get i)).work)+4*c := by
  simp only [binMatrix,BitSparsePaidFold.widen,BitSparsePaidFold.castValue,BitSparsePaidFold.tab,
    BitSparseIndexed.get_tabulate,←List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_def,id_eq]

theorem binary_eval (hb : RSupport c m bw x) (hv : RPacked m v y)
    (ec : Within p ρ (num c) i) (eb : Within q ρ x j) (ev : Within r ρ y k) :
    ∃ t, Within (binaryCode p q r) ρ (paid t (binMatrix bw v).work)
      (i+j+k+binaryCost c m (edges bw.get).length) ∧
      RPacked c (binMatrix bw v).value t := by
  let B := (edges bw.get).length*6+c+4*c
  let args := T.pair (.pair (num c) x) y
  let env := push args binaryTable ρ
  let work := fun d=>(binRow v (bw.get d)).work
  let C := fun d=>((bw.get d).length+1)*binaryStep m B+(22*c.size+40)
  have ok : (∑ d,work d)+4*c≤B := (binary_work bw v).symm.le.trans (binMatrix bw v).fits
  let fn := fun d=>(BitSparseIndexed.row v (bw.get d)).1
  have each (d : Fin c) : ∃ t,Within binaryEntry (push (num d.val) binaryEntry env)
      (paid t (work d)) (C d) ∧ RZ 2 (fn d) t := by
    have le : work d≤B :=
      (Finset.single_le_sum (f:=work) (fun _ _=>Nat.zero_le _) (Finset.mem_univ d)).trans
        ((Nat.le_add_right _ _).trans ok)
    let sub := push (num d.val) binaryEntry env
    have cap := idx 1 args (env:=sub) rfl
    obtain ⟨u,eu,hu⟩ := get_eval hb cap.left.right d .arg
    obtain ⟨t,et,ht⟩ := binary_row hv hu le sub
    exact ⟨_,(Within.lam.app (cap.right.mk eu) et).mono (by unfold C; omega),ht⟩
  have sum : (∑ d,C d)=((edges bw.get).length+c)*binaryStep m B+c*(22*c.size+40) := by
    have h : (edges bw.get).length=∑ i,(bw.get i).length := by
      rw [SparseSequentialProducts.edges_length,←List.ofFn_id,List.map_ofFn,List.sum_ofFn]
      rfl
    simp only [C,h,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    ring
  have size : Within (.fst (.fst .arg)) env (num c) 4 := Within.arg.left.left
  obtain ⟨t,et,ht⟩ := tab_eval size each ok
  rw [sum,show (∑ d,work d)+4*c=(binMatrix bw v).work from (binary_work bw v).symm] at et
  refine ⟨_,(Within.lam.app ((ec.mk eb).mk ev) et).mono ?_,?_⟩
  · dsimp only [binaryCost,B]
    omega
  · rw [(binMatrix bw v).agrees]
    simpa only [BitSparseIndexed.multiply,BitSparseIndexed.get_tabulate,fn] using ht

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.binary_eval
