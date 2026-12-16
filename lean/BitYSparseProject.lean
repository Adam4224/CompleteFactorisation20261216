module

public import BitYSparseFind

@[expose] public section

/-! Project the coefficient selected by the marked vector entry and
encode the final keyed row list, preserving source order. -/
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
open BitYTrie (listOfFnCode generate_call Tabulated)
variable {v : Vector m w} {d : Fin w}

abbrev BinaryRows := RL (RP RN (RZ 2))

def projected (v : Vector m w) (d : Fin w) :=
  BitSparsePaidFold.tab (fun l=>charge ((v.get l).get d) 3)

theorem projected_work (v : Vector m w) (d : Fin w) :
    (projected v d).work=(∑ _l : Fin m,3)+4*m := by
  simp only [projected,BitSparsePaidFold.tab,charge,BitSparseIndexed.get_tabulate,←List.ofFn_id,
    List.map_ofFn,List.sum_ofFn,Function.comp_def]

def projectEntry : T :=
  receipt (get (get (.fst (.snd (index 1))) .arg) (.snd (.snd (index 1)))) (lit 3)
def projectBody : T := tab (.fst .arg) projectEntry
def projectCode (m v d : T) := walk projectBody m (.mk v d)
def projectCost (m w : ℕ) := m*(22*m.size+22*w.size+64)+tabCost m (m*3+4*m)+7

theorem project_counted (hv : RVector m w v x)
    (em : Within p ρ (num m) i) (ev : Within q ρ x j) (ed : Within r ρ (num d.val) k) :
    ∃ t,Within (projectCode p q r) ρ (paid t (projected v d).work) (i+j+k+projectCost m w) ∧
        RPacked m (projected v d).value t := by
  let args := T.pair (num m) (.pair x (num d.val))
  let env := push args projectBody ρ
  have size : Within (.fst .arg) env (num m) 3 := Within.arg.left
  let f := fun l=>(v.get l).get d
  have each (l : Fin m) : ∃ u,Within projectEntry (push (num l.val) projectEntry env)
      (paid u 3) (22*m.size+22*w.size+64) ∧ RZ 2 (f l) u := by
    let sub := push (num l.val) projectEntry env
    have a := idx 1 args (env:=sub) rfl
    obtain ⟨z,ez,hz⟩ := get_eval hv a.right.left l .arg
    obtain ⟨u,eu,hu⟩ := get_eval hz ez d a.right.right
    exact ⟨_,(paid_eval eu .literal).mono (by omega),hu⟩
  have ok : (∑ _l : Fin m,(3:ℕ))+4*m≤m*3+4*m := by simp
  obtain ⟨u,eu,hu⟩ := tab_eval size (work:=fun _=>3) (C:=fun _=>22*m.size+22*w.size+64)
    (R:=RZ 2) (f:=f) each ok
  rw [←projected_work v d] at eu
  conv at eu => arg 4; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [(projected v d).agrees]
  exact ⟨_,(Within.lam.app (em.mk (ev.mk ed)) eu).mono (by unfold projectCost; omega),hu⟩

def keyedEntry : T := .mk .arg (get (.snd (index 1)) .arg)
def keyedBody : T := .app (.app listOfFnCode (.fst .arg)) (.lam keyedEntry)
def keyedCost (m : ℕ) := m*(22*m.size+33)+m*(15*m.size+40)+32

theorem keyed_counted {a : Table m (ZMod 2)} (ha : RPacked m a x)
    (em : Within p ρ (num m) i) (ea : Within q ρ x j) :
    ∃ t,Within (walk keyedBody p q) ρ t (i+j+keyedCost m) ∧ BinaryRows (keyed a) t := by
  let env := push (.pair (num m) x) keyedBody ρ
  let f := fun l : Fin m=>(l.val,a.get l)
  have each : Tabulated (RP RN (RZ 2)) f (.pair keyedEntry env)
      (fun _=>22*m.size+33) := by
    intro l
    let sub := push (num l.val) keyedEntry env
    have cap := idx 1 (.pair (num m) x) (env:=sub) rfl
    obtain ⟨u,⟨c,le,ec⟩,hu⟩ := get_eval ha cap.right l .arg
    exact ⟨_,keyedEntry,env,2+c+1,rfl,.mk (.fst .env) ec,⟨_,_,rfl,rfl,hu⟩,
      by change 2+c+1≤22*m.size+33; omega⟩
  obtain ⟨u,c,ec,hu,le⟩ := generate_call each BitYTrie.generateCall
    (.pair (.lam BitYTrie.generateCall) env)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at le
  have list : Within keyedBody env u (1+3+1+1+1+c+1) :=
    (Within.lam.app Within.arg.left .lam).app .lam (exact_cost ec)
  refine ⟨_,(Within.lam.app (em.mk ea) list).mono (by unfold keyedCost; omega),?_⟩
  rw [keyed,SparseSequentialProducts.coordinates,←List.ofFn_id,List.map_ofFn]
  exact hu

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.keyed_counted
