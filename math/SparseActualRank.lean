module

public import SparseDiagonalSplit
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! Astra 6.2. Obtain the full-rank factorization by choosing
independent columns and then independent actual rows. Neither basis
is computed by the sparse iteration. This works in characteristic two. -/
noncomputable section
namespace SparseActualRank
open Finset Submodule
open scoped Classical BigOperators Matrix

variable {F : Type*} [Field F]
variable {R C J : Type*} [Fintype R] [Fintype C] [Fintype J]
  [DecidableEq R] [DecidableEq C] [DecidableEq J]

private theorem sum_single (x : J → F) : (∑ j : J,x j • (Pi.single j (1:F) : J → F))=x := by
  ext i
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]

theorem row_span (B : Matrix R J F) (inj : Function.Injective B.mulVec) :
    span F (Set.range B)=⊤ := by
  by_contra ne
  obtain ⟨l,nz,ann⟩ := (span F (Set.range B)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
  let y : J → F := fun j=> l (Pi.single j 1)
  have dot (x : J → F) : l x = ∑ j : J,x j*y j := by
    conv_lhs => rw [←sum_single x]
    simp only [map_sum,map_smul,smul_eq_mul,y]
  have k : B.mulVec y=0 := by
    ext i
    exact (dot (B i)).symm.trans (LinearMap.mem_ker.mp (ann (subset_span ⟨i,rfl⟩)))
  have zero : y=0 := inj (k.trans (Matrix.mulVec_zero _).symm)
  apply nz
  ext x
  simp [dot,zero]

private theorem picks {D V : Type*} (f : D → V) {s : Set V} (hs : s ⊆ Set.range f) :
    ∃ p : s ↪ D,∀ j : s,f (p j) = j.val := by
  have h (j : s) : ∃ i : D, f i=j.val := hs j.property
  choose p spec using h
  exact ⟨⟨p,fun i j eq=>Subtype.ext ((spec i).symm.trans ((congrArg f eq).trans (spec j)))⟩,spec⟩

theorem row_minor (B : Matrix R J F) (inj : Function.Injective B.mulVec) :
    ∃ r : J ↪ R,(B.submatrix r id).det≠0 := by
  obtain ⟨s,hs,sp,li⟩ := exists_linearIndependent F (Set.range B)
  letI : Fintype s := ((Set.finite_range B).subset hs).fintype
  have range : Set.range ((↑) : s → J → F) = s := by ext; simp
  let b := Module.Basis.mk li (by rw [range,sp,row_span B inj])
  have cardinal : Fintype.card s = Fintype.card J :=
    (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_fintype_fun_eq_card F)
  let e : J ≃ s := Fintype.equivOfCardEq cardinal.symm
  obtain ⟨pick,spec⟩ := picks B hs
  let r : J ↪ R := e.toEmbedding.trans pick
  have rows : LinearIndependent F (fun j => (B.submatrix r id) j) := by
    have reidx := li.comp e e.injective
    convert reidx using 1
    funext j
    exact spec (e j)
  exact ⟨r,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp rows))⟩

theorem factor (A : Matrix R C F) :
    ∃ (k : ℕ) (B : Matrix R (Fin k) F) (C₀ : Matrix (Fin k) C F)
      (r : Fin k ↪ R) (c : Fin k ↪ C),
      A=B*C₀ ∧ (B.submatrix r id).det≠0 ∧ (C₀.transpose.submatrix c id).det≠0 := by
  obtain ⟨s,hs,sp,li⟩ := exists_linearIndependent F (Set.range A.transpose)
  letI : Fintype s := ((Set.finite_range A.transpose).subset hs).fintype
  let k := Fintype.card s
  let e : Fin k ≃ s := (Fintype.equivFin s).symm
  have range : Set.range ((↑) : s → R → F) = s := by ext; simp
  let b := Module.Basis.span li
  have basisValue (j : s) : (b j : R → F) = j.val :=
    congrArg (fun z : span F (Set.range ((↑) : s → R → F)) => z.val)
      (Module.Basis.span_apply li j)
  let tgt (c : C) : span F (Set.range ((↑) : s → R → F)) :=
    ⟨A.transpose c,by rw [range,sp]; exact subset_span ⟨c,rfl⟩⟩
  let B : Matrix R (Fin k) F := fun i j=>(e j).val i
  let C₀ : Matrix (Fin k) C F := fun j c=>b.repr (tgt c) (e j)
  have indep : LinearIndependent F (fun j : Fin k=>B.transpose j) := li.comp e e.injective
  have inj : Function.Injective B.mulVec := by
    intro x y eq
    have h : ∑ j : Fin k,(x j-y j) • B.transpose j=0 := by
      ext i
      have zz := congrFun eq i
      simp only [Matrix.mulVec,dotProduct] at zz
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.transpose_apply,sub_mul,
        Finset.sum_sub_distrib,Pi.zero_apply]
      rw [sub_eq_zero]
      simpa only [mul_comm] using zz
    have coord := (Fintype.linearIndependent_iff.mp indep) _ h
    exact funext (fun j=>sub_eq_zero.mp (coord j))
  obtain ⟨rowPick,rows⟩ := row_minor B inj
  obtain ⟨colPick,spec⟩ := picks A.transpose hs
  let cols : Fin k ↪ C := e.toEmbedding.trans colPick
  have extracted : C₀.transpose.submatrix cols id = 1 := by
    ext i j
    have value : tgt (colPick (e i)) = b (e i) :=
      Subtype.ext ((spec (e i)).trans (basisValue (e i)).symm)
    change b.repr (tgt (colPick (e i))) (e j) = (1 : Matrix (Fin k) (Fin k) F) i j
    rw [value,Module.Basis.repr_self]
    by_cases equal : i=j
    · subst j
      simp
    · simp [Matrix.one_apply,equal,Finsupp.single_apply,show e i≠e j from fun h=>equal (e.injective h)]
  refine ⟨k,B,C₀,rowPick,cols,?_,rows,by rw [extracted,Matrix.det_one]; exact one_ne_zero⟩
  ext i c
  have image := congrArg (fun w : span F (Set.range ((↑) : s → R → F))=>w.val i) (b.sum_repr (tgt c))
  have entry (j : s) : (b j : R → F) i=j.val i := congrFun (basisValue j) i
  have targetEntry : (tgt c : R → F) i = A i c := rfl
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    entry,targetEntry] at image
  change A i c = ∑ j : Fin k,(e j).val i*(b.repr (tgt c)) (e j)
  calc
    A i c = ∑ j : s,j.val i*(b.repr (tgt c)) j := by simpa only [mul_comm] using image.symm
    _ = _ := (Fintype.sum_equiv e (fun j=>(e j).val i*(b.repr (tgt c)) (e j))
      (fun j=>j.val i*(b.repr (tgt c)) j) (fun _=>rfl)).symm

end SparseActualRank
#print axioms SparseActualRank.factor
