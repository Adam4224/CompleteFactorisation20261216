module

public import BitGenusThetaBranch

@[expose] public section

/-! The mod-two trace of the action on the six Weierstrass points.
Their affine span has dimension four. Homogenizing uses a fifth
coordinate, with one relation on the six columns. Both one-dimensional
lines carry the identity over the field with two elements. -/
noncomputable section
namespace BitGenusBranchTrace
open Module LinearMap
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000

abbrev k := ZMod 2
abbrev V := Fin 4 → k
abbrev W := V × k

variable {B : Type} [Fintype B]

def perm (σ : Equiv.Perm B) : Module.End k (B → k) where
  toFun z b := z (σ.symm b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem perm_trace (σ : Equiv.Perm B) :
    trace k _ (perm σ) = (Nat.card {b // σ b = b} : k) := by
  rw [trace_eq_matrix_trace k (Pi.basisFun k B),Matrix.trace,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [Matrix.diag_apply,toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change ∑ b, ((Pi.single b (1:k) : B → k)) (σ.symm b) = _
  simp [Pi.single_apply,eq_comm]
  congr 2
  ext b
  simp only [Finset.mem_filter,Equiv.eq_symm_apply]
  tauto

def aug (T : Module.End k V) (d : V) : Module.End k W where
  toFun z := (T z.1 + z.2 • d,z.2)
  map_add' z w := by simp [add_smul,add_add_add_comm]
  map_smul' c z := by simp [smul_add,smul_smul]

theorem aug_trace (T : Module.End k V) (d : V) :
    trace k _ (aug T d) = trace k _ T + 1 := by
  let j : k →ₗ[k] W := (LinearMap.id : k →ₗ[k] k).smulRight (d,0)
  let q : W →ₗ[k] k := LinearMap.snd k V k
  have e : aug T d = T.prodMap LinearMap.id + j.comp q := by
    apply LinearMap.ext
    intro z
    change (T z.1 + z.2 • d,z.2) = (T z.1,z.2) + z.2 • (d,0)
    simp
  have z : q.comp j = 0 := by
    apply LinearMap.ext
    intro c
    change c * (0:k) = 0
    exact mul_zero _
  rw [e,map_add,trace_prodMap',trace_comp_comm',z,map_zero,add_zero,trace_id,finrank_self,Nat.cast_one]

def columns (w : B → V) : (B → k) →ₗ[k] W := (Pi.basisFun k B).constr k (fun b => (w b,1))

theorem columns_onto (w : B → V) (dif : ∀ v : V, ∃ i j, w i - w j = v) :
    LinearMap.range (columns w) = ⊤ := by
  apply top_unique
  rintro ⟨v,c⟩ _
  obtain ⟨b,_,_⟩ := dif 0
  obtain ⟨i,j,h⟩ := dif (v - c • w b)
  let e := Pi.basisFun k B
  refine ⟨e i - e j + c • e b,?_⟩
  simp only [map_add,map_sub,map_smul,columns,e,Basis.constr_basis]
  exact Prod.ext (by change w i - w j + c • w b = _; rw [h,sub_add_cancel])
    (by change (1:k)-1+c*1 = c; ring)

theorem columns_comm (w : B → V) (σ : Equiv.Perm B) (T : Module.End k V) (d : V)
    (aff : ∀ b, w (σ b) = T (w b) + d) :
    (columns w).comp (perm σ) = (aug T d).comp (columns w) := by
  apply (Pi.basisFun k B).ext
  intro b
  have h : perm σ (Pi.basisFun k B b) = Pi.basisFun k B (σ b) := by
    funext i
    rw [Pi.basisFun_apply,Pi.basisFun_apply]
    change (Pi.single b (1:k) : B → k) (σ.symm i) = _
    simp [Pi.single_apply,Equiv.symm_apply_eq]
  rw [comp_apply,h,comp_apply]
  simp only [columns,Basis.constr_basis]
  change (w (σ b),1) = (T (w b) + (1:k) • d,1)
  rw [aff,one_smul]

theorem kernel_id (size : Fintype.card B = 6) (M : (B → k) →ₗ[k] W)
    (full : M.range = ⊤) (P : Module.End k (B → k)) (inj : Function.Injective P)
    (S : Module.End k W) (comm : M.comp P = S.comp M) (z : B → k) (hz : M z = 0) :
    P z = z := by
  have dim := M.finrank_range_add_finrank_ker
  rw [full,finrank_top,finrank_prod,finrank_self,finrank_pi,finrank_pi,size,Fintype.card_fin] at dim
  have two : Nat.card M.ker = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := k),show finrank k M.ker = 1 by omega,pow_one]
    exact Nat.card_zmod 2
  have h : M (P z) = 0 := by rw [← comp_apply,comm,comp_apply,hz,map_zero]
  have he (x y : M.ker) (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
    obtain ⟨a,b,_,all⟩ := Nat.card_eq_two_iff.mp two
    have mem (u : M.ker) : u = a ∨ u = b := Set.eq_univ_iff_forall.mp all u
    have := mem 0
    have := mem x
    have := mem y
    grind
  by_cases e : z = 0
  · rw [e,map_zero]
  exact congrArg (fun u : M.ker => u.val) (he ⟨P z,h⟩ ⟨z,hz⟩
    (fun eq => e (inj ((congrArg Subtype.val eq).trans (map_zero P).symm)))
    (fun eq => e (congrArg Subtype.val eq)))

theorem parity (size : Fintype.card B = 6) (w : B → V)
    (dif : ∀ v : V, ∃ i j, w i - w j = v) (σ : Equiv.Perm B) (T : Module.End k V) (d : V)
    (aff : ∀ b, w (σ b) = T (w b) + d) :
    (Nat.card {b // σ b = b} : k) = trace k V T := by
  let M := columns w
  let P := perm σ
  let S := aug T d
  have comm : M.comp P = S.comp M := columns_comm w σ T d aff
  have full := columns_onto w dif
  have inj : Function.Injective P := by
    intro x y e
    funext b
    have h : x (σ.symm (σ b)) = y (σ.symm (σ b)) := congrFun e (σ b)
    simpa using h
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective M full
  let L := (P - LinearMap.id).comp g
  have right (z : W) : M (g z) = z := DFunLike.congr_fun hg z
  have a : L.comp M = P - LinearMap.id := by
    apply LinearMap.ext
    intro z
    have h := kernel_id size M full P inj S comm (g (M z) - z) (by rw [map_sub,right,sub_self])
    rw [map_sub] at h
    change P (g (M z)) - g (M z) = P z - z
    calc
      _ = P (g (M z)) - P z + P z - g (M z) := by abel
      _ = _ := by rw [h]; abel
  have b : M.comp L = S - LinearMap.id := by
    apply LinearMap.ext
    intro z
    change M (P (g z) - g z) = S z - z
    rw [map_sub,← comp_apply,comm,comp_apply,right]
  have h := trace_comp_comm' M L
  rw [a,b,map_sub,map_sub,trace_id,trace_id,finrank_prod,finrank_self,finrank_pi,finrank_pi,
    size,Fintype.card_fin] at h
  rw [← perm_trace]
  change trace k _ P = _
  unfold S at h
  rw [aug_trace] at h
  have two : (2:k) = 0 := by decide
  linear_combination h + two

end BitGenusBranchTrace
set_option linter.hashCommand false in
#print axioms BitGenusBranchTrace.parity
