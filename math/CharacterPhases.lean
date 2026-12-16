module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Orthogonality of all complex Dirichlet characters at the
actual divided modulus in the smooth progression count. -/
noncomputable section
namespace CharacterPhases
open Finset Complex
open scoped BigOperators Classical DirectSum

abbrev Character (m : ℕ) := DirichletCharacter ℂ m

instance characterFintype (m : ℕ) [NeZero m] : Fintype (Character m) := by
  let M : ℕ+ := ⟨Fintype.card (ZMod m)ˣ,Fintype.card_pos⟩
  let code (χ : Character m) (u : (ZMod m)ˣ) : rootsOfUnity M ℂ :=
    ⟨χ.toUnitHom u,(_root_.mem_rootsOfUnity M _).mpr (by
      change (χ.toUnitHom u)^(Fintype.card (ZMod m)ˣ)=1
      rw [←map_pow,pow_card_eq_one,map_one])⟩
  letI : Fintype (rootsOfUnity M ℂ) := Fintype.ofFinite _
  apply Fintype.ofInjective code
  intro χ ψ e
  apply MulChar.ext;intro u
  exact congrArg (fun x : rootsOfUnity M ℂ => ((x.val:ℂˣ):ℂ)) (congrFun e u)

/-- A nonidentity unit has a nonzero coordinate in the finite abelian
group decomposition. A primitive character of that coordinate separates it. -/
theorem separates (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) (uz : u≠1) :
    ∃χ : Character m,χ (u:ZMod m)≠1 := by
  let G := (ZMod m)ˣ
  obtain ⟨ι,fi,n,hn,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (Additive G)
  letI : Fintype ι := fi
  have nz : e (Additive.ofMul u)≠0 := fun h =>
    uz (show u=1 from e.injective (h.trans e.map_zero.symm))
  obtain ⟨i,hi⟩ : ∃i,(e (Additive.ofMul u)) i≠0 := by
    by_contra! none
    apply nz;apply DFinsupp.ext;intro i;exact none i
  let N : ℕ+ := ⟨n i,(Nat.zero_lt_one.trans (hn i))⟩
  let ζ := Complex.exp (2*(Real.pi:ℂ)*I/(n i:ℂ))
  have primitive : IsPrimitiveRoot ζ (N:ℕ) := Complex.isPrimitiveRoot_exp _ N.pos.ne'
  let ψ := AddChar.zmodChar N primitive.pow_eq_one
  have sep : ∀a,ψ a=1 ↔ a=0 := (AddChar.zmodChar_primitive_of_primitive_root N primitive).zmod_char_eq_one_iff N
  let coordinate (v : G) : ZMod N := (e (Additive.ofMul v)) i
  let f : G→*ℂ := {
    toFun := fun v => ψ (coordinate v)
    map_one' := by
      have h : coordinate 1 = 0 := by
        change (e 0) i = 0
        rw [map_zero, DFinsupp.zero_apply]
      change ψ (coordinate 1) = 1
      rw [h, ψ.map_zero_eq_one]
    map_mul' := by
      intro x y
      have h : coordinate (x*y) = coordinate x + coordinate y := by
        change (e (Additive.ofMul x + Additive.ofMul y)) i =
          (e (Additive.ofMul x)) i + (e (Additive.ofMul y)) i
        rw [map_add, DFinsupp.add_apply]
      change ψ (coordinate (x*y)) = ψ (coordinate x) * ψ (coordinate y)
      rw [h, ψ.map_add_eq_mul] }
  refine ⟨MulChar.ofUnitHom f.toHomUnits,?_⟩
  rw [MulChar.ofUnitHom_coe]
  change ψ (coordinate u)≠1
  exact fun h => hi ((sep _).mp h)

theorem orthogonal (m : ℕ) [NeZero m] (x : ZMod m) :
    (∑χ : Character m,χ x)=if x=1 then (Fintype.card (Character m):ℂ) else 0 := by
  by_cases e : x=1
  · simp [e]
  rw [if_neg e]
  by_cases h : IsUnit x
  · obtain ⟨χ,ne⟩ := separates m h.unit (fun eq => e (h.unit_spec.symm.trans (congrArg Units.val eq)))
    have notOne : χ x≠1 := h.unit_spec ▸ ne
    apply eq_zero_of_mul_eq_self_left notOne
    simp only [mul_sum,←MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ (fun _ => rfl)
  · exact sum_eq_zero (fun χ _ => χ.map_nonunit h)

theorem numberCharacters (m : ℕ) [NeZero m] :
    Fintype.card (Character m)=m.totient := by
  have a : (∑x : ZMod m,∑χ : Character m,χ x)=(Fintype.card (Character m):ℂ) := by
    simp only [orthogonal];simp
  have b (χ : Character m) : (∑x : ZMod m,χ x)=
      if χ=1 then (Fintype.card (ZMod m)ˣ:ℂ) else 0 := by
    by_cases eq : χ=1
    · rw [if_pos eq,eq,MulChar.sum_one_eq_card_units]
    · rw [if_neg eq]
      exact MulChar.sum_eq_zero_of_ne_one eq
  rw [sum_comm] at a
  simp only [b] at a
  simp only [sum_ite_eq',mem_univ,if_true] at a
  rw [ZMod.card_units_eq_totient] at a
  exact_mod_cast a.symm

theorem orthogonalAt (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) (x : ZMod m) :
    (∑χ : Character m,χ (↑a⁻¹*x))=if x=↑a then (m.totient:ℂ) else 0 := by
  have eq : ↑a⁻¹*x=1 ↔ x=↑a := by
    constructor
    · intro e
      calc
        x = (a:ZMod m)*(↑a⁻¹*x) := by rw [←mul_assoc,Units.mul_inv,one_mul]
        _ = ↑a := by rw [e,mul_one]
    · rintro rfl;exact Units.inv_mul _
  rw [orthogonal,numberCharacters,if_congr eq rfl rfl]

theorem progression {α : Type*} (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) (S : Finset α)
    (x : α→ZMod m) (v : α→ℂ) {E : ℝ} (ez : 0≤E)
    (charSum : ∀χ : Character m,χ≠1 → ‖∑i∈S,v i*χ (x i)‖≤E) :
    ‖(∑i∈S.filter (fun i => x i=↑a),v i)-
       (∑i∈S.filter (fun i => IsUnit (x i)),v i)/(m.totient:ℂ)‖≤E := by
  let T (χ : Character m) := χ (↑a⁻¹:ZMod m)*(∑i∈S,v i*χ (x i))
  let φ : ℂ := m.totient
  let A := ∑i∈S.filter (fun i => x i=↑a),v i
  let U := ∑i∈S.filter (fun i => IsUnit (x i)),v i
  have mass : (∑χ : Character m,T χ)=φ*A := by
    dsimp only [T];simp only [mul_sum]
    rw [sum_comm]
    have sw (i) (χ : Character m) : χ (↑a⁻¹:ZMod m)*(v i*χ (x i))=v i*χ (↑a⁻¹*x i) := by
      rw [map_mul];ring
    simp only [sw,←mul_sum,orthogonalAt]
    rw [show φ*A=∑i∈S.filter (fun i => x i=↑a),φ*v i by dsimp only [A];rw [mul_sum],sum_filter]
    apply sum_congr rfl;intro i _;by_cases e : x i=↑a <;> simp [e,φ,mul_comm]
  have principal : T 1=U := by
    dsimp only [T,U];rw [MulChar.one_apply_coe,one_mul,sum_filter]
    apply sum_congr rfl;intro i _
    by_cases e : IsUnit (x i)
    · rw [if_pos e,←e.unit_spec,MulChar.one_apply_coe,mul_one]
    · rw [if_neg e,MulChar.map_nonunit _ e,mul_zero]
  let rest := (univ : Finset (Character m)).erase 1
  have rest_sum : (∑χ∈rest,T χ)=φ*A-U := by
    rw [←mass,←principal];exact sum_erase_eq_sub (f := T) (mem_univ _)
  have per (χ) (hχ : χ∈rest) : ‖T χ‖≤E := by
    dsimp only [T];rw [norm_mul,DirichletCharacter.unit_norm_eq_one,one_mul]
    exact charSum χ (mem_erase.mp hχ).1
  have restBound := (norm_sum_le rest T).trans (sum_le_sum per)
  rw [rest_sum,sum_const,nsmul_eq_mul] at restBound
  have cnt : (rest.card:ℝ)≤(m.totient:ℝ) := by
    exact_mod_cast (card_le_card (erase_subset 1 (univ : Finset (Character m)))).trans_eq
      (card_univ.trans (numberCharacters m))
  have tp : 0<(m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have nonzero : φ≠0 := by dsimp only [φ];exact_mod_cast tp.ne'
  have eq : A-U/φ=(φ*A-U)/φ := by field_simp [nonzero] <;> ring
  change ‖A-U/φ‖≤E
  rw [eq,norm_div,show ‖φ‖=(m.totient:ℝ) from by simp [φ],div_le_iff₀ tp]
  exact (restBound.trans (mul_le_mul_of_nonneg_right cnt ez)).trans_eq (mul_comm _ _)

end CharacterPhases
#print axioms CharacterPhases.separates
#print axioms CharacterPhases.numberCharacters
#print axioms CharacterPhases.progression
