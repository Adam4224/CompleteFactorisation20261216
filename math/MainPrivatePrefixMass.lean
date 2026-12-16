module

public import MainPrivatePrefixCount
public import MainPrivateStoppedClassLaw
public import KalaiOuterAcceptance

@[expose] public section

/-! Astra 6.2. Transfer the true prefix count to each individual
genus of the actual completed physical sampler. -/
noncomputable section
namespace MainPrivatePrefixMass
open Finset Filter Real
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiDyadicProposal
open MainPrivateStoppedClassLaw MainPrivateSharedDraw MainPrivatePrefixCount
open scoped Classical BigOperators Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

private theorem fibres {G : Type*} [CommGroup G] [Fintype G] (S : Finset G) (I : G) :
    (MainPrivateSharedClass.hits S I).card ≤ S.card*(MainPrivateSharedClass.torsion G).card := by
  let Hit := MainPrivateSharedClass.hits S I
  let name (x : Hit) : S := ⟨I*x.val^2,(mem_filter.mp x.2).2⟩
  let C := (univ : Finset Hit).image name
  have exists_rep (c : C) : ∃ t : Hit,name t=c.val := by
    obtain ⟨x,_,e⟩ := mem_image.mp c.2
    exact ⟨x,e⟩
  let rep (c : C) : Hit := (exists_rep c).choose
  let code (x : Hit) : C := ⟨name x,mem_image_of_mem _ (mem_univ _)⟩
  have eq (x : Hit) : I*(rep (code x)).val^2 = I*x.val^2 :=
    congrArg Subtype.val (exists_rep (code x)).choose_spec
  let element (x : Hit) : MainPrivateSharedClass.torsion G := ⟨x.val/(rep (code x)).val,by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [div_pow,div_eq_one]
    exact (mul_left_cancel (eq x)).symm⟩
  let send (x : Hit) : C×MainPrivateSharedClass.torsion G := (code x,element x)
  have inj : Function.Injective send := by
    intro p q h
    have e := congrArg Prod.fst h
    have f := congrArg (fun w : C×MainPrivateSharedClass.torsion G => w.2.val) h
    change code p=code q at e
    change p.val/(rep (code p)).val=q.val/(rep (code q)).val at f
    rw [e] at f
    rw [div_eq_mul_inv,div_eq_mul_inv] at f
    exact Subtype.ext (mul_right_cancel f)
  have b := Fintype.card_le_of_injective send inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at b
  exact b.trans (Nat.mul_le_mul_right _ ((card_le_univ C).trans_eq (Fintype.card_coe S)))

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

theorem physical_coset_bound {k : ℕ} (hK : cap (u*v)≤2^k)
    (S : Finset (Reduced (u*v))) (I : Classes u v) :
    singleMass hK (fun T : Classes u v => classEquiv.symm (I*T^2)∈S) ≤
      ((S.card:ℝ)*MainPrivateGenusLimit.squareMapCard (u*v))/(Fintype.card (Reduced (u*v)):ℝ) := by
  letI := MainFivePrivateClasses.quadraticDomain (positive (u:=u) (v:=v))
  letI := finiteClasses (positive (u:=u) (v:=v))
  let r := classEquiv.symm I
  have cond (T : Classes u v) :
      classEquiv.symm (I*T^2)∈S ↔ classEquiv.symm T∈rows positive S r := by
    rw [rowTest,endpoint_eq,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have prob : singleMass hK (fun T : Classes u v => classEquiv.symm (I*T^2)∈S)
      = formMass hK (rows positive S r) := by
    rw [←mass_reduced]
    unfold singleMass
    apply sum_congr rfl
    intro T _
    by_cases h : classEquiv.symm (I*T^2)∈S
    · simp only [if_pos h,if_pos ((cond T).mp h)]
    · simp only [if_neg h,if_neg (fun q => h ((cond T).mpr q))]
  rw [prob,exactMass positive hK]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bound := fibres (accepted positive S) (classMap positive r)
  rw [accepted,card_map] at bound
  have transfer : (MainPrivateSharedClass.torsion (G (u*v))).card =
      MainPrivateGenusLimit.squareMapCard (u*v) := by
    rw [MainPrivateGenusLimit.squareMapCard_eq positive,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x : G (u*v) => x^2=1)).symm
  rw [transfer] at bound
  unfold rows
  rw [card_map]
  exact_mod_cast bound

theorem lower_class_count (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N →
      (cap N:ℝ)/(56*((KalaiOuterAcceptance.scale N:ℝ)+1)^3) ≤ (Fintype.card (Reduced N):ℝ) := by
  filter_upwards [KalaiOuterAcceptance.eventually_acceptance_poly rh grh] with N h odd
  let k := KalaiOuterAcceptance.scale N
  have e := h odd
  rw [proposal_success _ (KalaiRootBound.class_root_bound N)] at e
  have hd : 0<denominator k :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr (labels_nonempty k))) (by positivity)
  have main := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hd)).mp e
  have capBound : (cap N:ℝ)≤(2:ℝ)^k := by
    exact_mod_cast KalaiOuterAcceptance.scale_covers N
  have d : (2:ℝ)*(cap N:ℝ)≤denominator k := by
    unfold denominator
    rw [pow_succ']
    have sz : (1:ℝ)≤((labels k).card:ℝ) := by exact_mod_cast card_pos.mpr (labels_nonempty k)
    calc
      _ ≤ 2*2^k := mul_le_mul_of_nonneg_left capBound (by norm_num)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right sz (by positivity : (0:ℝ)≤2*2^k)]
  refine le_trans ?_ main
  change (cap N:ℝ)/(56*((k:ℝ)+1)^3) ≤ (1/(448*((k:ℝ)+1)^3))*(4*denominator k)
  calc
    _ = (1/(448*((k:ℝ)+1)^3))*(8*(cap N:ℝ)) := by
      have hp : ((k:ℝ)+1)≠0 := by positivity
      field_simp [hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [d]) (by positivity)

def prefixCost (N : ℕ) (J : Finset (Fin 5)) : ℝ :=
  896*((KalaiOuterAcceptance.scale N:ℝ)+1)^5*(MainPrivateGenusLimit.squareMapCard N:ℝ)*
    (∏ j∈J,price N j)

theorem prefix_bound {k : ℕ} (hK : cap (u*v)≤2^k) (J : Finset (Fin 5))
    (forms : ((quotaForms (u*v) J).card:ℝ)≤capCost (u*v)*(∏ j∈J,price (u*v) j))
    (classLower : (cap (u*v):ℝ)/(56*((KalaiOuterAcceptance.scale (u*v):ℝ)+1)^3)
        ≤ (Fintype.card (Reduced (u*v)):ℝ))
    (capPos : 0<cap (u*v)) (I : Classes u v) :
    singleMass hK (fun T : Classes u v => classEquiv.symm (I*T^2)∈quotaForms (u*v) J) ≤
      prefixCost (u*v) J := by
  let n := u*v
  let a : ℝ := cap n
  let K : ℝ := KalaiOuterAcceptance.scale n
  let g : ℝ := MainPrivateGenusLimit.squareMapCard n
  let P := ∏ j∈J,price n j
  have ap : 0<a := Nat.cast_pos.mpr capPos
  have gp : 0≤g := by dsimp [g]; positivity
  have pp : 0≤P := prod_nonneg (fun j _ => by unfold price; positivity)
  have kp : 0<K+1 := by dsimp [K]; positivity
  have den : 0<a/(56*(K+1)^3) := by positivity
  have val : 0≤16*a*(K+1)^2*P*g := by positivity
  let G : ℝ := Fintype.card (Reduced n)
  have bound := physical_coset_bound hK (quotaForms n J) I
  have nums : ((quotaForms n J).card:ℝ)*g≤16*a*(K+1)^2*P*g := by
    exact mul_le_mul_of_nonneg_right forms gp
  calc
    _ ≤ ((quotaForms n J).card:ℝ)*g/G := bound
    _ ≤ (16*a*(K+1)^2*P*g)/G := div_le_div_of_nonneg_right nums (by dsimp [G]; positivity)
    _ ≤ (16*a*(K+1)^2*P*g)/(a/(56*(K+1)^3)) := by
      apply (div_le_div_iff₀ (den.trans_le classLower) den).mpr
      exact mul_le_mul_of_nonneg_left classLower val
    _ = _ := by
      change (16*a*(K+1)^2*P*g)/(a/(56*(K+1)^3))=896*(K+1)^5*g*P
      field_simp [ap.ne',kp.ne']
      ring

end MainPrivatePrefixMass
