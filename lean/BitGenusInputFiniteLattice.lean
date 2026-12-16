module

public import LPPConductorPicardRecovery

@[expose] public section

/-! Astra 6.2. Invertible residue lattices over a finite coefficient
ring have a unit generator in the ambient ring. The maximal-ideal
argument follows `FractionalIdeal.isPrincipal.of_finite_maximals_of_inv`,
with an injective algebra map in place of a localization. -/
noncomputable section
namespace BitGenusInputFiniteLattice

open scoped BigOperators

variable {C A : Type*} [CommRing C] [CommRing A] [Algebra C A]

theorem exists_away (inj : Function.Injective (algebraMap C A))
    (I J : Submodule C A) (inv : I * J = 1) (s : Finset (Ideal C))
    (maximal : ∀ M∈s, (M : Ideal C).IsMaximal) :
    ∃ v ∈ J, ∀ M∈s, ∃ a ∈ I, a*v ∉ Submodule.map (Algebra.linearMap C A) M := by
  classical
  let f := Algebra.linearMap C A
  have not_le (M : Ideal C) (hM : M ∈ s) : ¬ (⨅ N ∈ s.erase M, N) ≤ M := by
    have coprime : ∀ N ∈ s.erase M, M ⊔ N = ⊤ := by
      intro N hN
      obtain ⟨different, mem⟩ := Finset.mem_erase.mp hN
      exact Ideal.IsMaximal.coprime_of_ne (maximal M hM) (maximal N mem) different.symm
    exact left_lt_sup.mp ((maximal M hM).ne_top.lt_top.trans_eq (Ideal.sup_iInf_eq_top coprime).symm)
  have pairs (M : Ideal C) (hM : M ∈ s) : ∃ a ∈ I, ∃ b ∈ J, a*b ∉ Submodule.map f M := by
    by_contra! no
    have sub : I * J ≤ Submodule.map f M := Submodule.mul_le.mpr no
    have one : (1:A) ∈ I*J := by rw [inv]; exact Submodule.one_le.mp le_rfl
    obtain ⟨c,hc,eq⟩ := Submodule.mem_map.mp (sub one)
    have c1 : c=1 := inj (eq.trans (map_one (algebraMap C A)).symm)
    exact (maximal M hM).ne_top ((Ideal.eq_top_iff_one M).mpr (c1 ▸ hc))
  choose! a ha b hb hp using pairs
  choose! e he hex using fun M hM => SetLike.not_le_iff_exists.mp (not_le M hM)
  let v := ∑ M ∈ s, e M • b M
  have vmem : v ∈ J := J.sum_mem fun M hM => J.smul_mem _ (hb M hM)
  have product (x : A) (hx : x ∈ I) (y : A) (hy : y ∈ J) :
      ∃ c : C, algebraMap C A c=x*y :=
    Submodule.mem_one.mp (inv ▸ Submodule.mul_mem_mul hx hy)
  refine ⟨v,vmem,fun M hM => ⟨a M,ha M hM,?_⟩⟩
  intro term
  simp_rw [v,Finset.mul_sum,mul_smul_comm] at term
  rw [←s.add_sum_erase _ hM,Submodule.add_mem_iff_left] at term
  · obtain ⟨c,hc⟩ := product _ (ha M hM) _ (hb M hM)
    rw [←hc,Algebra.smul_def,←map_mul] at term
    obtain ⟨d,hd,hde⟩ := Submodule.mem_map.mp term
    have de : d=e M*c := inj hde
    have cm : c ∈ M := ((maximal M hM).isPrime.mem_or_mem (de ▸ hd)).resolve_left (hex M hM)
    exact hp M hM (Submodule.mem_map.mpr ⟨c,cm,hc⟩)
  · apply Submodule.sum_mem
    intro N hN
    obtain ⟨different, mem⟩ := Finset.mem_erase.mp hN
    obtain ⟨c,hc⟩ := product _ (ha M hM) _ (hb N mem)
    rw [←hc,Algebra.smul_def,←map_mul]
    have h := he N mem
    simp_rw [Ideal.mem_iInf,Finset.mem_erase] at h
    exact Submodule.mem_map.mpr ⟨e N*c,M.mul_mem_right _ (h M ⟨different.symm,hM⟩),rfl⟩

theorem unitGenerator [Finite C] (inj : Function.Injective (algebraMap C A))
    (I J : Submodule C A) (inv : I * J = 1) :
    ∃ u : Aˣ, I = Submodule.span C {(u:A)} := by
  classical
  let f := Algebra.linearMap C A
  have finite : Set.Finite {M : Ideal C | M.IsMaximal} := Set.toFinite _
  obtain ⟨v,vmem,away⟩ := exists_away inj I J inv finite.toFinset
    (fun _ h => finite.mem_toFinset.mp h)
  let D : Ideal C := Submodule.comap f (I * Submodule.span C {v})
  have product (x : A) (hx : x ∈ I) (y : A) (hy : y ∈ J) :
      ∃ c : C, algebraMap C A c=x*y :=
    Submodule.mem_one.mp (inv ▸ Submodule.mul_mem_mul hx hy)
  have dtop : D = ⊤ := by
    by_contra hD
    obtain ⟨M,maximal,below⟩ := Ideal.exists_le_maximal D hD
    obtain ⟨a,ha,not_mem⟩ := away M (finite.mem_toFinset.mpr maximal)
    obtain ⟨c,hc⟩ := product _ ha v vmem
    have cd : c ∈ D := by
      change algebraMap C A c ∈ I * Submodule.span C {v}
      rw [hc]
      exact Submodule.mul_mem_mul ha (Submodule.mem_span_singleton_self v)
    exact not_mem (Submodule.mem_map.mpr ⟨c,below cd,hc⟩)
  have one : (1:A) ∈ Submodule.span C {v} * I := by
    rw [mul_comm,←map_one (algebraMap C A)]
    exact (show (1:C) ∈ D by rw [dtop]; exact Submodule.mem_top)
  obtain ⟨w,hw,vu⟩ := Submodule.mem_span_singleton_mul.mp one
  let u : Aˣ := Units.mkOfMulEqOne w v (by rw [mul_comm]; exact vu)
  refine ⟨u,le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))⟩
  intro x hx
  obtain ⟨c,hc⟩ := product x hx v vmem
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c,?_⟩
  rw [Algebra.smul_def]
  change algebraMap C A c * w=x
  rw [hc,mul_assoc,vu,mul_one]

end BitGenusInputFiniteLattice

set_option linter.hashCommand false in
#print axioms BitGenusInputFiniteLattice.unitGenerator
