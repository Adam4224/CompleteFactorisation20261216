module

public import SparseFieldSeedCheck

@[expose] public section

/-! Astra 6.2. Enumerate the exact 2^k monic binary candidates and
return the first successful reduced Frobenius check. -/
noncomputable section
namespace SparseFieldSeedSearch
open Finset Polynomial SparseSolverField SparseFieldSeedCheck
open scoped Classical Polynomial BigOperators
set_option maxHeartbeats 2000000

def low : ℕ→List BPoly
  | 0 => [0]
  | n+1 => low n ++ (low n).map (fun f=>f+X^n)

theorem low_length (n : ℕ) : (low n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [low,List.length_append,List.length_map,ih,pow_succ]
    omega

theorem low_sound {n : ℕ} {p : BPoly} (h : p∈low n) : p.degree<n := by
  induction n generalizing p with
  | zero =>
    simp only [low,List.mem_singleton] at h
    simp [h]
  | succ n ih =>
    simp only [low,List.mem_append,List.mem_map] at h
    rcases h with old|⟨q,old,rfl⟩
    · exact (ih old).trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    · exact (degree_add_le _ _).trans_lt (max_lt (by exact (ih old).trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
        (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))

private theorem bit_one {z : ZMod 2} (hs : z≠0) : z=1 := by
  have h := ZMod.val_lt z
  have z0 : z.val≠0 := fun e=>hs (ZMod.val_injective 2 (by simpa using e))
  exact ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; omega)

theorem low_complete {n : ℕ} {p : BPoly} (h : p.degree<n) : p∈low n := by
  induction n generalizing p with
  | zero =>
    have zero : p=0 := by
      apply Polynomial.ext
      intro i
      exact ((degree_lt_iff_coeff_zero p 0).mp h i (Nat.zero_le _)).trans (coeff_zero i).symm
    simp [low,zero]
  | succ n ih =>
    have high := (degree_lt_iff_coeff_zero p (n+1)).mp h
    by_cases z : p.coeff n=0
    · apply List.mem_append_left _
      apply ih
      apply (degree_lt_iff_coeff_zero p n).mpr
      intro i hi
      rcases eq_or_lt_of_le hi with eq|large
      · exact eq ▸ z
      · exact high _ large
    · have one : p.coeff n=1 := bit_one z
      let q := p-X^n
      have qsmall : q.degree<n := by
        apply (degree_lt_iff_coeff_zero q n).mpr
        intro i hi
        simp only [q,coeff_sub,coeff_X_pow]
        rcases eq_or_lt_of_le hi with eq|large
        · subst i
          simp [one]
        · simp only [if_neg (ne_of_lt large).symm,high _ large,sub_zero]
      apply List.mem_append_right _
      exact List.mem_map.mpr ⟨q,ih qsmall,sub_add_cancel _ _⟩

def candidates (k : ℕ) : List BPoly := (low k).map (fun p=>X^k+p)

theorem candidate_length (k : ℕ) : (candidates k).length=2^k := by
  simp only [candidates,List.length_map,low_length]

theorem candidate_sound {k : ℕ} {f : BPoly} (hf : f∈candidates k) :
    f.Monic ∧ f.natDegree=k := by
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp hf
  have small : p.degree<(X^k : BPoly).degree := by simpa only [degree_X_pow] using low_sound m
  constructor
  · rw [Monic.def,add_comm,leadingCoeff_add_of_degree_lt small]
    exact (monic_X_pow _).leadingCoeff
  · apply natDegree_eq_of_degree_eq_some
    rw [degree_add_eq_left_of_degree_lt small,degree_X_pow]

theorem candidate_complete {k : ℕ} {f : BPoly} (ok : f.Monic) (deg : f.natDegree=k) :
    f∈candidates k := by
  let q := f-X^k
  have small : q.degree<k := by
    apply (degree_lt_iff_coeff_zero q k).mpr
    intro i hi
    simp only [q,coeff_sub,coeff_X_pow]
    rcases eq_or_lt_of_le hi with eq|large
    · subst i
      have one : f.coeff k=1 := deg ▸ ok.coeff_natDegree
      simp [one]
    · have z : f.coeff i=0 := coeff_eq_zero_of_natDegree_lt (deg.symm ▸ large)
      simp only [z,if_neg (ne_of_lt large).symm,sub_zero]
  apply List.mem_map.mpr
  refine ⟨q,low_complete small,?_⟩
  dsimp only [q]
  ring

def search : List BPoly → Option BPoly
  | [] => none
  | p::ps => if irreducibilityCheck p then some p else search ps

theorem find {l : List BPoly} (good : ∃ p∈l,irreducibilityCheck p=true) :
    ∃ p,search l=some p ∧ p∈l ∧ irreducibilityCheck p=true := by
  induction l with
  | nil => simp at good
  | cons a l ih =>
    by_cases ha : irreducibilityCheck a=true
    · exact ⟨a,by simp only [search,if_pos ha],List.mem_cons_self,ha⟩
    · obtain ⟨j,mem,hj⟩ := good
      rcases List.mem_cons.mp mem with eq|rest
      · subst j
        contradiction
      · obtain ⟨p,result,hp,test⟩ := ih ⟨j,rest,hj⟩
        exact ⟨p,by simpa only [search,if_neg ha] using result,List.mem_cons_of_mem _ hp,test⟩

theorem bounded (k : ℕ) (pos : 0<k) :
    ∃ f : Seed k,search (candidates k)=some f.f := by
  obtain ⟨s⟩ := hasSeed pos
  have hit : ∃ p∈candidates k,irreducibilityCheck p=true :=
    ⟨s.f,candidate_complete s.monic s.exactDegree,(check_iff s.monic (s.exactDegree.symm ▸ pos)).mpr s.irred⟩
  obtain ⟨p,ret,hp,test⟩ := find hit
  obtain ⟨monic,degree⟩ := candidate_sound hp
  exact ⟨⟨p,monic,(check_iff monic (degree.symm ▸ pos)).mp test,degree⟩,ret⟩

def picked (k : ℕ) (pos : 0<k) : Seed k := by
  let result := search (candidates k)
  have has : result.isSome := by
    obtain ⟨f,hf⟩ := bounded k pos
    simp [result,hf]
  let p := result.get has
  have returned : result=some p := (Option.some_get has).symm
  have verified : ∃ f : Seed k,result=some f.f := bounded k pos
  have correct : p.Monic ∧ Irreducible p ∧ p.natDegree=k := by
    obtain ⟨f,hf⟩ := verified
    have same := Option.some.inj (returned.symm.trans hf)
    exact same.symm ▸ ⟨f.monic,f.irred,f.exactDegree⟩
  exact ⟨p,correct.1,correct.2.1,correct.2.2⟩

theorem exact_picked (k : ℕ) (pos : 0<k) : search (candidates k)=some (picked k pos).f :=
  (Option.some_get _).symm

end SparseFieldSeedSearch
#print axioms SparseFieldSeedSearch.bounded
#print axioms SparseFieldSeedSearch.exact_picked
