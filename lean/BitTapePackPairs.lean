module

public import BitTapePackSurveyRun
public import BitTapeRank

@[expose] public section

/-! Each nonzero contributes one chronological pair. The working
radix width bounds all keys, counts, and the final matrix width. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open Survey (wr numbered records largest largest_le)
noncomputable section
namespace Emit


def pairs (rs : List (List ℕ)) (i : ℕ) :=
  (rs.zipIdx i).flatMap (fun r=>r.1.map (fun c=>(r.2,c)))

theorem pairs_cons (xs : List ℕ) (rs : List (List ℕ)) (i : ℕ) :
    pairs (xs::rs) i=xs.map (Prod.mk i)++pairs rs (i+1) := by
  simp [pairs,List.zipIdx_cons]

theorem pairs_snd (rs : List (List ℕ)) (i : ℕ) :
    (pairs rs i).map Prod.snd=rs.flatten := by
  induction rs generalizing i with
  | nil => rfl
  | cons xs rs ih =>
    rw [pairs_cons,List.map_append,ih,List.map_map]
    simp

theorem pairs_length (rs : List (List ℕ)) (i : ℕ) :
    (pairs rs i).length=rs.flatten.length := by
  rw [←pairs_snd rs i,List.length_map]

theorem mem_pair {rs : List (List ℕ)} {i : ℕ} {p : ℕ×ℕ} (h : p∈pairs rs i) :
    i ≤ p.1 ∧ p.1< i+rs.length ∧ p.2.size≤ largest rs := by
  induction rs generalizing i with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons xs rs ih =>
    rw [List.length_cons,largest]
    rw [pairs_cons,List.mem_append] at h
    rcases h with a|a
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp a
      exact ⟨le_rfl,by dsimp;omega,((num_width c).trans ((list_width num xs).2 c hc)).trans
        (le_max_left _ _)⟩
    obtain ⟨u,v,w⟩ := ih a
    exact ⟨by omega,by omega,w.trans (le_max_right _ _)⟩

theorem ordered (rs : List (List ℕ)) (i : ℕ)
    (h : ∀ xs∈rs, xs.Pairwise (·<·)) : Rank.Ordered (pairs rs i) := by
  induction rs generalizing i with
  | nil => exact List.Pairwise.nil
  | cons xs rs ih =>
    rw [Rank.Ordered,pairs_cons,List.pairwise_append]
    refine ⟨List.Pairwise.map _ (fun _ _ e=>⟨le_rfl,fun _=>e.le⟩)
      (h xs List.mem_cons_self),ih _ (fun ys mem=>h ys (List.mem_cons_of_mem _ mem)),?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    have e := (mem_pair hb).1
    dsimp only
    omega

theorem pair_limit (rs : List (List ℕ)) : rs.flatten.length ≤ rs.length * largest rs := by
  induction rs with
  | nil => simp
  | cons xs rs ih =>
    have a := (list_width num xs).1.trans (show wr xs≤ max (wr xs) (largest rs) from le_max_left _ _)
    have b := ih.trans (Nat.mul_le_mul_left rs.length (le_max_right (wr xs) _))
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul,largest]
    omega

def space (m d : ℕ) := m.size+d+1

theorem room (rs : List (List ℕ)) :
    rs.length+(pairs rs 0).length < 2^(space rs.length (largest rs)) := by
  apply Nat.size_le.mp
  rw [pairs_length]
  have e : rs.length+rs.flatten.length ≤ rs.length*(largest rs+1) := by
    have := pair_limit rs
    rw [Nat.mul_add,mul_one];omega
  have g : (largest rs+1).size ≤ largest rs+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  exact (Nat.size_le_size e).trans ((BitYArithmetic.size_mul _ _).trans
    (by rw [space,Nat.add_assoc]; exact Nat.add_le_add_left g _))

theorem fits (rs : List (List ℕ)) :
    Rank.Fit (space rs.length (largest rs)) (pairs rs 0) := by
  intro e he
  obtain ⟨_,lt,w⟩ := mem_pair he
  have total := room rs
  exact ⟨by omega, Nat.size_le.mp (w.trans (by unfold space;omega))⟩

end Emit
end
end BitTape.Packing
#print axioms BitTape.Packing.Emit.fits
