module

public import BitTapeDFSTrace

@[expose] public section

/-! The number of remaining invocations is bounded additively over
the pending stack. Splits do not duplicate a fixed recursion budget. -/
namespace BitTape.DFS

def Weight (n : ℕ) := 2*n.size-3
def weight : List ℕ → ℕ
  | [] => 0
  | n::ns => Weight n+weight ns

def Ready (N : ℕ) (ns : List ℕ) := ∀ n∈ns,1<n ∧ n≤N

variable {N n a b : ℕ} {ns : List ℕ}

theorem two (h : 1<n) : 1<n.size := Nat.lt_size.mpr (by norm_num;omega)

theorem weight_split (ha : 1<a) (hb : 1<b) (e : a*b=n) :
    Weight a+Weight b+1 ≤ Weight n := by
  have sa := two ha
  have sb := two hb
  have h : 2^(a.size-1+(b.size-1)) ≤ n := by
    rw [pow_add,←e]
    exact Nat.mul_le_mul (Nat.lt_size.mp (by omega)) (Nat.lt_size.mp (by omega))
  have t := Nat.lt_size.mpr h
  unfold Weight
  omega

theorem descend (r : Ready N (n::ns)) {o : Reply} (ok : Correct n o) :
    Ready N (todo o ns) ∧ weight (todo o ns)+1 ≤ weight (n::ns) := by
  have h := r n (by simp)
  have tail : Ready N ns := fun x hx => r x (by simp [hx])
  rcases o with _|⟨a,b⟩
  · refine ⟨tail,?_⟩
    rw [todo,weight]
    have := two h.1
    unfold Weight
    omega
  · obtain ⟨ha,hb,e⟩ := ok
    have aa : a≤N := (Nat.le_mul_of_pos_right a (by omega : 0<b)).trans (e.le.trans h.2)
    have bb : b≤N := (Nat.le_mul_of_pos_left b (by omega : 0<a)).trans (e.le.trans h.2)
    refine ⟨?_,?_⟩
    · intro x hx
      simp only [todo,List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · exact ⟨ha,aa⟩
      · exact ⟨hb,bb⟩
      · exact tail _ hx
    · simp only [todo,weight]
      have := weight_split ha hb e
      omega

end BitTape.DFS
#print axioms BitTape.DFS.descend
