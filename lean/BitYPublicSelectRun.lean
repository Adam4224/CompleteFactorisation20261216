module

public import BitYPublicSelect
public import BitYPrePrimitives
public import BitYSparseVolume

@[expose] public section

/-! Linear traversal of an accepted factor list. The nested charge
includes a predicate call only at a label above the auxiliary base. -/
noncomputable section
namespace BitYPublic.Select
open BitXCode
open BitXCode (index)
open BitPrivateChildrenInput (needed childList)
open SmallPart (Factors)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
variable {base q : ℕ} {bad : ℤ} {fs zs : Factors} {a b c d e f p x y t ρ : T}

open BitYCost
open BitYPre (lt_apply indexed)
open BitYSparse (FactorRoom)
variable {W L i j k : ℕ}

def Asks (p : T) (bad : ℤ) (fs : Factors) (x : T) (L : ℕ) :=
  ∀ q n : ℕ, (q,n) ∈ fs → ∀ {a b c ρ : T} {i j k : ℕ},
    Within a ρ (integer bad) i → Within b ρ x j → Within c ρ (num q) k →
    Within (.app (.app (.app p a) b) c) ρ (.bit (needed bad fs q)) (i+j+k+L)

def fee (W L : ℕ) := L+38*W+110

theorem test_run (good : FactorRoom W fs) (ask : Asks p bad fs x L)
    (base : ℕ) {q n : ℕ} (h : (q,n) ∈ fs) (ρ t : T) :
    Within (test p) (work p base bad x ρ (.pair (.pair (num q) (num n)) t))
      (.bit (keep base bad fs q)) (L+38*W+85) := by
  let e := work p base bad x ρ (.pair (.pair (num q) (num n)) t)
  have hq : Within (.fst (.fst .arg)) e (num q) 4 := Within.arg.left.left
  have lt := lt_apply (indexed 3 (x:=num base) (ρ:=e) rfl) hq
  have size : q.size ≤ W := (good.label h).1
  unfold keep
  by_cases b : base < q
  · rw [decide_eq_true b] at lt ⊢
    have need := ask q n h (indexed 2 (ρ:=e) rfl) (indexed 1 (ρ:=e) rfl) hq
    exact (Within.yes lt need).mono (by omega)
  · rw [decide_eq_false b] at lt ⊢
    exact (Within.no lt Within.literal).mono (by omega)

def filtered (base : ℕ) (bad : ℤ) (fs zs : Factors) :=
  (zs.map Prod.fst).filter (keep base bad fs)

theorem filter_loop (good : FactorRoom W fs) (ask : Asks p bad fs x L)
    (base : ℕ) (ρ : T) (hy : RL RPair zs y) (inc : ∀ a ∈ zs, a ∈ fs) :
    ∃ z, Within (loop p) (work p base bad x ρ y) z (zs.length*fee W L+4) ∧
      RL RN (filtered base bad fs zs) z := by
  induction zs generalizing y with
  | nil =>
    obtain rfl := show y=.nil from hy
    exact ⟨_,(Within.no .arg .literal).mono (by simp),rfl⟩
  | cons a zs ih =>
    obtain ⟨q,n⟩ := a
    obtain ⟨_,t,rfl,⟨_,_,rfl,rfl,rfl⟩,ht⟩ := hy
    obtain ⟨z,ez,rz⟩ := ih ht (fun a h => inc a (List.mem_cons_of_mem _ h))
    have w := test_run good ask base (q:=q) (n:=n) (inc _ List.mem_cons_self) ρ t
    rw [List.length_cons,Nat.succ_mul]
    unfold filtered
    rw [List.map_cons,List.filter_cons]
    cases eq : keep base bad fs (q,n).1 with
    | false =>
      change keep base bad fs q=false at eq
      rw [eq] at w
      exact ⟨_,(Within.yes .arg (.no w (.app .self Within.arg.right ez))).mono
        (by unfold fee; omega),rz⟩
    | true =>
      change keep base bad fs q=true at eq
      rw [eq] at w
      exact ⟨_,(Within.yes .arg (.yes w (.mk Within.arg.left.left
        (.app .self Within.arg.right ez)))).mono (by unfold fee; omega),_,_,rfl,rfl,rz⟩

theorem filter_run (good : FactorRoom W fs) (ask : Asks p bad fs x L)
    (base : ℕ) (ρ : T) (hx : RL RPair fs x) :
    ∃ z, Within (inner p) (env p base bad x ρ) z (W*fee W L+8) ∧
      RL RN (filtered base bad fs fs) z := by
  obtain ⟨z,hz,rz⟩ := filter_loop good ask base ρ hx (fun _ h=>h)
  have h := Nat.mul_le_mul_right (fee W L) good.length
  exact ⟨_,(Within.app .lam .arg hz).mono (by omega),rz⟩

end BitYPublic.Select
#print axioms BitYPublic.Select.filter_run
