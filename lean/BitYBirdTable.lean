module

public import BitYDet
public import BitYCost
public import BitYTrieGenerate
public import BitYArithmeticIntAdd

@[expose] public section

/-!
The input square is a curried closure. One tabulation packs its outputs
as an array of arrays in the binary trie representation. The same
operation is used at each subsequent Bird step.
-/
namespace BitYBird
open BitXCode BitXHeap.Tree BitXDet BitYCost
variable {n K : ℕ} {A : Square n} {f x ρ : T}

def Reader (A : Square n) (f : T) (K : ℕ) :=
  ∀ i : Fin n, ∃ g, Call f (num i.val) g K ∧
    ∀ j : Fin n, Call g (num j.val) (integer (A i j)) K

def Width (A : Square n) (W : ℕ) := ∀ i j, (A i j).natAbs.size ≤ W

theorem width_exists (A : Square n) : ∃ W, Width A W := by
  refine ⟨Finset.univ.sup (fun i => Finset.univ.sup (fun j => (A i j).natAbs.size)),?_⟩
  intro i j
  exact le_trans (Finset.le_sup (f := fun j => (A i j).natAbs.size) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => Finset.univ.sup (fun j => (A i j).natAbs.size)) (Finset.mem_univ i))

theorem call_exists {x y z : T} (h : Apply x y z) : ∃ k, Call x y z k := by
  obtain ⟨b,cap,rfl,e⟩ := h
  obtain ⟨c,hc⟩ := counted e
  exact ⟨c,Call.body (exact_cost hc)⟩

theorem reader_exists (h : Arrow (RF n) (fun _ => Arrow (RF n) (fun _ => RI)) A f) :
    ∃ K, Reader A f K := by
  have row (i : Fin n) : ∃ k g, Call f (num i.val) g k ∧
      ∀ j : Fin n, Call g (num j.val) (integer (A i j)) k := by
    obtain ⟨g,hg,funG⟩ := h i _ rfl
    obtain ⟨l,hl⟩ := call_exists hg
    have col (j : Fin n) : ∃ c, Call g (num j.val) (integer (A i j)) c := by
      obtain ⟨_,he,rfl⟩ := funG j _ rfl
      exact call_exists he
    choose c hc using col
    exact ⟨l+Finset.univ.sup c,g,hl.mono (by omega),fun j =>
      (hc j).mono (le_trans (Finset.le_sup (f := c) (Finset.mem_univ j)) (by omega))⟩
  choose k g hg using row
  refine ⟨Finset.univ.sup k,?_⟩
  intro i
  have le := Finset.le_sup (f:=k) (Finset.mem_univ i)
  exact ⟨g i,(hg i).1.mono le,fun j => ((hg i).2 j).mono le⟩

theorem Reader.read (h : Reader A f K) {i j : Fin n} {a b c : T} {p q r : ℕ}
    (fa : Within a ρ f p) (bi : Within b ρ (num i.val) q) (cj : Within c ρ (num j.val) r) :
    Within (.app (.app a b) c) ρ (integer (A i j)) (p+q+K+1+r+K+1) := by
  obtain ⟨g,eg,hg⟩ := h i
  exact (hg j).run (eg.run fa bi) cj

def Packed (A : Square n) (x : T) : Prop :=
  BitYTrie.RA (BitYTrie.RA RI) (Array.ofFn (fun i => Array.ofFn (A i))) x

def get (a i : T) : T := .fst (.app (.lam BitYTrie.getBody) (.mk a i))

theorem get_counted {α : Type} {R : Rel α} {xs : Array α} (ha : BitYTrie.RA R xs x)
    {i : ℕ} (hi : i < xs.size) {a b : T} {p q : ℕ}
    (ea : Within a ρ x p) (eb : Within b ρ (num i) q) :
    ∃ v, Within (get a b) ρ v (p+q+22*i.size+22) ∧ R xs[i] v := by
  have h := BitYTrie.get_counted x i (.pair BitYTrie.getBody ρ)
  refine ⟨_,?_,ha.get hi⟩
  exact (Within.app .lam (ea.mk eb) (exact_cost h)).fst.mono (by omega)

theorem Packed.read (h : Packed A x) {i j : Fin n} {a b c : T} {p q r : ℕ}
    (ea : Within a ρ x p) (bi : Within b ρ (num i.val) q) (cj : Within c ρ (num j.val) r) :
    Within (get (get a b) c) ρ (integer (A i j)) (p+q+r+44*n+44) := by
  unfold Packed at h
  obtain ⟨y,ey,hy⟩ := get_counted h (i := i.val) (by simp) ea bi
  rw [Array.getElem_ofFn] at hy
  obtain ⟨z,ez,hz⟩ := get_counted hy (i := j.val) (by simp) ey cj
  rw [Array.getElem_ofFn] at hz
  change z = integer (A i j) at hz
  subst z
  have hi : i.val.size ≤ n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans i.isLt.le
  have hj : j.val.size ≤ n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans j.isLt.le
  exact ez.mono (by omega)

def saveRow : T :=
  .app (.app BitYTrie.arrayOfFnCode (.fst (index 1))) (.app (.snd (index 1)) .arg)

def saveBody : T := .app (.app BitYTrie.arrayOfFnCode (.fst .arg)) (.lam saveRow)

def rowPrice (n K : ℕ) := K + n*K + n*(71*n+104)+47
def tablePrice (n K : ℕ) := n*rowPrice n K + n*(71*n+104)+38

theorem save_row (h : Reader A f K) (i : Fin n) (z : T) :
    ∃ y, Within saveRow (.pair (num i.val) (.pair saveRow (.pair (.pair (num n) f) z))) y
      (rowPrice n K) ∧ BitYTrie.RA RI (Array.ofFn (A i)) y := by
  obtain ⟨g,hg,col⟩ := h i
  have cb : BitYTrie.Tabulated RI (A i) g (fun _ => K) := by
    intro j
    obtain ⟨body,cap,e,c,hc,ec⟩ := col j
    exact ⟨_,body,cap,c,e,ec,rfl,hc⟩
  let env := T.pair (num i.val) (.pair saveRow (.pair (.pair (num n) f) z))
  have v := exact_cost (BitYTrie.frame_counted 1 (.pair (num n) f) (ρ := env) rfl)
  obtain ⟨c,hc,ec⟩ := hg.run v.right .arg
  obtain ⟨y,d,ed,hy,hd⟩ := BitYTrie.array_ofFn_counted cb
    (BitYArithmetic.left (BitYTrie.frame_counted 1 (.pair (num n) f) (ρ := env) rfl)) ec
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at hd
  have lim : n*(71*n.size+104) ≤ n*(71*n+104) := by
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    gcongr
  unfold rowPrice
  exact ⟨y,⟨d,by omega,ed⟩,hy⟩

theorem save_counted (h : Reader A f K) (z : T) :
    ∃ y, Within saveBody (.pair (.pair (num n) f) z) y (tablePrice n K) ∧ Packed A y := by
  let env := T.pair (.pair (num n) f) z
  have cb : BitYTrie.Tabulated (BitYTrie.RA RI) (fun i => Array.ofFn (A i))
      (.pair saveRow env) (fun _ => rowPrice n K) := by
    intro i
    obtain ⟨y,⟨c,hc,ec⟩,hy⟩ := save_row h i z
    exact ⟨y,saveRow,env,c,rfl,ec,hy,hc⟩
  have len : Counted (.fst .arg) env (num n) 3 := .fst (.fst .env)
  obtain ⟨y,d,ed,hy,hd⟩ := BitYTrie.array_ofFn_counted cb len .lam
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at hd
  have lim : n*(71*n.size+104) ≤ n*(71*n+104) := by
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    gcongr
  unfold tablePrice
  exact ⟨y,⟨d,by omega,ed⟩,hy⟩

end BitYBird

set_option linter.hashCommand false in
#print axioms BitYBird.save_counted
