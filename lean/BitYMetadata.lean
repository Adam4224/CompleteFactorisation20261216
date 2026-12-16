module

public import BitYMetadataNumbers

@[expose] public section

/-! A single curried tree program for all input forms and lengths.
The polynomial exponent and program are selected together from the
uniform closure proof. -/
namespace BitYMetadata
open BitXCode BitYCost BitYFeasible

theorem uniform : ∃ p : T, ∃ m : ℕ, ∀ s c,
    Within p (.pair (input s) c) (output (result s)) ((weight s+2)^m) := by
  obtain ⟨p,f,⟨m,h⟩,a⟩ := fast
  exact ⟨p,m,fun s c => (a s c).mono (h s)⟩

noncomputable def core : T := Classical.choose uniform
noncomputable def exponent : ℕ := Classical.choose (Classical.choose_spec uniform)
noncomputable def body : T := .app (.lam core)
  (.mk (BitXCode.index 3) (.mk (BitXCode.index 2) (.mk (BitXCode.index 1) .arg)))
noncomputable def code : T := .lam (.lam (.lam (.lam body)))

theorem body_counted (s : Source) (z : T) :
    Within body (.pair (num s.w) (.pair body (.pair s.fn
      (.pair (.lam body) (.pair (num s.n) (.pair (.lam (.lam body))
        (.pair (num s.N) z))))))) (output (result s)) ((weight s+2)^exponent+25) := by
  let env := T.pair (num s.w) (.pair body (.pair s.fn
      (.pair (.lam body) (.pair (num s.n) (.pair (.lam (.lam body))
        (.pair (num s.N) z))))))
  have a := exact_cost (BitYTrie.frame_counted 3 (num s.N) (ρ:=env) rfl)
  have b := exact_cost (BitYTrie.frame_counted 2 (num s.n) (ρ:=env) rfl)
  have f := exact_cost (BitYTrie.frame_counted 1 s.fn (ρ:=env) rfl)
  have r : Within core (.pair (input s) (.pair core env)) (output (result s))
      ((weight s+2)^exponent) :=
    Classical.choose_spec (Classical.choose_spec uniform) s _
  exact (Within.app .lam (a.mk (b.mk (f.mk Within.arg))) r).mono (by omega)

theorem counted {N n w K B : ℕ} {F : FieldIncidences.Form (n+2)} {fn : T}
    {p q r t : ℕ} {a b c d ρ : T}
    (hN : Within a ρ (num N) p) (hn : Within b ρ (num n) q)
    (hf : Within c ρ fn r) (hw : Within d ρ (num w) t)
    (cost : ∀ i, Call fn (num i.val) (integer (F i)) K)
    (bound : ∀ i, (F i).natAbs.size ≤ B) :
    Within (.app (.app (.app (.app code a) b) c) d) ρ
      (output (BitIntegerProbeCursor.numbers N n F w))
      (p+q+r+t+(N.size+n+w.size+B+K+2)^exponent+33) := by
  let s : Source := ⟨N,n,F,w,fn,K,B,cost,bound⟩
  refine (Within.app (Within.app (Within.app (Within.app .lam hN .lam) hn .lam) hf .lam)
    hw (body_counted s _)).mono ?_
  dsimp only [s,weight]
  omega

theorem oracle {n : ℕ} {F : FieldIncidences.Form (n+2)} {fn : T}
    (h : Arrow (RF (n+2+1)) (fun _ => RI) F fn) :
    ∃ K, ∀ i, Call fn (num i.val) (integer (F i)) K := by
  have each (i : Fin (n+2+1)) : ∃ k, Call fn (num i.val) (integer (F i)) k := by
    obtain ⟨_,he,rfl⟩ := h i _ rfl
    exact BitYBird.call_exists he
  choose k hk using each
  exact ⟨Finset.univ.sup k,fun i => (hk i).mono
    (Finset.le_sup (f:=k) (Finset.mem_univ i))⟩

theorem numbers (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun n =>
      Arrow (Arrow (RF (n+2+1)) fun _ => RI) fun _ =>
      Arrow RN fun _ obj => more (RI obj.bad)
        (more (RN obj.discriminant) (more (RN obj.height)
          (more (RN obj.precision) (more (RN obj.count) (more (RN obj.cap) fun _ => True))))))
      BitIntegerProbeCursor.numbers code ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro F fn hf
  apply Realizes.lam
  rintro w _ rfl
  obtain ⟨K,cost⟩ := oracle (F:=F) hf
  let W := fun i => (F i).natAbs.size
  let s : Source := ⟨N,n,F,w,fn,K,Finset.univ.sup W,cost,
    fun i => Finset.le_sup (f:=W) (Finset.mem_univ i)⟩
  exact ⟨_,(body_counted s _).value,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


theorem polynomial (k : ℕ) :
    ∃ m : ℕ, ∀ {N n w : ℕ} {F : FieldIncidences.Form (n+2)} {fn : T}
      {p q r t : ℕ} {a b c d ρ : T},
      n+2 ≤ N.size → w ≤ 2^(2*N.size) → (∀ i, (F i).natAbs ≤ N) →
      (∀ i, Call fn (num i.val) (integer (F i)) ((N.size+2)^k)) →
      Within a ρ (num N) p → Within b ρ (num n) q → Within c ρ fn r → Within d ρ (num w) t →
      Within (.app (.app (.app (.app code a) b) c) d) ρ
        (output (BitIntegerProbeCursor.numbers N n F w)) (p+q+r+t+(N.size+2)^m) := by
  have h := Small.scale (w:=fun N : ℕ => N.size)
  have u := ((Small.const 2).mul h).add (.const 1)
  have fee := ((((((h.add h).add u).add h).add ((h.add (.const 2)).pow k)).add
    (.const 2)).pow exponent).add (.const 33)
  obtain ⟨m,hm⟩ := fee
  refine ⟨m,?_⟩
  intro N n w F fn p q r t a b c d ρ dim wide coeffs cost hN hn hf hw
  have width : w.size ≤ 2*N.size+1 := Nat.size_le.mpr
    (wide.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hp : N.size+n+w.size+N.size+(N.size+2)^k+2 ≤
      N.size+N.size+(2*N.size+1)+N.size+(N.size+2)^k+2 := by omega
  have eq := Nat.pow_le_pow_left hp exponent
  have hcost := hm N
  dsimp only at hcost
  refine (counted hN hn hf hw cost (fun i => Nat.size_le_size (coeffs i))).mono ?_
  omega

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.numbers
set_option linter.hashCommand false in
#print axioms BitYMetadata.polynomial
