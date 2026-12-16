module

public import BitTapeOrderGuardBranch
public import BitPublicModularClock

@[expose] public section

/-! Guard a coefficient residue and return either its unit inverse,
a literal proper divisor, or the degenerate failure. -/
namespace BitTape.Order.Guard
open BitTape.Order.Add (term bank Port)
open BitTape.Pick.Scalar (num)

def clean := (Block.clear aa).seq ((Block.clear nn).seq ((Block.clear gg).seq (Block.clear sign)))

private theorem clean_exec (a N : Nat) :
    clean.Exec (store (completed a N)) (store {inputs a N with out:=result N a}) (3*N.size+13) := by
  let m := completed a N
  let m₁ := {m with a:=[]}
  let m₂ := {m₁ with n:=[]}
  let m₃ := {m₂ with g:=[]}
  have a₁ : (Block.clear aa).Exec (store m) (store m₁) ((num N.size a).length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have a₂ : (Block.clear nn).Exec (store m₁) (store m₂) ((num N.size N).length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have a₃ : (Block.clear gg).Exec (store m₂) (store m₃) (m.g.length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have a₄ : (Block.clear sign).Exec (store m₃) (store {inputs a N with out:=result N a}) 3 :=
    Block.clear_exec _ (a:=[.bit false]) rfl rfl
      (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have fit : m.g.length≤N.size := by
    change (if a.gcd N≠1 ∧ a.gcd N≠N then [] else num N.size (a.gcd N)).length≤N.size
    split <;> simp [Mod.Update.num_length]
  refine (a₁.seq (a₂.seq (a₃.seq a₄))).mono ?_
  simp only [Mod.Update.num_length]
  omega

def inner := prep.seq (gcd.seq (classify.seq (branch.seq clean)))

def block : Block Port := Mod.Mount.hide inner

def stepPrice (N a : Nat) : Nat :=
  Gcd.price N.size a N+(if a.gcd N=1 then Mod.Inv.price N.size else 0)+32*N.size+100

theorem exec_exact {N a : Nat} (big : 1<N) (ha : a<N) :
    block.Exec (bank (term (a:ℤ)) (term (N:ℤ)) [])
      (bank (term (a:ℤ)) (term (N:ℤ)) (result N a)) (stepPrice N a) := by
  have fit := Nat.lt_size_self N
  have hg := (Nat.gcd_le_right a (by omega : 0<N)).trans_lt fit
  have p := prep_exec ha
  have g : gcd.Exec (store (prepared a N)) (store (gcdState a N)) (Gcd.price N.size a N) :=
    gcd_exec (ha.trans fit) fit _ rfl rfl
  have c : classify.Exec (store (gcdState a N)) (store (classified a N)) (Classify.price N.size) :=
    class_exec hg fit (big.trans fit) _ rfl rfl rfl rfl
  have b := branch_exec big ha
  have d := clean_exec a N
  apply Mod.Mount.hide_exec (P:=inner)
  rw [←fill,←fill]
  refine (p.seq (g.seq (c.seq (b.seq d)))).mono ?_
  unfold stepPrice Classify.price branchPrice
  omega

def price (w : Nat) : Nat := 1000*(w+1)^3

theorem price_le {a N : Nat} (ha : a<N) : 2*stepPrice N a≤price N.size := by
  have g := Gcd.price_bits N.size a N (Nat.size_le_size ha.le)
  have j := Mod.Inv.price_le N.size
  have m : 2*(if a.gcd N=1 then Mod.Inv.price N.size else 0)≤512*(N.size+1)^3 := by
    split
    · exact j
    · omega
  have tail : 64*N.size+200≤296*(N.size+1)^3 := by
    ring_nf
    omega
  unfold stepPrice price
  omega

theorem exec {N a : Nat} (big : 1<N) (ha : a<N) :
    block.Exec (bank (term (a:ℤ)) (term (N:ℤ)) [])
      (bank (term (a:ℤ)) (term (N:ℤ)) (result N a)) (1000*(N.size+1)^3) :=
  (exec_exact big ha).mono (by have h := price_le ha; unfold price at h; omega)

theorem paid {N a : Nat} (big : 1<N) (ha : a<N) :
    block.Paid (bank (term (a:ℤ)) (term (N:ℤ)) [])
      (bank (term (a:ℤ)) (term (N:ℤ)) (result N a)) (1000*(N.size+1)^3) := by
  intro p stream
  exact (((exec_exact big ha).toMachine block.stopped p stream).mono (price_le ha)).halts (by simp [compile,enter])

theorem proper_iff {N a : Nat} (big : 1<N) :
    (a.gcd N≠1 ∧ a.gcd N≠N) ↔ 1<a.gcd N ∧ a.gcd N<N ∧ a.gcd N∣N := by
  have pos := Nat.gcd_pos_of_pos_right a (by omega : 0<N)
  have hn := Nat.gcd_le_right a (by omega : 0<N)
  constructor
  · intro h
    exact ⟨by omega,by omega,Nat.gcd_dvd_right a N⟩
  · intro h
    omega

end BitTape.Order.Guard
#print axioms BitTape.Order.Guard.paid
