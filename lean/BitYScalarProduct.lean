module

public import BitYScalarArithmetic
public import BitYPreCoeff
public import BitXCodeFinsetFilter

@[expose] public section

/-! Read each selected scalar and reduce the running product modulo the
input modulus. The list and the unused endpoint fields are shared. -/
namespace BitYScalar
open BitXCode BitYCost BitYPre BitYFeasible
open PrivateChronological (Row)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

def ScalarRow (N : ℕ) : Rel (Row N) := fun x v => RZ N x.scalar v.right.left

def scalarProduct {N : ℕ} (rows : List (ℕ×Row N)) :=
  (rows.map fun p => p.2.scalar).prod

def productLoop : T :=
  .branch .arg (.snd .outer)
    (.app (.app (.app zmodMulCode (.fst .outer)) (.fst (.snd (.snd (.fst .arg)))))
      (.app .self (.snd .arg)))

def productEnv (N : ℕ) (v : T) :=
  T.pair v (.pair productLoop (.pair (num N) (residue N 1)))

def productUnit (N : ℕ) := residueBasicCost N.size+60

theorem product_counted {N : ℕ} (pos : 0<N) {rows : List (ℕ×Row N)} {v : T}
    (h : RL (RP RN (ScalarRow N)) rows v) :
    Within productLoop (productEnv N v) (residue N (scalarProduct rows))
      (rows.length*productUnit N+8) := by
  induction rows generalizing v with
  | nil =>
    change v=.nil at h
    subst v
    exact (Within.no Within.arg Within.outer.right).mono (by simp)
  | cons x xs ih =>
    obtain ⟨row,tail,rfl,hr,ht⟩ := h
    obtain ⟨u,p,rfl,hu,hp⟩ := hr
    let env := productEnv N (.pair (.pair u p) tail)
    have get : Within (.fst (.snd (.snd (.fst .arg)))) env p.right.left 6 :=
      Within.arg.left.right.snd.fst
    change p.right.left=residue N x.2.scalar at hp
    rw [hp] at get
    have nx := Within.app Within.self
      (Within.arg.right : Within (.snd .arg) env tail 3) (ih ht)
    have mul := mod_mul_counted pos (Within.outer.left : Within (.fst .outer) env (num N) 4) get nx
    exact (Within.yes Within.arg mul).mono (by
      rw [List.length_cons,Nat.succ_mul]
      unfold productUnit
      omega)

theorem length_counted {X : Type*} {R : Rel X} {xs : List X} {v : T} {m : ℕ}
    (r : RL R xs v) (hm : xs.length.size≤m) (ρ : T) :
    Within sizeOfListBody (.pair v (.pair sizeOfListBody ρ)) (num xs.length)
      (xs.length*(15*m+18)+4) := by
  induction xs generalizing v with
  | nil =>
    change v=.nil at r
    subst v
    rw [List.length_nil,num_zero,Nat.zero_mul,zero_add]
    unfold sizeOfListBody
    exact Within.no Within.arg Within.literal
  | cons x xs ih =>
    obtain ⟨a,t,rfl,_,rt⟩ := r
    have le : xs.length.size≤m := (Nat.size_le_size (by simp)).trans hm
    let env := T.pair (.pair a t) (.pair sizeOfListBody ρ)
    have tail := Within.app Within.self (Within.arg.right : Within (.snd .arg) env t 3) (ih rt le)
    refine (Within.yes (a:=.literal .nil) Within.arg (succ_apply tail)).mono ?_
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega

variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem mul_fast {a b : ∀s, ZMod (n s)}
    (pos : ∀s, 0<n s) (hn : Num e w n)
    (ha : Fast e w (fun s => residue (n s) (a s))) (hb : Fast e w (fun s => residue (n s) (b s))) :
    Fast e w (fun s => residue (n s) (a s*b s)) := by
  obtain ⟨pn,_,cn,en⟩ := hn.fast
  obtain ⟨pa,_,ca,ea⟩ := ha
  obtain ⟨pb,_,cb,eb⟩ := hb
  have fee := ((Small.const (w:=w) 700).mul ((hn.width.add (.const 1)).pow 2)).add (.const 24)
  refine ⟨.app (.app (.app zmodMulCode pn) pa) pb,_,((cn.add ca).add cb).add fee,?_⟩
  intro s ρ
  simpa only [residueBasicCost,Nat.add_assoc] using mod_mul_counted (pos s) (en s ρ) (ea s ρ) (eb s ρ)

theorem nat_cast_fast {a : S → ℕ} (pos : ∀s, 0<n s) (hn : Num e w n) (ha : Num e w a) :
    Fast e w (fun s => residue (n s) (a s : ZMod (n s))) := by
  apply (ha.remainder hn).fast.output_eq
  intro s
  letI : NeZero (n s) := ⟨(pos s).ne'⟩
  rw [residue_pos (pos s),ZMod.val_natCast]

end BitYScalar

#print axioms BitYScalar.product_counted
#print axioms BitYScalar.length_counted
