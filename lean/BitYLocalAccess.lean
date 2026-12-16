module

public import BitYPickLoop
public import BitYCarriedPrepared

@[expose] public section

/-! Pass the selector bound through the compiler's proof-erased
representations. Determinism connects a cost receipt for the output
shape to the existing value theorem on the original dependent code. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}

def Select (K : ℕ) (x : T) :=
  ∃ s : ℕ, x.left = num s ∧ ∀ i < s, ∃ v, Call x.right.left (num i) v K

def Built (K : ℕ) (x : T) := x=.nil ∨ ∃ t, x=.pair t .nil ∧ Select K t

theorem Select.mono (h : Select K x) (le : K ≤ H) : Select H x := by
  obtain ⟨s,eq,ask⟩ := h
  refine ⟨s,eq,fun i hi => ?_⟩
  obtain ⟨v,p⟩ := ask i hi
  exact ⟨v,p.mono le⟩

theorem Built.mono (h : Built K x) (le : K ≤ H) : Built H x := by
  rcases h with rfl | ⟨a,rfl,ha⟩
  · exact .inl rfl
  · exact .inr ⟨_,rfl,ha.mono le⟩

theorem unique (h : Within a ρ x i) (t : Eval a ρ y) : x = y := by
  exact (BitYVisits.unique (BitYVisits.reached h.value) (BitYVisits.reached t)).1

theorem applied (h : Call f x y i) (q : Apply f x z) : y = z :=
  unique (h.run (Within.literal (ρ:=.nil)) .literal) (q.run .literal .literal)

theorem num_inj (h : num n = num m) : n = m := by
  have a := BitYPre.eq_apply (Within.literal (ρ:=.nil) (y:=num n)) (Within.literal (y:=num m))
  have b := BitYPre.eq_apply (Within.literal (ρ:=.nil) (y:=num m)) (Within.literal (y:=num m))
  rw [h] at a
  have t := unique a b.value
  by_contra neq
  rw [decide_eq_false neq,decide_eq_true (Eq.refl m)] at t
  contradiction

theorem word_unique (h : RL RB bits x) : x = .bits bits := by
  induction bits generalizing x with
  | nil => exact h
  | cons b bits ih =>
    obtain ⟨a,t,rfl,rfl,z⟩ := h
    rw [ih z]; rfl

abbrev Priced (D : ℤ) (q K : ℕ) : Rel (Code D q) := fun c x =>
  RTable D q c x ∧ ∀ i : Fin c.size, ∃ v, Call x.right.left (num i.val) v K ∧
    RModularRoot D q (c.pick i) v

theorem price {c : Code D q} (h : Select K x) (r : RTable D q c x) : Priced D q K c x := by
  obtain ⟨s,eq,ask⟩ := h
  have e : s = c.size := num_inj (eq.symm.trans r.1)
  subst s
  refine ⟨r,fun i => ?_⟩
  obtain ⟨v,p⟩ := ask _ i.isLt
  obtain ⟨y,ev,ry⟩ := r.2.1 i (num i.val) rfl
  exact ⟨y,applied p ev ▸ p,ry⟩

theorem priced {c : Option (Code D q)} (h : Built K x) (r : RO (RTable D q) c x) :
    RO (Priced D q K) c x := by
  cases c with
  | none => exact r
  | some c =>
    obtain ⟨v,rfl,hv⟩ := r
    rcases h with h | ⟨a,eq,ha⟩
    · contradiction
    · cases eq; exact ⟨_,rfl,price ha hv⟩

noncomputable def oneCode := YPrograms.code.KalaiLocalRootProgram.prepare
noncomputable def oneBody := (T.right^[7]) oneCode
theorem one_eq : oneCode = curry 7 oneBody := rfl

noncomputable def oneEnv (D : ℤ) (p e b n : ℕ) (bits : List Bool) (ρ : T) :=
  put [num p,.nil,integer D,num e,num b,num n,.bits bits] (curry 7 oneBody) ρ

def Work (D : ℤ) (p e b n K H : ℕ) :=
  ∀ bits ρ, ∃ x y, Within oneBody (oneEnv D p e b n bits ρ) (.pair x y) H ∧ Built K x

def single (p e : ℕ) (hp : p.Prime) (D : ℤ) (b n : ℕ) (bits : List Bool) :=
  @prepare p ⟨hp⟩ D e b n bits

noncomputable def oneCall (D : ℤ) (p e b n : ℕ) (bits : List Bool) :=
  T.app (.app (.app (.app (.app (.app (.app oneCode (.literal (num p))) (.literal .nil))
    (.literal (integer D))) (.literal (num e))) (.literal (num b))) (.literal (num n))) (.literal (.bits bits))

theorem one_value (hp : p.Prime) (D : ℤ) (e b n : ℕ) (bits : List Bool) (ρ : T) :
    Realizes (RP (RO (RTable D (p^e))) (RL RB)) (single p e hp D b n bits) (oneCall D p e b n bits) ρ := by
  have h := (YPrograms.correct.KalaiLocalRootProgram.prepare ρ).app (nat_literal ρ p)
  have u := (h.app (erased (⟨hp⟩ : Fact p.Prime) ρ)).app (int_literal ρ D)
  have v := ((u.app (nat_literal ρ e)).app (nat_literal ρ b)).app (nat_literal ρ n)
  exact v.app ⟨_,.literal,bool_bits bits⟩

theorem work (hp : p.Prime) (h : Work D p e b n K H) (bits : List Bool) (ρ : T) :
    let r := single p e hp D b n bits
    ∃ x, Within oneBody (oneEnv D p e b n bits ρ) (.pair x (.bits r.2)) H ∧
      RO (Priced D (p^e) K) r.1 x := by
  intro r
  obtain ⟨x,y,c,t⟩ := h bits ρ
  obtain ⟨_,v,_,_,rfl,rx,ry⟩ := one_value hp D e b n bits ρ
  have a : Within (oneCall D p e b n bits) ρ (.pair x y) (H+30) := by
    unfold oneCall
    rw [one_eq]
    exact (Within.app (.app (.app (.app (.app (.app (.app .lam .literal .lam) .literal .lam)
      .literal .lam) .literal .lam) .literal .lam) .literal .lam) .literal c).mono (by omega)
  cases unique a v
  exact ⟨x,word_unique ry ▸ c,priced t rx⟩

end BitYLocal
#print axioms BitYLocal.work
