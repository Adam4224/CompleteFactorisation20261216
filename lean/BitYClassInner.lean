module

public import BitYClassRetry
public import BitYClassBind

@[expose] public section

/-! Bind and retry below a rectangle. A successful factored draw carries
the list invariant required by subsequent draws and the arithmetic kernel. -/
namespace BitYClassInner
open BitXCode BitYCost BitYSeedBuild
open BitYSparseCode hiding fee
open BitXCode (index)
open BitYClassRetry (loop cursor again once fee)
open BitYDelayed (smaller)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
variable {f ρ p q x u v w z t g : T} {n i j k K : ℕ} {P : T → Prop}

def Ok (P : T → Prop) (u : T) := u=.nil ∨ ∃ a, u=.pair a .nil ∧ P a

def Draw (P : T → Prop) (f : T) (K : ℕ) :=
  ∀ b : List Bool, ∃ u, ∃ w : List Bool, Call f (.bits b) (.pair u (.bits w)) K ∧ Ok P u

def Made (P : T → Prop) (p ρ : T) (K : ℕ) :=
  ∃ f, Within p ρ f K ∧ Draw P f K

def Job (p ρ : T) (K : ℕ) :=
  ∃ f, Within p ρ f K ∧ ∀ b : List Bool, ∃ y, Call f (.bits b) y K

theorem next {r : T} (tryIt : Call f x (.pair u w) i) (opt : Ok P u)
    (table : Call t .nil r j) (tail : Call r w z k) (ρ : T) :
    (u=.nil ∧ Call (again f ρ n t) x z (i+j+k+500)) ∨
    Call (again f ρ n t) x (.pair u w) (i+j+k+500) := by
  have a := @BitYClassRetry.apply_known _ _ _ _ tryIt
  have b := @BitYClassRetry.apply_known _ _ _ _ table
  have d := @BitYClassRetry.apply_known _ _ _ _ tail
  rcases opt with rfl|⟨s,rfl,_⟩
  · have c := within_eval% once at (T.pair x (again f ρ n t)) using [a,b,d]
    exact Or.inl ⟨rfl,Call.body (c.mono (by omega))⟩
  · have c := within_eval% once at (T.pair x (again f ρ n t)) using [a,b,d]
    exact Or.inr (Call.body (c.mono (by omega)))

theorem repeated (h : Draw P f K) (ρ cap : T) (n : ℕ) :
    Draw P (cursor f ρ cap n) (fee K n) := by
  induction n with
  | zero =>
    intro b
    exact ⟨.nil,b,(BitYClassRetry.at_empty f ρ _).mono (by simp [fee]),Or.inl rfl⟩
  | succ n ih =>
    intro b
    obtain ⟨u,w,a,e⟩ := h b
    obtain ⟨z,t,r,ok⟩ := ih w
    have le : K+(30*n.size+600)+fee K n+500 ≤ fee K (n+1) := by
      have d := Nat.size_le_size (show n ≤ n+1 by omega)
      have s := Nat.mul_le_mul_left n (show K+30*n.size+1100 ≤ K+30*(n+1).size+1100 by omega)
      unfold fee
      rw [Nat.succ_mul n (K+30*(n+1).size+1100)]
      omega
    rcases next (n:=n) a e (BitYClassRetry.read f ρ cap n) r ρ with ⟨_,p⟩|p
    · exact ⟨z,t,p.mono le,ok⟩
    · exact ⟨u,w,p.mono le,e⟩

def retryCost (K n : ℕ) := K+30*n.size+700+fee K n

theorem retry (h : Made P p ρ K) (a : Within q ρ (num n) j) :
    Made P ((loop.lam.lam.app p).app q) ρ (j+retryCost K n) := by
  obtain ⟨f,d,run⟩ := h
  let e := push (num n) loop (push f loop.lam ρ)
  have m := BitYClassRetry.make (idx 0 (num n) (env:=e) rfl) (idx 1 f (env:=e) rfl)
  refine ⟨_,(Within.app (.app .lam d .lam) a m).mono (by unfold retryCost; omega),?_⟩
  intro b
  obtain ⟨u,t,r,ok⟩ := repeated run e (BitYDelayCost.closure smaller (num n) e) n b
  exact ⟨u,t,r.mono (by unfold retryCost; omega),ok⟩

noncomputable def chain (p q : T) := ((BitYClassBind.body.lam.lam.lam.app p).app q.lam)

theorem bind (h : Made P p ρ i) (k : ∀ a, P a → Job q (push a q ρ) j) :
    Job (chain p q) ρ (i+j+j+400) := by
  obtain ⟨f,d,run⟩ := h
  have g := BitYClassBind.start d (Within.lam (p:=q))
  refine ⟨_,g.mono (by omega),?_⟩
  intro b
  obtain ⟨u,t,c,o⟩ := run b
  rcases o with rfl|⟨a,rfl,p⟩
  · exact ⟨_,(BitYClassBind.stop c (.pair q ρ) ρ).mono (by omega)⟩
  · obtain ⟨v,r,n⟩ := k a p
    obtain ⟨y,l⟩ := n t
    exact ⟨y,(BitYClassBind.success c (Call.body r) l ρ).mono (by omega)⟩

end
end BitYClassInner
#print axioms BitYClassInner.bind
#print axioms BitYClassInner.retry
