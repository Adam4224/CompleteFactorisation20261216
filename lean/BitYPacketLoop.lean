module

public import BitYPacketStep

@[expose] public section

/-! A linear bound in the number of requests, with the predecessor
cost of each delayed handler included. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

open BitYDelayed (smaller delay)
open BitYDelayCost (Prepare)

def Paced (f : T) (A : ℕ) : Prop :=
  ∀ w, ∃ y, Call f (.bits w) y A ∧ Reply y

noncomputable def fn (f ρ : T) :=
  T.pair (curry 2 step) (put [f] handler ρ)

def Served (p : T) (d K : ℕ) : Prop :=
  ∃ v, Call p .nil v d ∧ Paced v K

theorem invoke {f ρ cap p : T} {n k i : ℕ}
    (prep : Prepare smaller (num n) (fn f ρ) cap p i)
    (work : ∀ w, Reads step (ctx4 f n p w ρ) k) :
    Served (delay smaller (num n) (fn f ρ) cap) (i+17) k := by
  refine ⟨_,(BitYDelayCost.head prep (Call.body .lam) (Call.body .lam)).mono (by omega),?_⟩
  intro w
  obtain ⟨y,h,v⟩ := work w
  exact ⟨y,Call.body h,v⟩

theorem iterate {f p ρ : T} {n A d K : ℕ} (read : Paced f A) (prior : Served p d K)
    (w : List Bool) :
    Reads loop (atLoop f n p w ρ) (A+d+K+3100) := by
  obtain ⟨v,cost,tag⟩ := read w
  let e := atLoop f n p w ρ
  have first : Reads getOne e (14+4+A+1) :=
    ⟨v,cost.run (idx 6 f (env:=e) rfl) (idx 1 (.bits w) (env:=e) rfl),tag⟩
  obtain ⟨u,call,more⟩ := prior
  refine Reads.mono (route (b:=joinAux) (c:=rest) (j:=d+K+40) (k:=1500) first ?_ (fun _ _ => joinAux_cost _)) (by omega)
  intro z t
  let g := frame joinAux rest (.pair (.tag 1) z) (.bits t) e
  obtain ⟨y,h,r⟩ := more t
  have x := idx 4 p (env:=g) rfl
  have q := idx 1 (.bits t) (env:=g) rfl
  have v : Within (.app (.lam (.app .arg (.literal .nil))) (index 4)) g u (1+10+(2+1+d+1)+1) :=
    Within.app .lam x (call.run .arg .literal)
  exact ⟨y,(h.run v q).mono (by omega),r⟩

def bill (A b n : ℕ) := n*(A+30*b+4000)+500

theorem delayed {f : T} {A : ℕ} (read : Paced f A) (ρ cap : T) (b n : ℕ) (le : n ≤ b) :
    Served (delay smaller (num n) (fn f ρ) cap) (15*b+23+17) (bill A b n) := by
  induction n with
  | zero =>
    have p : Prepare smaller (num 0) (fn f ρ) cap .nil (15*b+23) := by
      rw [num_zero]
      exact fun q => (BitYDelayCost.stop _ _ _ q).mono (by omega)
    exact invoke p (fun w => (base f .nil w ρ).mono (by unfold bill; omega))
  | succ n ih =>
    have h := ih (by omega)
    have t : (n+1).size ≤ b := (Nat.size_le.mpr Nat.lt_two_pow_self).trans le
    have p : Prepare smaller (num (n+1)) (fn f ρ) cap (delay smaller (num n) (fn f ρ) cap)
        (15*b+23) := fun q => (BitYDelayCost.number n _ _ q).mono (by omega)
    exact invoke p (fun w => (more (iterate (ρ:=ρ) (n:=n) read h w)).mono
      (by unfold bill; rw [Nat.succ_mul n (A+30*b+4000)]; omega))

end
end BitYReaders
#print axioms BitYReaders.delayed
