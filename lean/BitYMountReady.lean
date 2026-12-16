module

public import BitYMountStart
public import BitYSlotContract
public import BitYProbeCountReady

@[expose] public section

noncomputable section
namespace BitYMount
open BitXCode BitYCost BitYPrivate BitYScreen
open BitXCode (index)
open BitYPre (indexed)
open BitReachedDescentCharge (perLaunchBudget)
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable {k N n Q r d L : ℕ} {ρ η x y z t u v g l h f b core : T}

open BitYSlotControl (Ready Start Serves Spent)
open MainPrivateScreenScan (bumpRow zeroCounts Counts)
variable {p : Plan} {c : Counts} {A B P R : ℕ}

theorem counts_eq {m n : ℕ} (h : num m=num n) : m=n := by
  have a := BitYPre.eq_apply (Within.literal (ρ:=.nil) (y:=num m)) (Within.literal (y:=num n))
  have b := BitYPre.eq_apply (Within.literal (ρ:=.nil) (y:=num n)) (Within.literal (y:=num n))
  rw [h] at a
  have t := BitYProbeCount.evaluation_unique a.value b.value
  by_contra neq
  rw [decide_eq_false neq,decide_eq_true (Eq.refl n)] at t
  contradiction

theorem raised (h : Funded p c t) : Funded p (bumpRow c) (BitYSource.raised t c.rows) :=
  ⟨h.legal,h.visits,h.launches,rfl⟩

theorem spent (h : Settled p z B) : Spent (credit p) z B := by
  rcases h with (rfl|⟨reason,bits,rfl⟩)|⟨v,c,f,le,r⟩
  · exact .empty
  · exact .halt
  rcases r with rfl|⟨w,rfl⟩|⟨r,w,rfl⟩|⟨r,w,rfl⟩
  · exact .empty
  · exact .drop ⟨c,f,rfl⟩ le
  · exact .keep ⟨bumpRow c,raised f,rfl⟩ le
  · exact .halt

theorem zero (p : Plan) (ρ : T) :
    credit p (.pair (.pair (num 0).literal ρ) (.pair (num 0) (.pair (num 0) .nil))) p.init := by
  refine ⟨zeroCounts,⟨⟨fun _ => Nat.zero_le _,Nat.zero_le _⟩,?_,rfl,rfl⟩,rfl⟩
  intro i
  exact (Call.body Within.literal).mono (by decide)

def ServesSlot (p : Plan) (y : T) (L : ℕ) :=
  ∀ b : ℕ, ∃ g l ρ, Gate p g ∧ BitYSource.Source p.N l p.launch ∧
    Call y (num b) (slot p g l ρ) L

theorem start (mount : ServesSlot p y A) :
    Start y p.N p.caps.rows (A+p.overhead+2) p.init := by
  refine ⟨credit p,⟨?_,?_⟩,zero p⟩
  · rintro t _ ⟨c,h,rfl⟩
    exact ⟨c.rows,h.rows⟩
  rintro t P ⟨c,h,rfl⟩ ⟨m,eq,room⟩ b a pos fit cop w
  have same := counts_eq (eq.symm.trans h.rows)
  subst m
  obtain ⟨g,l,ρ,gate,source,call⟩ := mount b
  obtain ⟨z,i,B,pay,res,le⟩ := slot_cost pos fit cop gate source h room ρ w
  let f := frameN (lamN 3 slotBody) [num p.N,.nil,p.cap,g,l] ρ
  let t₀ := T.pair slotBody.lam (link t (lamN 2 slotBody) f)
  let a₀ := T.pair slotBody (link (num a) slotBody.lam (link t (lamN 2 slotBody) f))
  exact ⟨z,A+1+1+i,B,⟨_,t₀,a₀,A,1,1,i,call,Call.body .lam,Call.body .lam,Call.body pay,le_rfl⟩,
    spent res,by omega⟩
end BitYMount
#print axioms BitYMount.start
