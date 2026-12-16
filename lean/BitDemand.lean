module

public import BitTimedAttempt

@[expose] public section

/-! A positive price is exposed before a deterministic instruction runs or
a coin is read. Both successor states are suspensions. The state inspected
by the existing interpreter contains no eagerly computed successor. -/
namespace BitDemand
open BitEpochCostCutoff
set_option autoImplicit false
set_option maxHeartbeats 550000

inductive Plan (α : Type) where
  | stop (answer : Option α)
  | pay (extra : ℕ) (resume : Unit → Plan α)
  | draw (extra : ℕ) (resume : Bool → Plan α)

variable {α β : Type}

def Plan.thenDo (k : α → Plan β) : Plan α → Plan β
  | .stop none => .stop none
  | .stop (some v) => k v
  | .pay e t => .pay e (fun u => (t u).thenDo k)
  | .draw e t => .draw e (fun b => (t b).thenDo k)

abbrev State (α : Type) := Unit → Plan α

def step (s : State α) : Instruction (State α) α :=
  match s () with
  | .stop v => .halt v
  | .pay e t => .work e t
  | .draw e t => .fair e (fun _ => t false) (fun _ => t true)

/-- A completed path includes the exact residual stream. Earlier failure
or exhaustion has no derivation with a successful answer. -/
inductive Done : Plan α → List Bool → α → List Bool → ℕ → Prop where
  | ret (v : α) (w : List Bool) : Done (.stop (some v)) w v w 0
  | pay {t : State α} {w z : List Bool} {v : α} {c : ℕ} (e : ℕ)
      (h : Done (t ()) w v z c) : Done (.pay e t) w v z (e+1+c)
  | draw {t : Bool → Plan α} {w z : List Bool} {v : α} {c : ℕ} (e : ℕ) (b : Bool)
      (h : Done (t b) w v z c) : Done (.draw e t) (b::w) v z (e+1+c)

variable {p : Plan α} {w y z : List Bool} {v : α} {r : β} {c d : ℕ}

theorem Done.chain {k : α → Plan β} (h : Done p w v y c)
    (g : Done (k v) y r z d) : Done (p.thenDo k) w r z (c+d) := by
  induction h with
  | ret => simpa only [Plan.thenDo,Nat.zero_add] using g
  | pay e _ ih =>
    rw [Plan.thenDo,Nat.add_assoc]
    exact .pay e (ih g)
  | draw e b _ ih =>
    rw [Plan.thenDo,Nat.add_assoc]
    exact .draw e b (ih g)

theorem Done.tail (h : Done p w v z c) : ∃ u, w = u ++ z ∧ u.length ≤ c := by
  induction h with
  | ret => exact ⟨[],rfl,le_rfl⟩
  | pay e _ ih =>
    obtain ⟨u,rfl,le⟩ := ih
    exact ⟨u,rfl,by omega⟩
  | draw e b _ ih =>
    obtain ⟨u,rfl,le⟩ := ih
    exact ⟨b::u,rfl,by rw [List.length_cons]; omega⟩

theorem Done.append (h : Done p w v z c) (u : List Bool) : Done p (w++u) v (z++u) c := by
  induction h with
  | ret => exact .ret _ _
  | pay e _ ih => exact .pay e ih
  | draw e b _ ih => exact .draw e b ih

/-- Successful finite witnesses compile to the original charged reader.
The step bound and budget may be different. -/
theorem Done.execute (h : Done p w v z c) (s : State α) (same : s () = p)
    (fuel budget : ℕ) (steps : c ≤ fuel) (fits : c ≤ budget) :
    run step fuel budget s w = ⟨c,w.length-z.length,some v⟩ := by
  induction h generalizing s fuel budget with
  | ret => cases fuel <;> simp only [run,step,same,Nat.sub_self]
  | @pay t w z v c e _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have ok : e+1 ≤ budget := by omega
      simp only [run,step,same,ite_eq_left ok]
      rw [ih t rfl f (budget-(e+1)) (by omega) (by omega)]
  | @draw t w z v c e b h ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have ok : e+1 ≤ budget := by omega
      have sub : z.length ≤ w.length := by
        obtain ⟨u,rfl,_⟩ := h.tail
        simp
      have count : 1+(w.length-z.length)=(b::w).length-z.length := by
        rw [List.length_cons]; omega
      have choose : (if b then (fun _ : Unit => t true) else (fun _ : Unit => t false)) =
          (fun _ : Unit => t b) := by cases b <;> rfl
      simp only [run,step,same,ite_eq_left ok,choose]
      rw [ih (fun _ => t b) rfl f (budget-(e+1)) (by omega) (by omega)]
      exact congrArg (fun n => Bill.mk (e+1+c) n (some v)) count

theorem Done.cut (h : Done p w v z c) (f : ℕ) :
    (run step f f (fun _ => p) w).result = if c ≤ f then some v else none := by
  let L := c+f
  have a : f ≤ L := Nat.le_add_left _ _
  have b : c ≤ L := Nat.le_add_right _ _
  rw [BitTimedAttempt.fuel_eq step f L f _ _ le_rfl a,
    BitTimedAttempt.first_result step L f L _ _ a,h.execute _ rfl L L b b]

end BitDemand
set_option linter.hashCommand false in
#print axioms BitDemand.Done.cut
