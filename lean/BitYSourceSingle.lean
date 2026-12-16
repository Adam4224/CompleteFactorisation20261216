module

public import BitYSourceStart
public import BitYScreenReportPaid

@[expose] public section

/-! The private source callback is a pure 13-argument closure.
At a launch all three quota registers and the actual nesting of
descendant frames are charged before making the uniform estimate. -/
namespace BitYSource.Start
open BitXCode BitYCost
open BitXCode (index)
open BitYPublic (RReply RWord)
open BitYProbeCount (frame)
open BitYPrivate (frameN lamN)
open BitYSetup.Field.Guard (Input tree)
open BitYBackend (Rate Cost)
open BitPrivateRecursiveInput (Schedule)
open BitPrivateTopInput (Params slope)
open BitYPre (size_apply indexed)
open BitYFlagGates (slopeCost)
open MainRoutedSchedule (route)
open BitPrivateSinglePrime (slot)
open BitYSource.Forms (region header header_run divider slope_run)
open BitYSource.Rank.Region (overhead scale outerCount outer_call invoke)
open BitYSource.Climb (Support toll amount)
open BitYSource.Frame (ResultBound)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000
noncomputable section

variable {N p i j k l n W M D : ℕ} {P A B ρ x y z t v u w η : T} {on : Prop} {s : Input}
  {bad : ℤ} {bits : List Bool} {top : Fin 5→Params} {S : Schedule} {b : Fin 5}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {fee : ReportFee}

def program (B : T) := T.app (.lam (branch B)) (Choose.pick (index 10) (index 1))

def state (B : T) (N : ℕ) (s : Input) (bad : ℤ) (u v : T) (p : ℕ) (bits : List Bool)
    (x y ρ : T) :=
  frameN (program B)
    [x,y,num N,num s.Q,num s.r,u,v,num s.n,s.v,tree s.xs,integer bad,num p,.bits bits] ρ

def price (D N M W : ℕ) (top : Fin 5→Params) (S : Schedule) (b : Fin 5) :=
  Choose.cost N.size + 135 + charge D N M W top S b

theorem receipt (reader : ReportSpec B fee) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (one : s.N=1) (r : RTable top u) (rs : RSchedule S v) (cost : on → Point.Model fee D)
    (good : on → Ready rh grh N s bad top S u v M W) (pos : on → p.Prime ∧ p≤N)
    (bits : List Bool) (x y ρ : T) :
    ResultBound on (program B) (state B N s bad u v p bits x y ρ)
      (single rh grh N s.Q s.r top S s.f s.xs bad p bits)
      (price D N M W top S (slot N p)) := by
  let e := state B N s bad u v p bits x y ρ
  have sel := Choose.pick_run (indexed 10 (ρ:=e) (x:=num N) rfl)
    (indexed 1 (ρ:=e) (x:=num p) rfl)
    (le_max_left N.size p.size) (le_max_right N.size p.size)
  obtain ⟨out,i,go,ok,bd⟩ := start reader rh grh one r rs cost good pos (slot N p) bits x y ρ
  refine ⟨_,_,Within.app .lam sel go,ok,fun paid=>?_⟩
  have a := bd paid
  rw [max_eq_left (Nat.size_le_size (pos paid).2)]
  unfold price
  omega

end
end BitYSource.Start

namespace BitYSource
open BitXCode BitYCost BitYPublic
open BitYProbeCount (input_eq)
open BitYPrivate (lamN frameN)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000
noncomputable section

def singleBody := Start.program BitYScreenReport.body
def singleCode := lamN 13 singleBody

def singleClosure (N Q r n : ℕ) (u v g t : T) (bad : ℤ) (ρ : T) :=
  T.pair singleBody.lam (frameN (lamN 2 singleBody)
    [.nil,.nil,num N,num Q,num r,u,v,num n,g,t,integer bad] ρ)

theorem single_rule (ρ : T) : Realizes SingleRule (@single) singleCode ρ := by
  apply Realizes.lam
  intro rh x _
  apply Realizes.lam
  intro grh y _
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro Q _ rfl
  apply Realizes.lam
  rintro r _ rfl
  apply Realizes.lam
  intro top u table
  apply Realizes.lam
  intro S v schedule
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro f g hf
  apply Realizes.lam
  intro xs t ht
  apply Realizes.lam
  rintro bad _ rfl
  apply Realizes.lam
  rintro p _ rfl
  apply Realizes.lam
  intro bits b hb
  obtain rfl := input_eq hb
  obtain ⟨s,one,q,h,d,same,eq,_⟩ := Forms.make (N:=N) (bad:=bad) (on:=False)
    (M:=0) (Q:=Q) (r:=r) hf ht False.elim
  simp only [BitYSetup.Field.Guard.input,T.pair.injEq] at eq
  obtain ⟨_,_,_,_,e₁,e₂⟩ := eq
  obtain ⟨_,_,ev,ok,_⟩ := Start.receipt (N:=N) (bad:=bad) (on:=False) (D:=0)
    (M:=0) (W:=0) (p:=p) BitYScreenReport.spec rh grh one table schedule
    False.elim False.elim False.elim bits x y ρ
  rw [←same rh grh top S] at ok
  unfold Start.state at ev
  rw [q,h,d,e₁,e₂] at ev
  exact ⟨_,ev.value,ok⟩

end
end BitYSource
set_option linter.hashCommand false in
#print axioms BitYSource.single_rule
