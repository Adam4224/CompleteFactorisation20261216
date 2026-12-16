module

public import BitYScreenDispatch
public import BitYArithmeticEuclid

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open BitYPre (indexed add_apply lt_apply le_apply)
open MainPrivateScreenScan (bumpVisit bumpLaunch zeroCounts)
open MainPrivateScreenReports (launchable)
open BitPrivateBandTest (ready passes)
variable {p : Plan} {c : Counts} {x y z l g r e cap : T} {P B K m n : ℕ}

open BitYArithmetic (gcdCost gcdStepCost)
def checkPrice (n : ℕ) := (n.size+n.size+1)*gcdStepCost n.size+400
theorem coprime (fit : a≤N) (cop : a.Coprime N)
    (l : Within (index 1) ρ (num a) 4) (r : Within (index 7) ρ (num N) 16) :
    Within ((YPrograms.code.Nat.instDecidableCoprime.app (index 1)).app (index 7)) ρ
      (.bit true) (checkPrice N) := by
  let e := frameN YPrograms.code.Nat.instDecidableCoprime.right.right [num a,num N] ρ
  have g : Within ((gcdCode.app (index 1)).app (index 0)) e (num (a.gcd N)) (4+2+gcdCost a N) := by
    obtain ⟨_,s,u⟩ := indexed 1 (ρ:=e) (x:=num a) rfl
    obtain ⟨_,t,v⟩ := indexed 0 (ρ:=e) (x:=num N) rfl
    exact Within.mono (BitYArithmetic.gcd_counted u v) (by omega)
  have h := BitYPre.eq_apply g (Within.literal (y:=num 1))
  rw [decide_eq_true (show a.gcd N = 1 from cop)] at h
  have cost : gcdCost a N ≤ (N.size+N.size+1)*gcdStepCost N.size+20 := by
    have := Nat.size_le_size fit
    unfold gcdCost gcdStepCost
    gcongr <;> omega
  exact (Within.app (.app .lam l .lam) r (.app (.app .lam h .lam) .literal Within.outer.left)).mono
    (by unfold checkPrice; rw [show Nat.size 1=1 by decide]; omega)

def Plan.overhead (p : Plan) := p.fee 5+extra p p.caps.rows+checkPrice p.N+34000

theorem slot_cost (pos : 0<a) (fit : a≤p.N) (cop : a.Coprime p.N)
    (gate : Gate p g) (source : BitYSource.Source p.N l p.launch) (f : Funded p c t)
    (room : c.rows < p.caps.rows) (ρ : T) (ts : List Bool) :
    Closed p slotBody (slotEnv p a g l t ρ ts) (p.overhead+p.budget c) := by
  let h := slotEnv p a g l t ρ ts
  obtain ⟨out,I,M,d,settled,left⟩ := slots_cost pos fit cop gate source f ρ ts
  have x := indexed 1 (ρ:=h) (x:=num a) rfl
  have y := indexed 7 (ρ:=h) (x:=num p.N) rfl
  have ok := coprime fit cop x y
  have test := lt_apply (Within.literal (y:=num 0)) x
  rw [decide_eq_true pos,Nat.size_zero] at test
  exact ⟨out,_,M,ok.yes (BitYPre.choose_apply test .lam .lam (Call.body d)),settled,by
    have := Nat.size_le_size room.le
    unfold Plan.overhead
    unfold extra at *
    omega⟩
end BitYScreen
#print axioms BitYScreen.slot_cost
