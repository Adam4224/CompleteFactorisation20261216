module

public import BitTapePrivateEntryWidth
public import BitTapePrivateSourceWork
public import BitTapeTrialScreen
public import BitTapePublicLaw

@[expose] public section

/-! Private itinerary at a reached prime. Skipping a cut consumes a level
without consuming a draw or installing a return frame. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num integer residue)
open TreeIO (state width)
open BitYCost (Call Within)
open BitYBackend (Rate)
open BitYSource.Forms (region)
open BitYSource.Climb (recursor)
open BitPrivateNumberSchedule (top schedule)
open BitYNumber (topTree schedTree)
open Source (outTree Dispatched dispatchTree childRequest invoke)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitPrivateTopInput (slope)
open BitPrivateSinglePrime (slot)
open MainRoutedSchedule (route)
open BitYSource
open BitYSource.Rank (Request)
open BitCantorBudgetedTrial (execute)
open BitPrivateRecursiveInput (launch legalTest)
open Filter
set_option maxRecDepth 35000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 90000
variable {k N M h j p q : ℕ} {D : T}
namespace Setting
variable (a : Setting k N)

open Genus (width_num)
open BitTape.Private.Class (width_int)
open Rank.Region (capacity)
open BitYPublic.Floor.Strip (size tree)
open BitYPre (size_self)

open Source (Work Ticket Price output bill boundary_fail)
open LateInternalGatePrices (genus)
open Rank.Region (innerCount outerCount scale overhead)
open Rank (localCount)
open Climb (amount step move toll testMax)
open Allowance (primePrice alpha)
open BitReachedDescentCharge (perLaunchBudget)
open BitYBackend (Cost)
open ScreenReport (All)
open Trial.Auxiliary (select_exec)
variable {P J : Draw.Block Pair.Port} {e d F Z V t : ℕ}

open Trial.Auxiliary (select)
open BitYArithmetic (powStepCost)
variable {X : ℕ→Type} {m : Cost X}

def controller (D : T) (P : Draw.Block Pair.Port) :=
  Trial.Auxiliary.select (Trial.block (form D) P)
def space (D : T) (d N M : ℕ) := (N.size+span N M+2)^Trial.exponent (form D) d
def routeTime (N M : ℕ) := TreeIO.fee Trial.Auxiliary.route (2*span N M+20)+5
def area (D : T) (d N M : ℕ) :=
  span N M+bootCost N M+childCost N M+Source.output N (space D d N M) (N.size.size+1)+N.size+100
def fixed (D : T) (e d N M : ℕ) := (area D d N M+(N.size.size+1)+2)^e

theorem choose_exec {B : Bool → Draw.Block Pair.Port} {x : T} {n : ℕ}
    {bits : List Bool} {r : Request N} {l : Bool}
    (run : (B l).Exec (state (Trial.request (a.ctx l h j) r) true) (state x false) bits n)
    (fit : width (Trial.request (a.ctx l h j) r)≤ M) :
    (Trial.Auxiliary.select B).Exec (state (Trial.request (a.ctx l h j) r) true) (state x false) bits
      (TreeIO.fee Trial.Auxiliary.route (2*M+20)+n+5) := by
  let v := T.pair a.key (.pair (num h) (num j))
  cases l
  · exact select_exec (Q:=B) (r:=r) (m:=.source 0) (ctx:=v) run fit
  · exact select_exec (Q:=B) (r:=r) (m:=.internal 0 0) (ctx:=v) run fit

theorem ticket (reader : All P d) {r : Request N} {l : Bool}
    (ok : Trial.Ok (form D) (a.ctx l h j) r (span N M)) :
    Ticket (controller D P) (a.ctx l h j) r l (a.once l r)
      (routeTime N M+space D d N M*genus r.params.y)
      (space D d N M*reportScale r.params.fast r.params.base r.params.Y) (space D d N M) := by
  intro w t z hit
  obtain ⟨v,u,s,hu,g,lbl,b,x⟩ := Trial.screen (form D) reader l a.rh a.grh ok hit
  have y := a.choose_exec (B:=Trial.block (form D) P) x ok.2.1
  refine ⟨v,u,s,hu,g,lbl,b,y.mono ?_⟩
  simp only [Trial.fare,space,routeTime]
  omega

theorem span_rate (w : Rate 0 m) : Rate 0 (fun N x=>span N (m N x)) := by
  have b := Rate.bits (X:=X)
  exact (Rate.c 400).left (((((b.pow 3).add b).add w).add (Forms.room_rate w)).add (.c 10))

theorem cost_rate (w : Rate 0 m) : Rate 0 (fun N x=>bootCost N (m N x)) ∧
    Rate 0 (fun N x=>childCost N (m N x)) := by
  let c := Rate.c (X:=X)
  have b := Rate.bits (X:=X)
  have m₁ := w.add (c 1)
  have p : Rate 0 (fun N x=>m N x*powStepCost (m N x+1)) :=
    w.left (((c 2).left (m₁.left (((c 64).left m₁).add (c 60)))).add (c 77))
  have t : Rate 0 (fun N x=>testMax N (m N x)) :=
    (p.add ((c 38).left (((c 3).left b).add (c 1)))).add (c 56)
  have o : Rate 0 (fun N x=>overhead N (m N x)) :=
    ((((c 100).left w).add ((c 100).left b)).add ((c 2).left p)).add (c 2000)
  have z : Rate 0 (fun N x=>cost N (m N x)) := (o.add ((c 100).left w)).add (c 600)
  have v : Rate 0 (fun N x=>walkCost N (m N x)) :=
    (((z.add ((c 2).left t)).add w).add ((c 200).left b)).add (c 2000)
  refine ⟨?_,?_⟩
  · exact (((((z.add Choose.cost_rate).add (BitYFlagGates.slope_rate (w.add w))).add
      ((c 3).left w)).add ((c 100).left b)).add (c 500))
  · exact ((((c 1).add ((b.size.add (c 6)).left v)).add ((c 2).left t)).add w).add (c 200)

theorem space_rate (D : T) (d : ℕ) (w : Rate 0 m) : Rate 0 (fun N x=>space D d N (m N x)) :=
  ((Rate.bits.add (span_rate w)).add (.c 2)).pow _

theorem route_rate (w : Rate 0 m) : Rate 0 (fun N x=>routeTime N (m N x)) :=
  (BitTape.Public.fee_rate _ (((Rate.c 2).left (span_rate w)).add (.c 20))).add (.c 5)

theorem area_rate (D : T) (d : ℕ) (w : Rate 0 m) : Rate 0 (fun N x=>area D d N (m N x)) := by
  obtain ⟨b,c⟩ := cost_rate w
  exact (((((span_rate w).add b).add c).add (Source.private_output (space_rate D d w))).add
    Rate.bits).add (.c 100)

theorem fixed_rate (D : T) (e d : ℕ) (w : Rate 0 m) :
    Rate 0 (fun N x=>fixed D e d N (m N x)) :=
  (((area_rate D d w).add Source.private_depth).add (.c 2)).pow e

end Setting
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.Setting.ticket
#print axioms BitTape.Private.Entry.Setting.fixed_rate
