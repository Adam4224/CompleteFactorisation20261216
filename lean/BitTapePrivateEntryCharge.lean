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

def mul (F Z V h : ℕ) := (2*F+Z+V+1)*2^h
def usage (k N F Z V h j : ℕ) := mul F Z V h * amount 0 N 0 0 (schedule k N) h j
def total (N F Z V : ℕ) := mul F Z V (N.size.size+1) * primePrice 0 N 0 0

theorem mul_step (F Z V h : ℕ) : mul F Z V (h+1) = 2*mul F Z V h := by
  unfold mul;rw [pow_succ];ac_rfl
theorem mul_ge (F Z V h : ℕ) : 2*F+Z+V+1 ≤ mul F Z V h :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem charge_one (x y z g A r n : ℕ) (gpos : 0<g)
    (rm : r≤ N.size+1) (one : 1≤ n) :
    bill F (Z+V*g) (V*A) (mul F Z V h*t) x y z r ≤
      mul F Z V (h+1) * (n*(1+x*g+y*A)+z*((N.size+1)*(toll N 0+t))) := by
  have u := mul_ge F Z V h
  have v := Nat.le_mul_of_pos_right x gpos
  have b : F+((x+1)*F+x*(Z+V*g)+y*(V*A)) ≤ (2*F+Z+V+1)*(1+x*g+y*A) := by
    have a := Nat.mul_le_mul_right F v
    have c := Nat.mul_le_mul_right Z v
    nlinarith [Nat.zero_le (y*A*F),Nat.zero_le (x*g*F),Nat.zero_le (y*A*Z)]
  have q : F+((x+1)*F+x*(Z+V*g)+y*(V*A)) ≤ mul F Z V (h+1)*(n*(1+x*g+y*A)) :=
    b.trans (Nat.mul_le_mul (mul_ge _ _ _ _) (Nat.le_mul_of_pos_left _ one))
  have pos : 1≤ toll N 0 := by unfold toll;omega
  have z₀ : mul F Z V h*t+2*F ≤ mul F Z V h*(toll N 0+t) := by
    have y := Nat.le_mul_of_pos_right (mul F Z V h) pos
    rw [Nat.mul_add];omega
  unfold bill
  rw [← Nat.add_assoc F, Nat.mul_add (mul F Z V (h+1))]
  refine Nat.add_le_add q ?_
  calc
    _ ≤ z*((2*(N.size+1))*(mul F Z V h*(toll N 0+t))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) z₀)
    _ = _ := by rw [mul_step];ac_rfl

theorem usage_le (k N F Z V h j : ℕ) : F ≤ usage k N F Z V h j := by
  have r : 0<amount 0 N 0 0 (schedule k N) h j := by
    cases h <;> rw [amount] <;> omega
  exact le_trans (by have := mul_ge F Z V h;omega : F≤ mul F Z V h)
    (Nat.le_mul_of_pos_right _ r)

theorem carry_le (k N F Z V h j : ℕ) :
    usage k N F Z V h (j+1) ≤ usage k N F Z V (h+1) j := by
  unfold usage
  rw [mul_step,amount]
  apply Nat.mul_le_mul (by omega)
  unfold Climb.step
  omega

theorem stage_le (k N F Z V h j : ℕ) :
    let b := ((schedule k N).atLevel (j+1)).frame
    bill F (Z+V*genus b.rational) (V*reportScale b.high (2^b.lower) (2^b.cut))
        (usage k N F Z V h (j+1)) b.raw b.algebraic b.candidates b.room ≤
      usage k N F Z V (h+1) j := by
  intro b
  have n : 1≤ scale 0 N 0 0 true := by unfold scale Rank.basePrice;omega
  have g : 0<genus b.rational := by unfold genus;positivity
  have room : b.room≤ N.size+1 := le_rfl
  apply le_trans (charge_one (F:=F) (Z:=Z) (V:=V) (h:=h) (t:=amount 0 N 0 0 (schedule k N) h (j+1)) b.raw b.algebraic b.candidates _ (reportScale b.high (2^b.lower) (2^b.cut)) _ _ g room n)
  rw [usage,amount]
  refine Nat.mul_le_mul_left _ ?_
  unfold Climb.step innerCount localCount
  unfold b
  omega

theorem start_le (i : Fin 5)
    (paid : Start.price 0 N 0 0 (top k N) (schedule k N) i+1≤ primePrice 0 N 0 0) :
    let b := top k N i
    bill F (Z+V*genus b.rational) (V*reportScale true b.base b.target)
        (usage k N F Z V N.size.size (route i)) b.raw b.algebraic b.candidates (N.size+1) ≤
      total N F Z V := by
  intro b
  have n : 1≤ scale 0 N 0 0 false := by unfold scale Rank.basePrice;omega
  have g : 0<genus b.rational := by unfold genus;positivity
  apply le_trans (charge_one (F:=F) (Z:=Z) (V:=V) (h:=N.size.size) (t:=amount 0 N 0 0 (schedule k N) N.size.size (route i)) b.raw b.algebraic b.candidates _ (reportScale true b.base b.target) _ _ g (le_refl (N.size+1)) n)
  refine Nat.mul_le_mul_left _ (le_trans ?_ paid)
  unfold Start.price Start.charge outerCount localCount b
  omega

theorem total_rate {X : ℕ→Type} {f z v : Cost X} (a : Rate 0 f) (b : Rate 0 z) (c : Rate 0 v) :
    Rate alpha (fun N x=>total N (f N x) (z N x) (v N x)) := by
  have pow : Rate (X:=X) 0 (fun N _=>(2:ℕ)^(N.size.size+1)) := by
    have g : Rate (X:=X) 0 (fun N _=>LateInternalOverhead.multiplier N) :=
      Rate.small LateInternalOverhead.multiplierRate
    refine (g.left (Rate.c 2)).mono (Eventually.of_forall fun N _=>?_ )
    unfold LateInternalOverhead.multiplier
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left
      (by have h : 0<(N.size+1)^2 := by positivity
          omega) _)
  have m := (((((Rate.c 2).left a).add b).add c).add (.c 1)).left pow
  exact m.left (Allowance.prime_rate 0 (Rate.c 0) (Rate.c 0))

theorem total_le {X : ℕ→Type} {f z v : Cost X} (a : Rate 0 f) (b : Rate 0 z) (c : Rate 0 v) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, total N (f N x) (z N x) (v N x)+f N x ≤ perLaunchBudget N := by
  have s := total_rate a b c
  filter_upwards [(s.add (a.widen s.sign)).bound (1/2000) (by norm_num)] with N paid
  intro x
  apply Nat.cast_le (α:=ℝ) |>.mp
  have h := paid x
  rw [show alpha+(1/2000:ℝ)=1921/2000 by unfold alpha; norm_num] at h
  exact h.trans (Nat.le_ceil _)

end Setting
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.Setting.stage_le
#print axioms BitTape.Private.Entry.Setting.start_le
