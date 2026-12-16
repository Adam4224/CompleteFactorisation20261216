module

public import BitYSourcePlay

@[expose] public section

/-! A common subexponential multiplier for the two report prices. The
recursive term itself stays outside this multiplier. -/
namespace BitYSource.Point
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame input_eq)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report reject)
open FifthRecursiveSourceTransaction (Result)
open BitPrivatePointInput (rawTest acceptTest)
open BitYSource.Frame (Event expense retain)
open Floor.Rank (encode)
open BitYPre (indexed)
open BitYSparse (GoodReport)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
noncomputable section

variable {N p a b y Y base m i j k l n W M K A C : ℕ} {rat alg : Report}
  {ρ d e g x t : T} {on inner : Prop} {bits : List Bool} {v : ℕ×ℕ}
  {f : Kids.Branch N} {bad : ℤ} {localFrame : Bool}

variable {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
open BitPrivateReportInput (rational combined empty)
open BitPrivatePointInput (run afterRat afterAlg reportedFactor)
open BitYSparse (Yields)

open BitYFlagAccept (measured limit)
variable {s : Task N} {B : T} {fee : ReportFee}

open BitYBackend (Rate Cost)
open LateInternalGatePrices (genus elliptic)
open BitYArithmetic (primePrice_bound gcdStepCost gcdCost)
variable {D : ℕ}

def Model (fee : ReportFee) (D : ℕ) :=
  ∀ fast N base target a, fee fast N base target a ≤
    reportWidth N base target a ^ D * (reportScale fast base target + 1)

structure Width (s : Task N) (M : ℕ) : Prop where
  point : s.v.1.size+s.v.2.size ≤ M
  base : s.base.size ≤ M
  y : s.y.size ≤ M
  Y : s.Y.size ≤ M
  a : s.a.size ≤ M
  b : s.b.size ≤ M

def guardCost (M : ℕ) :=
  1000000 * (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1) * (M+1)^8 +
    ((M+1)*gcdStepCost M+20) + 480

theorem guard_le (h : v.1.size+v.2.size≤M) : Transaction.rawCharge v≤guardCost M := by
  have y : v.2.size≤M := by omega
  have z : max v.1.size v.2.size≤M := by omega
  unfold Transaction.rawCharge guardCost gcdCost gcdStepCost
  gcongr
  exact (primePrice_bound _).trans (by gcongr)

theorem scale_pos (fast : Bool) (base target : ℕ) : 0 < reportScale fast base target := by
  unfold reportScale
  split <;> unfold genus <;> positivity

def reportFactor (D N M : ℕ) := 2*(N.size+M+M+M+2)^D

theorem native_bound (h : Model fee D) {fast : Bool} (b₀ : base.size≤M) (y₀ : y.size≤M)
    (a₀ : a.size≤M) :
    fee fast N base y a ≤ reportFactor D N M * reportScale fast base y := by
  have eq : reportScale fast base y + 1 ≤ 2*reportScale fast base y := by
    have := scale_pos fast base y
    omega
  apply (h _ _ _ _ _).trans
  apply (Nat.mul_le_mul
    (Nat.pow_le_pow_left (show reportWidth N base y a≤N.size+M+M+M+2 by
      unfold reportWidth; omega) D) eq).trans_eq
  unfold reportFactor
  ring

def tariff (D N M W : ℕ) :=
  guardCost M + reportFactor D N M + limit (3*N.size+1) + phase N M W + 200

theorem raw_le (h : Model fee D) (u : Width s M) :
    rawCost fee s ≤ tariff D N M W * genus s.y := by
  have b : fee false N s.base s.y s.a ≤ reportFactor D N M * genus s.y :=
    native_bound h u.base u.y u.a
  have c := guard_le u.point
  have one : 0<genus s.y := by unfold genus; positivity
  let L := guardCost M + limit (3*N.size+1) + 120
  have le : L+reportFactor D N M≤tariff D N M W := by unfold L tariff; omega
  apply le_trans _ (Nat.mul_le_mul_right _ le)
  rw [Nat.add_mul]
  have hl := Nat.le_mul_of_pos_right L one
  unfold rawCost
  unfold L at *
  omega

theorem alg_le (h : Model fee D) (u : Width s M) :
    algCost fee s M W ≤ tariff D N M W * reportScale s.fast s.base s.Y := by
  have b := native_bound (fast:=s.fast) (N:=N) h u.base u.Y u.b
  let L := phase N M W + 82
  have le : L+reportFactor D N M≤tariff D N M W := by unfold L tariff; omega
  apply le_trans _ (Nat.mul_le_mul_right _ le)
  rw [Nat.add_mul]
  have hl := Nat.le_mul_of_pos_right L (scale_pos s.fast s.base s.Y)
  unfold algCost
  unfold L at *
  omega

theorem tariff_rate {X : ℕ→Type} {m w : Cost X} (D : ℕ) (hm : Rate 0 m) (hw : Rate 0 w) :
    Rate 0 (fun N x=>tariff D N (m N x) (w N x)) := by
  let c := Rate.c (X:=X)
  have add := hm.add (c 1)
  have p := (c (1000000*(NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1))).left
    (add.pow 8)
  have gcd := (add.left ((hm.left (((c 159).left hm).add (c 192))).add (c 48))).add (c 20)
  have guard := (p.add gcd).add (c 480)
  have factor := (c 2).left (((((Rate.bits.add hm).add hm).add hm).add (c 2)).pow D)
  have t := BitYFlagAccept.report_rate X
  have second := (t.add (Kids.cost_rate hm hw)).add (c 320)
  exact ((((guard.add factor).add t).add second).add (c 200))

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.tariff_rate
