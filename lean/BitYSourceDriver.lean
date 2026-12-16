module

public import BitYSourceTrial

@[expose] public section

/-! Quota prices for a whole frame. The recursive child coefficient
is exactly the candidate quota times the positional room. -/
namespace BitYSource.Rank
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitPrivateRankInput (rankInput rankThen)
open BitYPre (indexed)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {s : Strip} {on : Prop}

open BitYSource.Point (Params Task Receipt bill)
open BitYSource.Frame (Event Runs expense)
open LateInternalGatePrices (genus)
open PhysicalStripRank (decode)
open Floor.Rank (decoded rep encode chosen)
open BitYProbeCount (fstFast sndFast)
open Transaction (along)
open BitPrivateInternalInput (norm)
variable {D : ℕ} {l₀ : Bool} {fee : ReportFee}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

open Request (maxJob pointCap)
variable {r : Request N} {d : T}

open BitYSource.Frame (price round ResultBound)
variable {raw alg cand : ℕ}
def packed (r : Request N) (raw alg cand : ℕ) :=
  T.pair (num raw) (.pair (num alg) (.pair (num cand) r.input))

def runBody (B : T) (l : Bool) :=
  let z := T.fst .arg
  Frame.enter (.mk (.literal (code B l)) z.snd.snd.snd) z.fst z.snd.fst z.snd.snd.fst (.snd .arg)

def localCount (y Y base raw alg : ℕ) (fast : Bool) :=
  1 + raw*genus y + alg*reportScale fast base Y

def basePrice (D N U W : ℕ) (l : Bool) :=
  block D N U W l + (45*(U+U+U)+200) + 100

def charge (D U W K raw alg cand : ℕ) (l : Bool) (s : Params N) :=
  basePrice D N U W l * localCount s.y s.Y s.base raw alg s.fast +
    cand*((N.size+1)*K)

theorem frame_bound (l : Bool) (r : Request N)
    (hr : raw.size≤U) (ha : alg.size≤U) (hc : cand.size≤U) :
    52 + price (raw.size+alg.size+cand.size)
      (block D N U W l*genus r.params.y)
      (block D N U W l*reportScale r.params.fast r.params.base r.params.Y)
      (Point.child N K) raw alg cand ≤ charge D U W K raw alg cand l r.params := by
  let P := basePrice D N U W l
  have h : block D N U W l≤P := by unfold P basePrice; omega
  have h₀ : 92≤P := by unfold P basePrice; omega
  have h₁ : Frame.round (raw.size+alg.size+cand.size) (block D N U W l*genus r.params.y) ≤
      P*genus r.params.y := by
    have pos : 0<genus r.params.y := by unfold genus; positivity
    unfold P basePrice Frame.round
    rw [Nat.add_mul,Nat.add_mul]
    have le := Nat.le_mul_of_pos_right (45*(U+U+U)+200) pos
    omega
  have r₀ := Nat.mul_le_mul_left raw h₁
  have a₀ := Nat.mul_le_mul_left alg
    (Nat.mul_le_mul_right (reportScale r.params.fast r.params.base r.params.Y) h)
  unfold charge localCount price Point.child
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_left_comm (basePrice _ _ _ _ _) raw,Nat.mul_left_comm (basePrice _ _ _ _ _) alg]
  unfold P at *
  omega

theorem run_body (reader : ReportSpec B fee) (ready : r.Good on U W K)
    (cost : on → Point.Model fee D)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (l : Bool)
    (hr : on → raw.size≤U) (ha : on → alg.size≤U) (hc : on → cand.size≤U)
    (bits : List Bool) (ρ : T) :
    ResultBound on (runBody B l)
      (frame (.pair (packed r raw alg cand) (.bits bits)) (runBody B l) ρ)
      (Frame.run (r.trial rh grh l) raw alg cand bits)
      (charge D U W K raw alg cand l r.params) := by
  let v := T.pair (packed r raw alg cand) (.bits bits)
  have u : Within .arg (frame v (runBody B l) ρ) v 2 := .arg
  have h := runs reader ready cost rh grh l
  obtain ⟨out,j,go,ok,bd⟩ := Frame.invoke (W:=raw.size+alg.size+cand.size) h
    (raw:=raw) (alg:=alg) (cand:=cand) (by omega) (by omega) (by omega)
    (Within.literal.mk u.left.right.right.right) u.left.left u.left.right.left u.left.right.right.left
    u.right
  refine ⟨_,_,go,ok,fun paid=>?_⟩
  apply (bd paid).trans
  have b := frame_bound (D:=D) (W:=W) (K:=K) l r (hr paid) (ha paid) (hc paid)
  omega

theorem base_rate {X : ℕ→Type} {u w : Cost X} (D : ℕ) (l : Bool)
    (hu : Rate 0 u) (hw : Rate 0 w) :
    Rate 0 (fun N x=>basePrice D N (u N x) (w N x) l) := by
  let c := Rate.c (X:=X)
  have points := Point.tariff_rate D (Request.point_rate l hu) hw
  have jobs := hu.add ((hu.add (c 2)).pow (Classical.choose width_small))
  have extra := (((hu.add (c 2)).pow (Classical.choose draw_small)).add
    ((jobs.add (c 2)).pow (Job.exponent l))).add (c 190)
  exact (((points.add extra).add (((c 45).left ((hu.add hu).add hu)).add (c 200))).add (c 100))

end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.run_body
