module

public import LateInternalCounterQuotas
public import LateInternalRationalOdds
public import MainInternalSearchRanks

@[expose] public section

/-! Astra 6.2. The actual clean candidate population supports all three
printed odds at every rounded live internal request of a late schedule. -/
noncomputable section
namespace LateInternalGoodQuotas
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (timeTop)
open FifthChildRationalPopulation (rawBox rankSpace)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open FifthIncomingPublic MainParentChildIncidences
open LateInternalPhysicalParent (own mean)
open LateInternalPhysicalDebit (failed clean)
open LateInternalPhysicalExchange (Bad)
open LateInternalCounterQuotas (alg raw slack slackPos)
open LateInternalCountError (observed)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 10500000
set_option maxRecDepth 23000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩
local instance {k N : ℕ} (q : Incoming k N) : Fact q.val.Prime := ⟨(incomingData q).1⟩

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ e,eligible k N e →
    ∀n,n+2=mainDegree N → ∀p : Incoming k N,p.val≤2^e →
    (∀q : ℕ,q.Prime → q≤y N → ¬q∣N) →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size) (bad : Bad k N),
    ∀(Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) → IsUnit (Q:ZMod N) →
    ∀(s : ZMod p.val) (xs : List (Option ℤ)),xs.length=n+2 →
    marked Q r (A.form Q r) s xs → ∀intrinsic : Prop,
    let f:=A.form Q r
    let μ:=mean k e Q r large f s
    let O:=own k e Q r large f s xs intrinsic
    ¬failed e bad f Q r xs p.val s O μ →
    let V:=width k N e
    let S:=carrier (y N) (M N) V Q r
    let F:=tapeForm Q r f xs
    let Y:=2^cut k N e
    let R:=childBox p.val (y N) (M N) V Q r s
    let T:=rawBox p.val (M N) V Q r s
    let Z:=FieldIncidences.candidates F S Y p.val s.val
    let C:=clean e bad f Q r xs p.val s
    R.card≤4*alg k N e*C.card ∧ Z.card≤16*C.card ∧
      rankSpace T.card≤256*raw k N e*C.card := by
  filter_upwards [LateInternalCounterQuotas.price k,
    LateInternalAlgebraicOdds.actual late rh grh (slack k) (slackPos k),
    LateInternalRationalOdds.actual late rh (slack k) (slackPos k),
    LateInternalRational.boxExcess late,timeTop.eventually_ge_atTop 1]
    with N price means ratios vol Hbig
  intro e ok n dn p ph rough B₂ irr mon bd A large bad Q r hQ hr unit s xs len mark intrinsic f μ O
    good V S F Y R T Z C
  have pp := (incomingData p).1
  have pl := (incomingData p).2.1.le
  have cleanEnough : μ/4≤(C.card:ℝ) := le_of_not_gt (fun h=>good ⟨unit,mark,Or.inr h⟩)
  have ownPass : ¬O := fun h=>good ⟨unit,mark,Or.inl h⟩
  have dense : childReference p.val (y N) (M N) V/2≤R.card :=
    le_of_not_gt (fun h=>ownPass (Or.inr (Or.inl h)))
  have close : |observed k N e .ordinary f Q r s xs-μ|≤(1/2:ℝ)*μ :=
    le_of_not_gt (fun h=>ownPass (Or.inr (Or.inr (Or.inr h))))
  rw [LateInternalPhysicalIncidence.candidates k N e f Q hQ r hr s xs len mark,if_pos unit] at close
  have Zcap : (Z.card:ℝ)≤3*μ/2 := by linarith only [(abs_le.mp close).2]
  let volume := (V:ℝ)^2/p.val
  let a := LateInternalAlgebraicOdds.loss N e (slack k)*H N
  let b := LateInternalRationalOdds.loss N e (slack k)*H N
  have rA : (R.card:ℝ)*exp (-a)≤μ := by
    simpa only [a,neg_mul] using means e ok n dn p ph rough irr mon bd A large Q r hQ hr unit s mark.1
  have rB : volume*exp (-b)≤childReference p.val (y N) (M N) V := by
    simpa only [b,neg_mul] using ratios e p.val ok pp pl
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have VP : 0<volume := div_pos (sq_pos_of_pos Vp) (Nat.cast_pos.mpr pp.pos)
  have VF : 1≤volume := by
    apply (log_nonneg_iff VP).mp
    have v := vol e p.val pp.pos ph
    dsimp only [volume]
    rw [log_div (sq_pos_of_pos Vp).ne' (Nat.cast_pos.mpr pp.pos).ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [v,Hbig]
  have rpos : 0<(R.card:ℝ) := (half_pos ((mul_pos VP (exp_pos _)).trans_le rB)).trans_le dense
  have padded := MainInternalSearchRanks.rank pp s (card_pos.mp (Nat.cast_pos.mp rpos)) VF
  change (rankSpace T.card:ℝ)≤6*volume at padded
  have ra : (R.card:ℝ)≤μ*exp a := by
    have w:=mul_le_mul_of_nonneg_right rA (exp_pos a).le
    rw [mul_assoc,←exp_add,show -a+a=0 by ring,exp_zero,mul_one] at w
    exact w
  have rb : volume≤2*(R.card:ℝ)*exp b := by
    have w : volume*exp (-b)≤2*(R.card:ℝ) := by linarith only [rB,dense]
    have h:=mul_le_mul_of_nonneg_right w (exp_pos b).le
    rw [mul_assoc,←exp_add,show -b+b=0 by ring,exp_zero,mul_one] at h
    exact h
  have C0 : 0≤(C.card:ℝ) := Nat.cast_nonneg _
  have μC : μ≤4*(C.card:ℝ) := by linarith only [cleanEnough]
  obtain ⟨aa,bb⟩:=price e
  have priceA : (R.card:ℝ)≤4*(C.card:ℝ)*(alg k N e:ℝ) :=
    ra.trans (mul_le_mul μC aa (exp_pos _).le (mul_nonneg (by norm_num) C0))
  have rc : (R.card:ℝ)≤4*(C.card:ℝ)*exp a :=
    ra.trans (mul_le_mul_of_nonneg_right μC (exp_pos _).le)
  have vc : volume≤8*(C.card:ℝ)*exp (a+b) :=
    (rb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rc (by norm_num)) (exp_pos _).le)).trans_eq
      (by rw [exp_add];ring)
  have eq : a+b=(LateInternalAlgebraicOdds.loss N e (slack k)+
      (LateInternalRationalOddsScale.ratio N e/3+slack k))*H N := by
    dsimp only [a,b,LateInternalRationalOdds.loss]
    ring
  rw [eq] at vc
  have last := vc.trans (mul_le_mul_of_nonneg_left bb (mul_nonneg (by norm_num : (0:ℝ)≤8) C0))
  have bound := mul_nonneg C0 (Nat.cast_nonneg (raw k N e) : 0≤(raw k N e:ℝ))
  exact ⟨by exact_mod_cast (show (R.card:ℝ)≤4*(alg k N e:ℝ)*C.card by
      simpa only [mul_assoc,mul_comm (C.card:ℝ)] using priceA),
    by exact_mod_cast (show (Z.card:ℝ)≤16*(C.card:ℝ) by linarith only [Zcap,μC,C0]),
    by exact_mod_cast (show (rankSpace T.card:ℝ)≤256*(raw k N e:ℝ)*C.card by
      nlinarith only [last,padded,bound])⟩

end LateInternalGoodQuotas
