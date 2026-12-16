module

public import BitYSourceTariff

@[expose] public section

/-! Lexical entry into the common point routine with a uniform tariff
for the two label cutoffs. -/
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

def invoke (B : T) (l : Bool) (s v a b t : T) :=
  T.app (.lam (body B l)) (.mk s (.mk v (.mk a (.mk b t))))

def bill (L : ℕ) (s : Params N) (K : ℕ) (u : Event N) :=
  L*genus s.y + expense (L*reportScale s.fast s.base s.Y) (child N K) u

theorem bill_mono {L U : ℕ} (h : L≤U) (s : Params N) (u : Event N) :
    bill L s K u ≤ bill U s K u :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (mono (Nat.mul_le_mul_right _ h))

theorem invoke_run (reader : ReportSpec B fee) (ok : Ready on s M W K)
    (hw : on → Width s M) (cost : on → Model fee D)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (l' : Bool) {f : T}
    (hx : Within x ρ (params s.toParams) i) (hd : Within d ρ (encode s.v) j)
    (he : Within e ρ (num s.a) k) (hg : Within g ρ (num s.b) l) (ht : Within f ρ (.bits bits) n) :
    Receipt on (invoke B l' x d e g f) ρ (s.play rh grh l' bits)
      (i+j+k+l+n+6+bill (tariff D N M W) s.toParams K (s.play rh grh l' bits)) := by
  obtain ⟨out,q,ev,rep,bd⟩ := play_run reader ok rh grh bits l' ρ
  refine ⟨_,_,Within.app .lam (hx.mk (hd.mk (he.mk (hg.mk ht)))) ev,rep,fun paid=>?_⟩
  have le := (bd paid).trans (Nat.add_le_add (raw_le (W:=W) (cost paid) (hw paid))
    (mono (alg_le (W:=W) (cost paid) (hw paid))))
  unfold bill
  omega

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.invoke_run
