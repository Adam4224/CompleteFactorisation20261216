module

public import BitTapeGenusPath
public import BitYPreCutoff

@[expose] public section

noncomputable section
namespace BitTape.Genus
open BitXCode (T num succCode sizeCode)
open BitYCost (Call Within)
open BitYPre
open TreeIO (width)
open BitCantorDenseSetup (setup Prepared)
open BitCantorDenseTrial (reported)
open GuardedCantorArithmetic (Result)
open GenusTwoCompositeDraw (Bits fromBits inRange)
open SmallFactorStreamedTrials (tuple digitInput)
open scoped Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
variable {n z : ℕ}

def boot (z : ℕ) : Result (Prepared n) → T × Bool
  | .ok v => (state (z+1) 0 v.f ⟨v.u,v.v⟩,true)
  | r => (reportedTree (reported n r),false)

def resultCode (p : T × Bool) := T.pair p.1 (.bit p.2)

def decideStart : T :=
  let n := T.fst (.snd (.snd .outer))
  let z := T.snd (.snd (.snd .outer))
  let v := T.fst (.snd .arg)
  let pars := T.mk n (.fst v)
  let set := T.mk (.app succCode z) (.mk (.literal (num 0)) (.mk pars (.snd v)))
  let report := T.mk (.literal reportBody) n
  .branch (.fst .arg) (.mk set (.literal (.bit true)))
    (.mk (.app report .arg) (.literal (.bit false)))

def packetBody : T :=
  let n := T.fst .outer
  .branch (.app (.mk (.literal packetCheck) n) .arg) (.literal (.pair .nil (.bit false)))
    (.app (.lam decideStart) (.app (.lam (BitYSeed.body setup_fast)) (.mk n .arg)))

def packetFrame (n z : ℕ) (v : T) := TreeIO.frame packetBody v (.pair (num n) (num z))

theorem init (r : Result (Prepared n)) (v : T) :
    Within decideStart (TreeIO.frame decideStart (resultTree preparedTree r) (packetFrame n z v))
      (resultCode (boot z r)) (reportCost n+15*z.size+160) := by
  let env := TreeIO.frame decideStart (resultTree preparedTree r) (packetFrame n z v)
  have a : Within .arg env (resultTree preparedTree r) 2 := Within.arg
  have b : Within (.fst (.snd (.snd .outer))) env (num n) 6 := Within.outer.right.right.left
  have c : Within (.snd (.snd (.snd .outer))) env (num z) 6 := Within.outer.right.right.right
  have rep : RResult (fun t x => x=preparedTree t) r (resultTree preparedTree r) := by
    cases r with
    | invalid => exact ⟨rfl,trivial⟩
    | _ => exact ⟨rfl,rfl,trivial⟩
  have report := Within.app (Within.mk (Within.literal (y:=reportBody)) b) a (report_counted rep (n:=n))
  cases r with
  | ok t =>
    have leaf : Within (.fst (.snd .arg)) _ (preparedTree t) 4 := a.right.left
    have p := Within.mk b leaf.left
    have next := Within.mk (succ_apply c) (Within.mk (Within.literal (y:=num 0)) (Within.mk p leaf.right))
    refine (Within.no a.left (Within.mk next Within.literal)).mono ?_
    omega
  | factor d =>
    refine (Within.yes a.left (Within.mk report Within.literal)).mono ?_
    omega
  | invalid =>
    refine (Within.yes a.left (Within.mk report Within.literal)).mono ?_
    omega

def start (z : ℕ) (b : Bits n) : T × Bool :=
  if inRange b then boot z (setup (fromBits b)) else (.nil,false)

def startCost (n z : ℕ) :=
  (n.size+2)^BitYSeed.exp setup_fast+reportCost n+15*z.size+310*n.size+900

theorem packet (big : 1<n) (b : Bits n) :
    Within packetBody (packetFrame n z (rawPacket (packetValues b)))
      (resultCode (start z b)) (startCost n z) := by
  have pos : 0<n := by omega
  let env := packetFrame n z (rawPacket (packetValues b))
  have nRep : Within (.fst .outer) env (num n) 4 := Within.outer.left
  have arg : Within .arg env (rawPacket (packetValues b)) 2 := Within.arg
  have check := Within.app (Within.mk (Within.literal (y := packetCheck)) nRep) arg
    (packet_check_body n (packetValues b))
  rw [show (packetValues b).length=8 from List.length_ofFn] at check
  unfold start
  by_cases fits : inRange b
  · rw [ite_eq_left fits]
    rw [(packet_fits b).mpr fits] at check
    let t : TapeInput := ⟨n,big,fromBits b⟩
    have raw : Within .arg env (denseTree (List.ofFn t.x)) 2 := (packet_as_residues pos fits) ▸ arg
    have entry : Within (.mk (.fst .outer) .arg) env t.tree 7 := Within.mk nRep raw
    have setupRun := Within.app Within.lam entry (BitYSeed.priced setup_fast t _)
    rw [show t.width=n.size from rfl] at setupRun
    have done := init (z:=z) (setup (fromBits b)) (rawPacket (packetValues b))
    refine (Within.yes check (Within.app Within.lam setupRun done)).mono ?_
    unfold startCost
    omega
  · rw [ite_eq_right fits]
    rw [Bool.eq_false_of_not_eq_true (mt (packet_fits b).mp fits)] at check
    refine (Within.no check Within.literal).mono ?_
    unfold startCost
    omega

end BitTape.Genus
#print axioms BitTape.Genus.packet
