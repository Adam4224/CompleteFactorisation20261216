module

public import BitTapeScreenReportHeader
public import BitTapePrivateLog
public import BitYSourceTrial

@[expose] public section

/-! Shared trial boundary before child calls. A successful plan carries
one parent and the exact ordered child labels. Child slopes are computed
by the requester when dispatching each child. -/
noncomputable section
namespace BitTape.Trial
open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Point (Params Task)
open BitYSource
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report)
open TreeIO (state width)
open LateInternalGatePrices (genus)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 70000
variable {N M d : ℕ} {r : Request N} {l : Bool} {ctx : T}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool}

inductive Plan where
  | early (alg : Bool)
  | run (atom : Atom) (qs : List ℕ)

def finish (l : Bool) (r : Request N) (u : Plan) (bits : List Bool) : Frame.Event N :=
  match u with
  | .early a => Point.declined N a bits
  | .run x qs =>
    (BitYPublic.mapReply (fun ws=>x::ws)
      (Kids.walk r.params.child x.point r.params.room qs bits)).map
        fun z=>(Point.won l z.1,z.2)

def tree : Plan → T
  | .early a => .pair .nil (.bit a)
  | .run x qs => .pair (.bit true) (.pair (Private.Log.atomTree x) (BitYPrivate.listTree num qs))

def labels : Plan → List ℕ
  | .early _ => []
  | .run _ qs => qs

def request (ctx : T) (r : Request N) :=
  T.pair ctx (.pair (BitYPublic.Floor.Strip.tree r.s)
    (.pair (num r.d) (Point.params {r.params with g:=.nil})))

def Ok (entry : T) (ctx : T) (r : Request N) (M : ℕ) : Prop :=
  Call entry ctx r.f M ∧ width (request ctx r)≤M ∧ r.sized M ∧
  r.params.bad.natAbs.size ≤ N.size^3+1 ∧ r.params.room ≤ N.size+1

def fare (d M : ℕ) (r : Request N) (v : Frame.Event N) :=
  let b := (N.size+M+2)^d
  b*genus r.params.y +
    Frame.expense (b*reportScale r.params.fast r.params.base r.params.Y) 0 v

def Spec (entry : T) (B : Draw.Block Pair.Port) (d : ℕ) (l : Bool) :=
  ∀ {N M : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {r : Request N} {ctx : T} {bits t : List Bool} {z},
    Ok entry ctx r M → r.trial rh grh l bits=some (z,t) →
    ∃ (v : Plan) (a u : List Bool), bits=a++u ∧
      finish l r v u=some (z,t) ∧
      (∀ q∈labels v,q.Prime ∧ q.size≤3*N.size+1) ∧
      width (tree v) ≤ (N.size+M+2)^d ∧
      B.Exec (state (request ctx r) true) (state (tree v) false) a (fare d M r (some (z,t)))

end BitTape.Trial
