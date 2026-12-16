module

public import BitTapeAuxPatchIO
public import BitTapeAuxTrialScreen

@[expose] public section

/-! A single finite caller for the public root and internal trials.
The public parent is restored before the children suspended in its plan
are run. No transcript is copied to the controller. -/
noncomputable section
namespace BitTape.Trial.Auxiliary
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

open BitPrivatePointInput (acceptTest rawTest)
open BitPrivateChildrenInput (childList)
open BitTape.Private.Log (atomTree)
open Point (proper parent)
open BitYFlagAccept (measured limit)
open BitYSparse (FactorRoom)
open BitYPrivate (listTree)
open BitYPublic.Floor.Rank (encode)
variable {s : Task N} {rat alg : Report}

open Point (reportFactor native_bound scale_pos)
open ScreenReport (All)
open BitYSource.Frame (expense)
variable {P : Draw.Block Pair.Port}

open BitYPublic.Floor.Rank (decoded rep chosen)
open BitYPublic.Transaction (raw rawCharge)
open BitYSource.Rank (Job)
open BitYSource.Rank.Request (maxJob)
variable {i : ℕ} {entry : T}

open BitYPublic.Transaction (along)
open BitYProbeCount (fstFast)
open AuxiliaryExecutedFrame (Mode)
open BitPrivateBudgetedRank (Strip)
open LateAuxiliaryFloorRank (residue)
open BitPrivateRankInput (rankThen)
open FifthRecursiveSourceTransaction (Result)
open BitAuxiliaryTrialCursor (trialNumbers)

variable {m : Mode}
noncomputable def runner (entry : T) (P : Draw.Block Pair.Port) :=
  select (fun l=>Suspend.step ask (close l) (block entry P l))

noncomputable def space (d N M : ℕ) := (N.size+M+2)^d+M+200
noncomputable def work (d N M : ℕ) :=
  let W := space d N M
  TreeIO.fee route (2*M+20)+Suspend.price ask (close false) W+Suspend.price ask (close true) W+5

noncomputable def trial (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :=
  transform (once r m rh grh) (raised m)

theorem work_small {S : Type} {w f g : S→ℕ} (d : ℕ)
    (a : Small w (fun s=>(f s).size)) (b : Small w g) :
    Small w (fun s=>work d (f s) (g s)) := by
  have t := ((((a.add b).add (.const 2)).pow d).add b).add (.const 200)
  have h := Elliptic.fee_small route (((Small.const 2).mul b).add (.const 20))
  exact ((h.add (Suspend.small ask (close false) t)).add
    (Suspend.small ask (close true) t)).add (.const 5)

theorem run {z : Result N Unit} (reader : All P d) (f : Fits r m)
    (ok : Ok entry (context m ctx) r M) (hit : trial r m rh grh bits=some (z,t)) :
    ∃ (v : Plan) (a u : List Bool), bits=a++u ∧
      finish false r v u=some (z,t) ∧
      (∀ q∈labels v,q.Prime ∧ q.size≤3*N.size+1) ∧
      width (tree v) ≤ space (exponent entry d) N M ∧
      (runner entry P).Exec (state (request (context m ctx) r) true) (state (tree v) false) a
        (work (exponent entry d) N M + fare (exponent entry d) M r (some (z,t))) := by
  unfold trial transform thenRead at hit
  rcases eo : once r m rh grh bits with _|⟨y,t'⟩ <;> rw [eo] at hit
  · contradiction
  cases hit
  obtain ⟨v,a,u,eq,res,valid,size,ev⟩ := screen entry reader (inside m) rh grh rfl f ok eo
  let b := exponent entry d
  let W := space b N M
  have big : M+200≤W := by unfold W space;omega
  have resp : width (tree (fixup m v))≤W := by
    have p : width (num m.prime)≤M := by
      have q := ok.2.1
      simp only [request,context,TreeIO.pair_width] at q
      omega
    have q := increase m v
    unfold W b space
    omega
  refine ⟨fixup m v,a,u,eq,?_,?_,resp,?_⟩
  · rw [patched]
    unfold transform thenRead
    rw [res]
    rfl
  · cases v <;> exact valid
  have sz : width (tree v)≤W := size.trans (by unfold W space b;omega)
  have old : width (request (context m ctx) r)≤W := ok.2.1.trans (by omega)
  have go := Suspend.active (ask_run _) ev (close_run m ctx r v) old old sz resp (by omega) (by omega)
  have more := select_exec (Q:=fun l=>Suspend.step ask (close l) (block entry P l)) go ok.2.1
  apply more.mono
  have cost : fare b M r (some (raised m y,t))=fare b M r (some (y,t)) := rfl
  rw [cost]
  unfold work
  change TreeIO.fee route (2*M+20)+(Suspend.price ask (close (inside m)) W + _) + 5 ≤ _
  cases inside m <;> dsimp only [W,b] <;> omega

end BitTape.Trial.Auxiliary
#print axioms BitTape.Trial.Auxiliary.run
