module

public import BitTapeTrialScreen
public import BitTapeAuxTrialDecode

@[expose] public section

/-! A public strip trial charges the reached reports only. -/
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

noncomputable def startup (entry : T) (l : Bool) (m z : ℕ) :=
  Sample.charge m z+1+decodeFee entry l m+1
noncomputable def reserve (entry : T) (l : Bool) (d N m z : ℕ) :=
  startup entry l m z+scale false d N (target l m)+6

theorem reserved_small (entry : T) (l : Bool) (d : ℕ) :
    Small weight (fun b=>reserve entry l d b.n b.m b.z) := by
  have c := Small.const (w:=weight)
  have n : Small weight (fun b=>b.n.size) := Small.scale.mono (by intro b;unfold weight;omega)
  have m : Small weight Bounds.m := Small.scale.mono (by intro b;unfold weight;omega)
  have z := m.mono Bounds.fit
  have w := (m.add (c 2)).pow (Classical.choose Rank.width_small)
  have j : Small weight (fun b=>maxJob b.m) := m.add w
  have p : Small weight (fun b=>pointCap l b.m) :=
    m.add ((j.add (c 2)).pow (Classical.choose (combined l)))
  have t : Small weight (fun b=>target l b.m) := (m.add ((c 20).mul p)).add (c 20)
  have a := p.add (c 1)
  have g := (p.mul (((c 159).mul p).add (c 192))).add (c 48)
  have guard : Small weight (fun b=>Point.guardCost (pointCap l b.m)) :=
    (((c _).mul (a.pow 8)).add ((a.mul g).add (c 20))).add (c 480)
  have work : Small weight (fun b=>toll l b.m) :=
    ((m.add ((j.add (c 2)).pow (power l))).add guard).add (c 360)
  have cap : Small weight (fun b=>Sample.cap b.m) := ((((c 4).mul w).add (c 1)).add m).add (c 1)
  have init := (Sample.charge_small m z).add (c 1)
  have dec := Elliptic.fee_small (code (afterBody entry l)) ((cap.add t).add work)
  exact ((((init.add dec).add (c 1)).add (scale_small (f:=Bounds.n) false d n t)).add (c 6))

noncomputable def exponent (entry : T) (d : ℕ) :=
  max (Classical.choose (reserved_small entry false d)) (Classical.choose (reserved_small entry true d))

theorem enough (entry : T) (l : Bool) (d N M z : ℕ) (h : z≤ M) :
    reserve entry l d N M z ≤ (N.size+M+2)^exponent entry d := by
  have b := Classical.choose_spec (reserved_small entry l d) (Bounds.mk N M z h)
  exact b.trans (Nat.pow_le_pow_right (by unfold weight;dsimp;omega)
    (show Classical.choose (reserved_small entry l d)≤exponent entry d from by
      cases l;exact le_max_left _ _;exact le_max_right _ _))

theorem size_bound (entry : T) (l : Bool) (d N M z : ℕ) (h : z≤ M) :
    trialRoom N (target l M) ≤ (N.size+M+2)^exponent entry d := by
  apply le_trans _ (enough entry l d N M z h)
  unfold reserve scale
  omega

theorem cost_bound (entry : T) (l : Bool) (d N M z : ℕ) (h : z≤ M)
    (s : Task N) (ev : BitYSource.Frame.Event N) (r : Request N) (same : r.params=s.toParams) :
    startup entry l M z+(bill false d (target l M) s ev+2+1) ≤ fare (exponent entry d) M r ev := by
  have a := enough entry l d N M z h
  have le : scale false d N (target l M)≤(N.size+M+2)^exponent entry d := by
    unfold reserve at a;omega
  have g := Nat.mul_le_mul_right (genus s.y) a
  have u := Nat.le_mul_of_pos_right (startup entry l M z) (show 0<genus s.y by unfold genus;positivity)
  have v := Nat.le_mul_of_pos_right 6 (show 0<genus s.y by unfold genus;positivity)
  have j := Point.mono (C:=0) (u:=ev) (Nat.mul_le_mul_right (reportScale s.fast s.base s.Y) le)
  unfold reserve at g
  simp only [Nat.add_mul] at g
  simp only [fare,same,bill]
  omega


noncomputable def Spec (entry : T) (B : Draw.Block Pair.Port) (d : ℕ) (l : Bool) :=
  ∀ {N M : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {r : Request N} {ctx : T} {bits t : List Bool} {z},
    ∀ {mode : Mode}, inside mode=l → Fits r mode → Ok entry ctx r M → once r mode rh grh bits=some (z,t) →
    ∃ (v : Plan) (a u : List Bool), bits=a++u ∧
      finish false r v u=some (z,t) ∧
      (∀ q∈labels v,q.Prime ∧ q.size≤3*N.size+1) ∧
      width (tree v) ≤ (N.size+M+2)^d ∧
      B.Exec (state (request ctx r) true) (state (tree v) false) a (fare d M r (some (z,t)))



noncomputable def block (entry : T) (P : Draw.Block Pair.Port) (l : Bool) :=
  (Sample.block.seq (TreeIO.body (code (afterBody entry l))).draw).seq
    ((gates P false).again .second)

theorem screen (entry : T) (reader : All P d) (l : Bool) :
    Spec entry (block entry P l) (exponent entry d) l := by
  intro N M rh grh r ctx bits t z mode same f ok hit
  subst l
  rw [start f] at hit
  let l := inside mode
  unfold BitPrivateRankInput.rankThen thenRead at hit
  rcases ei : BitPrivateRankInput.rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope bits
      with _|⟨i,tail⟩ <;> rw [ei] at hit
  · contradiction
  change after r l rh grh i tail = some (z,t) at hit
  unfold after at hit
  have hi := Rank.drawn (s:=r.s) ei
  obtain ⟨a,eq,read⟩ := Sample.run ok.2.2.1 ok.2.1 ei
  have start := read.seq (decode l ok hi).draw
  rw [List.append_nil] at start
  let m := width (request ctx r)
  have size := size_bound entry l d N M m ok.2.1
  have charge := cost_bound entry l d N M m ok.2.1 (task r l i) (some (z,t)) r rfl
  unfold outputAt at start
  cases ht : got r i <;> rw [ht] at start hit
  · have sw : width (tree (.early false))≤trialRoom N (target l M) := by
      rw [show width (tree (.early false))=3 by rfl];unfold trialRoom;omega
    refine ⟨.early false,a,tail,eq,hit,by simp [labels],sw.trans size,?_⟩
    have go := start.seq (Suspend.bypass (P:=gates P false) (y:=tree (.early false)))
    rw [List.append_nil] at go
    exact go.mono ((show startup entry l M m + 1 ≤
      startup entry l M m + (bill false d (target l M) (task r l i) (some (z,t))+2+1) by omega).trans charge)
  · have valid : Point.Width (task r l i) (target l M) := by
      have h : Point.Width (task r l i) (pointCap l M) := point_width r l ok.2.2.1 i hi
      have u : pointCap l M≤target l M := by unfold target;omega
      exact ⟨h.point.trans u,h.base.trans u,h.y.trans u,h.Y.trans u,h.a.trans u,h.b.trans u⟩
    have guard : rawTest (task r l i).v=true := (Bool.and_eq_true _ _ |>.mp ht).2
    obtain ⟨v,b,u,he,e,labels,sz,go⟩ := gates_run (r:=r) (s:=task r l i)
      (rh:=rh) (grh:=grh) (l:=false) (bits:=tail) reader (payload_size l ok hi)
      valid ok.2.2.2.1 guard rfl (show (task r l i).play rh grh false tail=some (z,t) from hit)
    refine ⟨v,a++b,u,by rw [eq,he,List.append_assoc],e,labels,sz.trans size,?_⟩
    exact (start.seq (Suspend.once go)).mono charge

end BitTape.Trial.Auxiliary
#print axioms BitTape.Trial.Auxiliary.screen
