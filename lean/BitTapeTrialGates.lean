module

public import BitTapeTrialWidth

@[expose] public section

/-! Run one rational report unconditionally once a point is valid.
An algebraic report runs only after the first acceptance. -/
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

def code (p : T) := T.pair p .nil
def first (P : Draw.Block Pair.Port) := Suspend.step (code beforeRat) (code afterRat) P
def second (P : Draw.Block Pair.Port) (l : Bool) :=
  Suspend.step (code beforeAlg) (code (afterAlg l)) P
def firstFee (N M : ℕ) := Suspend.price (code beforeRat) (code afterRat) (trialRoom N M)
def secondFee (l : Bool) (N M : ℕ) :=
  Suspend.price (code beforeAlg) (code (afterAlg l)) (trialRoom N M)
def ratResult (s : Task N) (rat : Report) :=
  if acceptTest s.y s.a rat.factors then state (mid s rat) true else state (tree (.early false)) false

theorem model (d : ℕ) : Point.Model (ScreenReport.cost d) d := fun _ _ _ _ _=>le_rfl

theorem first_run (reader : All P d) (le : width (payload s)≤M) (h : Point.Width s M)
    (ev : s.first rh grh bits=some (rat,t)) :
    ∃ a, bits=a++t ∧ (first P).Exec (state (payload s) true) (ratResult s rat) a
      (firstFee N M+reportFactor d N M*genus s.y) := by
  obtain ⟨a,e,run⟩ := reader rh grh false N s.base s.y s.a ev
  have bound : ScreenReport.cost d false N s.base s.y s.a ≤ reportFactor d N M * genus s.y :=
    native_bound (model d) h.base h.y h.a
  have g := Point.report_ok rh grh false N s.base s.y s.a rat bits t ev
  have w := request_size s h false
  have pay : width (payload s)≤trialRoom N M := by unfold trialRoom;omega
  have reply : width (ScreenReport.output rat)≤trialRoom N M := by
    have := output_bound g;unfold trialRoom;omega
  have u : 70≤trialRoom N M := by unfold trialRoom;omega
  have v : cost N ≤ trialRoom N M := by unfold trialRoom;omega
  have ac := after_rat s g
  refine ⟨a,e,?_⟩
  unfold yes at ac
  unfold ratResult
  split_ifs at ac ⊢
  · exact Suspend.active (before_rat s) (run.mono bound) ac pay w reply (mid_size g le) u v
  · have sw : width (tree (.early false))≤trialRoom N M := by
      rw [show width (tree (.early false))=3 by rfl];unfold trialRoom;omega
    exact Suspend.active (before_rat s) (run.mono bound) ac pay w reply sw u v

theorem second_run (reader : All P d) (le : width (payload s)≤M) (h : Point.Width s M)
    (bad : s.bad.natAbs.size≤N.size^3+1) (g : proper N rat) (l : Bool)
    (ev : s.second rh grh bits=some (alg,t)) :
    ∃ a, bits=a++t ∧ (second P l).Exec (state (mid s rat) true)
      (state (tree (last l s rat alg)) false) a
      (secondFee l N M+reportFactor d N M*reportScale s.fast s.base s.Y) := by
  have properAlg := s.second_ok rh grh alg bits t ev
  have ac := after_alg l s rat properAlg bad
  have b := before_alg s rat
  have w := request_size s h true
  have sw := last_size l s g properAlg le
  have pay := mid_size g le
  have u : 100≤trialRoom N M := by unfold trialRoom;omega
  have v : cost N ≤ trialRoom N M := by unfold trialRoom;omega
  unfold next at b
  unfold Task.second at ev
  split_ifs at ev b
  · obtain ⟨a,e,run⟩ := reader rh grh s.fast N s.base s.Y s.b ev
    have bound := native_bound (N:=N) (fast:=s.fast) (model d) h.base h.Y h.b
    have reply : width (ScreenReport.output alg)≤trialRoom N M := by
      have := output_bound properAlg;unfold trialRoom;omega
    exact ⟨a,e,Suspend.active b (run.mono bound) ac pay w reply sw u v⟩
  · change some (_,bits) = some (alg,t) at ev
    cases ev
    have blank : width Point.blank≤trialRoom N M := by
      rw [show width Point.blank=5 by rfl];unfold trialRoom;omega
    exact ⟨[],rfl,(Suspend.inactive P b ac pay blank sw u v).mono (Nat.le_add_right _ _)⟩

def gates (P : Draw.Block Pair.Port) (l : Bool) :=
  (first P).seq ((second P l).again .second)
def scale (l : Bool) (d N M : ℕ) :=
  firstFee N M+secondFee l N M+reportFactor d N M+trialRoom N M+20
def bill (l : Bool) (d M : ℕ) (s : Task N) (e : BitYSource.Frame.Event N) :=
  scale l d N M*genus s.y + expense (scale l d N M*reportScale s.fast s.base s.Y) 0 e

theorem scale_small {S : Type} {w f m : S→ℕ} (l : Bool) (d : ℕ)
    (hn : Small w (fun i=>(f i).size)) (hm : Small w m) :
    Small w (fun i=>scale l d (f i) (m i)) := by
  have r := room_small (f:=f) hn hm
  have fac := (Small.const 2).mul (((((hn.add hm).add hm).add hm).add (.const 2)).pow d)
  exact (((((Suspend.small _ _ r).add (Suspend.small _ _ r)).add fac).add r).add (.const 20))

open FifthRecursiveSourceTransaction (Result)

theorem reserved (l : Bool) (d M : ℕ) (s : Task N) (e : BitYSource.Frame.Event N) :
    firstFee N M+reportFactor d N M*genus s.y + 2 ≤ bill l d M s e := by
  have g : 0<genus s.y := by unfold genus; positivity
  have a := Nat.le_mul_of_pos_right (firstFee N M) g
  have b := Nat.le_mul_of_pos_right 20 g
  unfold bill scale
  simp only [Nat.add_mul]
  omega

theorem combined (l : Bool) (d M : ℕ) (s : Task N) (rat : Report) (g : proper N alg)
    (t : List Bool) :
    firstFee N M+reportFactor d N M*genus s.y + 1 +
    (secondFee l N M+reportFactor d N M*reportScale s.fast s.base s.Y+2+1) ≤
      bill l d M s (s.post l rat (some (alg,t))) := by
  have charge (v : ℕ) : expense v 0 (s.post l rat (some (alg,t)))=v := by
    cases h : acceptTest s.Y s.b alg.factors
    · rw [Point.refuse g h];change 1*v+0*0=v;omega
    · rw [s.win l rat g h,Point.accepted_cost,Nat.add_zero]
  have g₀ : 0<genus s.y := by unfold genus; positivity
  have a := Nat.le_mul_of_pos_right (firstFee N M) g₀
  have b := Nat.le_mul_of_pos_right 20 g₀
  have c := Nat.le_mul_of_pos_right (secondFee l N M) (scale_pos s.fast s.base s.Y)
  rw [bill,charge]
  unfold scale
  simp only [Nat.add_mul]
  omega

theorem gates_run (reader : All P d) (le : width (payload s)≤M) (h : Point.Width s M)
    (bad : s.bad.natAbs.size≤N.size^3+1) (ok : rawTest s.v=true)
    (same : r.params=s.toParams) {z : Result N Unit}
    (ev : s.play rh grh l bits=some (z,t)) :
    ∃ (v : Plan) (a u : List Bool), bits=a++u ∧
      finish l r v u=some (z,t) ∧
      (∀ q∈labels v,q.Prime ∧ q.size≤3*N.size+1) ∧
      width (tree v) ≤ trialRoom N M ∧
      (gates P l).Exec (state (payload s) true) (state (tree v) false) a
        (bill l d M s (some (z,t))) := by
  rw [s.start rh grh l ok] at ev
  rcases hit : s.first rh grh bits with _|⟨rat,u⟩ <;> rw [hit] at ev
  · change Point.applyFrame l none=some (z,t) at ev
    rw [Point.none_frame] at ev;contradiction
  have g := Point.report_ok rh grh false N s.base s.y s.a rat bits u hit
  obtain ⟨a,ea,x⟩ := first_run reader le h hit
  unfold ratResult at x
  cases test : acceptTest s.y s.a rat.factors <;> rw [test] at x
  · rw [Point.reject_rat g test] at ev
    have w : width (tree (.early false))≤trialRoom N M := by
      rw [show width (tree (.early false))=3 by rfl];unfold trialRoom;omega
    have step := x.seq (Suspend.bypass (P:=second P l) (y:=tree (.early false)))
    rw [List.append_nil] at step
    exact ⟨.early false,a,u,ea,ev,by simp [labels],w,step.mono (reserved _ _ _ _ _)⟩
  rw [s.trial rh grh l g test] at ev
  rcases got : s.second rh grh u with _|⟨alg,v⟩ <;> rw [got] at ev
  · change Point.applyFrame l none=some (z,t) at ev
    rw [Point.none_frame] at ev;contradiction
  obtain ⟨b,eb,y⟩ := second_run reader le h bad g l got
  have ga := s.second_ok rh grh alg u v got
  have price := combined l d M s rat ga v
  rw [ev] at price
  refine ⟨last l s rat alg,a++b,v,by rw [ea,eb,List.append_assoc],?_,?_,
    last_size l s g ga le,(x.seq (Suspend.once y)).mono price⟩
  · unfold last
    split
    next e => rw [exact_finish r s l same];rw [s.win l rat ga e] at ev;exact ev
    next e =>
      rw [Point.refuse ga (Bool.eq_false_iff.mpr e)] at ev
      exact ev
  · unfold last
    split
    · exact labels_ok ga s
    · simp [labels]

end BitTape.Trial
#print axioms BitTape.Trial.gates_run
