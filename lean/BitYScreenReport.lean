module

public import BitYScreenResume

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open BitYPre (indexed add_apply lt_apply le_apply)
open MainPrivateScreenScan (bumpVisit bumpLaunch zeroCounts)
open MainPrivateScreenReports (launchable)
open BitPrivateBandTest (ready passes)
variable {p : Plan} {c : Counts} {x y z l g r e cap : T} {P B K m n : ℕ}
variable {js : List (Fin 5)} {bits : List Bool}

def afterFee (p : Plan) := passFee p.N.size+updateFee p.N.size+BitYVisit.price p.digits 40+1000

theorem report (pos : 0<p.N) (fit : a≤p.N) (f : Funded p c t) (room : c.visits i<p.caps.visits i)
    (s : State a) (state : StateR a s u)
    {r : Report p.N i s.remaining} (hr : ReportR p.N i s.remaining r v) (ok : Nice r)
    (run : Run p a js (stepContext p a g e) cap) (ts : List Bool) :
    Paid p a c.rows reportBody
      (link (.pair v (.bits bits)) reportBody (nextEnv i js (stepContext p a g e) cap t u (.bits ts)))
      (p.fee js.length + p.budget (bumpVisit c i) + afterFee p) := by
  let z := stepContext p a g e
  let m := nextEnv i js z cap t u (.bits ts)
  let h := link (.pair v (.bits bits)) reportBody m
  let st := BitLiteralWindowScan.update pos i s r
  let y := link (stateTree st) storeCount h
  let tc := BitYVisit.updated c i t
  let q := link tc decideNext y
  have upd := updating pos s r state hr h
  have fst : Within (T.arg.fst.lam.app (index 0)) h v 7 :=
    .app .lam .arg Within.arg.left
  have paid := Within.app (.app (.app (.app (.app (.app .lam (indexed 16 (ρ:=h) (x:=num p.N) rfl) .lam)
    (indexed 15 (x:=num a) rfl) .lam) .literal .lam) (indexed 6 (x:=num i.val) rfl) .lam)
    (indexed 3 (x:=u) rfl) .lam) fst upd
  have cap₁ := update_bound fit ok
  have inc := BitYVisit.filled (ρ:=y) (j:=i) f.visits f.width
  have bump := Within.app (.app .lam (indexed 5 (ρ:=y) (x:=t) rfl) .lam)
    (indexed 7 (x:=num i.val) rfl) inc
  have complete := route (i:=i) (v:=v) (bits:=bits) fit run (f.visit room) st (state_repr st)
    (indexed 3 (ρ:=q) rfl) (indexed 0 rfl) (indexed 1 rfl)
    (indexed 2 rfl) (indexed 17 rfl) (indexed 18 rfl) (indexed 8 rfl)
  obtain ⟨out,K,B,j,res,total⟩ := complete
  exact ⟨out,_,B,Within.app .lam paid (.app .lam bump j),res,by unfold afterFee; omega⟩

noncomputable def optionUse := ((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app (index 3)).app ((index 1).app (index 2))).app (((index 1).app (index 0)).app (index 3)).lam).lam.lam.lam.lam.app (index 1)).app (index 0)).app T.nil.literal.lam).app ((index 0).app (index 1)).lam.lam).lam.lam
noncomputable def onGate := (optionUse.app gateCall).app reportBody.lam

theorem read (pos : 0<p.N) (fit : a≤p.N) (f : Funded p c t) (room : c.visits i<p.caps.visits i)
    (s : State a) (state : StateR a s u) (gate : Gate p g)
    (run : Run p a js (stepContext p a g e) cap) (ts : List Bool) :
    Paid p a c.rows onGate (nextEnv i js (stepContext p a g e) cap t u (.bits ts))
      (p.fee js.length+p.budget c+afterFee p+600) := by
  let h := nextEnv i js (stepContext p a g e) cap t u (.bits ts)
  obtain ⟨y,call,hit⟩ := gate_call (i:=i) (w:=ts) gate s fit state (indexed 11 (ρ:=h) rfl)
    (indexed 5 rfl) (indexed 2 rfl) (indexed 1 rfl)
  have price := debit_visit p c room
  rcases hit with rfl | ⟨r,v,w,rfl,hr,ok⟩
  · have stop := within_eval% onGate at h using [call]
    exact ⟨.nil,_,0,stop,Or.inl ⟨rfl,rfl⟩,by omega⟩
  · obtain ⟨out,K,B,j,res,total⟩ := report (bits:=w) pos fit f room s state hr ok run ts
    have yes := within_eval% onGate at h using [call,j]
    exact ⟨out,_,B,yes,res,by omega⟩

end BitYScreen
#print axioms BitYScreen.read
