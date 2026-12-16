module

public import BitYScreenLoop
public import BitYPrivateGateRate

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
def GateHit (p : Plan) (i : Fin 5) (a : ℕ) (y : T) :=
  y=.nil ∨ ∃ (r : Report p.N i a) (v : T) (w : List Bool), y=answerT v w ∧ ReportR p.N i a r v ∧ Nice r

def Gate (p : Plan) (g : T) :=
  ∀ (i : Fin 5) (a : ℕ), 0<a → a≤p.N → ∀ w : List Bool, ∃ l m n y A B C D,
    Call g (num i.val) l A ∧ Call l (num a) m B ∧ Call m .nil n C ∧ Call n (.bits w) y D ∧
    GateHit p i a y ∧ A+B+C+D≤p.gate i+10

def gateFn (k N : ℕ) (ρ : T) :=
  T.pair (lamN 3 countedGateBody) (frameN (lamN 4 countedGateBody) [.nil,.nil,num k,num N] ρ)

theorem gate_ready (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ d, ∀ k N cols L ρ, Gate ⟨k,N,cols,d,L⟩ (gateFn k N ρ) := by
  obtain ⟨d,h⟩ := paid_gate_counted rh grh
  refine ⟨d,?_⟩
  intro k N cols L ρ i a pos fit w
  let s : ScreenCase := ⟨⟨k,N,i⟩,a,fit⟩
  let p : Plan := ⟨k,N,cols,d,L⟩
  have use : Within countedGateBody (countedGateEnv ⟨k,N,i⟩ a w ρ)
      (reportTape (BitPrivatePaidScreen.gate rh grh k N i a pos w)) (p.gate i) := h s pos w ρ
  have shape : GateHit p i a (reportTape (BitPrivatePaidScreen.gate rh grh k N i a pos w)) := by
    cases got : BitPrivatePaidScreen.gate rh grh k N i a pos w with
    | none => exact Or.inl rfl
    | some z =>
      obtain ⟨r,t⟩ := z
      exact Or.inr ⟨r,_,t,rfl,⟨rfl,rfl,trivial⟩,gate_shape rh grh pos fit got⟩
  exact ⟨_,_,_,_,1,1,1,p.gate i,Call.body .lam,Call.body .lam,Call.body .lam,Call.body use,shape,
    by change 1+1+1+p.gate i≤p.gate i+10; omega⟩

noncomputable def gateCall := (((((index 11).app (index 5)).app ((index 0).snd.fst.lam.app (index 2))).app T.nil.literal).app (index 1))

theorem gate_call (gate : Gate p g) (s : State a) (fit : a≤p.N) (state : StateR a s u)
    (gateAt : Within (index 11) ρ g 24) (iAt : Within (index 5) ρ (num i.val) 12)
    (sAt : Within (index 2) ρ u 6) {w : List Bool} (tape : Within (index 1) ρ (.bits w) 4) :
    ∃ y, Within gateCall ρ y (p.gate i+100) ∧ GateHit p i s.remaining y := by
  obtain ⟨_,_,_,_,_,_,_,_,c,d,h,j,z,lim⟩ := gate i s.remaining s.remaining_pos ((limits s).2.2.trans fit) w
  have rem : Within ((index 0).snd.fst.lam.app (index 2)) ρ (num s.remaining) 12 := by
    rw [← show u.right.left=num s.remaining from state.2.1]
    exact .app .lam sAt Within.arg.snd.fst
  exact ⟨_,(j.run (h.run (d.run (c.run gateAt iAt) rem) .literal) tape).mono (by omega),z⟩
end BitYScreen
#print axioms BitYScreen.gate_ready
