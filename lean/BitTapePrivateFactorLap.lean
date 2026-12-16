module

public import BitTapePrivateFactorStep
public import BitTapeChoice

@[expose] public section

/-! One source invocation per consecutive factor, preserving both
order and multiplicity. The full fair suffix need never be copied. -/
noncomputable section
namespace BitTape.Private.FactorScan
open BitXCode (T num)
open TreeIO (width state frame fee)
open BitYCost (Call Within)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open SmallPart (Factors)
open Source (outTree)
open BitTape.Genus (width_num)
open BitTape.Pair (Port)
open BitReachedDescentCharge (perLaunchBudget)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500
variable {N W : ℕ} {p : Pe} {fs : Factors} {rs : Records}
    {P : Draw.Block Port} {ctx : T}

def one (P : Draw.Block Port) :=
  (ScreenReport.keep ((TreeIO.body selectCode).draw.seq P)).seq (TreeIO.body resumeCode).draw
def active (v : View Port Cell) := (v .second).isSome
def idle := (Order.Control.one (fun (_ : View Port Cell) _ => Cmd.stay)).draw
def lap (P : Draw.Block Port) :=
  (TreeIO.body guardCode).draw.seq (Draw.Block.choose active (one P) idle)
def block (P : Draw.Block Port) :=
  (TreeIO.body beginCode).draw.seq ((lap P).again .second)
def reach (N W h : ℕ) := 4*span N W h+14*N.size+120
def tick (N W h : ℕ) :=
  fee guardCode (reach N W h)+5*span N W h+fee selectCode (reach N W h)+
    fee resumeCode (reach N W h)+32
def controller (N W h : ℕ) :=
  fee beginCode (reach N W h)+1+(N.size+1)*tick N W h+1

theorem boot (h : Fits N W fs []) (ctx : T) :
    (TreeIO.body beginCode).Exec (state (input ctx fs) true)
      (state (snapshot ctx fs []) true) (fee beginCode (reach N W (width ctx))) := by
  have g := (h.widths ctx).1
  apply Elliptic.fire (begin_call ctx fs)
  unfold reach
  simp only [input,snapshot,TreeIO.pair_width] at g ⊢
  omega

theorem exit_run (P : Draw.Block Port) (ctx : T) (h : Fits N W [] rs) :
    (lap P).Travel .second (state (snapshot ctx [] rs) true)
      (state (tree (N:=N) (.row rs)) false) [] (tick N W (width ctx)) := by
  have g := (h.widths ctx).1
  have b := h.done
  have exit := Elliptic.fire (stop_call N ctx rs)
    (show _ ≤ reach N W (width ctx) by unfold reach span; unfold span at g;omega)
  let y := state (tree (N:=N) (.row rs)) false
  have stop : idle.Exec y y [] 1 := (Order.Control.exec (fun _ _ => .stay) y y (by intro i;rfl)).draw
  have run := exit.draw.seq (Draw.Block.choose_no (P:=one P) (show active (peek y)=false by rfl) stop)
  exact (Draw.Block.Exec.travel (i:=Port.second) run (by nofun)).mono (by unfold tick;omega)

theorem one_exec (h : Fits N W (p::fs) rs) {o : Outcome N Word}
    {u : List Bool} (fit : width (outTree o) ≤ W)
    (read : P.Exec (state (.pair ctx (num p.1)) true) (state (outTree o) false) u (perLaunchBudget N)) :
    (one P).Exec (state (snapshot ctx (p::fs) rs) true)
      (state (resume ctx p fs rs o).1 (resume ctx p fs rs o).2) u
      (5*span N W (width ctx)+fee selectCode (reach N W (width ctx))+
        fee resumeCode (reach N W (width ctx))+perLaunchBudget N+16) := by
  have ⟨g,le⟩ := h.widths ctx
  have arg := width_num p.1
  have ll := Nat.size_le_size (h.valid p List.mem_cons_self).2.1
  have enter := Elliptic.fire (select_call ctx p fs rs)
    (show _ ≤ reach N W (width ctx) by
      rw [TreeIO.pair_width];unfold reach;simp only [span] at g ⊢;omega)
  have final : width (resume ctx p fs rs o).1 ≤ span N W (width ctx) := by
    cases o with
    | row w => exact ((h.advance fit).widths ctx).1
    | failed => exact fit.trans (by unfold span bound;omega)
    | factor => exact fit.trans (by unfold span bound;omega)
  have leave := Elliptic.fire (resume_call ctx p fs rs o)
    (show _ ≤ reach N W (width ctx) by
      rw [TreeIO.pair_width];unfold reach;simp only [span,bound] at g final ⊢;omega)
  have call := (ScreenReport.keep_exec (enter.draw.seq read)).seq leave.draw
  rw [List.nil_append,List.append_nil] at call
  exact call.mono (by unfold ScreenReport.keepCost;omega)

theorem lap_exec (h : Fits N W (p::fs) rs) {o : Outcome N Word}
    {u : List Bool} (fit : width (outTree o) ≤ W)
    (read : P.Exec (state (.pair ctx (num p.1)) true) (state (outTree o) false) u (perLaunchBudget N)) :
    (lap P).Travel .second (state (snapshot ctx (p::fs) rs) true)
      (state (resume ctx p fs rs o).1 (resume ctx p fs rs o).2) u
      (tick N W (width ctx)+perLaunchBudget N) := by
  have g := (h.widths ctx).1
  have ok := Elliptic.fire (guard_call ctx p fs rs)
    (show _ ≤ reach N W (width ctx) by unfold reach;omega)
  have test : active (peek (state (snapshot ctx (p::fs) rs) true))=true := rfl
  have run := ok.draw.seq (Draw.Block.choose_yes (D:=idle) test (one_exec h fit read))
  rw [List.nil_append] at run
  exact (Draw.Block.Exec.travel (i:=Port.second) run (by nofun)).mono (by unfold tick;omega)
end BitTape.Private.FactorScan
#print axioms BitTape.Private.FactorScan.lap_exec
