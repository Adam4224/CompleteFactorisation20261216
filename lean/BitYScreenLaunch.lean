module

public import BitYScreenEntry
public import BitYSourceMount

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

variable {bits : List Bool}
noncomputable def launchBody := (((leCode.app (index 6)).app (index 12)).branch ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((T.tag 0).literal.mk ((index 2).mk T.nil.literal))).app (T.arg.snd.lam.app (index 3)))) (((((index 8).app (index 6)).app ((index 0).fst.lam.app (index 1))).app (index 2)).app (T.arg.snd.lam.app (index 3))))
noncomputable def dispatch := (((((((((selectTag (index 3).fst [((index 3).app (index 0)).lam.app (index 3).snd.fst, ((index 2).app (index 0)).lam.app (index 3).snd.fst, ((((((index 3).app (index 2)).app (index 1)).app T.nil.literal).lam.lam.lam.app (index 3).snd.fst).app (index 3).snd.snd.fst).app (index 3).snd.snd.snd.fst]).lam.lam.lam.lam.app (index 3)).app ((index 3).app (index 0)).lam).app ((index 2).app (index 0)).lam).app ((((index 3).app (index 2)).app (index 1)).app T.nil.literal).lam.lam.lam).lam.lam.lam.lam.app (T.arg.fst.lam.app (index 0))).app ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((T.tag 0).literal.mk ((index 0).mk T.nil.literal))).app (T.arg.snd.lam.app (index 1)))).lam).app ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((T.tag 2).literal.mk (((T.tag 1).literal.mk ((index 0).mk T.nil.literal)).mk T.nil.literal))).app (T.arg.snd.lam.app (index 1)))).lam).app launchBody.lam.lam.lam)
noncomputable def slots := (optionUse.app request).app dispatch.lam
noncomputable def slotBody := YPrograms.code.BitPrivateSlotInput.slotInput.right.right.right.right.right.right.right.right
noncomputable def slotEnv (p : Plan) (a : ℕ) (g l t ρ : T) (bits : List Bool) :=
  frameN slotBody [num p.N,.nil,p.cap,g,l,t,num a,.bits bits] ρ

def Settled (p : Plan) (z : T) (B : ℕ) : Prop :=
  (z=.nil ∨ ∃ reason bits, z=answerT (.pair (.tag 2) (.pair reason .nil)) bits) ∨
    ∃ v c, Funded p c v ∧ p.budget c≤B ∧ BitYSource.Reply v c.rows z

def Closed (p : Plan) (code env : T) (K : ℕ) :=
  ∃ z i B, Within code env z i ∧ Settled p z B ∧ i+B≤K

def extra (p : Plan) (n : ℕ) := 38*p.N.size+15*n.size+500

theorem launch_body (s : State a) (state : StateR a s u) (ok : launchable p.N s)
    (f : Funded p c t) (source : BitYSource.Source p.N l p.launch)
    (pos : 0<a) (fit : a≤p.N) (cop : a.Coprime p.N)
    (l₀ : Within (index 8) ρ l 18) (a₀ : Within (index 6) ρ (num a) 14)
    (N₀ : Within (index 12) ρ (num p.N) 26) (t₀ : Within (index 2) ρ t 6)
    (u₀ : Within (index 1) ρ u 4)
    (w₀ : Within (index 3) ρ (.pair (launchT t u) (.bits bits)) 8) :
    Closed p launchBody ρ (p.launch+p.budget c+extra p c.rows) := by
  obtain ⟨_,_,_,_,_,_,_,z,d,e,h,j,pay,res⟩ :=
    source s ok pos fit cop u.left state.1 t c.rows f.rows bits
  have check := le_apply a₀ N₀
  rw [decide_eq_true fit] at check
  have fs : Within ((index 0).fst.lam.app (index 1)) ρ u.left 9 := .app .lam u₀ Within.arg.fst
  have ts : Within (T.arg.snd.lam.app (index 3)) ρ (.bits bits) 13 := .app .lam w₀ Within.arg.right
  exact ⟨z,_,p.budget c,check.yes (j.run (h.run (e.run (d.run l₀ a₀) fs) t₀) ts),
    Or.inr ⟨t,c,f,le_rfl,res⟩,by unfold extra; omega⟩
end BitYScreen
#print axioms BitYScreen.launch_body
