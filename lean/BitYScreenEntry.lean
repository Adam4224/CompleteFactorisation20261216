module

public import BitYScreenRun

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
open BitYDelayed (delay tail)
open MainPrivateScreenScan (printedOrder)
open MainPrivateScreenReports (initial)

noncomputable def runBody := YPrograms.code.BitLiteralWindowScan.run.right.right.right.right.right.right.right.right.right
noncomputable def runEnv (p : Plan) (a : ℕ) (g t ρ : T) (pos : 0<a) (bits : List Bool) :=
  frameN runBody [num p.N,num a,.nil,p.cap,g,ids printedOrder,t,stateTree (initial a pos),.bits bits] ρ

theorem started (big : 0<p.N) (pos : 0<a) (fit : a≤p.N) (gate : Gate p g) (f : Funded p c t)
    (ρ : T) (bits : List Bool) :
    Paid p a c.rows runBody (runEnv p a g t ρ pos bits) (p.fee 5+p.budget c+250) := by
  let e := runEnv p a g t ρ pos bits
  let q := stepContext p a g e
  let cap := BitYDelayCost.closure tail (ids printedOrder) e
  have n := indexed 8 (ρ:=e) (x:=num p.N) rfl
  have m := indexed 7 (ρ:=e) (x:=num a) rfl
  have x := indexed 5 (ρ:=e) (x:=p.cap) rfl
  have y := indexed 4 (ρ:=e) (x:=g) rfl
  have st := indexed 1 (ρ:=e) (x:=stateTree (initial a pos)) rfl
  have tape := indexed 0 (ρ:=e) (x:=T.bits bits) rfl
  have code : Within (((((YPrograms.code.BitLiteralWindowScan.run._f.app (index 8)).app (index 7)).app
      T.nil.literal).app (index 5)).app (index 4)) e (worker q) 68 :=
    (.app (.app (.app (.app (.app .lam n .lam) m .lam) .literal .lam) x .lam) y .lam)
  have table : Within (((BitYDelayed.call tail).lam.lam.app (index 3)).app
      (((((YPrograms.code.BitLiteralWindowScan.run._f.app (index 8)).app (index 7)).app
      T.nil.literal).app (index 5)).app (index 4))) e
      (.pair (lamN 2 stepBody) (frameN (lamN 3 stepBody) [ids printedOrder,prior printedOrder q cap] q)) 122 :=
    BitYDelayCost.enter (indexed 3 (ρ:=e) rfl) code (arranged printedOrder q cap)
      (Call.body .lam) (Call.body .lam)
  obtain ⟨out,i,B,h,res,pay⟩ := run big fit gate e cap printedOrder f _ (state_repr (initial a pos)) bits
  have ct := indexed 2 (ρ:=e) (x:=t) rfl
  rw [show printedOrder.length=5 by decide] at pay
  exact ⟨out,_,B,Within.app (.app (.app table ct .lam) st .lam) tape h,res,by omega⟩

theorem order (ρ : T) :
    Within YPrograms.code.MainPrivateScreenScan.printedOrder ρ (ids printedOrder) 30000 := by
  have p := within_eval% YPrograms.code.MainPrivateScreenScan.printedOrder at ρ using [BitYPre.mod_apply]
  exact p.mono (by decide)

noncomputable def request := (((((((((YPrograms.code.BitLiteralWindowScan.run.app (index 8)).app (index 2)).app T.nil.literal).app (index 6)).app (index 5)).app YPrograms.code.MainPrivateScreenScan.printedOrder).app (index 3)).app ((YPrograms.code.MainPrivateScreenReports.initial.app (index 2)).app T.nil.literal)).app (index 1))
variable {bits : List Bool}
theorem requested (big : 0<p.N) (pos : 0<a) (fit : a≤p.N) (gate : Gate p g) (f : Funded p c t)
    (N₀ : Within (index 8) ρ (num p.N) 18) (a₀ : Within (index 2) ρ (num a) 6)
    (c₀ : Within (index 6) ρ p.cap 14) (g₀ : Within (index 5) ρ g 12)
    (ct : Within (index 3) ρ t 8) (w₀ : Within (index 1) ρ (.bits bits) 4) :
    Paid p a c.rows request ρ (p.fee 5+p.budget c+31000) := by
  have s : Within ((YPrograms.code.MainPrivateScreenReports.initial.app (index 2)).app T.nil.literal)
      ρ (stateTree (initial a pos)) 40 :=
    (Within.app (.app .lam a₀ .lam) .literal (.mk .literal (Within.outer.left.mk
      (.mk .literal (.mk .literal (.mk .literal .literal)))))).mono (by decide)
  obtain ⟨out,K,B,h,res,pay⟩ := started big pos fit gate f ρ bits
  exact ⟨out,_,B,Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam N₀ .lam) a₀ .lam)
    .literal .lam) c₀ .lam) g₀ .lam) (order ρ) .lam) ct .lam) s .lam) w₀ h,res,by omega⟩
end BitYScreen
#print axioms BitYScreen.requested
