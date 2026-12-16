module

public import BitYScreenGate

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
open BitYDelayCost (Prepare)
variable {js : List (Fin 5)} {bits : List Bool}

def Plan.visitFee (p : Plan) := updateFee p.N.size + passFee p.N.size +
  counterPrice p.k p.N + BitYVisit.price p.digits 40 + 50*p.digits+4500

def Plan.fee (p : Plan) (n : ℕ) := p.finalFee+900+n*p.visitFee

def Run (p : Plan) (a : ℕ) (js : List (Fin 5)) (e cap : T) := ∀ {c : Counts} {t u : T},
    Funded p c t → ∀ s : State a, StateR a s u → ∀ bits : List Bool,
    Paid p a c.rows stepBody (env js e cap t u (.bits bits)) (p.fee js.length+p.budget c)

def recur := (((((T.arg.app T.nil.literal).lam.app (index 3)).app (index 0)).app (index 1)).app (T.arg.snd.lam.app (index 2)))

theorem resume (run : Run p a js e cap) (f : Funded p c t)
    (s : State a) (state : StateR a s u)
    (old : Within (index 3) ρ (prev js e cap) 8) (ct : Within (index 0) ρ t 2)
    (st : Within (index 1) ρ u 4) (ar : Within (index 2) ρ (.pair v (.bits bits)) 6) :
    Paid p a c.rows recur ρ (p.fee js.length+p.budget c+100) := by
  obtain ⟨y,K,B,h,reply,total⟩ := run f s state bits
  have next : Within ((T.arg.app T.nil.literal).lam.app (index 3)) ρ
      (.pair (lamN 2 stepBody) (frameN (lamN 3 stepBody) [ids js,prior js e cap] e)) (8+1+16+1+21) :=
    BitYDelayCost.request old (arranged js e cap) (Call.body .lam) (Call.body .lam)
  have tape : Within (T.arg.snd.lam.app (index 2)) ρ (.bits bits) 11 := .app .lam ar Within.arg.right
  exact ⟨y,_,B,Within.app (.app (.app next ct .lam) st .lam) tape h,reply,by omega⟩

noncomputable def decideNext := (((YPrograms.code.instDecidableEqBool.app ((((YPrograms.code.BitPrivateBandTest.passes.app (index 17)).app (index 18)).app (index 8)).app (index 1))).app (T.bit true).literal).branch ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((T.tag 0).literal.mk ((index 0).mk T.nil.literal))).app (T.arg.snd.lam.app (index 2)))) (((((T.arg.app T.nil.literal).lam.app (index 3)).app (index 0)).app (index 1)).app (T.arg.snd.lam.app (index 2))))
noncomputable def storeCount := decideNext.lam.app ((YPrograms.code.MainPrivateScreenScan.bumpVisit.app (index 5)).app (index 7))
noncomputable def reportBody := storeCount.lam.app ((((((YPrograms.code.BitLiteralWindowScan.update.app (index 16)).app (index 15)).app T.nil.literal).app (index 6)).app (index 3)).app (T.arg.fst.lam.app (index 0)))

theorem route (fit : a≤p.N) (run : Run p a js e cap)
    (f : Funded p c t) (s : State a) (state : StateR a s u)
    (old : Within (index 3) ρ (prev js e cap) 8) (ct : Within (index 0) ρ t 2)
    (st : Within (index 1) ρ u 4) (ar : Within (index 2) ρ (.pair v (.bits bits)) 6)
    (x : Within (index 17) ρ (num a) 36) (y : Within (index 18) ρ (num p.N) 38)
    (j : Within (index 8) ρ (num i.val) 18) :
    Paid p a c.rows decideNext ρ (p.fee js.length+p.budget c+passFee p.N.size+500) := by
  have h := passed p.N i s state le_rfl (Nat.size_le_size fit) ρ
  have test := equality (Within.app (.app (.app (.app .lam x .lam) y .lam) j .lam) st h)
  cases ok : passes p.N i s with
  | false =>
    rw [ok] at test
    have z : Within (T.arg.snd.lam.app (index 2)) ρ (.bits bits) 11 := .app .lam ar Within.arg.right
    have reply : Within ((pairCode.app ((T.tag 0).literal.mk ((index 0).mk T.nil.literal))).app (T.arg.snd.lam.app (index 2))) ρ (.pair (dropT t) (.bits bits)) 28 := Within.app (.app .lam (Within.mk (Within.literal (y:=T.tag 0)) (ct.mk (.literal (y:=T.nil)))) .lam)
      z (Within.mk Within.outer.left Within.arg)
    exact ⟨answerT (dropT t) bits,_,_,test.no (.app .lam reply (.mk .arg .literal)),
      Or.inr ⟨_,bits,rfl,.discard f rfl⟩,by omega⟩
  | true =>
    rw [ok] at test
    obtain ⟨o,K,B,l,r,pay⟩ := resume run f s state old ct st ar
    exact ⟨o,_,B,test.yes l,r,by omega⟩
end BitYScreen
#print axioms BitYScreen.route
