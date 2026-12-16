module

public import BitTapePrivateEntrySite
public import BitTapePrivateSourceHeader
public import BitTapeAuxPatchIO

@[expose] public section

/-! Private itinerary at a reached prime. Skipping a cut consumes a level
without consuming a draw or installing a return frame. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num integer residue)
open TreeIO (state width)
open BitYCost (Call Within)
open BitYBackend (Rate)
open BitYSource.Forms (region)
open BitYSource.Climb (recursor)
open BitPrivateNumberSchedule (top schedule)
open BitYNumber (topTree schedTree)
open Source (outTree Dispatched dispatchTree childRequest invoke)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitPrivateTopInput (slope)
open BitPrivateSinglePrime (slot)
open MainRoutedSchedule (route)
open BitYSource
open BitYSource.Rank (Request)
open BitCantorBudgetedTrial (execute)
open BitPrivateRecursiveInput (launch legalTest)
open Filter
set_option maxRecDepth 35000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 90000
variable {k N M h j p q : ℕ} {D : T}
namespace Setting
variable (a : Setting k N)

open BitYPre (succ_apply size_apply)
open Rank.Region (inner outer inner_run outer_run prep_bound overhead)
open BitXCode (succCode sizeCode)
def header (l : Bool) (d : T) :=
  let n := d.snd.snd.snd.fst
  let bad := d.snd.snd.snd.snd.fst
  let inp := d.snd.snd.snd.snd.snd.fst
  T.mk d.fst (.mk d.snd.fst (.mk d.snd.snd.fst (.mk (.app succCode (.app succCode n))
    (.mk (.mk (.literal (Forms.body l)) inp) bad))))

theorem head_run (l : Bool) {x ρ : T} {i : ℕ} (u : Within x ρ a.data i) :
    Within (header l x) ρ (region N a.bad l a.s).header (6*i+30*a.s.n+100) := by
  have n := u.right.right.right.left
  have d := succ_apply (succ_apply n)
  have z := u.right.right.right.right
  have mk := u.left.mk (u.right.left.mk (u.right.right.left.mk
    (d.mk ((Within.mk (Within.literal (y:=Forms.body l)) z.right.left).mk z.left))))
  have h := BitYPre.size_self a.s.n
  have b := BitYPre.size_self (a.s.n+1)
  exact mk.mono (by omega)

def convertBody : T :=
  let z := T.snd .arg
  let v := z.snd.snd.snd
  let r := v.snd.snd.snd
  let b := r.snd.snd.snd.snd.snd.fst
  let req := T.mk (.fst .arg) (.mk v.fst (.mk v.snd.fst r))
  .mk req (.mk z.fst (.mk z.snd.fst (.mk z.snd.snd.fst b)))
def convert := T.pair convertBody .nil

theorem convert_run (u : T) (r : Request N) (i m n : ℕ) (g : r.params.g=.nil) :
    Call convert (.pair u (Rank.packed r i m n))
      (dispatchTree (.frame u r i m n)) 200 := by
  have e : ({r.params with g:=.nil} : Point.Params N)=r.params := by rw [←g]
  apply Call.body
  have t : Within .arg (TreeIO.frame convertBody (.pair u (Rank.packed r i m n)) .nil)
      (.pair u (Rank.packed r i m n)) 2 := Within.arg
  have z := t.right
  have v := z.right.right.right
  have b := v.right.right.right
  have req := t.left.mk (v.left.mk (v.right.left.mk b))
  rw [←e] at req
  exact (req.mk (z.left.mk (z.right.left.mk (z.right.right.left.mk
    b.right.right.right.right.right.left)))).mono (by omega)

def emitBody (l : Bool) : T :=
  let y := T.snd (.snd .arg)
  let d := T.fst (.snd .arg)
  let reg := T.mk (header l d) (.mk y.fst (.mk y.snd.fst (.mk y.snd.snd (.literal .nil))))
  .app (.literal convert) (.mk (.fst .arg) (.app (.lam (if l then inner else outer)) reg))
def emit (l : Bool) := T.pair (emitBody l) .nil
def arg (l : Bool) (h j p s : ℕ) (y : T) := T.pair (a.ctx l h j)
  (.pair a.data (.pair (num p) (.pair (num s) y)))
def cost (N M : ℕ) := overhead N M+100*M+600

theorem outer_ok {y : T} {i : Fin 5} (vis : a.Visible D M)
    (hy : RTop (top k N i) y) (p : ℕ) :
    Call (emit false) (a.arg false N.size.size (route i) p (slope p a.s.Q a.s.r).val y)
      (dispatchTree (a.start p i)) (cost N M) := by
  apply Call.body
  let b := a.arg false N.size.size (route i) p (slope p a.s.Q a.s.r).val y
  let ρ := TreeIO.frame (emitBody false) b .nil
  have t : Within .arg ρ b 2 := .arg
  have x := t.right.right
  have u := a.head_run false t.right.left
  have prep := outer_run hy (region N a.bad false a.s) p (slope p a.s.Q a.s.r).val (a.upper i) .nil ρ
  have z := Within.app .lam (u.mk (x.left.mk (x.right.left.mk (x.right.right.mk Within.literal)))) prep
  have h := prep_bound (N:=N) (l:=0) (c:=0) (Nat.zero_le M) (Nat.zero_le M)
  have n := vis.fits.bound.2.1
  exact ((convert_run _ (a.first p i) _ _ _ rfl).run Within.literal (t.left.mk z)).mono
    (by unfold cost;omega)

theorem inner_ok {y : T} (vis : a.Visible D M)
    (hy : RFrame ((schedule k N).atLevel j).frame y) (hj : j≤N.size.size+5)
    (p : ℕ) (s : ZMod p) (h : ℕ) :
    Call (emit true) (a.arg true h j p s.val y)
      (dispatchTree (a.stage p s h j)) (cost N M) := by
  apply Call.body
  let b := a.arg true h j p s.val y
  let ρ := TreeIO.frame (emitBody true) b .nil
  have t : Within .arg ρ b 2 := .arg
  have x := t.right.right
  have u := a.head_run true t.right.left
  have prep := inner_run hy (region N a.bad true a.s) p s.val (a.lower h j) .nil ρ
  have z := Within.app .lam (u.mk (x.left.mk (x.right.left.mk (x.right.right.mk Within.literal)))) prep
  have w := ((BitYNumber.tables vis.size).widths.level j hj).2
  have bd := prep_bound (N:=N) w.lower w.cut
  have n := vis.fits.bound.2.1
  exact ((convert_run _ (a.later p s h j) _ _ _ rfl).run Within.literal (t.left.mk z)).mono
    (by unfold cost;omega)

end Setting
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.Setting.inner_ok
#print axioms BitTape.Private.Entry.Setting.outer_ok
