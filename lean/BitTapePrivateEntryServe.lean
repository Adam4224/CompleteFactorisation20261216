module

public import BitTapePrivateEntryCharge
public import BitTapePrivateEntryTicket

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

open Genus (width_num)
open BitTape.Private.Class (width_int)
open Rank.Region (capacity)
open BitYPublic.Floor.Strip (size tree)
open BitYPre (size_self)

open Source (Boundary Work Ticket Price output bill boundary_fail)
open LateInternalGatePrices (genus)
open Rank.Region (innerCount outerCount scale overhead)
open Rank (localCount)
open Climb (amount step move toll testMax)
open Allowance (primePrice alpha)
open BitReachedDescentCharge (perLaunchBudget)
open BitYBackend (Cost)
open ScreenReport (All)
open Trial.Auxiliary (select_exec)
variable {P J : Draw.Block Pair.Port} {e d F Z V t : ℕ}

def reserved (D : T) (e d k N M h j : ℕ) :=
  usage k N (fixed D e d N M) (routeTime N M) (space D d N M) h j
def rootFee (D : T) (e d N M : ℕ) :=
  total N (fixed D e d N M) (routeTime N M) (space D d N M)
abbrev Runs (D : T) (P : Draw.Block Pair.Port) (e d N M : ℕ) :=
  Work (dispatch D) (controller D P) N (area D d N M) (space D d N M) (fixed D e d N M)

def Promise (D : T) (P : Draw.Block Pair.Port) (e d M h j : ℕ) :=
  ∀ (p : ℕ) (s : ZMod p), 0<p → p.size≤3*N.size+1 → ∀ key, width key≤ area D d N M →
    Call (dispatch D) key (dispatchTree (a.skip p s h j)) (area D d N M) →
    Runs D P e d N M h key (invoke (a.skip p s h j) (a.once true)) (reserved D e d k N M h j)

theorem room (D : T) (d N M : ℕ) : span N M≤ area D d N M := by unfold area;omega

theorem children (vis : a.Visible D M) (l : Bool) (hj : h+j≤ N.size.size+5)
    (ih : a.Promise D P e d M h j) (p : ℕ) (s : ZMod p)
    (hp : p.Prime) (small : p.size≤3*N.size+1) :
    Runs D P e d N M h (a.childKey l h j p s) (a.branch l h j p s) (reserved D e d k N M h j) := by
  have kw := (a.child_bound vis l hj small hp.pos s).trans (room D d N M)
  have go := (a.next_get vis l hj small hp.pos s).mono (show childCost N M+20≤ area D d N M by unfold area;omega)
  have cap : fixed D e d N M≤ reserved D e d k N M h j := usage_le _ _ _ _ _ _ _
  rw [a.child l h j p s hp]
  unfold choose at go ⊢
  by_cases lo : p≤2^(schedule k N).terminal
  · rw [ite_eq_left lo] at go ⊢
    cases l
    · have x : width (T.pair .nil .nil) ≤ area D d N M := by
        rw [TreeIO.pair_width,TreeIO.nil_width];unfold area;omega
      exact Work.extend (Work.empty ⟨kw,x,go⟩) (Nat.zero_le _) cap
    · exact Work.extend (Work.fail (boundary_fail kw go)) (Nat.zero_le _) cap
  rw [ite_eq_right lo] at go ⊢
  by_cases hi : p≤2^(schedule k N).maxLabel
  · rw [ite_eq_left hi] at go ⊢
    exact ih p s hp.pos small _ kw go
  rw [ite_eq_right hi] at go ⊢
  exact Work.extend (Work.fail (boundary_fail kw go)) (Nat.zero_le _) cap

theorem promise (vis : a.Visible D M) (reader : All P d) (e : ℕ) (hj : h+j≤ N.size.size+5) :
    a.Promise D P e d M h j := by
  induction h generalizing j with
  | zero =>
    intro p s pos small key kw go
    exact Work.extend (Work.fail (boundary_fail kw go)) le_rfl (usage_le _ _ _ _ _ _ _)
  | succ h ih =>
    intro p s pos small key kw go
    have hj' : h+(j+1)≤ N.size.size+5 := by omega
    have prev := ih hj'
    rw [skip] at go ⊢
    by_cases high : p≤2^((schedule k N).atLevel (j+1)).bits
    · rw [ite_eq_left high] at go ⊢
      by_cases low : p≤2^((schedule k N).atLevel (j+1)).frame.cut
      · rw [ite_eq_left low] at go ⊢
        exact (prev p s pos small _ kw go).extend (Nat.le_succ _) (carry_le _ _ _ _ _ _ _)
      rw [ite_eq_right low] at go ⊢
      obtain ⟨fit,ok⟩ := a.later_ok vis hj' small pos s
      have bnd : Boundary (dispatch D) key (a.stage p s h (j+1)) (area D d N M) :=
        ⟨kw,fit.trans (room D d N M),go⟩
      have kids := a.children vis true hj' prev
      have step := Work.serve (U:=reserved D e d k N M h (j+1)) (h:=h) ok.2.2.2.2 bnd (a.ticket reader ok) kids
      exact step.extend le_rfl (stage_le k N (fixed D e d N M) (routeTime N M) (space D d N M) h j)
    rw [ite_eq_right high] at go ⊢
    exact Work.extend (Work.fail (boundary_fail kw go)) (Nat.zero_le _) (usage_le _ _ _ _ _ _ _)

theorem serve (vis : a.Visible D M) (tag : a.Marked) (reader : All P d) (e : ℕ)
    (bound : ∀ i, Start.price 0 N 0 0 (top k N) (schedule k N) i+1≤ primePrice 0 N 0 0)
    (hp : p.Prime) (le : p≤ N) :
    Runs D P e d N M (N.size.size+1) (a.rootKey p) (a.source p) (rootFee D e d N M) := by
  let i := slot N p
  have hj := Nat.add_le_add_left (Choose.route_le i) N.size.size
  obtain ⟨fit,ok⟩ := a.first_ok vis hp le i
  have go := (a.root_get vis tag hp le).mono (show bootCost N M+20≤ area D d N M by unfold area;omega)
  have bnd : Boundary (dispatch D) (a.rootKey p) (a.start p i) (area D d N M) :=
    ⟨(a.root_bound vis le).trans (room D d N M),fit.trans (room D d N M),go⟩
  have kids := a.children vis false hj (a.promise vis reader e hj)
  have step := Work.serve (U:=reserved D e d k N M N.size.size (route i)) (h:=N.size.size)
    ok.2.2.2.2 bnd (a.ticket reader ok) kids
  rw [root]
  exact step.extend le_rfl (start_le (F:=fixed D e d N M) (Z:=routeTime N M) (V:=space D d N M) i (bound i))

end Setting
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.Setting.serve
