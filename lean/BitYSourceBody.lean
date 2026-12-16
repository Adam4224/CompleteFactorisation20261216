module

public import BitYSourceVerify

@[expose] public section

/-! The whole source call, including the first failed descent or the
verifier on actual completed records, with all three counts threaded. -/
namespace BitYSource
open BitXCode BitYCost BitYPublic
open BitYPre (indexed succ_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitYSetup.Field (OutcomeR)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open SmallFactorStreamedTrials (Input)
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {N Q r a m K : ℕ} {fs : SmallPart.Factors} {f : Trial N} {on : Prop}
  {g c d x y z v ρ : T} {i j : ℕ} {bits : List Bool}

open BitYSparse (volume)

def body := T.app (.lam verifyTerm)
  (.app (.app (.app Prime.code (index 4)) (index 2)) .arg)

def code := lambdas 9 body
def cap (N Q r : ℕ) (p g ρ : T) :=
  frame g (lambdas 4 body) (frame (num r) (lambdas 5 body) (frame (num Q) (lambdas 6 body)
    (frame p (lambdas 7 body) (frame (num N) (lambdas 8 body) ρ))))
def closure (N Q r : ℕ) (p g ρ : T) := T.pair (lambdas 3 body) (cap N Q r p g ρ)
def entered (a : ℕ) (v c b u : T) :=
  frame b body (frame c body.lam (frame v body.lam.lam (frame (num a) body.lam.lam.lam u)))

def price (N Q r a length K b m : ℕ) :=
  Prime.price length K + verifyFee N Q r a b m + 50

theorem ran (pos : 0<N) (h : Prime.Calls on f g fs K)
    (hv : RL RPair fs v) (hc : c.right.right.left=num m)
    {b : ℕ} (w : on → ∀ rs t,primes f fs bits=some (.row rs,t) → volume rs≤b)
    (p ρ : T) (a Q r : ℕ) :
    ∃ y j, Within body (entered a v c (.bits bits) (cap N Q r p g ρ)) y j ∧
       good c m N Q r a fs (primes f fs bits) y ∧ (on → j≤price N Q r a fs.length K b m) := by
  let e := entered a v c (.bits bits) (cap N Q r p g ρ)
  obtain ⟨z,i,u,r₀,le⟩ := Prime.visit (bits:=bits) h hv
    (indexed 4 (ρ:=e) rfl) (indexed 2 rfl) Within.arg
  obtain ⟨out,j,ev,ok,small⟩ := verify_run (b:=b) (on:=on) (m:=m) (a:=a) (Q:=Q) (r:=r)
    (fs:=fs) pos r₀ hc (Within.arg (f:=.pair verifyTerm e))
    (indexed 2 rfl) (indexed 9 rfl) (indexed 7 rfl) (indexed 6 rfl) (indexed 4 rfl)
    (fun rs t hit=>⟨(BitYSparse.primes_origin f fs bits t rs hit).1,fun paid=>w paid rs t hit⟩)
  refine ⟨_,_,Within.app .lam u ev,ok,fun paid=>?_⟩
  have h₁ := le paid
  have h₂ := small paid
  unfold price
  omega

abbrev RPrime (N : ℕ) := Arrow RN fun _ => RInput (OutcomeR N RWord)
abbrev Rule := Arrow RN fun {N}=>Arrow (Erased (0<N)) fun _=>Arrow RN fun _=>Arrow RN fun _=>
  Arrow (RPrime N) fun _=>Arrow RN fun _=>Arrow (RL RPair) fun _=>Arrow RCount fun _=>RInput (RSlot N)

theorem rule (ρ : T) : Realizes Rule (@source) code ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  intro pos p _
  apply Realizes.lam
  rintro Q _ rfl
  apply Realizes.lam
  rintro r _ rfl
  apply Realizes.lam
  intro f g hg
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  intro fs v hv
  apply Realizes.lam
  intro t c hc
  apply Realizes.lam
  intro bits b hb
  obtain rfl := input_eq hb
  have h : Prime.Calls False f g fs 0 := by
    intro pe _ xs
    obtain ⟨v,e,hv⟩ := hg pe.1 _ rfl
    obtain ⟨u,z,hu⟩ := hv xs _ (bool_bits xs)
    obtain ⟨i,hi⟩ := app_call e
    obtain ⟨j,hj⟩ := app_call z
    exact ⟨_,_,_,_,hi,hj,hu,False.elim⟩
  obtain ⟨_,_,ev,ok,_⟩ := ran (bits:=bits) (m:=t.rows) (b:=0) pos h hv hc.2.2.1
    False.elim p ρ a Q r
  exact ⟨_,ev.value,ok.2 t hc⟩

end
end BitYSource
set_option linter.hashCommand false in
#print axioms BitYSource.rule
