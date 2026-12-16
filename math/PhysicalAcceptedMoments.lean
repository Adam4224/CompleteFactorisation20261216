module

public import PhysicalAcceptedRoot
public import AcceptedCountTransfer
public import OriginalFiniteCoefficientLaw

@[expose] public section

/-! Astra 6.2. Accepted and proposed count moments on the actual
integer coefficient law at fixed rational data and compatible roots.
The guard probability bound charges proper factors as well as rejects. -/
noncomputable section
namespace PhysicalAcceptedMoments
open Finset Real PhysicalFieldSetup FiniteExpectation OriginalFieldLaw
open FifthIncoming FifthWindowCase FifthIncomingPublic
open CompatibleFiniteRoots PhysicalFiniteSampler VectorCoefficientLaw FiniteGaussianRoot
open OriginalFiniteCoefficientLaw (vectors)
open scoped Classical BigOperators

def rootLaw {ι : Type*} [Fintype ι] {d : ℕ} (g : System ι d)
    (σ j : ℕ) (sp : 0<σ) (jp : 0<j) :=
  conditioned (vectors σ j sp jp d) (accepts id g.event)

def accept {N n : ℕ} [NeZero N] (Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  run (N:=N) Q r f xs=.row (MainParentChildIncidences.tapeForm Q r f xs)

def debit (N σ j m : ℕ) (Y : ℝ) := 12*(N.size:ℝ)*(1/Y+(m:ℝ)/σ)+exp (-((j:ℝ)^9))

theorem rejection {N n M Q r : ℕ} [NeZero N] {b : Polynomial (ZMod 2)}
    (base : BaseFamily N n M b) (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (qu : IsUnit (Q:ZMod N))
    (odd : Odd N) {ι : Type*} [Fintype ι] (g : System ι (n+2)) (cop : g.modulus.Coprime N)
    (j σ : ℕ) (large : 64≤j) (sp : 0<σ) (dj : n+2≤j)
    (flat : 2≤(σ:ℝ)/g.modulus)
    (width : log (1024*(((n+2:ℕ):ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2)
    (imax : (g.index:ℝ)≤exp ((j:ℝ)^2))
    (Y : ℝ) (yp : 0<Y) (rough : ∀p : ℕ,p.Prime → p∣N → Y≤p) :
    let p:=rootLaw g σ j sp ((by decide : 0<64).trans_le large)
    1-p.prob (accept (N:=N) Q r (base.form Q r))≤debit N σ j g.modulus Y := by
  intro p
  let jp:0<j := (by decide : 0<64).trans_le large
  have bound:=DyadicCoefficientDraw.proposal_bounds sp jp
  let u : Sampler := ⟨j,σ,fun a=>(DyadicCoefficientDraw.weight σ j a:ℝ),DyadicCoefficientDraw.proposalSize σ j,large,
    by exact_mod_cast bound.1,by exact_mod_cast bound.2,fun _ h=>(DyadicCoefficientDraw.weights sp h).1,
    fun _ h=>(DyadicCoefficientDraw.weights sp h).2⟩
  have bnd:=PhysicalAcceptedRoot.bounded base hq hr qu odd g cop u sp dj flat width imax Y yp rough
  let P:=vectors σ j sp jp (n+2)
  let S:=accepts id g.event
  let A:=accept (N:=N) Q r (base.form Q r)
  let bad:=PhysicalAcceptedRoot.lost (N:=N) Q r (base.form Q r)
  have pos : 0<P.prob S := by
    change 0<P.mean _
    rw [OriginalFiniteCoefficientLaw.original]
    exact bnd.1
  have loss : P.mean (keep S bad)/P.prob S≤debit N σ j g.modulus Y := by
    change P.mean _/P.mean _≤_
    rw [OriginalFiniteCoefficientLaw.original,OriginalFiniteCoefficientLaw.original]
    exact bnd.2
  have meanEq : (conditioned P S).mean bad=P.mean (keep S bad)/P.prob S :=
    (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans (conditionalIntegral P S bad))
  have comp:=AcceptedCountTransfer.complement p A
  change p.prob A+p.mean bad=1 at comp
  change (conditioned P S).mean bad=_ at meanEq
  change 1-p.prob A≤_
  have b : p.mean bad≤debit N σ j g.modulus Y := meanEq.le.trans loss
  linarith only [comp,b]

theorem moments {α : Type*} (p : Law α) (A : α→Prop) (Z : α→ℝ) (M δ c : ℝ)
    (z0 : ∀x∈p.support,0≤Z x) (z1 : ∀x∈p.support,Z x≤M) (m0 : 0≤M)
    (floor : c*M≤p.mean Z) (loss : 1-p.prob A≤δ)
    (dsmall : δ≤1/2) (room : 18*δ≤c) :
    0<p.prob A ∧
    p.prob A*(conditioned p A).prob (fun x=>(conditioned p A).mean Z/2< |Z x-(conditioned p A).mean Z|)≤
      p.prob (fun x=>p.mean Z/3< |Z x-p.mean Z|) ∧
    p.prob A*((conditioned p A).mean (fun x=>(Z x)^2)/((conditioned p A).mean Z)^2)≤
      (81/64:ℝ)*(p.mean (fun x=>(Z x)^2)/(p.mean Z)^2) := by
  have a : (1/2:ℝ)≤p.prob A := by linarith only [loss,dsmall]
  have ap:= (by norm_num : (0:ℝ)<1/2).trans_le a
  have μ:=p.mean_nonneg z0
  have fitted : (1-p.prob A)*M≤p.prob A*(p.mean Z/9) := calc
    _ ≤ δ*M := mul_le_mul_of_nonneg_right loss m0
    _ ≤ (1/2)*(p.mean Z/9) := by nlinarith only [mul_le_mul_of_nonneg_right room m0,floor]
    _ ≤ _ := mul_le_mul_of_nonneg_right a (div_nonneg μ (by norm_num))
  exact ⟨ap,AcceptedCountTransfer.half_tail p A Z z0 z1 ap fitted,
    AcceptedCountTransfer.relative_second p A Z z0 z1 ap fitted⟩
end PhysicalAcceptedMoments
