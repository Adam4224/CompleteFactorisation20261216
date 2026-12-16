module

public import PhysicalGuardDecision
public import TotientLoss
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. Conditional probability of all actual setup losses at
an admissible rational environment and compatible coefficient root,
including proper gcd branches. The integer proposal sampler is used
only once to transfer the full union of guard primes. -/
noncomputable section
namespace PhysicalAcceptedRoot
open Finset Real PhysicalFieldSetup PhysicalFieldSetupCoefficients
open PhysicalGuardDecision PhysicalGuardArithmetic PhysicalGuardUnion
open PhysicalFiniteSampler FiniteGaussianRoot VectorCoefficientLaw SamplerTransfer CompatibleFiniteRoots
open FifthIncoming FifthWindowCase FifthIncomingPublic
open PrivateVirtualUniform (indicator)
open scoped Classical BigOperators
set_option maxHeartbeats 2100000

def lost {N n : ℕ} [NeZero N] (Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  indicator (run (N:=N) Q r f xs≠.row (MainParentChildIncidences.tapeForm Q r f xs))

theorem price {N n : ℕ} [NeZero N] (Q r : ℕ) (f : FieldIncidences.Form (n+2)) {m σ : ℕ}
    (Y : ℝ) (yp : 0<Y) (rough : ∀p : ℕ,p.Prime → p∣N → Y≤p) :
    (∑i : Divisor N × Bool,6*(1/((tests Q r f).prime i:ℝ)+(m:ℝ)/σ))≤
      12*(N.size:ℝ)*(1/Y+(m:ℝ)/σ) := by
  have each (i : Divisor N × Bool) : 1/((tests Q r f).prime i:ℝ)≤1/Y :=
    one_div_le_one_div_of_le yp (rough i.1.val (prime i.1).out (inN i.1))
  have cmp:=sum_le_sum (s:=(univ : Finset (Divisor N × Bool))) (fun i _=>
    mul_le_mul_of_nonneg_left (add_le_add_left (each i) ((m:ℝ)/σ)) (by norm_num : (0:ℝ)≤6))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at cmp
  have cnt : (N.primeFactors.card:ℝ)≤N.size :=
    Nat.cast_le.mpr (TotientLoss.primeCount N (Nat.pos_of_ne_zero (NeZero.ne N))).le
  apply cmp.trans
  push_cast
  calc _ = 12*(N.primeFactors.card:ℝ)*(1/Y+(m:ℝ)/σ) := by ring
       _ ≤ _ := by gcongr

theorem bounded {N n M Q r : ℕ} [NeZero N] {b : Polynomial (ZMod 2)}
    (base : BaseFamily N n M b) (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (qu : IsUnit (Q:ZMod N))
    (odd : Odd N) {ι : Type*} [Fintype ι] (g : System ι (n+2)) (cop : g.modulus.Coprime N)
    (u : Sampler) (sp : 0<u.σ) (dj : n+2≤u.j)
    (flat : 2≤(u.σ:ℝ)/g.modulus)
    (width : log (1024*(((n+2:ℕ):ℝ)+1))≤Real.pi*((u.σ:ℝ)/g.modulus)^2)
    (imax : (g.index:ℝ)≤exp ((u.j:ℝ)^2))
    (Y : ℝ) (yp : 0<Y) (rough : ∀p : ℕ,p.Prime → p∣N → Y≤p) :
    let Qlaw := vector u.mean (n+2)
    let support := accepts id g.event
    let den := Qlaw (mask support (fun _=>1))
    0<den ∧ Qlaw (mask support (lost (N:=N) Q r (base.form Q r)))/den≤
      12*(N.size:ℝ)*(1/Y+(g.modulus:ℝ)/u.σ)+exp (-((u.j:ℝ)^9)) := by
  intro Qlaw support den
  let T:=tests (N:=N) Q r (base.form Q r)
  have two : IsUnit (2:ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr odd.coprime_two_left
  have anyHit (x : Fin (n+2)→ℤ) : any T x=lost (N:=N) Q r (base.form Q r) (listed x) := by
    have eq:=exact_event Q r (base.form Q r) x qu two (fieldAnchor base hq hr (listed x))
    let Z := MainParentChildIncidences.tapeForm Q r (base.form Q r) (listed x)
    by_cases hit : run (N:=N) Q r (base.form Q r) (listed x)≠.row Z
    · have val := eq.mpr hit
      rw [val]
      exact (if_pos hit).symm
    · have neg := mt eq.mp hit
      have av : any T x=0 := by
        change ¬any T x=1 at neg
        unfold any at neg ⊢
        exact if_neg (fun found => neg (if_pos found))
      rw [av]
      exact (if_neg hit).symm
  have agreement : mask support (PhysicalFiniteSampler.read id (any T))=mask support (lost (N:=N) Q r (base.form Q r)) := by
    funext xs
    by_cases present : support xs
    · simp only [mask,if_pos present,PhysicalFiniteSampler.read,id_eq]
      obtain eq := present.1
      exact (anyHit (decode (n+2) xs)).trans (congrArg (lost (N:=N) Q r (base.form Q r)) eq.symm)
    · simp only [mask,if_neg present]
  have bnd:=PhysicalGuardUnion.bounded T g (fun i=>cop.coprime_dvd_right (inN i.1)) u.j u.σ
    u.large sp dj u.w u.M u.capacity u.volume u.positive u.rounded flat width imax
  change 0<den ∧ Qlaw (mask support (PhysicalFiniteSampler.read id (any T)))/den≤_ at bnd
  rw [agreement] at bnd
  exact ⟨bnd.1,bnd.2.trans (add_le_add_left (price Q r (base.form Q r) Y yp rough) _)⟩
end PhysicalAcceptedRoot
