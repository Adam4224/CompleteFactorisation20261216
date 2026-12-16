module

public import RootIncomingExcess
public import IntegratedGridResidual

@[expose] public section

/-! Astra 6.2. Equations (18) and (19) applied to actual polynomial
incidences. All input moments here concern unweighted complete bands. -/
noncomputable section
namespace GridDescent
open Finset FiniteExpectation OriginalFieldLaw MarkedRootEnergy IncomingBandLaw CommonFieldStep
open FieldIncidences DescendantRecurrence JointDescent RootIncomingExcess
open scoped BigOperators Classical
variable {E F J : Type*} [DecidableEq J]

def unweighted (M : Level E F J d) (q : ℕ) (j : J) (z : Tape (Tape E ℕ) F) :=
  unitBand (M.form ⟨z.1.1,z.2⟩) (M.points j z.1.1) (M.parents j) M.y q z.1.2

structure BandInputs (M : Level E F J d) (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (K err h : ℝ) where
  a : J→ℝ
  b : J→ℝ
  proxy : J→Tape (Tape E ℕ) F→ℝ
  population : Tape E ℕ→ℝ
  H : Tape E ℕ→ℝ
  k : ℝ
  n : ℝ
  v : ℝ
  σ : ℝ
  kz : 0≤k
  vz : 0≤v
  sz : 0≤σ
  az : ∀j∈M.bands,0≤a j
  bz : ∀j∈M.bands,0≤b j
  octave : ∀j∈M.bands,∀l∈M.parents j,1/(M.T j*M.c j l)≤a j
  clip : ∀z∈(tapeLaw M p c q qp).support,∀j∈M.bands,proxy j z≤k*b j*population z.1
  raw : ∀z∈(residueEnv p q qp).support,population z≤n+|H z|
  flat : ∀z∈(residueEnv p q qp).support,rootWeight M c q z≤h
  rationalEnergy : integral (tapeLaw M p c q qp) (weight M c q) (fun z => (H z.1)^2)≤v^2
  bandResidual : ∀j∈M.bands,integral (tapeLaw M p c q qp) (weight M c q)
    (fun z => (unweighted M q j z-proxy j z)^2)≤(σ*b j)^2
  price : k*(∑j∈M.bands,a j*b j)*n≤K/q
  errorPrice : (∑j∈M.bands,a j*b j)*(k*v+σ)≤err/q

theorem atPrime (M : Level E F J d) (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (B : ℕ→Tape E F→Prop) {K err h : ℝ} (ep : 0≤err)
    (a : BandInputs M p c q qp K err h) :
    let bad := ∑s∈range q,(joint p c).prob (fun z => M.root q s z ∧ B s z)
    (∑s∈range q,(joint p c).mean (keep (fun z => M.root q s z ∧ B s z) (M.incoming q s))) ≤
      (K/q)*bad+(Real.sqrt h*err)/q := by
  intro mass
  let P := tapeLaw M p c q qp
  let w := weight M c q
  let I := observe (M.incoming q)
  let A := ∑j∈M.bands,a.a j*a.b j
  have az : 0≤A := sum_nonneg (fun j hj => mul_nonneg (a.az j hj) (a.bz j hj))
  have wz (z) (_ : z∈P.support) : 0≤w z := nonnegativeDensity _ _ (Nat.cast_nonneg q) _
  have mem (z) (hz : z∈P.support) : z.1∈(residueEnv p q qp).support := (mem_sigma.mp hz).1
  have score (z) (_ : z∈P.support) : I z≤∑j∈M.bands,a.a j*unweighted M q j z :=
    sum_le_sum (fun j hj => bandUpper _ _ _ _ _ _ _ _ (a.octave j hj))
  have en := excess P w M.bands a.a a.b (unweighted M q) a.proxy I (fun z => a.H z.1)
    (fun z => a.population z.1) wz a.kz a.vz a.sz a.az a.bz score a.clip
    (fun z hz => a.raw z.1 (mem z hz)) a.rationalEnergy a.bandResidual
  have cut : integral P w (fun x => (max (I x-K/q) 0)^2)≤(err/q)^2 := by
    apply (MarkedRootEnergy.mono P w _ _ wz (fun x _ =>
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right (0:ℝ) (sub_le_sub_left a.price (I x))) 2)).trans
    exact en.trans (pow_le_pow_left₀ (mul_nonneg az (add_nonneg (mul_nonneg a.kz a.vz) a.sz)) a.errorPrice 2)
  have selected := selectionAtPrime M p c q qp B (div_nonneg ep (Nat.cast_nonneg _)) cut
  let chi := fun (s : ℕ) (z : Tape E F) => if B s z then (1:ℝ) else 0
  have ch (s) : keep (M.root q s) (chi s) = fun z => if M.root q s z ∧ B s z then 1 else 0 := by
    funext z;by_cases r : M.root q s z <;> by_cases b : B s z <;> simp [keep,chi,r,b]
  have ident := disintegrate M p c q qp chi
  simp only [ch] at ident
  have massEq : mass=integral P w (observe chi) := by
    apply Eq.trans _ ident.symm
    apply sum_congr rfl;intro s _
    apply (joint p c).congr;intro z _
    by_cases b : M.root q s z ∧ B s z <;> simp [b]
  have massBound : mass≤h := by
    apply massEq.le.trans
    apply (P.mono (g := fun _ => h) _).trans_eq (P.mean_const h)
    intro z hz
    have flat : w z≤h := a.flat z.1 (mem z hz)
    have hz' := (wz z hz).trans flat
    by_cases good : B z.1.2 ⟨z.1.1,z.2⟩ <;> simp [observe,chi,good,flat,hz']
  apply selected.trans
  apply add_le_add_right
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt massBound) ep) (Nat.cast_nonneg _)

theorem debit (M : Level E F J d) (p : Law E) (c : E→Law F) (Q : Finset ℕ)
    (prime : ∀q∈Q,q.Prime) (B : ℕ→ℕ→Tape E F→Prop) (O : J→ℕ→ℕ→Tape E F→Prop)
    {K err h c₀ : ℝ} (ep : 0≤err) (pos : 0<c₀)
    (ref : ∀z∈(joint p c).support,∀j∈M.bands,∀l∈M.parents j,∀t∈range l,M.root l t z →
      ¬O j l t z → c₀*(M.T j*M.c j l/l)≤M.μ c j l t z.1)
    (data : ∀q,(hq : q∈Q) → BandInputs M p c q (prime q hq).pos K err h) :
    (joint p c).mean (fun z => ∑j∈M.bands,activeBand M c O Q B j z)≤
    (joint p c).mean (fun z => ∑j∈M.bands,ownBand M c O j z)+
    (4/c₀)*(K*mass M p c Q B+(Real.sqrt h*err)*(∑q∈Q,1/(q:ℝ))) := by
  apply integrate (joint p c) M.bands Q (activeBand M c O Q B) (ownBand M c O) M.root B M.test
    (show 0≤4/c₀ by positivity)
  · intro z hz j hj
    exact M.perBand c j hj z Q prime B O pos (ref z hz j hj)
  · intro q hq
    exact atPrime M p c q (prime q hq).pos (B q) ep (data q hq)

end GridDescent
#print axioms GridDescent.atPrime
#print axioms GridDescent.debit
