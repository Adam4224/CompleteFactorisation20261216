module

public import SmallFactorStreamedWalk
public import SmallFactorFairConfidence
public import SmallFactorConductorReduction

@[expose] public section

/-! Astra 6.2. All-input recognition on one bounded fair word. The output
is a verified factored divisor. Its cofactor is rough except with the
stated probability. This prices random input length separately from the
physical transition cost of genus-two arithmetic. -/
noncomputable section
namespace SmallFactorStreamedGuarantee
open SmallFactorStreamedWalk SmallFactorFairTree SmallFactorFairConfidence
open SmallFactorTreePrice SmallFactorBranch PrivateVirtualUniform Filter
open FairStoppedSuffix FairStoppedSuffix.Reader
open scoped Classical Topology

theorem reads (r : Reader α) (w : List Bool) (h : r.depth≤w.length) :
    ∃ v rest,r.read w=some (v,rest) := by
  induction r generalizing w with
  | done x=>exact ⟨x,w,rfl⟩
  | draw l u il iu=>
    cases w with
    | nil=>simp [Reader.depth] at h
    | cons b w=>
      have room : l.depth≤w.length ∧ u.depth≤w.length := by simpa [Reader.depth] using h
      cases b with
      | false=>exact il w room.1
      | true=>exact iu w room.2

def budget (a y L : ℕ) := 2*a.size*bitsPerNode a y L

def output (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L a : ℕ) (p : 0<a) (w : List Bool) :=
  (execute rh grh y L a a p w).map (fun z=>SmallPart.extract y z.1)

theorem every_word (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L a : ℕ)
    (p : 0<a) (w : List Bool) (len : budget a y L≤w.length) :
    ∃ f r,output rh grh y L a p w=some (f,r) ∧ SmallPart.verified y f ∧ SmallPart.value f*r=a := by
  have room:=(SmallFactorFairTree.depth rh grh y L a a a p le_rfl).trans
    ((Nat.mul_le_mul_right _ (chargeBits p)).trans len)
  obtain ⟨v,rest,seen⟩:=reads _ w room
  rw [agrees] at seen
  exact ⟨_,_,by simp [output,seen],SmallPart.extractSound y v⟩

theorem all_inputs_of_dispatcher (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (price : ProbeTowerCoarseRecognition.DispatcherPrice) :
    ∀ᶠ y : ℕ in atTop,∀(a L : ℕ)(p : 0<a),
      uniform (budget a y L) (fun w=>match output rh grh y L a p w with
        | none=>1 | some (_,r)=>indicator (¬SmallPart.Rough y r)) ≤
       (2*(a.size:ℝ))/(2^(128*L):ℝ) := by
  filter_upwards [price] with y branch
  intro a L p
  let r:=walk rh grh y L a a p
  let m:=budget a y L
  have room : r.depth≤m:=(SmallFactorFairTree.depth rh grh y L a a a p le_rfl).trans
    (Nat.mul_le_mul_right _ (chargeBits p))
  have uniformPrice:=uniform_suffix r m 0 room (fun v _=>loss y v)
  simp only [Nat.add_zero,uniform_const] at uniformPrice
  have compare : uniform m (fun w=>match output rh grh y L a p w with
      | none=>1 | some (_,q)=>indicator (¬SmallPart.Rough y q))≤r.mean (loss y) := by
    rw [←uniformPrice]
    apply FairCursorLaw.uniform_mono
    intro w len
    obtain ⟨v,rest,seen⟩:=reads r w (len ▸ room)
    have phys : execute rh grh y L a a p w=some (v,rest) := by rw [←agrees];exact seen
    simp only [output,phys,Option.map_some,seen]
    change indicator (¬SmallPart.Rough y (SmallPart.extract y v).2)≤ indicator (¬SmallPart.safe y v)
    rw [SmallPart.completeIff]
  let s:=2^(128*L)
  have pos : 0<s:=Nat.pow_pos (by decide)
  have ep : 0≤1/(s:ℝ):=by positivity
  have nodePrice := block_bound y L s pos (fun v hp=>branch v L hp)
  have near:=recursive rh grh y L ep nodePrice a a p le_rfl
  have limit : (charge a:ℝ)≤2*a.size := by exact_mod_cast chargeBits p
  apply (compare.trans near).trans
  have t:=mul_le_mul_of_nonneg_right limit ep
  simpa only [s,Nat.cast_pow,Nat.cast_ofNat,mul_one_div] using t

theorem all_inputs (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (stark : LPPStarkGeometry.Proposition42) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    ∀ᶠ y : ℕ in atTop,∀(a L : ℕ)(p : 0<a),
      uniform (budget a y L) (fun w=>match output rh grh y L a p w with
        | none=>1 | some (_,r)=>indicator (¬SmallPart.Rough y r)) ≤
       (2*(a.size:ℝ))/(2^(128*L):ℝ) :=
  all_inputs_of_dispatcher rh grh (SmallFactorConductorReduction.dispatcher rh stark picard geometry)

end SmallFactorStreamedGuarantee
set_option linter.hashCommand false in
#print axioms SmallFactorStreamedGuarantee.all_inputs
