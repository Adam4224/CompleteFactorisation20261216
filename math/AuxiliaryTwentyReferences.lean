module

public import AuxiliaryPrintedProfile

@[expose] public section

/-! Astra 6.2. The rounded rational and algebraic reference factors at every
actual auxiliary level, including simultaneous source and incoming prices. -/
noncomputable section
namespace AuxiliaryTwentyReferences
open AuxiliaryPrintedProfile AuxiliaryPrintedScales Filter Real IntegerInputScales
open FifthIncoming FifthOwnRationalPopulation
open scoped Topology Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

def requests (r : Row) (N q p : ℕ) : Prop :=
  if r.source then p≤parentCap r N ∧ q≤childCap r N else p=1 ∧ q≤parentCap r N

theorem compare {δ E δ' E' : ℝ} (d0 : 0<δ) (e0 : 0<E) (d1 : 0<δ') (e1 : 0<E') (lt : E<E') :
    ∀ᶠ N : ℕ in atTop,alphabet δ E N≤alphabet δ' E' N := by
  filter_upwards [((alphabetScale δ E d0 e0).eventually_lt (alphabetScale δ' E' d1 e1) lt),
    timeTop.eventually_gt_atTop 0] with N l hp
  have h := (div_lt_div_iff_of_pos_right hp).mp l
  have a0 : 0<(alphabet δ E N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have a1 : 0<(alphabet δ' E' N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact Nat.cast_le.mp ((log_lt_log_iff a0 a1).mp h).le

theorem requestCaps {r : Row} (hr : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀ q p : ℕ,0<q → 0<p → requests r N q p →
    log (p:ℝ)+log (q:ℝ)≤logBudget r N ∧ q≤alphabet mainD 2048 N ∧ p≤alphabet mainD 2048 N := by
  have h := realRow hr
  have b := h.2.2.2.1
  have t := h.2.2.2.2.1
  have dp := constants.2.2.1
  filter_upwards [compare (posDegree r).2 h.2.2.1 dp (by norm_num : (0:ℝ)<2048) (b.trans_lt (by norm_num)),
    compare (posDegree r).1 h.2.1 dp (by norm_num : (0:ℝ)<2048) (t.trans (b.trans_lt (by norm_num)))] with N P T
  intro q p qp pp cond
  have hi (i j : ℕ) (i0 : 0< i) (ij : i≤j) := log_le_log (Nat.cast_pos.mpr i0 : 0<(i:ℝ)) (Nat.cast_le.mpr ij)
  cases s : r.source
  · simp only [requests,s,Bool.false_eq_true,↓reduceIte] at cond
    obtain ⟨rfl,qcap⟩ := cond
    exact ⟨by simpa [logBudget,s] using hi q _ qp qcap,qcap.trans P,Nat.pow_pos (by decide)⟩
  · simp only [requests,s,↓reduceIte] at cond
    exact ⟨by simpa [logBudget,s] using add_le_add (hi p _ pp cond.1) (hi q _ qp cond.2),
      cond.2.trans T,cond.1.trans P⟩

def ref (r : Row) (N q p : ℕ) := AuxiliaryTaggedPopulation.reference q p
  (alphabet mainD a N) (height d N) (alphabet d (value r.width) N)

theorem rational (rh : RiemannHypothesis) {r : Row} (hr : r∈table) (ε : ℝ) (small : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
    requests r N q p → exp ((2*value r.width-z r-1/d/(3*a)-ε)*H N)≤ref r N q p := by
  have h := realRow hr
  have c := constants
  filter_upwards [requestCaps hr,AuxiliaryRationalReference.actual rh d (value r.width) mainD a mainD 2048 (z r) ε
    c.1 h.1 c.2.2.1 c.2.1 c.2.2.1 (by norm_num) small c.2.2.2 (logBudget r) (budgetScale hr)] with N caps lower
  intro q p pp cond use
  have qp : 0<q := cond.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  have k := caps q p qp pp use
  exact lower q p pp k.2.2 cond k.1

/-- The division by k is an additional algebraic mark.  The prescribed
rational source prime p is already charged in ref; q is in the radius. -/
theorem combined (rh : RiemannHypothesis) {r : Row} (hr : r∈table) (C : ℝ) (cp : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀q p k y0 Q t : ℕ,0<p → 0<k → k≤alphabet mainD 2048 N →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests r N q p →
    Q∈fieldPrimes (height d N) → t∈offsets (height d N) → ∀s : ZMod q,∀v∈
    childBox q y0 (height d N) (alphabet d (value r.width) N) Q t s,∀l : ℝ,
    let y := childCap r N
    let X := AuxiliaryPointDensity.radius d N q Q t v/(k:ℝ)
    X/(2*(y:ℝ)^C)≤l → l≤X → 0<⌊l⌋₊ ∧ exp ((1/10^9:ℝ)*H N)≤
      ref r N q p*(SmoothRatios.Ψ y ⌊l⌋₊/(⌊l⌋₊:ℕ)) := by
  let ε : ℝ := 1/(4*10^9)
  have ep : 0<ε := by norm_num [ε]
  have h := realRow hr
  have c := constants
  filter_upwards [rational rh hr ε ep,requestCaps hr,timeTop.eventually_gt_atTop 0,
    AuxiliaryPointDensity.actual rh d (value r.width) (childD r) (value r.child) mainD 2048 C ε
      c.1 h.1 (posDegree r).1 h.2.1 c.2.2.1 (by norm_num) cp ep] with N raw caps hp endpoints
  intro q p k y0 Q t pp kp kcap cond req hQ ht s v hv l y X bot top
  have qp : 0<q := cond.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  have kq := caps q p qp pp req
  obtain ⟨floorPos,alg⟩ := endpoints q k y0 Q t qp kp kq.2.1 kcap hQ ht s v hv l bot top
  have rat := raw q p pp cond req
  have product := mul_le_mul rat alg (exp_pos _).le ((exp_pos _).le.trans rat)
  rw [←exp_add] at product
  refine ⟨floorPos,le_trans (exp_le_exp.mpr ?_) product⟩
  rw [←neg_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have room := h.2.2.2.2.2.2
  calc
    (1/10^9:ℝ) ≤ 2/10^9-2*ε := by norm_num [ε]
    _ ≤ _ := (sub_le_sub_right room.le (2*ε)).trans_eq (by ring)

end AuxiliaryTwentyReferences
#print axioms AuxiliaryTwentyReferences.rational
#print axioms AuxiliaryTwentyReferences.combined
