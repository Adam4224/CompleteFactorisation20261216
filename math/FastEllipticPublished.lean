module

public import FastEllipticBranch
public import GuardedCantorRecognition

@[expose] public section

/-! Astra 6.2. Apply the two published Lenstra triple bounds at the
numerical goodness predicate and at the actual elliptic scalar cutoff. -/
noncomputable section
namespace FastEllipticPublished
open FastEllipticBranch GuardedEllipticTrial GuardedEllipticProbability GuardedEllipticStages
open Real Finset Filter
open scoped Classical BigOperators Topology

abbrev alpha := NumericalPrimeBands.alpha
abbrev beta := NumericalPrimeBands.beta
abbrev slack := NumericalPrimeBands.slack
abbrev time (p : ℕ) := NumericalPrimeBands.scale (Real.log (p:ℝ))

def expectedOrders (p : ℕ) : ℝ :=
  sqrt (p:ℝ)*exp (-((beta+slack)*time p))

def centred (p m : ℕ) : Prop :=
  (p:ℝ)+1-sqrt (p:ℝ)<(m:ℝ) ∧ (m:ℝ)<(p:ℝ)+1+sqrt (p:ℝ)

abbrev ModelOrders (p : ℕ) [Fact p.Prime] (S : Finset ℕ) :=
  {t : Draw (ZMod p) // t.curve.Δ≠0 ∧ Nat.card t.curve.toAffine.Point∈S}

/-- Lenstra (1987), Proposition (1.16)(a,b), stated for the actual
short-Weierstrass triple with its prescribed affine point. -/
structure PublishedTriples (c : ℝ) : Prop where
  target : ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ S : Finset ℕ,
    (∀m∈S,centred p m) →
    c*((S.card:ℝ)-2)*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ) ≤ (Nat.card (ModelOrders p S):ℝ)
  secondary : ∀ (q : ℕ) [Fact q.Prime], 3<q → ∀ r : ℕ,r.Prime →
    c*(q:ℝ)^3 ≤ (Nat.card {t : Draw (ZMod q) // SecondGood r t}:ℝ)

def centredOrders (p : ℕ) : Finset ℕ :=
  (HasseSmoothCentres.orders (NumericalPrimeBands.cutoff p) p).filter (centred p)

/-- Translating the centre by one discards at most one integer. -/
theorem shiftedOrderCount (p : ℕ) :
    (HasseSmoothCentres.orders (NumericalPrimeBands.cutoff p) p).card≤(centredOrders p).card+1 := by
  let S := HasseSmoothCentres.orders (NumericalPrimeBands.cutoff p) p
  have badUpper {m : ℕ} (hm : m∈S.filter (fun x => ¬centred p x)) :
      (p:ℝ)-sqrt (p:ℝ)<(m:ℝ) ∧ (m:ℝ)≤(p:ℝ)+1-sqrt (p:ℝ) := by
    obtain ⟨hs,notMid⟩ := mem_filter.mp hm
    obtain ⟨l,u,_,_⟩ := HasseSmoothCentres.memOrders.mp hs
    exact ⟨l,le_of_not_gt (fun h => notMid ⟨h,by linarith only [u]⟩)⟩
  have one : (S.filter (fun x => ¬centred p x)).card≤1 := by
    apply card_le_one_iff.mpr
    intro a b ha hb
    have aB := badUpper ha
    have bB := badUpper hb
    rcases lt_trichotomy a b with ab | ab | ba
    · have e : (a:ℝ)+1≤b := by exact_mod_cast Nat.succ_le_of_lt ab
      linarith only [e,aB.1,bB.2]
    · exact ab
    · have e : (b:ℝ)+1≤a := by exact_mod_cast Nat.succ_le_of_lt ba
      linarith only [e,bB.1,aB.2]
  rw [←card_filter_add_card_filter_not (s:=S) (p:=centred p)]
  exact Nat.add_le_add_left one _

theorem goodOrderCount {p : ℕ} (good : ¬NumericalPrimeBands.bad p) (enough : 6≤expectedOrders p) :
    expectedOrders p/2≤((centredOrders p).card:ℝ)-2 := by
  have lo : expectedOrders p≤((HasseSmoothCentres.orders (NumericalPrimeBands.cutoff p) p).card:ℝ) :=
    le_of_not_gt good
  have discard : ((HasseSmoothCentres.orders (NumericalPrimeBands.cutoff p) p).card:ℝ)≤
      ((centredOrders p).card:ℝ)+1 := by exact_mod_cast shiftedOrderCount p
  linarith only [lo,discard,enough]

private theorem upperFromOrder {p y m : ℕ} (py : p≤y) (hm : m∈centredOrders p) : m≤upper y := by
  have lt := (HasseSmoothCentres.memOrders.mp (mem_filter.mp hm).1).2.1
  have shift : (p:ℝ)≤y := by exact_mod_cast py
  have square : sqrt (p:ℝ)≤sqrt ((4*y:ℕ):ℝ) := by
    apply sqrt_le_sqrt
    exact_mod_cast (show p≤4*y by omega)
  have root : sqrt ((4*y:ℕ):ℝ)<((Nat.sqrt (4*y):ℕ):ℝ)+1 := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' (4*y)
  have h : (m:ℝ)<((upper y:ℕ):ℝ) := by
    unfold upper
    push_cast
    linarith only [lt,shift,square,root]
  exact_mod_cast h.le

private theorem targetFromOrder {p y w : ℕ} [Fact p.Prime] (py : p≤y)
    (cut : NumericalPrimeBands.cutoff p≤w) (t : ModelOrders p (centredOrders p)) :
    TargetGood y w t.1 := by
  refine ⟨t.2.1,upperFromOrder py t.2.2,?_⟩
  have sm := (HasseSmoothCentres.memOrders.mp (mem_filter.mp t.2.2).1).2.2.2
  intro l hl
  have prime := Nat.prime_of_mem_primeFactors hl
  have dvd := Nat.dvd_of_mem_primeFactors hl
  have e := Nat.mem_smoothNumbers'.mp sm l prime dvd
  exact (Nat.lt_succ_iff.mp e).trans cut

private theorem targetCard {p y w : ℕ} [Fact p.Prime] (py : p≤y)
    (cut : NumericalPrimeBands.cutoff p≤w) :
    Nat.card (ModelOrders p (centredOrders p))≤Nat.card {t : Draw (ZMod p) // TargetGood y w t} :=
  Nat.card_le_card_of_injective (fun t => ⟨t.1,targetFromOrder py cut t⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun t : {z : Draw (ZMod p) // TargetGood y w z} => t.val) h))

/-- The returned-factor probability on the printed bounded raw blocks for
any residual that has a good target prime and another prime above three. -/
theorem goodSplitProbability {a p q : ℕ} [NeZero a] [NeZero p] [NeZero q] [Fact p.Prime] [Fact q.Prime]
    {c : ℝ} (c0 : 0<c) (published : PublishedTriples c)
    (divides : p*q∣a) (cop : p.Coprime q) (p3 : 3<p) (q3 : 3<q)
    (primeTest : ℕ→Bool) (correct : ∀ r, primeTest r = decide r.Prime) (y w s : ℕ)
    (py : p≤y) (cut : NumericalPrimeBands.cutoff p≤w) (good : ¬NumericalPrimeBands.bad p)
    (enough : 6≤expectedOrders p) :
    c^2/16*exp (-((beta+slack)*time p))/log (y:ℝ) ≤ splitProbability a primeTest y w (s+1) := by
  let G := Nat.card {t : Draw (ZMod p) // TargetGood y w t}
  let L := ⌈c*(q:ℝ)^3⌉₊
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have lp : 0<log (p:ℝ) := log_pos (by exact_mod_cast (show 1<p by omega))
  have ly : log (p:ℝ)≤log (y:ℝ) := log_le_log pp (by exact_mod_cast py)
  have lG := published.target p p3 (centredOrders p) (fun _ ht => (mem_filter.mp ht).2)
  have sub := goodOrderCount good enough
  have capR : (Nat.card (ModelOrders p (centredOrders p)):ℝ)≤(G:ℝ) := by
    exact_mod_cast targetCard py cut
  have main : (c/2)*(p:ℝ)^3*exp (-((beta+slack)*time p))/log (p:ℝ)≤(G:ℝ) := by
    refine le_trans ?_ (lG.trans capR)
    have s1 := mul_le_mul_of_nonneg_left sub c0.le
    have s2 := mul_le_mul_of_nonneg_right s1 (by positivity : 0≤(p:ℝ)^2)
    have s3 := mul_le_mul_of_nonneg_right s2 (sqrt_nonneg (p:ℝ))
    refine (div_le_div_of_nonneg_right s3 lp.le).trans_eq' ?_
    unfold expectedOrders
    congr 1
    symm
    calc
      (c/2)*(p:ℝ)^3*exp (-((beta+slack)*time p)) =
          c*(sqrt (p:ℝ)*sqrt (p:ℝ))*exp (-((beta+slack)*time p))*(p:ℝ)^2/2 := by
        rw [mul_self_sqrt pp.le]
        ring
      _ = _ := by ring
  have second (r : ℕ) (prime : r.Prime) : L≤Nat.card {t : Draw (ZMod q) // SecondGood r t} :=
    Nat.ceil_le.mpr (published.secondary q q3 r prime)
  have lowerL : c*(q:ℝ)^3≤(L:ℝ) := Nat.le_ceil _
  have bound := splitProbabilityFromCounts divides cop primeTest correct y w G L s le_rfl second
  calc
    _ ≤ c^2/16*exp (-((beta+slack)*time p))/log (p:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) lp ly
    _ = ((c/2)*(p:ℝ)^3*exp (-((beta+slack)*time p))/log (p:ℝ))*(c*(q:ℝ)^3)
        /(8*(p:ℝ)^3*(q:ℝ)^3) := by
      field_simp [lp.ne',pp.ne',qp.ne']
      ring
    _ ≤ ((G:ℝ)*L)/(8*(p:ℝ)^3*(q:ℝ)^3) :=
      div_le_div_of_nonneg_right (mul_le_mul main lowerL (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := bound

#print axioms goodSplitProbability

end FastEllipticPublished
end
