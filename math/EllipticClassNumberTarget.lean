module

public import EllipticTraceExceptions
public import EllipticReducedKronecker
public import EllipticKroneckerConductor
import all FastEllipticWeightedSource

@[expose] public section

/-! Astra 6.2. The exact transfer from Lenstra's weighted class number
estimates to the central population on the executable elliptic tape. -/
noncomputable section
namespace EllipticClassNumberTarget
open Real Finset FastEllipticPublished FastEllipticShortOrbits FastEllipticModelFibres
open FastEllipticWeightedSource FastEllipticTargetOnly EllipticTraceExceptions
open GuardedEllipticTrial
open private sumComparison centredAffine from FastEllipticWeightedSource
open scoped Classical BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

/-- Lenstra (1.9)(b), with reciprocal orders of the native stabilizers. -/
def WeightedCentral (c : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ S : Finset ℕ,
    (∀m∈S,centred p m) →
    c*((S.card:ℝ)-2)*sqrt (p:ℝ)/log (p:ℝ)≤
      ∑ c' : Classes (ZMod p) (fun n=>n∈S),weight c'

theorem fromWeighted {c : ℝ} (c0 : 0<c) (source : WeightedCentral c) :
    TargetTriples (c/4) := by
  have law : WeightedClasses c 0 := ⟨source,by
    intro q _ _ r _
    rw [zero_mul]
    exact sum_nonneg (fun v _=>by unfold weight; positivity)⟩
  intro p _ p3 S hs
  exact EllipticSecondaryCentral.target (by positivity) le_rfl law p p3 S hs

def classMass (p m : ℕ) [Fact p.Prime] : ℝ :=
  ∑ v : Classes (ZMod p) (fun k=>k∈({m}:Finset ℕ)),weight v

theorem rawAtOrder (p m : ℕ) [Fact p.Prime] :
    (Nat.card (ModelOrders p {m}):ℝ)=((p:ℝ)-1)*classMass p m*((m-1:ℕ):ℝ) := by
  change (Nat.card (Raw (ZMod p) (fun k=>k∈({m}:Finset ℕ))):ℝ)=_
  rw [tripleWeight]
  have exactOrder (v : Classes (ZMod p) (fun k=>k∈({m}:Finset ℕ))) : order v=m :=
    mem_singleton.mp (representative v).2.2
  simp_rw [exactOrder,←sum_mul]
  rw [classMass,mul_assoc]

theorem rawOrderLower (p m : ℕ) [Fact p.Prime] (p3 : 3<p) (hm : centred p m) :
    ((p:ℝ)^2/4)*classMass p m≤(Nat.card (ModelOrders p {m}):ℝ) := by
  have h : (p:ℝ)/2*(p/2)*(∑c' : Classes (ZMod p) (fun k=>k∈({m}:Finset ℕ)),weight c')≤
      (Nat.card (ModelOrders p {m}):ℝ) :=
    sumComparison p p3 (by positivity)
      (fun v=>by
        have ev : order v=m := mem_singleton.mp (representative v).2.2
        exact centredAffine p3 (ev.symm ▸ hm))
  convert h using 1
  rw [classMass]
  ring

def orderPartition (p : ℕ) [Fact p.Prime] (S : Finset ℕ) :
    ModelOrders p S ≃ Σm : ↥S, ModelOrders p {m.val} where
  toFun t :=
    ⟨⟨Nat.card t.1.curve.toAffine.Point,t.2.2⟩,⟨t.1,t.2.1,mem_singleton_self _⟩⟩
  invFun u := ⟨u.2.1,u.2.2.1,by have h:=mem_singleton.mp u.2.2.2; rw [h]; exact u.1.2⟩
  left_inv t := Subtype.ext rfl
  right_inv u := by
    rcases u with ⟨⟨m,hm⟩,⟨t,_ns,ho⟩⟩
    have e : Nat.card t.curve.toAffine.Point=m := mem_singleton.mp ho
    subst m
    rfl

theorem rawOrderSum (p : ℕ) [Fact p.Prime] (S : Finset ℕ) :
    Nat.card (ModelOrders p S)=∑m∈S,Nat.card (ModelOrders p {m}) := by
  classical
  letI (m : ↥S) : Fintype (ModelOrders p {m.val}) := Fintype.ofFinite _
  letI : Fintype (ModelOrders p S) := Fintype.ofFinite _
  have eq := Nat.card_congr (orderPartition p S)
  rw [eq,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [←Nat.card_eq_fintype_card]
  change (∑m∈S.attach,Nat.card (ModelOrders p {m.val}))=_
  exact Finset.sum_attach S (fun m : ℕ=>Nat.card (ModelOrders p {m}))

/-- Deuring's formula (Lenstra (1.5)) with the proper-form weights, whose
values at -3 and -4 are 1/6 and 1/4. -/
def DeuringCentral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ m : ℕ,centred p m →
    classMass p m=(EllipticReducedKronecker.H (discriminant p m):ℝ)

/-- The lower half of Lenstra (1.8), including its single fundamental
discriminant exception. The statement only requires the lower bound. -/
def KroneckerLower (c : ℝ) : Prop :=
  ∀ z : ℕ, 1<z → ∃ D : ℤ, D < -4 ∧
    ∀ Δ : ℤ, -(z:ℤ)<Δ → Δ<0 → (Δ%4=0 ∨ Δ%4=1) →
    (¬∃f : ℤ,Δ=D*f^2) →
    c*sqrt (-(Δ:ℝ))/log (z:ℝ)≤(EllipticReducedKronecker.H Δ:ℝ)

theorem logDiscriminantLimit {p : ℕ} (p5 : 5≤p) :
    log (((4*p+1:ℕ):ℝ))≤2*log (p:ℝ) := by
  have p5' : (5:ℝ)≤p := by exact_mod_cast p5
  have point : (((4*p+1:ℕ):ℝ))≤(p:ℝ)^2 := by
    push_cast
    nlinarith only [p5',sq_nonneg ((p:ℝ)-5)]
  have h := log_le_log (by positivity : 0<((4*p+1:ℕ):ℝ)) point
  rwa [log_pow] at h

theorem fromDeuring {c : ℝ} (c0 : 0<c) (deuring : DeuringCentral) (lower : KroneckerLower c) :
    TargetTriples (c/8) := by
  intro p _ p3 S central
  have prime : p.Prime := Fact.out
  have p5 : 5≤p := by
    have no : p≠4 := fun e=>(by decide : ¬Nat.Prime 4) (e ▸ prime)
    omega
  have lp : 0<log (p:ℝ) := log_pos (Nat.one_lt_cast.mpr prime.one_lt)
  let z := 4*p+1
  have z1 : 1<z := by dsimp [z]; omega
  have lz : 0<log (z:ℝ) := log_pos (Nat.one_lt_cast.mpr z1)
  have logLe : log (z:ℝ)≤2*log (p:ℝ) := logDiscriminantLimit p5
  obtain ⟨D,D4,hD⟩ := lower z z1
  let B := badOrders p D S
  let G := S.filter (fun m=>¬∃f : ℤ,discriminant p m=D*f^2)
  have bCard : B.card≤2 := badCard prime p3 D4 S central
  have part : B.card+G.card=S.card := card_filter_add_card_filter_not (s:=S)
    (p:=fun m=>∃f : ℤ,discriminant p m=D*f^2)
  have gMargin : (S.card:ℝ)-2≤(G.card:ℝ) := by
    have partReal : (B.card:ℝ)+(G.card:ℝ)=S.card := by exact_mod_cast part
    have bReal : (B.card:ℝ)≤2 := by exact_mod_cast bCard
    linarith only [partReal,bReal]
  let price := (c/8)*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ)
  have price0 : 0≤price := by positivity
  have each (m : ℕ) (hm : m∈G) : price≤(Nat.card (ModelOrders p {m}):ℝ) := by
    obtain ⟨ms,mg⟩ := mem_filter.mp hm
    have md := central m ms
    obtain ⟨lo,hi,magnitude⟩ := discrRange prime.pos md
    have phase : c*sqrt (-(discriminant p m:ℝ))/log (z:ℝ)≤classMass p m :=
      (hD _ lo hi (discrModFour p m) mg).trans_eq (deuring p p3 m md).symm
    have simple : c/2*sqrt (p:ℝ)/log (p:ℝ)≤classMass p m := by
      calc
        _ = c*sqrt (p:ℝ)/(2*log (p:ℝ)) := by ring
        _ ≤ c*sqrt (p:ℝ)/log (z:ℝ) :=
          div_le_div_of_nonneg_left (by positivity) lz logLe
        _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt magnitude) c0.le) lz.le).trans phase
    calc
      _ = ((p:ℝ)^2/4)*(c/2*sqrt (p:ℝ)/log (p:ℝ)) := by dsimp only [price]; ring
      _ ≤ ((p:ℝ)^2/4)*classMass p m := mul_le_mul_of_nonneg_left simple (by positivity)
      _ ≤ _ := rawOrderLower p m p3 md
  calc
    _ = ((S.card:ℝ)-2)*price := by dsimp only [price]; ring
    _ ≤ (G.card:ℝ)*price := mul_le_mul_of_nonneg_right gMargin price0
    _ = ∑_m∈G,price := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑m∈G,(Nat.card (ModelOrders p {m}):ℝ) := sum_le_sum each
    _ ≤ ∑m∈S,(Nat.card (ModelOrders p {m}):ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
    _ = _ := by rw [rawOrderSum,Nat.cast_sum]

end EllipticClassNumberTarget
#print axioms EllipticClassNumberTarget.fromWeighted
#print axioms EllipticClassNumberTarget.rawAtOrder
#print axioms EllipticClassNumberTarget.rawOrderSum
#print axioms EllipticClassNumberTarget.fromDeuring
