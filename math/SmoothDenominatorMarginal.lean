module

public import DenominatorOrthogonality
public import PhysicalRationalHistogram
public import ArithmeticStripSource
public import ProgressionSieve

@[expose] public section

/-! Astra 6.2. The principal rational histogram with the actual smooth
numerators. Dirichlet GRH supplies the averaged denominator estimate
in every cell, including the q=1 case. -/
noncomputable section
namespace SmoothDenominatorMarginal
open Finset Real OriginalRational PhysicalRationalHistogram DenominatorOrthogonality CharacterPhases
open scoped BigOperators Classical

def numerators (q y left right : ℕ) := (Ioc left right).filter (fun v => SmoothIntervals.smooth y v ∧ v.Coprime q)

theorem numeratorTransform {q : ℕ} [NeZero q] (χ : Character q) (y l t : ℕ) :
    transform χ (numerators q y l t) (unit q)=DividedCharacters.interval χ y l t := by
  unfold transform numerators DividedCharacters.interval
  rw [sum_filter]
  apply sum_congr rfl;intro n _
  by_cases h : SmoothIntervals.smooth y n
  · rw [if_pos h]
    by_cases cop : n.Coprime q
    · rw [if_pos ⟨h,cop⟩,unitVal cop]
    · rw [if_neg (fun a => cop a.2),χ.map_nonunit (fun u => cop ((ZMod.isUnit_iff_coprime n q).mp u))]
  · rw [if_neg h,if_neg (fun a => h a.1)]

theorem collisionCap {q : ℕ} [NeZero q] (D : Finset ℕ) (lo len : ℕ)
    (ran : D⊆Ico lo (lo+len)) (cop : ∀b∈D,b.Coprime q) :
    collisions D (unit q)≤(D.card:ℝ)*(1+(len:ℝ)/q) := by
  unfold collisions
  apply (sum_le_sum (g:=fun _ => 1+(len:ℝ)/q) ?_).trans_eq (by simp;ring)
  intro b hb
  have sub : D.filter (fun k => unit q b=unit q k)⊆ProgressionSieve.progression lo len q b := by
    intro k hk
    obtain ⟨kd,eq⟩ := mem_filter.mp hk
    have val := congrArg (fun u : (ZMod q)ˣ => (u:ZMod q)) eq
    change ((unit q b):ZMod q)=((unit q k):ZMod q) at val
    rw [unitVal (cop b hb),unitVal (cop k kd)] at val
    exact mem_filter.mpr ⟨ran kd,(ZMod.natCast_eq_natCast_iff _ _ _).mp val.symm⟩
  rw [←sum_filter];simp only [sum_const,nsmul_eq_mul,mul_one]
  have price := (abs_le.mp (ProgressionSieve.phaseError lo len q b (NeZero.pos q))).2
  have mono : ((D.filter (fun k => unit q b=unit q k)).card:ℝ)≤
      ((ProgressionSieve.progression lo len q b).card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
  linarith only [mono,price]

theorem asMarginal (Q q : ℕ) [NeZero Q] (V B : Finset ℕ) (u : (ZMod Q)ˣ×(ZMod q)ˣ) :
    marginal Q q V B u=count V B (unit q) (unit q) u.2/(Fintype.card (ZMod Q)ˣ:ℝ) := by
  unfold marginal RationalProjection.hist count
  rw [sum_product]
  congr 1
  apply sum_congr rfl;intro v _
  apply sum_congr rfl;intro b _
  change (if unit q v/unit q b=u.2 then (1:ℝ) else 0)=_
  simp only [div_eq_iff_eq_mul]

theorem fromGRH (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(Q q y l t lo len : ℕ) [NeZero Q] [NeZero q] (D : Finset ℕ) (u : (ZMod Q)ˣ×(ZMod q)ˣ),
    l≤t → D⊆Ico lo (lo+len) → (∀b∈D,b.Coprime q) →
    let V:=numerators q y l t
    let E:=2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*(t:ℝ)^(1/2+SmoothPrefixTransfer.loss)
    |marginal Q q V D u-((V.card:ℝ)*D.card/q.totient)/(Fintype.card (ZMod Q)ˣ:ℝ)|≤
        E*Real.sqrt ((D.card:ℝ)*(1+(len:ℝ)/q))/(Fintype.card (ZMod Q)ˣ:ℝ) := by
  obtain ⟨C,cz,pre⟩ := ArithmeticStripSource.sharp grh
  refine ⟨C,cz,?_⟩
  intro Q q y l t lo len iq iq' D u lt' ran cop V E
  have α : 0≤1/2+SmoothPrefixTransfer.loss := by norm_num [SmoothPrefixTransfer.loss]
  have ez : 0≤E := by dsimp only [E];positivity
  have numerator (χ : Character q) (np : χ≠1) : ‖transform χ V (unit q)‖≤E := by
    rw [numeratorTransform]
    exact SmoothPhaseBounds.intervalLimit χ y l t lt' α (by positivity) le_rfl (pre y q (NeZero.pos q) χ np)
  have a := averaged V D (unit q) (unit q) u.2 ez numerator
  have lower := collisionCap D lo len ran cop
  simp only [asMarginal,←sub_div,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt lower) ez)) (Nat.cast_nonneg _)

end SmoothDenominatorMarginal
#print axioms SmoothDenominatorMarginal.fromGRH
