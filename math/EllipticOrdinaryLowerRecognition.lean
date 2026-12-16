module

public import EllipticOrdinaryRecognition
public import EllipticOrdinaryLocalMass
import all EllipticEpsteinTarget
import all EllipticOrdinarySecondary

@[expose] public section

/-! Astra 6.2. All exact elliptic outcomes use only the lower direction of
the ordinary mass comparison. The existing constants and physical tape
remain the same. -/
noncomputable section
namespace EllipticOrdinaryLowerRecognition
open Real Finset CharacterPhases EllipticReducedKronecker
open EllipticClassNumberTarget EllipticTraceExceptions EllipticOrdinaryTarget
open EllipticEpsteinTarget EllipticEpsteinEuler EllipticEpsteinResidue EllipticGRHValue
open EllipticKroneckerEulerLaws EllipticFundamentalCharacter
open EllipticOrdinaryLocalMass FastEllipticPublished FastEllipticTargetOnly
open GuardedEllipticTrial GuardedEllipticProbability
open private modulusLog from EllipticEpsteinTarget
open private goodTraces order_center mass from EllipticOrdinarySecondary
open scoped Classical BigOperators
set_option maxHeartbeats 7000000

theorem lowerAtOrder (grh : CharacterAbel.GRH) (del : OrdinaryMassLower) (law : PrimePowerLaw)
    (p : ℕ) [Fact p.Prime] (p3 : 3<p) {m : ℕ} (mid : centred p m) (ord : ordinaryTrace p m) :
    triplePrice*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ)≤(Nat.card (ModelOrders p {m}):ℝ) := by
  let Δ := discriminant p m
  have pr : p.Prime := Fact.out
  have d := discrRange pr.pos mid
  have df : Δ%4=0 ∨ Δ%4=1 := discrModFour p m
  obtain ⟨D,f,Df,f0,id,χ,non,prim,_symbol,data⟩ := law Δ d.2.1 df
  have D0 : D<0 := Df.1
  have mod0 : 0<D.natAbs := Int.natAbs_pos.mpr D0.ne
  have absD : ((D.natAbs:ℕ):ℤ)= -D := by omega
  have fp : (1:ℤ)≤(f:ℤ)^2 := by
    have fo : (1:ℤ)≤f := by exact_mod_cast f0
    nlinarith only [fo,sq_nonneg ((f:ℤ)-1)]
  have upper : D.natAbs≤4*p := by
    have dp : (D.natAbs:ℤ)≤ -Δ := by
      rw [absD,id]
      nlinarith only [mul_nonneg (show 0≤-D by omega) (sub_nonneg.mpr fp)]
    have s : -Δ≤4*(p:ℤ) := by dsimp [Δ,discriminant]; linarith only [sq_nonneg (trace p m)]
    have once := dp.trans s
    exact_mod_cast once
  have modLog := modulusLog mod0 pr.two_le upper
  have dl : 0<1+log (2*(D.natAbs:ℝ)) := by
    have v : (1:ℝ)≤D.natAbs := by exact_mod_cast mod0
    have h := log_nonneg (show (1:ℝ)≤2*(D.natAbs:ℝ) by linarith)
    linarith
  have log0 : 0<log (p:ℝ) := log_pos (Nat.one_lt_cast.mpr pr.one_lt)
  have rate := (div_le_div_of_nonneg_left valueConstant_pos.le dl modLog).trans
    (EllipticGRHValue.lower grh mod0 χ non prim)
  obtain ⟨v,r,limit⟩ := rightResidue d.2.1 df mod0 non (Classical.choice data)
  have cb := (classFromResidue d.2.1 df limit).trans (del p p3 m mid ord)
  have pol : (valueConstant/(logPrice*log (p:ℝ)))/2≤v :=
    (div_le_div_of_nonneg_right rate (by norm_num)).trans r
  have logarithm : 0<log 2 := log_pos (by norm_num)
  have S : sqrt (p:ℝ)≤sqrt (-(Δ:ℝ)) := sqrt_le_sqrt d.2.2
  have low : 0≤valueConstant/(logPrice*log (p:ℝ))/2 := by exact div_nonneg (div_nonneg valueConstant_pos.le (mul_nonneg logPrice_pos.le log0.le)) (by norm_num)
  have mass : (sqrt (p:ℝ)*log 2*(valueConstant/(logPrice*log (p:ℝ))/2))/32≤classMass p m := by
    refine (div_le_div_of_nonneg_right ?_ (by norm_num)).trans cb
    exact mul_le_mul (mul_le_mul_of_nonneg_right S logarithm.le) pol low
      (mul_nonneg (sqrt_nonneg _) logarithm.le)
  calc
    _ = ((p:ℝ)^2/4)*((sqrt (p:ℝ)*log 2*(valueConstant/(logPrice*log (p:ℝ))/2))/32) := by
      dsimp [triplePrice]
      ring
    _ ≤ ((p:ℝ)^2/4)*classMass p m := mul_le_mul_of_nonneg_left mass (by positivity)
    _ ≤ _ := rawOrderLower p m p3 mid



theorem secondary (deuring : OrdinaryMassLower) (q : ℕ) [Fact q.Prime]
    (q3 : 3<q) (r : ℕ) (rp : r.Prime) :
    (q:ℝ)^3/73728≤(Nat.card {t : Draw (ZMod q) // SecondGood r t}:ℝ) := by
  let G:=goodTraces q r q.sqrt
  let S:=G.image (fun t=>q+1-t)
  have qp : q.Prime := Fact.out
  have q5 : 5≤q := by
    have ne : q≠4 := fun e=>(by decide : ¬Nat.Prime 4) (e ▸ qp)
    omega
  have cop : ∀m∈S,m.Coprime r := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp ht).2
  have same (t : ℕ) (ht : t∈G) :
      ((q:ℝ)^2/4)*(H ((t:ℤ)^2-4*(q:ℤ)):ℝ)≤(Nat.card (ModelOrders q {q+1-t}):ℝ) := by
    obtain ⟨t0,tL⟩ := mem_Icc.mp (mem_filter.mp ht).1
    obtain ⟨central,ordinary⟩ := order_center qp t0 tL
    have e := deuring q q3 (q+1-t) central (ordinary_of_nonzero qp central ordinary)
    rw [EllipticOrdinarySecondaryForms.order_discriminant (tL.trans (Nat.sqrt_le_self _))] at e
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans (rawOrderLower q (q+1-t) q3 central)
  have capacity : (∑ t∈G,(Nat.card (ModelOrders q {q+1-t}):ℝ))=(Nat.card (ModelOrders q S):ℝ) := by
    rw [rawOrderSum,Nat.cast_sum]
    have bound (t : ℕ) (ht : t∈G) : t≤q :=
      (mem_Icc.mp (mem_filter.mp ht).1).2.trans (Nat.sqrt_le_self q)
    have inj (x : ℕ) (hx : x∈G) (y : ℕ) (hy : y∈G) (e : q+1-x=q+1-y) : x=y := by
      have h₁ := bound x hx
      have h₂ := bound y hy
      omega
    exact (sum_image (s:=G) (g:=fun t=>q+1-t) (f:=fun m : ℕ=>(Nat.card (ModelOrders q {m}):ℝ)) inj).symm
  calc
    _ = ((q:ℝ)^2/4)*((q:ℝ)/18432) := by ring
    _ ≤ ((q:ℝ)^2/4)*(∑ t∈G,(H ((t:ℤ)^2-4*(q:ℤ)):ℝ)) :=
      mul_le_mul_of_nonneg_left (mass q5 rp) (by positivity)
    _ = ∑ t∈G,((q:ℝ)^2/4)*(H ((t:ℤ)^2-4*(q:ℤ)):ℝ) := mul_sum _ _ _
    _ ≤ (Nat.card (ModelOrders q S):ℝ) := (sum_le_sum same).trans_eq capacity
    _ ≤ _ := by exact_mod_cast includeModels S cop



theorem target (grh : CharacterAbel.GRH) (deuring : OrdinaryMassLower) :
    TargetTriples triplePrice := by
  intro p _ p3 S central
  let U:=S.erase (p+1)
  have subset : U⊆S := erase_subset _ _
  have size : (S.card:ℝ)-2≤U.card := by
    have step : S.card≤U.card+1 := by
      by_cases h : p+1∈S
      · exact (card_erase_add_one h).symm.le
      · rw [show U=S from Finset.erase_eq_of_notMem h]; omega
    have cast : (S.card:ℝ)≤(U.card:ℝ)+1 := by exact_mod_cast step
    linarith only [cast]
  let price := triplePrice*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ)
  have p1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have price0 : 0≤price := by
    dsimp only [price]
    exact div_nonneg (mul_nonneg (mul_nonneg triplePrice_pos.le (sq_nonneg _)) (sqrt_nonneg _)) (log_pos p1).le
  have each (m : ℕ) (hm : m∈U) : price≤(Nat.card (ModelOrders p {m}):ℝ) :=
    lowerAtOrder grh deuring (primeLaw nativeCharacters) p p3 (central m (subset hm))
      (ordinary_of_nonzero Fact.out (central m (subset hm)) (ne_of_mem_erase hm))
  calc
    _ = ((S.card:ℝ)-2)*price := by dsimp only [price]; ring
    _ ≤ (U.card:ℝ)*price := mul_le_mul_of_nonneg_right size price0
    _ = ∑ _m∈U,price := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑m∈U,(Nat.card (ModelOrders p {m}):ℝ) := sum_le_sum each
    _ ≤ ∑m∈S,(Nat.card (ModelOrders p {m}):ℝ) :=
      sum_le_sum_of_subset_of_nonneg subset (fun _ _ _=>by positivity)
    _ = _ := by rw [rawOrderSum,Nat.cast_sum]

abbrev constant : ℝ := EllipticOrdinaryRecognition.constant

theorem constant_pos : 0<constant := EllipticOrdinaryRecognition.constant_pos

/-- Both exact original triple populations at the existing common constant. -/
theorem both (grh : CharacterAbel.GRH) (deuring : OrdinaryMassLower) :
    PublishedTriples constant := by
  constructor
  · intro p _ p3 S sc
    have p1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
    have ls := log_pos p1
    by_cases card : 2≤S.card
    · have size : 0≤(S.card:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast card)
      have initial := mul_le_mul_of_nonneg_right (min_le_left triplePrice (1/73728)) size
      have hs := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right initial (sq_nonneg (p:ℝ))) (sqrt_nonneg (p:ℝ))
      exact (div_le_div_of_nonneg_right hs ls.le).trans (target grh deuring p p3 S sc)
    · have size : (S.card:ℝ)-2≤0 := sub_nonpos.mpr (by exact_mod_cast (show S.card≤2 by omega))
      have sign := mul_nonpos_of_nonneg_of_nonpos constant_pos.le size
      have h := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg sign (sq_nonneg (p:ℝ))) (sqrt_nonneg (p:ℝ))) ls.le
      exact h.trans (Nat.cast_nonneg _)
  · intro q _ q3 r rp
    calc
      _ ≤ (1/73728:ℝ)*(q:ℝ)^3 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (q:ℝ)^3/73728 := by ring
      _ ≤ _ := secondary deuring q q3 r rp



end EllipticOrdinaryLowerRecognition

set_option linter.hashCommand false in
#print axioms EllipticOrdinaryLowerRecognition.both
