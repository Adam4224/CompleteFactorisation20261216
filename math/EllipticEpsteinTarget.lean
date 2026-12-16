module

public import EllipticEpsteinEuler
public import EllipticOrdinaryDeligne

@[expose] public section

/-! Astra 6.2. The physical elliptic numerical price needs only ordinary
Deligne and explicit arithmetic Euler factors of the actual quadratic-root
population. The weighted class-number equality is unnecessary on this path. -/

noncomputable section
namespace EllipticEpsteinTarget
open EllipticEpsteinEuler EllipticEpsteinResidue EllipticClassNumberTarget
open EllipticTraceExceptions EllipticOrdinaryTarget EllipticOrdinaryDeligne
open FastEllipticPublished FastEllipticTargetOnly EllipticGRHValue
open Finset Real CharacterPhases
open scoped Classical BigOperators
set_option maxHeartbeats 5000000

/-- Fundamental decomposition and actual primitive character, with the
explicit finite conductor Euler correction at every prime. -/
def PrimePowerLaw : Prop :=
  ∀ Δ : ℤ,Δ<0 → (Δ%4=0 ∨ Δ%4=1) →
    ∃ (D : ℤ) (f : ℕ),EllipticClassNumberGRH.fundamental D ∧ 0<f ∧ Δ=D*(f:ℤ)^2 ∧
      ∃ χ : Character D.natAbs,χ≠1 ∧ DirichletCharacter.IsPrimitive χ ∧
        (∀ l : ℕ,l.Prime → χ (l:ZMod D.natAbs)=(EllipticClassNumberGRH.primeSymbol D l:ℂ)) ∧
        Nonempty (LocalFactors Δ f χ)

def logPrice : ℝ := 1+(1+log 8)/log 2

def triplePrice : ℝ := log 2*valueConstant/(256*logPrice)

theorem logPrice_pos : 0<logPrice := by
  have h : 0<log 2 := log_pos (by norm_num)
  have h' : 0≤log 8 := log_nonneg (by norm_num)
  unfold logPrice
  exact add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (by linarith only [h']) h.le)

theorem triplePrice_pos : 0<triplePrice := by
  have l2 : 0<log 2 := log_pos (by norm_num)
  unfold triplePrice
  exact div_pos (mul_pos l2 valueConstant_pos) (mul_pos (by norm_num) logPrice_pos)

private theorem modulusLog {m p : ℕ} (m0 : 0<m) (p2 : 2≤p) (upper : m≤4*p) :
    1+log (2*(m:ℝ))≤logPrice*log (p:ℝ) := by
  have p' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have pp : (2:ℝ)≤p := by exact_mod_cast p2
  have l2 : 0<log 2 := log_pos (by norm_num)
  have l8 : 0≤log 8 := log_nonneg (by norm_num)
  have h := log_le_log (by norm_num : (0:ℝ)<2) pp
  have ratio : 1≤log (p:ℝ)/log 2 := (le_div_iff₀ l2).mpr (by simpa only [one_mul] using h)
  have C : 1+log 8≤((1+log 8)/log 2)*log (p:ℝ) := by
    have ht := mul_le_mul_of_nonneg_left ratio (by linarith : 0≤1+log 8)
    rw [mul_one] at ht
    convert ht using 1
    ring
  have e : 2*(m:ℝ)≤8*(p:ℝ) := by
    have k : (m:ℝ)≤4*(p:ℝ) := by exact_mod_cast upper
    linarith
  have r := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) (Nat.cast_pos.mpr m0)) e
  rw [show log (8*(p:ℝ))=log 8+log (p:ℝ) from log_mul (by norm_num) p'.ne'] at r
  rw [logPrice,add_mul,one_mul]
  linarith only [r,C]

theorem lowerAtOrder (grh : CharacterAbel.GRH) (del : OrdinaryDeuring) (law : PrimePowerLaw)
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
  have cb := (classFromResidue d.2.1 df limit).trans_eq (del p p3 m mid ord).symm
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

theorem target (grh : CharacterAbel.GRH) (comparison : OrdinaryComparison) (law : PrimePowerLaw) :
    TargetTriples triplePrice := by
  intro p _ p3 S mid
  let G := S.erase (p+1)
  have card : S.card≤G.card+1 := by
    by_cases mem : p+1∈S
    · have eq : G.card+1=S.card := card_erase_add_one mem
      omega
    · rw [show G=S from Finset.erase_eq_of_notMem mem]
      omega
  have cr : (S.card:ℝ)≤(G.card:ℝ)+1 := by exact_mod_cast card
  have l : 0<log (p:ℝ) := log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have t0 : 0<triplePrice := triplePrice_pos
  let price := triplePrice*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ)
  have p0 : 0≤price := by dsimp [price]; positivity
  have each (m : ℕ) (hm : m∈G) : price≤(Nat.card (ModelOrders p {m}):ℝ) :=
    lowerAtOrder grh (fromOrdinaryDeligne comparison) law p p3 (mid m (mem_erase.mp hm).2)
      (ordinary_of_nonzero Fact.out (mid m (mem_erase.mp hm).2) (mem_erase.mp hm).1)
  calc
    _ = ((S.card:ℝ)-2)*price := by dsimp [price]; ring
    _ ≤ (G.card:ℝ)*price := mul_le_mul_of_nonneg_right (by linarith only [cr]) p0
    _ = ∑_m∈G,price := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑m∈G,(Nat.card (ModelOrders p {m}):ℝ) := sum_le_sum each
    _ ≤ ∑m∈S,(Nat.card (ModelOrders p {m}):ℝ) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>by positivity)
    _ = _ := by rw [rawOrderSum,Nat.cast_sum]

end EllipticEpsteinTarget

#print axioms EllipticEpsteinTarget.lowerAtOrder
#print axioms EllipticEpsteinTarget.target
