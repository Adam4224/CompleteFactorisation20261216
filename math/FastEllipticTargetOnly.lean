module

public import EllipticSecondaryCentral
public import EllipticSecondarySmall
public import FastEllipticSchedule
import all FastEllipticSchedule

@[expose] public section

/-! Astra 6.2. Lenstra (1.16)(a) alone supplies the two actual raw
triple populations, allowing a logarithm in the secondary count. -/
noncomputable section
namespace FastEllipticTargetOnly
open Real Finset FastEllipticPublished EllipticSecondaryCentral
open GuardedEllipticTrial GuardedEllipticProbability
open private logFour from FastEllipticSchedule
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

/-- Lenstra (1987), Proposition 1.16(a), on short Weierstrass triples. -/
def TargetTriples (ct : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ S : Finset ℕ,
    (∀m∈S,centred p m) →
    ct*((S.card:ℝ)-2)*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ) ≤ (Nat.card (ModelOrders p S):ℝ)

def constant (ct : ℝ) : ℝ := min (ct/5) (1/(100:ℝ)^3)

theorem constant_pos {ct : ℝ} (ct0 : 0<ct) : 0<constant ct :=
  lt_min (by positivity) (by positivity)

theorem constant_le {ct : ℝ} (ct0 : 0<ct) : constant ct≤ct :=
  (min_le_left _ _).trans (by linarith)

def pairCount (q : ℕ) : ℕ := max 3 ⌊sqrt (q:ℝ)/2⌋₊

def orders (q r : ℕ) : Finset ℕ :=
  (range (pairCount q)).image (fun j=>chooseOrder r (q-1+2*j))

theorem ordersCard (q r : ℕ) (rp : r.Prime) : (orders q r).card=pairCount q := by
  rw [orders,card_image_of_injective,card_range]
  intro i j same
  obtain ⟨il,iu,_⟩ := adjacent r (q-1+2*i) rp
  obtain ⟨jl,ju,_⟩ := adjacent r (q-1+2*j) rp
  change chooseOrder r (q-1+2*i)=chooseOrder r (q-1+2*j) at same
  omega

theorem orderProperties {q r : ℕ} (q11 : 11≤q) (rp : r.Prime) {m : ℕ}
    (mem : m∈orders q r) : centred q m ∧ m.Coprime r := by
  obtain ⟨j,jm,rfl⟩ := mem_image.mp mem
  have jlt := mem_range.mp jm
  obtain ⟨low,high,cop⟩ := adjacent r (q-1+2*j) rp
  have b₁ : (q:ℝ)-1≤(chooseOrder r (q-1+2*j):ℝ) := by
    have l : q-1≤chooseOrder r (q-1+2*j) := by omega
    have asReal : ((q-1:ℕ):ℝ)≤(chooseOrder r (q-1+2*j):ℝ) := by exact_mod_cast l
    rwa [Nat.cast_sub (show 1≤q by omega),Nat.cast_one] at asReal
  have b₂ : (chooseOrder r (q-1+2*j):ℝ)≤(q:ℝ)+2*j := by
    have h : chooseOrder r (q-1+2*j)≤q+2*j := by omega
    exact_mod_cast h
  have sqrt3 : (3:ℝ)<sqrt (q:ℝ) := (lt_sqrt (by norm_num : (0:ℝ)≤3)).mpr
    (by exact_mod_cast (show 3^2<q by omega))
  refine ⟨⟨by linarith only [b₁,sqrt3],?_⟩,cop⟩
  by_cases regime : 3≤⌊sqrt (q:ℝ)/2⌋₊
  · have j' : (j:ℝ)≤(⌊sqrt (q:ℝ)/2⌋₊:ℕ) := by
      rw [pairCount,max_eq_right regime] at jlt
      exact_mod_cast jlt.le
    have hf := Nat.floor_le (by positivity : 0≤sqrt (q:ℝ)/2)
    linarith only [b₂,j',hf]
  · have j2 : (j:ℝ)≤2 := by
      rw [pairCount,max_eq_left (by omega : ⌊sqrt (q:ℝ)/2⌋₊≤3)] at jlt
      exact_mod_cast (show j≤2 by omega)
    linarith only [b₂,j2,sqrt3]

theorem cardinalMargin {q r : ℕ} (q100 : 100≤q) (rp : r.Prime) :
    sqrt (q:ℝ)/5≤((orders q r).card:ℝ)-2 := by
  have sq10 : (10:ℝ)≤sqrt (q:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast (show 10^2≤q by omega))
  have lower := Nat.lt_floor_add_one (sqrt (q:ℝ)/2)
  have leCount : (⌊sqrt (q:ℝ)/2⌋₊:ℝ)≤(orders q r).card := by
    exact_mod_cast (show ⌊sqrt (q:ℝ)/2⌋₊≤(orders q r).card by
      rw [ordersCard q r rp]; exact le_max_right _ _)
  linarith only [sq10,lower,leCount]

theorem includeModels {q r : ℕ} [Fact q.Prime] (S : Finset ℕ)
    (ok : ∀m∈S,m.Coprime r) :
    Nat.card (ModelOrders q S)≤Nat.card {t : Draw (ZMod q) // SecondGood r t} :=
  Nat.card_le_card_of_injective (fun t : ModelOrders q S=>⟨t.1,t.2.1,ok _ t.2.2⟩)
    (fun _ _ h=>Subtype.ext (congrArg (fun t : {u : Draw (ZMod q) // SecondGood r u}=>t.val) h))

theorem secondaryAtLeastOne {ct : ℝ} (ct0 : 0<ct) (src : TargetTriples ct)
    (q : ℕ) [Fact q.Prime] (q3 : 3<q) (r : ℕ) (rp : r.Prime) :
    1≤Nat.card {t : Draw (ZMod q) // SecondGood r t} := by
  by_cases q11 : 11≤q
  · let S := orders q r
    have cardS : (3:ℝ)≤S.card := by
      exact_mod_cast (show 3≤S.card by rw [ordersCard q r rp]; exact le_max_left _ _)
    have margin : 0<(S.card:ℝ)-2 := by linarith only [cardS]
    have log0 : 0<log (q:ℝ) := log_pos (Nat.one_lt_cast.mpr (Fact.out : q.Prime).one_lt)
    have supply := src q q3 S (fun _ h=>(orderProperties q11 rp h).1)
    have positive : 0<(Nat.card (ModelOrders q S):ℝ) :=
      lt_of_lt_of_le (by positivity) supply
    exact (Nat.cast_pos.mp positive).trans_le (includeModels S (fun _ h=>(orderProperties q11 rp h).2))
  have qr : q.Prime := Fact.out
  have four : ¬Nat.Prime 4 := by decide
  have six : ¬Nat.Prime 6 := by decide
  have eight : ¬Nat.Prime 8 := by decide
  have nine : ¬Nat.Prime 9 := by decide
  have ten : ¬Nat.Prime 10 := by decide
  have q10 : q≤10 := by omega
  have choices : q=5 ∨ q=7 := by interval_cases q <;> simp_all
  rcases choices with rfl|rfl
  · exact EllipticSecondarySmall.five r rp
  · exact EllipticSecondarySmall.seven r rp

theorem secondary {ct : ℝ} (ct0 : 0<ct) (src : TargetTriples ct)
    (q : ℕ) [Fact q.Prime] (q3 : 3<q) (r : ℕ) (rp : r.Prime) :
    constant ct*(q:ℝ)^3/log (q:ℝ) ≤ (Nat.card {t : Draw (ZMod q) // SecondGood r t}:ℝ) := by
  have log1 := logFour (show 4≤q by omega)
  have log0 : 0<log (q:ℝ) := zero_lt_one.trans_le log1
  by_cases big : 100≤q
  · have q11 : 11≤q := by omega
    let S := orders q r
    have supply := (src q q3 S (fun _ h=>(orderProperties q11 rp h).1)).trans
      (Nat.cast_le.mpr (includeModels S (fun _ h=>(orderProperties q11 rp h).2)))
    have compare := mul_le_mul_of_nonneg_left (cardinalMargin big rp) ct0.le
    have compare := mul_le_mul_of_nonneg_right compare (show 0≤(q:ℝ)^2 by positivity)
    have compare := mul_le_mul_of_nonneg_right compare (sqrt_nonneg (q:ℝ))
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) log0.le) ?_
    calc
      _ = ct*(sqrt (q:ℝ)/5)*(q:ℝ)^2*sqrt (q:ℝ)/log (q:ℝ) := by
        congr 1
        calc
          _ = (ct/5)*(q:ℝ)^2*(sqrt (q:ℝ))^2 := by rw [sq_sqrt (by positivity : 0≤(q:ℝ))]; ring
          _ = _ := by ring
      _ ≤ ct*((S.card:ℝ)-2)*(q:ℝ)^2*sqrt (q:ℝ)/log (q:ℝ) :=
        div_le_div_of_nonneg_right compare log0.le
      _ ≤ _ := supply
  have qp : (q:ℝ)≤100 := by exact_mod_cast (show q≤100 by omega)
  have price : constant ct*(q:ℝ)^3≤1 := by
    calc
      _ ≤ (1/(100:ℝ)^3)*100^3 := mul_le_mul (min_le_right _ _)
        (pow_le_pow_left₀ (Nat.cast_nonneg q : (0:ℝ)≤q) qp 3) (by positivity) (by positivity)
      _ = _ := by norm_num
  have one : (1:ℝ)≤(Nat.card {t : Draw (ZMod q) // SecondGood r t}:ℝ) := by
    exact_mod_cast secondaryAtLeastOne ct0 src q q3 r rp
  exact ((div_le_one log0).mpr (price.trans log1)).trans one

end FastEllipticTargetOnly
#print axioms FastEllipticTargetOnly.ordersCard
#print axioms FastEllipticTargetOnly.secondary
