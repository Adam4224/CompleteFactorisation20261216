module

public import SmallFactorFairTree
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. A local bound on the actual eight-word trial suffices for
the whole sequential reader on each input. The induction debits the
remaining tree charge at an arbitrarily chosen first proper divisor. -/
noncomputable section
namespace SmallFactorFairConfidence
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw SmallFactorFairBlocks
open SmallFactorBranch SmallFactorDispatcher SmallFactorTreePrice SmallFactorTreeGuarantee
open SmallFactorFairTree PrivateVirtualUniform Filter
open scoped BigOperators Classical Topology

def loss (y : ℕ) {a : ℕ} (t : SmallPart.Tree a) := indicator (¬SmallPart.safe y t)

private theorem mono (r : Reader α) (f g : α→ℝ) (le : ∀x,f x≤g x) : r.mean f≤r.mean g := by
  induction r with
  | done x=>exact le x
  | draw l u il iu=>exact div_le_div_of_nonneg_right (add_le_add il iu) (by norm_num)

private theorem joined_le (y : ℕ) {a : ℕ} (d : Divisor a) (x : SmallPart.Tree d.val)
    (z : SmallPart.Tree (a/d.val)) : loss y (joined d x z)≤loss y x+loss y z := by
  unfold loss indicator
  rw [joinedSafe]
  by_cases l : SmallPart.safe y x <;> by_cases r : SmallPart.safe y z <;> simp [l,r]

private theorem joined_mean (y : ℕ) {a : ℕ} (d : Divisor a)
    (l : Reader (SmallPart.Tree d.val)) (r : Reader (SmallPart.Tree (a/d.val))) :
    (l.bind fun x=>mapped r (joined d x)).mean (loss y)≤l.mean (loss y)+r.mean (loss y) := by
  rw [mean_bind]
  have eq : l.mean (fun x=>loss y x+r.mean (loss y))=l.mean (loss y)+r.mean (loss y) := by
    rw [mean_add,mean_const]
  apply (mono l _ _ ?_).trans eq.le
  intro x
  rw [map_mean]
  have h:=mono r _ _ (joined_le y d x)
  rw [mean_add,mean_const] at h
  exact h

theorem recursive (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L : ℕ) {δ : ℝ} (ep : 0≤δ)
    (bound : ∀a : ℕ,∀p : 0<a,(block a y L).mean
      (fun b=>indicator (badStop y (SmallFactorDispatcher.next a y L p b)))≤δ) :
    ∀h a (p : 0<a),a≤h → (walk rh grh y L h a p).mean (loss y)≤(charge a:ℝ)*δ := by
  intro h
  induction h with
  | zero=>intro a p small;omega
  | succ h ih=>
    intro a p enough
    rw [walk]
    split
    · rename_i one
      subst a
      simp [loss,indicator,mean,SmallPart.safe,charge]
    · rename_i h1
      have big : 1<a := by omega
      have pos:=chargePositive big
      let debit:=((charge a-1:ℕ):ℝ)*δ
      have nn : 0≤debit:=mul_nonneg (Nat.cast_nonneg _) ep
      have noLoss : indicator False = 0 := by simp [indicator]
      let child:=walk rh grh y L h
      have after_bound (b : Blocks a y L) :
          (after child (SmallFactorLiteralPrepare.next rh grh a y L p b)).mean (loss y)≤
            indicator (badStop y (SmallFactorDispatcher.next a y L p b))+debit := by
        rw [SmallFactorLiteralPrepare.next_eq]
        cases SmallFactorDispatcher.next a y L p b with
        | one e=>exact (h1 e).elim
        | prime hp=>simpa only [after,mean,loss,SmallPart.safe,badStop,not_true_eq_false,noLoss,zero_add] using nn
        | exhausted gt=>
          change indicator (¬SmallPart.Rough y a)≤ indicator (¬SmallPart.Rough y a)+debit
          exact le_add_of_nonneg_right nn
        | divide d=>
          have f:=divideFacts d
          have x:=ih d.val (by have :=d.property.1;omega) (by have :=d.property.2.1;omega)
          have z:=ih (a/d.val) (by omega) (by omega)
          have hq : (charge d.val:ℝ)+(charge (a/d.val):ℝ)≤((charge a-1:ℕ):ℝ) := by exact_mod_cast chargeOfSplit d
          have rate : (charge d.val:ℝ)*δ+(charge (a/d.val):ℝ)*δ≤debit := by
            rw [←add_mul];exact mul_le_mul_of_nonneg_right hq ep
          have sum := (add_le_add x z).trans rate
          simpa only [after,child,badStop,noLoss,zero_add] using (joined_mean y d _ _).trans sum
        | compress w=>
          have z:=ih w.base (by have :=w.base_ge;omega) (by have :=w.base_lt;omega)
          have hq : (charge w.base:ℝ)≤((charge a-1:ℕ):ℝ) := by exact_mod_cast chargeOfPower w
          have cost:=z.trans (mul_le_mul_of_nonneg_right hq ep)
          simp only [after,map_mean,badStop,noLoss,zero_add]
          simp only [loss,poweredSafe]
          exact cost
      rw [mean_bind]
      have whole:=mono (block a y L) _ _ after_bound
      rw [mean_add,mean_const] at whole
      have total:=whole.trans (add_le_add_left (bound a p) debit)
      have step : ((charge a-1:ℕ):ℝ)+1=charge a := by exact_mod_cast Nat.sub_add_cancel pos
      exact total.trans_eq (by dsimp [debit];nlinarith only [congrArg (·*δ) step])

theorem block_bound (y L s : ℕ) (sp : 0<s)
    (price : ∀a : ℕ,∀p : 0<a,s*count (fun b : Blocks a y L=>badStop y (SmallFactorDispatcher.next a y L p b))≤
        Fintype.card (Blocks a y L)) (a : ℕ) (p : 0<a) :
    (block a y L).mean (fun b=>indicator (badStop y (SmallFactorDispatcher.next a y L p b)))≤1/(s:ℝ) := by
  let event:=fun b : Blocks a y L=>badStop y (SmallFactorDispatcher.next a y L p b)
  rw [block_mean]
  change prob event≤1/(s:ℝ)
  rw [prob_card]
  have c : 0<(Fintype.card (Blocks a y L):ℝ):=Nat.cast_pos.mpr Fintype.card_pos
  have pos : 0<(s:ℝ):=Nat.cast_pos.mpr sp
  apply (div_le_div_iff₀ c pos).mpr
  simp only [one_mul]
  rw [mul_comm]
  exact_mod_cast price a p

end SmallFactorFairConfidence
set_option linter.hashCommand false in
#print axioms SmallFactorFairConfidence.recursive
