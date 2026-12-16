module

public import BitYPreNode

@[expose] public section

/-! Separate the number of curve stages and packet draws from binary
visit costs so the preliminary's established envelope can be reused. -/
namespace BitYPre

open BitYFeasible BitYArithmetic

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem powerSearch_small {S : Type} {w x : S → ℕ} (hx : Small w x) :
    Small w (fun s => powerSearchCost (x s)) := by
  have hs : Small w (fun s => (x s).size) := hx.mono (fun _ => size_self _)
  have shift := (hx.mul (pow_step_small (hx.add (.const 1)))).add (.const 18)
  have test := (hx.mul (pow_step_small ((hx.mul hx).add (.const 1)))).add (.const 18)
  have round := ((shift.add test).add ((Small.const 300).mul hx)).add (.const 400)
  have root := (hx.mul round).add (.const 65)
  have oneTry := (((root.add test).add ((Small.const 280).mul hx)).add (.const 750)).add (.const 32)
  have range := (hx.mul (((Small.const 30).mul hs).add (.const 36))).add (.const 7)
  exact (((range.add (hx.mul oneTry)).add ((Small.const 38).mul hx)).add (.const 38))

private theorem prime_small {S : Type} {w x : S → ℕ} (hx : Small w x) :
    Small w (fun s => primePrice (x s)) := by
  have p := (Small.const (1000000*(NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1))).mul
    ((hx.add (.const 1)).pow 8)
  exact p.mono (fun s => primePrice_bound (x s))

def prepareUnit (a z : ℕ) : ℕ :=
  30*a.size+36+(divTestCost a.size+82)+280*(a.size+z.size+1)+primePrice a.size+powerSearchCost a.size+1107

theorem prepare_unit (a z : ℕ) : prepareCost a z ≤ (z+1)*prepareUnit a z := by
  have small₁ := Nat.size_le_size (min_le_left a (z+1))
  have small₂ := min_le_right a (z+1)
  have range : (min a (z+1))*(30*(min a (z+1)).size+36) ≤ (z+1)*(30*a.size+36) :=
    Nat.mul_le_mul small₂ (by omega)
  have divisors := Nat.mul_le_mul_right (divTestCost a.size+82) small₂
  let base := 280*(a.size+z.size+1)+primePrice a.size+powerSearchCost a.size+1107
  have baseLe : base≤(z+1)*base := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right base (show 1≤z+1 by omega)
  have eq : prepareUnit a z=(30*a.size+36)+(divTestCost a.size+82)+base := by unfold prepareUnit base; omega
  rw [eq,Nat.mul_add,Nat.mul_add]
  unfold prepareCost trialDivisorCost rangeCost base at *
  omega

private theorem prepareUnit_small {S : Type} {w a z : S → ℕ} (ha : Small w (fun s => (a s).size))
    (hz : Small w (fun s => (z s).size)) : Small w (fun s => prepareUnit (a s) (z s)) := by
  have div : Small w (fun s => divTestCost (a s).size + 82) :=
    (((ha.mul (((Small.const 159).mul ha).add (.const 192))).add ((Small.const 150).mul ha)).add (.const 400)).add (.const 82)
  have overhead := (Small.const 280).mul ((ha.add hz).add (.const 1))
  have range := ((Small.const 30).mul ha).add (.const 36)
  exact ((((range.add div).add overhead).add (prime_small ha)).add (powerSearch_small ha)).add (.const 1107)

private theorem tuplePrice_small {S : Type} {w a : S → ℕ} (ha : Small w a) :
    Small w (fun s => tuplePrice (a s) 8) := by
  have bits : Small w (fun s => (a s).size) := ha.mono (fun _ => size_self _)
  have coin := (ha.mul (((Small.const 15).mul bits).add (.const 50))).add (.const 11)
  have digit := (coin.add ((Small.const 30).mul ha)).add (.const 60)
  exact ((Small.const 8).mul (digit.add (.const (15*(8:ℕ).size+85)))).add (.const 14) |>.mono (fun s => by
    unfold tuplePrice digitPrice BitYCoin.price
    omega)

def nodeScale (z d : ℕ) : ℕ := (z+1)+d*(z+4)

theorem node_polynomial :
    ∃ m : ℕ, ∀ a z d : ℕ, nodePrice a z d ≤ nodeScale z d*(a.size+z.size+d.size+2)^m := by
  obtain ⟨e,trial⟩ := trialCap_bound
  let w := fun s : ℕ × ℕ × ℕ => s.1.size+s.2.1.size+s.2.2.size
  have ha : Small w (fun s => s.1.size) := Small.scale.mono (fun s => by unfold w; omega)
  have hz : Small w (fun s => s.2.1.size) := Small.scale.mono (fun s => by unfold w; omega)
  have hd : Small w (fun s => s.2.2.size) := Small.scale.mono (fun s => by unfold w; omega)
  let aUnit := fun s : ℕ × ℕ × ℕ => prepareUnit s.1 s.2.1
  let bUnit := fun s : ℕ × ℕ × ℕ => tuplePrice s.1.size 8+15*s.2.2.size+1+100+(s.1.size+s.2.1.size+2)^e
  let cUnit := fun s : ℕ × ℕ × ℕ => 38*s.1.size+200
  have aSmall : Small w aUnit := prepareUnit_small ha hz
  have bSmall : Small w bUnit :=
    ((((tuplePrice_small ha).add ((Small.const 15).mul hd)).add (.const 1)).add (.const 100)).add
      (((ha.add hz).add (.const 2)).pow e)
  have cSmall : Small w cUnit := ((Small.const 38).mul ha).add (.const 200)
  obtain ⟨m,fit⟩ := (aSmall.add bSmall).add cSmall
  refine ⟨m,fun a z d => ?_⟩
  let s := (a,z,d)
  have big : 1≤nodeScale z d := by unfold nodeScale; omega
  have pa := prepare_unit a z
  have pb : packetRound a.size d (trialCap a z+1) ≤ (z+4)*bUnit s := by
    let base := tuplePrice a.size 8+15*d.size+1+100
    have eq : bUnit s=base+(a.size+z.size+2)^e := rfl
    rw [eq,Nat.mul_add]
    have fit₁ : base ≤ (z+4)*base := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right base (show 1≤z+4 by omega)
    have fit₂ : trialCap a z≤(z+4)*(a.size+z.size+2)^e :=
      (trial a z).trans (Nat.mul_le_mul_right _ (by omega))
    unfold packetRound base at *
    omega
  have nodeEq : nodePrice a z d=prepareCost a z + d*packetRound a.size d (trialCap a z+1)+cUnit s := by
    unfold nodePrice cUnit
    dsimp only [s]
    omega
  rw [nodeEq]
  calc
    _ ≤ (z+1)*aUnit s+(d*(z+4))*bUnit s+cUnit s := by
      rw [Nat.mul_assoc]
      exact Nat.add_le_add_right (Nat.add_le_add pa (Nat.mul_le_mul_left d pb)) _
    _ ≤ nodeScale z d*(aUnit s+bUnit s+cUnit s) := by
      rw [Nat.mul_add (nodeScale z d),Nat.mul_add (nodeScale z d)]
      have x := Nat.mul_le_mul_right (aUnit s) (Nat.le_add_right (z+1) (d*(z+4)))
      have y := Nat.mul_le_mul_right (bUnit s) (Nat.le_add_left (d*(z+4)) (z+1))
      have zz := Nat.mul_le_mul_right (cUnit s) big
      rw [Nat.one_mul] at zz
      exact Nat.add_le_add (Nat.add_le_add x y) zz
    _ ≤ _ := Nat.mul_le_mul_left _ (fit s)

end BitYPre
