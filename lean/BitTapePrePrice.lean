module

public import BitTapePreBlock
public import BitTapePreHitRate

@[expose] public section

noncomputable section
namespace BitTape.Pre
open BitTape.Compact (bin)
open SmallFactorBranch (Divisor)
open BitXHeap (Safe)
open SmallDivisor (out)
open PreHit (packet z trials)
open BitCantorBudgetedTrial (execute)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 16384
variable {N Z i : ℕ} {w t : List Bool}

open BitYFeasible (Small)
open Filter

def overhead (N : ℕ) := 200*N.size+20*(z N).size+200
def stepCost (e N : ℕ) := (N.size+2)^e+overhead N+SmallDivisor.unit N (z N)+Genus.unit N (z N)

theorem poly (e : ℕ) : Small Nat.size (stepCost e) := by
  have h : Small Nat.size (fun N : ℕ => N.size) := Small.scale
  have a := PreHit.z_small
  have c : Small Nat.size overhead := (((Small.const 200).mul h).add ((Small.const 20).mul a)).add (.const 200)
  exact ((((h.add (.const 2)).pow e).add c).add
    (SmallDivisor.polynomial (n:=id) (z:=z) h a)).add (Genus.polynomial (n:=id) (z:=z) h a)

theorem envelope {e : ℕ} (p : PrePrologue.price N ≤ (N.size+2)^e) :
    cost N ≤ (trials N+1)*(z N+2)*stepCost e N := by
  have a : setupPrice N+1+1+1+(5*N.size+10) ≤ (z N+2)*stepCost e N := by
    unfold setupPrice division stepCost overhead
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega
  have b : price N (z N)+2 ≤ (z N+2)*stepCost e N := by
    unfold price drawCost stepCost overhead
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega
  have r := Nat.mul_le_mul_left (trials N) b
  unfold cost work
  rw [Nat.mul_assoc (trials N+1),Nat.add_mul (trials N),Nat.one_mul]
  omega

theorem fits_cost {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,cost N≤BitYCutoff.f k N := by
  obtain ⟨e,b⟩ := PrePrologue.uniform_stack
  filter_upwards [PreHit.cost late (poly e),eventually_gt_atTop (1:ℕ)] with N h big
  exact (envelope (b N big)).trans h
end BitTape.Pre
#print axioms BitTape.Pre.fits_cost
