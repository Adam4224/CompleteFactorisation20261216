module

public import BitTapePanelCost

@[expose] public section

noncomputable section
namespace BitTape.Panel
open BitYFeasible (Small)
open BitYParameters (Query)
set_option maxHeartbeats 1800000

theorem reserve_small (P : Engine) : Small BitYParameters.width (fun s => reserve P s.N s.k) := by
  have x := BitZClock.digits
  have c : Small BitYParameters.width (fun s => Inspect.price s.N) := by
    obtain ⟨d,h⟩ := Inspect.small
    exact ⟨d, fun s => (h s.N).trans (Nat.pow_le_pow_left (by unfold BitYParameters.width;omega) _)⟩
  have a := BitYParameters.packed_index.width
  have b := BitYParameters.timeout.width
  have g := ((Small.const 2).mul x).add (.const 3)
  have j := ((Small.const 3).mul x).add (.const 4)
  have v := ((x.mul g).add ((Small.const 3).mul x)).add (.const 4)
  have guess' := ((((j.add (.const 1)).add g).add (.const 1))).add
    ((v.add (.const 1)).add ((x.add (.const 2)).add (.const 2)))
  have leaf' := (((((Small.const (3+1)).add (x.bits.add (.const 2))).add (.const 1)).add
    (x.add (.const 2))).add (.const 1)).add (.const 1)
  have z : Small BitYParameters.width (fun s => s.N.size+s.k+2) := Small.scale.add (.const 2)
  have prep' := ((z.pow Clock.engine.degree).add (.const 1)).add
    (((Small.const 4).mul b).add (.const 2))
  have coin := ((Small.const 2).mul x.bits).add (.const 3)
  have base := ((((c.add leaf').add coin).add guess').add prep').add a
  exact (((base.add b).add x).add (.const 40)).add
    P.small

theorem reserve_poly (P : Engine) : ∃ d : ℕ, ∀ N k : ℕ, 0<N → k<count N → reserve P N k≤(N.size+2)^d := by
  obtain ⟨d,h⟩ := reserve_small P
  refine ⟨2*d,fun N k pos lt => (h ⟨N,k,pos⟩).trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  change N.size+k+2≤(N.size+2)^2
  have e := count_le pos
  nlinarith

def degree (P : Engine) := (reserve_poly P).choose
def base (P : Engine) (N : ℕ) := (N.size+2)^(degree P)
def cap (P : Engine) (N : ℕ) := base P N*(1+∑ k ∈ Finset.range (count N),2^width P N k)

theorem charge (P : Engine) {N : ℕ} (pos : 0<N) (w : Stream) :
    price P N w ≤ base P N*factor P N w :=
  (price_le P N w).trans (Nat.mul_le_mul_right _ ((reserve_poly P).choose_spec N _ pos (index_lt N w)))

theorem capped (P : Engine) {N : ℕ} (pos : 0<N) (w : Stream) : price P N w ≤ cap P N := by
  apply (charge P pos w).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  unfold extra
  split <;> simp

end BitTape.Panel
#print axioms BitTape.Panel.capped
