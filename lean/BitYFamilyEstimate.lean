module

public import BitYFamilyInvoke
public import BitYProbeCountPrice
public import BitYProbeFamily

@[expose] public section

/-! A uniform bound for the visit price of the entire family. Taking
a maximum preserves a single factorial, even though the address,
resident callbacks and the retry limits vary across the slots. -/
namespace BitYFamily
open BitYProbe BitYProbeCount
set_option maxHeartbeats 2600000

noncomputable section

def coarse (N L B H : ℕ) :=
  let d := drawsPrice N L B
  1+d+(N.size*(1+15+d+access N.size+100*N.size.size+100*H+1100)+20)+
    100*H+64*N.size.size+700+60

theorem coarse_poly {l b h : ℕ → ℕ}
    (hl : Poly Nat.size l) (hb : Poly Nat.size b) (hh : Poly Nat.size h) :
    Poly Nat.size (fun N => coarse N (l N) (b N) (h N)) := by
  have n := Poly.self Nat.size
  have d := ((((Poly.const 4).mul hl).add
    ((n.add (.const 2)).pow (BitYSeed.exp widthFast))).add hb).add (.const 250)
  have a := n.mul (((Poly.const 15).mul n.size).add (.const 30))
  have w := (Poly.const 100).mul hh
  have c := (((((Poly.const (1+15)).add d).add a).add
    ((Poly.const 100).mul n.size)).add w).add (.const 1100)
  exact ((((((Poly.const 1).add d).add ((n.mul c).add (.const 20))).add w).add
    ((Poly.const 64).mul n.size)).add (.const 700)).add (.const 60)

theorem full_le (N L b h t : ℕ) (pos : 1 ≤ t) :
    fullPrice N N.size L (b*t) (h*t) ≤ coarse N L b h*t := by
  have bound : (h*t).size ≤ h*t := Nat.size_le.mpr Nat.lt_two_pow_self
  have u : coarse N L (b*t) (h*t) =
      coarse N L 0 0 + (b + N.size*(b+100*h) + 100*h)*t := by
    unfold coarse drawsPrice
    ring
  have v : coarse N L b h =
      coarse N L 0 0 + (b + N.size*(b+100*h) + 100*h) := by
    unfold coarse drawsPrice
    ring
  calc
    _ ≤ coarse N L (b*t) (h*t) := by
      unfold fullPrice price seqCost coarse
      dsimp only
      gcongr
    _ ≤ _ := by
      rw [u,v,add_mul (coarse N L 0 0)]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ pos) _

end
end BitYFamily
set_option linter.hashCommand false in
#print axioms BitYFamily.full_le
