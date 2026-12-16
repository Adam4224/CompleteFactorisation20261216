module

public import BitYProbeCountEuclidPlan

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitProbeDenseClock (reduceRun powRun pow_bound pow_value powStep reduction productCost)
open BitProbeDenseDivisionPrice (cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

structure Power where
  p : ℕ
  prime : Fact p.Prime
  g : Dense (ZMod p)
  a : Dense (ZMod p)
  k : ℕ
  L : ℕ
  hg : g.length ≤ L
  ha : a.length ≤ L
  hk : k.size ≤ L
  pos : 1 ≤ L
  mon : (poly g).Monic

namespace Power
variable (s : Power)
def input := T.pair (num s.p) (.pair (num s.k) (.pair (denseTree s.g) (denseTree s.a)))
def scale := s.p.size+s.L
def result := @powRun s.p s.prime s.g s.a s.k
def output := T.pair (denseTree s.result.1) (num s.result.2)
def live := decide (s.k ≠ 0)
abbrev Active := {s : Power // s.live=true}
abbrev Done := {s : Power // s.live=false}
theorem large : 1<s.p := s.prime.out.one_lt
theorem len : Small scale L := Small.scale.mono (fun _ => Nat.le_add_left _ _)
theorem fuel : Small scale (fun s => s.k.size) := len.mono (fun s => s.hk)
theorem width : Small scale (fun s => s.p.size) := Small.scale.mono (fun _ => Nat.le_add_right _ _)
theorem outlen : Small scale (fun s => s.result.1.length) := by
  apply len.mono
  intro u
  let _ := u.prime
  unfold result
  rw [pow_value]
  exact (BitProbeDenseLengths.power_length _ _ _ u.mon).trans u.hg

theorem fee : Small scale (fun s => s.result.2) := by
  have triple := (Small.const 3).mul len
  have double := (Small.const 2).mul len
  have d : Small scale (fun s => cap (3*s.L)) :=
    (Small.const 1000).mul ((triple.add (.const 2)).pow 3)
  have h : Small scale (fun s => reduction s.L) :=
    d.add ((Small.const 32).mul ((triple.add len).add (.const 1)))
  have prod : Small scale (fun s => productCost (2*s.L) s.L) :=
    (Small.const 32).mul (((double.add len).add (.const 1)).pow 2)
  have step : Small scale (fun s => powStep s.L) :=
    (h.add ((Small.const 2).mul prod)).add (.const 16)
  exact ((fuel.add (.const 1)).mul step).mono (fun u =>
    @pow_bound u.p u.prime u.g u.a u.k u.L u.mon u.hg u.ha u.pos)

theorem valid (u : Active) : u.val.k ≠ 0 := of_decide_eq_true u.property

def child (u : Active) : Power :=
  let s := u.val
  ⟨s.p,s.prime,s.g,s.a,s.k/2,s.L,s.hg,s.ha,
    (Nat.size_le_size (Nat.div_le_self _ _)).trans s.hk,s.pos,s.mon⟩

theorem terminal (u : Done) : output u.val =
    let r := @reduceRun u.val.p u.val.prime [1] u.val.g
    .pair (denseTree r.1) (num r.2) := by
  let _ := u.val.prime
  have no := of_decide_eq_false (show decide (u.val.k ≠ 0)=false from u.property)
  unfold output result
  rw [powRun,dite_eq_left (not_not.mp no)]

theorem advance (u : Active) : output u.val =
    let s := u.val
    let h := (child u).result
    let sq := mul h.1 h.1
    let fee := h.2 + productCost h.1.length h.1.length + 16
    if s.k%2=0 then
      let r := @reduceRun s.p s.prime sq s.g
      .pair (denseTree r.1) (num (fee+r.2))
    else
      let r := @reduceRun s.p s.prime (mul sq s.a) s.g
      .pair (denseTree r.1) (num (fee+productCost sq.length s.a.length+r.2)) := by
  let _ := u.val.prime
  unfold output result
  rw [powRun,dite_eq_right (valid u)]
  by_cases h : u.val.k%2=0 <;> simp only [h,ite_true,ite_false] <;> rfl

end Power
end BitYProbeCount
#print axioms BitYProbeCount.Power.advance
