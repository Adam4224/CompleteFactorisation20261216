module

public import BitYProbeCountDivPlan
public import BitProbeDenseFactor

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc trim)
open BitProbeDenseClock (normalizeRun euclid euclid_bound euclid_value euclidStep normalization)
open BitProbeDenseDivisionPrice (meter cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

structure Euclid where
  p : ℕ
  prime : Fact p.Prime
  a : Dense (ZMod p)
  b : Dense (ZMod p)
  k : ℕ
  L : ℕ
  ha : a.length ≤ L
  hb : b.length ≤ L
  hk : k ≤ L

namespace Euclid
variable (s : Euclid)
def input := T.pair (num s.p) (.pair (num s.k) (.pair (denseTree s.a) (denseTree s.b)))
def scale := s.p.size+s.L
def result := @euclid s.p s.prime s.k s.a s.b
def output := T.pair (denseTree s.result.1) (num s.result.2)
def live := decide (s.k ≠ 0 ∧ zero s.a=false)
abbrev Active := {s : Euclid // s.live=true}
abbrev Done := {s : Euclid // s.live=false}
def norm := @normalizeRun s.p s.prime s.a
def div := @meter s.p s.prime s.b s.norm.1
def rate := 32*(s.a.length+s.b.length+1)
theorem large : 1<s.p := s.prime.out.one_lt
theorem len : Small scale L := Small.scale.mono (fun _ => Nat.le_add_left _ _)
theorem fuel : Small scale k := len.mono (fun s => s.hk)
theorem width : Small scale (fun s => s.p.size) := Small.scale.mono (fun _ => Nat.le_add_right _ _)
theorem outlen : Small scale (fun s => s.result.1.length) := by
  apply len.mono
  intro u
  let _ := u.prime
  unfold result
  rw [euclid_value]
  exact (BitProbeDenseLengths.gcdLoop_length _ _ _).trans (max_le u.ha u.hb)

theorem fee : Small scale (fun s => s.result.2) := by
  have d : Small scale (fun s => cap s.L) := (Small.const 1000).mul ((len.add (.const 2)).pow 3)
  have h : Small scale (fun s => normalization s.L s.p.size) := (Small.const 32).mul
    ((len.add (((Small.const 2).mul width).add (.const 3))).add (.const 1))
  have step : Small scale (fun s => euclidStep s.L s.p.size) :=
    (((Small.const 32).mul ((len.add len).add (.const 1))).add h).add d
  exact ((Small.const 1).add (fuel.mul step)).mono (fun u =>
    @euclid_bound u.p u.prime u.k u.a u.b u.L u.p.size u.ha u.hb le_rfl)

theorem valid (u : Active) : u.val.k ≠ 0 ∧ zero u.val.a=false :=
  of_decide_eq_true u.property

theorem rem_size : (trim s.div.1.2).length ≤ s.L := by
  let _ := s.prime
  unfold div
  rw [BitProbeDenseDivisionPrice.value]
  exact (trim_length _).trans (dense_division_length s.large s.hb s.norm.1).2

def child (u : Active) : Euclid :=
  let s := u.val
  ⟨s.p,s.prime,trim s.div.1.2,s.a,s.k-1,s.L,s.rem_size,s.ha,(Nat.sub_le _ _).trans s.hk⟩

theorem terminal (u : Done) : output u.val =
    .pair (denseTree u.val.b) (num (if u.val.k=0 then 1 else u.val.rate)) := by
  let _ := u.val.prime
  have no := of_decide_eq_false (show decide (u.val.k ≠ 0 ∧ zero u.val.a=false)=false from u.property)
  unfold output result
  cases hk : u.val.k with
  | zero => rfl
  | succ k =>
    have hz : zero u.val.a = true := by
      exact Bool.eq_true_of_not_eq_false (fun h => no ⟨by omega,h⟩)
    simp only [euclid,hz,ite_true,Nat.succ_ne_zero,ite_false,rate]

theorem advance (u : Active) : output u.val =
    .pair (denseTree (child u).result.1)
      (num ((child u).result.2+(u.val.rate+u.val.norm.2+u.val.div.2))) := by
  let _ := u.val.prime
  have nz := (valid u).1
  simp only [output,result,child]
  cases hk : u.val.k with
  | zero => exact (nz hk).elim
  | succ k =>
    simp only [euclid,(valid u).2,Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
    rfl

end Euclid
end BitYProbeCount
#print axioms BitYProbeCount.Euclid.advance
