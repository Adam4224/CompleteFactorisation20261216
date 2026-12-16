module

public import BitYProbeCountLength
public import BitYProbeCountDivBounds
public import BitYPreDenseGrowth
import all BitProbeDenseDivisionPrice

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc lc_eq)
open private steps_bound steps_value from BitProbeDenseDivisionPrice
open BitProbeDenseDivisionPrice (scan guardCost productCost stepCost steps)
set_option maxHeartbeats 2000000

section Fee
variable {S : Type} {e : S → T} {w a b z q : S → ℕ}

theorem scan_num (ha : Num e w a) : Num e w (fun s => scan (a s)) :=
  (Num.const 10).mul (ha.add (.const 1))

theorem guard_num (ha : Num e w a) (hb : Num e w b) :
    Num e w (fun s => guardCost (a s) (b s)) :=
  ((Num.const 8).add ((Num.const 2).mul (scan_num ha))).add (scan_num hb)

theorem step_num (ha : Num e w a) (hb : Num e w b) (hz : Num e w z) (hq : Num e w q) :
    Num e w (fun s => stepCost (a s) (b s) (z s) (q s)) := by
  have product : Num e w (fun s => productCost (b s) (z s)) :=
    (Num.const 4).add (hb.mul (((Num.const 8).add ((Num.const 2).mul (scan_num hz))).add
      (scan_num (hb.add hz))))
  exact (((((((guard_num ha hb).add (.const 24)).add ((Num.const 2).mul
    (scan_num ha))).add (scan_num hb)).add ((Num.const 2).mul (scan_num hz))).add product).add
      ((Num.const 3).mul (scan_num ((ha.add hb).add hz)))).add (scan_num (hz.add hq))

end Fee

structure Division where
  p : ℕ
  prime : Fact p.Prime
  a : Dense (ZMod p)
  b : Dense (ZMod p)
  mon : (poly b).Monic
  k : ℕ
  L : ℕ
  ha : a.length ≤ L
  hb : b.length ≤ L
  hk : k ≤ L+1

namespace Division
variable (s : Division)

def input := T.pair (num s.p) (.pair (num s.k) (.pair (denseTree s.a) (denseTree s.b)))
def scale := s.p.size+s.L
def result := @steps s.p s.prime s.b s.k s.a
def output := T.pair (.pair (denseTree s.result.1.1) (denseTree s.result.1.2)) (num s.result.2)
def live := decide (s.k ≠ 0 ∧ zero s.a=false ∧ degree s.b ≤ degree s.a)
abbrev Active := {s : Division // s.live=true}
abbrev Done := {s : Division // s.live=false}

theorem large : 1<s.p := s.prime.out.one_lt
theorem len : Small scale L := Small.scale.mono (fun _ => Nat.le_add_left _ _)
theorem fuel : Small scale k := (len.add (.const 1)).mono (fun s => s.hk)
theorem width : Small scale (fun s => s.p.size) := Small.scale.mono (fun _ => Nat.le_add_right _ _)

theorem results : s.result.1.1.length ≤ s.L ∧ s.result.2 ≤ (s.k+1)*(800*(s.L+2)^2) :=
  @steps_bound s.p s.prime s.b s.k s.a s.L s.ha s.hb s.mon

theorem fee : Small scale (fun s => s.result.2) :=
  ((fuel.add (.const 1)).mul ((Small.const 800).mul ((len.add (.const 2)).pow 2))).mono
    fun s => s.results.2

theorem valid (u : Active) : u.val.k ≠ 0 ∧ zero u.val.a=false ∧ degree u.val.b ≤ degree u.val.a :=
  of_decide_eq_true u.property

def child (u : Active) : Division :=
  let s := u.val
  ⟨s.p,s.prime,cancelNext s.a s.b,s.b,s.mon,s.k-1,s.L,
    (dense_cancel_bound s.large s.mon (valid u).2 s.ha).2,s.hb,(Nat.sub_le _ _).trans s.hk⟩

theorem terminal (u : Done) : output u.val =
    .pair (.pair .nil (denseTree u.val.a))
      (num (if u.val.k=0 then 4 else guardCost u.val.a.length u.val.b.length)) := by
  have wrong := of_decide_eq_false (show decide (u.val.k ≠ 0 ∧ zero u.val.a=false ∧
    degree u.val.b ≤ degree u.val.a) = false from u.property)
  unfold output result
  cases hk : u.val.k with
  | zero => rfl
  | succ k =>
    have no : ¬ (zero u.val.a=false ∧ degree u.val.b ≤ degree u.val.a) :=
      fun h => wrong ⟨by omega,h⟩
    simp only [steps,ite_eq_right no,Nat.succ_ne_zero,ite_false]
    rfl

theorem advance (u : Active) : output u.val =
    let s := u.val
    let z := cancelWord s.a s.b
    let t := (child u).result
    .pair (.pair (denseTree (add z t.1.1)) (denseTree t.1.2))
      (num (stepCost s.a.length s.b.length z.length t.1.1.length + t.2)) := by
  letI : Fact u.val.p.Prime := u.val.prime
  have nz := (valid u).1
  simp only [output,result,child]
  cases hk : u.val.k with
  | zero => exact (nz hk).elim
  | succ k =>
    rw [steps,ite_eq_left (valid u).2]
    rfl

end Division
end BitYProbeCount
#print axioms BitYProbeCount.Division.advance
