module

public import BitYPublicNorm
public import BitYPreFeasible
public import BitYProbeCountRecur

@[expose] public section

/-! Simultaneous evaluation of the natural Euclidean floor sum and
the exact swap count, with logarithmic descending depth. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible BitYMetadata
open BitYProbeCount (lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
namespace Floor
open BitPrivateStripFloorPrice (natural signed along prefixMeter)
open EuclideanFloorSum (swaps linear)
variable {S : Type} {e : S → T} {w f g : S → ℕ}

theorem modn (a : Num e w f) (b : Num e w g) : Num e w (fun s => f s % g s) :=
  (a.sub (b.mul (a.div b))).eq (fun s => Nat.mod_eq_sub_mul_div.symm)

theorem test (a : Num e w f) (b : Num e w g) :
    Fast e w (fun s => .bit (decide (f s ≤ g s))) := by
  obtain ⟨p,_,hp,u⟩ := a.fast
  obtain ⟨q,_,hq,v⟩ := b.fast
  refine ⟨.app (.app leCode p) q,_,((hp.add hq).add ((Small.const 38).mul a.width)).add (.const 37),?_⟩
  intro s c
  have h := BitYPre.le_apply (u s c) (v s c)
  exact h.mono (by have := min_le_left (f s).size (g s).size; omega)

theorem linear_fast {h m a c : S → ℕ} (u : Num e w h) (v : Num e w m)
    (x : Num e w a) (y : Num e w c) :
    Num e w (fun s => linear (h s) (m s) (a s) (c s)) :=
  ((x.div v).mul ((u.mul (u.sub (.const 1))).div (.const 2))).add ((y.div v).mul u)

theorem sum_le (h m a c : ℕ) : (natural h m a c).1 ≤ h*(a*h+c) := by
  rw [BitPrivateStripFloorPrice.natural_eq,EuclideanFloorSum.correct]
  unfold EuclideanFloorSum.spec
  apply le_trans (b:=∑ _ ∈ Finset.range h, (a*h+c))
  · exact Finset.sum_le_sum fun i hi => (Nat.div_le_self _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left a (Finset.mem_range.mp hi).le) _)
  · simp

theorem swap_le (h m a c : ℕ) : (natural h m a c).2 ≤ 2*m.size+1 := by
  rw [BitPrivateStripFloorPrice.natural_eq]
  exact Nat.add_le_add_right (EuclideanFloorSum.logarithmic m a) _

structure Arg where
  h : ℕ
  m : ℕ
  a : ℕ
  c : ℕ
  W : ℕ
  wh : h.size ≤ W
  wm : m.size ≤ W
  wa : a.size ≤ W
  wc : c.size ≤ W

def input (s : Arg) := T.pair (num s.h) (.pair (num s.m) (.pair (num s.a) (num s.c)))
def ans (s : Arg) := natural s.h s.m s.a s.c
def output (s : Arg) := T.pair (num (ans s).1) (num (ans s).2)
def live (s : Arg) := decide (1 ≤ s.m*(s.a%s.m))
abbrev Active := {s // live s=true}

theorem live_iff (s : Arg) : live s=true ↔ s.m≠0 ∧ s.a%s.m≠0 := by
  rw [live,decide_eq_true_eq]
  exact (show 0<s.m*(s.a%s.m) ↔ _ by simp [Nat.pos_iff_ne_zero])

def next (s : Active) : Arg :=
  let a := s.val
  let y := (a.a%a.m)*a.h+a.c%a.m
  have pm : 0 < a.m := Nat.pos_of_ne_zero ((live_iff _).mp s.property).1
  have hl : y/a.m≤a.h := by
    rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pm]
    have t := Nat.mul_le_mul_right a.h (Nat.mod_lt a.a pm)
    have v := Nat.mod_lt a.c pm
    rw [Nat.succ_mul] at t
    dsimp [y]
    rw [Nat.succ_mul,Nat.mul_comm a.h]
    omega
  ⟨y/a.m,a.a%a.m,a.m,y%a.m,a.W,(Nat.size_le_size hl).trans a.wh,
    (Nat.size_le_size (Nat.mod_lt _ pm).le).trans a.wm,a.wm,
    (Nat.size_le_size (Nat.mod_lt _ pm).le).trans a.wm⟩

theorem values (s : Active) :
    ans s.val = (linear s.val.h s.val.m s.val.a s.val.c+(ans (next s)).1,(ans (next s)).2+1) := by
  obtain ⟨u,v⟩ := (live_iff _).mp s.property
  unfold ans
  rw [natural,dite_eq_right u,ite_eq_right v]
  rfl

theorem arg_h : Num input Arg.W Arg.h := ⟨Small.scale.mono Arg.wh,Fast.input.left⟩
theorem arg_m : Num input Arg.W Arg.m := ⟨Small.scale.mono Arg.wm,Fast.input.right.left⟩
theorem arg_a : Num input Arg.W Arg.a := ⟨Small.scale.mono Arg.wa,Fast.input.right.right.left⟩
theorem arg_c : Num input Arg.W Arg.c := ⟨Small.scale.mono Arg.wc,Fast.input.right.right.right⟩

theorem size_left : Small Arg.W (fun s => (ans s).1.size) := by
  have v := arg_h.mul ((arg_a.mul arg_h).add arg_c)
  exact v.width.mono fun s => Nat.size_le_size (sum_le _ _ _ _)
theorem size_right : Small Arg.W (fun s => (ans s).2.size) :=
  (((Small.const 2).mul arg_m.width).add (.const 1)).bits.mono
    fun s => Nat.size_le_size (swap_le _ _ _ _)

theorem fast : Fast input Arg.W output := by
  apply Fast.descend live next (fun s => swaps s.m s.a)
    (((Small.const 2).mul arg_m.width).mono fun s => EuclideanFloorSum.logarithmic _ _)
  · intro s
    obtain ⟨u,v⟩ := (live_iff _).mp s.property
    conv_rhs => rw [swaps,ite_eq_right u,ite_eq_right v]
    change swaps (s.val.a%s.val.m) s.val.m < 1+swaps (s.val.a%s.val.m) s.val.m
    exact Nat.lt_add_of_pos_left Nat.one_pos
  · intro s; exact le_rfl
  · exact test (.const 1) (arg_m.mul (modn arg_a arg_m))
  · have t := (linear_fast arg_h arg_m arg_a arg_c).fast
    refine ((t.pull (fun s : {s // live s=false} => s.val)).pair
      (.const (num 1))).output_eq ?_
    intro s
    unfold output ans
    have neg : ¬live s.val=true := by simp [s.property]
    rw [live_iff] at neg
    by_cases h : s.val.m=0
    · simp [h,natural,linear]
    · have b : s.val.a%s.val.m=0 := by by_contra k; exact neg ⟨h,k⟩
      rw [natural,dite_eq_right h,ite_eq_left b]
      rfl
  · have b := modn arg_a arg_m
    have y := (b.mul arg_h).add (modn arg_c arg_m)
    exact (((y.div arg_m).fast.pair (b.fast.pair
      (arg_m.fast.pair (modn y arg_m).fast)))).pull (fun s : Active => s.val)
  · let ctx := fun s : Active => T.pair (input s.val) (output (next s))
    let width := fun s : Active => s.val.W
    have prev : Num ctx width (fun s => (ans (next s)).1) :=
      ⟨size_left.pull next,Fast.input.right.left⟩
    have count : Num ctx width (fun s => (ans (next s)).2) :=
      ⟨size_right.pull next,Fast.input.right.right⟩
    have t := (linear_fast arg_h arg_m arg_a arg_c).bind
      (fun s : Active => s.val) (show Fast ctx width _ from Fast.input.left)
    exact ((t.add prev).fast.pair (count.add (.const 1)).fast).output_eq
      (by intro s; unfold output; rw [values])

end Floor
end BitYPublic
#print axioms BitYPublic.Floor.fast
