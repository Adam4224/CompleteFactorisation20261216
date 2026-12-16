module

public import BitYAffineRoute

@[expose] public section

/-! Both retry budgets, the unit guard and routing to the field input.
All fees are uniform in the comparison word. -/
namespace BitYAffine
open BitXCode BitYCost BitYPre BitYFeasible
open BitNumericalRationalSetup (first width affine)
open BitYSetup.Field.Guard (failed factor pass)
set_option maxRecDepth 20000
set_option maxHeartbeats 3900000

def search (l u n : ℕ) (test : ℕ → Bool) (bits : List Bool) :=
  first (width l u) (fun i => (affine l u i).filter test) n bits

def place (M o Q : ℕ) (bits : List Bool) :=
  route (search (M/2) (3*M/4) o (fun _ => true) bits)
    (fun r t => done (pass (.pair (num Q) (num r))) t)

def guard (N M o Q : ℕ) (bits : List Bool) :=
  let z := Q%N
  if z.gcd N = 1 then place M o Q bits
  else if z = 0 then done failed bits else done (factor (z.gcd N)) bits

def result (N M p o : ℕ) (test : ℕ → Bool) (bits : List Bool) :=
  route (search (3*M/4) M p test bits) (guard N M o)

variable {S : Type} {e : S → T} {w N M p o Q K : S → ℕ}
  {bits : S → List Bool} {v : S → T} {test : S → ℕ → Bool}

theorem place_fast (hm : Num e w M) (ho : Num e w o) (small : Small w o) (hq : Num e w Q)
    (b : Fast e w (fun s => .bits (bits s))) :
    Fast e w (fun s => place (M s) (o s) (Q s) (bits s)) := by
  have lo := hm.div (.const 2)
  have hi := ((Num.const 3).mul hm).div (.const 4)
  let r := fun s => search (M s/2) (3*M s/4) (o s) (fun _ => true) (bits s)
  have call : ∀ s : S, ∀ j, j ≤ 3*M s/4 →
      Call (.pair (.literal (.bit true)) .nil) (num j) (.bit true) 1 :=
    fun _ _ _ => Call.body .literal
  have a := retries (test:=fun _ _ => true) lo hi ho small b (.const _) (.const 1) call
  apply join (r:=r) (f:=fun s j t => done (pass (.pair (num (Q s)) (num j))) t) a
  obtain ⟨env,i,t⟩ := access (r:=r) (e:=e) (x:=fun s => 3*M s/4)
    (fun z => bounded (M z.s/2) _ (o z.s) (fun _ => true) (bits z.s) _ _ z.seen) hi.width
  have q := hq.bind (fun z : Hit r => z.s) env
  exact (((Fast.const (.tag 1)).pair ((q.fast.pair i.fast).pair (.const .nil))).pair t).pair (.const .nil)

theorem guard_fast (hn : Num e w N) (hm : Num e w M) (ho : Num e w o) (small : Small w o)
    (hq : Num e w Q) (b : Fast e w (fun s => .bits (bits s))) :
    Fast e w (fun s => guard (N s) (M s) (o s) (Q s) (bits s)) := by
  have z := rem hq hn
  have d := z.gcd hn
  have f : Fast e w (fun s => factor ((Q s%N s).gcd (N s))) :=
    (Fast.const (.tag 2)).pair (d.fast.pair (.const (.pair .nil .nil)))
  exact branch (d.eq_test (.const 1)) (place_fast hm ho small hq b)
    (branch (z.eq_test (.const 0)) (((Fast.const failed).pair b).pair (.const .nil))
      ((f.pair b).pair (.const .nil)))

theorem result_fast (hn : Num e w N) (hm : Num e w M) (hp : Num e w p) (sp : Small w p)
    (ho : Num e w o) (so : Small w o) (b : Fast e w (fun s => .bits (bits s)))
    (fn : Fast e w v) (fee : Small w K)
    (call : ∀ s j, j ≤ M s → Call (v s) (num j) (.bit (test s j)) (K s)) :
    Fast e w (fun s => result (N s) (M s) (p s) (o s) (test s) (bits s)) := by
  have lo := ((Num.const 3).mul hm).div (.const 4)
  let r := fun s => search (3*M s/4) (M s) (p s) (test s) (bits s)
  have a := retries lo hm hp sp b fn fee call
  apply join (r:=r) (f:=fun s => guard (N s) (M s) (o s)) a
  obtain ⟨env,i,t⟩ := access (r:=r) (e:=e) (fun z => bounded _ _ _ _ _ _ _ z.seen) hm.width
  let g := fun z : Hit r => z.s
  exact guard_fast (hn.bind g env) (hm.bind g env) (ho.bind g env) (so.pull g) i t

end BitYAffine
#print axioms BitYAffine.result_fast
