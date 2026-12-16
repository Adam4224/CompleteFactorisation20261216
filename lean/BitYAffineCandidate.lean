module

public import BitYAffineFast

@[expose] public section

/-! Apply the predicate only to in-range candidates. The cost interface
does not assume anything about its behavior above the actual interval. -/
namespace BitYAffine
open BitXCode BitYCost BitYPre BitYCoin KalaiExactCoin BitYFeasible
open BitNumericalRationalSetup (first width affine)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {S : Type} {e : S → T} {w n l u K : S → ℕ} {v : S → T}
  {test : S → ℕ → Bool} {bits : S → List Bool}

theorem check_rank (lo : Num e w l) (hi : Num e w u) {i : S → ℕ} (idx : Num e w i)
    (fn : Fast e w v) (fee : Small w K)
    (call : ∀ s j, j ≤ u s → Call (v s) (num j) (.bit (test s j)) (K s)) :
    Fast e w (fun s => packetAnswer num ((affine (l s) (u s) (i s)).filter (test s))) := by
  have bound := (idx.add (.const 1)).le_test (hi.sub lo)
  let P := fun s => decide (i s + 1 ≤ u s - l s)
  let Y := {s // P s = true}
  let val := fun a : Y => l a.val + 1 + i a.val
  have hval : ∀ a : Y, val a ≤ u a.val := by
    intro a
    have ok := of_decide_eq_true a.property
    unfold val
    omega
  apply Fast.split bound
  · have arg := ((lo.add (.const 1)).add idx).fast.pull (fun a : Y => a.val)
    obtain ⟨p,_,cp,ep⟩ := fn.pull (fun a : Y => a.val)
    obtain ⟨q,_,cq,eq⟩ := arg
    have r := fee.pull (fun a : Y => a.val)
    refine ⟨.branch (.app p q) (.literal .nil) (.mk q (.literal .nil)),_,
      (((((cp.add cq).add r).add (.const 1)).add cq).add (.const 3)),?_⟩
    intro a ρ
    have ok : i a.val+1 ≤ u a.val-l a.val := of_decide_eq_true a.property
    have run := (call a.val (val a) (hval a)).run (ep a ρ) (eq a ρ)
    dsimp only
    rw [affine,ite_eq_left (show i a.val < u a.val-l a.val by omega)]
    change Within _ _ (packetAnswer num ((some (val a)).filter (test a.val))) _
    cases b : test a.val (val a) with
    | false =>
      rw [b] at run
      simp only [Option.filter,b,Bool.false_eq_true,↓reduceIte,packetAnswer]
      exact (Within.no run .literal).mono (by omega)
    | true =>
      rw [b] at run
      simp only [Option.filter,b,↓reduceIte,packetAnswer]
      exact (Within.yes run ((eq a ρ).mk .literal)).mono (by omega)
  · refine (Fast.const .nil).output_eq ?_
    intro a
    have neg : ¬ i a.val+1 ≤ u a.val-l a.val := of_decide_eq_false a.property
    rw [affine,ite_eq_right (show ¬ i a.val < u a.val-l a.val by omega)]
    rfl

theorem retries (lo : Num e w l) (hi : Num e w u)
    (nn : Num e w n) (ns : Small w n) (b : Fast e w (fun s => .bits (bits s)))
    (fn : Fast e w v) (fee : Small w K)
    (call : ∀ s j, j ≤ u s → Call (v s) (num j) (.bit (test s j)) (K s)) :
    Fast e w (fun s => packetScanTree num (first (width (l s) (u s))
      (fun i => (affine (l s) (u s) i).filter (test s)) (n s) (bits s))) := by
  let k := fun s => width (l s) (u s)
  have z := (hi.sub lo).sub (.const 1)
  apply fast (k:=k) (f:=fun s i => (affine (l s) (u s) i).filter (test s))
    z.size z.width nn ns b
  obtain ⟨a,d,r⟩ := params (k:=k) lo hi (fun _ => rfl)
  have env : Fast (frame e k) (fun a => w a.1) (fun a => e a.1) :=
    Fast.right (x:=fun a => num (rank a)) Fast.input
  exact check_rank a d r (Fast.bind (fun x : Draw k => x.1) env fn)
    (fee.pull (fun x : Draw k => x.1)) (fun x => call x.1)

end BitYAffine
#print axioms BitYAffine.retries
