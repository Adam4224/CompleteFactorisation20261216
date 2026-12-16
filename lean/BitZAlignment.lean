module

public import BitZRecursive

@[expose] public section

/-! Link the branches of the recursive machine to the finite fair
reader on the exact suffix. Stack and gate work are bounded by a
single polynomial per visited node, for the original input width. -/
namespace BitZRecursive
open BitXHeap (Word RAM)
open BitZFrame (overhead expense test quotient nodeFee)
open BitZOutput (emit combine output)
open RecursiveDovetailPrice (weight Answer children splits)
open PrintedDovetailRound (Factor)
open FairStoppedSuffix
open BitFactoringProgram (gate)
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Program} {b e N : ℕ}

theorem pilot_le (h : Certified p e) (m : RAM) (le : N.size ≤ b) :
    pilot p b N m ≤ nodeFee p.gate e b := by
  have cost := BitZFrame.expense_bound h.gate m (Nat.zero_le _) le
  unfold pilot nodeFee
  omega

theorem double_le (h : Certified p e) (m m' : RAM) (le : N.size ≤ b) {k : ℕ} (hk : k ≤ N) :
    pilot p b N m + expense p.gate N k m' ≤ nodeFee p.gate e b := by
  have fst := BitZFrame.expense_bound h.gate m (Nat.zero_le _) le
  have snd := BitZFrame.expense_bound h.gate m' hk le
  unfold pilot nodeFee
  omega

theorem leaf (n : ℕ) :
    some (emit n) = output (some (.leaf n)) := by
  simp [output,VerifiedFactorTree.Tree.primes,BitZOutput.write]

theorem children_read {l r : Reader Answer} {w u v : Word} {x y : Answer}
    (h : l.read w = some (x,u)) (g : r.read u = some (y,v)) (t : ℕ) :
    (children l r t).read w =
      some (((do return VerifiedFactorTree.Tree.node (← x.1) (← y.1)),t+x.2+y.2),v) := by
  rw [children,Reader.execute_bind,h]
  dsimp only
  rw [Reader.execute_bind,g]; rfl

theorem aligned (h : Certified p e) (n : ℕ) (w : Word) (m : RAM)
    (large : 1 < N) (le : N.size ≤ b) (enough : weight N * capacity b ≤ w.length) :
    Aligned p b e n N w (call p b n N w m) := by
  induction n generalizing N w m with
  | zero =>
    have pay := (pilot_le h m le).trans
      (Nat.le_mul_of_pos_left _ (RecursiveDovetailPrice.positive large))
    unfold Aligned
    rw [call,BitZFrame.test_eq h.gate,reader,RecursiveDovetailPrice.execute]
    refine ⟨(_,gate N),rfl,?_,pay.trans (Nat.le_add_left _ _),Nat.le_add_right _ _⟩
    cases NativeLiteralPrimeTest.test N
    · rfl
    · exact leaf N
  | succ n ih =>
    have per := RecursiveDovetailPrice.positive large
    have pay := (pilot_le h m le).trans (Nat.le_mul_of_pos_left _ per)
    unfold Aligned
    rw [call,BitZFrame.test_eq h.gate,reader,RecursiveDovetailPrice.execute]
    by_cases pr : NativeLiteralPrimeTest.test N = true
    · simp only [pr,ite_true]
      exact ⟨(some (.leaf N),gate N),rfl,leaf N,pay.trans (Nat.le_add_left _ _),Nat.le_add_right _ _⟩
    simp only [ite_eq_right pr]
    let start := (BitZGate.gate p.gate N 0 m).mem
    let a := BitZScheduler.execute p.controller p.batch N w start
    have bits := (demand_le le).trans ((Nat.le_mul_of_pos_left _ per).trans enough)
    obtain ⟨⟨ans,cost⟩,obs,res,price,tail⟩ :=
      BitZScheduler.split h.clock p.batch N w start (by omega) bits
    change a.result = ans.map Subtype.val at res
    change a.charge ≤ cost at price
    change w.length ≤ a.tail.length + BitZScheduler.demand N at tail
    cases ans with
    | none =>
      erw [res]
      refine ⟨(none,gate N+cost),?_,rfl,?_,?_⟩
      · rw [Reader.execute_bind,obs]; rfl
      · change pilot p b N m + a.charge ≤ gate N + cost + _
        omega
      · exact tail.trans (Nat.add_le_add_left ((demand_le le).trans (Nat.le_mul_of_pos_left _ per)) _)
    | some k =>
      have size := VerifiedFactorTree.child_bounds k.property
      have sum := splits k
      have split : weight N * capacity b =
          weight k.val * capacity b + weight (N/k.val) * capacity b + capacity b := by
        rw [sum,Nat.succ_mul,Nat.add_mul]
      have req := demand_le le
      let mem := (BitZGate.gate p.gate N k.val a.mem).mem
      let l := call p b n k.val a.tail mem
      let r := call p b n (N/k.val) l.tail l.mem
      obtain ⟨x,rx,ox,cx,tx⟩ := ih a.tail mem k.property.1 (size.2.1.le.trans le) (by omega)
      change a.tail.length ≤ l.tail.length + weight k.val * capacity b at tx
      obtain ⟨y,ry,oy,cy,ty⟩ := ih l.tail l.mem size.1 (size.2.2.le.trans le) (by omega)
      have read := children_read rx ry (gate N+cost)
      change l.written = _ at ox
      change r.written = _ at oy
      change l.charge ≤ _ at cx
      change r.charge ≤ _ at cy
      change l.tail.length ≤ r.tail.length + _ at ty
      have div := BitZFrame.quotient_eq h.gate N k.val a.mem k.property.2.1.le
      erw [res]
      simp only [Option.map_some]
      erw [div]
      refine ⟨((do return VerifiedFactorTree.Tree.node (← x.1) (← y.1)),gate N+cost+x.2+y.2),
        ?_,?_,?_,?_⟩
      · rw [Reader.execute_bind,obs]; exact read
      · change combine l.written r.written = _
        rw [ox,oy]
        exact BitZOutput.combine_eq _ _
      · change pilot p b N m + a.charge + expense p.gate N k.val a.mem + l.charge + r.charge ≤
          gate N+cost+x.2+y.2 + weight N * nodeFee p.gate e b
        have pc := double_le h m a.mem le k.property.2.1.le
        rw [sum,Nat.succ_mul,Nat.add_mul]
        omega
      · change w.length ≤ r.tail.length + weight N * capacity b
        omega

end BitZRecursive

set_option linter.hashCommand false in
#print axioms BitZRecursive.aligned
