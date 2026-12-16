module

public import BitZPrefixRound
public import BitZMean

@[expose] public section

/-! The complete machine is invariant under arbitrary padding of
the comparison word. The suffix grows by precisely the appended bits. -/
namespace BitZRecursive
open BitXHeap (Word RAM)
open RecursiveDovetailPrice (weight splits)
open FairStoppedSuffix.Reader (uniform uniform_take)
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {p : Program} {e b N : ℕ}

theorem append_call (h : Certified p e) (n : ℕ) (x y : Word) (m : RAM)
    (large : 1 < N) (le : N.size ≤ b) (enough : weight N * capacity b ≤ x.length) :
    call p b n N (x++y) m =
      let a := call p b n N x m
      {a with tail := a.tail++y} := by
  induction n generalizing N x m with
  | zero => rfl
  | succ n ih =>
    let start := (BitZGate.gate p.gate N 0 m).mem
    let z := BitZScheduler.execute p.controller p.batch N x start
    have req := demand_le le
    have bits := req.trans ((Nat.le_mul_of_pos_left _ (RecursiveDovetailPrice.positive large)).trans enough)
    have ext : BitZScheduler.execute p.controller p.batch N (x++y) start =
        {z with tail := z.tail++y} :=
      BitZPrefix.rounds h.clock.generator p.batch N (N.size+1) 1 x y start (by omega) bits
    simp only [call]
    split
    · rfl
    erw [ext]
    obtain ⟨⟨v,_⟩,_,res,_,tail⟩ := BitZScheduler.split h.clock p.batch N x start (by omega) bits
    change z.result = v.map Subtype.val at res
    change x.length ≤ z.tail.length + BitZScheduler.demand N at tail
    cases v with
    | none =>
      erw [res]
      rfl
    | some k =>
      have size := VerifiedFactorTree.child_bounds k.property
      have sum : weight N * capacity b =
          weight k.val * capacity b + weight (N/k.val) * capacity b + capacity b := by
        rw [splits k,Nat.succ_mul,Nat.add_mul]
      let mem := (BitZGate.gate p.gate N k.val z.mem).mem
      let l := call p b n k.val z.tail mem
      have pre : weight k.val * capacity b ≤ z.tail.length := by omega
      have extL := ih z.tail mem k.property.1 (size.2.1.le.trans le) pre
      obtain ⟨_,_,_,_,len⟩ := aligned h n z.tail mem k.property.1 (size.2.1.le.trans le) pre
      change z.tail.length ≤ l.tail.length + weight k.val * capacity b at len
      have extR := ih l.tail l.mem size.1 (size.2.2.le.trans le) (by omega)
      have div := BitZFrame.quotient_eq h.gate N k.val z.mem k.property.2.1.le
      erw [res]
      simp only [Option.map_some]
      erw [extL,div,extR]

theorem append_run (h : Certified p e) (x y : Word) (large : 1 < N)
    (bits : need N ≤ x.length) :
    run p N (x++y) =
      let a := run p N x
      {a with tail := a.tail++y} :=
  append_call h _ x y _ large le_rfl bits

theorem stable (h : Certified p e) (large : 1 < N) (L : ℕ) (bits : need N ≤ L) :
    average p N L = expected p N := by
  let pay := fun w => ((run p N w).charge:ℝ)
  have eq : uniform L (fun w => pay (w.take (need N))) = uniform (need N) pay := by
    simpa only [Nat.sub_add_cancel bits] using uniform_take (need N) (L-need N) pay
  refine Eq.trans ?_ eq
  have same (w : Word) (hw : w.length = L) : pay w = pay (w.take (need N)) := by
    have len : need N ≤ (w.take (need N)).length := by simp [hw,bits]
    have a := append_run h (w.take (need N)) (w.drop (need N)) large len
    rw [List.take_append_drop] at a
    exact congrArg (fun z => (z.charge:ℝ)) a
  exact le_antisymm (FairCursorLaw.uniform_mono _ _ _ (fun w hw => (same w hw).le))
    (FairCursorLaw.uniform_mono _ _ _ (fun w hw => (same w hw).ge))

end BitZRecursive

set_option linter.hashCommand false in
#print axioms BitZRecursive.stable
