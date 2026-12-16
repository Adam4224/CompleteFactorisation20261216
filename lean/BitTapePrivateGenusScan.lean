module

public import BitTapePrivateGenusPackets
public import BitTapePrivateForestSource

@[expose] public section

/-! The packet loop and the literal packet scan consume the same prefix,
including the packets that follow a held result. -/
noncomputable section
namespace BitTape.Private.Genus.Packets
open SmallFactorStreamedTrials (scan thenRead ret)
open BitTape.Compact (bin)
open SmallFactorBranch (Divisor)
open SmallDivisor (out)
open GenusTwoCompositeDraw (Bits)
set_option maxRecDepth 26000
set_option maxHeartbeats 350000

def check {a : ℕ} (z : ℕ) (b : Bits a) : Option (Divisor a) :=
  if big : 1<a then BitCantorBudgetedTrial.execute a z (by omega) big b else none

def runInput (a z l : ℕ) (f : Bool) (held : Option (Divisor a)) :=
  scan (PreHit.packet a) (fun b=>if f then none else check z b) l held

def quote (a z l : ℕ) := l*(fee a z l.size+2)+1

theorem sample_skip {a z l d : ℕ} {f : Bool} {w : List Bool} (yes : condition (peek (ready a z l d f))=true)
    (len : w.length=8*a.size) :
    sample.Exec (ready a z l d f) (ready a z l d f) w (discardFee a z+2) :=
  Draw.Block.choose_yes yes (discard_run len)

theorem wire_sample (a z l d : ℕ) (u : List Bool)
    (r : Pre.attempt.Exec (Pre.ready a z) (Pre.found a z d) u (Pre.price a z)) :
    sample.Exec (ready a z l 0 false) (ready a z l d false) u (Pre.price a z+2) := by
  have run : ((outer false).drawSub Pre.attempt).Exec (ready a z l 0 false) (ready a z l d false) u (Pre.price a z) := by
    refine (outer false).drawRun (P:=Pre.attempt) r (m:=ready a z l 0 false) (s:=ready a z l d false) ?_ ?_ ?_
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i h
      cases i
      case held => cases h
      all_goals rfl
  exact Draw.Block.choose_no (P:=discard) (D:=(outer false).drawSub Pre.attempt) (cond:=condition) rfl run

theorem sample_test {a z l : ℕ} (big : 1<a) {w t : List Bool} {b : Bits a}
    (hit : PreHit.packet a w=some (b,t)) : ∃ u, w=u++t ∧
      sample.Exec (ready a z l 0 false) (ready a z l (out (check z b)) false) u (Pre.price a z+2) := by
  obtain ⟨u,eq,go⟩ := Pre.attempt_exec (Z:=z) (Nat.zero_lt_of_lt big) big hit
  have chk : check z b=BitCantorBudgetedTrial.execute a z (Nat.zero_lt_of_lt big) big b := dite_eq_left big
  refine ⟨u,eq,?_⟩
  rw [chk]
  exact wire_sample a z l _ u go

def keep {a : ℕ} (z : ℕ) (f : Bool) (held : Option (Divisor a)) (b : Bits a) :=
  match held with
  | some d=>some d
  | none=>if f then none else check z b

theorem feasible {a z l D : ℕ} {f : Bool} {w t : List Bool} {held : Option (Divisor a)} {b : Bits a}
    (large : f=true ∨ 1<a) (fit : (l+1).size≤D) (r : PreHit.packet a w=some (b,t)) :
    ∃ u, w=u++t ∧ step.Exec (ready a z (l+1) (out held) f) (ready a z l (out (keep z f held b)) f) u (fee a z D) := by
  have dec := decrement_run (a:=a) (z:=z) (d:=out (keep z f held b)) (f:=f) fit
  obtain ⟨u,len,eq,_⟩ := PreHit.tuple_fixed a.size 8 r
  cases held with
  | some d =>
    have haveD : bin d.val≠[] := Pre.nonempty (by have :=d.property.1; omega)
    have test : condition (peek (ready a z (l+1) (out (some d)) f))=true := by
      change (bin d.val).head?.isSome || (bin f.toNat).head?.isSome = true
      cases e : bin d.val with
      | nil => exact (haveD e).elim
      | cons c l => rfl
    have h := (sample_skip test len).seq dec.draw
    rw [List.append_nil] at h
    exact ⟨u,eq,h.mono (by unfold fee;omega)⟩
  | none =>
    cases f with
    | true =>
      have h := (sample_skip (f:=true) (a:=a) (z:=z) (l:=l+1) (d:=0) rfl len).seq dec.draw
      rw [List.append_nil] at h
      exact ⟨u,eq,h.mono (by unfold fee;omega)⟩
    | false =>
      have big : 1<a := large.resolve_left (by decide)
      obtain ⟨v,eq,sample⟩ := sample_test (z:=z) (l:=l+1) big r
      have h := sample.seq dec.draw
      rw [List.append_nil] at h
      exact ⟨v,eq,h.mono (by unfold fee;omega)⟩

theorem go {a z l D : ℕ} {f : Bool} (large : f=true ∨ 1<a) (fit : l.size≤D)
    {w t : List Bool} {held ans : Option (Divisor a)}
    (hit : runInput a z l f held w=some (ans,t)) : ∃ u, w=u++t ∧
    block.Exec (ready a z l (out held) f) (ready a z 0 (out ans) f) u (l*(fee a z D+2)+1) := by
  induction l generalizing w held with
  | zero =>
    simp only [runInput,scan,ret,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    have tr : step.Travel .active (ready a z 0 (out held) f) (ready a z 0 (out held) f) [] 0 :=
      Draw.Runs.refl _ _
    exact ⟨[],rfl,by simpa only [block,Nat.zero_mul,Nat.zero_add] using (tr.exit rfl)⟩
  | succ l ih =>
    rw [runInput,scan] at hit
    obtain ⟨b,q,got,rest⟩ := Forest.then_some hit
    have next : runInput a z l f (keep z f held b) q=some (ans,t) := by cases held <;> exact rest
    obtain ⟨u,wu,s⟩ := feasible (z:=z) (l:=l) large fit (held:=held) got
    obtain ⟨v,qv,recv⟩ := ih ((Nat.size_le_size (Nat.le_succ _)).trans fit) next
    have tr := s.travel (i:=Port.active) (by
      change bin 1≠[]
      exact Pre.nonempty (by decide))
    refine ⟨u++v,by rw [wu,qv,List.append_assoc],?_⟩
    exact (Draw.Runs.trans tr recv).mono (by rw [Nat.succ_mul];omega)

theorem all {a z l : ℕ} {f : Bool} (large : f=true ∨ 1<a) {w t : List Bool} {held ans : Option (Divisor a)}
    (hit : runInput a z l f held w=some (ans,t)) : ∃ u, w=u++t ∧
    block.Exec (ready a z l (out held) f) (ready a z 0 (out ans) f) u (quote a z l) :=
  go large le_rfl hit

end BitTape.Private.Genus.Packets
