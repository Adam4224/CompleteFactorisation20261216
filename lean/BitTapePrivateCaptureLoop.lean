module

public import BitTapePrivateCaptureData

@[expose] public section

/-! Induction over the exact private slot sequence. Screen fees are
conserved across slots, while one ordinary fee pays each controller lap. -/
noncomputable section
namespace BitTape.Private.Capture
open BitXCode (T)
open BitYPrivate (CaptureStep CaptureSlot CaptureQuota captureWalk prependReply captureDone)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
open ReachedPublicCursor (Private)
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000

variable {N : ℕ} {ctx : T} {I : PairCode} {cap : Caps}
variable {fuel gain guard ordinary : ℕ} {R : Draw.Block Port} {cost : ℕ → Counts→List Bool→ℕ}
variable {valid : Counts→Prop} {reserve : Counts→ℕ} {next : CaptureSlot N}

structure Laps (N : ℕ) (R : Draw.Block Port) (ctx : T) (I : PairCode) (cap : Caps)
    (next : CaptureSlot N) (cost : ℕ → Counts→List Bool→ℕ) (valid : Counts→Prop) (guard ordinary fuel gain : ℕ) : Prop where
  rows : ∀ h b (c : Counts) L, cap.rows≤ c.rows → h+b≤ fuel → valid c → c.rows≤ cap.rows →
    R.Exec (live N ctx I cap h b c L) (terminal ctx I L (.returned [] [] (.rows : MainPrivateStoppedDriver.Halt N) [])) [] ordinary
  raw : ∀ b (c : Counts) L, c.rows<cap.rows → 0+b≤ fuel → valid c → c.rows≤ cap.rows →
    R.Exec (live N ctx I cap 0 b c L)
      (terminal ctx I L (.returned [] [] (.exhaustion .raw : MainPrivateStoppedDriver.Halt N) [])) [] ordinary
  stop : ∀ h b (c : Counts) L w out (s : List Bool), c.rows<cap.rows → valid c → guard ≤ s.length → next b c w=.stop (some out,s) → h+1+b≤ fuel →
    ∃ u, w=u++s ∧ R.Exec (live N ctx I cap (h+1) b c L) (terminal ctx I L out) u (ordinary+cost b c w)
  advance : ∀ h b (c : Counts) L w row keep d (s : List Bool), c.rows<cap.rows → valid c → guard ≤ s.length →
    next b c w=.next row keep d s → h+1+b≤ fuel →
    ∃ u, w=u++s ∧ R.Exec (live N ctx I cap (h+1) b c L) (live N ctx I cap h (b+1) d (L.add (bump b row keep)))
      u (ordinary+cost b c w)

  bounded : ∀ b (c : Counts) w row keep (d : Counts) tail, c.rows<cap.rows → valid c → b<fuel →
    next b c w=.next row keep d tail → d.rows≤ cap.rows ∧ (bump b row keep).cells≤ gain

def FactorSpace (L : Books) (out : Private N) (m : Store Port Cell) (h gain : ℕ) : Prop :=
  match out with
  | .factor .. => (m .obs).length+(m .kept).length+(m .scalars).length ≤ L.cells+h*gain
  | _ => True

theorem space_end (L : Books) (out : Private N) (h gain : ℕ) :
    FactorSpace L out (terminal ctx I L out) h gain := by
  cases out with
  | factor d f =>
    change L.cells≤ L.cells+h*gain
    exact Nat.le_add_right _ _
  | _ => exact trivial

theorem space_next {b h : ℕ} {L : Books} {m : Store Port Cell}
    {row : PrivateChronological.Row N} {keep : Option PrivateWordProduct.Records} {out : Private N}
    (w : (bump b row keep).cells≤ gain) (fit : FactorSpace (L.add (bump b row keep)) out m h gain) :
    FactorSpace L (PrivateChronologicalLinear.prepend b (fun _=>keep) row out) m (h+1) gain := by
  have eq : (L.add (bump b row keep)).cells = L.cells + (bump b row keep).cells := by
    simp only [Books.add,Books.cells,List.length_append];omega
  cases out with
  | factor d f =>
    simp only [FactorSpace,PrivateChronologicalLinear.prepend,eq,Nat.succ_mul] at fit ⊢
    omega
  | _ => exact trivial

theorem live_ne (N : ℕ) (ctx : T) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts) (L : Books) :
    live N ctx I cap h b c L Port.loop≠[] := by
  change [Cell.bit true]≠[]
  simp

def loop (R : Draw.Block Port) := R.again .loop

theorem travel (policy : Laps N R ctx I cap next cost valid guard ordinary fuel gain)
    (quota : CaptureQuota next cost valid reserve) {h b : ℕ} {c : Counts} (ok : valid c)
    (hb : h+b≤ fuel) (he : c.rows≤ cap.rows)
    {L : Books} {w s : List Bool} {out : Private N} (space : guard ≤ s.length)
    (hit : captureWalk cap.rows next h b c w = (some out,s)) :
    ∃ u m, w=u++s ∧ retainedTerminal ctx I L out m ∧ FactorSpace L out m h gain ∧
      R.Travel .loop (live N ctx I cap h b c L) m u ((h+1)*(ordinary+2)+reserve c) := by
  induction h generalizing b c L w s out with
  | zero =>
    by_cases full : cap.rows≤ c.rows
    · simp only [captureWalk,captureDone,ite_eq_left full,Prod.mk.injEq,Option.some.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨[],_,rfl,terminal_of _ _ _ _,space_end _ _ _ _,(policy.rows 0 b c L full hb ok he |>.travel (live_ne _ _ _ _ _ _ _ _)).mono (by rw [Nat.one_mul];omega)⟩
    · simp only [captureWalk,captureDone,ite_eq_right full,Prod.mk.injEq,Option.some.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨[],_,rfl,terminal_of _ _ _ _,space_end _ _ _ _,(policy.raw b c L (by omega) hb ok he |>.travel (live_ne _ _ _ _ _ _ _ _)).mono (by rw [Nat.one_mul];omega)⟩
  | succ h ih =>
    by_cases full : cap.rows≤ c.rows
    · simp only [captureWalk,captureDone,ite_eq_left full,Prod.mk.injEq,Option.some.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨[],_,rfl,terminal_of _ _ _ _,space_end _ _ _ _,(policy.rows (h+1) b c L full hb ok he |>.travel (live_ne _ _ _ _ _ _ _ _)).mono
        (by rw [Nat.add_mul,Nat.one_mul];omega)⟩
    · have free : c.rows<cap.rows := by omega
      simp only [captureWalk,ite_eq_right full] at hit
      cases e : next b c w with
      | stop r =>
        rw [e] at hit
        change r=(some out,s) at hit
        have p := quota.stop b c w ok
        have law := policy.stop h b c L w out s free ok space (e.trans (congrArg CaptureStep.stop hit)) hb
        obtain ⟨u,wu,run⟩ := law
        exact ⟨u,_,wu,terminal_of _ _ _ _,space_end _ _ _ _,(run.travel (live_ne _ _ _ _ _ _ _ _)).mono (by rw [Nat.add_mul,Nat.one_mul];omega)⟩
      | next row keep d tail =>
        obtain ⟨dOk,paid⟩ := quota.advance b c w row keep d tail ok e
        rw [e] at hit
        change prependReply b keep row (captureWalk cap.rows next h (b+1) d tail)=(some out,s) at hit
        rcases sub : captureWalk cap.rows next h (b+1) d tail with ⟨_|later,finish⟩
        · rw [sub] at hit
          cases hit
        rw [sub] at hit
        change (some (PrivateChronologicalLinear.prepend b (fun _=>keep) row later),finish)=(some out,s) at hit
        obtain ⟨ho,hs⟩ := Prod.mk.inj hit
        have eq := Option.some.inj ho
        subst finish
        obtain ⟨head,size⟩ := policy.bounded b c w row keep d tail free ok (by omega) e
        obtain ⟨v,m,vs,hm,fit,run⟩ := ih dOk (by omega) head (L:=L.add (bump b row keep)) space sub
        have enough : guard≤ tail.length := by rw [vs,List.length_append]; omega
        obtain ⟨u,wu,first⟩ := policy.advance h b c L w row keep d tail free ok enough e hb
        refine ⟨u++v,m,by rw [wu,vs,List.append_assoc],?_,?_,((first.travel (live_ne _ _ _ _ _ _ _ _)).trans run).mono ?_⟩
        · rw [←eq]
          exact terminal_prepend _ _ _ _ _ _ _ _ hm
        · rw [←eq]
          exact space_next size fit
        · rw [Nat.add_mul (h+1),Nat.one_mul]
          omega

theorem exec (policy : Laps N R ctx I cap next cost valid guard ordinary fuel gain)
    (quota : CaptureQuota next cost valid reserve) {h b : ℕ} {c : Counts} (ok : valid c)
    (hb : h+b≤ fuel) (he : c.rows≤ cap.rows)
    {L : Books} {w s : List Bool} {out : Private N} (space : guard ≤ s.length)
    (hit : captureWalk cap.rows next h b c w = (some out,s)) :
    ∃ u m, w=u++s ∧ retainedTerminal ctx I L out m ∧ FactorSpace L out m h gain ∧
      (loop R).Exec (live N ctx I cap h b c L) m u ((h+1)*(ordinary+2)+reserve c+1) := by
  obtain ⟨u,m,wu,hm,fit,go⟩ := travel policy quota ok hb he space hit
  exact ⟨u,m,wu,hm,fit,go.exit (terminal_stop _ _ _ _ hm)⟩

end BitTape.Private.Capture
#print axioms BitTape.Private.Capture.exec
