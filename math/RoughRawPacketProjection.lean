module

public import RoughFieldProbeComposition

@[expose] public section

/-! The raw words behind a rich return still coincide with the physical
packet identities used by the original stopped payoff. -/
noncomputable section
namespace RoughRawPacketProjection
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open RoughInitializedSetupPacket (Accepted finish forget forget_eq)
open RoughReachedSetupData (raw)
open PhysicalRationalBits
open PhysicalRationalGcd (Packet received supportedAux)
open PhysicalFieldSetup (stopFailure)
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev rich {N n M b : ℕ} [NeZero N] (test : ℕ→Bool) (base : ℕ→ℕ→Form (n+2)) (t : Packet M b) :=
  finish (N:=N) base (RoughRationalPacketPrefix.evaluated test t.words) t.coeffs

theorem received_of_row {N n M b : ℕ} [NeZero N] (test : ℕ→Bool) (base : ℕ→ℕ→Form (n+2))
    (t : Packet M b) {a : Accepted n} (ret : rich (N:=N) test base t=.row a) :
    received test t=some (raw a) := by
  unfold rich RoughRationalPacketPrefix.evaluated at ret
  cases qret : prime test M (b^3) t.words.1 with
  | none => simp [qret,finish] at ret
  | some q =>
    cases g : GuardedPublicDependency.guardUnit (q:ZMod N) with
    | error e => cases e <;> simp [qret,g,finish,stopFailure] at ret
    | ok _ =>
      cases rret : offset M (b^2) t.words.2 with
      | none => simp [qret,g,rret,finish] at ret
      | some r =>
        cases checked : PhysicalFieldSetup.run (N:=N) q r (base q r) t.coeffs with
        | failed => simp [qret,g,rret,finish,checked] at ret
        | factor _ _ => simp [qret,g,rret,finish,checked] at ret
        | row f =>
          have eq : (⟨q,r,t.coeffs,f⟩ : Accepted n)=a := by
            simpa only [qret,g,rret,finish,checked,Outcome.row.injEq] using ret
          subst a
          simp only [received,drawBits,qret,rret,raw]; rfl

theorem supported_of_rows {N n M b : ℕ} [NeZero N] (test : ℕ→Bool) (base : ℕ→ℕ→Form (n+2))
    (ts : List (Packet M b)) {rows : List (Accepted n)}
    (ret : RoughInitializedSetupPool.evaluated (rich (N:=N) test base) ts=.row rows) :
    supportedAux test ts=some (rows.map raw) := by
  induction ts generalizing rows with
  | nil =>
    have eq : []=rows := Outcome.row.inj ret
    subst rows
    rfl
  | cons t ts ih =>
    rw [RoughInitializedSetupPool.evaluated] at ret
    cases head : rich (N:=N) test base t with
    | failed => simp [head] at ret
    | factor _ _ => simp [head] at ret
    | row a =>
      cases rest : RoughInitializedSetupPool.evaluated (rich (N:=N) test base) ts with
      | failed => simp [head,rest,RoughInitializedSetupPool.prepend] at ret
      | factor _ _ => simp [head,rest,RoughInitializedSetupPool.prepend] at ret
      | row as =>
        have eq : a::as=rows := by simpa only [head,rest,RoughInitializedSetupPool.prepend,Outcome.row.injEq] using ret
        subst rows
        simp only [supportedAux,received_of_row test base t head,ih rest,List.map_cons]; rfl

def forgetRows {N n : ℕ} : Outcome N (List (Accepted n))→Outcome N (List (Form (n+2)))
  | .failed => .failed
  | .factor d proper => .factor d proper
  | .row rows => .row (rows.map Accepted.field)

theorem forget_aux {N n M b : ℕ} [NeZero N] (test : ℕ→Bool) (base : ℕ→ℕ→Form (n+2))
    (ts : List (Packet M b)) :
    forgetRows (RoughInitializedSetupPool.evaluated (rich (N:=N) test base) ts)=
      PhysicalRationalGcd.auxRun (N:=N) test base ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have slotEq : forget (rich (N:=N) test base t)=PhysicalRationalGcd.slot (N:=N) test base t :=
      forget_eq test base t
    rw [RoughInitializedSetupPool.evaluated,PhysicalRationalGcd.auxRun,←slotEq,←ih]
    cases rich (N:=N) test base t with
    | failed => rfl
    | factor _ _ => rfl
    | row _ => cases RoughInitializedSetupPool.evaluated (rich (N:=N) test base) ts <;> rfl

theorem stopped_value {N n m A B b : ℕ} [NeZero N] (test : ℕ→Bool)
    (S : ℕ→ℕ→Form (n+2)) (T : ℕ→ℕ→Form (m+2))
    (F : OriginalAuxiliaryPool.FieldDraw→List OriginalAuxiliaryPool.FieldDraw→ℝ)
    (t : Packet A b) (ts : List (Packet B b)) :
    RoughFieldProbeComposition.value (fun p=>F (raw p.1) (p.2.map raw))
      (RoughSetupDataCursor.combine (rich (N:=N) test S t) (RoughInitializedSetupPool.evaluated (rich (N:=N) test T) ts))=
    PhysicalRationalEarlyLaw.stoppedPay (N:=N) test S T (fun _=>1) F t ts := by
  have slotEq : forget (rich (N:=N) test S t)=PhysicalRationalGcd.slot (N:=N) test S t :=
    forget_eq test S t
  rw [PhysicalRationalEarlyLaw.stoppedPay,PhysicalRationalGcd.run,←slotEq,←forget_aux (N:=N) test T ts]
  cases head : rich (N:=N) test S t with
  | failed => rfl
  | factor _ _ => rfl
  | row f =>
    cases aux : RoughInitializedSetupPool.evaluated (rich (N:=N) test T) ts with
    | failed => rfl
    | factor _ _ => rfl
    | row fs =>
      have hm := received_of_row test S t head
      have ha := supported_of_rows test T ts aux
      change F (raw f) (fs.map raw)=PhysicalRationalEarlyLaw.gate test F t ts
      simp only [PhysicalRationalEarlyLaw.gate,hm,ha,Option.elim_some]

end RoughRawPacketProjection

set_option linter.hashCommand false in
#print axioms RoughRawPacketProjection.received_of_row
set_option linter.hashCommand false in
#print axioms RoughRawPacketProjection.supported_of_rows
set_option linter.hashCommand false in
#print axioms RoughRawPacketProjection.stopped_value
