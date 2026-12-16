module

public import BitTapePreHitMainBundle

@[expose] public section

/-! Preserve the entire proposal stream across sampling, chronological
lookup and the rational multiplication. No copies or scans are needed. -/
noncomputable section
namespace BitTape.PreHit.Main.Bundle
open BitTape.Compact (bin)
open BitXHeap (Safe encode)
open BitYBackend (Rate Cost Final)
open BitYCutoff (f)
open BitZPrice (index)
open LateAuxiliarySchedule (base)
open BitPublicAttempt (Ready)
open FifthIncomingNormalization (M)
open ReachedVerifiedFactorOutput (Factor)
open Filter
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 200000
variable {k N n : ℕ} {w tail : List Bool}
open Front (Mem Wide bank source Direct)
open BitTape.PreHit.Main.Joined (answer pair rational scalar route returned)

open BitTape.PreHit.Main.Joined (give proceed layout limit check checked paid bill dichotomy)
open BitTape.Rational.Branch (choose choose_yes choose_no)

def left : Link Joined.Stack Slot where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h; cases h;rfl
  backward := by rintro (j|j) i h <;> cases h;rfl

theorem kept {C : Block Joined.Stack} {s v : Joined.Mem} (extra : List Cell)
    (h : C.Exec s v n) : (left.subcall C).Exec (frame s extra) (frame v extra) n := by
  apply left.subrun h
  · intro i; rfl
  · intro i; rfl
  · rintro (i|i) e
    · cases e
    · rfl

def found (v : View Slot Cell) := (v (.inl (.inr .factor))).isSome
def unlessFound (P : Block Slot) := choose found (left.subcall Joined.idle) P

theorem pass (P : Block Slot) {s : Joined.Mem} {d : Factor N} (big : 1<N)
    (params : List Cell) (h : answer s d) :
    (unlessFound P).Exec (frame s params) (frame s params) 2 := by
  have test : found (peek (frame s params))=true := by
    change (s (.inr .factor)).head?.isSome=true
    rw [h]
    have pos := Nat.size_pos.mpr (show 0<N from by omega)
    cases eq : N.size with
    | zero => omega
    | succ => rfl
  exact choose_yes (P:=left.subcall Joined.idle) (D:=P) test
    (kept (C:=Joined.idle) (s:=s) (v:=s) (n:=0) params (BitTape.Runs.refl _ _))

theorem proceedField {s : Joined.Mem} {t : Store Slot Cell} {params : List Cell} {P : Block Slot}
    (empty : s (.inr .factor)=[]) (run : P.Exec (frame s params) t n) :
    (unlessFound P).Exec (frame s params) t (n+2) := by
  apply choose_no _ run
  change (s (.inr .factor)).head?.isSome=false
  rw [empty];rfl

def finish (P : Block Slot) := (unlessFound P).seq (left.subcall (Joined.unlessFound check))
def solver (P : Block Slot) := (left.drawSub Joined.program).seq (finish P).draw

variable {P : Block Slot} {z : Final k N} {field : ℕ} {d : Factor N} {params : List Cell}

theorem stop [NeZero N] (big : 1<N) (i : Fin z.call.rows)
    (f : Field P z field params) (done : Main.Stage.Completed z d) :
    ∃ s rest, (finish P).Exec (frame (returned z i) params) (frame s rest)
      (field+2+1+(limit N+2)) ∧ answer s d := by
  have fact := (layout z big i).2.2.2.2.2.2
  rcases dichotomy z done with early|⟨a,h,via⟩
  · rw [early] at fact
    have out : answer (returned z i) d := fact
    exact ⟨_,_,((pass P big params out).seq (kept params (give big out check))).mono (by omega),out⟩
  rw [h] at fact
  have no : returned z i (.inr .factor)=[] := fact
  rcases via with middle|⟨r,v,fieldHit,privateHit,sq,cmp⟩
  · obtain ⟨s,o,g,out⟩ := f.factor i a h d middle
    exact ⟨_,_,((proceedField no g).seq (kept o (give big out check))).mono (by omega),out⟩
  · obtain ⟨s,o,g,p⟩ := f.residue i a h r v fieldHit privateHit
    have cmpRun := proceed p.2.2.2.1 (checked p sq cmp)
    exact ⟨_,_,(proceedField no g).seq (kept o cmpRun),rfl⟩

theorem complete [NeZero N] (big : 1<N) (good : Rational.Build.Live.Ready z.call)
    (ord : (z.scalars.map Prod.fst).Pairwise (·<·)) (f : Field P z field params)
    (hit : Main.Stage.Paid z.call z.call.mark tail) (done : Main.Stage.Completed z d) :
    ∃ pre s rest, z.call.tail=pre++tail ∧
      (solver P).Exec (frame (Joined.initial z) params) (frame s rest) pre (bill z field) ∧
      answer s d := by
  obtain ⟨w,i,word,_,g⟩ := paid z big good ord hit
  obtain ⟨s,r,last,out⟩ := stop big i f done
  have a : (left.drawSub Joined.program).Exec (frame (Joined.initial z) params)
      (frame (returned z i) params) w (Joined.steps z) := by
    apply left.drawRun g
    · intro l;rfl
    · intro l;rfl
    · rintro (l|l) e
      · cases e
      · rfl
  have h := a.seq last.draw
  rw [List.append_nil] at h
  exact ⟨w,s,r,word,h,out⟩

end BitTape.PreHit.Main.Bundle
#print axioms BitTape.PreHit.Main.Bundle.complete
