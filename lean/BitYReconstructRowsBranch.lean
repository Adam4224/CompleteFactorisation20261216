module

public import BitYReconstructItinerary
public import BitYReconstructRational

@[expose] public section

/-! The itinerary runs when the rational correction returns a row.
All exits preserve the exact source meter. -/
namespace BitYReconstruct.Rows
open BitXCode BitYCost BitYPre BitYReconstruct
open NativeMixedLedger (Archive Family)
open MainInternalChildLoop (Outcome)
open BitPublicBackendClock (itineraryRun)
open LiteralArchiveSquare (itinerary)
open BitPublicOrderClock (Run)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

def joinResult {n k raw : ℕ} (A : ℕ) (archive : Archive raw k) (F : Family n k)
    (ids : List archive.Row) (rational : Run (Outcome n (ZMod n))) (setup : ℕ) :
    Run (Outcome n (ZMod n)) :=
  match rational.1 with
  | .failed => (.failed,rational.2+setup)
  | .factor d h => (.factor d h,rational.2+setup)
  | .row z =>
    let p := itineraryRun A archive F ids (itinerary k) z
    (p.1,rational.2+p.2+setup)

def keepRational : T := .mk (.fst (.fst .arg)) (plus (.snd (.fst .arg)) (.snd .arg))

def useFields (M N K G : T) : T :=
  let z := T.fst (.snd (.fst (.fst .arg)))
  let value := itineraryCode M N G (itinerarySlots K) z
  .app (.lam billThree) (.mk value (.mk (.snd (.fst .arg)) (.snd .arg)))

def branchBody (M N K G : T) : T :=
  let tag := T.fst (.fst (.fst .arg))
  .branch tag keepRational (.branch (.snd tag) (useFields M N K G) keepRational)

def branchFrame {n : ℕ} (r : Run (Outcome n (ZMod n))) (s : ℕ) :=
  T.pair (runTree (outcomeTree (residue n)) r) (num s)

theorem keep_counted {n : ℕ} (r : Run (Outcome n (ZMod n))) (s B : ℕ) (ctx body : T)
    (fit : (r.2+s).size≤B) :
    Within keepRational (push (branchFrame r s) body ctx)
      (runTree (outcomeTree (residue n)) (r.1,r.2+s)) (80*B+40) := by
  let e := push (branchFrame r s) body ctx
  have head : Within (.fst (.fst .arg)) e (outcomeTree (residue n) r.1) 4 := Within.arg.left.left
  have charge : Within (.snd (.fst .arg)) e (num r.2) 4 := Within.arg.left.right
  have extra : Within (.snd .arg) e (num s) 3 := Within.arg.right
  exact (Within.mk head (plus_small charge extra
    ((Nat.size_le_size (Nat.le_add_right _ _)).trans fit)
    ((Nat.size_le_size (Nat.le_add_left _ _)).trans fit))).mono (by omega)

def branchCost {n k raw : ℕ} (A B U : ℕ) (ar : Archive raw k) (F : Family n k)
    (ids : List ar.Row) (r : Run (Outcome n (ZMod n))) :=
  match r.1 with
  | .row z => itineraryPrice B n U*((itineraryRun A ar F ids (itinerary k) z).2+1)
  | _ => 0

theorem branch_counted {n k raw A B U i j l m : ℕ} {M N K G f ctx : T}
    {ar : Archive raw k} {F : Family n k} {ids : List ar.Row}
    (pos : 0<n) (r : Run (Outcome n (ZMod n))) (setup : ℕ)
    (fields : Itinerary.Fields A ar F ids (itinerary k) f U B)
    (fit : (joinResult A ar F ids r setup).2.size≤B)
    (ha : Within M (push (branchFrame r setup) (branchBody M N K G) ctx) (num A) i)
    (hn : Within N (push (branchFrame r setup) (branchBody M N K G) ctx) (num n) j)
    (hk : Within K (push (branchFrame r setup) (branchBody M N K G) ctx) (num k) l)
    (hf : Within G (push (branchFrame r setup) (branchBody M N K G) ctx) f m) :
    Within (branchBody M N K G) (push (branchFrame r setup) (branchBody M N K G) ctx)
      (runTree (outcomeTree (residue n)) (joinResult A ar F ids r setup))
      (i+j+l+m+itinerarySlotsWork k+branchCost A B U ar F ids r+200*B+200) := by
  rcases r with ⟨o,d⟩
  cases o with
  | failed =>
    have h := keep_counted ((.failed : Outcome n (ZMod n)),d) setup B ctx (branchBody M N K G) fit
    exact (Within.no Within.arg.left.left.left h).mono (by simp only [branchCost]; omega)
  | factor p h =>
    have tail := keep_counted ((.factor p h : Outcome n (ZMod n)),d) setup B ctx (branchBody M N K G) fit
    exact (Within.yes Within.arg.left.left.left (Within.yes Within.arg.left.left.left.right tail)).mono
      (by simp only [branchCost]; omega)
  | row z =>
    let e := push (branchFrame (.row z,d) setup) (branchBody M N K G) ctx
    let run := itineraryRun A ar F ids (itinerary k) z
    have h {x : ℕ} (le : x≤d+run.2+setup) : x.size≤B := (Nat.size_le_size le).trans fit
    have scalar : Within (.fst (.snd (.fst (.fst .arg)))) e (residue n z) 6 := Within.arg.left.left.right.left
    have first : Within (.snd (.fst .arg)) e (num d) 4 := Within.arg.left.right
    have charge : Within (.snd .arg) e (num setup) 3 := Within.arg.right
    have out := itinerary_counted pos fields ha hn hf (slots_counted hk) scalar (h (x:=run.2) (by omega))
    have add := bill_three (outcomeTree (residue n) run.1) e (a:=d) (b:=run.2) (c:=setup)
      (h (by omega)) (h (by omega)) (h (by omega)) (h (by omega))
    have receipt := Within.app Within.lam (Within.mk out (Within.mk first charge)) add
    have tag : Within (.fst (.fst (.fst .arg))) e (.tag 1) 5 := Within.arg.left.left.left
    have exit := Within.yes (a:=keepRational) tag (Within.no (b:=keepRational) tag.right receipt)
    exact exit.mono (by simp only [branchCost]; omega)

end
end BitYReconstruct.Rows
