module

public import BitXCodeSeqStep
public import BitXFinCases

@[expose] public section

/-! Dependent sequences of draws. The result is a finite function
assembled by Fin.cases. The recursive call is suspended in a closure
until a successful draw supplies the rest of the bit stream. -/
namespace BitXCode
open BitProbePaidLoops
open BitProbePaidLoops (step)
set_option autoImplicit false
set_option maxRecDepth 15000

abbrev RDraw {ι : Type} {S : ι → Type} (I : Rel ι) (Q : ∀ i, Rel (S i)) :=
  Arrow I (fun i=>Arrow (RL RB) (fun _=>RRun (Q i)))

abbrev RSeq {ι : Type} {S : ι → Type} (I : Rel ι) (Q : ∀ i, Rel (S i)) :=
  Arrow (RDraw I Q) (fun _=>Arrow (RL RB) (fun _=>RRun (Arrow I Q)))

def paidShiftCode : T :=
  .lam (.app (.fst (.snd (index 2))) (.app succCode .arg))

def paidTailCode : T :=
  .lam (.app (.snd .outer) (.mk (.app predCode (.fst (index 1))) (.mk paidShiftCode .arg)))

def paidSeqLoop : T :=
  let m := T.fst .arg
  let draw := T.fst (.snd .arg)
  let bits := T.snd (.snd .arg)
  let empty := T.mk (.mk (.mk (.mk (.lam .arg) (.literal .nil)) bits) (.literal .nil)) (.literal (num 1))
  let head := T.app (.app draw (.literal (num 0))) bits
  .branch m empty (.app (.app (.app paidStepCode head) paidTailCode) finCaseCode)

abbrev SeqFrame (ρ : T) (m : ℕ) (d b : T) :=
  T.pair (.pair (num m) (.pair d b)) (.pair paidSeqLoop ρ)

theorem paidSeq_loop (ρ : T) (m : ℕ) {S : Fin m → Type} (Q : ∀ i, Rel (S i))
    (draw : ∀ i, List Bool → Run (S i)) (u : T) (hd : RDraw (RF m) Q draw u)
    (bits : List Bool) (v : T) (hb : RL RB bits v) :
    Realizes (RRun (Arrow (RF m) Q)) (seq m draw bits)
      paidSeqLoop (SeqFrame ρ m u v) := by
  induction m generalizing u bits v with
  | zero =>
    rw [seq]
    exact ⟨_,.no (Eval.left .arg)
      (.mk (.mk (.mk (.mk .lam .literal) (Eval.right (Eval.right .arg))) .literal) .literal),
      _,_,rfl,⟨_,rfl,_,_,rfl,⟨_,rfl,fun i=>Fin.elim0 i⟩,hb⟩,rfl⟩
  | succ m ih =>
    let cap := SeqFrame ρ (m+1) u v
    let S' := fun i : Fin m=>S i.succ
    let Q' := fun i : Fin m=>Q i.succ
    let tailDraw := fun i : Fin m=>draw i.succ
    have head : Realizes (RRun (Q 0)) (draw 0 bits)
        (.app (.app (.fst (.snd .arg)) (.literal (num 0))) (.snd (.snd .arg))) cap := by
      obtain ⟨g,eg,hg⟩ := hd 0 (num 0) rfl
      obtain ⟨z,ez,hz⟩ := hg bits v hb
      exact ⟨z,ez.run (eg.run (Eval.left (Eval.right .arg)) .literal)
        (Eval.right (Eval.right .arg)),hz⟩
    have tail : Realizes (Arrow (RL RB) (fun _=>RRun (Arrow (RF m) Q')))
        (seq m tailDraw) paidTailCode cap := by
      apply Realizes.lam
      intro rest b hr
      let body := T.app (.snd .outer) (.mk (.app predCode (.fst (index 1))) (.mk paidShiftCode .arg))
      let frame := T.pair b (.pair body cap)
      have shift : Realizes (RDraw (RF m) Q') tailDraw paidShiftCode frame := by
        apply Realizes.lam
        rintro i x rfl
        obtain ⟨g,eg,hg⟩ := hd i.succ (num (i.val+1)) rfl
        exact ⟨g,eg.run (Eval.left (Eval.right (lookup_frame 2 _ rfl))) (succ_eval .arg),hg⟩
      obtain ⟨f,ef,hf⟩ := shift
      obtain ⟨z,ez,hz⟩ := ih Q' tailDraw f hf rest b hr
      have dec : Eval (.app predCode (.fst (index 1))) frame (num m) := by
        simpa only [Nat.add_sub_cancel] using pred_eval (n:=m+1) (ρ:=frame)
          (Eval.left (lookup_frame 1 (.pair (num (m+1)) (.pair u v)) rfl))
      exact ⟨z,.app (Eval.right .outer) (.mk dec (.mk ef .arg)) ez,hz⟩
    have h := (((paid_step (Q 0) (Arrow (RF m) Q') (Arrow (RF (m+1)) Q) cap).app head).app tail).app
      (fin_cases m Q cap)
    obtain ⟨z,ez,hz⟩ := h
    rw [seq]
    exact ⟨z,.positive (Eval.left .arg) (Nat.succ_pos m) ez,hz⟩

def paidSeqBody : T := .app (.lam paidSeqLoop) (.mk (index 2) (.mk (index 1) .arg))
def paidSeqCode : T := .lam (.lam (.lam paidSeqBody))

theorem paid_seq {m : ℕ} {S : Fin m → Type} (Q : ∀ i, Rel (S i)) {c ρ : T}
    (h : Realizes RN m c ρ) :
    Realizes (RSeq (RF m) Q) (@seq m S) (.app paidSeqCode c) ρ := by
  obtain ⟨_,he,rfl⟩ := h
  let cap := T.pair (num m) (.pair (.lam (.lam paidSeqBody)) ρ)
  have main : Realizes (RSeq (RF m) Q) (@seq m S) (.lam (.lam paidSeqBody)) cap := by
    apply Realizes.lam
    intro draw u hd
    apply Realizes.lam
    intro bits v hb
    let frame := T.pair v (.pair paidSeqBody (.pair u (.pair (.lam paidSeqBody) cap)))
    obtain ⟨z,ez,hz⟩ := paidSeq_loop frame m Q draw u hd bits v hb
    exact ⟨z,.app .lam (.mk (lookup_frame 2 _ rfl) (.mk (lookup_frame 1 _ rfl) .arg)) ez,hz⟩
  obtain ⟨z,ez,hz⟩ := main
  exact ⟨z,.app .lam he ez,hz⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.paid_seq
