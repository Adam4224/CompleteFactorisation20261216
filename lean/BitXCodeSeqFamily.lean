module

public import BitXCodeSeq

@[expose] public section

/-! The main draw precedes all auxiliary draws. The step rule also
handles the case where the first draw stops the entire family. -/
namespace BitXCode
open BitProbePaidLoops
set_option autoImplicit false
set_option maxRecDepth 15000

def paidAttachCode : T :=
  .lam (.lam (.lam (.branch .arg (index 2) (.app (index 1) (.fst .arg)))))

theorem paid_attach {m : ℕ} {S : Option (Fin m) → Type} (Q : ∀ i, Rel (S i)) (ρ : T) :
    Realizes (Arrow (Q none) (fun _=>Arrow (Arrow (RF m) (fun i=>Q (some i)))
      (fun _=>Arrow (RO (RF m)) Q)))
      (fun head t i => match i with | none => head | some j => t j) paidAttachCode ρ := by
  apply Realizes.lam
  intro head x hx
  apply Realizes.lam
  intro t y hy
  apply Realizes.lam
  intro i z hz
  cases i with
  | none =>
    change z = .nil at hz
    subst z
    exact ⟨_,.no .arg (lookup_frame 2 x rfl),hx⟩
  | some i =>
    obtain ⟨_,rfl,hi⟩ := hz
    obtain ⟨v,ev,hv⟩ := hy i _ hi
    exact ⟨v,.yes .arg (ev.run (lookup_frame 1 y rfl) (Eval.left .arg)),hv⟩

def familyShiftCode : T := .lam (.app (index 2) (.mk .arg (.literal .nil)))

def paidFamilyBody : T :=
  let head := T.app (.app (index 1) (.literal .nil)) .arg
  let tail := T.app (.app paidSeqCode (index 2)) familyShiftCode
  .app (.app (.app paidStepCode head) tail) paidAttachCode

def paidFamilyCode : T := .lam (.lam (.lam paidFamilyBody))

theorem paid_family {m : ℕ} {S : Option (Fin m) → Type} (Q : ∀ i, Rel (S i)) {c ρ : T}
    (h : Realizes RN m c ρ) :
    Realizes (RSeq (RO (RF m)) Q) (@family m S) (.app paidFamilyCode c) ρ := by
  obtain ⟨_,he,rfl⟩ := h
  let cap := T.pair (num m) (.pair (.lam (.lam paidFamilyBody)) ρ)
  have main : Realizes (RSeq (RO (RF m)) Q) (@family m S)
      (.lam (.lam paidFamilyBody)) cap := by
    apply Realizes.lam
    intro draw u hd
    apply Realizes.lam
    intro bits v hb
    let frame := T.pair v (.pair paidFamilyBody (.pair u (.pair (.lam paidFamilyBody) cap)))
    have head : Realizes (RRun (Q none)) (draw none bits)
        (.app (.app (index 1) (.literal .nil)) .arg) frame := by
      obtain ⟨g,eg,hg⟩ := hd none .nil rfl
      obtain ⟨z,ez,hz⟩ := hg bits v hb
      exact ⟨z,ez.run (eg.run (lookup_frame 1 u rfl) .literal) .arg,hz⟩
    have shift : Realizes (RDraw (RF m) (fun i=>Q (some i)))
        (fun i=>draw (some i)) familyShiftCode frame := by
      apply Realizes.lam
      intro i x hi
      obtain ⟨g,eg,hg⟩ := hd (some i) (.pair x .nil) ⟨_,rfl,hi⟩
      exact ⟨g,eg.run (lookup_frame 2 u rfl) (.mk .arg .literal),hg⟩
    have tail := (paid_seq (fun i : Fin m=>Q (some i))
      (show Realizes RN m (index 2) frame from ⟨_,lookup_frame 2 (num m) rfl,rfl⟩)).app shift
    exact (((paid_step (Q none) (Arrow (RF m) (fun i=>Q (some i))) (Arrow (RO (RF m)) Q)
      frame).app head).app tail).app (paid_attach Q frame)
  obtain ⟨z,ez,hz⟩ := main
  exact ⟨z,.app .lam he ez,hz⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.paid_family
