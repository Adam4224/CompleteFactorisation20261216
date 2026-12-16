module

public import BitXFinCases
public import NativeProbeOrderedAssembly

@[expose] public section

/-! Pure optional assembly. The empty family is inhabited, while any
failed component stops immediately and the original order is retained. -/
namespace BitXCode
open NativeProbeOrderedAssembly
set_option autoImplicit false
set_option maxRecDepth 12000
universe u

def orderedCombine : T :=
  .branch .arg (.literal .nil) (.mk (.app (.app finCaseCode (.fst (index 1))) (.fst .arg)) (.literal .nil))

def orderedShift : T := .lam (.app (.snd (index 2)) (.app succCode .arg))

def orderedContinue : T :=
  let tail := T.app (.snd .outer) (.mk (.app predCode (.fst (index 1))) orderedShift)
  .branch .arg (.literal .nil) (.app (.lam orderedCombine) tail)

def orderedLoop : T :=
  .branch (.fst .arg) (.mk (.lam .arg) (.literal .nil))
    (.app (.lam orderedContinue) (.app (.snd .arg) (.literal (num 0))))

abbrev OrderedFrame (ρ : T) (m : ℕ) (u : T) :=
  T.pair (.pair (num m) u) (.pair orderedLoop ρ)

abbrev ROrdered {m : ℕ} {S : Fin m → Type u} (Q : ∀ i, Rel (S i)) :=
  Arrow (RF m) (fun i=>RO (Q i))

theorem ordered_loop (ρ : T) (m : ℕ) {S : Fin m → Type u} (Q : ∀ i, Rel (S i))
    (draw : ∀ i, Option (S i)) (d : T) (hd : ROrdered Q draw d) :
    Realizes (RO (Arrow (RF m) Q)) (seq m draw) orderedLoop (OrderedFrame ρ m d) := by
  induction m generalizing d with
  | zero =>
    rw [seq]
    exact ⟨_,.no (Eval.left .arg) (.mk .lam .literal),_,rfl,fun i=>Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨x,ex,hx⟩ := hd 0 (num 0) rfl
    rw [seq]
    cases h : draw 0 with
    | none =>
      rw [h] at hx
      change x=.nil at hx
      subst x
      exact ⟨_,.positive (Eval.left .arg) (Nat.succ_pos m)
        (.app .lam (ex.run (Eval.right .arg) .literal) (.no .arg .literal)),rfl⟩
    | some a =>
      rw [h] at hx
      obtain ⟨y,rfl,hy⟩ := hx
      let cap := T.pair (.pair y .nil) (.pair orderedContinue (OrderedFrame ρ (m+1) d))
      let draw' := fun i : Fin m=>draw i.succ
      let Q' := fun i : Fin m=>Q i.succ
      have shift : Realizes (ROrdered Q') draw' orderedShift cap := by
        apply Realizes.lam
        rintro i x rfl
        obtain ⟨g,eg,hg⟩ := hd i.succ (num (i.val+1)) rfl
        exact ⟨g,eg.run (Eval.right (lookup_frame 2 _ rfl)) (succ_eval .arg),hg⟩
      obtain ⟨v,ev,hv⟩ := shift
      obtain ⟨z,ez,hz⟩ := ih Q' draw' v hv
      have dec : Eval (.app predCode (.fst (index 1))) cap (num m) := by
        simpa only [Nat.add_sub_cancel] using pred_eval (n:=m+1) (ρ:=cap)
          (Eval.left (lookup_frame 1 (.pair (num (m+1)) d) rfl))
      have tail : Eval (.app (.snd .outer) (.mk (.app predCode (.fst (index 1))) orderedShift))
          cap z := .app (Eval.right .outer) (.mk dec ev) ez
      cases ht : seq m (fun i=>draw i.succ) with
      | none =>
        rw [show seq m draw'=none from ht] at hz
        change z=.nil at hz
        subst z
        exact ⟨_,.positive (Eval.left .arg) (Nat.succ_pos m)
          (.app .lam (ex.run (Eval.right .arg) .literal)
            (.yes .arg (.app .lam tail (.no .arg .literal)))),rfl⟩
      | some t =>
        rw [show seq m draw'=some t from ht] at hz
        obtain ⟨w,rfl,hw⟩ := hz
        let frame := T.pair (.pair w .nil) (.pair orderedCombine cap)
        have left : Realizes (Q 0) a (.fst (index 1)) frame :=
          ⟨_,Eval.left (lookup_frame 1 _ rfl),hy⟩
        have right : Realizes (Arrow (RF m) Q') t (.fst .arg) frame := ⟨_,Eval.left .arg,hw⟩
        obtain ⟨f,ef,hf⟩ := ((fin_cases m Q frame).app left).app right
        exact ⟨_,.positive (Eval.left .arg) (Nat.succ_pos m)
          (.app .lam (ex.run (Eval.right .arg) .literal)
            (.yes .arg (.app .lam tail (.yes .arg (.mk ef .literal))))),_,rfl,hf⟩

def orderedBody : T := .app (.lam orderedLoop) (.mk (.fst .outer) .arg)
def orderedCode : T := .lam (.lam orderedBody)

theorem ordered_seq {m : ℕ} {S : Fin m → Type u} (Q : ∀ i, Rel (S i)) {c ρ : T}
    (h : Realizes RN m c ρ) :
    Realizes (Arrow (ROrdered Q) (fun _=>RO (Arrow (RF m) Q)))
      (@seq m S) (.app orderedCode c) ρ := by
  obtain ⟨_,he,rfl⟩ := h
  let cap := T.pair (num m) (.pair (.lam orderedBody) ρ)
  have main : Realizes (Arrow (ROrdered Q) (fun _=>RO (Arrow (RF m) Q)))
      (@seq m S) (.lam orderedBody) cap := by
    apply Realizes.lam
    intro draw d hd
    obtain ⟨z,ez,hz⟩ := ordered_loop (.pair d (.pair orderedBody cap)) m Q draw d hd
    exact ⟨z,.app .lam (.mk (Eval.left .outer) .arg) ez,hz⟩
  obtain ⟨z,ez,hz⟩ := main
  exact ⟨z,.app .lam he ez,hz⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.ordered_seq
