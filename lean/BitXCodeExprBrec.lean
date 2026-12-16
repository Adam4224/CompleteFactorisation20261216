module

public import BitXCodeExpr

@[expose] public section

/-! Direct course-of-values evaluation for public key expressions. The
handler sees the current expression and both complete child histories.
The history is bound once, so the recursive calls are never duplicated. -/
namespace BitXCode
open BitMountKeyCode
set_option autoImplicit false
universe u

def exprBrecBody : T :=
  let l := T.fst (.snd .arg)
  let r := T.snd (.snd .arg)
  let children := T.branch (.fst .arg) (.literal .nil)
    (.mk (.app .self l) (.app .self r))
  .app (.lam (.mk (.app (.app (index 2) (index 1)) .arg) .arg)) children

def exprBrecGoCode : T := .lam (.lam (.app (.lam exprBrecBody) (.fst .outer)))
def exprBrecCode : T := .lam (.lam (.fst (.app (.lam exprBrecBody) (.fst .outer))))

abbrev REHandler {M : Expr → Sort u} (Q : ∀ e, Rel (M e)) :=
  Arrow RE (fun e=>Arrow (REBelow Q e) (fun _=>Q e))

theorem exprBrec_loop {M : Expr → Sort u} (Q : ∀ e, Rel (M e)) (ρ : T) (e : Expr)
    (f : ∀ e, @Expr.below M e → M e) (v : T) (hf : REHandler Q f v) :
    Realizes (RPP (Q e) (REBelow Q e)) (@Expr.brecOn.go M e f)
      exprBrecBody (.pair (exprTree e) (.pair exprBrecBody (.pair v ρ))) := by
  induction e with
  | word n =>
    obtain ⟨_,ha,va⟩ := hf (.word n) (exprTree (.word n)) rfl
    obtain ⟨_,hb,vb⟩ := va PUnit.unit .nil rfl
    exact ⟨_,.app .lam (.no (Eval.left .arg) .literal)
      (.mk (hb.run (ha.run (lookup_frame 2 v rfl) (lookup_frame 1 _ rfl)) .arg) .arg),
      _,_,rfl,vb,rfl⟩
  | pair a b il ir =>
    obtain ⟨l,el,hl⟩ := il
    obtain ⟨r,er,hr⟩ := ir
    obtain ⟨_,ha,va⟩ := hf (.pair a b) (exprTree (.pair a b)) rfl
    obtain ⟨_,hb,vb⟩ := va ⟨@Expr.brecOn.go M a f,@Expr.brecOn.go M b f⟩
      (.pair l r) ⟨_,_,rfl,hl,hr⟩
    exact ⟨_,.app .lam (.yes (Eval.left .arg)
      (.mk (.app .self (Eval.left (Eval.right .arg)) el)
           (.app .self (Eval.right (Eval.right .arg)) er)))
      (.mk (hb.run (ha.run (lookup_frame 2 v rfl) (lookup_frame 1 _ rfl)) .arg) .arg),
      _,_,rfl,vb,_,_,rfl,hl,hr⟩

theorem expr_brec_go {M : Expr → Sort u} (Q : ∀ e, Rel (M e)) (ρ : T) :
    Realizes (Arrow RE (fun e=>Arrow (REHandler Q) (fun _=>RPP (Q e) (REBelow Q e))))
      (@Expr.brecOn.go M) exprBrecGoCode ρ := by
  apply Realizes.lam
  rintro e x rfl
  apply Realizes.lam
  intro f v hf
  obtain ⟨w,h,hw⟩ := exprBrec_loop Q
    (.pair (.app (.lam exprBrecBody) (.fst .outer)) (.pair (exprTree e) (.pair
      (.lam (.app (.lam exprBrecBody) (.fst .outer))) ρ))) e f v hf
  exact ⟨w,.app .lam (Eval.left .outer) h,hw⟩

theorem expr_brec {M : Expr → Sort u} (Q : ∀ e, Rel (M e)) (ρ : T) :
    Realizes (Arrow RE (fun e=>Arrow (REHandler Q) (fun _=>Q e)))
      (@Expr.brecOn M) exprBrecCode ρ := by
  apply Realizes.lam
  rintro e x rfl
  apply Realizes.lam
  intro f v hf
  let body := T.fst (.app (.lam exprBrecBody) (.fst .outer))
  obtain ⟨_,h,a,b,rfl,ha,_⟩ := exprBrec_loop Q
    (.pair body (.pair (exprTree e) (.pair (.lam body) ρ))) e f v hf
  exact ⟨a,Eval.left (.app .lam (Eval.left .outer) h),ha⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.expr_brec
