module

public import BitXBelow
public import BitMountKeyCode

@[expose] public section

/-! A tagged expression tree for the public dictionary keys. Recursion
visits each child once. The course-of-values variant retains the previous
results as a tree of pairs. -/
namespace BitXCode
open BitMountKeyCode
set_option autoImplicit false
universe u

def exprTree : Expr → T
  | .word n => .pair (.bit false) (num n)
  | .pair l r => .pair (.bit true) (.pair (exprTree l) (exprTree r))

def RE : Rel Expr := fun e t=>t=exprTree e

def REBelow {M : Expr → Sort u} (Q : ∀ e, Rel (M e)) :
    (e : Expr) → Rel (@Expr.below M e)
  | .word _ => Erased _
  | .pair l r => RPP (RPP (Q l) (REBelow Q l)) (RPP (Q r) (REBelow Q r))

def exprWordCode : T := .lam (.mk (.literal (.bit false)) .arg)
def exprPairCode : T := .lam (.lam (.mk (.literal (.bit true)) (.mk (.fst .outer) .arg)))

theorem expr_word (ρ : T) : Realizes (Arrow RN (fun _=>RE)) Expr.word exprWordCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  exact ⟨_,.mk .literal .arg,rfl⟩

theorem expr_pair (ρ : T) :
    Realizes (Arrow RE (fun _=>Arrow RE (fun _=>RE))) Expr.pair exprPairCode ρ := by
  apply Realizes.lam
  rintro a x rfl
  apply Realizes.lam
  rintro b y rfl
  exact ⟨_,.mk .literal (.mk (Eval.left .outer) .arg),rfl⟩

def exprCasesCode : T :=
  let e := index 2
  .lam (.lam (.lam (.branch (.fst e) (.app (index 1) (.snd e))
    (.app (.app .arg (.fst (.snd e))) (.snd (.snd e))))))

theorem expr_cases {M : Expr → Sort u} (Q : ∀ e, Rel (M e)) (ρ : T) :
    Realizes (Arrow RE (fun e=>Arrow (Arrow RN (fun n=>Q (.word n))) (fun _=>
      Arrow (Arrow RE (fun a=>Arrow RE (fun b=>Q (.pair a b)))) (fun _=>Q e))))
      (@Expr.casesOn M) exprCasesCode ρ := by
  apply Realizes.lam
  rintro e x rfl
  apply Realizes.lam
  intro word w hw
  apply Realizes.lam
  intro pair p hp
  cases e with
  | word n =>
    obtain ⟨_,h,v⟩ := hw n (num n) rfl
    exact ⟨_,.no (Eval.left (lookup_frame 2 _ rfl))
      (h.run (lookup_frame 1 w rfl) (Eval.right (lookup_frame 2 _ rfl))),v⟩
  | pair a b =>
    obtain ⟨_,ha,va⟩ := hp a (exprTree a) rfl
    obtain ⟨_,hb,vb⟩ := va b (exprTree b) rfl
    exact ⟨_,.yes (Eval.left (lookup_frame 2 _ rfl))
      (hb.run (ha.run .arg (Eval.left (Eval.right (lookup_frame 2 _ rfl))))
        (Eval.right (Eval.right (lookup_frame 2 _ rfl)))),vb⟩

def exprRecBody : T :=
  let l := T.fst (.snd .arg)
  let r := T.snd (.snd .arg)
  .branch (.fst .arg) (.app (index 2) (.snd .arg))
    (.app (.app (.app (.app (index 1) l) r) (.app .self l)) (.app .self r))

def exprRecCode : T := .lam (.lam (.lam exprRecBody))

theorem expr_rec {M : Expr → Sort u} (Q : ∀ e, Rel (M e)) (ρ : T) :
    Realizes (Arrow (Arrow RN (fun n=>Q (.word n))) (fun _=>
      Arrow (Arrow RE (fun a=>Arrow RE (fun b=>
        Arrow (Q a) (fun _=>Arrow (Q b) (fun _=>Q (.pair a b))))))
        (fun _=>Arrow RE Q))) (@Expr.rec M) exprRecCode ρ := by
  apply Realizes.lam
  intro word w hw
  apply Realizes.lam
  intro pair p hp
  apply Realizes.lam
  rintro e x rfl
  induction e with
  | word n =>
    obtain ⟨_,h,v⟩ := hw n (num n) rfl
    exact ⟨_,.no (Eval.left .arg) (h.run (lookup_frame 2 w rfl) (Eval.right .arg)),v⟩
  | pair a b il ir =>
    obtain ⟨l,el,hl⟩ := il
    obtain ⟨r,er,hr⟩ := ir
    obtain ⟨_,ha,va⟩ := hp a (exprTree a) rfl
    obtain ⟨_,hb,vb⟩ := va b (exprTree b) rfl
    obtain ⟨_,hl',vl⟩ := vb _ l hl
    obtain ⟨_,hr',vr⟩ := vl _ r hr
    exact ⟨_,.yes (Eval.left .arg) (hr'.run (hl'.run
      (hb.run (ha.run (lookup_frame 1 p rfl) (Eval.left (Eval.right .arg)))
        (Eval.right (Eval.right .arg))) (.app .self (Eval.left (Eval.right .arg)) el))
        (.app .self (Eval.right (Eval.right .arg)) er)),vr⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.expr_rec
