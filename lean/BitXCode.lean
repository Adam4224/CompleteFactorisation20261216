module

public import BitXStop

@[expose] public section

/-! Pure computations at X's deterministic segments. Values, environments
and program text consist of binary nodes. No primitive takes a Lean function,
an integer operation or a table lookup as an argument. -/
namespace BitXCode

inductive T where
  | nil
  | pair (left right : T)

namespace T

def left : T → T
  | .nil => .nil
  | .pair x _ => x

def right : T → T
  | .nil => .nil
  | .pair _ y => y

def tag : ℕ → T
  | 0 => .nil
  | n+1 => .pair .nil (tag n)

def literal (v : T) : T := .pair (tag 0) v
def env : T := .pair (tag 1) .nil
def fst (e : T) : T := .pair (tag 2) e
def snd (e : T) : T := .pair (tag 3) e
def mk (a b : T) : T := .pair (tag 4) (.pair a b)
/-- The first branch is taken on nil. -/
def branch (c no yes : T) : T := .pair (tag 5) (.pair c (.pair no yes))
def lam (body : T) : T := .pair (tag 6) body
def app (f a : T) : T := .pair (tag 7) (.pair f a)

def arg : T := .fst .env
def self : T := .snd .env
def outer : T := .snd self

def bit (b : Bool) : T := if b then .pair .nil .nil else .nil
def bits (bs : List Bool) : T := bs.foldr (fun b t => .pair (bit b) t) .nil
end T

/-- The closure itself is available as the right child of the new
environment. This permits ordinary recursion, charged at each application. -/
inductive Eval : T → T → T → Prop where
  | literal {ρ v} : Eval (.literal v) ρ v
  | env {ρ} : Eval .env ρ ρ
  | fst {ρ e v} : Eval e ρ v → Eval (.fst e) ρ v.left
  | snd {ρ e v} : Eval e ρ v → Eval (.snd e) ρ v.right
  | mk {ρ a b x y} : Eval a ρ x → Eval b ρ y → Eval (.mk a b) ρ (.pair x y)
  | no {ρ c n y v} : Eval c ρ .nil → Eval n ρ v → Eval (.branch c n y) ρ v
  | yes {ρ c n y a b v} : Eval c ρ (.pair a b) → Eval y ρ v → Eval (.branch c n y) ρ v
  | lam {ρ body} : Eval (.lam body) ρ (.pair body ρ)
  | app {ρ f a body capture x v} :
      Eval f ρ (.pair body capture) → Eval a ρ x →
      Eval body (.pair x (.pair body capture)) v → Eval (.app f a) ρ v

theorem Eval.arg {x f : T} : Eval .arg (.pair x f) x :=
  .fst (v := .pair x f) .env

theorem Eval.self {x f : T} : Eval .self (.pair x f) f :=
  .snd (v := .pair x f) .env

theorem Eval.outer {x body ρ : T} : Eval .outer (.pair x (.pair body ρ)) ρ :=
  .snd (v := .pair body ρ) .self

end BitXCode
