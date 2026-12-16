module

public import BitYRetainTransform

@[expose] public section

/-! A single program and exponent for arbitrary formal pair codes.
Weight contains the largest matrix reached by the reduction. It is
bounded in terms of the modulus separately for actual reduced classes. -/
namespace BitYGauss
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {S U : Type} {e : S → T} {w : S → ℕ}

open PrivateCanonicalProduct (PairCode)

structure Request where
  d : ℤ
  I : PairCode
  J : PairCode

def input (q : Request) := T.pair (integer q.d) (.pair (repr q.I) (repr q.J))
def output (q : Request) := result (PairCode.reduce q.d q.I q.J)

def weight (q : Request) : ℕ :=
  q.d.natAbs.size + q.I.a.size + q.I.r.natAbs.size + q.J.a.size + q.J.r.natAbs.size +
    peak (shape q.d q.I q.J)

theorem fast : Fast input weight output := by
  have p : Fast input weight (fun q => .pair (integer q.d)
      (.pair (.pair (num q.I.a) (.pair (integer q.I.r) .nil))
        (.pair (num q.J.a) (.pair (integer q.J.r) .nil)))) := .input
  refine reduction (I:=Request.I) (J:=Request.J) (d:=Request.d)
    ⟨?_,p.left⟩ ⟨?_,p.right.left.left⟩ ⟨?_,p.right.left.right.left⟩
    ⟨?_,p.right.right.left⟩ ⟨?_,p.right.right.right.left⟩ ?_
  all_goals exact Small.scale.mono (fun q => by unfold weight; omega)

theorem uniform : ∃ p : T, ∃ n : ℕ, ∀ q c,
    Within p (.pair (input q) c) (output q) ((weight q+2)^n) := by
  obtain ⟨p,_,⟨n,b⟩,u⟩ := fast
  exact ⟨p,n,fun q c => (u q c).mono (b q)⟩

noncomputable def core := Classical.choose uniform
noncomputable def exponent := Classical.choose (Classical.choose_spec uniform)

theorem core_run (q : Request) (c : T) :
    Within core (.pair (input q) c) (output q) ((weight q+2)^exponent) :=
  Classical.choose_spec (Classical.choose_spec uniform) q c

end BitYGauss
#print axioms BitYGauss.core_run
