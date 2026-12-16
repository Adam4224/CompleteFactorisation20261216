module

public import BitYPrivateAffine

@[expose] public section

/-! The elliptic lane uses the same counted binary recursion as the
genus scalar loop, with the guarded affine operation installed. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStages (multiply)

set_option maxRecDepth 12000

noncomputable def affineNext : T :=
  let share := T.snd (.snd .outer)
  .app (.literal (.pair affineBody .nil))
    (.mk (.fst share) (.mk (.snd share) (.mk (.fst .outer) .arg)))

noncomputable def affineCurried {n : ℕ} (A : ZMod n) : T :=
  .pair (.lam affineNext) (.pair (num n) (residue n A))

theorem affine_bounded {n : ℕ} (big : 1<n) (A : ZMod n) :
    BoundedAdd affineTree (add A) (affineCurried A) (fun _ => True) (affinePrice n+30) := by
  intro p q _ _
  let ctx := T.pair (affineTree p) (affineCurried A)
  let fn := T.pair affineNext ctx
  let env := T.pair (affineTree q) fn
  have nRep : Within (.fst (.snd (.snd .outer))) env (num n) 6 := Within.outer.right.right.left
  have aRep : Within (.snd (.snd (.snd .outer))) env (residue n A) 6 := Within.outer.right.right.right
  have pRep : Within (.fst .outer) env (affineTree p) 4 := Within.outer.left
  have qRep : Within .arg env (affineTree q) 2 := Within.arg
  have work := (affine_add_call ⟨n,big,A,p,q⟩).run Within.literal
    (Within.mk nRep (Within.mk aRep (Within.mk pRep qRep)))
  refine ⟨fn,1,1+(6+(6+(4+2+1)+1)+1)+affinePrice n+1,?_,?_,by omega⟩
  · exact ⟨.lam affineNext,_,rfl,Within.lam⟩
  · exact ⟨affineNext,ctx,rfl,work⟩

theorem scalar_multiply_eq {n : ℕ} (A : ZMod n) (p : RawPoint (ZMod n)) (k : ℕ) :
    scalarResult (add A) .infinity p k = multiply A p k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [scalarResult,multiply]
    by_cases zero : k=0
    · simp only [ite_eq_left zero]
    · simp only [ite_eq_right zero,ih _ (Nat.binaryRec_decreasing zero)]

noncomputable def multiplyBody : T :=
  let s := T.snd .arg
  let n := T.fst s
  let A := T.fst (.snd s)
  let p := T.snd (.snd s)
  let add := T.mk (.literal (.lam affineNext)) (.mk n A)
  let unit := T.literal (resultTree (id : T → T) (.ok .nil))
  .app (.mk (.literal scalarLoop) (.mk add (.mk p unit))) (.fst .arg)

def multiplyInput {n : ℕ} (A : ZMod n) (p : RawPoint (ZMod n)) (k : ℕ) : T :=
  .pair (num k) (.pair (num n) (.pair (residue n A) (affineTree p)))

noncomputable def multiplyPrice (n k : ℕ) : ℕ := scalarLoopCost k (affinePrice n+30)+40

theorem multiply_call {n : ℕ} (big : 1<n) (A : ZMod n) (p : RawPoint (ZMod n)) (k : ℕ) :
    Call (.pair multiplyBody .nil) (multiplyInput A p k)
      (resultTree affineTree (multiply A p k)) (multiplyPrice n k) := by
  let env := T.pair (multiplyInput A p k) (.pair multiplyBody .nil)
  have nRep : Within (.fst (.snd .arg)) env (num n) 4 := Within.arg.right.left
  have aRep : Within (.fst (.snd (.snd .arg))) env (residue n A) 5 := Within.arg.right.right.left
  have pRep : Within (.snd (.snd (.snd .arg))) env (affineTree p) 5 := Within.arg.right.right.right
  have exp : Within (.fst .arg) env (num k) 3 := Within.arg.left
  let zero := resultTree (@affineTree n) (.ok .infinity)
  have add := Within.mk (Within.literal (y := .lam affineNext)) (Within.mk nRep aRep)
  have routine := Within.mk (Within.literal (y := scalarLoop))
    (Within.mk add (Within.mk pRep (Within.literal (y := zero))))
  have loop := scalar_loop (unit := (.infinity : RawPoint (ZMod n))) (base := p) trivial trivial
    (fun _ _ _ _ _ _ => trivial) (affine_bounded big A) k
  rw [scalar_multiply_eq] at loop
  refine ⟨multiplyBody,.nil,rfl,(Within.app routine exp loop).mono ?_⟩
  unfold multiplyPrice
  omega

end BitYPrivate
