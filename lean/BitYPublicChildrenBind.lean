module

public import BitYPublicChildrenNext
public import BitYPublicDescentRate

@[expose] public section

/-! The paid bind dispatches on the child response before charging
any continuation. Addition cost follows both actual debit widths. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field (OutcomeR)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidReport (children)
open BitYDelayed (smaller delay)
open BitYFlagLaunch (first second)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4600000
variable {a b c d e f g x y z t u ρ η : T} {i j k n m q N K L : ℕ} {bits rest : List Bool}

open BitAuxiliaryPaidDrive (bind)

noncomputable def waiting (g e : T) :=
  T.pair bindCode.right.right.right
    (push (.pair after e) bindCode.right.right (push g bindCode.right e))

theorem short (h : Call x (.bits bits) (.pair (num n) .nil) i) (e : T) :
    Call (waiting x e) (.bits bits) (.pair (num n) .nil) (i+500) := by
  have c := within_eval% bindCode.right.right.right at (T.pair (.bits bits) (waiting x e))
    using [first h]
  exact Call.body (c.mono (by omega))

theorem full (h : Call x (.bits bits) (.pair (num n) (yes y (.bits rest))) i)
    (b : Call (.pair after e) y f j)
    (u : Call f (.bits rest) (.pair (num q) z) k) :
    Call (waiting x e) (.bits bits) (.pair (num (n+q)) z)
      (i+j+k+15*n.size+64*q.size+500) := by
  have c := within_eval% bindCode.right.right.right at (T.pair (.bits bits) (waiting x e))
    using [first h,second b u,BitYPre.add_apply]
  exact Call.body (c.mono (by omega))

def Visit (N : ℕ) (f : T) (q : ℕ) (p : Pay (Outcome N Word)) (cap : ℕ) : Prop :=
  ∀ bits, ∃ g i j z, Call f (num q) g i ∧ Call g (.bits bits) (.pair (num (p bits).1) z) j ∧
    RReply N RWord (p bits).2 z ∧ i+j ≤ cap

theorem join {p : Pay (Outcome N Word)} {r : Pay (Outcome N (List Word))}
    (h : Visit N f q p K)
    (post : ∀ o t, (p bits).2=some (o,t) → ∀ y, OutcomeR N RWord o y →
      Read N (.pair after (dispatch N f ρ η n q x)) y t (next r o t) L) :
    let out := bind p (next r) bits
    Read N (fetch N f ρ η (n+1)) (.pair (num q) x) bits out
      (K+L+15*(n+1).size+79*out.1.size+1000) := by
  let e := dispatch N f ρ η n q x
  obtain ⟨g,i,j,z,make,invoke,hz,le⟩ := h bits
  have start : Within bindStep e (waiting g e) (i+29) :=
    (Within.app (.app .lam (make.run (idx 7 f (env:=e) rfl)
      (idx 2 (num q) (env:=e) rfl)) .lam) .lam .lam).mono (by omega)
  have ready := advance N f ρ η n q x start
  unfold BitAuxiliaryPaidDrive.bind
  dsimp only
  cases eq : (p bits).2 with
  | none =>
    rw [eq] at hz
    change z=.nil at hz
    subst z
    exact ⟨_,_,_,_,ready,short invoke e,rfl,by omega⟩
  | some t =>
    obtain ⟨o,tail⟩ := t
    rw [eq] at hz
    obtain ⟨_,rfl,b,c,rfl,hb,hc⟩ := hz
    obtain rfl := BitYProbeCount.input_eq hc
    obtain ⟨_,_,_,_,w,u,r',bound⟩ := post o tail eq b hb
    have t := full (e:=e) invoke w u
    have a' := Nat.size_le_size (Nat.le_add_right (p bits).1 (next r o tail).1)
    have b' := Nat.size_le_size (Nat.le_add_left (next r o tail).1 (p bits).1)
    exact ⟨_,_,_,_,ready,t,r',by dsimp only; omega⟩

end BitYPublic.Children
#print axioms BitYPublic.Children.join
