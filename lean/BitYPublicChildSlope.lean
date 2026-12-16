module

public import BitYPublicChildrenBind

@[expose] public section

/-! The algebraic child prime selects the residue multiplication
branch. Cast the two coordinates and invert the second coordinate. -/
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

open Transaction (Request RReport childCode)
open FifthPrintedGateWiring (Report)
open Floor.Rank (encode)
open BitPrivateChildrenInput (childList)
open BitYPre (residueBasicCost residueInvCost residue_cast_counted mod_inv_counted)
open FifthSourceIncidence (pointSlope)

noncomputable def slopeCode := YPrograms.code.FifthSourceIncidence.pointSlope
noncomputable def partialCall := T.app (.app (index 3) (index 0))
  (.app (.app slopeCode (index 0)) (index 2))

noncomputable def scope (p : Request) (v : ℕ × ℕ) (y e : T) :=
  T.pair y (p.lazyChild v e)

theorem slope {v : ℕ × ℕ} (pos : 0<q)
    (hq : Within a ρ (num q) i) (hv : Within b ρ (encode v) j) :
    Within (.app (.app slopeCode a) b) ρ (residue q (pointSlope q v))
      (i+j+slopeFee v q-35) := by
  let u := push (encode v) slopeCode.right.right (push (num q) slopeCode.right ρ)
  have h := idx 1 (num q) (env:=u) rfl
  have z := idx 0 (encode v) (env:=u) rfl
  have x : Within (.app (.lam (.fst .arg)) (index 0)) u (num v.1) 7 :=
    Within.app .lam z Within.arg.left
  have y : Within (.app (.lam (.snd .arg)) (index 0)) u (num v.2) 7 :=
    Within.app .lam z Within.arg.right
  have c := BitYFlagLaunch.selected pos h (residue_cast_counted pos h x)
    (mod_inv_counted pos h (residue_cast_counted pos h y))
  exact (Within.app (.app .lam hq .lam) hv c).mono (by unfold slopeFee; omega)

theorem visit (p : Request) (v : ℕ × ℕ) (e : T) {s : Report} {y : T}
    (good : BitYSparse.GoodReport (3*p.N.size+1) s)
    (child : Mounted.ChildCalls True p.child p.g K) (prep : Ready p v s y L)
    (q : ℕ) (hq : q ∈ childList p.y p.bad s.factors) :
    Visit p.N (.pair partialCall (scope p v y e)) q
      (p.child q (pointSlope q v)) (K+L) := by
  rw [BitPrivateChildrenInput.child_list] at hq
  obtain ⟨pos,_,a,ha⟩ := MainInternalChildLoop.orderedEntry hq
  have hq' : q.size ≤ 3*p.N.size+1 :=
    (BitYSparse.FactorRoom.label good ha).1
  have cap := prep.1 q hq'
  let u := push (num q) partialCall (scope p v y e)
  have w := idx 0 (num q) (env:=u) rfl
  have h := slope (v:=v) (Nat.zero_lt_of_lt pos) w (idx 2 _ rfl)
  obtain ⟨f,i,make,get⟩ := child q
  obtain ⟨g,j,hg,run⟩ := get (pointSlope q v)
  have start := hg.run (make.run (idx 3 p.g (env:=u) rfl) w) h
  intro bits
  obtain ⟨_,k,hk,⟨_,z,rfl,rfl,r⟩,le⟩ := run bits
  have cp := (le trivial).1
  exact ⟨_,_,_,_,Call.body start,hk,r,by unfold slopeFee at *; omega⟩

end BitYPublic.Children
#print axioms BitYPublic.Children.visit
