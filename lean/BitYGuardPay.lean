module

public import BitYLastShared
public import BitYGuardCost
public import BitYPrivateCaptureData

@[expose] public section

/-! Discharge conversion and the shared guard for every returned class.
The remaining slot receipt is required only for coprime leading terms. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Private
open BitYResume (Request capture)
open BitPrivateInitializedSlot (raw)
open BitYPublic.Plan (rawCost raw_run)
open BitYBackend (Rate)
open BitYSetup (metadata)
variable {k N i j l : ℕ} (q : Request k N) {x y z : T}




open BitYGuarded (discFee)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)
open BitYPrivate (pairCodeTree)
variable {u w : T}

def Represents (t : Reduced N) (u : T) := u.left=num t.a ∧ u.right.left=integer t.r

noncomputable def place (x y u w : T) (t : Reduced N) :=
  push (pairCodeTree (PairCode.ofAccepted t)) guardBody (firstEnv q x y u w)

theorem project {t : Reduced N} (hx : Represents t u) (x y w : T) :
    Within convert (firstEnv q x y u w) (pairCodeTree (PairCode.ofAccepted t)) (discFee N+50) := by
  let e := firstEnv q x y u w
  have n := idx 8 (num N) (env:=e) rfl
  have c := BitYGuarded.convert n (idx 0 u (env:=e) rfl)
  unfold BitYGuarded.pairOf at c
  rw [hx.1,hx.2] at c
  exact c.mono (by omega)

theorem tested (x y u w : T) (t : Reduced N) :
    Within test (place q x y u w t) (BitYGuarded.result t.a N) (BitYGuarded.checkCost t.a N+30) := by
  let e := place q x y u w t
  have n := idx 9 (num N) (env:=e) rfl
  have d : Within ((index 0).fst.lam.app (index 0)) e (num t.a) 7 :=
    Within.app .lam .arg Within.arg.left
  exact (BitYGuarded.guard_apply n d).mono (by omega)

def Slots (x y u w : T) (t : Reduced N) (B : ℕ) :=
  t.a.gcd N=1 → ∃ v, Within slots (push .nil slots (place q x y u w t)) v B

theorem pay_guard {t : Reduced N} {B : ℕ} (h : Represents t u) (run : Slots q x y u w t B) :
    Shared (firstEnv q x y u w) (B+BitYGuarded.allCost N) := by
  refine ⟨_,_,_,_,project q h x y w,tested q x y u w t,?_⟩
  have price := BitYGuarded.uniform t
  by_cases e : t.a.gcd N=1
  · obtain ⟨v,c⟩ := run e
    exact Or.inr ⟨by simp [BitYGuarded.result,e],v,_,c,by omega⟩
  · exact Or.inl ⟨num (t.a.gcd N),by simp [BitYGuarded.result,e],by omega⟩

end Private
end
end BitYLast
#print axioms BitYLast.Private.pay_guard
