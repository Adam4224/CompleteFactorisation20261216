module

public import BitYLastCapture
public import BitYLastOutput

@[expose] public section

/-! Separate the actual capture price from the price of processing
its successful answer. Only the reached suffix needs to be charged. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYResume (Request capture)
open ReachedPublicCursor (Private)
open BitYBackend (Rate Cost)

variable {k N A B : ℕ} (q : Request k N)

def Visited (q : Request k N) (shared : ℕ) (v : T) (out : Private N) (bits : List Bool) :=
  response q = (some (shared,out),bits) ∧ RPrivate N out v ∧
    Eval capture q.entry (.pair (.pair (.pair (num shared) v) .nil) (.bits bits))

def After (B : ℕ) :=
  ∀ shared v out bits, Visited q shared v out bits →
    Output (whole direct slots pilot result) (base q (num shared) v) (.bits bits) B

def PrivateTime (A : ℕ) := ∃ z, Within capture q.entry z A

theorem combine (h : PrivateTime q A) (g : After q B) : q.Paid (A+B+2000) := by
  obtain ⟨z,t⟩ := h
  obtain ⟨y,e,r⟩ := actual q
  rw [BitYProbeCount.evaluation_unique e t.value] at r
  generalize eq : response q = ret at r
  obtain ⟨opt,bits⟩ := ret
  obtain ⟨a,w,rfl,u,b⟩ := r
  have ew : w = .bits bits := BitYProbeCount.input_eq b
  subst w
  cases opt with
  | none =>
    change a = .nil at u
    subst a
    exact ⟨_,(BitYResume.empty t).mono (by omega)⟩
  | some p =>
    obtain ⟨sh,out⟩ := p
    obtain ⟨_,rfl,s,v,rfl,rfl,hv⟩ := u
    rcases g sh v out bits ⟨eq,hv,t.value⟩ with c | ⟨l,r,c⟩
    · obtain ⟨_,_,_,d,f,le⟩ := setup q c
      exact ⟨_,(BitYResume.short t d f).mono (by omega)⟩
    · obtain ⟨_,_,_,d,f,le⟩ := setup q c
      exact ⟨_,(BitYResume.answer t d f).mono (by omega)⟩

end
end BitYLast
#print axioms BitYLast.combine
