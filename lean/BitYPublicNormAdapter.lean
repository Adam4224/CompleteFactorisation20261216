module

public import BitYPublicNorm
public import BitYPublicDraws

@[expose] public section

noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible BitYMetadata
open BitYProbeCount (lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
namespace Norm
open BitPrivateInternalInput (norm)

def core := Classical.choose fast
def exponent := Classical.choose (Classical.choose_spec (Classical.choose_spec fast)).1
def body := T.app (.lam core) (.mk (index 2) (.mk (index 1) .arg))
def code := lambdas 3 body
def cost (d W K x y : ℕ) := (d+W+K+x.size+y.size+2)^exponent+23
abbrev Rule := Arrow RN fun {d} => Arrow (Fields.RField d) fun _ => Arrow RPair fun _ => RN

variable {d W K x y : ℕ} {F : FieldIncidences.Form d} {t ρ : T}

theorem body_run (s : Input) (ρ : T) :
    Within body (BitYProbeCount.frame (.pair (num s.x) (num s.y)) body
      (BitYProbeCount.frame s.t (.lam body)
        (BitYProbeCount.frame (num s.d) (lambdas 2 body) ρ)))
      (num (norm s.f (s.x,s.y))) ((bound s+2)^exponent+16) := by
  have h := Classical.choose_spec (Classical.choose_spec fast)
  have e : ∀ c, Within core (.pair (arg s) c) (num (norm s.f (s.x,s.y))) ((bound s+2)^exponent) :=
    fun c => (h.2 s c).mono (Classical.choose_spec h.1 s)
  exact (Within.app .lam ((indexed 2 rfl).mk ((indexed 1 rfl).mk Within.arg)) (e _)).mono
    (by unfold exponent; omega)

theorem counted {a b c : T} {i j k : ℕ}
    (coef : ∀ l : Fin (d+1), Call t (num l.val) (integer (F l)) K)
    (width : ∀ l, (F l).natAbs.size ≤ W)
    (hd : Within a ρ (num d) i) (hf : Within b ρ t j)
    (hp : Within c ρ (.pair (num x) (num y)) k) :
    Within (.app (.app (.app code a) b) c) ρ (num (norm F (x,y)))
      (i+j+k+cost d W K x y) := by
  have h := body_run ⟨d,F,t,W,K,x,y,coef,width⟩ ρ
  exact (Within.app (Within.app (Within.app .lam hd .lam) hf .lam) hp h).mono
    (by unfold bound cost; dsimp only; omega)

theorem realizes (ρ : T) : Realizes Rule (@norm) code ρ := by
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  intro F t hf
  apply Realizes.lam
  rintro ⟨x,y⟩ _ ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨K,h⟩ := to_finite hf
  have coef : ∀ l : Fin (d+1), Call t (num l.val) (integer (F l)) K := by
    intro l
    obtain ⟨_,u,rfl⟩ := h l
    exact u
  let w (l : Fin (d+1)) := (F l).natAbs.size
  let s : Input := ⟨d,F,t,Finset.univ.sup w,K,x,y,coef,fun l => Finset.le_sup (f:=w) (Finset.mem_univ l)⟩
  exact ⟨_,(body_run s ρ).value,rfl⟩

end Norm
end BitYPublic

def YPrograms.code.BitPrivateInternalInput.norm := BitYPublic.Norm.code
theorem YPrograms.correct.BitPrivateInternalInput.norm (ρ : BitXCode.T) :
    BitXCode.Realizes BitYPublic.Norm.Rule (@BitPrivateInternalInput.norm)
      YPrograms.code.BitPrivateInternalInput.norm ρ := BitYPublic.Norm.realizes ρ

#print axioms YPrograms.correct.BitPrivateInternalInput.norm
#print axioms BitYPublic.Norm.counted
