module

public import BitYCorrection
public import BitYUniform

@[expose] public section

/-! Materialize the correction quotient only once. Repeated coefficient
calls follow the saved list for at most its length. -/
namespace BitYCorrection
open BitXCode BitYCost BitYFeasible BitYPre BitYSparseCode
open BitOrderedBaseSeed (correction)
open SparseBitPolynomial (Word)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000

theorem same (w : Word) : denseTree w = BitYBinary.enc w := by
  induction w with
  | nil => rfl
  | cons x xs h =>
    change T.pair _ (denseTree xs) = T.pair _ (BitYBinary.enc xs)
    rw [h]

def access := T.mk (.literal .nil) BitYBinaryPoly.readAt
def core := BitYSeed.body feasible.fast
def build := T.app (.lam (.lam access))
  (.app (.lam core) (.mk (BitXCode.index 3) (.mk (BitXCode.index 2) (.mk (BitXCode.index 1) .arg))))
def code := T.lam (.lam (.lam (.lam build)))
def price (v : Request) := (scale v+2)^BitYSeed.exp feasible.fast+40
def env (v : Request) (ρ : T) :=
  push (denseTree v.B) build (push v.f (.lam build)
    (push (num v.r) (.lam (.lam build)) (push (num v.d) (.lam (.lam (.lam build))) ρ)))
def saved (v : Request) (ρ : T) := T.pair access (push (denseTree (out v)) (.lam access) (env v ρ))

theorem invoke (v : Request) (ρ : T) : Within build (env v ρ) (saved v ρ) (price v) := by
  let γ := env v ρ
  have a := (idx 3 (num v.d) (env:=γ) rfl).mk ((idx 2 (num v.r) (env:=γ) rfl).mk
    ((idx 1 v.f (env:=γ) rfl).mk (Within.arg (x:=denseTree v.B))))
  have c := Within.app .lam a (BitYSeed.priced feasible.fast v _)
  exact (Within.app .lam c .lam).mono (by unfold price; omega)

theorem request (v : Request) (ρ : T) (i : ℕ) :
    Call (saved v ρ) (num i) (integer (correction v.d v.r v.c v.B i))
      ((out v).length*(tick i+40)+25) := by
  let γ := T.pair (num i) (saved v ρ)
  have read := BitYBinaryPoly.lookup_count (out v) i i le_rfl γ
  rw [← same] at read
  apply Call.body
  exact (Within.mk .literal (Within.app .lam (Within.outer.left.mk .arg) read)).mono (by omega)

theorem counted (v : Request) {D R F B ρ : T} {a b c d : ℕ}
    (hd : Within D ρ (num v.d) a) (hr : Within R ρ (num v.r) b) (hf : Within F ρ v.f c)
    (hb : Within B ρ (denseTree v.B) d) :
    Within (.app (.app (.app (.app code D) R) F) B) ρ (saved v ρ)
      (a+b+c+d+price v+8) :=
  (Within.app (.app (.app (.app .lam hd .lam) hr .lam) hf .lam) hb (invoke v ρ)).mono (by omega)

abbrev RelC : Rel (ℕ → ℕ → (ℕ → ℤ) → Word → ℕ → ℤ) := Arrow RN (fun _ => Arrow RN (fun _ =>
  Arrow (Arrow RN (fun _ => RI)) (fun _ => Arrow RW (fun _ => Arrow RN (fun _ => RI)))))

theorem rule (ρ : T) : Realizes RelC correction code ρ := by
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  rintro r _ rfl
  apply Realizes.lam
  intro c f h
  obtain ⟨K,L,fee,wide⟩ := bounded (d:=d) h
  apply Realizes.lam
  intro B x hx
  rw [BitYBinary.canon hx,← same]
  let v : Request := ⟨d,r,c,B,f,K,L,fee,wide⟩
  refine ⟨_,(invoke v ρ).value,?_⟩
  rintro i _ rfl
  exact ⟨_,(request v ρ i).value,rfl⟩

end
end BitYCorrection
noncomputable def YPrograms.code.BitOrderedBaseSeed.correction := BitYCorrection.code
open BitXCode in
theorem YPrograms.correct.BitOrderedBaseSeed.correction (ρ : T) :
    Realizes BitYCorrection.RelC BitOrderedBaseSeed.correction
      YPrograms.code.BitOrderedBaseSeed.correction ρ := BitYCorrection.rule ρ

set_option linter.hashCommand false in
#print axioms BitYCorrection.counted
set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitOrderedBaseSeed.correction
