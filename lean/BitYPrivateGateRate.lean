module

public import BitYPrivateGatePrices

@[expose] public section

/-! On a reached positive cofactor, the whole evaluator bound is a
polynomial in the input size and index times the two published scales. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre BitYFeasible
open BitCantorPaidTreeBound (potential)
open BitScreenArithmeticCutoffs (baseCutoff target)
open BitYArithmetic (powStepCost)

set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

private theorem pow_unit_small {S : Type} {w b : S → ℕ} (h : Small w b) :
    Small w (fun s => powStepCost (b s+1)) := by
  have h₀ := h.add (.const 1)
  exact ((Small.const 2).mul (h₀.mul (((Small.const 64).mul h₀).add (.const 60)))).add (.const 77)

private theorem extract_unit_small {S : Type} {w b : S → ℕ} (h : Small w b) :
    Small w (fun s => extractUnit (b s)) := by
  have prod := h.mul (((Small.const 64).mul h).add (.const 60))
  exact ((((h.mul (pow_unit_small h)).add (h.mul (prod.add (.const 46)))).add prod).add
    ((Small.const 82).mul h)).add (.const 220)

private theorem pack_unit_small {S : Type} {w b : S → ℕ} (h : Small w b) :
    Small w (fun s => packUnit (b s)) :=
  (((h.mul (pow_unit_small h)).add (h.mul (((Small.const 64).mul h).add (.const 60)))).add
    ((Small.const 15).mul h)).add (.const 700)

private theorem small_potential {S : Type} {w a : S → ℕ} (h : Small w (fun s => (a s).size)) :
    Small w (fun s => potential (a s)) :=
  ((Small.const 3).mul (h.add (.const 1))).mono (fun s => by have := potential_size (a s); omega)

structure ScreenCase where
  schedule : CutoffArgs
  cofactor : ℕ
  fit : cofactor≤schedule.N

def ScreenCase.width (s : ScreenCase) : ℕ := s.schedule.width
def ScreenCase.base (s : ScreenCase) := baseCutoff s.schedule.k s.schedule.N s.schedule.screen
def ScreenCase.target (s : ScreenCase) := BitScreenArithmeticCutoffs.target s.schedule.N s.schedule.screen
def ScreenCase.size (s : ScreenCase) := s.schedule.N.size
def ScreenCase.gWidth (s : ScreenCase) := genusWidth s.base s.size s.schedule.N s.cofactor
def ScreenCase.fWidth (s : ScreenCase) := feeWidth s.schedule.N s.target s.size
def ScreenCase.gCoeff (A e : ℕ) (s : ScreenCase) := (7*A)*s.gWidth^e*s.size
def ScreenCase.fCoeff (m : ℕ) (s : ScreenCase) :=
  (potential s.schedule.N*(1001*s.fWidth^m))*(4*(s.schedule.N.size+s.target.size+1)^2*s.size)
def ScreenCase.overhead (s : ScreenCase) := potential s.cofactor*extractUnit s.cofactor.size+
  (s.cofactor.size+1)*packUnit s.cofactor.size+(s.width+2)^BitYSeed.exp cutoff_pair_fast+38*s.size+1360

private theorem gate_polynomial (A e m : ℕ) : Small ScreenCase.width
    (fun s => s.gCoeff A e+s.fCoeff m+s.overhead) := by
  let w := ScreenCase.width
  have n : Small w ScreenCase.size := Small.scale.mono (fun s => Nat.le_add_left _ _)
  have b : Small w (fun s => s.base.size) := (cutoff_width.pull ScreenCase.schedule).mono (fun s => by
    change s.base.size≤s.base.size+s.target.size+s.size.size; omega)
  have y : Small w (fun s => s.target.size) := (cutoff_width.pull ScreenCase.schedule).mono (fun s => by
    change s.target.size≤s.base.size+s.target.size+s.size.size; omega)
  have a : Small w (fun s => s.cofactor.size) := n.mono (fun s => Nat.size_le_size s.fit)
  have l : Small w (fun s => s.size.size) := n.mono (fun s => size_self s.size)
  have G : Small w ScreenCase.gWidth := (((a.add b).add l).add n).add (.const 2)
  have F : Small w ScreenCase.fWidth := (((((n.add y).add l).add n).add n).add (.const 2))
  have pg : Small w (ScreenCase.gCoeff A e) := ((Small.const (7*A)).mul (G.pow e)).mul n
  have pf : Small w (ScreenCase.fCoeff m) :=
    ((small_potential n).mul ((Small.const 1001).mul (F.pow m))).mul
      (((Small.const 4).mul (((n.add y).add (.const 1)).pow 2)).mul n)
  have scheduleFee : Small w (fun s => (w s+2)^BitYSeed.exp cutoff_pair_fast) :=
    (Small.scale.add (.const 2)).pow (BitYSeed.exp cutoff_pair_fast)
  have po : Small w ScreenCase.overhead := (((((small_potential a).mul (extract_unit_small a)).add
    ((a.add (.const 1)).mul (pack_unit_small a))).add scheduleFee).add ((Small.const 38).mul n)).add (.const 1360)
  exact (pg.add pf).add po

private theorem charge_le (g f h gS fS : ℕ) :
    g*gS+f*fS+h≤(g+f+h)*(gS+fS+1) := by
  have left := Nat.mul_le_mul_left g (show gS≤gS+fS+1 by omega)
  have mid := Nat.mul_le_mul_left f (show fS≤gS+fS+1 by omega)
  have right : h≤h*(gS+fS+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left h (show 1≤gS+fS+1 by omega)
  exact (Nat.add_le_add (Nat.add_le_add left mid) right).trans_eq (by ring)

private theorem genus_coeff (A z L g : ℕ) : A*z*(7*(g*L))=7*A*z*L*g := by ring
private theorem fast_coeff (p Z E L e : ℕ) : p*(1001*Z*(4*(E*L*e)))=(p*(1001*Z))*(4*E*L)*e := by ring

theorem paid_gate_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ d : ℕ, ∀ s : ScreenCase, ∀ (pos : 0<s.cofactor) w ρ,
      Within countedGateBody (countedGateEnv s.schedule s.cofactor w ρ)
        (reportTape (BitPrivatePaidScreen.gate rh grh s.schedule.k s.schedule.N s.schedule.screen s.cofactor pos w))
        ((s.width+2)^d*(LateInternalGatePrices.genus s.base+LateInternalGatePrices.elliptic s.target+1)) := by
  obtain ⟨A,e,m,law⟩ := gate_stage_cost rh grh
  obtain ⟨d,poly⟩ := gate_polynomial A e m
  refine ⟨d,fun s pos w ρ => ?_⟩
  have ns : 0<s.size := Nat.size_pos.mpr (by have := s.fit; omega)
  have run := law s.schedule s.cofactor pos w ρ
  have g : A*s.gWidth^e*genusScale s.base s.size≤s.gCoeff A e*LateInternalGatePrices.genus s.base :=
    (Nat.mul_le_mul_left _ (genus_scale_quote s.base s.size ns)).trans_eq (genus_coeff _ _ _ _)
  have f : potential s.schedule.N*(1001*s.fWidth^m*fastScale ⟨s.schedule.N,s.target,s.size,s.size⟩)≤
      s.fCoeff m*LateInternalGatePrices.elliptic s.target := by
    have scale := elliptic_scale_main ⟨s.schedule.N,s.target,s.size,s.size⟩ ns
    dsimp only at scale
    calc
      _ ≤ potential s.schedule.N*(1001*s.fWidth^m*(4*((s.schedule.N.size+s.target.size+1)^2*s.size*
          LateInternalGatePrices.elliptic s.target))) :=
        Nat.mul_le_mul_left (potential s.schedule.N) (Nat.mul_le_mul_left (1001*s.fWidth^m) scale)
      _ = _ := fast_coeff (potential s.schedule.N) (s.fWidth^m) ((s.schedule.N.size+s.target.size+1)^2)
        s.size (LateInternalGatePrices.elliptic s.target)
  have total : stageFee s.schedule s.cofactor (A*s.gWidth^e*genusScale s.base s.size)
      (1001*s.fWidth^m*fastScale ⟨s.schedule.N,s.target,s.size,s.size⟩)≤
      s.gCoeff A e*LateInternalGatePrices.genus s.base+s.fCoeff m*LateInternalGatePrices.elliptic s.target+s.overhead := by
    unfold stageFee gateExtra ScreenCase.overhead
    have sizeEq : s.schedule.N.size=s.size := rfl
    have widthEq : s.schedule.width=s.width := rfl
    rw [sizeEq,widthEq]
    omega
  exact run.mono (total.trans ((charge_le _ _ _ _ _).trans (Nat.mul_le_mul_right _ (poly s))))

end BitYPrivate
