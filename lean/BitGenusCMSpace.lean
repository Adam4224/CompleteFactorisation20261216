module

public import BitGenusCMTranslation

@[expose] public section

/-! The four-dimensional space of specialized Kummer coordinates. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

def space := Submodule.span (κ O) (Set.range N.pair)

theorem pair_comm (x y : Q L) : N.pair x y = N.pair y x := N.K_comm _ _

theorem pair_mem (y : Q L) : N.pair y ∈ N.space := Submodule.subset_span ⟨_,rfl⟩

theorem nontrivial_space : Nontrivial N.space := by
  obtain ⟨z,hz,h⟩ := N.value_unit
  let x : Q L := ⟨z,(L.rational_iff _).mpr ⟨2,by decide,hz⟩⟩
  have a : N.pair x 0 = 1 := by change N.K z 0 = _; rw [K_zero,h,one_pow]
  exact ⟨⟨⟨N.pair x,N.pair_mem x⟩,0,fun e => one_ne_zero
    (a.symm.trans (congrFun (congrArg Subtype.val e) 0))⟩⟩

variable (h₂ : O.valuation 2 = 1)
include h₂

theorem small : Module.Finite (κ O) N.space ∧ finrank (κ O) N.space ≤ 4 := by
  obtain ⟨c,hc,flip⟩ := N.swap h₂
  exact Tensor.small hc N.pair_comm flip (by simp [Characteristic,ZMod.card])

theorem move_pair (m : M) (y : Q L) :
    L.move O m (N.pair y) = (red O (L.χ N.char m) * red O (phase (L.ι m) y.val)) •
      N.pair (y-L.hpoint m) := by
  funext x
  let a := L.ι m
  have hr := L.rational.sub_mem (L.rational.sub_mem y.property x.property)
    (L.rational_half (L.rational_period m))
  have eq : red O (phase a x.val) * red O (phase a (y.val-x.val-half a)) = red O (phase a y.val) := by
    rw [← red_mul (val_phase O (L.rational_period m) x.property).le
      (val_phase O (L.rational_period m) hr).le,← phase_add',
      show x.val + (y.val - x.val - half a) = y.val + -half a by abel,phase_add',phase_neg',
      show phase a (half a) = 1 by
        rw [phase_formula,half,inner_smul_left,inner_smul_right,map_inv₀,map_ofNat,sub_self,
          mul_zero,Complex.exp_zero],inv_one,mul_one]
  change red O (phase a x.val) * N.K y.val (x.val-half a) =
    (red O (L.χ N.char m) * red O (phase a y.val)) * N.K (y.val-half a) x.val
  rw [K,K,show y.val - (x.val-half a) = y.val - x.val - half a + a by
    conv_rhs => arg 2; rw [← twice_half a]
    abel,N.value_period h₂ hr m,show y.val + (x.val-half a) = y.val-half a+x.val by abel,
    ← eq,sub_right_comm y.val x.val]
  unfold a
  ring

theorem move_mem (m : M) (F : Q L → κ O) (hF : F ∈ N.space) :
    L.move O m F ∈ N.space := by
  change F ∈ Submodule.span (κ O) (Set.range N.pair) at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    rw [N.move_pair h₂]
    exact N.space.smul_mem _ (N.pair_mem _)
  | zero => rw [map_zero]; exact N.space.zero_mem
  | add x y _ _ a b => rw [map_add]; exact N.space.add_mem a b
  | smul c x _ a => rw [map_smul]; exact N.space.smul_mem c a

def operator (h₂ : O.valuation 2 = 1) (t : Characteristic) : Module.End (κ O) N.space :=
  (L.move O (L.rep t)).restrict (N.move_mem h₂ _)

theorem op_injective (t : Characteristic) : Function.Injective (N.operator h₂ t) :=
  fun _ _ e => Subtype.ext (L.move_inj O (L.rep t) (congrArg Subtype.val e))

theorem op_independent : LinearIndependent (κ O) (N.operator h₂) := by
  let : Module.Finite (κ O) N.space := (N.small h₂).1
  have nz (t : Characteristic) : N.operator h₂ t ≠ 0 := by
    intro h
    obtain ⟨x,y,ne⟩ := N.nontrivial_space
    exact ne (N.op_injective h₂ t (by rw [h]; rfl))
  refine Tensor.distinguish _ (N.op_injective h₂) nz
    (fun t i => red O (phase (L.ι (L.rep t)) (L.ι (L.rep i)))) (L.phase_separate h₂) ?_
  intro t i
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun (L.move_comm O (L.rep t) (L.rep i)) x.val)

theorem dimension : finrank (κ O) N.space = 4 := by
  let : Module.Finite (κ O) N.space := (N.small h₂).1
  have low := (N.op_independent h₂).fintype_card_le_finrank
  rw [show Fintype.card Characteristic = 16 by simp [Characteristic,ZMod.card],
    show finrank (κ O) (Module.End (κ O) N.space) =
        finrank (κ O) N.space * finrank (κ O) N.space from Module.finrank_linearMap _ _ _ _] at low
  nlinarith [(N.small h₂).2]

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.dimension
