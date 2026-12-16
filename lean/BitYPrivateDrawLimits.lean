module

public import BitYUniform
public import BitYMetadataNat
public import BitPrivateCachedOutput
public import BitXStruct

@[expose] public section

/-! The class draw receives five binary limits. Their preparation is
polynomial in the widths of the modulus and raw fuel. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYFeasible
open BitYSeed (Bounded)
open KalaiBinaryClassCursor (Limits)

set_option maxRecDepth 12000
set_option maxHeartbeats 2700000

def drawLimitInput (v : ℕ × ℕ) := T.pair (num v.1) (num v.2)
def drawLimitWidth (v : ℕ × ℕ) := v.1.size+v.2.size

def drawLimitTree (L : Limits) : T :=
  .pair (num L.blocks) (.pair (num L.chain) (.pair (num L.inner) (.pair (num L.trials) (.pair (num L.outer) .nil))))

abbrev DrawLimitsR : Rel Limits := fun L =>
  more (RN L.blocks) (more (RN L.chain) (more (RN L.inner) (more (RN L.trials) (more (RN L.outer) (fun _ => True)))))

private theorem drawLimitN : Num drawLimitInput drawLimitWidth Prod.fst :=
  ⟨Small.scale.mono (fun _ => Nat.le_add_right _ _),Fast.input.left⟩

private theorem drawLimitFuel : Num drawLimitInput drawLimitWidth Prod.snd :=
  ⟨Small.scale.mono (fun _ => Nat.le_add_left _ _),Fast.input.right⟩

theorem bounded_clog2 {S : Type} {input : S → T} {w a : S → ℕ} (v : Num input w a) :
    Bounded input w (fun s => Nat.clog 2 (a s)) :=
  ⟨(Num.const 2).clog v, v.width.mono (fun s =>
    (Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mpr (Nat.lt_size_self _).le)⟩

private theorem drawK : Bounded drawLimitInput drawLimitWidth (fun v => KalaiOuterAcceptance.scale v.1) :=
  bounded_clog2 (((Num.const 4).mul drawLimitN).sqrt)

private theorem drawR : Bounded drawLimitInput drawLimitWidth
    (fun v => BoundedClassVector.precisionBits (KalaiOuterAcceptance.scale v.1) (v.2+1)) :=
  ((Bounded.const 2).add ⟨(drawLimitFuel.add (.const 1)).size,(drawLimitFuel.add (.const 1)).width⟩).add
    ⟨((Num.const 19).add ((Num.const 4).mul drawK.num)).size,
      ((Num.const 19).add ((Num.const 4).mul drawK.num)).width⟩

theorem draw_limits_fast : Fast drawLimitInput drawLimitWidth (fun v => drawLimitTree (BitPrivateCachedOutput.drawLimits v.1 v.2)) := by
  let m := (drawK.add (.const 1)).power
  let chain := ((m.size.add m.size).add drawR.num).mul ((Num.const 2).mul ((Num.const 2).add m.size))
  let blocks := (chain.add (.const 1)).size.add drawR.num
  let inner := ((Num.const 4).mul (drawR.num.add (.const 1))).mul ((drawK.num.add (.const 2)).power 4)
  let outer := ((Num.const 896).mul (drawR.num.add (.const 1))).mul ((drawK.num.add (.const 1)).power 3)
  exact blocks.fast.pair (chain.fast.pair (inner.fast.pair (drawR.num.fast.pair (outer.fast.pair (.const .nil)))))

def drawLimitsBody : T :=
  .app (.lam (BitYSeed.body draw_limits_fast)) (.mk (.fst .outer) .arg)

def drawLimitsCode : T := .lam (.lam drawLimitsBody)

theorem draw_limits_body (N f : ℕ) (ρ : T) :
    Within drawLimitsBody (.pair (num f) (.pair drawLimitsBody (.pair (num N) (.pair (.lam drawLimitsBody) ρ))))
      (drawLimitTree (BitPrivateCachedOutput.drawLimits N f)) ((N.size+f.size+2)^BitYSeed.exp draw_limits_fast+10) := by
  refine (Within.app Within.lam (Within.mk Within.outer.left Within.arg) (BitYSeed.priced draw_limits_fast (N,f) _)).mono ?_
  dsimp only [drawLimitWidth,Prod.fst,Prod.snd]
  omega

theorem draw_limits_apply {p q ρ : T} {N f i j : ℕ}
    (n : Within p ρ (num N) i) (fuel : Within q ρ (num f) j) :
    Within (.app (.app drawLimitsCode p) q) ρ (drawLimitTree (BitPrivateCachedOutput.drawLimits N f))
      (i+j+(N.size+f.size+2)^BitYSeed.exp draw_limits_fast+15) :=
  (Within.app (Within.app Within.lam n Within.lam) fuel (draw_limits_body N f ρ)).mono (by omega)

theorem draw_limits_rule (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => DrawLimitsR) BitPrivateCachedOutput.drawLimits drawLimitsCode ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro fuel _ rfl
  exact ⟨_,(draw_limits_body N fuel ρ).value,rfl,rfl,rfl,rfl,rfl,trivial⟩

end BitYPrivate
