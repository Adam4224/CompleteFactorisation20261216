module

public import BitYPreCoeffRing
public import BitYPreVector

@[expose] public section

namespace BitYPre

open BitXCode BitYCost BitYFeasible
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseSetup (variableScale)

def variableScaleLoop : T :=
  let n := T.fst .outer
  let a := T.snd .outer
  .branch .arg (.literal .nil)
    (.mk (.fst .arg) (.app (.app (.app denseScaleCode n) a) (.app .self (.snd .arg))))

def variableScaleCode : T :=
  .lam (.lam (.lam (.app (.mk (.literal variableScaleLoop) (.mk (index 2) (index 1))) (index 0))))

theorem variable_scale_loop {n W : ℕ} (pos : 0<n) (c : ZMod n) (a : Dense (ZMod n)) (len : a.length≤W) :
    Within variableScaleLoop (.pair (denseTree a) (.pair variableScaleLoop (.pair (num n) (residue n c))))
      (denseTree (variableScale c a)) (a.length*(W*denseUnitCost n+70)+4) := by
  induction a with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons x a ih =>
    let env := T.pair (denseTree (x::a)) (.pair variableScaleLoop (.pair (num n) (residue n c)))
    have hn : Within (.fst .outer) env (num n) 4 := Within.outer.left
    have hc : Within (.snd .outer) env (residue n c) 4 := Within.outer.right
    have hd : Within (.fst .arg) env (residue n x) 3 := Within.arg.left
    have tail : Within (.snd .arg) env (denseTree a) 3 := Within.arg.right
    have prev := Within.app (Within.self : Within .self env _ 2) tail (ih (Nat.le_of_succ_le len))
    have step := dense_scale_counted pos hn hc prev
    have charged := Nat.mul_le_mul_right (denseUnitCost n) ((variableScale_length c a).trans_le (Nat.le_of_succ_le len))
    refine (Within.yes (a := .literal .nil) Within.arg (Within.mk hd step)).mono ?_
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem variable_scale_counted {N C A ρ : T} {n W i j k : ℕ}
    {c : ZMod n} {a : Dense (ZMod n)} (pos : 0<n)
    (hn : Within N ρ (num n) i) (hc : Within C ρ (residue n c) j)
    (ha : Within A ρ (denseTree a) k) (len : a.length≤W) :
    Within (.app (.app (.app variableScaleCode N) C) A) ρ
      (denseTree (variableScale c a)) (i+j+k+a.length*(W*denseUnitCost n+70)+32) := by
  let body := T.app (.mk (.literal variableScaleLoop) (.mk (index 2) (index 1))) (index 0)
  let env := T.pair (denseTree a) (.pair body (.pair (residue n c) (.pair (.lam body)
    (.pair (num n) (.pair (.lam (.lam body)) ρ)))))
  have nRep : Within (index 2) env (num n) 6 := indexed 2 rfl
  have cRep : Within (index 1) env (residue n c) 4 := indexed 1 rfl
  have aRep : Within (index 0) env (denseTree a) 2 := indexed 0 rfl
  have run := Within.app (Within.mk (Within.literal (y := variableScaleLoop)) (Within.mk nRep cRep))
    aRep (variable_scale_loop pos c a len)
  exact (Within.app (Within.app (Within.app Within.lam hn Within.lam) hc Within.lam) ha run).mono (by omega)

theorem Vector.varScale {S : Type} {e : S → T} {w n : S → ℕ} {p : ∀ s, Dense (ZMod (n s))}
    {c : ∀ s, ZMod (n s)} (ctx : Modulus e w n) (hc : Coeff e w n c) (hp : Vector e w n p) :
    Vector e w n (fun s => variableScale (c s) (p s)) := by
  obtain ⟨W,wP⟩ := hp.cap
  refine ⟨⟨W,fun s => (variableScale_length _ _).trans_le (wP s)⟩,?_⟩
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨C,_,hc,ec⟩ := hc.fast
  obtain ⟨P,_,hp,ep⟩ := hp.fast
  have fee := ((Small.const W).mul (((Small.const W).mul (denseUnitSmall ctx.num.width)).add (.const 70))).add (.const 32)
  refine ⟨.app (.app (.app variableScaleCode N) C) P,_,((hn.add hc).add hp).add fee,?_⟩
  intro s ρ
  have le := Nat.mul_le_mul_right (W*denseUnitCost (n s)+70) (wP s)
  exact (variable_scale_counted (ctx.pos s) (en s ρ) (ec s ρ) (ep s ρ) (wP s)).mono (by omega)

end BitYPre
