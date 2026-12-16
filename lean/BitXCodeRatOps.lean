module

public import BitXCodeRatArith

@[expose] public section

/-! Exact comparisons by cross multiplication and signed rounding. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 18000

def ratFloorCode : T :=
  .lam (.app (.app intDivCode (.fst .arg)) (.mk (.literal (.bit false)) (.snd .arg)))

theorem ratFloor_eval {a : Rat} {x ρ : T} (hx : Eval x ρ (rational a)) :
    Eval (.app ratFloorCode x) ρ (integer a.floor) := by
  rw [Rat.floor_def]
  exact .app .lam hx (intDiv_eval (Eval.left .arg) (Eval.right .arg).wrapPos)

theorem rat_floor (ρ : T) : Realizes (Arrow RQ (fun _=>RI)) Rat.floor ratFloorCode ρ := by
  apply Realizes.lam
  rintro a x rfl
  refine ⟨integer a.floor,?_,rfl⟩
  rw [Rat.floor_def]
  exact intDiv_eval (Eval.left .arg) (Eval.right .arg).wrapPos

def ratCeilCode : T := .lam (.app intNegCode (.app ratFloorCode (.app ratNegCode .arg)))

theorem rat_ceil (ρ : T) : Realizes (Arrow RQ (fun _=>RI)) Rat.ceil ratCeilCode ρ := by
  apply Realizes.lam
  rintro a x rfl
  refine ⟨integer a.ceil,?_,rfl⟩
  rw [Rat.ceil_eq_neg_floor_neg]
  exact intNeg_eval (ratFloor_eval (.app .lam .arg
    (.mk (intNeg_eval (Eval.left .arg)) (Eval.right .arg))))

def ratCmpBody (op : T) : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  .app (.app op (scaled x y)) (scaled y x)

def ratLtCode := binary (ratCmpBody intLtCode)
def ratLeCode := binary (ratCmpBody intLeCode)
def ratEqCode := binary (ratCmpBody intEqCode)

theorem rat_dec {body : T} (p : Rat→Rat→Prop) (d : ∀ a b,Decidable (p a b))
    (proof : ∀ ρ a b, Eval body (RatFrame body ρ a b) (.bit (@decide (p a b) (d a b)))) (ρ : T) :
    Realizes (Arrow RQ (fun a => Arrow RQ (fun b => RD (p a b)))) d (binary body) ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (proof _ m n),rfl⟩

theorem ratLt_body (ρ : T) (a b : Rat) :
    Eval (ratCmpBody intLtCode) (RatFrame (ratCmpBody intLtCode) ρ a b)
      (.bit (decide (a<b))) := by
  rw [decide_eq_decide.mpr (Rat.lt_iff a b)]
  exact intLt_eval (scaled_eval .firstRat .secondRat) (scaled_eval .secondRat .firstRat)

theorem rat_decLt (ρ : T) :
    Realizes (Arrow RQ (fun a => Arrow RQ (fun b => RD (a<b)))) Rat.instDecidableLt ratLtCode ρ :=
  rat_dec (· < ·) Rat.instDecidableLt ratLt_body ρ

theorem ratLe_body (ρ : T) (a b : Rat) :
    Eval (ratCmpBody intLeCode) (RatFrame (ratCmpBody intLeCode) ρ a b)
      (.bit (decide (a≤b))) := by
  rw [decide_eq_decide.mpr (Rat.le_iff a b)]
  exact intLe_eval (scaled_eval .firstRat .secondRat) (scaled_eval .secondRat .firstRat)

theorem rat_decLe (ρ : T) :
    Realizes (Arrow RQ (fun a => Arrow RQ (fun b => RD (a≤b)))) Rat.instDecidableLe ratLeCode ρ :=
  rat_dec (· ≤ ·) Rat.instDecidableLe ratLe_body ρ

theorem ratEq_body (ρ : T) (a b : Rat) :
    Eval (ratCmpBody intEqCode) (RatFrame (ratCmpBody intEqCode) ρ a b)
      (.bit (decide (a=b))) := by
  rw [decide_eq_decide.mpr (Rat.eq_iff_mul_eq_mul (p:=a) (q:=b))]
  exact intEq_eval (scaled_eval .firstRat .secondRat) (scaled_eval .secondRat .firstRat)

theorem rat_decEq (ρ : T) :
    Realizes (Arrow RQ (fun a => Arrow RQ (fun b => RD (a=b)))) instDecidableEqRat ratEqCode ρ :=
  rat_dec (· = ·) instDecidableEqRat ratEq_body ρ

theorem rat_blt (ρ : T) : Realizes (Arrow RQ (fun _ => Arrow RQ (fun _ => RB))) Rat.blt ratLtCode ρ := by
  apply Realizes.lam
  rintro a x rfl
  apply Realizes.lam
  rintro b y rfl
  refine ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (ratLt_body _ a b),?_⟩
  change T.bit (decide (a.blt b=true)) = T.bit (a.blt b)
  simp

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.rat_decEq
set_option linter.hashCommand false in
#print axioms BitXCode.rat_floor
