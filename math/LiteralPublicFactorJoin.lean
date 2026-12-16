module

public import PublicCanonicalFactor
public import MainInternalChildLoop
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. The final comparison reads a previously reached factor
first. A root is used only after the two modular squares agree. -/
namespace LiteralPublicFactorJoin
open KalaiCompositeHalving MainInternalChildLoop
set_option maxHeartbeats 5000000

variable {N : ℕ} [NeZero N]
abbrev Factor (N : ℕ) := {d : ℕ // proper N d}

theorem gcd_neg (x : ZMod N) : (-x).val.gcd N=x.val.gcd N := by
  by_cases h : x=0
  · simp [h]
  · letI : NeZero x := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero x,Nat.gcd_self_sub_left (ZMod.val_lt x).le]

theorem private_flip (odd : Odd N) (x y : ZMod N) (hx : IsUnit x) (sq : x^2=y^2) :
    PublicCanonicalFactor.compare (-x) y=PublicCanonicalFactor.compare x y := by
  calc
    _ = PublicCanonicalFactor.compare x (-y) := by
      unfold PublicCanonicalFactor.compare PublicCanonicalFactor.diff
      rw [show -x-y= -(x+y) by ring,gcd_neg,sub_neg_eq_add]
    _ = _ := PublicCanonicalFactor.compare_flip odd x y hx sq

theorem both_signs (odd : Odd N) {x y u v : ZMod N} (hx : IsUnit x) (sq : x^2=y^2)
    (pu : sameSign u x) (pv : sameSign v y) :
    PublicCanonicalFactor.compare u v=PublicCanonicalFactor.compare x y := by
  have su : u^2=x^2 := by rcases pu with h|h <;> simp [h]
  have uu : IsUnit u := by
    rcases pu with h|h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hx.neg
  rw [PublicCanonicalFactor.compare_sign odd u y v uu (su.trans sq) pv]
  rcases pu with h|h
  · rw [h]
  · rw [h,private_flip odd x y hx sq]

def finish (prior : Option (Factor N)) (privateValue : Unit→Option (ZMod N))
    (publicValue : Unit→Outcome N (ZMod N)) : Option (Factor N) :=
  match prior with
  | some d => some d
  | none =>
    match publicValue () with
    | .failed => none
    | .factor d hd => some ⟨d,hd⟩
    | .row w =>
      match privateValue () with
      | none => none
      | some r => if r^2=w^2 then PublicCanonicalFactor.compare r w else none

theorem prefix_return (d : Factor N) (a : Unit→Option (ZMod N))
    (b : Unit→Outcome N (ZMod N)) : finish (some d) a b=some d := rfl

theorem literal_branch (odd : Odd N) {x y u v : ZMod N} (hx : IsUnit x) (sq : x^2=y^2)
    {privateValue : Unit→Option (ZMod N)} {publicValue : Unit→Outcome N (ZMod N)}
    (pr : privateValue ()=some u) (pu : publicValue ()=.row v)
    (rs : sameSign u x) (ws : sameSign v y) :
    finish none privateValue publicValue=PublicCanonicalFactor.compare x y := by
  have us : u^2=x^2 := by rcases rs with h|h <;> simp [h]
  have vs : v^2=y^2 := by rcases ws with h|h <;> simp [h]
  rw [finish,pu,pr]
  change (if u^2=v^2 then PublicCanonicalFactor.compare u v else none) = _
  rw [if_pos ((us.trans sq).trans vs.symm)]
  exact both_signs odd hx sq rs ws

theorem returned_iff (odd : Odd N) {x y u v : ZMod N} (hx : IsUnit x) (sq : x^2=y^2)
    {privateValue : Unit→Option (ZMod N)} {publicValue : Unit→Outcome N (ZMod N)}
    (pr : privateValue ()=some u) (pu : publicValue ()=.row v)
    (rs : sameSign u x) (ws : sameSign v y) :
    (finish none privateValue publicValue).isSome ↔ separates y x := by
  rw [literal_branch odd hx sq pr pu rs ws,PublicCanonicalFactor.compare,PublicCanonicalFactor.check_some]
  rfl

end LiteralPublicFactorJoin
set_option linter.hashCommand false in
#print axioms LiteralPublicFactorJoin.literal_branch
