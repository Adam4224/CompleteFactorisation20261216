module

public import LiteralPublicRational
public import LiteralPublicFieldRoot

@[expose] public section

/-! Astra 6.2. The reduced signed exponent stream is checked and evaluated
before the field roots are multiplied. A numeric nonunit exit is retained. -/
namespace LiteralPublicRationalEval
open LiteralPublicRational LiteralPublicFieldRoot PrintedPublicMatrixLayout FifthSignedSourceWord
open MainInternalChildLoop
open scoped BigOperators Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000

def power {N : ℕ} (r : ZMod N) : ℤ→ZMod N
  | .ofNat i => r^i
  | .negSucc i => (r⁻¹)^(i+1)

theorem power_unit {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (e : ℤ) :
    power (u:ZMod N) e=((u^e:(ZMod N)ˣ):ZMod N) := by
  cases e with
  | ofNat i =>
    change (u:ZMod N)^i = ↑(u ^ (i:ℤ))
    rw [zpow_natCast,Units.val_pow_eq_pow_val]
  | negSucc i =>
    rw [power,zpow_negSucc,←inv_pow, Units.val_pow_eq_pow_val,ZMod.inv_coe_unit]

def fold {N : ℕ} (r : RationalKey→ZMod N) : List Entry → ZMod N → Outcome N (ZMod N)
  | [],a => .row a
  | b::bs,a =>
    if b.2%2=0 then
      if b.2=0 then fold r bs a
      else unitGuard (r b.1) fun _ => fold r bs (a*power (r b.1) (b.2/2))
    else .failed

def run {N : ℕ} (r : RationalKey→ZMod N) (l : List Entry) : Outcome N (ZMod N) :=
  fold r (grouped l) 1

theorem fold_exact {N : ℕ} [NeZero N]
    (r : RationalKey→ZMod N) (v : RationalKey→(ZMod N)ˣ) (l : List Entry)
    (a : ZMod N) (unit : ∀ b∈l,r b.1=(v b.1:ZMod N)) (even : ∀ b∈l,Even b.2) :
    fold r l a = .row (a*((entriesValue v (l.map (fun b=>(b.1,b.2/2))):(ZMod N)ˣ):ZMod N)) := by
  induction l generalizing a with
  | nil => simp [fold,entriesValue]
  | cons b bs ih =>
    have first := unit b (List.mem_cons_self)
    have parity := even b (List.mem_cons_self)
    have rem : b.2%2=0 := by
      obtain ⟨x,h⟩ := parity
      omega
    have u : IsUnit (r b.1) := first.symm ▸ (Units.isUnit (v b.1))
    have child := fun a => ih a
      (fun b hb=>unit b (List.mem_cons_of_mem _ hb))
      (fun b hb=>even b (List.mem_cons_of_mem _ hb))
    simp only [fold,if_pos rem,List.map_cons,entriesValue,List.prod_cons,Units.val_mul]
    by_cases e : b.2=0
    · rw [if_pos e,child,e,Int.zero_ediv,zpow_zero,Units.val_one,one_mul]
      rfl
    · rw [if_neg e,unitGuard_unit _ _ u,child,first,power_unit,mul_assoc]
      rfl

theorem run_exact {N : ℕ} [NeZero N]
    (r : RationalKey→ZMod N) (v : RationalKey→(ZMod N)ˣ) (l : List Entry)
    (unit : ∀ b∈l,r b.1=(v b.1:ZMod N)) (even : ∀ b,Even (exponentVector l b))
    (B : Finset RationalKey) (cover : (exponentVector l).support ⊆ B) :
    run r l=.row (((∏ b∈B,v b^(exponentVector l b/2):(ZMod N)ˣ):ZMod N)) := by
  have us (b : Entry) (hb : b∈grouped l) : r b.1=(v b.1:ZMod N) := by
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (key_grouped l hb)
    simpa only [←e] using unit p hp
  have ev (b : Entry) (hb : b∈grouped l) : Even b.2 := by
    rw [←entry_exp _ (unique l) b hb,vector_grouped]
    exact even b.1
  rw [run,fold_exact r v _ _ us ev,one_mul]
  apply congrArg MainInternalChildLoop.Outcome.row
  have hs : (exponentVector (halves l)).support ⊆ B := by
    intro b nb
    apply cover
    rw [Finsupp.mem_support_iff] at nb ⊢
    contrapose! nb
    rw [half_vector,nb,Int.zero_ediv]
  change ((entriesValue v (halves l):(ZMod N)ˣ):ZMod N)=_
  rw [←aggregateValue, Finsupp.prod_of_support_subset _ hs _ (fun b _=>zpow_zero (v b))]
  simp only [half_vector]

end LiteralPublicRationalEval
set_option linter.hashCommand false in
#print axioms LiteralPublicRationalEval.run_exact
