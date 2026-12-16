module

public import BitYRetainGaussXgcd
public import BitYMetadataSigned
public import BitYDigitSigned
public import BitYRatio

@[expose] public section

/-! Binary integer operations used in Hermite and Gauss reduction.
Comparison inspects the sign of a difference. Both signed coefficients
of the extended gcd use the existing counted binary arithmetic. -/
namespace BitYGauss
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {S U : Type} {e : S → T} {w : S → ℕ}

open BitYArithmetic (intDiv_counted coeffLimit)
open BitYRetainGauss (bezCost bezA_size bezB_size bezA_counted bezB_counted)
variable {a b : S → ℤ} {f : S → ℕ}

theorem quotient (u : Signed e w a) (v : Signed e w b) :
    Signed e w (fun s => a s / b s) := by
  refine ⟨u.width.mono (fun _ => Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)),?_⟩
  obtain ⟨p,_,ph,ep⟩ := u.fast
  obtain ⟨q,_,qh,eq⟩ := v.fast
  refine ⟨.app (.app intDivCode p) q,_,(ph.add qh).add
    (BitYDigit.division_price u.width v.width),?_⟩
  intro s c
  obtain ⟨_,le,x⟩ := ep s c
  obtain ⟨_,lt,y⟩ := eq s c
  exact Within.mono (intDiv_counted x y) (by omega)

theorem negated (u : Signed e w a) : Signed e w (fun s => -a s) :=
  ((Signed.const 0).sub u).eq (fun _ => zero_sub _)

theorem negative (u : Signed e w a) : Fast e w (fun s => .bit (decide (a s < 0))) := by
  obtain ⟨p,_,hp,h⟩ := u.fast
  refine ⟨.fst p,_,hp.add (.const 1),?_⟩
  intro s c
  have b := h s c
  dsimp only at b ⊢
  cases eq : a s with
  | ofNat n =>
    rw [eq] at b
    rw [decide_eq_false (show ¬Int.ofNat n < 0 from not_lt.mpr (Int.natCast_nonneg _))]
    exact b.left
  | negSucc n =>
    rw [eq] at b
    rw [decide_eq_true (show Int.negSucc n < 0 by omega)]
    exact b.left

theorem less (u : Signed e w a) (v : Signed e w b) :
    Fast e w (fun s => .bit (decide (a s < b s))) := by
  simpa only [sub_neg] using negative (u.sub v)

theorem select {A : Type} {g : A → T} {x y : S → A}
    {P : S → Prop} [∀ s, Decidable (P s)]
    (h : Fast e w (fun s => .bit (decide (P s))))
    (yes : Fast e w (fun s => g (x s))) (no : Fast e w (fun s => g (y s))) :
    Fast e w (fun s => g (if P s then x s else y s)) := by
  obtain ⟨p,_,hp,z⟩ := h
  obtain ⟨q,_,hq,t⟩ := yes
  obtain ⟨r,_,hr,f⟩ := no
  refine ⟨.branch p r q,_,(hp.add (hq.max hr)).add (.const 1),?_⟩
  intro s c
  have b := z s c
  dsimp only at b ⊢
  by_cases h : P s
  · rw [decide_eq_true h] at b
    rw [ite_eq_left h]
    exact (Within.yes b (t s c)).mono (by omega)
  · rw [decide_eq_false h] at b
    rw [ite_eq_right h]
    exact (Within.no b (f s c)).mono (by omega)

theorem coeff_small (u : Small w f) : Small w (fun s => coeffLimit (f s)) :=
  (Small.const 1).add (((u.add u).add (.const 1)).mul (u.add (.const 1)))

theorem bez_small (u : Small w f) : Small w (fun s => bezCost (f s)) := by
  have c := Small.const (w:=w)
  have l := coeff_small u
  have t := ((u.mul (((c 64).mul l).add (c 60))).add ((c 30).mul (u.add l))).add (c 96)
  have z := t.add ((c 136).mul (l.add (u.add l)))
  have y := (c 3).mul (u.mul (((c 159).mul u).add (c 192)))
  have g := (((u.add u).add (c 1)).mul ((y.add ((c 2).mul z)).add (c 500))).add (c 35)
  exact ((g.add ((c 30).mul u)).add ((c 15).mul l)).add (c 120)

theorem coeffA (u : Signed e w a) (v : Signed e w b) :
    Signed e w (fun s => Int.gcdA (a s) (b s)) := by
  let m := u.width.max v.width
  refine ⟨(coeff_small m).mono (fun s => bezA_size (le_max_left _ _) (le_max_right _ _)),?_⟩
  obtain ⟨p,_,ph,ep⟩ := u.fast
  obtain ⟨q,_,qh,eq⟩ := v.fast
  exact ⟨.app (.app (binary intGcdABody) p) q,_,(ph.add qh).add (bez_small m),
    fun s c => bezA_counted (le_max_left _ _) (le_max_right _ _) (ep s c) (eq s c)⟩

theorem coeffB (u : Signed e w a) (v : Signed e w b) :
    Signed e w (fun s => Int.gcdB (a s) (b s)) := by
  let m := u.width.max v.width
  refine ⟨(coeff_small m).mono (fun s => bezB_size (le_max_left _ _) (le_max_right _ _)),?_⟩
  obtain ⟨p,_,ph,ep⟩ := u.fast
  obtain ⟨q,_,qh,eq⟩ := v.fast
  exact ⟨.app (.app (binary intGcdBBody) p) q,_,(ph.add qh).add (bez_small m),
    fun s c => bezB_counted (le_max_left _ _) (le_max_right _ _) (ep s c) (eq s c)⟩

end BitYGauss
#print axioms BitYGauss.coeffB
#print axioms BitYGauss.quotient
