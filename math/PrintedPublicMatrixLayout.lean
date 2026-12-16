module

public import FifthRationalLedger
public import PublicDependencyLedger

@[expose] public section

/-! Astra 6.2. The public matrix retains all signed-certificate columns
and the additional occurrence, shared norm and private mark columns. -/
noncomputable section
namespace PrintedPublicMatrixLayout
open Finset PublicDependencyLedger
open scoped NumberField BigOperators Classical
set_option maxRecDepth 10000

inductive Key (F B : Type*) (Probe : F→Type*)
  | certificate (key : PublicDependencyLedger.Key F B Probe)
  | occurrence (field : F)
  | normPrime (p : ℕ)
  | normSign
  | privateParity

structure Extra (F R : Type*) where
  normPrimes : Finset ℕ
  norm : R→ℕ→ℕ
  normNegative : R→Bool
  occurrences : R→F→ℕ
  isPrivate : R→Bool

variable {N : ℕ} {F R B : Type*} {K Atom Probe : F→Type*}
  [∀j,Field (K j)] [∀j,NumberField (K j)]

def bit (D : Ledger N F R B K Atom Probe) (extra : Extra F R) (row : R) : Key F B Probe→ZMod 2
  | .certificate key => D.bit row key
  | .occurrence f => extra.occurrences row f
  | .normPrime p => extra.norm row p
  | .normSign => if extra.normNegative row then 1 else 0
  | .privateParity => if extra.isPrivate row then 1 else 0

variable [∀j,Fintype (Probe j)]

def keys (D : Ledger N F R B K Atom Probe) (extra : Extra F R) : Finset (Key F B Probe) :=
  D.keys.image Key.certificate ∪ D.fields.image Key.occurrence ∪ extra.normPrimes.image Key.normPrime ∪
    {Key.normSign,Key.privateParity}

def check (D : Ledger N F R B K Atom Probe) (extra : Extra F R) (S : Finset R) : Bool :=
  decide (S⊆D.retained ∧ ∀ key∈keys D extra,∑ row∈S,bit D extra row key=0)

theorem projection (D : Ledger N F R B K Atom Probe) (extra : Extra F R) (S : Finset R)
    (pass : check D extra S=true) :
    D.check S=true ∧ (∑ row∈S,if extra.isPrivate row then (1:ZMod 2) else 0)=0 := by
  have h := of_decide_eq_true pass
  change (S⊆D.retained ∧ ∀key∈keys D extra,∑row∈S,bit D extra row key=0) at h
  constructor
  · unfold Ledger.check
    apply decide_eq_true
    refine ⟨h.1,?_⟩
    intro key hk
    have base : key∈D.keys := (mem_filter.mp hk).1
    have full : Key.certificate key∈keys D extra := by
      unfold keys
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ base)))
    exact h.2 _ full
  · have priv : Key.privateParity∈keys D extra := by
      unfold keys
      exact mem_union_right _ (by simp)
    exact h.2 _ priv

/-- The dependency selects an even number of private records. -/
theorem privateCount (D : Ledger N F R B K Atom Probe) (extra : Extra F R) (S : Finset R)
    (pass : check D extra S=true) : Even ((S.filter (fun r=>extra.isPrivate r)).card) := by
  have parity := (projection D extra S pass).2
  have cast : (((S.filter (fun r=>extra.isPrivate r)).card:ℕ):ZMod 2)=
      ∑ r∈S,if extra.isPrivate r then (1:ZMod 2) else 0 := by
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro r _
    split <;> simp_all only [if_true,if_false,Nat.cast_zero,Nat.cast_one]
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp (cast.trans parity))
/-- A sparse exponent row may aggregate equal keys in any order. Field
occurrence indices remain part of the key being aggregated. -/
def exponentVector : List (FifthSignedSourceWord.RationalKey×ℤ) → FifthSignedSourceWord.RationalKey→₀ℤ
  | [] => 0
  | (b,e)::rest => Finsupp.single b e + exponentVector rest

theorem exponentCoordinate (entries : List (FifthSignedSourceWord.RationalKey×ℤ))
    (key : FifthSignedSourceWord.RationalKey) : exponentVector entries key=FifthRationalLedger.exponent entries key := by
  induction entries with
  | nil => rfl
  | cons head entries ih =>
    obtain ⟨b,e⟩ := head
    simp only [exponentVector,FifthRationalLedger.exponent,Finsupp.add_apply,Finsupp.single_apply,List.map_cons,List.sum_cons]
    rw [ih]
    by_cases eq : key=b
    · subst b
      simp [FifthRationalLedger.exponent]
    · simp [eq,Ne.symm eq,FifthRationalLedger.exponent]

def entriesValue {G : Type*} [CommGroup G] (val : FifthSignedSourceWord.RationalKey→G)
    (entries : List (FifthSignedSourceWord.RationalKey×ℤ)) : G :=
  (entries.map fun (b,e)=>val b^e).prod

theorem aggregateValue {G : Type*} [CommGroup G] (val : FifthSignedSourceWord.RationalKey→G)
    (entries : List (FifthSignedSourceWord.RationalKey×ℤ)) :
    (exponentVector entries).prod (fun b e=>val b^e)=entriesValue val entries := by
  induction entries with
  | nil => simp [exponentVector,entriesValue]
  | cons head entries ih =>
    obtain ⟨b,e⟩ := head
    simp only [exponentVector,entriesValue,List.map_cons,List.prod_cons]
    have single : (Finsupp.single b e).prod (fun k (z : ℤ) => val k^z) = val b^e :=
      Finsupp.prod_single_index (h:=fun k z=>val k^z) (zpow_zero (val b))
    rw [Finsupp.prod_add_index' (fun b=>zpow_zero (val b)) (fun b a c=>zpow_add (val b) a c),single]
    exact congrArg (fun r=>val b^e*r) ih

private theorem primePowers {N : ℕ} (val : FifthSignedSourceWord.RationalKey→(ZMod N)ˣ)
    (fs : SmallPart.Factors) (primeVal : ∀pe∈fs,(val (.prime pe.1):ZMod N)=(pe.1:ZMod N)) :
    (((fs.map (fun (p,e)=>val (.prime p)^e)).prod:(ZMod N)ˣ):ZMod N)=SmallPart.value fs := by
  induction fs with
  | nil => simp [SmallPart.value]
  | cons pe tail ih =>
    obtain ⟨p,e⟩ := pe
    simp only [List.map_cons,List.prod_cons,Units.val_mul,Units.val_pow_eq_pow_val,SmallPart.value,Nat.cast_mul,Nat.cast_pow]
    rw [primeVal (p,e) (List.mem_cons_self),ih (fun a ha=>primeVal a (List.mem_cons_of_mem _ ha))]

theorem correctionValue {N : ℕ} (val : FifthSignedSourceWord.RationalKey→(ZMod N)ˣ)
    (fieldOccurrence Q : ℕ) (a : MainInternalRequestLoop.Atom)
    (sign : (val .sign:ZMod N)= -1) (denom : (val (.denominator fieldOccurrence):ZMod N)=Q)
    (primeVal : ∀pe∈a.rational,(val (.prime pe.1):ZMod N)=(pe.1:ZMod N)) :
    (entriesValue (G:=(ZMod N)ˣ) val (FifthSignedSourceWord.correction fieldOccurrence a):ZMod N)=
      FifthRationalLedger.evalCorrection N Q a := by
  have invEval : (a.rational.map (fun (p,e)=>val (.prime p)^(-(e:ℤ)))).prod =
      ((a.rational.map (fun (p,e)=>val (.prime p)^e)).prod)⁻¹ := by
    induction a.rational with
    | nil => simp
    | cons pe tail ih =>
      obtain ⟨p,e⟩ := pe
      simp only [List.map_cons,List.prod_cons,zpow_neg,zpow_natCast,mul_inv_rev]
      have hTail :
          (tail.map (fun (p,e)=> (val (.prime p)^e)⁻¹)).prod =
            ((tail.map (fun (p,e)=>val (.prime p)^e)).prod)⁻¹ := by
        simpa only [zpow_neg,zpow_natCast] using ih
      rw [hTail,mul_comm]
  simp only [entriesValue,FifthSignedSourceWord.correction,List.map_cons,List.prod_cons,zpow_one,
    List.map_map,Function.comp_apply]
  change ((val .sign*(val (.denominator fieldOccurrence)*(a.rational.map (fun (p,e)=>val (.prime p)^(-(e:ℤ)))).prod): (ZMod N)ˣ):ZMod N)=_
  rw [Units.val_mul,Units.val_mul,sign,denom,invEval,←ZMod.inv_coe_unit,primePowers val a.rational primeVal]
  unfold FifthRationalLedger.evalCorrection
  ring

/-- The single field's sparse rational exponent row evaluates to the exact
public rational factor multiplying its ordered algebraic occurrences. -/
theorem wordRationalValue {N n : ℕ} (val : FifthSignedSourceWord.RationalKey→(ZMod N)ˣ)
    (archive : FifthSignedSourceWord.StampedWord n) (sign : (val .sign:ZMod N)= -1)
    (denom : (val (.denominator archive.fieldOccurrence):ZMod N)=archive.Q)
    (primeVal : ∀a∈archive.word,∀pe∈a.rational,(val (.prime pe.1):ZMod N)=(pe.1:ZMod N)) :
    ((((exponentVector (FifthRationalLedger.correctionEntries archive)).prod (fun b e=>val b^e)):(ZMod N)ˣ):ZMod N)=
      FifthRationalLedger.rationalValue N archive.Q archive.word := by
  rw [aggregateValue]
  unfold FifthRationalLedger.correctionEntries FifthRationalLedger.rationalValue
  let w := archive.word
  have values : ∀a∈w, (entriesValue (G:=(ZMod N)ˣ) val (FifthSignedSourceWord.correction archive.fieldOccurrence a):ZMod N)=
      FifthRationalLedger.evalCorrection N archive.Q a :=
    fun a ha=>correctionValue val archive.fieldOccurrence archive.Q a sign denom (primeVal a ha)
  change (entriesValue (G:=(ZMod N)ˣ) val ((w.map (FifthSignedSourceWord.correction archive.fieldOccurrence)).flatten):ZMod N)=
    (w.map (FifthRationalLedger.evalCorrection N archive.Q)).prod
  revert values
  induction w with
  | nil => intro _; simp [entriesValue]
  | cons a tail ih =>
    intro values
    have tailVal := ih (fun z hz=>values z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.flatten_cons,List.prod_cons]
    calc
      _ = (entriesValue (G:=(ZMod N)ˣ) val (FifthSignedSourceWord.correction archive.fieldOccurrence a):ZMod N)*
          (entriesValue (G:=(ZMod N)ˣ) val ((tail.map (FifthSignedSourceWord.correction archive.fieldOccurrence)).flatten):ZMod N) := by
          simp only [entriesValue,List.map_append,List.prod_append,Units.val_mul]
      _ = _ := by rw [values a (List.mem_cons_self),tailVal]
end PrintedPublicMatrixLayout
#print axioms PrintedPublicMatrixLayout.projection

#print axioms PrintedPublicMatrixLayout.privateCount


#print axioms PrintedPublicMatrixLayout.wordRationalValue
