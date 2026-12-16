module

public import LiteralArchiveSelection
public import PublicDependencyOutput

@[expose] public section

/-! Astra 6.2. For the selected retained dependency the two literal
coefficient words are exactly the cleared products in the public ledger. -/
noncomputable section
namespace LiteralArchiveProducts
open LiteralPublicOrder LiteralPhysicalFieldData LiteralArchiveSelection
open NativeMixedLedger NativeFixedLedger NativeRetainedField
open PublicDependencyLedger PublicComplete Finset Polynomial
open scoped BigOperators NumberField Classical
set_option maxHeartbeats 5900000
set_option maxRecDepth 18000

variable {N raw k : ℕ} [NeZero N] [Nontrivial (ZMod N)]
variable (A : Archive raw k) (F : Family N k) (val : Fin raw→ZMod N)
variable (pu : (A.privateRows.map Prod.fst).Nodup)
variable (au : (A.pivotRows.map (Prod.fst ∘ Prod.fst)).Nodup)

abbrev fixed := NativeFixedLedger.Archive.fixed A F val pu au
abbrev rows := NativeFixedLedger.Archive.rowEmbed A pu au
abbrev atoms := NativeFixedLedger.Archive.atomEmbed A (rows A pu au)
def selected (keep : A.Row→Bool) : Finset (RowKey raw) :=
  (chosen A keep).map (rows A pu au)

theorem rational_exp (keep : A.Row→Bool) (b : FifthSignedSourceWord.RationalKey) :
    PrintedPublicMatrixLayout.exponentVector (rationalTerms A keep) b =
      ∑ r∈selected A pu au keep,(fixed A F val pu au).er r b := by
  rw [rational_terms,selected,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro r _
  change _=(NativeFixedLedger.reindex (A.ledger F val) (rows A pu au) (atoms A pu au)).er (rows A pu au r) b
  rw [NativeFixedLedger.er_on]
  rfl

abbrev packed (keep : A.Row→Bool) (j : FieldSlot k) :=
  (fixed A F val pu au).packed (selected A pu au keep) j

theorem packed_exp (keep : A.Row→Bool) (j : FieldSlot k) (i : A.Atom j) :
    SelectedColumnParity.exponent (selected A pu au keep) (fun r=>(fixed A F val pu au).ea r j)
      (atoms A pu au j i) =
      if keep i.1 then (recordMultiplicity (A.fieldRecord j i.1) i.2:ℤ) else 0 := by
  rw [←exponent A keep j i,SelectedColumnParity.exponent,SelectedColumnParity.exponent,selected,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro r _
  change (NativeFixedLedger.reindex (A.ledger F val) (rows A pu au) (atoms A pu au)).ea
    (rows A pu au r) j (atoms A pu au j i)=_
  rw [NativeFixedLedger.ea_on,NativeFixedProblem.extend_image]
  rfl

theorem packed_mult (keep : A.Row→Bool) (j : FieldSlot k) (i : A.Atom j) :
    (packed A F val pu au keep j).m (atoms A pu au j i) =
      if keep i.1 then recordMultiplicity (A.fieldRecord j i.1) i.2 else 0 := by
  change (SelectedColumnParity.exponent (selected A pu au keep)
    (fun r=>(fixed A F val pu au).ea r j) (atoms A pu au j i)).natAbs=_
  rw [packed_exp]
  split <;> simp

theorem packed_pos (keep : A.Row→Bool) (j : FieldSlot k) (i : A.Atom j) :
    (packed A F val pu au keep j).pos (atoms A pu au j i)=true := by
  change decide (0≤SelectedColumnParity.exponent (selected A pu au keep)
    (fun r=>(fixed A F val pu au).ea r j) (atoms A pu au j i))=true
  rw [packed_exp,decide_eq_true_eq]
  split <;> positivity

theorem packed_first (keep : A.Row→Bool) (j : FieldSlot k) :
    inOrder (low (F.proposal j)) (products (F.proposal j) (gather A keep j)).1 =
      AdjoinRoot.mk (modulus (low (F.proposal j))) (packed A F val pu au keep j).tot := by
  let P := F.proposal j
  let g := modulus (low P)
  let a := fun x : MainInternalRequestLoop.Atom =>
    AdjoinRoot.mk g (C P.A * SignedCertificates.atom P.A (x.point.1:ℤ) (x.point.2:ℤ))
  have repr : inOrder (low P) (products P (gather A keep j)).1 =
      ((copies (gather A keep j)).map a).prod := by
    rw [product_first P, copies_prod a]
  rw [repr,gather_atoms]
  unfold Problem.tot SignedCertificates.total
  simp only [map_prod,map_pow]
  change _=∏ i∈(univ : Finset (A.Atom j)).map (atoms A pu au j), _
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  rw [packed_mult]
  have ae : (packed A F val pu au keep j).a (atoms A pu au j i)=(A.atomAt j i).point.1 := by
    exact NativeFixedProblem.extend_image _ _ _ _
  have be : (packed A F val pu au keep j).b (atoms A pu au j i)=(A.atomAt j i).point.2 := by
    exact NativeFixedProblem.extend_image _ _ _ _
  rw [ae,be]
  rfl

theorem packed_second (keep : A.Row→Bool) (j : FieldSlot k) :
    inOrder (low (F.proposal j)) (products (F.proposal j) (gather A keep j)).2 =
      AdjoinRoot.mk (modulus (low (F.proposal j))) (packed A F val pu au keep j).V := by
  let P := F.proposal j
  let g := modulus (low P)
  let a : MainInternalRequestLoop.Atom→AdjoinRoot g := fun (_ : MainInternalRequestLoop.Atom)=>AdjoinRoot.mk g (C P.A)
  have repr : inOrder (low P) (products P (gather A keep j)).2 =
      ((copies (gather A keep j)).map a).prod := by
    rw [product_second P, copies_prod a]
  rw [repr,gather_atoms]
  unfold Problem.V SignedCertificates.side
  simp only [map_prod,map_pow]
  change _=∏ i∈(univ : Finset (A.Atom j)).map (atoms A pu au j), _
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  simp only [packed_mult,packed_pos,Bool.not_true,Bool.false_eq_true,if_false]
  rfl

end LiteralArchiveProducts
set_option linter.hashCommand false in
#print axioms LiteralArchiveProducts.packed_first
set_option linter.hashCommand false in
#print axioms LiteralArchiveProducts.packed_second
