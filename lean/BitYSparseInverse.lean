module

public import BitYSparseInverseWord

@[expose] public section

/-! Packed inverse with exact charged zero detection, powering and gather. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseScalarSlotTrace (powerRun mulModRun inverseRun isZeroRun gather)
open BitSparsePaidFold (inv)
open BitSparseCorePrice (unpack)
def inverseBody : T :=
  .app (.lam productSave)
    (walk invBody (.mk (.snd (.fst .arg)) (.fst (.fst .arg)))
      (unpackCode (.fst (.fst .arg)) (.snd .arg)))
def inverseCode (w f a : T) := walk inverseBody (.mk w f) a
def inverseCost (w : ℕ) :=
  let B := 92*(w+1)^3
  unpackCost w+invWordCost w B+gatherCost w B+5*tick B

theorem inverse_counted {a : Packed w} (wp : 0<w) (hf : f.length≤w+1)
    (h : RW f x) (ha : RPacked w a y)
    (ew : Within p ρ (num w) i) (ef : Within q ρ x j) (ea : Within r ρ y k) :
    ∃ t,Within (inverseCode p q r) ρ (paid t (inv f wp hf a).work)
      (i+j+k+inverseCost w) ∧ RPacked w (inv f wp hf a).value t := by
  let B := 92*(w+1)^3
  let d := inverseRun f w (SparseBitField.ofBlock (unpack a))
  let s := gather w d.1
  have ok : d.2+s.2+8*(w+1)≤B := (inv f wp hf a).fits
  have hw : w≤B := by omega
  have hd : d.2≤B := by omega
  let args := T.pair (.pair (num w) x) y
  let env := push args inverseBody ρ
  have width : Within (.fst (.fst .arg)) env (num w) 4 := Within.arg.left.left
  obtain ⟨a',e1,h1⟩ := unpack_eval ha width Within.arg.right
  obtain ⟨v,ed,hv⟩ := inv_word h h1 wp hw hd env
  have word : Within (.snd (.fst .arg)) env x 4 := Within.arg.left.right
  have ev := Within.lam.app ((word.mk width).mk e1) ed
  let vt := T.pair v (num d.2)
  let le := push vt productSave env
  have cap := idx 1 args (env:=le) rfl
  obtain ⟨r,er,hr⟩ := gather_eval hv hw (show s.2+4*w≤B by omega) cap.left.left Within.arg.left
  let out := push (paid r (s.2+4*w)) productOut le
  have cost := idx 1 vt (env:=out) rfl
  have subtotal := plusB cost.right Within.arg.right.left (show d.2+(s.2+4*w)≤B by omega)
  have four := times_eval (Within.literal (y:=num 4)) (idx 2 args (env:=out) rfl).left.left
  have adj := plusB four .literal (show 4*w+8≤B by omega)
  have bill := plusB subtotal adj (show d.2+(s.2+4*w)+(4*w+8)≤B by omega)
  rw [show d.2+(s.2+4*w)+(4*w+8)=(inv f wp hf a).work by
    change _=d.2+s.2+8*(w+1)
    omega] at bill
  have run := Within.lam.app ((ew.mk ef).mk ea) (Within.lam.app ev
    (Within.lam.app er (paid_eval Within.arg.left bill)))
  refine ⟨r,run.mono ?_,hr⟩
  have := Nat.size_le_size hw
  rw [show Nat.size 4=3 by decide]
  change _ ≤ i+j+k+(unpackCost w+invWordCost w B+gatherCost w B+5*tick B)
  unfold tick
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.inverse_counted
