module

public import BitTapePrivateFactorData
public import BitYSourceTest
public import BitTapePrivateSourceWidths

@[expose] public section

/-! Local multiplicity, unit and residue test for a successful
ordered list of prime calls. All retained widths refer to the concrete
serialized word, so a separate meter is unnecessary. -/
noncomputable section
namespace BitTape.Private.FactorScan
open BitXCode (T num)
open TreeIO (width frame)
open BitYCost (Call Within)
open BitFlagScan (Meter atom record walk)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open SmallPart (Factors)
open BitYPrivate (listTree)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option autoImplicit false

theorem count_pairs (p : Pe) : (BitFlagScan.pair p).bits ≤ width (Log.pointTree p) := by
  change (p.1.size+1)+(p.2.size+1)+1 ≤ width (.pair (num p.1) (num p.2))
  rw [TreeIO.pair_width]
  have := Source.num_lower p.1
  have := Source.num_lower p.2
  omega

theorem count_walk {A : Type} (m : A→Meter) (enc : A→T)
    (law : ∀ a,(m a).bits ≤ width (enc a)) (xs : List A) :
    (walk m xs).bits ≤ width (listTree enc xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (m a).bits + (walk m xs).bits + 1 ≤ width (.pair (enc a) (listTree enc xs))
    rw [TreeIO.pair_width]
    have := law a
    omega

theorem count_atom (x : Atom) : (atom x).bits ≤ width (Log.atomTree x) := by
  change (BitFlagScan.pair x.point).bits+
      ((walk BitFlagScan.pair x.algebraic).bits+(walk BitFlagScan.pair x.rational).bits+1)+1 ≤ _
  have point := count_pairs x.point
  have a := count_walk _ _ count_pairs x.algebraic
  have b := count_walk _ _ count_pairs x.rational
  simp only [Log.atomTree,TreeIO.pair_width,TreeIO.nil_width,Log.factorsTree]
  omega

theorem count_record (r : Pe × Word) : (record r).bits ≤ width (Log.recordTree r) := by
  change r.1.2.size+1+(walk atom r.2).bits+1 ≤
    width (.pair (.pair (num r.1.1) (num r.1.2)) (listTree Log.atomTree r.2))
  have := Source.num_lower r.1.2
  have := count_walk _ _ count_atom r.2
  simp only [TreeIO.pair_width];omega

theorem volume (rs : Records) : BitYSparse.volume rs ≤ width (Log.recordsTree rs) :=
  count_walk _ _ count_record rs

def testInput (N Q r a : ℕ) (rs : Records) :=
  T.pair (num N) (.pair (num Q) (.pair (num r) (.pair (num a) (Log.recordsTree rs))))
def testBody := BitYSource.check T.arg.fst T.arg.snd.fst T.arg.snd.snd.fst
    T.arg.snd.snd.snd.fst T.arg.snd.snd.snd.snd
def testCode := T.pair testBody .nil
def testPrice (N Q r a W : ℕ) := (N.size+Q.size+r.size+a.size+W+2)^BitYSource.exponent+50

theorem test_call {N Q r a W : ℕ} {rs : Records} {fs : Factors}
    (pos : 0<N) (labels : rs.map Prod.fst=fs) (small : width (Log.recordsTree rs) ≤ W) :
    Call testCode (testInput N Q r a rs) (.bit (BitPrivateRowVerify.passes N Q r a fs rs))
      (testPrice N Q r a W) := by
  apply Call.body
  have seen : Within .arg (frame testBody (testInput N Q r a rs) .nil)
      (testInput N Q r a rs) 2 := Within.arg
  have same : BitPrivateRowVerify.passes N Q r a fs rs=BitYSource.test N Q r a rs := by
    simp only [BitPrivateRowVerify.passes,labels,ite_true,BitYSource.test]
  rw [same]
  have f := BitYSource.check_run pos (Log.records_repr rs) seen.left seen.right.left
    seen.right.right.left seen.right.right.right.left seen.right.right.right.right
  have z := Nat.pow_le_pow_left (show N.size+Q.size+r.size+a.size+BitYSparse.volume rs+2 ≤
      N.size+Q.size+r.size+a.size+W+2 by have := volume rs;omega) BitYSource.exponent
  exact f.mono (by unfold BitYSource.checkFee testPrice;omega)

end BitTape.Private.FactorScan
#print axioms BitTape.Private.FactorScan.test_call
