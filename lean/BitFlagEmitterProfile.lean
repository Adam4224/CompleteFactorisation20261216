module

public import BitFlagEmitBudget

@[expose] public section

/-! Astra 6.2. An explicit local bit bound for the complete weighted flag
emitter, including zero weights and discarded ideal labels. -/
namespace BitFlagEmitterProfile
open BitFlagRowData BitFlagEmitBudget BitFlagLocalCosts
open BitFlagEmission (Run join relabel forget)
open NativeMixedLedger (Family FieldSlot slotID)
open NativePrintedExtras (MatrixKey)
open PrivateWordProduct (Records)
set_option autoImplicit false
set_option maxHeartbeats 2800000

def outputCount (n p : ℕ) := n*(n*(n+2))+n*(n*n)+p+n*(n*n)+3

def tailCost (A d n w : ℕ) := n*BitFlagSignPrice.occFee A n w+1+BitFlagSignPrice.cap A d n w+
  BitFlagAtom.wordBill A (n.size+n.size+w+1)+10

def cap (A d n p w : ℕ) := rationalCap A n w+(idealCap A n w+(n*(n*n)*(6+4)+1))+
  (p*(BitFlagProbePrice.rowCap A n w+6+4)+1)+normCap A n w+tailCost A d n w+
  3*outputCount n p+36

theorem five {α : Type} (a b c d e : Run (List α)) :
    (join [a,b,c,d,e]).2≤a.2+b.2+c.2+d.2+e.2+
      3*(a.1.length+b.1.length+c.1.length+d.1.length+e.1.length)+36 := by
  have h := BitFlagEmission.join_price [a,b,c,d,e]
  simp only [BitFlagLists.sumPrice,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  omega

theorem actual {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) (priv : Bool) (n w : ℕ)
    (one : 1≤w) (size : rs.length≤n) (words : Words rs n w) (bad : (F.bad j).natAbs.size≤w)
    (primes : ∀i : F.Probe j,(F.probes j i).p.size≤w)
    (coeff : (BitFlagHeight.coefficient (F.proposal j).form).size≤w) (xy : (BitFlagSignCost.maxCoord rs).size≤w) :
    (BitFlagEmission.emit A F j rs priv).2≤cap A (F.level j+2) n (F.probeCount j) w ∧
    (BitFlagEmission.emit A F j rs priv).1.length≤outputCount n (F.probeCount j) := by
  let rt := fun z : BitFlagEntries.Rat=>((.certificate (.rational z.1),z.2):MatrixKey F×ZMod 2)
  let it := fun z : BitFlagIdeal.Label=>((.certificate (.ideal j z.1),z.2):MatrixKey F×ZMod 2)
  let nt := fun z : ℕ×ℕ=>((.normPrime z.1,z.2):MatrixKey F×ZMod 2)
  let a := relabel (forget (BitFlagEntries.rational A (slotID j) rs)) rt (fun z=>BitFlagAtom.wordBill A z.2.natAbs.size)
  let b := relabel (forget (BitFlagEmission.ideal A (F.bad j) rs)) it (fun _=>6)
  let c := forget (BitFlagProbe.entries A F j rs)
  let d := relabel (forget (BitFlagEntries.norm A rs)) nt (fun z=>BitFlagAtom.wordBill A z.2.size)
  let occ := BitFlagSummary.occurrences A rs
  let sign := BitFlagSignCost.sign (F.proposal j).form A occ.value rs
  let lines : List (MatrixKey F×ZMod 2) := [(.occurrence j,occ.value),(.normSign,sign.1),(.privateParity,if priv then 1 else 0)]
  let e := (lines,occ.work+sign.2+BitFlagAtom.wordBill A (max occ.value.size sign.1.size)+10)
  have small r h := And.intro (words r h).2.1 (words r h).1
  have wa : a.2≤rationalCap A n w := rational A _ _ _ _ _ one size words
  have ib : (BitFlagEmission.ideal A (F.bad j) rs).value.length≤n*(n*n) := by
    rw [(BitFlagEmission.ideal A (F.bad j) rs).agrees]
    exact ideal_length _ _ _ _ size words
  have wb : b.2≤ idealCap A n w+(n*(n*n)*(6+4)+1) :=
    relabel_cost _ _ _ _ _ _ (ideal A _ rs n w bad size words) ib (fun _ _=>le_rfl)
  have wc : c.2≤F.probeCount j*(BitFlagProbePrice.rowCap A n w+6+4)+1 :=
    BitFlagProbePrice.actual A F j rs n w size primes (fun r hr=>⟨(small r hr).1,(small r hr).2,
      fun v hv=>⟨((words r hr).2.2 v hv).1.2.1,((words r hr).2.2 v hv).1.2.2.1⟩⟩)
  have wd : d.2≤normCap A n w := norm A n w rs nt size words
  have bound := BitFlagSignPrice.occ_size rs n w size small
  have oc : occ.value.size≤n.size+n.size+w+1 := (congrArg Nat.size occ.agrees).le.trans bound
  have sc : sign.1.size≤n.size+n.size+w+1 :=
    (congrArg Nat.size (BitFlagSignCost.value F j A occ.value rs)).le.trans ((Nat.size_le_size (sum_sign F j rs)).trans bound)
  have os : occ.work≤n*BitFlagSignPrice.occFee A n w+1 := BitFlagSignPrice.occurrence A n w rs size small
  have ss : sign.2≤BitFlagSignPrice.cap A (F.level j+2) n w := by
    change (BitFlagSignCost.sign _ A occ.value rs).2≤_
    rw [occ.agrees]
    exact BitFlagSignPrice.actual _ A n w rs size small coeff xy
  have we : e.2≤tailCost A (F.level j+2) n w := Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add os ss) (bit_word_mono le_rfl (max_le oc sc))) 10
  have la : a.1.length≤n*(n*(n+2)) := by
    simp only [a,BitFlagEmission.relabel_value,List.length_map,forget,BitFlagEntries.rational_value]
    exact rational_length _ rs n w size words
  have lb : b.1.length≤n*(n*n) := by simpa only [b,BitFlagEmission.relabel_value,List.length_map,forget] using ib
  have lc : c.1.length=F.probeCount j := by simp only [c,forget,BitFlagProbe.entries_eq,LiteralPublicFlags.probeEntries,List.length_ofFn]
  have ld : d.1.length≤n*(n*n) := by
    simp only [d,BitFlagEmission.relabel_value,List.length_map,forget,BitFlagEntries.norm_value]
    exact norm_length rs n w size words
  have le' : e.1.length=3 := rfl
  have count : a.1.length+b.1.length+c.1.length+d.1.length+e.1.length≤outputCount n (F.probeCount j) := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add la lb) lc.le) ld) le'.le
  change (join [a,b,c,d,e]).2≤_ ∧ (join [a,b,c,d,e]).1.length≤_
  constructor
  · apply (five a b c d e).trans
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add wa wb) wc) wd) we)
      (Nat.mul_le_mul_left 3 count)) 36
  · simpa only [BitFlagEmission.join_value,List.map_cons,List.map_nil,List.flatten_cons,
      List.flatten_nil,List.length_append,List.length_nil,add_zero,Nat.add_assoc] using count

end BitFlagEmitterProfile
set_option linter.hashCommand false in
#print axioms BitFlagEmitterProfile.actual
