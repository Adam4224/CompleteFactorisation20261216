module

public import LatePublicSparseErasure

@[expose] public section

/-! Astra 6.2. The fair public seed tape is typed by the sizes of the
literal row and occupied-column lists. It has no branch on the semantic
validity of the rows or the separating power of the returned probes. -/
noncomputable section
namespace LatePublicSparseTape
open LatePublicSparseErasure SparseSolverField SparseSequentialProducts
open NativeMixedLedger NativeObservedArchive NativeSparseReady PhysicalPublicContinuation PhysicalNativeGate
open MainPrivatePostQuota MainPrivateEpochProbability
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4096

variable {u v s n : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) s) (L : Hist u v n) (w : PivotRows s)

def columns := (keys (RetainedColumnCodes.code F.probeCount) (table F L w)).length

abbrev Bits := Seed.Tape (width (rowCount L w)) (Fin (rowCount L w)) (Fin (columns F L w))

abbrev Coins := KalaiExactCoin.Word (Nat.clog 2 (8*LatePrivateColumnBudget.pages F idx)) × Bits F L w

def compute (t : Coins idx F L w) : Option (List (ℕ × ZMod 2)) :=
  replay idx F L w t.1 (coordinates t.2.1.1) (coordinates t.2.1.2)
    (coordinates t.2.2.1) (coordinates t.2.2.2)

def align {r c k r' c' k' : ℕ} (hr : r=r') (hc : c=c') (hk : k=k') :
    Seed.Tape k (Fin r) (Fin c) ≃ Seed.Tape k' (Fin r') (Fin c') := by
  subst r'
  subst c'
  subst k'
  exact Equiv.refl _

private theorem aligned {r c k r' c' k' : ℕ} (hr : r=r') (hc : c=c') (hk : k=k')
    (mark : KalaiExactCoin.Word (Nat.clog 2 (8*LatePrivateColumnBudget.pages F idx)))
    (t : Seed.Tape k (Fin r) (Fin c)) :
    let tt := align hr hc hk t
    replay idx F L w mark (coordinates tt.1.1) (coordinates tt.1.2)
        (coordinates tt.2.1) (coordinates tt.2.2) =
      replay idx F L w mark (coordinates t.1.1) (coordinates t.1.2)
        (coordinates t.2.1) (coordinates t.2.2) := by
  subst r'
  subst c'
  subst k'
  rfl

variable (G : NativeMixedPrepared.Family.Guards F)
variable (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
variable (h : LateCertifiedMatrix.Valid idx F L w)

def fairEquiv : (LateCertifiedMatrix.native idx F G T use L w h).Tape ≃ Coins idx F L w := by
  let D := codedData F L w G h.pu h.au h.rows
  have rows : D.rawRows.length=rowCount L w := by
    simp only [RetainedSparseAssembly.Data.rawRows,RetainedMatrixCompact.rowList,rowCount,List.length_append,List.length_map]
    change L.retained.length+(w.map (Prod.fst ∘ Prod.fst)).length=L.retained.length+w.length
    rw [List.length_map]
  have cols : D.liveKeys.length=columns F L w := by
    change (keys (RetainedColumnCodes.code F.probeCount) D.flagTable).length=_
    exact congrArg (fun table => (keys (RetainedColumnCodes.code F.probeCount) table).length)
      (table_exact idx F L w G h).symm
  have wid : width (Fintype.card D.compact.Rows)=width (rowCount L w) :=
    congrArg width ((Fintype.card_fin D.rawRows.length).trans rows)
  exact (Equiv.refl _).prodCongr (align rows cols wid)

theorem compute_payload (t : (LateCertifiedMatrix.native idx F G T use L w h).Tape) :
    compute idx F L w (fairEquiv idx F L w G T use h t) =
      ((LateCertifiedMatrix.native idx F G T use L w h).run t).output.map
        (selectedPayload (codedData F L w G h.pu h.au h.rows)) := by
  rw [←native_payload idx F L w G T use h t]
  unfold compute fairEquiv
  exact aligned idx F L w _ _ _ t.1 t.2

include h in
theorem success_probability :
    PrivateVirtualUniform.prob (fun t : Coins idx F L w => compute idx F L w t≠none) =
    PhysicalPublicAction.mass (LateCertifiedMatrix.action idx F G T use L w) ReplySuccess := by
  rw [LateCertifiedMatrix.action, PhysicalPublicAction.reached h]
  change _ = PrivateVirtualUniform.prob
    (fun t : (LateCertifiedMatrix.native idx F G T use L w h).Tape =>
      ReplySuccess ((LateCertifiedMatrix.native idx F G T use L w h).run t))
  rw [← PrivateVirtualUniform.prob_equiv (fairEquiv idx F L w G T use h)]
  apply congrArg PrivateVirtualUniform.prob
  funext t
  rw [compute_payload idx F L w G T use h,←native_payload idx F L w G T use h]
  exact propext (native_success idx F L w G T use h t)

end LatePublicSparseTape
set_option linter.hashCommand false in
#print axioms LatePublicSparseTape.compute_payload
