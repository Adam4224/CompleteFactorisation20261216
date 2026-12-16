module

public import LiteralArchiveRational
public import LiteralPublicFactorJoin

@[expose] public section

/-! Astra 6.2. Compute every public field contribution on the actual retained
words and literal normalized polynomial. The test for square-class
separation appears only in the proof of agreement. -/
namespace LiteralArchiveSquare
open LiteralPublicOrder LiteralPhysicalFieldData LiteralArchiveSelection LiteralArchiveProducts
open NativeMixedLedger NativeFixedLedger NativeMixedPrepared NativeInitializedField
open PublicDependencyLedger PublicComplete MainInternalChildLoop KalaiCompositeHalving
open Polynomial Finset
open scoped BigOperators NumberField Classical Polynomial
set_option maxHeartbeats 7600000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 4096

variable {N raw k : ℕ}
variable (A : Archive raw k) (F : Family N k)

def fieldRows (ids : List A.Row) (j : FieldSlot k) : Outcome N (ZMod N) :=
  let P := F.proposal j
  let uv := products P (ids.flatMap (A.fieldRecord j))
  LiteralPublicFieldRoot.answer (low P) uv.1 uv.2 ((P.A : ZMod N)*P.m)

def field (keep : A.Row→Bool) (j : FieldSlot k) : Outcome N (ZMod N) :=
  fieldRows A F (picked A keep) j

def itinerary (k : ℕ) : List (FieldSlot k) := none::(List.finRange k).map some

theorem itinerary_mem (j : FieldSlot k) : j∈itinerary k := by
  cases j <;> simp [itinerary]

theorem itinerary_nodup (k : ℕ) : (itinerary k).Nodup := by
  rw [itinerary,List.nodup_cons]
  refine ⟨?_,(List.nodup_finRange _).map (fun _ _ h=>Option.some.inj h)⟩
  simp

def multiplyFieldsRows (ids : List A.Row) : List (FieldSlot k)→ZMod N→Outcome N (ZMod N)
  | [], z => .row z
  | j::js,z =>
    match fieldRows A F ids j with
    | .failed => .failed
    | .factor d hd => .factor d hd
    | .row x => multiplyFieldsRows ids js (z*x)

def multiplyFields (keep : A.Row→Bool) (js : List (FieldSlot k)) (z : ZMod N) :
    Outcome N (ZMod N) := multiplyFieldsRows A F (picked A keep) js z

def runRows (ids : List A.Row) : Outcome N (ZMod N) :=
  let entries := ids.flatMap (fun r=>NativePhysicalExponents.entries (slotID (A.origin r)) (A.record r))
  match LiteralPublicRationalEval.run F.keyResidue entries with
  | .failed => .failed
  | .factor d hd => .factor d hd
  | .row a => multiplyFieldsRows A F ids (itinerary k) a

def run (keep : A.Row→Bool) : Outcome N (ZMod N) := runRows A F (picked A keep)

theorem run_eq (keep : A.Row→Bool) :
    run A F keep =
      match LiteralPublicRationalEval.run F.keyResidue (rationalTerms A keep) with
      | .failed => .failed
      | .factor d hd => .factor d hd
      | .row a => multiplyFields A F keep (itinerary k) a := rfl

theorem multiplyFields_step (keep : A.Row→Bool) (j : FieldSlot k) (js : List (FieldSlot k)) (z : ZMod N) :
    multiplyFields A F keep (j::js) z =
      match field A F keep j with
      | .failed => .failed
      | .factor d hd => .factor d hd
      | .row a => multiplyFields A F keep js (z*a) := rfl

theorem multiplyFields_agrees (keep : A.Row→Bool) (js : List (FieldSlot k))
    (old : FieldSlot k→ZMod N)
    (each : ∀ j∈js, ∃ now,field A F keep j=.row now ∧ sameSign now (old j))
    (a : ZMod N) :
    ∃ z,multiplyFields A F keep js a=.row z ∧ sameSign z (a*(js.map old).prod) := by
  induction js generalizing a with
  | nil => exact ⟨a,rfl,Or.inl (by simp)⟩
  | cons j js ih =>
    obtain ⟨now,ret,sign⟩ := each j (List.mem_cons_self)
    obtain ⟨z,rec,h⟩ := ih (fun j hj=>each j (List.mem_cons_of_mem _ hj)) (a*now)
    refine ⟨z,?_,?_⟩
    · rw [multiplyFields_step,ret]; exact rec
    · rcases h with h|h <;> rcases sign with e|e <;>
        simp only [List.map_cons,List.prod_cons,←mul_assoc,sameSign] <;>
        rw [h,e] <;> simp

variable [NeZero N] [Nontrivial (ZMod N)]
variable (val : Fin raw→ZMod N)
variable (pu : (A.privateRows.map Prod.fst).Nodup)
variable (au : (A.pivotRows.map (Prod.fst ∘ Prod.fst)).Nodup)

theorem field_agrees (keep : A.Row→Bool) (j : FieldSlot k)
    (ok : Valid (packed A F val pu au keep j)) (old : ZMod N)
    (ret : PublicComplete.answer (packed A F val pu au keep j)=some old) :
    ∃ now,field A F keep j=.row now ∧ sameSign now old := by
  let P := F.proposal j
  let U := packed A F val pu au keep j
  let uv := products P (gather A keep j)
  have ptotal : AdjoinRoot.mk (modulus (low P)) (value uv.1) =
      AdjoinRoot.mk (modulus (low P)) U.tot := packed_first A F val pu au keep j
  have pv : AdjoinRoot.mk (modulus (low P)) (value uv.2) =
      AdjoinRoot.mk (modulus (low P)) U.V := packed_second A F val pu au keep j
  have g : U.g=P.g := P.minpoly_beta
  have clock : modulus (low P)=U.g := (modulus_eq P).trans g.symm
  have ir : Irreducible (BinaryFieldTargets.bin U.g) := by
    rw [BinaryFieldTargets.fieldReduction U.base U.G U.c U.f U.g U.A ok.perturbed ok.leading ok.odd ok.scaled]
    exact ok.binary
  have binaryUnit := BinaryFieldTargets.unitTarget U.I U.hg ir ok.degree U.A U.a U.b U.m
    (ok.odd.trans_ne one_ne_zero) ok.primitive
  have vu : IsUnit (aeval U.point U.V) := by
    rw [RowComposition.sideAtInput _ _ _ _ _ _ _ U.Au U.x ok.au ok.atomUnits]
    exact Units.isUnit _
  have wid : uv.1.length=(low P).length := by
    change (product (low P) _).length=(low P).length
    apply product_width
    rw [width]
    omega
  have pa : AdjoinRoot.mk U.g (value uv.1)=AdjoinRoot.mk U.g U.tot := by
    apply AdjoinRoot.mk_eq_mk.mpr
    rw [←clock]
    exact AdjoinRoot.mk_eq_mk.mp ptotal
  have va : AdjoinRoot.mk U.g (value uv.2)=AdjoinRoot.mk U.g U.V := by
    apply AdjoinRoot.mk_eq_mk.mpr
    rw [←clock]
    exact AdjoinRoot.mk_eq_mk.mp pv
  exact LiteralPublicFieldRoot.answer_reference U.hg ir ok.degree (low P) uv.1 uv.2 U.point U.tot U.V
    clock wid pa va ok.root ok.derivativeUnit vu binaryUnit old ret

theorem native (G : Family.Guards F)
    (data : ∀r,NativeMixedPrepared.Archive.RowData A F r (A.target val r))
    (keep : A.Row→Bool)
    (ok : (fixed A F val pu au).check (selected A pu au keep)=true)
    (setup : ∀j∈(fixed A F val pu au).fields,SelectedFieldColumns.Prepared ((fixed A F val pu au).field j))
    (use : ∀j∈(fixed A F val pu au).fields,
      SignedCertificates.Usable ((fixed A F val pu au).field j).beta ((fixed A F val pu au).field j).f
       ((fixed A F val pu au).field j).A ((fixed A F val pu au).field j).keep
       ((fixed A F val pu au).field j).probes) :
    ∃ w,run A F keep=.row w ∧ sameSign w ((fixed A F val pu au).candidate (selected A pu au keep)) := by
  let D := fixed A F val pu au
  let S := selected A pu au keep
  let rational : ZMod N := ((∏ b∈D.base,D.rat b^((∑ r∈S,D.er r b)/2):(ZMod N)ˣ):ZMod N)
  let old := fun j=>(PublicComplete.answer (D.packed S j)).getD 0
  have fieldMem (j : FieldSlot k) : j∈D.fields := mem_univ _
  obtain ⟨_,_,all⟩ := D.certified S ok setup use
  have each (j : FieldSlot k) (_ : j∈itinerary k) :
      ∃ z,field A F keep j=.row z ∧ sameSign z (old j) := by
    have returned := (all j (fieldMem j)).1
    have cert : Valid (D.packed S j) :=
      SelectedFieldColumns.valid (D.field j) (setup j (fieldMem j)) (use j (fieldMem j)) S (fun r=>D.ea r j)
        (fun l hl=>(D.selected S ok).2 _ (D.idealKey (fieldMem j) hl))
        (fun p=>(D.selected S ok).2 _ (D.probeKey (fieldMem j) p))
    have out : PublicComplete.answer (D.packed S j)=some (old j) := by
      change PublicComplete.answer (D.packed S j)=some ((PublicComplete.answer (D.packed S j)).getD 0)
      cases eq : PublicComplete.answer (D.packed S j) with
      | none => simp [eq] at returned
      | some c => simp
    exact field_agrees A F val pu au keep j cert (old j) out
  obtain ⟨w,ret,sign⟩ := multiplyFields_agrees A F keep (itinerary k) old each rational
  have product : ((itinerary k).map old).prod=∏ j∈D.fields,old j := by
    have en : (itinerary k).toFinset=D.fields := by
      ext j
      exact iff_of_true (List.mem_toFinset.mpr (itinerary_mem j)) (fieldMem j)
    rw [←en,List.prod_toFinset _ (itinerary_nodup k)]
  refine ⟨w,?_,?_⟩
  · rw [run_eq,LiteralArchiveRational.native A F val pu au G data keep ok]; exact ret
  · rw [product] at sign
    exact sign

end LiteralArchiveSquare
set_option linter.hashCommand false in
#print axioms LiteralArchiveSquare.native
