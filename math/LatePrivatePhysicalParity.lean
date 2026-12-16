module

public import LatePrivatePhysicalWord
public import LateMainSourceReturnedParity
public import LateInternalIdealParity

@[expose] public section

/-! Astra 6.2. All stored main rows have exact ideal-column balance
above the limiting base cutoff at every good prime. The statement
applies to any verified launch, including unrepresented norms. -/
noncomputable section
namespace LatePrivatePhysicalParity
open Finset Filter FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (route)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open MainPrivateScreenReports (State launchable)
open MainParentChildIncidences (tapeForm)
open LatePrivatePhysicalSearch (Coins Addresses descend run)
open LatePrivateSourceList (source Block)
open LateMainSourceFirstStep (Child address)
open LateInternalExecutedRecognition (internal)
open NativeLateMainJointLaw (Tape law accepted)
open NativeLateMainSchedule (childCeiling)
open MainWordIdealParity (word)
open FifthSourcePublicRow (publicColumn numericalColumn numericalColumn_eq columnsOfReturned)
open OriginalFieldLaw FiniteExpectation
open FifthSourceIncidence (pointSlope)
open scoped Topology Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 10500000

theorem boundary {k : ℕ} (indexed : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(n Q r : ℕ) (i : Fin 5) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ),
    LateMainSourceReturnedParity.Boundary (LatePrivateCutoffs.base k N) (childCeiling k N i) fieldBad
      (descend k N n Q r f xs fieldBad i) := by
  filter_upwards [LateMainSourceChildAddress.all indexed] with N child
  intro n Q r i f xs fieldBad v l bits W lp lo cap ret p prime above good s
  let label : Child k N i := ⟨l,(child i l).mpr ⟨lp,lo,cap⟩⟩
  let q:=address label
  have h : 2^NativeLateMainSchedule.baseBits k N<p := by
    rw [LatePrivateCutoffs.base_eq,←NativeLateMainSchedule.terminal] at above
    exact above
  have result := LateInternalIdealParity.launchParity (internal k N n Q r (tapeForm Q r f xs))
    fieldBad prime h good s N.size.size (route i) q (pointSlope l v) bits () W ret
  by_cases eq : l=p
  · subst l
    letI : NeZero p:=⟨prime.ne_zero⟩
    change word W p s=(if p=p ∧ (((pointSlope p v).val:ℕ):ZMod p)=s then 1 else 0) at result
    simpa only [ZMod.natCast_zmod_val] using result
  · change word W p s=(if l=p ∧ (((pointSlope l v).val:ℕ):ZMod p)=s then 1 else 0) at result
    simp only [eq,false_and,if_false] at result ⊢
    exact result

theorem allRows {k : ℕ} (indexed : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Rough N → ∀(n : ℕ) {G : Polynomial (ZMod 2)},
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)) (z : Tape),
    z∈(law k N (M N) (n+2) large env).support → accepted (N:=N) base.form z →
    ∀(a : ℕ) (st : State a),launchable N st → ∀fieldBad : ℤ,
    ∀(bits : Addresses k N z.1.1 z.1.2 st.factors) (words : PrivateWordProduct.Records),
    let f:=base.form z.1.1 z.1.2
    let F:=tapeForm z.1.1 z.1.2 f z.2
    F (Fin.last (n+2))∣fieldBad →
    run k N n z.1.1 z.1.2 f z.2 fieldBad st.factors bits=.row words →
    ∀record∈words,∀p : ℕ,p.Prime → LatePrivateCutoffs.base k N<p → ¬(p:ℤ)∣fieldBad →
      (∀s : ZMod p,publicColumn F record.2 p s=0) ∧
      (record.2.map (fun atom=>((FieldIncidences.norm F atom.point).factorization p:ZMod 2))).sum=0 := by
  filter_upwards [boundary indexed,LatePrivatePhysicalWord.actual indexed] with N prices support
  intro nz rough n G base large env z hz ok a st ready fieldBad bits words f F lead ret
    record atLog p prime high good
  let Q:=z.1.1
  let r:=z.1.2
  let ds:=descend k N n Q r f z.2 fieldBad
  have norm a (ha : a∈record.2) := ((support rough n base large env z hz ok _ st ready fieldBad bits words ret).2.2.2
    record atLog a ha).1
  obtain ⟨_,coin,hit⟩:=LatePrivateSourceList.trace (Block k N Q r (Coins k N Q r))
    (source k N n Q r f z.2 fieldBad ds) st.factors bits ret record atLog
  let i:=PrivateFactorSearchLoop.slot N record.1.1
  have parity := LateMainSourceReturnedParity.actual i record.1.1 Q r f z.2 fieldBad (ds i)
    (prices n Q r i f z.2 fieldBad) coin record.2 hit
  exact columnsOfReturned F record.2 fieldBad prime good lead norm
    (fun s=>(numericalColumn_eq F record.2 p s norm).trans (parity p prime high good s))

end LatePrivatePhysicalParity
set_option linter.hashCommand false in
#print axioms LatePrivatePhysicalParity.allRows
