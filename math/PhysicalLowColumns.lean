module

public import PrintedPublicMatrixLayout
public import ProbeRootEnumeration
public import TotientLoss
public import PublicAnchorGuards
public import RetainedMatrixCompact

@[expose] public section

/-! Astra 6.2. The low-column allowance is determined before any
private row or pivot is produced. An ideal column with a nonzero bit
uses a root of the actual field polynomial modulo its rational prime. -/
noncomputable section
namespace PhysicalLowColumns
open Finset Polynomial SelectedFieldColumns SelectedColumnParity PublicDependencyLedger
open FifthSignedSourceWord (RationalKey)
open scoped Classical BigOperators

set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
variable {F : Type*} {Probe : F→Type*} [∀f,Fintype (Probe f)]
abbrev Column (F : Type*) (Probe : F→Type*) := PrintedPublicMatrixLayout.Key F RationalKey Probe

def rootKey {f : ℤ[X]} (j : F) (x : SignedCertificates.Probe f) : Column F Probe :=
  .certificate (.ideal j ⟨x.p,x.r⟩)

def rootKeys (j : F) (f : ℤ[X]) (Y : ℕ) : Finset (Column F Probe) :=
  (Icc 1 Y).biUnion (fun p=>(ProbeRootEnumeration.roots f p).toFinset.image (rootKey j))

theorem root_count (j : F) (f : ℤ[X]) (Y : ℕ) :
    (rootKeys (Probe:=Probe) j f Y).card≤f.natDegree*Y := by
  apply (card_biUnion_le ..).trans
  have each (p : ℕ) : ((ProbeRootEnumeration.roots f p).toFinset.image (rootKey (Probe:=Probe) j)).card≤f.natDegree :=
    (card_image_le).trans ((List.toFinset_card_le _).trans (ProbeRootEnumeration.length_le_degree f p))
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm] using
    (sum_le_sum (s:=Icc 1 Y) (fun p _=>each p))

variable {N : ℕ} {K : Type*} [Field K] [NumberField K] {A J : Type*}
variable (P : PublicComplete.Problem N K A J)

theorem live_root (e : A→ℤ) (z : Label) (inLabels : z∈labels P)
    (set : Prepared P) (appears : row P.I (idealWeight P z) e≠0) :
    ∃q : SignedCertificates.Probe P.f,q∈ProbeRootEnumeration.roots P.f z.1 ∧
      (⟨q.p,q.r⟩:Label)=z := by
  have used : ∃i∈P.I,idealWeight P z i≠0 := by
    by_contra! zero
    apply appears
    exact sum_eq_zero (fun i hi=>by simp [zero i hi])
  obtain ⟨i,_hi,weight⟩ := used
  have slopeOK : slope P z i := by
    by_contra no
    exact weight (by simp only [idealWeight,if_neg no])
  have fac : (normN P i).factorization z.1 ≠ 0 := by
    simpa only [idealWeight,if_pos slopeOK] using weight
  have mem : z.1∈(normN P i).primeFactors := Finsupp.mem_support_iff.mpr fac
  letI : Fact z.1.Prime := ⟨Nat.prime_of_mem_primeFactors mem⟩
  have hd : (z.1:ℤ) ∣ (P.f.scaleRoots (P.b i)).eval (P.a i) :=
    Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors mem)
  have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have eq := Polynomial.scaleRoots_eval₂_mul (p:=P.f) (Int.castRingHom (ZMod z.1)) z.2 (P.b i)
  change aeval ((P.b i:ZMod z.1)*z.2) (P.f.scaleRoots (P.b i)) =
    (P.b i:ZMod z.1)^P.f.natDegree * aeval z.2 P.f at eq
  rw [←slopeOK.2,←PublicAnchorGuards.cast_eval,zz] at eq
  have root := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ slopeOK.1)
  let q : SignedCertificates.Probe P.f := ⟨z.1,Fact.out,z.2,root⟩
  have leading : (P.f.leadingCoeff:ZMod q.p)≠0 := by
    rw [set.leading]
    exact (mem_filter.mp inLabels).2.1.1
  exact ⟨q,ProbeRootEnumeration.complete_of_leading_unit _ q leading,rfl⟩

theorem live_small (e : A→ℤ) (z : Label) (inLabels : z∈labels P) (set : Prepared P)
    (appears : row P.I (idealWeight P z) e≠0) {Y : ℕ} (sm : z.1≤Y) (j : F) :
    PrintedPublicMatrixLayout.Key.certificate (.ideal j z)∈rootKeys (Probe:=Probe) j P.f Y := by
  obtain ⟨q,mem,id⟩ := live_root P e z inLabels set appears
  have pr := ProbeRootEnumeration.prime_label _ _ _ mem
  exact mem_biUnion.mpr ⟨z.1,mem_Icc.mpr ⟨pr ▸ q.prime.one_le,sm⟩,
    mem_image.mpr ⟨q,List.mem_toFinset.mpr mem,congrArg (fun i=>PrintedPublicMatrixLayout.Key.certificate (.ideal j i)) id⟩⟩

def fieldKeys (j : F) (f : ℤ[X]) (id Y : ℕ) (bad : ℤ) : Finset (Column F Probe) :=
  rootKeys j f Y ∪ (univ : Finset (Probe j)).image (fun v=>.certificate (.probe j v)) ∪
  bad.natAbs.primeFactors.image PrintedPublicMatrixLayout.Key.normPrime ∪
  {.occurrence j,.certificate (.rational (.denominator id))}

theorem field_count (j : F) (f : ℤ[X]) (id Y : ℕ) (bad : ℤ) (guard : bad≠0) :
    (fieldKeys (Probe:=Probe) j f id Y bad).card≤f.natDegree*Y+2+Fintype.card (Probe j)+bad.natAbs.size := by
  have primeCount := (TotientLoss.primeCount bad.natAbs (Int.natAbs_pos.mpr guard)).le
  have single : ({PrintedPublicMatrixLayout.Key.occurrence j,
      .certificate (.rational (.denominator id))}:Finset (Column F Probe)).card≤2 := by
    simp
  unfold fieldKeys
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) single).trans
  apply (Nat.add_le_add_right (Nat.add_le_add (card_union_le _ _) (card_image_le.trans primeCount)) _).trans
  have probecount : ((univ : Finset (Probe j)).image (fun v=>PrintedPublicMatrixLayout.Key.certificate
      (PublicDependencyLedger.Key.probe j v)):Finset (Column F Probe)).card≤Fintype.card (Probe j) :=
    card_image_le.trans (card_univ.le)
  have roots:=root_count (Probe:=Probe) j f Y
  omega

def rationalKeys (Y : ℕ) : Finset (Column F Probe) :=
  (Icc 1 Y).image (fun p=>.certificate (.rational (.prime p))) ∪
  (Icc 1 Y).image PrintedPublicMatrixLayout.Key.normPrime ∪
  {.certificate (.rational .sign),.normSign,.privateParity}

theorem rational_count (Y : ℕ) : (rationalKeys (F:=F) (Probe:=Probe) Y).card≤1+2*Y+2 := by
  have triple : ({PrintedPublicMatrixLayout.Key.certificate (.rational .sign),.normSign,
      .privateParity}:Finset (Column F Probe)).card≤3 := by
    calc _ ≤ _ := card_insert_le _ _
         _ ≤ _ := Nat.succ_le_succ (card_insert_le _ _)
         _ = _ := by simp
  unfold rationalKeys
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) triple).trans
  apply (Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) _).trans
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  omega

def allowance (J : Finset F) (f : F→ℤ[X]) (id : F→ℕ) (Y : ℕ) (bad : F→ℤ) : Finset (Column F Probe) :=
  rationalKeys Y ∪ J.biUnion (fun j=>fieldKeys j (f j) (id j) Y (bad j))

theorem printed (J : Finset F) (f : F→ℤ[X]) (id : F→ℕ) (Y : ℕ) (bad : F→ℤ)
    (guards : ∀j∈J,bad j≠0) :
    (allowance (Probe:=Probe) J f id Y bad).card≤1+2*Y+2+
      ∑j∈J,((f j).natDegree*Y+2+Fintype.card (Probe j)+(bad j).natAbs.size) := by
  exact (card_union_le _ _).trans (Nat.add_le_add (rational_count Y)
    ((card_biUnion_le ..).trans (sum_le_sum (fun j hj=>field_count j _ _ _ _ (guards j hj)))))

end PhysicalLowColumns
