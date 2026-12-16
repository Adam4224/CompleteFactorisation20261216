module

public import PhysicalColumnBudget
public import NativeFixedLedger
public import PhysicalPivotCoverage
public import AuxiliaryReturnedFactors

@[expose] public section

/-! Astra 6.2. A rational key in a real retained exponent row has
an occurrence in that row. A high private rational prime is demanded
by the stopped log; the sole high prime in a pivot is its request. -/
noncomputable section
namespace PhysicalRationalRoom
open Finset PrintedPublicMatrixLayout NativeMixedLedger NativeFixedLedger NativePhysicalExponents
open FifthSignedSourceWord MainInternalRequestLoop PrivateWordProduct RetainedPivotQueue
open KalaiAdaptiveTranscript PhysicalPivotPool
open scoped Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000

private theorem emitted (xs : List (RationalKey×ℤ)) (key : RationalKey)
    (nonzero : exponentVector xs key≠0) : ∃e,(key,e)∈xs := by
  by_contra! missing
  apply nonzero
  clear nonzero
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have diff : t.1≠key := by rintro rfl;exact missing t.2 (List.mem_cons_self)
    have tail (e : ℤ) : (key,e)∉xs := fun h=>missing e (List.mem_cons_of_mem _ h)
    simp only [exponentVector,Finsupp.add_apply,Finsupp.single_apply,if_neg diff,zero_add,ih tail]

private theorem occurrence (id : ℕ) (ws : Records) (key : RationalKey) (e : ℤ)
    (member : (key,e)∈entries id ws) :
    ∃w∈ws,∃a∈w.2,∃z∈correction id a,z.1=key := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    rcases List.mem_append.mp member with head|tail
    · obtain ⟨zs,hzs,hmem⟩ := List.mem_flatten.mp head
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hzs
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp hmem
      exact ⟨w,List.mem_cons_self ..,a,ha,z,hz,congrArg Prod.fst eq⟩
    · obtain ⟨u,hu,a,ha,z,hz,eq⟩ := ih tail
      exact ⟨u,List.mem_cons_of_mem _ hu,a,ha,z,hz,eq⟩

theorem prime_in_word (id p : ℕ) (ws : Records) (nz : (sparse id ws (.prime p):ZMod 2)≠0) :
    ∃w∈ws,∃a∈w.2,∃e,(p,e)∈a.rational := by
  have nz' : sparse id ws (.prime p)≠0 := by intro h;exact nz (by rw [h,Int.cast_zero])
  obtain ⟨e,he⟩ := emitted _ _ nz'
  obtain ⟨w,hw,a,ha,z,hz,eq⟩ := occurrence id ws _ e he
  rcases z with ⟨k,x⟩
  change k=.prime p at eq
  subst k
  simp only [correction,List.mem_cons,Prod.mk.injEq,List.mem_map] at hz
  rcases hz with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨⟨q,t⟩,hqt,eq⟩
  · cases bad
  · cases bad
  · have same : q=p := RationalKey.prime.inj eq.1
    exact ⟨w,hw,a,ha,t,same ▸ hqt⟩

theorem denominator_in_field (id k : ℕ) (ws : Records) (nz : (sparse id ws (.denominator k):ZMod 2)≠0) :
    id=k := by
  have nz' : sparse id ws (.denominator k)≠0 := by intro h;exact nz (by rw [h,Int.cast_zero])
  obtain ⟨e,he⟩ := emitted _ _ nz'
  obtain ⟨_,_,a,_,z,hz,eq⟩ := occurrence id ws _ e he
  rcases z with ⟨key,x⟩
  change key=.denominator k at eq
  subst key
  simp only [correction,List.mem_cons,Prod.mk.injEq,List.mem_map] at hz
  rcases hz with ⟨bad,_⟩ | ⟨eq,_⟩ | ⟨_,_,bad,_⟩
  · cases bad
  · exact (RationalKey.denominator.inj eq).symm
  · cases bad

section Actual
variable {N raw k : ℕ} {Obs Result : Type*} {L : Log Obs Records Result raw}
variable (D : Fin k → FieldData) (fields : List (Fin k)) (book : Book D N L)
variable {ws : List ((ℕ×ℕ)×(Fin k×Word))} (returned : execute D N fields L book=.row ws)
variable (lead : ∀f∈fields,(D f).form (Fin.last (D f).degree)∣(D f).bad)

def archive (L : Log Obs Records Result raw) (ws : List ((ℕ×ℕ)×(Fin k×Word))) : Archive raw k :=
  ⟨L.retained,ws⟩

include returned lead in
theorem prime (valid : ∀r∈L.retained,∀w∈r.2,PrivatePhysicalColumns.coveredRational N w.2)
    (r : (archive L ws).Row) (p : ℕ) (nz : ((archive L ws).sparse r (.prime p):ZMod 2)≠0) :
    1≤p ∧ (p≤2^FifthWindowCase.baseBits N ∨ p∈demanded N L) := by
  cases r with
  | inl r =>
    let privateRow:=L.retained.get r
    have mem : privateRow∈L.retained := List.get_mem _ ⟨_,r.isLt⟩
    obtain ⟨w,hw,a,ha,e,he⟩ := prime_in_word _ p privateRow.2 nz
    have known := valid privateRow mem w hw a ha (p,e) he
    refine ⟨known.1.one_le,?_⟩
    by_cases small : p≤2^FifthWindowCase.baseBits N
    · exact Or.inl small
    · exact Or.inr ((demand_iff N L p).mpr ⟨lt_of_not_ge small,privateRow,mem,w,hw,a,ha,e,he⟩)
  | inr r =>
    let pivot:=ws.get r
    have mem : pivot∈ws := List.get_mem _ ⟨_,r.isLt⟩
    obtain ⟨one,needed,_,_,_⟩ := actualSource D fields L book returned mem
    have once : pivot.1.2=1 := one
    let W:=pivot.2.2
    let id:=slotID (some pivot.2.1)
    have same : (archive L ws).sparse (.inr r) (.prime p)=
        exponentVector ((W.map (correction id)).flatten) (.prime p) := by
      change sparse id [(pivot.1,W)] (.prime p)=_
      simp only [sparse,entries,once,Nat.cast_one,one_mul,Prod.mk.eta,List.map_id',List.append_nil]
    rw [same] at nz
    have numbers := (PhysicalPivotRows.columns D fields L book (fun f=>slotID (some f)) lead returned _ _ _ mem).1
    by_cases small : p≤2^FifthWindowCase.baseBits N
    · have zp : p≠0 := by
        intro z
        subst p
        obtain ⟨w,hw,a,ha,e,he⟩ := prime_in_word id 0 [(pivot.1,W)] (by
          change (sparse id [(pivot.1,W)] (.prime 0):ZMod 2)≠0
          simpa only [sparse,entries,once,Nat.cast_one,one_mul,Prod.mk.eta,List.map_id',List.append_nil] using nz)
        obtain rfl := List.mem_singleton.mp hw
        obtain ⟨_,_,_,t,done⟩ := actualSource D fields L book returned mem
        obtain ⟨all,_⟩ := AuxiliaryReturnedFactors.sourceValid (D pivot.2.1).form (D pivot.2.1).bad t W done
        exact (Nat.not_prime_zero ((all a ha).2.2.1 _ he).1)
      exact ⟨Nat.pos_of_ne_zero zp,Or.inl small⟩
    · have above : AuxiliaryExecutedFrame.baseCap N<p := by rw [PhysicalPivotCoverage.lower_cutoff];exact lt_of_not_ge small
      have high:=numbers p above
      have eq : p=pivot.1.1 := by
        by_contra no
        exact nz (high.trans (if_neg no))
      exact ⟨Nat.zero_lt_of_lt (lt_of_not_ge small),Or.inr (eq ▸ needed)⟩
end Actual
end PhysicalRationalRoom
