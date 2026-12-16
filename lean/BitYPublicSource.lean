module

public import BitYPublicScan

@[expose] public section

/-! The exact mounted source call boundary in the field loop.
The two proof arguments are erased exactly as in the compiler. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Fields
open BitAuxiliaryPaidMounted (source)
open LateAuxiliaryOrderedPivot (Draw)
abbrev RField (n : ℕ) := Arrow (RF (n+1)) (fun _ => RI)
abbrev RDraw := RP RN (RP RN (RL (RO RI)))
abbrev RForms (m n : ℕ) := Arrow (RF m) (fun _ => RField (n+2))
abbrev RBads (m : ℕ) := Arrow (RF m) (fun _ => RI)
abbrev SourceRule := Arrow (BitXCode.Erased RiemannHypothesis) fun _ =>
  Arrow (BitXCode.Erased CharacterAbel.GRH) fun _ => Arrow RN fun _ => Arrow RN fun _ =>
  Arrow RN fun N => Arrow RSchedule fun _ => Arrow RN fun _ => Arrow RN fun _ =>
  Arrow RN fun _ => Arrow RN fun {n} => Arrow (RField n) fun _ =>
  Arrow RI fun _ => RPay (OutcomeR N RWord)

def invoke (run a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : T) : T :=
  (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app run a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) a12)

def SourceCost (on : Prop) (run : T) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (t : T) (Q r p : ℕ) {n : ℕ}
    (F : FieldIncidences.Form n) (v : T) (bad : ℤ) (K U : ℕ) :=
  ∀ (bits : List Bool) {ρ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : T} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 : ℕ},
    Within a0 ρ .nil i0 →
    Within a1 ρ .nil i1 →
    Within a2 ρ (num fee) i2 →
    Within a3 ρ (num tick) i3 →
    Within a4 ρ (num N) i4 →
    Within a5 ρ t i5 →
    Within a6 ρ (num Q) i6 →
    Within a7 ρ (num r) i7 →
    Within a8 ρ (num p) i8 →
    Within a9 ρ (num n) i9 →
    Within a10 ρ v i10 →
    Within a11 ρ (integer bad) i11 →
    Within a12 ρ (.bits bits) i12 →
    Scan.Result on RWord (i0+i1+i2+i3+i4+i5+i6+i7+i8+i9+i10+i11+i12+K)
      (invoke run a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ
      (source rh grh fee tick N S Q r p F bad bits) U

theorem source_correct {run t v : T} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {fee tick N : ℕ} {S : Schedule} {Q r p n : ℕ} {F : FieldIncidences.Form n} {bad : ℤ}
    (h : ∀ ρ, Realizes SourceRule source run ρ) (hs : RSchedule S t) (hf : RField n F v) :
    SourceCost False run rh grh fee tick N S t Q r p F v bad 0 0 := by
  intro bits ρ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have z0 := (h ρ).app (a:=rh) (d:=a0) ⟨_,h0.value,rfl⟩
  have z1 := z0.app (a:=grh) (d:=a1) ⟨_,h1.value,rfl⟩
  have z2 := z1.app (a:=fee) (d:=a2) ⟨_,h2.value,rfl⟩
  have z3 := z2.app (a:=tick) (d:=a3) ⟨_,h3.value,rfl⟩
  have z4 := z3.app (a:=N) (d:=a4) ⟨_,h4.value,rfl⟩
  have z5 := z4.app (a:=S) (d:=a5) ⟨_,h5.value,hs⟩
  have z6 := z5.app (a:=Q) (d:=a6) ⟨_,h6.value,rfl⟩
  have z7 := z6.app (a:=r) (d:=a7) ⟨_,h7.value,rfl⟩
  have z8 := z7.app (a:=p) (d:=a8) ⟨_,h8.value,rfl⟩
  have z9 := z8.app (a:=n) (d:=a9) ⟨_,h9.value,rfl⟩
  have z10 := z9.app (a:=F) (d:=a10) ⟨_,h10.value,hf⟩
  have z11 := z10.app (a:=bad) (d:=a11) ⟨_,h11.value,rfl⟩
  have z12 := z11.app (a:=bits) (d:=a12) ⟨_,h12.value,bool_bits bits⟩
  obtain ⟨y,e,g⟩ := z12
  obtain ⟨k,hk⟩ := BitXHeap.Tree.counted e
  exact ⟨_,_,exact_cost hk,g,False.elim⟩

end Fields
end BitYPublic
#print axioms BitYPublic.Fields.source_correct
