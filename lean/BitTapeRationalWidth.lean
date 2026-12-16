module

public import BitTapeRationalArchiveRate
public import BitYFlagSupport

@[expose] public section

/-! Width and length budgets are fixed before seeing the random sample.
Each denominator comes from the very same proposal as the archive. -/
namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}

namespace Live
open BitYBackend (Call Cost Rate ratWidth bound flat_bound mass_width)
open LateAuxiliarySchedule (base)
open BitPublicRationalReserve (exponentMass)
open Pick.Content (body)
open BitYFlagPhysical (heights heights_small)
open Filter
noncomputable section

def limit (x : Call k N) :=
  let u := ratWidth k N
  x.rows*(u*(u*(u+2)))

def width (x : Call k N) :=
  2*(N.size.size+1+bound k N+1)+N.size.size+
    (limit x).size+2*ratWidth k N+heights k N+3

theorem limit_rate (late : 15≤k) : Rate (base k) (fun N (x : Call k N)=>limit x) := by
  have w := Rate.small (X:=Call k) (BitYBackend.rat_small k)
  exact (Call.rows_rate late).right (w.left (w.left (w.add (Rate.c 2))))

theorem width_rate (late : 15≤k) : Rate 0 (fun N (x : Call k N)=>width x) := by
  have c := Rate.c (X:=Call k)
  have n := Rate.bits (X:=Call k)
  have w := Rate.small (X:=Call k) (BitYBackend.rat_small k)
  have b := Rate.small (X:=Call k) (BitYBackend.bound_small k)
  obtain ⟨p,h⟩ := heights_small k
  have hs : Rate 0 (X:=Call k) (fun N _=>heights k N) :=
    ((n.add (c 2)).pow p).mono (Eventually.of_forall fun _ _=>h _)
  have a := ((c 2).left (((n.size.add (c 1)).add b).add (c 1))).add n.size
  exact (((a.add (limit_rate late).size).add ((c 2).left w)).add hs).add (c 3)

theorem pos (x : Call k N) : 0<width x := by unfold width;omega
theorem room (x : Call k N) : N.size<2^width x := Nat.size_le.mp (by unfold width;omega)

theorem denominator_fit (x : Call k N) (i : ℕ) (hi : i≤N.size) :
    (x.F.denominator i).size ≤ width x := by
  let _ := x.nz
  have h (s : FieldSlot N.size) : (x.F.proposal s).Q.size ≤ width x := by
    change ((BitPublicResidentField.proposal x.D) s).Q.size ≤ _
    rw [BitPublicResidentField.proposal_eq]
    exact (BitYFlagPhysical.values x.D s).1.trans (by unfold width;omega)
  cases i with
  | zero =>
    rw [show x.F.denominator 0 = _ from x.F.denominator_slot none]
    exact h none
  | succ i =>
    let s : FieldSlot N.size := some ⟨i,hi⟩
    rw [show x.F.denominator (i+1) = _ from x.F.denominator_slot s]
    exact h s

def Ready (x : Call k N) : Prop :=
  (∀ i : x.archive.Row,(body x.archive i).length≤width x) ∧
  ∀ ids : List x.archive.Row,ids.length≤x.rows →
    let xs := BitPublicBackendReserve.entries x.archive ids
    xs.length ≤ limit x ∧ Fit (width x+width x) (width x+width x) xs

set_option maxHeartbeats 330000 in
theorem eventual (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ x : Call k N,Ready x := by
  filter_upwards [Call.reached late,Call.local_entries late] with N h g
  intro x
  constructor
  · intro i
    apply (Pick.Content.body_bound x.archive i).trans
    have v := ((h x).2 i).1
    unfold width
    omega
  intro ids len xs
  let w := ratWidth k N
  have le : xs.length ≤ limit x := by
    have q := flat_bound (localTerms x.archive) ids (w*(w*(w+2))) (fun i _=>(g x i).1)
    exact q.trans (Nat.mul_le_mul_right _ len)
  have each (z : Entry) (hz : z∈xs) : ((code z.1).size≤2*w ∧ z.2.natAbs.size≤w+w) ∧ Proper z := by
    obtain ⟨i,_,e⟩ := List.mem_flatMap.mp hz
    exact ⟨(g x i).2 z e,Rational.entries _ _ z e⟩
  refine ⟨le,fun z hz=>⟨Nat.size_le.mp ((each z hz).1.1.trans ?_), (each z hz).2⟩,
    Nat.size_le.mp ?_⟩
  · unfold width w;omega
  · have hmass := mass_width xs (w+w) (fun z hz=>(each z hz).1.2)
    have n := Nat.size_le_size le
    unfold w at hmass
    unfold width;omega

end
end Live
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Live.eventual
#print axioms BitTape.Rational.Build.Live.denominator_fit
