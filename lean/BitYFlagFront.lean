module

public import BitYFlagVisitPrice
public import BitYPublicGoRate

@[expose] public section

/-! The post-capture phase bound, with all three table access costs and
the per-trial charge allowed to vary with the captured request. -/
namespace BitYFlagPublic
open Filter IntegerInputScales Real
open LateAuxiliarySchedule (base charge)
open BitYBackend (Rate Cost)
open BitYPublic
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000
noncomputable section
variable {X : ℕ→Type} {k N : ℕ} {j : Cost X}

def Visit.request (v : Visit k N) : BitYPivot.Request k N := by
  let _ := v.nz
  refine ⟨v.n,v.m,v.dn,v.dm,v.D,v.out,v.rh,v.grh,v.a,v.known,v.forms,v.same,v.log,?_⟩
  obtain ⟨p,b,s,o,r,i,h,q⟩ := v.prev
  exact ⟨p,b,s,o,r,i,v.bits,h,q⟩

theorem lifted (late : 15≤k) (z : ∀ N,X N→BitYPivot.Request k N)
    {u v w : Cost X} (hu : Rate 0 u) (hv : Rate (charge k) v) (hw : Rate (charge k) w) :
    Rate (base k+charge k) (fun N x =>
      Pivot.price (z N x).fields (z N x).m (u N x) (v N x) (w N x) (z N x).requests.length) := by
  have c := Rate.c (X:=X)
  have m : Rate 0 (fun N x=>(z N x).m) := by
    refine ((BitYPivot.Request.width late).pull z).mono (Eventually.of_forall ?_)
    intro N x
    let _ := (z N x).nz
    unfold BitYPivot.Request.size BitPublicPivotDebit.localWidth
    dsimp only
    omega
  have s : Rate 0 (fun N x=>(z N x).fields) :=
    Rate.bits.mono (Eventually.of_forall fun _ _=>BitYPivot.Request.fields_eq _ |>.le)
  have b := (BitYPivot.Request.request_rate late).pull z
  have cols := s.widen hv.sign
  have charge' := hu.widen hv.sign
  have per := ((hv.add (((c 15).left m.size).widen hv.sign)).add
    (((c 15).left (m.add (c 1)).size).widen hv.sign)).add ((c 400).widen hv.sign)
  have lim := s.left (charge'.add hw)
  have row := ((((c 200).left (lim.add cols).size).widen hv.sign).add per).add
    ((c 300).widen hv.sign)
  have bill := ((s.left row).add ((c 20).widen hv.sign)).add ((c 23).widen hv.sign)
  have primes := ((c 1).widen hv.sign).add bill
  have outer := (((((c 200).left (b.mul (charge'.add lim)).size).widen hv.sign).add
    primes).add ((c 300).widen hv.sign))
  have total := b.mul outer
  exact ((total.add ((c 20).widen total.sign)).add ((c 25).widen total.sign)).add
    ((c 21).widen total.sign)

theorem slack : 2*base k ≤ base k+charge k := by
  have e : 0 ≤ LateAuxiliarySchedule.epsilon k := by unfold LateAuxiliarySchedule.epsilon; positivity
  unfold charge
  linarith

theorem front (late : 15≤k) (z : ∀ N,X N→BitYPivot.Request k N)
    {own K L : Cost X} (o : Rate 0 own) (f : Rate 0 K) (b : Rate 0 L) :
    Rate (base k+charge k) (fun N x =>
      Go.price k N (z N x).m (z N x).fields (Go.width k N) (own N x) ((k+1)^2)
        (K N x) (L N x) (z N x).log) := by
  have c := Rate.c (X:=X)
  have s := Rate.bits (X:=X)
  have w := s.add (Rate.small (BitYPivot.aux_small k))
  have v := Mounted.source_rate late (c 0) o w ((k+1)^2)
  have pivot := lifted late z (c 0) (((f.add b).widen v.sign).add v) v
  have count : Rate 0 (fun N x => (z N x).fields) :=
    s.mono (Eventually.of_forall fun _ _ => (BitYPivot.Request.fields_eq _).le)
  have len := (count.left (((c 15).left count.size).add (c 16))).add (c 5)
  have sign := pivot.sign
  have t := (((c 2).left (Plan.mount_rate k)).widen sign).add
    (((demands_rate late).pull z).widen slack)
  exact ((t.add (len.widen sign)).add pivot).add ((c 300).widen sign)

end
end BitYFlagPublic
set_option linter.hashCommand false in
#print axioms BitYFlagPublic.front
