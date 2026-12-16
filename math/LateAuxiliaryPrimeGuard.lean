module

public import LateAuxiliaryPrimePrices
public import NativeAuxiliaryAcceptedGuards
public import FifthOwnFieldCount

@[expose] public section

/-! Astra 6.2. The late auxiliary field setup after a prescribed
affine root, and its distinct unmarked branch including exhaustion. -/
noncomputable section
namespace LateAuxiliaryPrimeGuard

open Filter Real FifthOwnRationalPopulation FifthWindowCase IntegerInputScales
open LateAuxiliarySchedule AuxiliaryPrintedScales
open OriginalSignedRootTape FifthIncoming FifthIncomingPublic
open CompatibleFiniteRoots PhysicalAuxiliaryCountLaw PhysicalAcceptedMoments
open PhysicalFiniteSampler OriginalFiniteCoefficientLaw OriginalFieldLaw
open scoped Classical Topology
set_option maxHeartbeats 4600000
set_option maxRecDepth 15500

theorem fibreLoss {j : ℕ} (late : 12≤j) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀ {n M Q r q : ℕ},n+2=fieldDegree j N → ∀{b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
    Q∈fieldPrimes M → r∈offsets M → IsUnit (Q:ZMod N) → q≤alphabet mainD 2048 N →
    (a : ZMod q) → (q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q r a) →
    ∀jp : 0<N.size,1-(tape (Q:=Q) (r:=r) N jp (base.form Q r) a).prob
      (accept (N:=N) Q r (base.form Q r))≤2*exp (-(K*H N)) := by
  filter_upwards [LateAuxiliaryPrimePrices.actual late K kp,precisionRate K kp.le,
    timeTop.eventually_gt_atTop 0,geometry] with N room precision hp geom
  intro nz odd rough n M Q r q degree b base hQ hr unit cap a kind jp
  have qp : 0<q := kind.elim (fun e=>e.symm ▸ Nat.one_pos) (fun h=>h.1.pos)
  obtain ⟨jl,sz,_bits,cut,imax,flat,wide,debit⟩:=room q qp cap
  let σ:=noise N
  let δ:=exp (-(K*H N))
  have sp : 0<σ := Nat.pow_pos (by decide)
  have dim : n+2≤N.size := degree ▸ sz
  have cop : q.Coprime N := Nat.coprime_of_dvd (fun p pr dv=>rough p pr ((Nat.le_of_dvd qp dv).trans cut))
  have width : log (1024*(((n+2:ℕ):ℝ)+1))≤Real.pi*((σ:ℝ)/q)^2 := by
    rw [←degree] at wide
    exact (le_add_of_nonneg_left (mul_nonneg kp.le hp.le)).trans wide
  let Act:=accept (N:=N) Q r (base.form Q r)
  have applied {ι : Type} [Fintype ι] (g : System ι (n+2)) (md : g.modulus=q) (idx : g.index=q) :
      1-(rootLaw g σ N.size sp jp).prob Act≤δ := by
    have h:=rejection base hQ hr unit odd g (md.symm ▸ cop) N.size σ jl sp dim
      (md.symm ▸ flat) (md.symm ▸ width) (idx.symm ▸ imax)
      (PhysicalRootGuardPrice.Y N) (pow_pos (by norm_num) _) (PhysicalRootGuardPrice.prime_floor rough)
    change 1-(rootLaw g σ N.size sp jp).prob Act≤_ at h
    rw [md] at h
    exact h.trans debit
  rcases kind with one|⟨prime,q2,ad⟩
  · let g:=emptySystem (n+2)
    have md : g.modulus=q := by simp [g,System.modulus,one]
    have idx : g.index=q := by simp [g,System.index,one]
    have rootDebt := applied g md idx
    let C:=vectors σ N.size sp jp (n+2)
    let S:=accepts id g.event
    have split := NativeEmptyCrtGuard.removeCondition C S Act
    change 1-C.prob Act≤(1-C.prob S)+(1-(rootLaw g σ N.size sp jp).prob Act) at split
    have comp : C.prob S=FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun _=>1) := by
      dsimp only [S,C,g]
      rw [emptyEvent,PhysicalMarkedGuardMeasure.mass]
      simp only [finiteMass,Set.indicator_univ,FifthOwnFieldCount.finiteMean]
    have loss:=FifthOwnFieldCount.exhaustionBound σ N.size (n+2) jl sp dim
    have dp : 0<δ:=exp_pos _
    have δ1 : δ≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg kp.le hp.le))
    have ss : δ^2≤δ:=by rw [sq];exact mul_le_of_le_one_left dp.le δ1
    have pr:=precision 1 (by decide) (Nat.pow_pos (by decide)) δ (by simp only [δ,neg_mul,le_refl])
    have B0 : 0≤B N:=by unfold B;positivity
    have rate : (D N)^(-8*B N)≤1:=rpow_le_one_of_one_le_of_nonpos geom.1 (by linarith only [B0])
    have pay : 2*exp (-(N.size:ℝ)^10)≤δ:=by
      have x := pr.trans ((mul_le_of_le_one_right (sq_nonneg δ) rate).trans ss)
      simp only [Nat.cast_one,mul_one] at x
      linarith only [x,(exp_pos (-(N.size:ℝ)^10)).le]
    change 1-(if q=1 then C else _).prob Act≤2*δ
    rw [if_pos one]
    rw [comp] at split
    exact split.trans ((add_le_add (loss.trans pay) rootDebt).trans_eq (by ring))
  · letI : Fact q.Prime := ⟨prime⟩
    let g:=FifthChildRootLaw.system (base.form Q r) a q2 ad
    obtain ⟨md,idx⟩:=FifthChildRootLaw.systemSize (base.form Q r) a q2 ad
    have priced:=applied g md idx
    have align := FifthChildRootLaw.systemEvent (base.form Q r) a q2 ad
    unfold rootLaw at priced
    rw [show g.event=FifthChildRootLaw.event (Q:=Q) (r:=r) (base.form Q r) a from align] at priced
    unfold tape
    rw [if_neg prime.ne_one]
    exact priced.trans (by have v:=(exp_pos (-(K*H N))).le;linarith only [v])

end LateAuxiliaryPrimeGuard
#print axioms LateAuxiliaryPrimeGuard.fibreLoss
