module

public import AuxiliarySpectralReserve
public import LateAuxiliaryWindow

@[expose] public section

/-! Astra 6.2. Spectral slack at the actual modulus, determinant and divided radius of every late auxiliary row. -/
noncomputable section
namespace PhysicalLateAuxiliarySpectrum
open Filter Real Finset IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint AuxiliarySpectralReserve FifthChildAlgebra
open LateAuxiliarySchedule (mainD Row table base du fieldDegree fieldHeight baseCut widthAt childAt)
open LateAuxiliaryDensity (childD scalePos)
open LateAuxiliaryWindow (exponent)
open OriginalUniformSignedScales (levelY)
open scoped Classical Topology BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
theorem axis {δ E u : ℝ} (dp : 0<δ) (ep : 0<E) (reserve : u<15*δ*E-18/δ) :
    ∀ᶠ N : ℕ in atTop,∀q p P Q r y : ℕ,0<q → 0<p → 0<P → q≤alphabet mainD 2048 N →
    P≤alphabet mainD 2048 N → Q∈fieldPrimes (height δ N) → r∈offsets (height δ N) →
    ∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p y (height δ N)
       (alphabet δ E N) Q r s,∀K : ℝ,0<K → K≤8*(alphabet δ E N:ℝ)^2 →
    u*workScale N≤15*log (AuxiliaryPointDensity.radius δ N q Q r v)-
       33*log (((FifthSourceUnit.step Q r v).natAbs:ℝ)*K)-15*log (P:ℝ) := by
  have env := (envelopeLimit dp ep).eventually (lt_mem_nhds reserve)
  filter_upwards [env,AuxiliaryPointDensity.cap mainD 2048 (by norm_num [mainD]) (by norm_num),
    eventually_gt_atTop (0:ℕ),workTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0]
    with N lower cap np wp hp
  intro q p P Q r y qp pp Pp qcap Pcap hQ hr s v hv K Kp Kcap
  let M := height δ N
  let V := alphabet δ E N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := AuxiliaryPointDensity.radius δ N q Q r v
  have vv : PointData q (M*V) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physical s pp hQ hr hv)
  have mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have vp : 0<V := Nat.pow_pos (by decide)
  have h0 : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have heq : h=2*FifthSourceIdealPair.rationalHeight Q r v := by
    rw [show h=(FifthSourceUnit.step Q r v).natAbs from rfl,stepHeight vv,Int.natAbs_mul];rfl
  have hc : M*V≤8*h := by rw [heq];have z := vv.heightLower;omega
  have hlow : (M:ℝ)*(V:ℝ)/8≤h := (div_le_iff₀ (by norm_num)).mpr (by
    have z : (M:ℝ)*(V:ℝ)≤8*(h:ℝ) := by exact_mod_cast hc
    linarith only [z])
  have hu : (h:ℝ)≤(M:ℝ)*V := by exact_mod_cast stepBound vv
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have bb := endpoint (δ:=δ) (E:=E) (p:=1) np mp qp (by decide) h0 hlow hu bL (denominatorLe vv.denominator) t0
    (t1.trans (by norm_num)) (cap q qp qcap) (by simp only [Nat.cast_one,log_one];positivity)
  simp only [show (2048:ℝ)+1=2049 by norm_num,Nat.cast_one] at bb
  change 0<X/(1:ℝ) ∧ |log (X/(1:ℝ))-center δ E N|≤cost δ 2049 N at bb
  simp only [div_one] at bb
  have xl := (abs_le.mp bb.2).1
  have mr : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  have vr : 0<(V:ℝ) := Nat.cast_pos.mpr vp
  have hK := log_le_log (mul_pos (Nat.cast_pos.mpr h0) Kp)
     (mul_le_mul hu Kcap Kp.le (mul_nonneg mr.le vr.le))
  rw [log_mul (mul_pos mr vr).ne' (mul_pos (by norm_num) (pow_pos vr 2)).ne',
    log_mul mr.ne' vr.ne',log_mul (by norm_num : (8:ℝ)≠0) (pow_ne_zero _ vr.ne'),log_pow] at hK
  have bl := (lt_div_iff₀ wp).mp lower
  change u*workScale N<envelope δ E N at bl
  unfold envelope at bl
  change u*workScale N≤15*log X-33*log ((h:ℝ)*K)-15*log (P:ℝ)
  change u*workScale N<15*(center δ E N-cost δ 2049 N)-
    33*(log (M:ℝ)+3*log (V:ℝ)+log 8)-15*(2049*H N) at bl
  have pc := cap P Pp Pcap
  norm_num only [Nat.cast_ofNat] at hK
  linarith only [bl,pc,xl,hK]

theorem room {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    (r.child+2)/10<15*du j*r.width-18/du j:=by
  have h:=LateAuxiliaryRows.all late r mem
  have tl:=(LateAuxiliaryWindow.baseSharp late).trans_le h.childLower
  have dl : (7/5:ℝ)≤du j:=by unfold du;linarith only [(LateAuxiliarySchedule.baseRange late).1]
  have dp := (by norm_num : (0:ℝ)<7/5).trans_le dl
  have t0:=(by norm_num : (0:ℝ)<24/25).trans tl
  have den : 18/du j≤13:=(div_le_iff₀ dp).mpr (by linarith only [dl])
  have lower:=mul_le_mul dl h.room.le t0.le dp.le
  nlinarith only [tl,lower,den]

theorem priced {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀q p P Q a : ℕ,0<q → 0<p → 0<P → q≤alphabet mainD 2048 N →
    P≤alphabet mainD 2048 N → Q∈fieldPrimes (fieldHeight j N) → a∈offsets (fieldHeight j N) →
    ∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N)
       (widthAt j r N) Q a s,∀K : ℝ,0<K → K≤8*(widthAt j r N:ℝ)^2 →
    (workScale N+rootScale N*levelY (exponent j r N))/10≤
      15*log (AuxiliaryPointDensity.radius (du j) N q Q a v)-
      33*log (((FifthSourceUnit.step Q a v).natAbs:ℝ)*K)-15*log (P:ℝ):=by
  have m:=LateAuxiliaryRows.all late r mem
  obtain ⟨bp,dp,dc⟩:=scalePos late r
  have tp := bp.trans_le m.childLower
  have wp := tp.trans m.room
  have b:=alphabetScale (childD j r) r.child dc tp
  filter_upwards [axis dp wp (room late mem),b.eventually (gt_mem_nhds (lt_add_one r.child)),
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0] with N law upper hn xn
  intro q p P Q a qp pp Pp qcap Pcap hQ hr s v hv K Kp Kcap
  have z:=mul_le_mul_of_nonneg_left ((div_lt_iff₀ hn).mp upper).le xn.le
  let Y:=levelY (exponent j r N)
  change rootScale N*Y≤rootScale N*((r.child+1)*H N) at z
  have small : (workScale N+rootScale N*Y)/10≤((r.child+2)/10)*workScale N:=by
    change (rootScale N*H N+rootScale N*Y)/10≤((r.child+2)/10)*(rootScale N*H N)
    linarith only [z]
  exact small.trans (law q p P Q a (baseCut j N) qp pp Pp qcap Pcap hQ hr s v hv K Kp Kcap)

end PhysicalLateAuxiliarySpectrum
#print axioms PhysicalLateAuxiliarySpectrum.priced
