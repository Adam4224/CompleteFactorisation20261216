module

public import LateAuxiliaryWeightedSieve
public import LateAuxiliaryNumeratorScale

@[expose] public section

/-! Astra 6.2. The weighted rational centre at every actual late
auxiliary box on the full original offset and prospective root law. -/
noncomputable section
namespace LateAuxiliaryWeightedProjection
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryLinks
open LateAuxiliaryOuterComparison LateAuxiliaryProjectionReference LateAuxiliaryWeightedRationalCore
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open AuxiliaryTaggedPopulation (keptDen)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (envLower primePrice timeTop workTop workScale tops)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 8900000
set_option maxRecDepth 20000

def bias (M Q : ℕ) : ℝ := (M:ℝ)/Q.totient

def error {j : ℕ} {r : Row} {N : ℕ} (q p Q : ℕ)
    (o : Request (exponent j r N)) (t : ℕ×ZMod q) : ℝ :=
  let M := fieldHeight j N
  let V := widthAt j r N
  let c := fun b=>LateAuxiliaryOuterComparison.denominator j r N q b o
  (weightedCount q p (baseCut j N) M V Q c t/
     weightedReference (j:=j) (r:=r) (N:=N) q p o-bias M Q)^2

theorem principalFactor {j : ℕ} {r : Row} {N q p Q : ℕ}
    (Mp : 0<fieldHeight j N) (o : Request (exponent j r N)) :
    let M := fieldHeight j N
    qPrincipal q p (baseCut j N) M (widthAt j r N) Q (fun b=>denominator j r N q b o) =
      weightedReference (j:=j) (r:=r) (N:=N) q p o*bias M Q := by
  intro M
  let num := (tagNumerators q (baseCut j N) M (widthAt j r N) p).card*
    (∑ b∈keptDen (widthAt j r N) q p,LateAuxiliaryOuterComparison.denominator j r N q b o)
  change num/((Q.totient:ℝ)*(q.totient:ℝ))=
    (num/((q.totient:ℝ)*(M:ℝ)))*((M:ℝ)/Q.totient)
  have e : ((M:ℝ)*(M:ℝ)⁻¹)=1 := by simpa only [div_eq_mul_inv] using (div_self (Nat.cast_pos.mpr Mp).ne' : (M:ℝ)/M=1)
  calc
    _ = (num/((Q.totient:ℝ)*(q.totient:ℝ)))*((M:ℝ)*(M:ℝ)⁻¹) := by rw [e,mul_one]
    _ = _ := by ring

theorem biasCap {M Q : ℕ} (M32 : 32≤M) (hQ : Q∈fieldPrimes M) : 0≤bias M Q ∧ bias M Q≤2 := by
  have f := fieldPrimeData hQ
  have Q0 : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr f.1.pos)
  refine ⟨div_nonneg (Nat.cast_nonneg _) Q0.le,(div_le_iff₀ Q0).mpr ?_⟩
  rw [Nat.totient_prime f.1]
  exact_mod_cast (show M≤2*(Q-1) by omega)

theorem mLower (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
      requests j r N q p → exp (reserve j*H N)≤reference j r N q p := by
  let η := reserve j/2
  have η0 : 0<η := half_pos (LateAuxiliaryRows.reservePos j)
  have m := LateAuxiliaryRows.all late r row
  obtain ⟨b0,d0,_⟩ := scalePos late r
  have t0 := b0.trans_le m.childLower
  have v0 := t0.trans m.room
  have ap : 0≤(1/du j+du j*r.width)/(3*r.child) := by positivity
  filter_upwards [rational rh late row η η0,timeTop.eventually_gt_atTop 0] with N rat Hp
  intro q p pp cond req
  apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ Hp.le)).trans (rat q p pp cond req)
  have ss := m.mean
  unfold LateAuxiliaryMargins.totalLoss at ss
  have eq : rationalLoss j=1/du j/(3*base j) := by unfold rationalLoss; rw [div_div];ring
  rw [eq] at ss
  dsimp only [η]
  linarith only [ss,ap]

theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      avg q (fieldHeight j N) (fun Q t=>error q p Q o.ask t)≤
        2*exp (-(reserve j/2)*H N)+8*exp (-workScale N/16) := by
  obtain ⟨C,C0,principal⟩ := LateAuxiliaryWeightedRationalCore.principal grh
  obtain ⟨b0,d0,_⟩ := scalePos late r
  let K := exp (160*8192+1)
  let η := reserve j/2
  have Kp : 0<K := exp_pos _
  have ηp : 0<η := half_pos (LateAuxiliaryRows.reservePos j)
  have m := LateAuxiliaryRows.all late r row
  have v0 := (b0.trans_le m.childLower).trans m.room
  have md : 0<mainD := by norm_num [mainD]
  let M := fieldHeight j
  let V := widthAt j r
  let y := baseCut j
  have ht := AuxiliaryFieldGeometry.heightTop (du j) d0
  filter_upwards [LateAuxiliaryWeightedSieve.overhead (du j) r.width (K^2) η d0 v0 (sq_pos_of_pos Kp) ηp,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall,
    LateAuxiliaryWeightedSieve.space (du j) mainD (base j) d0 md b0,
    LateAuxiliaryWeightedSieve.space (du j) (du j) r.width d0 d0 v0,
    modulusBelowField late,requestCaps late row,mLower rh late row,
    LateAuxiliaryNumeratorScale.relative rh late row C C0,
    LateAuxiliaryDenominator.siteBounded rh late row ω ω0,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0] with N sieveBounds M32 Mprice yfit Vfit mods caps
      count large compare solid
  intro q p _ pp pc cond req o
  let c := fun b => denominator j r N q b o.ask
  let B := keptDen (V N) q p
  let U := tagNumerators q (y N) (M N) (V N) p
  let m := reference j r N q p
  let m₀ := weightedReference (j:=j) (r:=r) (N:=N) q p o.ask
  let P := fun Q => qPrincipal q p (y N) (M N) (V N) Q c
  let G := fun Q => weightedCount q p (y N) (M N) (V N) Q c
  let F := fun Q => projected q p (y N) (M N) (V N) Q c
  have q0 := NeZero.pos q
  have Mp : 0<M N := (by decide : 0<32).trans_le M32
  obtain ⟨_,qc,pcap⟩ := caps q p q0 pp req
  change 4*alphabet mainD 2048 N<M N at mods
  have fit : max (max p q) (max (y N) (V N))≤3*(M N)/4 := by
    rw [max_le_iff,max_le_iff,max_le_iff]
    refine ⟨⟨pcap.trans ?_,qc.trans ?_⟩,yfit.2,Vfit.2⟩ <;> omega
  have den (b : ℕ) (hb : b∈B) : b∈childDenominators (V N) :=
    mem_of_mem_erase (mem_of_mem_erase hb)
  have mk (b : ℕ) (hb : b∈B) : {s : BoxSite j r N // s.b=b} := by
    have bp : (V N:ℝ)/2≤b := by
      have lo := (denominatorData (den b hb)).2.1
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show V N≤b*2 by omega)
    have vp : 0<V N := Nat.pow_pos (by decide)
    exact ⟨⟨M N*V N,b,0,Nat.mul_pos Mp vp,(div_le_self
      (mul_nonneg (Nat.cast_nonneg (M N)) (Nat.cast_nonneg (V N))) (by norm_num : (1:ℝ)≤8)).trans_eq
      (Nat.cast_mul _ _).symm,le_rfl,bp,denominatorLe (den b hb),le_rfl,zero_le_one⟩,rfl⟩
  have c0 (b : ℕ) (_hb : b∈B) : 0≤c b := refNonneg o.ask _ _
  have similar (b : ℕ) (hb : b∈B) (b' : ℕ) (hb' : b'∈B) : c b≤K*c b' := by
    have z := compare q (mk b' hb').val (mk b hb).val o q0 qc
    change LateAuxiliaryOuterComparison.denominator j r N q (mk b hb).val.b o.ask≤
      K*LateAuxiliaryOuterComparison.denominator j r N q (mk b' hb').val.b o.ask at z
    rw [(mk b hb).property,(mk b' hb').property] at z
    exact z
  have mpos : 0<m := (exp_pos _).trans_le (count q p pp cond req)
  have m0 : 0<m₀ := (exp_pos _).trans_le (solid q p pp cond req o)
  have env : 0<envSize (M N) := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr Mp))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (envLower rh M32 Mprice)
  have refEq (Q : ℕ) : P Q = m₀*bias (M N) Q := principalFactor Mp o.ask
  have one (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (t : ℕ×ZMod q) :
      |F Q t-P Q|≤exp (-workScale N/32)*P Q := by
    have z := principal q p (y N) (M N) (V N) Q c t pp hQ c0
    have E := large q p pp req cond
    have qtot : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr q0)
    have Qt : (0:ℝ)<Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
    refine z.trans ?_
    change (∑b∈B,c b)*LateAuxiliaryNumeratorScale.allowance C q (tops (M N) (V N) p)/(Q.totient:ℝ)≤_
    change _≤exp (-workScale N/32)*((U.card:ℝ)*(∑b∈B,c b)/((Q.totient:ℝ)*(q.totient:ℝ)))
    apply (mul_le_mul_iff_left₀ qtot).mp
    calc
      _ = ((∑b∈B,c b)*(LateAuxiliaryNumeratorScale.allowance C q (tops (M N) (V N) p)*(q.totient:ℝ)))/(Q.totient:ℝ) := by ring
      _ ≤ ((∑b∈B,c b)*(exp (-workScale N/32)*(U.card:ℝ)))/(Q.totient:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left E (sum_nonneg c0)) Qt.le
      _ = _ := by field_simp [qtot.ne',Qt.ne']
  have root := LateAuxiliaryWeightedSieve.finite rh M32 Mprice Vfit.1 pp
    (cond.imp_right And.left) pc fit c K Kp.le c0 similar mpos
  have sieve : avg q (M N) (fun Q t=>(G Q t-F Q t)^2)≤exp (-η*H N)*m₀^2 := by
    apply root.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := sieveBounds p
    have hh := count q p pp cond req
    have expm : exp (reserve j*H N)=exp (η*H N)*exp (η*H N) := by
      rw [←exp_add]
      congr 1
      dsimp only [η];ring
    apply (div_le_iff₀ mpos).mpr
    refine h.trans ?_
    have k := mul_le_mul_of_nonneg_left hh (exp_pos (-η*H N)).le
    rw [expm,←mul_assoc,←exp_add,show -η*H N+η*H N=0 by ring,exp_zero,one_mul] at k
    exact k
  let v := exp (-workScale N/16)
  have atLabel (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (t : ℕ×ZMod q) :
      (F Q t-P Q)^2≤(4*v)*m₀^2 := by
    have z := one Q hQ t
    rw [refEq] at z
    have hb := biasCap M32 hQ
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.2 m0.le)
      (exp_pos (-workScale N/32)).le
    have k := pow_le_pow_left₀ (abs_nonneg _) (z.trans h) 2
    rw [sq_abs,mul_pow,mul_pow,←exp_nat_mul] at k
    have vEq : exp ((2:ℕ)*(-workScale N/32))=v := by dsimp only [v]; congr 1;norm_num;ring
    rw [vEq] at k
    rw [refEq]
    exact k.trans_eq (by ring)
  have combine : avg q (M N) (fun Q t=>(G Q t-P Q)^2)≤
      (2*exp (-η*H N)+8*v)*m₀^2 := by
    calc
      _ ≤ avg q (M N) (fun Q t=>2*(G Q t-F Q t)^2+2*((4*v)*m₀^2)) := by
        apply avgMono
        intro Q hQ t _
        nlinarith only [atLabel Q hQ t,sq_nonneg ((G Q t-F Q t)-(F Q t-P Q))]
      _ = avg q (M N) (fun Q t=>2*(G Q t-F Q t)^2) +
          avg q (M N) (fun _ _=>2*(4*v*m₀^2)) := avgAdd q (M N) _ _
      _ ≤ _ := by
        rw [avgScale]
        have right := avgConst (q:=q) (M:=M N) (c:=2*((4*v)*m₀^2))
          (by dsimp only [v];positivity) env
        nlinarith only [mul_le_mul_of_nonneg_left sieve (by norm_num : (0:ℝ)≤2),right]
  have arg (Q : ℕ) (t : ℕ×ZMod q) : (G Q t-P Q)^2 = m₀^2*error q p Q o.ask t := by
    rw [refEq]
    change (G Q t-m₀*bias (M N) Q)^2=m₀^2*(G Q t/m₀-bias (M N) Q)^2
    field_simp [m0.ne']
  have eq : avg q (M N) (fun Q t=>(G Q t-P Q)^2)=
      m₀^2*avg q (M N) (fun Q t=>error q p Q o.ask t) := by
    simp only [arg]
    exact avgScale q (M N) _ _
  rw [eq] at combine
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos m0)).mp (combine.trans_eq (mul_comm _ _))

end LateAuxiliaryWeightedProjection
#print axioms LateAuxiliaryWeightedProjection.prospective
