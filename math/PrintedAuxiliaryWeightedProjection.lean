module

public import LateAuxiliaryWeightedSieve
public import PrintedAuxiliaryNumeratorScale
public import PrintedAuxiliaryDenominatorReference

@[expose] public section

/-! Astra 6.2. Denominator-weighted prospective counts on every displayed auxiliary rational grid. -/
noncomputable section
namespace PrintedAuxiliaryWeightedProjection
open Filter Real Finset IntegerInputScales FifthIncoming
open AuxiliaryPrintedProfile AuxiliaryPrintedScales AuxiliaryTwentyReferences AuxiliaryFieldGeometry
open AuxiliaryDividedAnchors (exponent)
open AuxiliarySignedScales (parentExp)
open LateAuxiliaryWeightedRationalCore AuxiliaryDenominatorDensity PrintedAuxiliaryDenominatorReference
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open AuxiliaryTaggedPopulation (keptDen)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (envLower primePrice timeTop workTop workScale tops)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

def bias (M Q : ℕ) : ℝ := (M:ℝ)/Q.totient

def error (r : Row) {N : ℕ} (q p Q : ℕ)
    (o : Request (exponent r N)) (t : ℕ×ZMod q) : ℝ :=
  let M := height d N
  let V := alphabet d (value r.width) N
  let c := fun b=>AuxiliaryDenominatorDensity.denominator r N q b o
  (weightedCount q p (alphabet mainD a N) M V Q c t/
     weightedReference r N q p o-bias M Q)^2

theorem principalFactor {R : Row} {N q p Q : ℕ}
    (Mp : 0<height d N) (o : Request (exponent R N)) :
    let M := height d N
    qPrincipal q p (alphabet mainD a N) M (alphabet d (value R.width) N) Q (fun b=>denominator R N q b o) =
      weightedReference R N q p o*bias M Q := by
  intro M
  let num := (tagNumerators q (alphabet mainD a N) M (alphabet d (value R.width) N) p).card*
    (∑ b∈keptDen (alphabet d (value R.width) N) q p,AuxiliaryDenominatorDensity.denominator R N q b o)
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


theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {r : Row} (row : r∈table) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests r N q p →
      ∀o : Mode (parentExp r N) (exponent r N) ω ω0,
      avg q (height d N) (fun Q t=>error r q p Q o.ask t)≤
        2*exp (-(7/10:ℝ)*H N)+8*exp (-workScale N/16) := by
  obtain ⟨C,C0,principal⟩ := LateAuxiliaryWeightedRationalCore.principal grh
  obtain ⟨d0,b0,md,_⟩:=constants
  let K := exp (160*8192+1)
  let η : ℝ := 7/10
  have Kp : 0<K := exp_pos _
  have ηp : 0<(1/100:ℝ) := by norm_num
  have v0 := (realRow row).1
  let M := height d
  let V := alphabet d (value r.width)
  let y := alphabet mainD a
  have ht := AuxiliaryFieldGeometry.heightTop d d0
  filter_upwards [LateAuxiliaryWeightedSieve.overhead d (value r.width) (K^2) (1/100) d0 v0 (sq_pos_of_pos Kp) ηp,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall,
    LateAuxiliaryWeightedSieve.space d mainD a d0 md b0,
    LateAuxiliaryWeightedSieve.space d d (value r.width) d0 d0 v0,
    LateAuxiliaryWeightedSieve.space d mainD 2048 d0 md (by norm_num),
    requestCaps row,AuxiliaryActualBudget.trueReference rh row,
    PrintedAuxiliaryNumeratorScale.relative rh row C C0,
    AuxiliaryDenominatorActual.siteBounded rh row ω ω0,
    component rh grh row ω ω0,timeTop.eventually_gt_atTop 0] with N sieveBounds M32 Mprice yfit Vfit capSpace caps
      count large compare solid Hp
  intro q p _ pp pc cond req o
  let c := fun b => denominator r N q b o.ask
  let B := keptDen (V N) q p
  let U := tagNumerators q (y N) (M N) (V N) p
  let m := AuxiliaryTwentyReferences.ref r N q p
  let m₀ := weightedReference r N q p o.ask
  let P := fun Q => qPrincipal q p (y N) (M N) (V N) Q c
  let G := fun Q => weightedCount q p (y N) (M N) (V N) Q c
  let F := fun Q => projected q p (y N) (M N) (V N) Q c
  have q0 := NeZero.pos q
  have Mp : 0<M N := (by decide : 0<32).trans_le M32
  obtain ⟨_,qc,pcap⟩ := caps q p q0 pp req
  have fit : max (max p q) (max (y N) (V N))≤3*(M N)/4 := by
    rw [max_le_iff,max_le_iff,max_le_iff]
    refine ⟨⟨pcap.trans capSpace.2,qc.trans capSpace.2⟩,yfit.2,Vfit.2⟩
  have den (b : ℕ) (hb : b∈B) : b∈childDenominators (V N) :=
    mem_of_mem_erase (mem_of_mem_erase hb)
  have mk (b : ℕ) (hb : b∈B) : {s : AuxiliaryOuterReferences.Site (M N) (V N) // s.b=b} := by
    have bp : (V N:ℝ)/2≤b := by
      have lo := (denominatorData (den b hb)).2.1
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show V N≤b*2 by omega)
    exact ⟨boxSite r N b Mp bp (denominatorLe (den b hb)),rfl⟩
  have c0 (b : ℕ) (_hb : b∈B) : 0≤c b := refNonneg o.ask _ _
  have similar (b : ℕ) (hb : b∈B) (b' : ℕ) (hb' : b'∈B) : c b≤K*c b' := by
    have z := compare q (mk b' hb').val (mk b hb).val o q0 qc
    change AuxiliaryDenominatorDensity.denominator r N q (mk b hb).val.b o.ask≤
      K*AuxiliaryDenominatorDensity.denominator r N q (mk b' hb').val.b o.ask at z
    rw [(mk b hb).property,(mk b' hb').property] at z
    exact z
  have mpos : 0<m := (exp_pos _).trans_le (count q p pp cond req)
  have m0 : 0<m₀ := (exp_pos _).trans_le (solid q p pp cond req o)
  have env : 0<envSize (M N) := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr Mp))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (envLower rh M32 Mprice)
  have refEq (Q : ℕ) : P Q = m₀*bias (M N) Q := principalFactor (R:=r) (N:=N) (q:=q) (p:=p) (Q:=Q) Mp o.ask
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
    apply (div_le_iff₀ mpos).mpr
    refine h.trans ?_
    have k := mul_le_mul_of_nonneg_left hh (exp_pos (-η*H N)).le
    rw [←exp_add] at k
    have k' : exp ((1/100:ℝ)*H N)≤exp ((-(η)*H N)+(72/100:ℝ)*H N) := by
      rw [exp_le_exp]
      dsimp only [η]
      have H0 : 0≤H N := Hp.le
      linarith only [H0]
    exact k'.trans k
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
  have arg (Q : ℕ) (t : ℕ×ZMod q) : (G Q t-P Q)^2 = m₀^2*error r q p Q o.ask t := by
    rw [refEq]
    change (G Q t-m₀*bias (M N) Q)^2=m₀^2*(G Q t/m₀-bias (M N) Q)^2
    field_simp [m0.ne']
  have eq : avg q (M N) (fun Q t=>(G Q t-P Q)^2)=
      m₀^2*avg q (M N) (fun Q t=>error r q p Q o.ask t) := by
    simp only [arg]
    exact avgScale q (M N) _ _
  rw [eq] at combine
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos m0)).mp (combine.trans_eq (mul_comm _ _))


end PrintedAuxiliaryWeightedProjection
#print axioms PrintedAuxiliaryWeightedProjection.prospective
