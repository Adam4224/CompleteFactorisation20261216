module

public import LateAuxiliaryRootLaw

@[expose] public section

/-! Astra 6.2. The original late auxiliary marked law dominates
nonnegative rational tests with the true finite normalization. -/
noncomputable section
namespace LateAuxiliaryMarkNormalization
open Filter Real Finset IntegerInputScales LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryLinks
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySquareExpansion
open AuxiliaryPrintedNativeMoments (weight)
open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (envLower)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 5000000
set_option maxRecDepth 14500

private theorem admissibleLabel {q M Q : ℕ} [NeZero q] (kind : q=1 ∨ q.Prime)
    {t : ℕ×ZMod q} (ht : t∈labels q M Q) : q=1 ∨ admissible q Q t.1 t.2 := by
  rcases kind with eq|pr
  · exact Or.inl eq
  · letI : Fact q.Prime := ⟨pr⟩
    exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))

private theorem averageOneLower {q M : ℕ} [NeZero q] (kind : q=1 ∨ q.Prime)
    (qM : q≤3*M/4) (env : 0<envSize M) :
    (1:ℝ)/2≤avg q M (fun _ _=>1) := by
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have countOne (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) :
      (q:ℝ)/2≤∑s : ZMod q, if IsUnit ((r:ZMod q)-(Q:ZMod q)*s) then (1:ℝ) else 0 := by
    rcases kind with rfl|pr
    · have uv (s : ZMod 1) : IsUnit ((r:ZMod 1)-(Q:ZMod 1)*s) := by
        have e : (r:ZMod 1)-(Q:ZMod 1)*s=1 := Subsingleton.elim _ _
        rw [e]
        exact isUnit_one
      simp only [uv,ite_true,sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card]
      norm_num
    · letI : Fact q.Prime := ⟨pr⟩
      let unit := FifthIncoming.fieldUnit q M Q qM
      have eq := FifthIncoming.fieldUnitVal qM hQ
      let root := (↑unit⁻¹ : ZMod q)*(r:ZMod q)
      have zeroIff (s : ZMod q) : ((r:ZMod q)-(Q:ZMod q)*s=0) ↔ s=root := by
        rw [sub_eq_zero,←eq]
        constructor
        · intro z
          dsimp only [root]
          rw [z,←mul_assoc,Units.inv_mul,one_mul]
        · intro z
          rw [z]
          dsimp only [root]
          rw [←mul_assoc,Units.mul_inv,one_mul]
      have same (s : ZMod q) :
          (if IsUnit ((r:ZMod q)-(Q:ZMod q)*s) then (1:ℝ) else 0) =
            if s∈(univ : Finset (ZMod q)).erase root then 1 else 0 := by
        simp only [isUnit_iff_ne_zero,ne_eq,zeroIff,mem_erase,mem_univ,and_true]
      simp_rw [same]
      rw [←sum_filter]
      have h : (univ : Finset (ZMod q)).filter (fun s=>s∈(univ : Finset (ZMod q)).erase root)=
          (univ : Finset (ZMod q)).erase root := by ext; simp
      rw [h,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ root),card_univ,ZMod.card,
        Nat.cast_sub pr.one_le,Nat.cast_one]
      have z : (2:ℝ)≤q := Nat.cast_le.mpr pr.two_le
      linarith only [z]
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) :
      ((offsets M).card:ℝ)*((q:ℝ)/2)≤∑_t∈labels q M Q,(1:ℝ) := by
    have z := sum_le_sum (s:=offsets M) (fun r _=>countOne Q hQ r)
    rw [labels,sum_filter,sum_product]
    simpa only [sum_const,nsmul_eq_mul] using z
  apply (le_div_iff₀ (mul_pos env qp)).mpr
  have z := sum_le_sum (s:=fieldPrimes M) per
  simp only [sum_const,nsmul_eq_mul] at z
  change _≤∑Q∈fieldPrimes M,∑_t∈labels q M Q,(1:ℝ)
  simp only [sum_const,nsmul_eq_mul]
  exact (by unfold envSize; ring : (1:ℝ)/2*(envSize M*(q:ℝ))=
    (fieldPrimes M).card*((offsets M).card*((q:ℝ)/2))).le.trans z

theorem original (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀(n q : ℕ) [Fact q.Prime],n+2=fieldDegree j N →
      baseCut j N≤q → q≤alphabet mainD 2048 N →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let M := fieldHeight j N
      let u := AuxiliaryActualRootLaw.sampler N large
      let mass := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
      1/8≤mass ∧ mass≤3 ∧ ∀G : ℕ→(ℕ×ZMod q)→ℝ,
        (∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤G Q t) →
        markedMean u M f (fun Q a s _=>G Q (a,s))/mass ≤24*avg q M G := by
  have h := (scalePos late (first j)).1
  have ht := AuxiliaryFieldGeometry.heightTop (du j) (scalePos late (first j)).2.1
  filter_upwards [LateAuxiliaryRootLaw.finite late,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) h).eventually_gt_atTop 2,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall,modulusBelowField late]
    with N tape qY M32 Mprice mod
  intro n q inst deg yq qcap large f M u mass
  have qp := inst.out.pos
  have q2 : 2<q := qY.trans_le yq
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qM : q≤3*M/4 := by
    change 4*alphabet mainD 2048 N < M at mod
    omega
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (envLower rh M32 Mprice)
  let w := weight (q:=q) N f
  have bounds (Q : ℕ) (a : ℕ) (s : ZMod q) (had : admissible q Q a s) :
      (1:ℝ)/(4*(q:ℝ))≤AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N (f Q a) s ∧
      (q:ℝ)*AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N (f Q a) s≤3 :=
    let h := tape n q Q a deg qcap (Or.inr ⟨inst.out,q2⟩) (f Q a) s (Or.inr had) (fun _=>0) (by simp)
    ⟨h.1,h.2.1⟩
  have supported (Q : ℕ) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      admissible q Q t.1 t.2 := by
    exact (admissibleLabel (Or.inr inst.out) ht).resolve_left inst.out.ne_one
  have per (Q : ℕ) (t : ℕ×ZMod q) (ht : t∈labels q M Q) : (1:ℝ)/4≤w Q t ∧ w Q t≤3 := by
    obtain ⟨l,u⟩ := bounds Q t.1 t.2 (supported Q t ht)
    refine ⟨?_,u⟩
    have g := mul_le_mul_of_nonneg_left l qR.le
    change _≤w Q t at g
    convert g using 1
    field_simp [qR.ne']
  have positive (Q : ℕ) (_hQ : Q∈fieldPrimes M) (a : ℕ) (_ha : a∈offsets M)
      (s : ZMod q) (had : admissible q Q a s) :
      0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N (f Q a) s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) qR)).trans_le (bounds Q a s had).1
  have test (G : ℕ→(ℕ×ZMod q)→ℝ) :
      markedMean u M f (fun Q a s _=>G Q (a,s))=avg q M (fun Q t=>w Q t*G Q t) := by
    have eq := AuxiliaryPrintedNativeMoments.markedTape large f (fun Q a s _=>G Q (a,s)) positive
    change _=markedMean u M f (fun Q a s _=>G Q (a,s)) at eq
    rw [←eq]
    unfold avg
    congr 1
    apply sum_congr rfl
    intro Q hQ
    apply sum_congr rfl
    intro t ht
    obtain ⟨a,s⟩ := t
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have z := positive Q hQ a hr s (supported Q (a,s) ht)
    have z' : 0<OriginalSignedRootTape.finiteMass N.size (noise N)
        (FifthChildRootLaw.event (Q:=Q) (r:=a) (f Q a) s) := by
      simpa only [AuxiliarySquareExpansion.mass,if_neg inst.out.ne_one] using z
    simp only [AuxiliaryFiniteTransfer.finite,if_neg inst.out.ne_one,OriginalUniformBandMix.rootMeanConst _ z'] <;> rfl
  have massEq : mass=avg q M w := by simpa only [mul_one] using test (fun _ _=>1)
  have ml : 1/8≤mass := by
    rw [massEq]
    have c := avgMono (q:=q) (M:=M) (f:=fun _ _=>((1:ℝ)/4)*1) (g:=w)
      (fun Q _ t ht=>by simpa only [mul_one] using (per Q t ht).1)
    rw [avgScale] at c
    have z := mul_le_mul_of_nonneg_left (averageOneLower (Or.inr inst.out) qM env)
      (by norm_num : (0:ℝ)≤1/4)
    exact (show (1:ℝ)/8≤(1/4)*(1/2) by norm_num).trans (z.trans c)
  refine ⟨ml,?_,?_⟩
  · rw [massEq]
    exact (avgMono (fun Q _ t ht=>(per Q t ht).2)).trans (avgConst (by norm_num) env)
  · intro G G0
    have mp : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le ml
    rw [test]
    apply (div_le_iff₀ mp).mpr
    have a := avgMono (q:=q) (M:=M) (f:=fun Q t=>w Q t*G Q t) (g:=fun Q t=>3*G Q t)
      (fun Q hQ t ht=>mul_le_mul_of_nonneg_right (per Q t ht).2 (G0 Q hQ t ht))
    rw [avgScale] at a
    have z := avgMono (q:=q) (M:=M) (f:=fun _ _=>0) (g:=G) G0
    have bg : 0≤avg q M G := by
      simpa only [avg,sum_const,nsmul_eq_mul,mul_zero,zero_div] using z
    have g := mul_le_mul_of_nonneg_left ml (mul_nonneg (by norm_num : (0:ℝ)≤24) bg)
    exact a.trans (by linarith only [g])

end LateAuxiliaryMarkNormalization
#print axioms LateAuxiliaryMarkNormalization.original
