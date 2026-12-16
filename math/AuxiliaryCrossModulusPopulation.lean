module

public import AuxiliaryObservedTape

@[expose] public section

/-! Astra 6.2. Cross-modulus comparison of the exact tagged reference
populations, retaining both prescribed denominator erasures. -/
noncomputable section
namespace AuxiliaryCrossModulusPopulation
open Filter Real Finset IntegerInputScales FifthIncoming
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliarySignedScales
open AuxiliaryTaggedPopulation
open FifthOwnRationalPopulation (timeTop workScale tops nums dens)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

private theorem denominatorRoom (rh : RiemannHypothesis) :
    ∀ᶠ V : ℕ in atTop,∀l p : ℕ,1≤(keptDen V l p).card := by
  have nt : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have large := (tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp nt)
  filter_upwards [large.eventually_ge_atTop 32,eventually_ge_atTop (2:ℕ),AuxiliaryTaggedPopulation.den rh]
    with V big v2 den
  intro l p
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le v2)
  have logp := log_pos (Nat.one_lt_cast.mpr ((by decide : 1<2).trans_le v2))
  change 32≤exp (log (V:ℝ))/(log (V:ℝ))^1 at big
  rw [exp_log vp,pow_one] at big
  have one : (1:ℝ)≤(V:ℝ)/(32*log (V:ℝ)) := (le_div_iff₀ (mul_pos (by norm_num) logp)).mpr
    (by simpa only [one_mul] using (le_div_iff₀ logp).mp big)
  exact Nat.one_le_cast.mp (one.trans (den l p))

private theorem eraseLoss (a : ℕ) (S : Finset ℕ) : S.card≤(S.erase a).card+1 := by
  by_cases h : a∈S
  · rw [card_erase_of_mem h];omega
  · rw [Finset.erase_eq_of_notMem h];omega

theorem actual (rh : RiemannHypothesis) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀q l p : ℕ,0<q → 0<p → p≤alphabet mainD 2048 N →
    (l=1 ∨ l.Prime ∧ alphabet mainD a N≤l) →
    (q:ℝ)*AuxiliaryTwentyReferences.ref R N q p≤4*(l:ℝ)*AuxiliaryTwentyReferences.ref R N l p := by
  let ε := (a-1/d/(3*a))/2
  let s := 1/d/(3*a)+ε
  let t := (s+a)/2
  have ep : 0<ε := by dsimp only [ε];linarith only [constants.2.2.2]
  have sa : s<a := by dsimp only [s,ε];linarith only [constants.2.2.2]
  have ts : 0<t-s := sub_pos.mpr ((lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_two];exact add_lt_add_right sa s))
  have ta : t<a := (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_two];exact add_lt_add_left sa a)
  have yL := (alphabetScale mainD a constants.2.2.1 constants.2.1).eventually (lt_mem_nhds ta)
  have den := (AuxiliaryRationalReference.alphTop d (value R.width) constants.1 (realRow row).1).eventually
      (denominatorRoom rh)
  filter_upwards [AuxiliaryRationalNumerators.actual rh d (value R.width) mainD a mainD 2048 ε
      constants.1 (realRow row).1 constants.2.2.1 constants.2.1 constants.2.2.1 (by norm_num) ep,
    yL,timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log 16/(t-s)),den,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0] with N numsL yl Hp big dL Mp
  intro q l p qp pp pcap lkind
  let V := alphabet d (value R.width) N
  let M := height d N
  let y := alphabet mainD a N
  let z := tops M V p
  let A := fun j=>((tagNumerators j y M V p).card:ℝ)
  let C := fun j=>((keptDen V j p).card:ℝ)
  let U := ((nums y M V p).card:ℝ)
  let W := (((dens V).erase p).card:ℝ)
  have ln : 0<l := lkind.elim (fun h=>h ▸ (by decide)) (fun b=>b.1.pos)
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have lR : 0<(l:ℝ) := Nat.cast_pos.mpr ln
  have MR : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have Aq : A q≤U := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨r,s,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨r,s,Nat.coprime_one_right _⟩
  have Al : U≤2*A l := by
    rcases lkind with eq|⟨lp,ly⟩
    · subst l
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
    · obtain ⟨_,a⟩ := numsL p pp pcap
      change (z:ℝ)*exp (-(s*H N))/8≤U at a
      have y0 : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      have qlow := ((lt_div_iff₀ Hp).mp yl).le.trans (log_le_log y0 (Nat.cast_le.mpr ly))
      have pay := (div_le_iff₀ ts).mp big
      have qbig : 16*exp (s*H N)≤(l:ℝ) :=
        (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) lR).mp (by
          rw [log_mul (by norm_num) (exp_pos _).ne',log_exp];linarith only [qlow,pay])
      have del : U≤A l+((z/l:ℕ):ℝ) := by dsimp only [U,A,z];exact_mod_cast AuxiliaryTaggedPopulation.eraseTag l p y M V lp
      have drop : ((z/l:ℕ):ℝ)≤(z:ℝ)*exp (-(s*H N))/16 := calc
        _ ≤ (z:ℝ)/l := Nat.cast_div_le
        _ ≤ (z:ℝ)/(16*exp (s*H N)) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) (exp_pos _)) qbig
        _ = _ := by rw [exp_neg];ring
      linarith only [a,del,drop]
  have Cq : C q≤W := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro b hb
    obtain ⟨neq,hb⟩ := mem_erase.mp hb
    exact mem_erase.mpr ⟨neq,(mem_erase.mp hb).2⟩
  have Cl : W≤2*C l := by
    have up := eraseLoss l ((dens V).erase p)
    have eq : ((dens V).erase p).erase l=keptDen V l p := by ext b;simp only [keptDen,mem_erase];tauto
    rw [eq] at up
    have z : W≤C l+1 := by dsimp only [W,C];exact_mod_cast up
    have p : (1:ℝ)≤C l := Nat.one_le_cast.mpr (dL l p)
    linarith only [z,p]
  have prod : A q*C q≤(2*A l)*(2*C l) := mul_le_mul (Aq.trans Al) (Cq.trans Cl)
    (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have form (j : ℕ) (jp : 0<(j:ℝ)) :
      (j:ℝ)*AuxiliaryTwentyReferences.ref R N j p=(A j*C j)/(M:ℝ) := by
    change (j:ℝ)*(A j*C j/((j:ℝ)*M))=_
    field_simp [jp.ne',MR.ne'] <;> ring
  rw [mul_assoc,form q qR,form l lR]
  exact (div_le_div_of_nonneg_right prod MR.le).trans_eq (by ring)

end AuxiliaryCrossModulusPopulation
#print axioms AuxiliaryCrossModulusPopulation.actual
