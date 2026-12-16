module

public import LateAuxiliaryQuotaDensity
public import AuxiliaryCrossModulusPopulation
import all AuxiliaryCrossModulusPopulation

@[expose] public section

/-! Astra 6.2. Reciprocal counts across the actual late cofactor pools,
with both tag and modulus deletions on the original rational law. -/
noncomputable section
namespace LateAuxiliaryReciprocalPopulation
open Filter Real Finset IntegerInputScales FifthIncoming
open AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryDensity
open AuxiliaryTaggedPopulation
open FifthOwnRationalPopulation (timeTop workScale tops nums dens)
open private denominatorRoom eraseLoss from AuxiliaryCrossModulusPopulation
open scoped Topology Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 14500

theorem actual (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀q l p : ℕ,0<q → 0<p → p≤alphabet mainD 2048 N →
    (l=1 ∨ l.Prime ∧ baseCut j N≤l) →
    (q:ℝ)*LateAuxiliaryDensity.reference j R N q p≤4*(l:ℝ)*LateAuxiliaryDensity.reference j R N l p := by
  let ε := LateAuxiliaryQuotaDensity.slack j/2
  let s := 1/du j/(3*base j)+ε
  let t := (s+base j)/2
  have ep : 0<ε := half_pos (LateAuxiliaryQuotaDensity.slackPos j)
  have sa : s<base j := by
    have eq : 1/du j/(3*base j)=rationalLoss j := by unfold rationalLoss;rw [div_div];congr 1;ring
    dsimp only [s,ε]
    rw [eq]
    exact LateAuxiliaryQuotaDensity.relativeRoom late
  have ts : 0<t-s := sub_pos.mpr ((lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_two];exact add_lt_add_right sa s))
  have ta : t<base j := (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_two];exact add_lt_add_left sa (base j))
  obtain ⟨ap,dp,_⟩:=scalePos late R
  have wp := (ap.trans_le (LateAuxiliaryRows.all late R row).childLower).trans (LateAuxiliaryRows.all late R row).room
  have md : 0<mainD := by norm_num [mainD]
  have yL := (alphabetScale mainD (base j) md ap).eventually (lt_mem_nhds ta)
  have den := (AuxiliaryRationalReference.alphTop (du j) R.width dp wp).eventually
      (denominatorRoom rh)
  filter_upwards [AuxiliaryRationalNumerators.actual rh (du j) R.width mainD (base j) mainD 2048 ε
      dp wp md ap md (by norm_num) ep,
    yL,timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log 16/(t-s)),den,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0] with N numsL yl Hp big dL Mp
  intro q l p qp pp pcap lkind
  let V := widthAt j R N
  let M := fieldHeight j N
  let y := baseCut j N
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
  have form (x : ℕ) (xp : 0<(x:ℝ)) :
      (x:ℝ)*LateAuxiliaryDensity.reference j R N x p=(A x*C x)/(M:ℝ) := by
    change (x:ℝ)*(A x*C x/((x:ℝ)*M))=_
    field_simp [xp.ne',MR.ne'] <;> ring
  rw [mul_assoc,form q qR,form l lR]
  exact (div_le_div_of_nonneg_right prod MR.le).trans_eq (by ring)

end LateAuxiliaryReciprocalPopulation
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReciprocalPopulation.actual
