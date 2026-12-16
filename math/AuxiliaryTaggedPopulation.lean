module

public import AuxiliaryRationalNumerators

@[expose] public section

/-! Astra 6.2. The actual numerator and denominator populations after
removing the incoming modulus and the prescribed source prime. -/
noncomputable section
namespace AuxiliaryTaggedPopulation
open Filter Finset Real IntegerInputScales AuxiliaryPrintedScales
open FifthIncoming FifthOwnRationalPopulation
open scoped Topology Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

def keptDen (V q p : ℕ) := ((dens V).erase q).erase p
def reference (q p y M V : ℕ) :=
  ((tagNumerators q y M V p).card:ℝ)*(keptDen V q p).card/((q:ℝ)*M)

theorem eraseTag (q p y M V : ℕ) (qp : q.Prime) :
    (nums y M V p).card≤(tagNumerators q y M V p).card+tops M V p/q := by
  let l := (M*V-1)/(16*p)
  let z := tops M V p
  let S := (Ioc l z).filter (SmoothIntervals.smooth y)
  have all : nums y M V p=S := by
    ext x
    simp only [S,l,z,tops,nums,tagNumerators,SmoothDenominatorMarginal.numerators,mem_filter,
      Nat.coprime_one_right,and_true]
    simp
  have keep : S.filter (fun v=>v.Coprime q)=tagNumerators q y M V p := by
    ext x
    simp only [S,l,z,tops,tagNumerators,SmoothDenominatorMarginal.numerators,mem_filter,and_assoc]
  have drop : S.filter (fun v=>¬v.Coprime q)=(Ioc l z).filter (fun v=>SmoothIntervals.smooth y v ∧ ¬v.Coprime q) := by
    ext x
    simp only [S,mem_filter,and_assoc]
  have h := card_filter_add_card_filter_not (s:=S) (p:=fun v=>v.Coprime q)
  rw [keep,drop] at h
  rw [all,←h]
  exact Nat.add_le_add_left (smoothPruning qp) _

theorem numerator (rh : RiemannHypothesis) (δ E δa A δr R ε : ℝ)
    (dp : 0<δ) (ep : 0<E) (da : 0<δa) (aa : 0<A) (dr : 0<δr) (rp : 0<R) (slack : 0<ε)
    (room : 1/δ/(3*A)+ε<A) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ, 0<p → p≤alphabet δr R N →
    (q=1 ∨ q.Prime ∧ alphabet δa A N≤q) →
    let m := height δ N
    let V := alphabet δ E N
    let y := alphabet δa A N
    let z := tops m V p
    0<z ∧ (z:ℝ)*exp (-((1/δ/(3*A)+ε)*H N))/16≤(tagNumerators q y m V p).card := by
  let s := 1/δ/(3*A)+ε
  let t := (A+s)/2
  have ts : 0<t-s := by dsimp only [t,s];linarith only [room]
  have yL := (alphabetScale δa A da aa).eventually (lt_mem_nhds (show t<A by dsimp only [t,s];linarith only [room]))
  filter_upwards [AuxiliaryRationalNumerators.actual rh δ E δa A δr R ε dp ep da aa dr rp slack,
    yL,timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log 16/(t-s))] with N base yl Hp big
  intro q p pp pcap cond m V y z
  obtain ⟨zp,a⟩ := base p pp pcap
  change (z:ℝ)*exp (-(s*H N))/8≤(nums y m V p).card at a
  refine ⟨zp,?_⟩
  rcases cond with rfl|⟨qp,yq⟩
  · change (z:ℝ)*exp (-(s*H N))/16≤(nums y m V p).card
    linarith only [a,mul_nonneg (Nat.cast_nonneg z) (exp_pos (-(s*H N))).le]
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have y0 : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qlow := ((lt_div_iff₀ Hp).mp yl).le.trans (log_le_log y0 (Nat.cast_le.mpr yq))
  have pay := (div_le_iff₀ ts).mp big
  have qbig : 16*exp (s*H N)≤(q:ℝ) :=
    (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) q0).mp (by
      rw [log_mul (by norm_num) (exp_pos _).ne',log_exp];linarith only [qlow,pay])
  have cut := eraseTag q p y m V qp
  have del : ((nums y m V p).card:ℝ)≤(tagNumerators q y m V p).card+((z/q:ℕ):ℝ) := by exact_mod_cast cut
  have drop : ((z/q:ℕ):ℝ)≤(z:ℝ)*exp (-(s*H N))/16 := calc
    _ ≤ (z:ℝ)/q := Nat.cast_div_le
    _ ≤ (z:ℝ)/(16*exp (s*H N)) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) (exp_pos _)) qbig
    _ = _ := by rw [exp_neg];ring
  change (z:ℝ)*exp (-(s*H N))/16≤_
  linarith only [drop,del,a]

theorem den (rh : RiemannHypothesis) : ∀ᶠ V : ℕ in atTop,∀q p : ℕ,
    (V:ℝ)/(32*log (V:ℝ))≤(keptDen V q p).card := by
  have nt : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow := (tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp nt)
  filter_upwards [MainInternalRational.largeDen rh,grow.eventually_ge_atTop 64,eventually_gt_atTop (1:ℕ)] with V base big v1
  intro q p
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<1).trans v1)
  have logp := log_pos (Nat.one_lt_cast.mpr v1)
  have enough : (64:ℝ)≤(V:ℝ)/log (V:ℝ) := by simpa only [Function.comp_apply,exp_log vp,pow_one] using big
  have h : (V:ℝ)/(16*log (V:ℝ))≤(dens V).card := (base 2 Nat.prime_two).trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  have lost (a : ℕ) (S : Finset ℕ) : S.card≤(S.erase a).card+1 := by
    by_cases hit : a∈S
    · rw [card_erase_of_mem hit];omega
    · rw [Finset.erase_eq_of_notMem hit];omega
  have q1 := lost q (dens V)
  have p1 := lost p ((dens V).erase q)
  have lower : ((dens V).card:ℝ)≤(keptDen V q p).card+2 := by
    exact_mod_cast (show (dens V).card≤(keptDen V q p).card+2 by dsimp only [keptDen];omega)
  have cost : (2:ℝ)≤(V:ℝ)/(32*log (V:ℝ)) := (le_div_iff₀ (mul_pos (by norm_num) logp)).mpr (by
    linarith only [(le_div_iff₀ logp).mp enough])
  rw [show (V:ℝ)/(16*log (V:ℝ))=2*((V:ℝ)/(32*log (V:ℝ))) by ring] at h
  linarith only [h,lower,cost]

theorem topLower (m V p : ℕ) (zp : 0<tops m V p) :
    (m:ℝ)*V/(16*p)≤(tops m V p:ℝ) := by
  let z := tops m V p
  have eq : ⌊(m:ℝ)*V/(8*p)⌋₊=z := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,z,tops] using Nat.floor_div_eq_div (K:=ℝ) (m*V) (8*p)
  have h := Nat.lt_floor_add_one ((m:ℝ)*V/(8*p))
  rw [eq] at h
  have l : (1:ℝ)≤z := Nat.one_le_cast.mpr zp
  have eq' : (m:ℝ)*V/(16*p)=((m:ℝ)*V/(8*p))/2 := by ring
  rw [eq']
  linarith only [h,l]

end AuxiliaryTaggedPopulation
#print axioms AuxiliaryTaggedPopulation.numerator
#print axioms AuxiliaryTaggedPopulation.den
