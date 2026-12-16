module

public import DyadicSearchLaw
public import Mathlib.Data.Nat.Size
public import FifthChildRootLaw
public import IntegerInputScales

@[expose] public section

/-! Astra 6.2. Signed finite observables on the same completed coefficient tape
as a prescribed affine root. The error pays the root likelihood once. -/
noncomputable section
namespace OriginalSignedRootTape
open Real
open Filter IntegerInputScales
open scoped Classical Topology
set_option maxHeartbeats 1200000

private theorem ratio {p P u U ε L : ℝ} (lp : 0<L) (lower : L≤p) (small : 2*ε≤L)
    (mass : |P-p|≤ε) (obs : |U-u|≤ε) (bound : |u|≤p) :
    L/2≤P ∧ |U/P-u/p|≤4*ε/L := by
  have pp := lp.trans_le lower
  have plu : L/2≤P := by linarith only [(abs_le.mp mass).1,lower,small]
  have Pp : 0<P := (half_pos lp).trans_le plu
  have ε0 := (abs_nonneg _).trans mass
  refine ⟨plu,?_⟩
  have cross : U/P-u/p=((U-u)+(u/p)*(p-P))/P := by
    field_simp [Pp.ne',pp.ne']
    ring
  have ub : |u/p|≤1 := by
    rw [abs_div,abs_of_pos pp,div_le_one pp]
    exact bound
  have add : |(U-u)+(u/p)*(p-P)|≤2*ε := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_sub_comm p P]
    have mm := mul_le_mul ub mass (abs_nonneg _) zero_le_one
    linarith only [obs,mm]
  rw [cross,abs_div,abs_of_pos Pp]
  exact (div_le_div_of_nonneg_right add Pp.le).trans
    ((div_le_div_of_nonneg_left (by positivity : 0≤2*ε) (half_pos lp) plu).trans_eq (by ring))

def mass {d : ℕ} (σ : ℕ) (R : Set (Fin d→ℤ)) :=
  FibreWeights.mean (CoefficientLaw.raw σ) (R.indicator (fun _ => (1:ℝ)))

def finiteMass {d : ℕ} (j σ : ℕ) (R : Set (Fin d→ℤ)) :=
  DyadicCoefficientDraw.tape σ j d (DyadicSearchLaw.completed (R.indicator (fun _ => (1:ℝ))))

def finiteMean {d : ℕ} (j σ : ℕ) (R : Set (Fin d→ℤ)) (f : (Fin d→ℤ)→ℝ) :=
  DyadicCoefficientDraw.tape σ j d (DyadicSearchLaw.completed (R.indicator f))/finiteMass j σ R

theorem compare {d : ℕ} (j σ : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (R : Set (Fin d→ℤ)) (f : (Fin d→ℤ)→ℝ) (hf : ∀c,|f c|≤1) {L : ℝ}
    (lp : 0<L) (lower : L≤mass σ R) (small : 4*exp (-(j:ℝ)^10)≤L) :
    L/2≤finiteMass j σ R ∧
    |finiteMass j σ R-mass σ R|≤2*exp (-(j:ℝ)^10) ∧
    |finiteMean j σ R f-FibreWeights.conditioned (CoefficientLaw.raw σ) id R f|≤
      8*exp (-(j:ℝ)^10)/L := by
  have s1 : (1:ℝ)≤σ := Nat.one_le_cast.mpr sp
  let w := CoefficientLaw.raw (k:=d) (σ:ℝ)
  let u := R.indicator (fun _ => (1:ℝ))
  let g := R.indicator f
  have safe (c) : |g c|≤u c := by
    by_cases h : c∈R <;> simp [u,g,Set.indicator,h,hf]
  have ue (c) : |u c|≤1 := by
    by_cases h : c∈R <;> simp [u,Set.indicator,h]
  have ge (c) : |g c|≤1 :=
    (safe c).trans ((le_abs_self _).trans (ue c))
  have W := CoefficientLaw.summable (k:=d) s1
  have wz (c) : 0≤w c := (exp_pos _).le
  have totalp : 0<∑'c,w c := FibreWeights.positive W wz (j := fun _ => 0) (exp_pos _)
  have maxG : |FibreWeights.mean w g|≤FibreWeights.mean w u := by
    unfold FibreWeights.mean
    rw [abs_div,abs_of_pos totalp]
    apply div_le_div_of_nonneg_right _ totalp.le
    have G := CoefficientLaw.boundedMul W wz g ge
    have U := CoefficientLaw.boundedMul W wz u ue
    rw [←Real.norm_eq_abs]
    apply (norm_tsum_le_tsum_norm G.norm).trans
    exact G.norm.tsum_le_tsum (fun c => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wz c)]
      exact mul_le_mul_of_nonneg_left (safe c) (wz c)) U
  have massError := DyadicSearchLaw.originalSigned j σ d jl sp dj u ue
  have obsError := DyadicSearchLaw.originalSigned j σ d jl sp dj g ge
  have exactRatio : FibreWeights.mean w g/FibreWeights.mean w u=
      FibreWeights.conditioned w id R f := by
    unfold FibreWeights.mean FibreWeights.conditioned
    exact div_div_div_cancel_right₀ totalp.ne' _ _
  have sh : 2*(2*exp (-(j:ℝ)^10))≤L := by linarith only [small]
  have result := ratio lp lower sh massError obsError maxG
  refine ⟨result.1,massError,?_⟩
  have term := result.2
  change |finiteMean j σ R f-FibreWeights.mean w g/FibreWeights.mean w u|≤_ at term
  rw [exactRatio] at term
  exact term.trans_eq (by ring)

/-- In the one-root case the signed comparison costs order q times the
original absolute tape error. The upper bound retains the same root mask. -/
theorem oneRoot {d : ℕ} (j σ q : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j) (qp : 0<q)
    (R : Set (Fin d→ℤ)) (f : (Fin d→ℤ)→ℝ) (hf : ∀c,|f c|≤1)
    (lo : 1/(2*(q:ℝ))≤mass σ R) (hi : mass σ R≤2/(q:ℝ))
    (small : 4*exp (-(j:ℝ)^10)≤1/(2*(q:ℝ))) :
    1/(4*(q:ℝ))≤finiteMass j σ R ∧ (q:ℝ)*finiteMass j σ R≤3 ∧
    |finiteMean j σ R f-FibreWeights.conditioned (CoefficientLaw.raw σ) id R f|≤
      16*(q:ℝ)*exp (-(j:ℝ)^10) := by
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  obtain ⟨lower,diff,signed⟩ := compare j σ jl sp dj R f hf (by positivity) lo small
  refine ⟨lower.trans_eq' (by ring),?_,signed.trans_eq (by field_simp <;> ring)⟩
  have small2 : 2*exp (-(j:ℝ)^10)≤1/(q:ℝ) := by
    have b : 1/(2*(q:ℝ))≤1/(q:ℝ) :=
      one_div_le_one_div_of_le qr (by linarith only [qr])
    linarith only [small.trans b,exp_pos (-(j:ℝ)^10)]
  have upper : finiteMass j σ R≤3/(q:ℝ) := by
    have e : (2:ℝ)/q+1/q=3/q := by ring
    linarith only [(abs_le.mp diff).2,hi,small2,e]
  exact (mul_le_mul_of_nonneg_left upper qr.le).trans_eq (by field_simp)

theorem precision {j q : ℕ} (jl : 64≤j) (qp : 0<q) (qj : q≤2^j) :
    4*exp (-(j:ℝ)^10)≤1/(2*(q:ℝ)) := by
  have jp : (64:ℝ)≤j := by exact_mod_cast jl
  have qpos : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qlog := log_le_log qpos (show (q:ℝ)≤(2:ℝ)^j by exact_mod_cast qj)
  rw [log_pow] at qlog
  have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lg : log (8*(q:ℝ))≤(j:ℝ)^10 := by
    rw [log_mul (by norm_num) qpos.ne']
    have logBound := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg j)
    have big : (j:ℝ)^2≤(j:ℝ)^10 := pow_le_pow_right₀ (by linarith only [jp]) (by decide)
    nlinarith only [qlog,logBound,big,jp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have a := exp_le_exp.mpr (show log (8*(q:ℝ))-(j:ℝ)^10≤0 by linarith only [lg])
  rw [exp_sub,exp_log (mul_pos (by norm_num) qpos),exp_zero] at a
  have b := (div_le_iff₀ (exp_pos ((j:ℝ)^10))).mp a
  rw [one_mul] at b
  rw [exp_neg]
  apply (le_div_iff₀ (mul_pos (by norm_num) qpos)).mpr
  have c := (div_le_iff₀ (exp_pos ((j:ℝ)^10))).mpr (by linarith only [b] :
    4*(2*(q:ℝ))≤1*exp ((j:ℝ)^10))
  refine Eq.trans_le ?_ c
  rw [div_eq_mul_inv]
  ring

theorem affineRoot {n q Q r : ℕ} [Fact q.Prime] (j σ : ℕ) (jl : 64≤j) (sp : 0<σ)
    (degree : n+2≤j) (qj : q≤2^j) (odd : 2<q) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (ad : FifthIncoming.admissible q Q r s) (flat : 2≤(σ:ℝ)/q)
    (wide : log (1024*((n+2:ℕ):ℝ)+1024)≤Real.pi*((σ:ℝ)/q)^2)
    (F : (Fin (n+2)→ℤ)→ℝ) (F1 : ∀c,|F c|≤1) :
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    1/(4*(q:ℝ))≤finiteMass j σ R ∧ (q:ℝ)*finiteMass j σ R≤3 ∧
    |finiteMean j σ R F-FibreWeights.conditioned (CoefficientLaw.raw σ) id R F|≤
      16*(q:ℝ)*exp (-(j:ℝ)^10) := by
  intro R
  let g := FifthChildRootLaw.system f s odd ad
  have sizes := FifthChildRootLaw.systemSize f s odd ad
  have eventEq := FifthChildRootLaw.systemEvent f s odd ad
  have width : log (1024*(((n+2:ℕ):ℝ)+1))≤Real.pi*((σ:ℝ)/q)^2 := by
    rwa [show (1024:ℝ)*(((n+2:ℕ):ℝ)+1)=1024*((n+2:ℕ):ℝ)+1024 by ring]
  have s1 : (1:ℝ)≤σ := Nat.one_le_cast.mpr sp
  have law := g.mass s1 (sizes.1.symm ▸ flat) (sizes.1.symm ▸ width)
  dsimp only at law
  rw [show g.index=q from sizes.2,show g.event=R from eventEq] at law
  have p : 0<q := (Fact.out : q.Prime).pos
  exact oneRoot j σ q jl sp degree p R F F1
    (by simpa only [mass,FibreWeights.mean,VectorCoefficientLaw.normalization s1 (n+2)] using law.1)
    (by simpa only [mass,FibreWeights.mean,VectorCoefficientLaw.normalization s1 (n+2)] using law.2)
    (precision jl p qj)

theorem precisionRate (ρ : ℝ) (ρ0 : 0≤ρ) : ∀ᶠ N : ℕ in atTop,∀ q : ℕ,0<q →
    q≤2^N.size → ∀ b : ℝ, exp (-ρ*H N)≤b →
    16*(q:ℝ)*exp (-(N.size:ℝ)^10)≤b^2*(D N)^(-8*B N) := by
  have jTop : Tendsto (fun N : ℕ => (N.size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp InputDegreeScale.sizeTop
  filter_upwards [geometry,schedule ρ,eventually_gt_atTop (0:ℕ),
    jTop.eventually_ge_atTop (2*ρ+64)] with N geo sc np jbig
  intro q qp qj b bd
  let j := (N.size:ℝ)
  have jpos : 0<j := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have qpos : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have dp : 0<D N := zero_lt_one.trans_le geo.1
  have lam0 : 0<lam N := zero_lt_one.trans_le geo.2.1
  have logN : log (N:ℝ)≤j := by
    have lp := log_le_log (Nat.cast_pos.mpr np : (0:ℝ)<N)
      (show (N:ℝ)≤(2:ℝ)^N.size by exact_mod_cast (Nat.lt_size_self N).le)
    have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    rw [log_pow] at lp
    exact lp.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg N.size))
  have HJ : H N≤j := by
    unfold H
    have a := mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (1/3:ℝ)≤1)) lam0.le
    have id : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ lam0.ne'
    rw [rpow_one,id] at a
    exact a.trans logN
  have hB : 8*B N*log (D N)≤j := by
    obtain ⟨_,L16,_,_,_,_,H16,BL,_,_⟩ := sc
    have L1 : 1≤L N := by linarith only [L16]
    have ll : (L N)^5≤(L N)^16 := pow_le_pow_right₀ L1 (by decide)
    exact BL.trans ((div_le_self (pow_nonneg (zero_le_one.trans L1) _) (by norm_num)).trans
      (ll.trans (H16.trans HJ)))
  have logQ : log (q:ℝ)≤j := by
    have lp := log_le_log qpos (show (q:ℝ)≤(2:ℝ)^N.size by exact_mod_cast qj)
    have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    rw [log_pow] at lp
    exact lp.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg N.size))
  have margin : log 16+log (q:ℝ)-j^10≤-(2*ρ*H N)-8*B N*log (D N) := by
    have log16 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
    have h := mul_le_mul_of_nonneg_left HJ (by linarith only [ρ0] : 0≤2*ρ)
    have js := mul_le_mul_of_nonneg_right (show 2*ρ+3≤j by linarith only [jbig]) jpos.le
    have p : 1≤j := by linarith only [jbig,ρ0]
    have w : j^2≤j^10 := pow_le_pow_right₀ p (by decide)
    nlinarith only [hB,logQ,log16,h,js,p,w,jbig,ρ0]
  have e := exp_le_exp.mpr margin
  have h : 16*(q:ℝ)*exp (-(N.size:ℝ)^10)≤(exp (-ρ*H N))^2*(D N)^(-8*B N) := by
    convert e using 1
    · change 16*(q:ℝ)*exp (-j^10)=exp (log 16+log (q:ℝ)-j^10)
      rw [sub_eq_add_neg,exp_add,exp_add,exp_log (by norm_num),exp_log qpos]
    · rw [rpow_def_of_pos dp,pow_two,←exp_add,←exp_add]
      congr 1
      ring
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le bd 2)
    (rpow_nonneg dp.le _))

theorem signedProduct {n q Q r : ℕ} [Fact q.Prime] (j σ : ℕ) (jl : 64≤j) (sp : 0<σ)
    (degree : n+2≤j) (qj : q≤2^j) (odd : 2<q) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (ad : FifthIncoming.admissible q Q r s) (flat : 2≤(σ:ℝ)/q)
    (wide : log (1024*((n+2:ℕ):ℝ)+1024)≤Real.pi*((σ:ℝ)/q)^2)
    (F U G V : (Fin (n+2)→ℤ)→ℝ)
    (F1 : ∀c,0≤F c ∧ F c≤1) (U1 : ∀c,0≤U c ∧ U c≤1)
    (G1 : ∀c,0≤G c ∧ G c≤1) (V1 : ∀c,0≤V c ∧ V c≤1) :
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let P := fun c => (F c-U c)*(G c-V c)
    |finiteMean j σ R P|≤
      |FibreWeights.conditioned (CoefficientLaw.raw σ) id R P|+16*(q:ℝ)*exp (-(j:ℝ)^10) := by
  intro R P
  have small (c) : |P c|≤1 := by
    dsimp only [P]
    rw [abs_mul]
    have u : |F c-U c|≤1 := abs_le.mpr (by constructor <;> linarith only [(F1 c).1,(F1 c).2,(U1 c).1,(U1 c).2])
    have v : |G c-V c|≤1 := abs_le.mpr (by constructor <;> linarith only [(G1 c).1,(G1 c).2,(V1 c).1,(V1 c).2])
    exact (mul_le_mul u v (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h := (affineRoot j σ jl sp degree qj odd f s ad flat wide P small).2.2
  have add := abs_add_le (FibreWeights.conditioned (CoefficientLaw.raw σ) id R P)
    (finiteMean j σ R P-FibreWeights.conditioned (CoefficientLaw.raw σ) id R P)
  rw [add_sub_cancel] at add
  exact add.trans (add_le_add_right h _)

end OriginalSignedRootTape
#print axioms OriginalSignedRootTape.compare
#print axioms OriginalSignedRootTape.oneRoot
#print axioms OriginalSignedRootTape.affineRoot
#print axioms OriginalSignedRootTape.precisionRate
#print axioms OriginalSignedRootTape.signedProduct
