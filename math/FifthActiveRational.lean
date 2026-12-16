module

public import FifthChildAlgebra
public import FifthChildSlopeGrid
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! Astra 6.2. The first-child rational law for every active modulus above Y₂. -/
noncomputable section
namespace FifthActiveRational
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildRationalPopulation
open FifthOwnRationalPopulation (workScale rootScale scaleTop workTop rationalBits mainRanges dens numeratorCellFromRH
  mesh meshRanges primePrice primePriceSmall denominatorCount envLower nums)
open scoped Classical BigOperators Topology
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

def activePrimes (N : ℕ) := (Ioc (FifthChildAlgebra.cutoff N) (childY N)).filter Nat.Prime
abbrev Active (N : ℕ) := {q : ℕ // q∈activePrimes N}

theorem activeData {N : ℕ} (q : Active N) : q.val.Prime ∧ FifthChildAlgebra.cutoff N<q.val ∧ q.val≤childY N := by
  obtain ⟨h,p⟩ := mem_filter.mp q.property
  exact ⟨p,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

theorem topExists : ∀ᶠ N : ℕ in atTop,Nonempty (Octave N) := by
  filter_upwards [childExponent,workTop.eventually_ge_atTop 4096] with N e w
  have pos : 0<childY N := Nat.pow_pos (by decide)
  have bits : 0<firstBits N := by
    by_contra! no
    have z : firstBits N=0 := Nat.eq_zero_of_le_zero no
    have l := e.1
    rw [childY,z,pow_zero,Nat.cast_one,log_one] at l
    linarith only [w,l]
  have even : childY N=2*(childY N/2) := by
    have eq : firstBits N=firstBits N-1+1 := by omega
    have eq' : childY N=2*2^(firstBits N-1) := by
      unfold childY
      conv_lhs => rw [eq]
      rw [pow_succ,mul_comm]
    rw [eq']
    omega
  have half : 0<childY N/2 := by omega
  obtain ⟨p,pp,lo,hi⟩ := Nat.bertrand (childY N/2) half.ne'
  exact ⟨⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi.trans_eq even.symm⟩,pp⟩⟩⟩

theorem activeArithmetic : ∀ᶠ N : ℕ in atTop, ∀q : Active N,
    Cutoff N<q.val ∧ 4≤q.val ∧ q.val≤3*Height N/4 ∧
    workScale N/64≤log (q.val:ℝ) ∧ log (q.val:ℝ)≤workScale N/3 := by
  filter_upwards [FifthChildAlgebra.actualRanges,childExponent,mainRanges,topExists,
    arithmetic,scaleTop.eventually_ge_atTop 100000,workTop.eventually_ge_atTop 4096,geometry]
    with N level expo main top ar big w g
  intro q
  obtain ⟨qp,lo,hi⟩ := activeData q
  obtain ⟨t⟩ := top
  have l : log (FifthChildAlgebra.cutoff N:ℝ)=FifthChildAlgebra.secondLog N := by
    simp [FifthChildAlgebra.cutoff,FifthChildAlgebra.secondLog,log_pow]
  have Wl : workScale N/64≤log (FifthChildAlgebra.cutoff N:ℝ) := l.symm ▸ level.nextLow
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) g.2.1
  have gain : 100000*H N≤workScale N := mul_le_mul_of_nonneg_right big (zero_le_one.trans H1)
  have ylo : log (Cutoff N:ℝ)<log (FifthChildAlgebra.cutoff N:ℝ) := by
    have a : log (Cutoff N:ℝ)≤1100*H N := main.2.2.2.2.2.2.2
    linarith only [Wl,gain,H1,a]
  have Ypos : 0<(FifthChildAlgebra.cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ypos : 0<(Cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yq : Cutoff N<q.val := (Nat.cast_lt.mp ((log_lt_log_iff ypos Ypos).mp ylo)).trans lo
  have qlog := Wl.trans (log_le_log Ypos (Nat.cast_le.mpr lo.le))
  have qtop := (log_le_log (Nat.cast_pos.mpr qp.pos) (Nat.cast_le.mpr hi)).trans expo.2.1
  have q4 : 4≤q.val := by
    have lower : log (4:ℝ)≤log (q.val:ℝ) := by linarith only [qlog,w,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    exact_mod_cast (log_le_log_iff (by norm_num) (Nat.cast_pos.mpr qp.pos)).mp lower
  have mod : childY N≤3*Height N/4 := by
    have v : log (childY N:ℝ)<log ((3*Height N/4:ℕ):ℝ) := by
      have h32 := (ar t).heightLarge
      have hl : 0<3*Height N/4 := by omega
      have k : (Height N:ℝ)/2≤((3*Height N/4:ℕ):ℝ) := by
        have aa : (Height N:ℝ)≤2*((3*Height N/4:ℕ):ℝ) := by
          exact_mod_cast (show Height N≤2*(3*Height N/4) by omega)
        linarith only [aa]
      have H0 : 0<(Height N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le h32)
      have low := log_le_log (div_pos H0 (by norm_num)) k
      rw [log_div H0.ne' (by norm_num : (2:ℝ)≠0)] at low
      linarith only [expo.2.1,main.2.2.2.2.1,low,w,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have p : 0<3*Height N/4 := (octData t).1.pos.trans_le (ar t).modulusGuard
    have cast : (childY N:ℝ)<((3*Height N/4:ℕ):ℝ) :=
      (log_lt_log_iff (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_pos.mpr p)).mp v
    exact_mod_cast cast.le
  exact ⟨yq,q4,hi.trans mod,qlog,qtop⟩

theorem denominatorErase {q V : ℕ} (qp : q.Prime) : childDenominatorsAt q V=(dens V).erase q := by
  ext b
  simp only [childDenominatorsAt,FifthOwnRationalPopulation.dens,mem_filter,mem_erase]
  refine ⟨fun ⟨h,c⟩ => ⟨?_,h⟩,fun ⟨ne,h⟩ => ⟨h,?_⟩⟩
  · intro eq
    subst b
    change Nat.gcd q q=1 at c
    rw [Nat.gcd_self] at c
    exact qp.ne_one c
  · exact (qp.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq qp (denominatorData h).1).mp d).symm)).symm

theorem denominatorHalf {q V : ℕ} (qp : q.Prime) (large : 2≤(dens V).card) :
    ((dens V).card:ℝ)/2≤(childDenominatorsAt q V).card := by
  rw [denominatorErase qp]
  have h : (dens V).card≤2*((dens V).erase q).card := by
    by_cases hit : q∈dens V
    · rw [card_erase_of_mem hit]
      omega
    · rw [Finset.erase_eq_of_notMem hit]
      omega
  have a : ((dens V).card:ℝ)≤2*(((dens V).erase q).card:ℝ) := by exact_mod_cast h
  linarith only [a]

theorem denominatorMany (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    2≤(dens (Width N)).card ∧ ∀q : Active N,
      (Width N:ℝ)/(16*log (Width N:ℝ))≤(childDenominatorsAt q.val (Width N)).card := by
  have g := (tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp widthTop))
  filter_upwards [primeMargins,widthTop.eventually_ge_atTop 32,g.eventually_ge_atTop 16] with N margin v32 grow
  let V := (Width N:ℝ)
  have one : 1<V := by dsimp only [V]; exact_mod_cast ((by decide : 1<32).trans_le v32)
  have v0 := zero_lt_one.trans one
  have gv : (16:ℝ)≤exp (log V)/(log V)^1 := grow
  rw [exp_log v0,pow_one] at gv
  have two : (2:ℝ)≤V/(8*log V) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (log_pos one))).mpr
    have x := (le_div_iff₀ (log_pos one)).mp gv
    linarith only [x]
  have cnt := denominatorCount rh v32 margin.2.1
  have enough : 2≤(dens (Width N)).card := by exact_mod_cast two.trans cnt
  refine ⟨enough,?_⟩
  intro q
  have half := denominatorHalf (activeData q).1 enough
  have c := div_le_div_of_nonneg_right cnt (by norm_num : (0:ℝ)≤2)
  exact (by ring : (Width N:ℝ)/(16*log (Width N:ℝ))=(Width N:ℝ)/(8*log (Width N:ℝ))/2).le.trans (c.trans half)

private theorem childWidthGuard : ∀ᶠ N : ℕ in atTop, 4*Width N≤childY N := by
  filter_upwards [childExponent,workTop.eventually_ge_atTop 4096] with N e w
  have vp : 0<(Width N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yp : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have bound : (4:ℝ)*(Width N:ℝ)≤childY N := (log_le_log_iff (mul_pos (by norm_num) vp) yp).mp (by
    rw [log_mul (by norm_num) vp.ne']
    linarith only [e.1,e.2.2.2,w,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
  exact_mod_cast bound

theorem activeCounts (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop, ∀q : Active N,
    (X N:ℝ)*exp (-3*H N)/8≤(childNumerators q.val (Cutoff N) (Height N) (Width N)).card ∧
    (Width N:ℝ)/(16*log (Width N:ℝ))≤(childDenominatorsAt q.val (Width N)).card := by
  filter_upwards [activeArithmetic,topExists,arithmetic,countsFromRH rh,denominatorMany rh] with N active top ar counts den
  intro q
  obtain ⟨t⟩ := top
  have a := (counts t).1
  rw [numeratorSet (octData t).1 (ar t).cutoffGuard] at a
  rw [numeratorSet (activeData q).1 (active q).1]
  exact ⟨a,den.2 q⟩

theorem referenceFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀q : Active N,
    exp (workScale N/1000000)≤m N q.val := by
  filter_upwards [activeArithmetic,topExists,arithmetic,referenceFromRH rh,denominatorMany rh,childWidthGuard]
    with N active top ar refs den small
  intro q
  by_cases given : childY N/2<q.val
  · exact (refs (⟨q.val,mem_filter.mpr ⟨mem_Ioc.mpr ⟨given,(activeData q).2.2⟩,(activeData q).1⟩⟩ : Octave N)).1
  obtain ⟨t⟩ := top
  obtain ⟨tp,tl,_⟩ := octData t
  have qp := (activeData q).1
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have H0 : 0<(Height N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le (ar t).heightLarge)
  let A := ((nums (Cutoff N) (Height N) (Width N) 1).card:ℝ)
  let B := ((dens (Width N)).card:ℝ)
  have A0 : 0≤A := Nat.cast_nonneg _
  have B0 : 0≤B := Nat.cast_nonneg _
  refine (refs t).1.trans ?_
  unfold m childReference
  rw [numeratorSet tp (ar t).cutoffGuard,numeratorSet qp (active q).1,denominatorSet tp (ar t).widthGuard]
  change A*B/((t.val:ℝ)*Height N)≤A*(childDenominatorsAt q.val (Width N)).card/((q.val:ℝ)*Height N)
  by_cases wide : Width N<q.val
  · rw [denominatorSet qp wide]
    have c : (q.val:ℝ)≤t.val := by exact_mod_cast (show q.val≤t.val by omega)
    exact div_le_div_of_nonneg_left (mul_nonneg A0 B0) (mul_pos q0 H0) (mul_le_mul_of_nonneg_right c H0.le)
  · have two : 2*q.val≤t.val := by omega
    have cap : (2:ℝ)*q.val≤t.val := by exact_mod_cast two
    have h := denominatorHalf qp den.1
    calc
      _ ≤ A*B/((2*(q.val:ℝ))*Height N) := div_le_div_of_nonneg_left (mul_nonneg A0 B0)
        (mul_pos (mul_pos (by norm_num) q0) H0) (mul_le_mul_of_nonneg_right cap H0.le)
      _ = A*B/(2*((q.val:ℝ)*Height N)) := by rw [mul_assoc]
      _ = A*B/2/((q.val:ℝ)*Height N) := by rw [div_div]
      _ = A*(B/2)/((q.val:ℝ)*Height N) := by rw [mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h A0) (mul_nonneg q0.le H0.le)

private theorem qRoom : ∀ᶠ N : ℕ in atTop,∀ q : Active N, 32*log (Width N:ℝ)≤(q.val:ℝ) := by
  have g := (tendsto_exp_div_pow_atTop 1).comp (workTop.atTop_div_const (by norm_num : (0:ℝ)<64))
  filter_upwards [activeArithmetic,childExponent,workTop.eventually_ge_atTop 4096,g.eventually_ge_atTop 2048]
    with N ar e w large
  intro q
  have W0 : 0<workScale N/64 := by linarith only [w]
  change (2048:ℝ)≤exp (workScale N/64)/(workScale N/64)^1 at large
  rw [pow_one] at large
  have x := (le_div_iff₀ W0).mp large
  have v := exp_le_exp.mpr (ar q).2.2.2.1
  rw [exp_log (Nat.cast_pos.mpr (activeData q).1.pos)] at v
  linarith only [x,v,e.2.1,e.2.2.2,w]

private theorem allowanceBoundWide {C : ℝ} (C0 : 0≤C) {q y M V Q : ℕ}
    (M32 : 32≤M) (V32 : 32≤V) (qp : 0<q) (hQ : Q∈fieldPrimes M)
    (card : (V:ℝ)/(16*log (V:ℝ))≤(childDenominatorsAt q V).card) (wide : 32*log (V:ℝ)≤(q:ℝ))
    (central : 32*C*(q:ℝ)^(33/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)≤(childNumerators q y M V).card) :
    childAllowance C q M V Q≤childReference q y M V/4 := by
  let A : ℝ := (childNumerators q y M V).card
  let B : ℝ := (childDenominatorsAt q V).card
  let F : ℝ := C*(q:ℝ)^(1/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)
  let S := sqrt (B*(1+((V+1:ℕ):ℝ)/q))
  have v1 : (1:ℝ)<V := by exact_mod_cast ((by decide : 1<32).trans_le V32)
  have v0 := zero_lt_one.trans v1
  have vl := log_pos v1
  have F0 : 0≤F := mul_nonneg (mul_nonneg C0 (rpow_nonneg (Nat.cast_nonneg _) _)) (rpow_nonneg (Nat.cast_nonneg _) _)
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have bp : 0<B := (div_pos v0 (mul_pos (by norm_num) vl)).trans_le card
  have b1 : 1≤B := Nat.one_le_cast.mpr (Nat.cast_pos.mp bp)
  have width : ((V+1:ℕ):ℝ)/(q:ℝ)≤B := calc
    _ ≤ 2*(V:ℝ)/q := div_le_div_of_nonneg_right (by push_cast; linarith only [v1]) q0.le
    _ = (V:ℝ)/(q/2:ℝ) := by field_simp [q0.ne'] <;> ring
    _ ≤ (V:ℝ)/(16*log (V:ℝ)) := div_le_div_of_nonneg_left v0.le (mul_pos (by norm_num) vl) (by linarith only [wide])
    _ ≤ B := card
  have cap : S≤2*B := by
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) bp.le,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add_right width 1) bp.le,
      mul_le_mul_of_nonneg_left b1 bp.le,sq_nonneg B]
  have Qgap : (M:ℝ)/2≤((Q-1:ℕ):ℝ) := by
    have h := (fieldPrimeData hQ).2.1
    have hi : (M:ℝ)≤2*((Q-1:ℕ):ℝ) := by exact_mod_cast (show M≤2*(Q-1) by omega)
    linarith only [hi]
  have bar : 32*F*(q:ℝ)≤A := by
    dsimp only [F]
    have qpow : (q:ℝ)^(1/32:ℝ)*(q:ℝ)=(q:ℝ)^(33/32:ℝ) := calc
      _ = (q:ℝ)^(1/32:ℝ)*(q:ℝ)^(1:ℝ) := by rw [rpow_one]
      _ = _ := by rw [←rpow_add q0];norm_num
    rw [show (32*(C*(q:ℝ)^(1/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ))*(q:ℝ))=
      32*C*((q:ℝ)^(1/32:ℝ)*(q:ℝ))*(numeratorEnd M V:ℝ)^(17/32:ℝ) by ring,qpow]
    exact central
  have allow : childAllowance C q M V Q=2*F*S/((Q-1:ℕ):ℝ) := by
    unfold childAllowance OriginalSmoothRationalGrid.allowance
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    dsimp only [F,S,B,SmoothPrefixTransfer.loss]
    norm_num
    ring
  rw [allow]
  have f2 := mul_nonneg (by norm_num : (0:ℝ)≤2) F0
  have l : 2*F*S≤2*F*(2*B) := mul_le_mul_of_nonneg_left cap f2
  have u : 2*F*S/((Q-1:ℕ):ℝ)≤(2*F*(2*B))/((M:ℝ)/2) :=
    div_le_div₀ (mul_nonneg f2 (mul_nonneg (by norm_num) bp.le)) l (div_pos mp (by norm_num)) Qgap
  refine u.trans ?_
  change 2*F*(2*B)/((M:ℝ)/2)≤A*B/((q:ℝ)*M)/4
  calc
    _ = (32*F*q)*(B/(4*((q:ℝ)*M))) := by field_simp [mp.ne',q0.ne'] <;> ring
    _ ≤ A*(B/(4*((q:ℝ)*M))) := mul_le_mul_of_nonneg_right bar (div_nonneg bp.le (by positivity))
    _ = _ := by rw [←mul_div_assoc,div_div,mul_comm (4:ℝ)]

theorem activeAllowance (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀q : Active N,∀Q∈fieldPrimes (Height N),
      childAllowance C q.val (Height N) (Width N) Q≤m N q.val/(4*(mesh N:ℝ)^2) := by
  let K := max C 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [activeArithmetic,topExists,arithmetic,activeCounts rh,meshRanges,scaleTop.eventually_ge_atTop 1000,
    workTop.eventually_ge_atTop (100*log (256*K)),FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1,qRoom]
    with N active top ar counts info xBig wBig H1 room
  intro q Q hQ
  obtain ⟨t⟩ := top
  have d := ar t
  obtain ⟨a,b⟩ := counts q
  let P := (q.val:ℝ)
  let E := (X N:ℝ)
  let J := (mesh N:ℝ)
  have qp : 0<P := Nat.cast_pos.mpr (activeData q).1.pos
  have Xp : 0<E := Nat.cast_pos.mpr d.numeratorPositive
  have Jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le info.1)
  have wH : 1000*H N≤workScale N := mul_le_mul_of_nonneg_right xBig (zero_le_one.trans H1)
  have Wp : 0<workScale N := by linarith only [wH,H1]
  have l : log (256*K*J^2)+(33/32:ℝ)*log P+(17/32:ℝ)*log E+3*H N≤log E := by
    rw [log_mul (mul_pos (by norm_num) Kp).ne' (pow_pos Jp 2).ne',log_pow,Nat.cast_ofNat]
    have jlog : log J≤workScale N/10000 := info.2.1
    exact (by linarith only [(active q).2.2.2.2,d.numeratorLower,wH,wBig,Wp,jlog])
  have power : 256*K*J^2*P^(33/32:ℝ)*E^(17/32:ℝ)*exp (3*H N)≤E := by
    have j := exp_le_exp.mpr l
    rw [exp_add,exp_add,exp_add,exp_log (mul_pos (mul_pos (by norm_num) Kp) (pow_pos Jp 2)),exp_log Xp] at j
    rw [rpow_def_of_pos qp,rpow_def_of_pos Xp]
    simpa only [mul_comm (log P),mul_comm (log E)] using j
  have cost : 32*(C*J^2)*P^(33/32:ℝ)*E^(17/32:ℝ)≤E*exp (-3*H N)/8 := by
    have s := mul_le_mul_of_nonneg_right ((le_div_iff₀ (exp_pos (3*H N))).mpr power) (by norm_num : (0:ℝ)≤1/8)
    have id : (E/exp (3*H N))*(1/8:ℝ)=E*exp (-3*H N)/8 := by
      rw [show -3*H N=-(3*H N) by ring,exp_neg];ring
    rw [id] at s
    have fp : 0≤32*J^2*P^(33/32:ℝ)*E^(17/32:ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg J)) (rpow_nonneg qp.le _)) (rpow_nonneg Xp.le _)
    have a := mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) fp
    calc
      _ = C*(32*J^2*P^(33/32:ℝ)*E^(17/32:ℝ)) := by ring
      _ ≤ K*(32*J^2*P^(33/32:ℝ)*E^(17/32:ℝ)) := a
      _ = (256*K*J^2*P^(33/32:ℝ)*E^(17/32:ℝ))*(1/8:ℝ) := by ring
      _ ≤ _ := s
  have before := allowanceBoundWide (mul_nonneg C0 (sq_nonneg J)) d.heightLarge d.widthLarge
    (activeData q).1.pos hQ b (room q) (cost.trans a)
  have eq : childAllowance (C*J^2) q.val (Height N) (Width N) Q=childAllowance C q.val (Height N) (Width N) Q*J^2 := by
    unfold childAllowance OriginalSmoothRationalGrid.allowance
    ring
  rw [eq] at before
  change childAllowance C q.val (Height N) (Width N) Q*J^2≤m N q.val/4 at before
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos Jp 2))).mpr
  have h := mul_le_mul_of_nonneg_left before (by norm_num : (0:ℝ)≤4)
  convert h using 1 <;> ring

theorem residualBound (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀q : Active N,
    Price N q.val≤exp (-workScale N/2000000) := by
  have growth := (tendsto_exp_mul_div_rpow_atTop 2 (1/10000000) (by norm_num : (0:ℝ)<1/10000000)).comp workTop
  filter_upwards [referenceFloor rh,primeMargins,mainRanges,topExists,arithmetic,
    workTop.eventually_ge_atTop 4096,growth.eventually_ge_atTop 600000] with N ref pm main top ar large grow
  intro q
  obtain ⟨t⟩ := top
  have d := ar t
  have Wp : 0<workScale N := (by norm_num : (0:ℝ)<4096).trans_le large
  have mp : 0<m N q.val := (exp_pos _).trans_le (ref q)
  let T := productEnd (Height N) (Width N)
  have size := (Nat.cast_le.mpr (Nat.size_le_size d.productGuard) : (T.size:ℝ)≤((Height N)^2).size).trans
    (logSize (Nat.pow_pos ((by decide : 0<32).trans_le d.heightLarge) : 0<(Height N)^2))
  rw [Nat.cast_pow,log_pow] at size
  norm_num only [Nat.cast_ofNat] at size
  have sz : (T.size:ℝ)≤6*workScale N := by linarith only [size,main.2.2.2.2.2.1,large]
  have g : (600000:ℝ)≤exp ((1/10000000:ℝ)*workScale N)/(workScale N)^(2:ℝ) := grow
  rw [rpow_two] at g
  have w := (le_div_iff₀ (sq_pos_of_pos Wp)).mp g
  have sizeVol := mul_le_mul main.2.2.2.2.2.1 sz (Nat.cast_nonneg T.size : (0:ℝ)≤T.size)
    (mul_nonneg (by norm_num : (0:ℝ)≤5/4) Wp.le)
  have paid : 67584*log (Height N:ℝ)*(T.size:ℝ)≤exp (workScale N/10000000) := by
    have a := mul_le_mul_of_nonneg_left sizeVol (by norm_num : (0:ℝ)≤67584)
    rw [show (1/10000000:ℝ)*workScale N=workScale N/10000000 by ring] at w
    nlinarith only [a,w,sq_nonneg (workScale N)]
  have before := finiteFailureBound rh d.heightLarge (activeData q).1.pos mp pm.2.2 d.productGuard
  change Price N q.val≤67584*log (Height N:ℝ)*(T.size:ℝ)/m N q.val at before
  refine before.trans ((div_le_div₀ (exp_pos _).le paid (exp_pos _) (ref q)).trans ?_)
  rw [←exp_sub,exp_le_exp]
  linarith only [Wp]

theorem activeRationalLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀q : Active N,
      0<envSize (Height N) ∧ exp (workScale N/1000000)≤m N q.val ∧
      (by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
          exact badProbability q.val (Cutoff N) (Height N) (Width N)≤exp (-workScale N/2000000)) ∧
      ∀Q∈fieldPrimes (Height N),∀r∈offsets (Height N),∀s : ZMod q.val,
        admissible q.val Q r s → ¬IsDeficient N q.val Q r s →
        m N q.val/2≤((childBox q.val (Cutoff N) (Height N) (Width N) Q r s).card:ℝ) ∧
          quota N≤(childBox q.val (Cutoff N) (Height N) (Width N) Q r s).card := by
  obtain ⟨C,C0,p⟩ := deficientProbability grh
  filter_upwards [activeAllowance rh C0,referenceFloor rh,residualBound rh,activeArithmetic,topExists,arithmetic,
    meshRanges,primeMargins] with N allowed refs err active top ar meshInfo prime
  intro q
  obtain ⟨t⟩ := top
  letI : Fact q.val.Prime := ⟨(activeData q).1⟩
  have d := ar t
  have dp := active q
  have M0 : 0<Height N := (by decide : 0<32).trans_le d.heightLarge
  have mPos : 0<m N q.val := (exp_pos _).trans_le (refs q)
  have lMp : 0<log (Height N:ℝ) := log_pos (by exact_mod_cast (show 1<Height N from (by decide : 1<32).trans_le d.heightLarge))
  have env := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr M0)) (mul_pos (by norm_num) lMp)).trans_le (envLower rh d.heightLarge prime.2.2)
  have j : (1:ℝ)≤mesh N := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshInfo.1)
  have jg : 1≤(mesh N:ℝ)^2 := one_le_pow₀ (n := _) j
  have allow (Q : ℕ) (hQ : Q∈fieldPrimes (Height N)) : childAllowance C q.val (Height N) (Width N) Q≤m N q.val/4 :=
    (allowed q Q hQ).trans (div_le_div_of_nonneg_left mPos.le (by norm_num) (by linarith only [jg]))
  have count := p q.val (Cutoff N) (Height N) (Width N) M0 (dp.1.le.trans dp.2.2.1)
    (d.widthGuard.le.trans d.modulusGuard) dp.2.2.1 env mPos allow
  refine ⟨env,refs q,count.trans (err q),?_⟩
  intro Q hQ r hr s hs good
  have c : m N q.val/2≤(childCount q.val (Cutoff N) (Height N) (Width N) Q r s:ℝ) :=
    le_of_not_gt (fun l => good ⟨hs,l⟩)
  have eq := childBoxCount hQ hr s hs (y:=Cutoff N) (V:=Width N)
  rw [eq] at c
  have z : (quota N:ℝ)≤(childBox q.val (Cutoff N) (Height N) (Width N) Q r s).card :=
    (Nat.floor_le (show (0:ℝ)≤exp (workScale N/1000000)/2 by positivity)).trans
      ((div_le_div_of_nonneg_right (refs q) (by norm_num)).trans c)
  exact ⟨c,Nat.cast_le.mp z⟩

theorem activeCellCaps (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀q : Active N,
    (∀i : ℕ,((RationalGridEnergy.cell (childNumerators q.val (Cutoff N) (Height N) (Width N))
        (FifthChildRationalGrid.vkey (mesh N) (Height N) (Width N)) i).card:ℝ)≤
          2048*(childNumerators q.val (Cutoff N) (Height N) (Width N)).card/(mesh N:ℝ)) ∧
    (∀k : ℕ,((RationalGridEnergy.cell (childDenominatorsAt q.val (Width N))
        (FifthChildRationalGrid.bkey (mesh N) (Width N)) k).card:ℝ)≤
          128*(childDenominatorsAt q.val (Width N)).card/(mesh N:ℝ)) := by
  filter_upwards [topExists,arithmetic,activeArithmetic,denominatorMany rh,
    FifthChildRationalGrid.capNumeratorCells rh,FifthChildRationalGrid.capDenominatorCells rh]
    with N top ar active den vcap bcap
  intro q
  obtain ⟨t⟩ := top
  have num := (numeratorSet (M:=Height N) (V:=Width N) (activeData q).1 (active q).1).trans
    (numeratorSet (M:=Height N) (V:=Width N) (octData t).1 (ar t).cutoffGuard).symm
  refine ⟨fun i => by rw [num];exact vcap t i,?_⟩
  intro k
  have exactTop := denominatorSet (octData t).1 (ar t).widthGuard
  have a := bcap t k
  rw [exactTop] at a
  have sub : RationalGridEnergy.cell (childDenominatorsAt q.val (Width N)) (FifthChildRationalGrid.bkey (mesh N) (Width N)) k⊆
      RationalGridEnergy.cell (dens (Width N)) (FifthChildRationalGrid.bkey (mesh N) (Width N)) k := by
    intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩
  have half := denominatorHalf (activeData q).1 den.1
  have h : (64:ℝ)*(dens (Width N)).card≤128*(childDenominatorsAt q.val (Width N)).card := by linarith only [half]
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (a.trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)))

section Grid
open FifthChildRationalGrid RationalGridEnergy

private theorem capReferenceWide {q y j M V Q i k : ℕ} (M32 : 32≤M) (q4 : 4≤q) (qp : q.Prime) (jp : 0<j)
    (hQ : Q∈fieldPrimes M)
    (capA : ((cell (childNumerators q y M V) (vkey j M V) i).card:ℝ)≤2048*(childNumerators q y M V).card/(j:ℝ))
    (capB : ((cell (childDenominatorsAt q V) (bkey j V) k).card:ℝ)≤128*(childDenominatorsAt q V).card/(j:ℝ)) :
    cellReference q y j M V Q i k≤524288*childReference q y M V/(j:ℝ)^2 := by
  have Qlo := (fieldPrimeData hQ).2.1
  have h : (M:ℝ)≤(3/2:ℝ)*(Q.totient:ℝ) := by
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    have x : 2*(M:ℝ)≤3*((Q-1:ℕ):ℝ) := by exact_mod_cast (show 2*M≤3*(Q-1) by omega)
    linarith only [x]
  have kq : (q:ℝ)≤(4/3:ℝ)*(q.totient:ℝ) := by
    rw [Nat.totient_prime qp]
    have x : 3*(q:ℝ)≤4*((q-1:ℕ):ℝ) := by exact_mod_cast (show 3*q≤4*(q-1) by omega)
    linarith only [x]
  have mP : (0:ℝ)<M := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have qT : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have QT : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
  have prod := mul_le_mul kq h mP.le (mul_nonneg (by norm_num : (0:ℝ)≤4/3) qT.le)
  have cap := mul_le_mul capA capB (Nat.cast_nonneg _) (by positivity)
  unfold cellReference OriginalSmoothRationalGrid.reference childReference
  rw [div_div]
  refine (div_le_div_of_nonneg_right cap (mul_nonneg qT.le QT.le)).trans ?_
  have top := div_le_div_of_nonneg_left (show 0≤(2048*(childNumerators q y M V).card/(j:ℝ))*(128*(childDenominatorsAt q V).card/(j:ℝ)) by positivity)
    (show 0<(q:ℝ)*M/2 by positivity) (show (q:ℝ)*M/2≤(q.totient:ℝ)*Q.totient by nlinarith only [prod])
  exact top.trans_eq (by ring)

theorem activeGridLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ᶠ N : ℕ in atTop,∀q : Active N,
      (by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
          exact markedMean q.val (Height N) (fun Q r s => if gridBad C N q.val Q r s then 1 else 0)≤
            exp (-workScale N/4000000)) ∧
      (∀Q∈fieldPrimes (Height N),∀r∈offsets (Height N),∀s : ZMod q.val,
        admissible q.val Q r s → ¬gridBad C N q.val Q r s →
        ∀i∈range (mesh N),∀k∈range (mesh N),
          (actualCount N q.val Q r i k s:ℝ)≤524290*m N q.val/(mesh N:ℝ)^2) ∧
      (by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
          exact markedMean q.val (Height N) (fun Q r s => ∑i∈range (mesh N),∑k∈range (mesh N),
              (actualCount N q.val Q r i k s:ℝ)^2)≤
            (2*(524289:ℝ)^2+2)*(m N q.val)^2/(mesh N:ℝ)^2) := by
  obtain ⟨C,C0,base⟩ := integratedCells grh
  refine ⟨C,C0,?_⟩
  filter_upwards [topExists,arithmetic,activeArithmetic,referenceFloor rh,primeMargins,activeCellCaps rh,
    activeAllowance rh C0,residualBound rh,meshRanges,meshNegligible (by norm_num : (0:ℝ)<20000000),
    workTop.eventually_ge_atTop 1024] with N top ar active ref pm caps allowance fail meshInfo small big
  intro q
  obtain ⟨t⟩ := top
  letI : Fact q.val.Prime := ⟨(activeData q).1⟩
  let j := mesh N
  let M := Height N
  let V := Width N
  let y := Cutoff N
  let W := workScale N
  let m₀ := m N q.val
  let D := paidError q.val y M V
  have d := ar t
  have qA := active q
  have jp : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have Mp : 0<M := (by decide : 0<32).trans_le d.heightLarge
  have mP : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have Vp : 0<V := (by decide : 0<32).trans_le d.widthLarge
  have jp' : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have mpos : 0<m₀ := (exp_pos _).trans_le (ref q)
  have qp : 0<3*M/4 := (activeData q).1.pos.trans_le qA.2.2.1
  have ml : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M from (by decide : 1<32).trans_le d.heightLarge))
  have env : 0<envSize M := (div_pos (pow_pos mP 2) (mul_pos (by norm_num) ml)).trans_le (envLower rh d.heightLarge pm.2.2)
  have energy := base q.val y j M V jp Mp Vp (qA.1.le.trans qA.2.2.1)
    (d.widthGuard.le.trans d.modulusGuard) qA.2.2.1
  have actualMean : markedMean q.val M (actualError C N q.val)≤D := normalizedCells qp env energy
  have factor : D=Price N q.val*(m₀/4)^2 := by
    dsimp only [D,paidError,Price,failureBound]
    let d := ((3*M/4:ℕ):ℝ)*envSize M*(q.val:ℝ)
    let s := residualPrice q.val y M V
    change s/d=s/(d*(m₀/4)^2)*(m₀/4)^2
    rw [←div_div s d ((m₀/4)^2),div_mul_cancel₀ _ (show ((m₀/4)^2:ℝ)≠0 by positivity)]
  have bound : D≤m₀^2*exp (-W/2000000) := by
    rw [factor]
    have a := mul_le_mul_of_nonneg_right (fail q) (sq_nonneg (m₀/4))
    have b : (m₀/4)^2≤m₀^2 := by nlinarith only [sq_nonneg m₀]
    exact a.trans ((mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq (by ring))
  have Wp : 0<W := by linarith only [big]
  have jPower : (j:ℝ)^4*exp (-W/2000000)≤exp (-W/4000000) := by
    have L : log ((j:ℝ)^4)≤W/5000000 := by
      rw [log_pow,Nat.cast_ofNat]
      change log (j:ℝ)≤workScale N/20000000 at small
      linarith only [small]
    have top := exp_le_exp.mpr L
    rw [exp_log (pow_pos jp' 4)] at top
    apply (mul_le_mul_of_nonneg_right top (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith only [Wp]
  have jSq : exp (-W/2000000)≤1/(j:ℝ)^2 := by
    have L : log ((j:ℝ)^2)≤W/2000000 := by
      rw [log_pow,Nat.cast_ofNat]
      change log (j:ℝ)≤workScale N/20000000 at small
      linarith only [small,Wp]
    rw [←exp_log (pow_pos jp' 2),one_div,←exp_neg,exp_le_exp]
    linarith only [L]
  have cap (Q : ℕ) (hQ : Q∈fieldPrimes M) (i k r : ℕ) (s : ZMod q.val) :
      (actualCount N q.val Q r i k s:ℝ)≤524289*m₀/(j:ℝ)^2+cellError C q.val y j M V Q r i k s := by
    have z := countLe (C:=C) (y:=y) (j:=j) (M:=M) (V:=V) (Q:=Q) (r:=r) (i:=i) (k:=k) s
    have A := capReferenceWide (i:=i) (k:=k) d.heightLarge qA.2.1 (activeData q).1 jp hQ ((caps q).1 i) ((caps q).2 k)
    have B := allowanceMono (q:=q.val) (j:=j) (M:=M) (V:=V) (Q:=Q) (i:=i) (k:=k) C0
    have B' : childAllowance C q.val M V Q≤m₀/(j:ℝ)^2 :=
      (allowance q Q hQ).trans (div_le_div_of_nonneg_left mpos.le (sq_pos_of_pos jp') (by nlinarith only [sq_nonneg (j:ℝ)]))
    change (actualCount N q.val Q r i k s:ℝ)≤_ at z
    change cellReference q.val y j M V Q i k≤524288*m₀/(j:ℝ)^2 at A
    exact z.trans ((add_le_add_left (add_le_add A (B.trans B')) _).trans_eq (by ring))
  have bad : markedMean q.val M (fun Q r s => if gridBad C N q.val Q r s then 1 else 0)≤exp (-W/4000000) := by
    let k : ℝ := (j:ℝ)^4/m₀^2
    have kp : 0≤k := div_nonneg (pow_nonneg jp'.le _) (sq_nonneg _)
    have L := markedMono q.val M (fun Q r s => if gridBad C N q.val Q r s then 1 else 0)
      (fun Q r s => k*actualError C N q.val Q r s) (by
        intro Q _ r _ s _
        change (if gridBad C N q.val Q r s then (1:ℝ) else 0)≤k*actualError C N q.val Q r s
        split
        · rename_i g
          change m₀^2/(j:ℝ)^4<actualError C N q.val Q r s at g
          have p := (div_lt_iff₀ (pow_pos jp' 4)).mp g
          dsimp only [k]
          rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos mpos),one_mul]
          linarith only [p]
        · exact mul_nonneg kp (sumErrorNonneg C q.val y j M V Q r s))
    rw [markedScale] at L
    have cap := mul_le_mul_of_nonneg_left (actualMean.trans bound) kp
    have eq : k*(m₀^2*exp (-W/2000000))=(j:ℝ)^4*exp (-W/2000000) := by
      dsimp only [k];field_simp [mpos.ne'] <;> ring
    exact L.trans (cap.trans (eq.le.trans jPower))
  refine ⟨bad,?_,?_⟩
  · intro Q hQ r _ s _ good i hi k hk
    have Sq : (cellError C q.val y j M V Q r i k s)^2≤actualError C N q.val Q r s := cellSqLeSum C s hi hk
    have t := Sq.trans (le_of_not_gt good)
    rw [show m₀^2/(j:ℝ)^4=(m₀/(j:ℝ)^2)^2 by ring] at t
    have top := (le_abs_self (cellError C q.val y j M V Q r i k s)).trans
      (abs_le_of_sq_le_sq t (div_nonneg mpos.le (sq_nonneg (j:ℝ))))
    have b := cap Q hQ i k r s
    linarith only [b,top,show 524289*m₀/(j:ℝ)^2+m₀/(j:ℝ)^2=524290*m₀/(j:ℝ)^2 by ring]
  · let F := fun Q r s => ∑i∈range j,∑k∈range j,(actualCount N q.val Q r i k s:ℝ)^2
    let K := 2*(524289:ℝ)^2*m₀^2/(j:ℝ)^2
    have p (Q r : ℕ) (hQ : Q∈fieldPrimes M) (s : ZMod q.val) : F Q r s≤K+2*actualError C N q.val Q r s := by
      let A := 524289*m₀/(j:ℝ)^2
      have b (i k : ℕ) : (actualCount N q.val Q r i k s:ℝ)^2≤2*A^2+2*(cellError C q.val y j M V Q r i k s)^2 := by
        have h := cap Q hQ i k r s
        have c := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ)≤(actualCount N q.val Q r i k s:ℝ)) h 2
        nlinarith only [c,sq_nonneg (A-cellError C q.val y j M V Q r i k s)]
      have sup := sum_le_sum (s:=range j) (fun i _ => sum_le_sum (s:=range j) (fun k _ => b i k))
      apply sup.trans_eq
      simp only [actualError,sumErrors,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
      dsimp only [A,K]
      field_simp [jp'.ne']
      ring
    have L := markedMono q.val M F (fun Q r s => K+2*actualError C N q.val Q r s) (fun Q hQ r _ s _ => p Q r hQ s)
    rw [markedAdd,markedScale] at L
    have cn := markedConst q.val M env (show 0≤K by positivity)
    have z := mul_le_mul_of_nonneg_left (actualMean.trans (bound.trans (mul_le_mul_of_nonneg_left jSq (sq_nonneg m₀))))
      (by norm_num : (0:ℝ)≤2)
    change markedMean q.val M F≤_
    refine L.trans ((add_le_add cn z).trans_eq ?_)
    dsimp only [K];ring

end Grid

/-- The signed child estimate separates slope gaps at exactly 1/J. Both
the good-label and original-law close-pair counts use that same threshold. -/
theorem activeSlopeLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ᶠ N : ℕ in atTop,∀q : Active N,
      (by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
          exact FifthChildRationalGrid.markedMean q.val (Height N)
            (fun Q r s => if FifthChildRationalGrid.gridBad C N q.val Q r s then 1 else 0)≤exp (-workScale N/4000000)) ∧
      (∀Q∈fieldPrimes (Height N),∀r∈offsets (Height N),∀s : ZMod q.val,
        admissible q.val Q r s → ¬FifthChildRationalGrid.gridBad C N q.val Q r s →
        FifthChildSlopeGrid.actualClose N q.val Q r s≤13*(524290:ℝ)^2*(m N q.val)^2/(ShortDescent.angleBins N:ℝ)) ∧
      (by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
          exact FifthChildRationalGrid.markedMean q.val (Height N) (FifthChildSlopeGrid.actualClose N q.val)≤
            13*(2*(524289:ℝ)^2+2)*(m N q.val)^2/(ShortDescent.angleBins N:ℝ)) := by
  obtain ⟨C,C0,g⟩ := activeGridLaw rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [g,widthTop.eventually_ge_atTop 32,meshRanges] with N law wide size
  intro q
  letI : Fact q.val.Prime := ⟨(activeData q).1⟩
  let M := Height N
  let V := Width N
  let J := mesh N
  let ref := m N q.val
  have jp : 0<J := (by decide : 0<2).trans_le size.1
  have jpos : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have vp : 0<V := (by decide : 0<32).trans_le wide
  obtain ⟨bad,cap,moment⟩ := law q
  have thin (Q r : ℕ) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q.val) (hs : admissible q.val Q r s) :
      FifthChildSlopeGrid.actualClose N q.val Q r s≤13*(J:ℝ)*∑i∈range J,∑k∈range J,
        (FifthChildRationalGrid.actualCount N q.val Q r i k s:ℝ)^2 := FifthChildSlopeGrid.physicalClose jp vp hQ hr s hs
  refine ⟨bad,?_,?_⟩
  · intro Q hQ r hr s hs good
    let K := 524290*ref/(J:ℝ)^2
    have l (i k : ℕ) (hi : i∈range J) (hk : k∈range J) :
        (FifthChildRationalGrid.actualCount N q.val Q r i k s:ℝ)^2≤K^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (cap Q hQ r hr s hs good i hi k hk) 2
    have h := sum_le_sum (s:=range J) (fun i hi => sum_le_sum (s:=range J) (fun k hk => l i k hi hk))
    have nonneg : 0≤13*(J:ℝ) := mul_nonneg (by norm_num) jpos.le
    have a := mul_le_mul_of_nonneg_left h nonneg
    apply (thin Q r hQ hr s hs).trans (a.trans_eq ?_)
    simp only [sum_const,card_range,nsmul_eq_mul,K]
    change _=13*(524290:ℝ)^2*ref^2/(J:ℝ)
    field_simp [jpos.ne']
  · let F := fun Q r s => ∑i∈range J,∑k∈range J,(FifthChildRationalGrid.actualCount N q.val Q r i k s:ℝ)^2
    have a := FifthChildRationalGrid.markedMono q.val M (FifthChildSlopeGrid.actualClose N q.val) (fun Q r s => 13*(J:ℝ)*F Q r s)
      (fun Q hQ r hr s hs => thin Q r hQ hr s hs)
    rw [FifthChildRationalGrid.markedScale] at a
    have b := mul_le_mul_of_nonneg_left moment (mul_nonneg (by norm_num : (0:ℝ)≤13) jpos.le)
    apply a.trans (b.trans_eq ?_)
    change 13*(J:ℝ)*((2*(524289:ℝ)^2+2)*ref^2/(J:ℝ)^2)=13*(2*(524289:ℝ)^2+2)*ref^2/(J:ℝ)
    field_simp [jpos.ne']

/-- Rational allowance for an arbitrary box, including a modulus within its denominator width. -/
theorem allowanceOfCounts {C : ℝ} (C0 : 0≤C) {q y M V Q : ℕ}
    (M32 : 32≤M) (V32 : 32≤V) (qp : 0<q) (hQ : Q∈fieldPrimes M)
    (card : (V:ℝ)/(16*log (V:ℝ))≤(childDenominatorsAt q V).card) (wide : 32*log (V:ℝ)≤(q:ℝ))
    (central : 32*C*(q:ℝ)^(33/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)≤(childNumerators q y M V).card) :
    childAllowance C q M V Q≤childReference q y M V/4 :=
  allowanceBoundWide C0 M32 V32 qp hQ card wide central

end FifthActiveRational

#print axioms FifthActiveRational.activeRationalLaw
#print axioms FifthActiveRational.activeSlopeLaw
