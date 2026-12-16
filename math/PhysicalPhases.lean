module

public import SignedPhases

@[expose] public section

/-! Astra 6.2. The physical cell (x,x+len] uses start x+1 in every
progression. Strip just the prime powers of the determinant supported on h.
Pool the principal character and the proxy on this same set. -/
noncomputable section
namespace PhysicalPhases
open Finset PhasePooling
open scoped BigOperators Classical

def supportedOn (b h : ℕ) := ∀p,p.Prime → p∣b → p∣h

theorem split (h k : ℕ) (kp : 0<k) :
    ∃K b,k=K*b ∧ h.Coprime K ∧ supportedOn b h := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases one : k=1
    · subst k
      exact ⟨1,1,rfl,Nat.coprime_one_right _,fun p pp pb => (pp.not_dvd_one pb).elim⟩
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd one
    have smaller := Nat.div_lt_self kp pp.one_lt
    obtain ⟨K,b,eq,unit,supp⟩ := ih (k/p) smaller (Nat.div_pos (Nat.le_of_dvd kp pd) pp.pos)
    have back : k=K*b*p := (Nat.div_mul_cancel pd).symm.trans (by rw [eq])
    by_cases ph : p∣h
    · refine ⟨K,b*p,back.trans (Nat.mul_assoc _ _ _),unit,?_⟩
      intro r rp rdiv
      rcases rp.dvd_mul.mp rdiv with rb|rP
      · exact supp r rp rb
      · exact rP.trans ph
    · refine ⟨K*p,b,back.trans (by ac_rfl),unit.mul_right (pp.coprime_iff_not_dvd.mpr ph).symm,supp⟩

theorem copySupport {b h n : ℕ} (supp : supportedOn b h) (hn : h.Coprime n) :
    b.Coprime n := by
  by_contra no
  obtain ⟨p,pp,pb,pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,supp p pp pb,pn⟩) hn

theorem largest {h k K b d : ℕ} (split : k=K*b) (supp : supportedOn b h)
    (dk : d∣k) (dh : h.Coprime d) : d∣K := by
  rw [split] at dk
  exact ((copySupport supp dh).symm.dvd_mul_right).mp dk

theorem poolIsFibre (x len h k K b t : ℕ) (factor : k=K*b) (hk : h.Coprime K)
    (supp : supportedOn b h) (divides : t∣K) :
    pool (x+1) len (h*k) t=CellPeriods.fibre x len h K t := by
  let H := h*b
  have sameUnit (n) : H.Coprime n ↔ h.Coprime n := by
    constructor
    · exact Nat.Coprime.coprime_dvd_left (dvd_mul_right h b)
    · intro u;exact (u.symm.mul_right (copySupport supp u).symm).symm
  have unit : H.Coprime K := (sameUnit K).2 hk
  have prod : h*k=H*K := by rw [factor];dsimp only [H];ac_rfl
  ext n
  simp only [pool,CellPeriods.fibre,CellPeriods.cellIoc,mem_filter,and_assoc,prod]
  rw [Nat.gcd_comm n (H*K),←CellPeriods.contentIff unit divides,sameUnit]

theorem content {h k K b a : ℕ} (factor : k=K*b) (supp : supportedOn b h)
    (unit : h.Coprime a) : a.gcd (h*k)=a.gcd K := by
  rw [unit.gcd_mul_left_cancel_right, factor,(copySupport supp unit).gcd_mul_right_cancel_right]

theorem poolCard (x len m t : ℕ) (mp : 0<m) :
    ((pool x len m t).card:ℝ)=∑r∈phases m t,((ProgressionSieve.progression x len m r).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (byPhase x len m t mp (fun _ => (1:ℝ))).symm

theorem phaseCount (m t : ℕ) (d : t∣m) : (phases m t).card=(m/t).totient := by
  simpa only [phases,Nat.gcd_comm m] using (Nat.totient_div_of_dvd d).symm

theorem countDiscrepancy (x len m a : ℕ) (mp : 0<m) :
    let t := a.gcd m
    let S := pool x len m t
    let P := ProgressionSieve.progression x len m a
    let φ : ℝ := (m/t).totient
    |(S.card:ℝ)/φ-(P.card:ℝ)|≤2 := by
  intro t S P φ
  have dt : t∣m := Nat.gcd_dvd_right _ _
  have tp := Nat.pos_of_dvd_of_pos dt mp
  have pos : 0<φ := by change 0<((m/t).totient:ℝ);exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd mp dt) tp)
  let T := phases m t
  let N := fun r => ((ProgressionSieve.progression x len m r).card:ℝ)
  let c := (len:ℝ)/m
  have per (r) : |N r-c|≤1 := ProgressionSieve.phaseError _ _ _ _ mp
  have count : (T.card:ℝ)=φ := by change ((phases m t).card:ℝ)=((m/t).totient:ℝ);exact_mod_cast phaseCount m t dt
  have identity : (S.card:ℝ)-φ*c=∑r∈T,(N r-c) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,count];exact congrArg (·-φ*c) (poolCard x len m t mp)
  have sum : |(S.card:ℝ)-φ*c|≤φ := by
    rw [identity]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun r _ => per r)).trans_eq
    rw [sum_const,nsmul_eq_mul,mul_one,count]
  have avg : |(S.card:ℝ)/φ-c|≤1 := by
    rw [show (S.card:ℝ)/φ-c=((S.card:ℝ)-φ*c)/φ by field_simp [pos.ne'],abs_div,abs_of_pos pos,div_le_one pos]
    exact sum
  have other := per a
  have tri := abs_sub_le ((S.card:ℝ)/φ) c (N a)
  rw [abs_sub_comm c (N a)] at tri
  change |(S.card:ℝ)/φ-N a|≤2
  linarith only [tri,avg,other]

/-- The principal term in (9) is divided by the true one-phase sample
size. The deterministic error of two draws per phase also covers rare gcd
contents. -/
theorem principal (x len m a : ℕ) (mp : 0<m) (wide : 2*m≤len) (f : ℕ→ℝ) {E : ℝ} :
    let t := a.gcd m
    let P := ProgressionSieve.progression x len m a
    let S := pool x len m t
    let φ : ℝ := (m/t).totient
    |(∑n∈P,f n)-(∑n∈S,f n)/φ|≤E →
    |average P f-average S f| ≤ (E+2*|average S f|)/(P.card:ℝ) := by
  intro t P S φ diff
  have mp' : 0<(m:ℝ) := by exact_mod_cast mp
  have lp : 0<(len:ℝ) := by exact_mod_cast (show 0<len by omega)
  have pp : 0<(P.card:ℝ) := (half_pos (div_pos lp mp')).trans_le (SignedPhases.cardinality x len m a mp wide).1
  have sub : P⊆S := fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.gcd_eq⟩
  have sp : 0<(S.card:ℝ) := pp.trans_le (by exact_mod_cast card_le_card sub)
  let v := average S f
  have sum : (∑n∈S,f n)=(S.card:ℝ)*v := by dsimp only [v,average];field_simp [sp.ne']
  have ph : 0<φ := by
    have d : t∣m := Nat.gcd_dvd_right _ _
    change 0<((m/t).totient:ℝ)
    exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd mp d) (Nat.pos_of_dvd_of_pos d mp))
  let e := (∑n∈P,f n)-(∑n∈S,f n)/φ
  have decomp : average P f-v=(e+((S.card:ℝ)/φ-P.card)*v)/(P.card:ℝ) := by
    dsimp only [e,average];rw [sum];field_simp [pp.ne',ph.ne'] <;> ring
  change |average P f-v|≤(E+2*|v|)/(P.card:ℝ)
  rw [decomp,abs_div,abs_of_pos pp]
  apply div_le_div_of_nonneg_right _ pp.le
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add diff (mul_le_mul_of_nonneg_right (countDiscrepancy x len m a mp) (abs_nonneg _))

theorem averageSub (P : Finset ℕ) (f g : ℕ→ℝ) :
    average P (fun n => f n-g n)=average P f-average P g := by
  simp only [average,sum_sub_distrib,sub_div]

/-- Use a single start for both the raw character sum and the clipped
conditional score. The content average is taken on exactly the same
integer cell used by the square-energy bound. -/
theorem signedPhase (x len h k K b a z U order : ℕ) (mp : 0<h*k) (wide : 2*(h*k)≤len)
    (factor : k=K*b) (hk : h.Coprime K) (supp : supportedOn b h) (unit : h.Coprime a)
    (f v : ℕ→ℝ) (vz : ∀j,0≤v j) (support : ∀j,U<j → v j=0)
    {τ L E : ℝ} (tp : 0<τ) (ts : τ≤1/2) (sc : τ*Real.log (2*(z:ℝ))≤L) :
    let m := h*k
    let t := a.gcd K
    let φ : ℝ := (m/t).totient
    let P := ProgressionSieve.progression (x+1) len m a
    let F := CellPeriods.fibre x len h K t
    let proxy := fun n : ℕ => v (n.gcd (DeterminantExceptions.modulus z h))
    let A := ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd K)
      (fun n => f n-proxy n) t
    let ε := 2*(UniformPattern.error z order m U len τ L+(m:ℝ)/len)
    ε<1 →
    |(∑n∈P,f n)-(∑n∈F,f n)/φ|≤E →
    |average P (fun n => f n-proxy n)-A|≤
       (E+2*|average F f|)/(P.card:ℝ)+(2*ε/(1-ε))*average F proxy := by
  intro m t φ P F proxy A ε small diff
  have eq : a.gcd m=t := content factor supp unit
  have poolEq : pool (x+1) len m (a.gcd m)=F := by
    rw [eq];exact poolIsFibre _ _ _ _ _ _ _ factor hk supp (Nat.gcd_dvd_right _ _)
  have comparison := principal (x+1) len m a mp wide f (E := E)
  dsimp only at comparison
  rw [eq] at comparison
  have ef : pool (x+1) len m t=F := eq ▸ poolEq
  rw [ef] at comparison
  have raw : |average P f-average F f|≤(E+2*|average F f|)/(P.card:ℝ) := comparison diff
  have pc := proxyTransfer (x+1) len m a z h U order mp wide v vz support tp ts sc small
  change |average P proxy-average (pool (x+1) len m (a.gcd m)) proxy|≤
    (2*ε/(1-ε))*average (pool (x+1) len m (a.gcd m)) proxy at pc
  rw [poolEq] at pc
  have ref : A=average F f-average F proxy := (averageSub F f proxy)
  rw [ref,averageSub]
  have shape : average P f-average P proxy-(average F f-average F proxy)=
      (average P f-average F f)-(average P proxy-average F proxy) := by ring
  rw [shape]
  exact (abs_sub _ _).trans (add_le_add raw pc)

end PhysicalPhases
#print axioms PhysicalPhases.split
#print axioms PhysicalPhases.poolIsFibre
#print axioms PhysicalPhases.principal
#print axioms PhysicalPhases.signedPhase
