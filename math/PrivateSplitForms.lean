module

public import PrivateSplitWindow

@[expose] public section

/-! Astra 6.2. Every counted split prime yields a reduced primitive
representative in the sampler's actual acceptance set. -/
noncomputable section
namespace PrivateSplitForms
open Finset PrivateSplitSupply Filter
open scoped Classical BigOperators Topology

def good (M p : ℕ) (r : ℤ) : Prop :=
  p.Coprime (4*M) ∧ -(p:ℤ)<2*r ∧ 2*r≤(p:ℤ) ∧
  ∃c : ℤ,(p:ℤ)*c=r^2+(M:ℤ) ∧ (p:ℤ)<c ∧ Nat.gcd (Nat.gcd p (2*r).natAbs) c.natAbs=1

def forms (M a : ℕ) := ((Ioc a (2*a)) ×ˢ (Icc (-(2*(a:ℤ))) (2*(a:ℤ)))).filter
  (fun z : ℕ×ℤ => good M z.1 z.2)

theorem lift {M p : ℕ} (pr : p.Prime) (split : accepts M p) (small : p^2<M) : ∃r : ℤ,good M p r := by
  letI : Fact p.Prime := ⟨pr⟩
  letI : NeZero p := ⟨pr.ne_zero⟩
  obtain ⟨v,hv⟩ := ZMod.isSquare_of_jacobiSym_eq_one split.2
  let r := v.valMinAbs
  have rc : (r:ZMod p)=v := ZMod.coe_valMinAbs _
  have zero : ((r^2+(M:ℤ):ℤ):ZMod p)=0 := by
    push_cast
    have h : -(M:ZMod p)=v*v := by simpa only [Int.cast_neg,Int.cast_natCast] using hv
    rw [rc,pow_two,←h];simp
  obtain ⟨c,cv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have bound := v.valMinAbs_mem_Ioc
  have gp := split.1.coprime_dvd_right (dvd_mul_left M 4)
  have npM : ¬p∣M := pr.coprime_iff_not_dvd.mp gp
  have prr : ¬p∣r.natAbs := by
    intro d
    have di : (p:ℤ)∣r := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr d)
    have dM : (p:ℤ)∣(M:ℤ) := by
      have d1 : (p:ℤ)∣r^2+(M:ℤ) := ⟨c,cv⟩
      exact (dvd_add_right (di.pow (by decide : (2:ℕ)≠0))).mp d1
    exact npM (Int.natCast_dvd_natCast.mp dM)
  have two : p.Coprime 2 := split.1.coprime_dvd_right (dvd_mul_of_dvd_left (by decide : 2∣4) M)
  have red : p.Coprime (2*r).natAbs := by rw [Int.natAbs_mul];exact two.mul_right (pr.coprime_iff_not_dvd.mpr prr)
  have pz : (0:ℤ)<p := Int.natCast_pos.mpr pr.pos
  have sq : (p:ℤ)^2<M := by exact_mod_cast small
  have pc : (p:ℤ)<c := by
    apply (lt_of_mul_lt_mul_left (a:=(p:ℤ)))
    nlinarith only [cv,sq,sq_nonneg r]
    exact pz.le
  change -(p:ℤ)<r*2 ∧ r*2≤(p:ℤ) at bound
  exact ⟨r,split.1,by linarith only [bound.1],by linarith only [bound.2],c,cv.symm,pc,by rw [red.gcd_eq_one,Nat.gcd_one_left]⟩

theorem inject {M a : ℕ} (small : (2*a)^2<M) :
    (primesIn M a (2*a)).card≤(forms M a).card := by
  let P := primesIn M a (2*a)
  have existsRoot (p : ℕ) (h : p∈P) : ∃r,good M p r := by
    obtain ⟨hp,split⟩ := mem_filter.mp h
    obtain ⟨hI,pr⟩ := mem_filter.mp hp
    exact lift pr split ((Nat.pow_le_pow_left (mem_Ioc.mp hI).2 2).trans_lt small)
  let r (p : ℕ) : ℤ := if h : p∈P then (existsRoot p h).choose else 0
  apply card_le_card_of_injOn (fun p => (p,r p))
  · intro p h
    have ph : p∈P := h
    have ok : good M p (r p) := by
      dsimp only [r]
      rw [dif_pos ph]
      exact (existsRoot p ph).choose_spec
    have pin := (mem_filter.mp (mem_filter.mp h).1).1
    have lim : (p:ℤ)≤2*(a:ℤ) := by exact_mod_cast (mem_Ioc.mp pin).2
    have z : -(p:ℤ)<2*r p := ok.2.1
    have z' : 2*r p≤(p:ℤ) := ok.2.2.1
    have bottom : -(2*(a:ℤ))≤r p := by omega
    have top : r p≤2*(a:ℤ) := by omega
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨pin,mem_Icc.mpr ⟨bottom,top⟩⟩,ok⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h

theorem supply (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ a : ℕ in atTop,∀(M : ℕ) [NeZero M],Odd M → (2*a)^2<M →
      Real.log (4*M:ℕ)≤(a:ℝ)^(1/10:ℝ) →
      (a:ℝ)/(4*Real.log (2*a:ℕ))≤((forms M a).card:ℝ) := by
  filter_upwards [PrivateSplitWindow.dyadic rh grh (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop (2:ℕ)] with a band big
  intro M inst odd small modsize
  let P := primesIn M a (2*a)
  have l := (abs_le.mp (band M odd modsize)).1
  have lg : 0<Real.log (2*a:ℕ) := Real.log_pos (by exact_mod_cast (show 1<2*a by omega))
  have n : P.card≤(forms M a).card := inject small
  have mass : logMass P≤(P.card:ℝ)*Real.log (2*a:ℕ) := by
    apply (sum_le_sum (s:=P) (g:=fun _ => Real.log (2*a:ℕ)) ?_).trans_eq
    · simp
    · intro p h
      obtain ⟨hi,pr⟩ := mem_filter.mp (mem_filter.mp h).1
      exact Real.log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr (mem_Ioc.mp hi).2)
  apply (div_le_iff₀ (mul_pos (by norm_num) lg)).mpr
  have price := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n : (P.card:ℝ)≤_) lg.le
  change -((1/2:ℝ)*a)≤2*logMass P-a at l
  linarith only [l,mass,price]

end PrivateSplitForms
#print axioms PrivateSplitForms.supply
