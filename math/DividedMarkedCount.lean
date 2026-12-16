module

public import DividedUnitSieve

@[expose] public section

/-! Astra 6.2. Both cases of a parent in the exact determinant-content
fibre. The projection always retains the full unit condition. -/
noncomputable section
namespace DividedMarkedCount
open Finset Nat ScalarPopulations SmoothIntervals ContentProjection CellPeriods DividedUnitContent
open scoped Classical BigOperators

def residual (t p : ℕ) := if p∣t then t/p else t

theorem parent (x len h K t p y : ℕ) (kp : 0<K) (ht : t∣K) (hk : h.Coprime K) (pp : p.Prime) :
    ((fibre x len h K t).filter (hit y p)).card ≤
      DividedUnitSieve.count y x len p (residual t p) (cofactorModulus h K t) := by
  let a := residual t p
  let b := cofactorModulus h K t
  let O := (cell (x/(p*a)) (MarkedSaddle.width x len (p*a)) b).filter (smooth y)
  have tp := Nat.pos_of_dvd_of_pos ht kp
  have ap : 0<a := by
    dsimp only [a,residual];split
    next hp => exact Nat.div_pos (Nat.le_of_dvd tp hp) pp.pos
    next => exact tp
  have pap := Nat.mul_pos pp.pos ap
  have sub : (fibre x len h K t).filter (hit y p)⊆O.image ((p*a)*·) := by
    intro n hn
    obtain ⟨nf,yes⟩ := mem_filter.mp hn
    obtain ⟨j,ju,jn⟩ := mem_image.mp ((fibreImage _ _ _ _ _ kp ht hk) ▸ nf)
    have unit : j.Coprime b := (mem_filter.mp ju).2
    have ran := (mem_filter.mp (mem_filter.mp nf).1).1
    have interval := mem_Ioc.mp ran
    have into (v : ℕ) (eq : n=(p*a)*v) (co : v.Coprime b) (sm : smooth y v) : n∈O.image ((p*a)*·) := by
      refine mem_image.mpr ⟨v,?_,eq.symm⟩
      apply mem_filter.mpr;refine ⟨mem_filter.mpr ⟨?_,co⟩,sm⟩
      rw [MarkedSaddle.endPoint]
      apply mem_Ioc.mpr
      rw [Nat.div_lt_iff_lt_mul pap,Nat.le_div_iff_mul_le pap,mul_comm v (p*a),←eq]
      exact interval
    by_cases pt : p∣t
    · have e : p*a=t := by dsimp only [a,residual];rw [if_pos pt,Nat.mul_div_cancel' pt]
      have sm : smooth y j := by
        apply Nat.mem_smoothNumbers_of_dvd yes.2
        have val : n/p=a*j := by rw [←jn,←e,mul_assoc,Nat.mul_div_cancel_left _ pp.pos]
        rw [val];exact dvd_mul_left _ _
      exact into j (e ▸ jn.symm) unit sm
    · have pj := (pp.dvd_mul.mp (jn.symm ▸ yes.1)).resolve_left pt
      obtain ⟨v,vv⟩ := pj
      have cv : v.Coprime b := unit.coprime_dvd_left (vv ▸ dvd_mul_left v p)
      have eq : n=p*(t*v) := by rw [←jn,vv];ring
      have sm : smooth y v := by
        apply Nat.mem_smoothNumbers_of_dvd yes.2
        rw [eq,Nat.mul_div_cancel_left _ pp.pos];exact dvd_mul_left _ _
      apply into v _ cv sm
      dsimp only [a,residual];rw [if_neg pt,eq];ring
  exact (card_le_card sub).trans (card_image_le)

theorem denominator (x len h K t : ℕ) (hp : 0<h) (kp : 0<K) (ht : t∣K)
    (hk : h.Coprime K) (wide : 2*(h*K)≤len) :
    let b := cofactorModulus h K t
    let F := (fibre x len h K t).card
    (len:ℝ)*((b.totient:ℝ)/b)≤(2*(t:ℝ))*F := by
  intro b F
  have tp := Nat.pos_of_dvd_of_pos ht kp
  have bp : 0<b := Nat.mul_pos hp (Nat.div_pos (Nat.le_of_dvd kp ht) tp)
  have part : t*b=h*K := by dsimp only [b,cofactorModulus];rw [Nat.mul_left_comm,Nat.mul_div_cancel' ht]
  have tot : b.totient=h.totient*(K/t).totient :=
    Nat.totient_mul (hk.coprime_dvd_right (Nat.div_dvd_of_dvd ht))
  have count := (actualContent x len hp kp hk ht).1
  rw [←tot] at count
  have bound := Nat.mul_le_mul_right b.totient wide
  have goal : len*b.totient≤2*((h*K)*F) := by
    change len*b.totient≤h*K*F+h*K*b.totient at count
    nlinarith only [count,bound,show 2*(h*K)*b.totient=2*((h*K)*b.totient) by ring]
  rw [←part] at goal
  have out : (len:ℝ)*b.totient≤2*((t:ℝ)*b*F) := by exact_mod_cast goal
  rw [←mul_div_assoc]
  exact (div_le_iff₀ (Nat.cast_pos.mpr bp)).mpr (out.trans_eq (by ring))

end DividedMarkedCount
#print axioms DividedMarkedCount.parent
#print axioms DividedMarkedCount.denominator
