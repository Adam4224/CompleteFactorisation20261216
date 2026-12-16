module

public import MainSourceRareRational

@[expose] public section

/-! Astra 6.2. On each of the five printed source windows the rational coefficient of the
global centre is the explicit M/(Q−1), uniformly in the actual tagged prime. -/
noncomputable section
namespace PhysicalSourceRationalCentre
open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales MainRoutedSchedule
open FifthOwnRationalPopulation
open scoped Classical Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def scale (M Q : ℕ) : ℝ:=(M:ℝ)/(Q-1:ℕ)

theorem bounds {M Q : ℕ} (big : 2000≤M) (hQ : Q∈fieldPrimes M) :
    1≤scale M Q ∧ scale M Q≤134/100:=by
  have ⟨pp,lo,hi⟩:=fieldPrimeData hQ
  have qpos : 0<(Q-1:ℕ):=by have := pp.two_le;omega
  have qr : 0<((Q-1:ℕ):ℝ):=Nat.cast_pos.mpr qpos
  have a : 100*M≤134*(Q-1):=by omega
  refine ⟨(one_le_div qr).mpr (by exact_mod_cast (Nat.sub_le Q 1).trans hi),?_⟩
  apply (div_le_iff₀ qr).mpr
  have c : (100:ℝ)*M≤134*((Q-1:ℕ):ℝ):=by exact_mod_cast a
  linarith only [c]

theorem original (rh : RiemannHypothesis) (width : ℝ) (wp : 0<width) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ),Tagged N j p →
    let M:=fieldHeight N
    let V:=sourceWidth N j
    let y:=rationalCutoff N
    let m:=reference y M V p
    let C:=fun Q r=>((MainRoutedRaw.rationalPoints N j p Q r).card:ℝ)
    let t:=exp (-workScale N/12000)
    0<m ∧ (∀Q∈fieldPrimes M,1≤scale M Q ∧ scale M Q≤134/100) ∧
      originalMean M (fun Q r=>(C Q r/m-scale M Q)^2)≤t ∧
      originalMean M (fun Q r=>if width< |C Q r/m-scale M Q| then (1:ℝ) else 0)≤t/width^2 := by
  filter_upwards [MainRoutedOwn.originalPopulation rh,MainRoutedOwn.relativeResidual rh,MainRoutedOwn.ownInputs,
    FifthIncomingPooledBudget.parentDenominatorLower rh,fieldAndWidthTop.1.eventually_ge_atTop 2000]
    with N pop relative sizes env m2000
  intro j p tag M V y m C t
  have mp : 0<m:=(pop j p tag).1
  have mpos : 0<(M:ℝ):=Nat.cast_pos.mpr ((by decide : 0<2000).trans_le m2000)
  have geom:=sizes j p tag
  have err:= (normalized (j:=1) (by decide) (by omega : 4≤M) tag.1 geom.2.2.2.1 env.2.2.1).1
  let F:=fun Q r=>C Q r/m-scale M Q
  have id (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) :
      (F Q r)^2=(1/m^2)*(wholeError y M V p Q r)^2:=by
    have pri:=(fieldPrimeData hQ).1
    have qpos : 0<(Q-1:ℕ):=by have :=pri.two_le;omega
    have qr : 0<((Q-1:ℕ):ℝ):=Nat.cast_pos.mpr qpos
    have qref : baseline Q (nums y M V p) (dens V)=m*scale M Q:=by
      rw [baseline,Nat.totient_prime pri]
      dsimp only [m,reference,scale]
      field_simp [mpos.ne',qr.ne']
    change (C Q r/m-scale M Q)^2=(1/m^2)*(C Q r-baseline Q (nums y M V p) (dens V))^2
    rw [qref];field_simp [mp.ne']
  have pay:=originalMono M (fun Q r=>(F Q r)^2) (fun Q r=>(1/m^2)*(wholeError y M V p Q r)^2)
    (fun Q hQ r _=>(id Q hQ r).le)
  rw [originalScale] at pay
  have e : originalMean M (fun Q r=>(F Q r)^2)≤t:=calc
    _ ≤ (1/m^2)*paidError y M V p:=pay.trans (mul_le_mul_of_nonneg_left err (by positivity))
    _ = paidError y M V p/m^2:=by ring
    _ ≤ _:=relative j p tag
  refine ⟨mp,fun Q hQ=>bounds m2000 hQ,e,?_⟩
  have prob:=originalMono M (fun Q r=>if width< |F Q r| then (1:ℝ) else 0)
    (fun Q r=>(1/width^2)*(F Q r)^2) (fun Q _ r _=>by
      by_cases h : width< |F Q r|
      · rw [if_pos h]
        have z:=pow_le_pow_left₀ wp.le h.le 2
        rw [sq_abs] at z
        calc (1:ℝ)=(1/width^2)*width^2:=by field_simp [wp.ne']
             _ ≤ _:=mul_le_mul_of_nonneg_left z (one_div_nonneg.mpr (sq_nonneg width))
      · rw [if_neg h];exact mul_nonneg (one_div_nonneg.mpr (sq_nonneg width)) (sq_nonneg _))
  rw [originalScale] at prob
  exact prob.trans ((mul_le_mul_of_nonneg_left e (one_div_nonneg.mpr (sq_nonneg width))).trans_eq (by ring))

end PhysicalSourceRationalCentre
#print axioms PhysicalSourceRationalCentre.original
