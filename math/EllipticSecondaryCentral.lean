module

public import EllipticSecondaryMass
public import Batteries.Tactic.OpenPrivate
import all FastEllipticWeightedSource

@[expose] public section

/-! Astra 6.2. The central weighted target estimate supplies a
nonempty eligible raw triple for all primes at least eleven, uniformly
in the independent secondary prime. -/
noncomputable section
namespace EllipticSecondaryCentral
open Finset Real EllipticSecondaryMass FastEllipticPublished FastEllipticShortOrbits
open FastEllipticWeightedSource FastEllipticModelFibres GuardedEllipticTrial GuardedEllipticProbability
open private sumComparison centredAffine from FastEllipticWeightedSource
open scoped Classical BigOperators FastEllipticShortOrbits FastEllipticModelFibres

theorem target {ct cs c : ℝ} (c0 : 0<c) (room : c≤ct/4) (source : WeightedClasses ct cs)
    (q : ℕ) [Fact q.Prime] (q3 : 3<q) (S : Finset ℕ) (hs : ∀m∈S,centred q m) :
    c*((S.card:ℝ)-2)*(q:ℝ)^2*sqrt (q:ℝ)/log (q:ℝ)≤(Nat.card (ModelOrders q S):ℝ) := by
  have log0 : 0<log (q:ℝ) := log_pos (Nat.one_lt_cast.mpr (Fact.out : q.Prime).one_lt)
  by_cases few : (S.card:ℝ)≤2
  · apply le_trans _ (Nat.cast_nonneg _)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c0.le (sub_nonpos.mpr few))
        (sq_nonneg _)) (sqrt_nonneg _)) log0.le
  have nonneg : 0≤(S.card:ℝ)-2 := sub_nonneg.mpr (le_of_not_ge few)
  have b : (q:ℝ)/2*(q/2)*(∑v : Classes (ZMod q) (fun n=>n∈S), weight v)≤
      (Nat.card (ModelOrders q S):ℝ) :=
    sumComparison q q3 (by positivity) (fun v=>centredAffine q3 (hs _ (representative v).2.2))
  have fromSource:=mul_le_mul_of_nonneg_left (source.target q q3 S hs) (show 0≤(q:ℝ)/2*(q/2) by positivity)
  apply le_trans _ (fromSource.trans b)
  calc _ ≤ (ct/4)*((S.card:ℝ)-2)*(q:ℝ)^2*sqrt (q:ℝ)/log (q:ℝ) := by gcongr
       _ = _ := by ring

def chooseOrder (r n : ℕ) := if r∣n then n+1 else n

theorem adjacent (r n : ℕ) (pr : r.Prime) : n≤chooseOrder r n ∧ chooseOrder r n≤n+1 ∧
    (chooseOrder r n).Coprime r := by
  unfold chooseOrder
  by_cases hit : r∣n
  · rw [if_pos hit];refine ⟨by omega,le_rfl,(secondaryOrder pr).mpr ?_⟩
    intro bad
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right hit).mpr bad)
  · rw [if_neg hit];exact ⟨le_rfl,by omega,(secondaryOrder pr).mpr hit⟩

theorem exists_triple {ct cs : ℝ} (cp : 0<ct) (source : WeightedClasses ct cs)
    (q : ℕ) [Fact q.Prime] (q11 : 11≤q) (r : ℕ) (pr : r.Prime) :
    1≤Nat.card {t : Draw (ZMod q) // SecondGood r t} := by
  let a:=chooseOrder r (q-1)
  let b:=chooseOrder r (q+1)
  let c:=chooseOrder r (q+3)
  let S : Finset ℕ:={a,b,c}
  obtain ⟨al,ah,ac⟩:=adjacent r (q-1) pr
  obtain ⟨bl,bh,bc⟩:=adjacent r (q+1) pr
  obtain ⟨cl,ch,cc⟩:=adjacent r (q+3) pr
  change q-1≤a at al;change a≤(q-1)+1 at ah
  change q+1≤b at bl;change b≤q+1+1 at bh
  change q+3≤c at cl;change c≤q+3+1 at ch
  have ab : a≠b := by omega
  have ad : a≠c := by omega
  have bd : b≠c := by omega
  have sz : S.card=3 := by simp [S,ab,ad,bd]
  have root : (3:ℝ)<sqrt q := (lt_sqrt (by norm_num : (0:ℝ)≤3)).mpr (by exact_mod_cast (show 3^2<q by omega))
  have contain : ∀t∈S,centred q t ∧ t.Coprime r := by
    intro t h
    have range : q-1≤t ∧ t≤q+4 ∧ t.Coprime r := by
      simp only [S,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨al,by omega,ac⟩
      · exact ⟨by omega,by omega,bc⟩
      · exact ⟨by omega,by omega,cc⟩
    have lb : (q:ℝ)≤t+1 := by exact_mod_cast (show q≤t+1 by omega)
    have hi : (t:ℝ)≤q+4 := by exact_mod_cast range.2.1
    exact ⟨⟨by linarith,by linarith⟩,range.2.2⟩

  have log0 : 0<log (q:ℝ) := log_pos (Nat.one_lt_cast.mpr (Fact.out : q.Prime).one_lt)
  have supply:=target (c:=ct/4) (by positivity) le_rfl source q (by omega) S (fun m h=>(contain m h).1)
  rw [sz] at supply
  have positive : 0<(Nat.card (ModelOrders q S):ℝ) := lt_of_lt_of_le (by norm_num;positivity) supply
  have existsModel : Nonempty (ModelOrders q S) := Nat.card_pos_iff.mp (Nat.cast_pos.mp positive) |>.1
  obtain ⟨t,h1,h2⟩:=existsModel
  letI : Nonempty {t : Draw (ZMod q) // SecondGood r t}:=⟨⟨t,h1,(contain _ h2).2⟩⟩
  exact Nat.card_pos
end EllipticSecondaryCentral
