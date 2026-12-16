module

public import BitYReconstructRationalRun
public import BitYReconstructRationalFold
public import BitYFlagAccess

@[expose] public section

/-! From unsorted encounter data to the exact metered rational reply,
including semantic use on arbitrary represented families. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre BitYFeasible
open NativeMixedLedger (Family)
open LiteralPublicRational (Entry sorted combine code)
open BitPublicBackendClock (keyWidths combineRun combine_value rationalRun)
open BitPublicRationalReserve (exponentMass)
open BitPublicModularClock (rationalFold)
set_option maxRecDepth 20000
set_option maxHeartbeats 3600000
variable {A n k C B W i j l m u : ℕ} {family : Family n k}
variable {M N K F P ρ f : T} {xs : List Entry}

def rationalCode := Rational.main rationalFoldCode

theorem rational_rule : Rational.Receipt rationalFoldCode := by
  intro A n k C B W i j l m u v family xs M N K F P Z ρ f z big ready b fit hm hn hk hf hp hz
  exact rational_fold_counted big ready b fit hm hn hk hf hp hz

theorem rational_counted (big : 1<n) (ready : BitYFlag.Ready family f C)
    (keys : keyWidths xs ≤ W) (mass : (exponentMass xs).size ≤ W)
    (fit : (rationalRun A family.keyResidue xs).2.size ≤ B)
    (hm : Within M ρ (num A) i) (hn : Within N ρ (num n) j) (hk : Within K ρ (num k) l)
    (hf : Within F ρ f m) (hp : Within P ρ (listTree entryTree xs) u) :
    Within (rationalCode M N K F P) ρ (runTree (outcomeTree (residue n)) (rationalRun A family.keyResidue xs))
      (i+j+l+m+u+rationalWork (A.size+n.size+k.size+B+C+W+1)*((rationalRun A family.keyResidue xs).2+1)) :=
  Rational.run rational_rule big ready keys mass fit hm hn hk hf hp

theorem rational_eval (big : 1<n) (hfam : BitYFlag.RFamily n k family f)
    (hm : Eval M ρ (num A)) (hn : Eval N ρ (num n)) (hk : Eval K ρ (num k))
    (hf : Eval F ρ f) (hp : Eval P ρ (listTree entryTree xs)) :
    Eval (rationalCode M N K F P) ρ (runTree (outcomeTree (residue n)) (rationalRun A family.keyResidue xs)) := by
  obtain ⟨C,ready⟩ := BitYFlag.ready hfam
  exact (rational_counted big ready
    (le_max_left (keyWidths xs) (exponentMass xs).size) (le_max_right _ _) le_rfl
    (exact_cost (BitYVisits.reached hm)) (exact_cost (BitYVisits.reached hn))
    (exact_cost (BitYVisits.reached hk)) (exact_cost (BitYVisits.reached hf))
    (exact_cost (BitYVisits.reached hp))).value

end BitYReconstruct
#print axioms BitYReconstruct.rational_counted
#print axioms BitYReconstruct.rational_eval
