module

public import BitYPickJoin
public import BitYFilterRun

@[expose] public section

noncomputable section
namespace BitYFilter
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYSeedBuild (put curry)
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000
variable {x y ρ : T} {i j : ℕ}
open BitYCarried (room Finish filterBody)
open KalaiClassLaw (disc)
open KalaiPhysicalFilter (modulus joinAll)
open KalaiLocalRootCRT (moduli modulus_positive)
open BitYBackend (Rate)

def width (N : ℕ) := room N+room N+N.size+4
def price (N : ℕ) := 26*fee (width N)

theorem paid (N : ℕ) : Finish N (price N) := by
  intro fs fit cop _ rs env
  let a := modulus (moduli fs)
  let r := (joinAll (disc N) (moduli fs) cop rs).val
  have hp : 0 < a := modulus_positive fs
  let : NeZero a := ⟨hp.ne'⟩
  have ha : a.size ≤ room N := fit.width
  have hr : r.valMinAbs.natAbs.size ≤ room N :=
    (Nat.size_le_size ((ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _))).trans ha
  have hd : (disc N).natAbs.size ≤ 2+N.size := by
    unfold disc
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,show (3:ℤ).natAbs=3 by decide]
    exact BitYArithmetic.size_mul 3 N
  let e := put [integer (disc N),num a,residue a r] (curry 3 BitYCarried.filterBody) env
  have u := idx 2 (integer (disc N)) (env:=e) rfl
  have v := idx 1 (num a) (env:=e) rfl
  have l := residue_run (a:=r) hp v (idx 0 (residue a r) (env:=e) rfl)
  obtain ⟨out,h⟩ := run (w:=width N) (r:=r.valMinAbs) (d:=disc N) hp
    (by unfold width; omega) (by unfold width; omega) (by unfold width; omega)
    (by unfold width; omega) u v l
  exact ⟨out,h.mono (by have _hh := fit.width; unfold price fee width; omega)⟩

theorem price_rate {X : ℕ → Type} : Rate (X:=X) 0 (fun N _ => price N) := by
  have c := Rate.c (X:=X)
  have r := BitYCarried.span_rate (BitYPrivate.class_scale_rate (X:=X))
  exact (c 26).left (fee_rate (((r.add r).add Rate.bits).add (c 4)))

end BitYFilter
#print axioms BitYFilter.paid
#print axioms BitYFilter.price_rate
