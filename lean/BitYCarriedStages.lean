module

public import BitYCarriedKernel
public import BitYClassLabelRate

@[expose] public section

/-! Exact composites used by the local-root body. Preserve the encoded
prime powers, recomputing the modulus list at each separate use. -/
noncomputable section
namespace BitYCarried
open BitXCode BitYCost
open BitXCode (index)
open BitYBackend (Rate Cost)
open KalaiLocalRootCRT (PrimePower moduli sizeProduct Tables carriedWeight)
open KalaiPhysicalFilter (LocalRoots CoprimeChain modulus joinAll)
open BitYPre (mul_apply le_apply)
open BitYMetadata (rootFee sqrt_counted)
open KalaiClassLaw (cap)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable {N W : ℕ} {fs : List PrimePower} {D : ℤ}
variable {a b c d x ρ : T} {i j k l : ℕ}

def preCost (N W : ℕ) :=
  W*powerFee W+W*productFee W+rootFee (4*N).size+200*N.size+38*W+950

theorem amount (ok : Fits W fs) (h : Within a ρ (pack fs) i) :
    Within (.app modulusCode (.app moduliCode a)) ρ (num (modulus (moduli fs)))
      (i+W*powerFee W+W*productFee W+460) :=
  (modulus_run ok (moduli_run ok h)).mono (by omega)

theorem cap_run (h : Within a ρ (num N) i) :
    Within (.app YPrograms.code.KalaiClassLaw.cap a) ρ (num (cap N))
      (i+rootFee (4*N).size+200*N.size+240) := by
  have m := mul_apply (Within.literal (y:=num 4)) (Within.arg (x:=num N)
    (f:=T.pair (sqrtCode.app ((mulCode.app (num 4).literal).app (index 0))) ρ))
  exact (Within.app .lam h (sqrt_counted m)).mono (by rw [show Nat.size 4=3 from rfl]; omega)

theorem preflight (ok : Fits W fs) (h : Within a ρ (pack fs) i) (v : Within b ρ (num N) j) :
    Within (.app (.app leCode (.app modulusCode (.app moduliCode a)))
      (.app YPrograms.code.KalaiClassLaw.cap b)) ρ
      (.bit (decide (modulus (moduli fs) ≤ cap N))) (i+j+preCost N W) :=
  (le_apply (amount ok h) (cap_run v)).mono (by have := ok.width; unfold preCost; omega)

def numeratorCost (W : ℕ) := W*powerFee W+W*productFee W+500
def denomCost (W : ℕ) := W*totalFee W+400*W+500
def combineCost (W : ℕ) := W*powerFee W+W*joinFee W+W*productFee W+1000

theorem numerator (ok : Fits W fs) {cs : Tables D (moduli fs)} (rep : RT D fs cs x)
    (u : Within a ρ (integer D) i) (v : Within b ρ (pack fs) j) (r : Within c ρ x k) :
    Within (.app (.app (.app tableCode a) (.app moduliCode b)) c) ρ
      (num (sizeProduct D (moduli fs) cs)) (i+j+k+numeratorCost W) :=
  (table_run ok rep u (moduli_run ok v) r).mono (by unfold numeratorCost; omega)

theorem denominator (ok : Fits W fs) (u : Within a ρ (pack fs) i) :
    Within (.app (.app mulCode (.literal (num 4))) (.app totalCode a)) ρ
      (num (4*carriedWeight fs)) (i+denomCost W) :=
  (mul_apply (Within.literal (y:=num 4)) (total_run ok u)).mono
    (by have := ok.total; unfold denomCost; rw [show Nat.size 4=3 from rfl]; omega)

theorem combine (ok : Fits W fs) (cop : CoprimeChain (moduli fs))
    {rs : LocalRoots D (moduli fs)} (rep : RLocal D (moduli fs) rs x)
    (u : Within a ρ (integer D) i) (v : Within b ρ (pack fs) j)
    (q : Within c ρ .nil k) (w : Within d ρ x l) :
    Within (.app (.app (.app (.app joinCode a) (.app moduliCode b)) c) d) ρ
      (residue (modulus (moduli fs)) (joinAll D (moduli fs) cop rs).val)
      (i+j+k+l+combineCost W) :=
  (join_run ok cop rep u (moduli_run ok v) q w).mono (by unfold combineCost; omega)

theorem coin_widths (ok : Fits W fs) (cs : Tables D (moduli fs)) :
    (sizeProduct D (moduli fs) cs).size ≤ W ∧ (4*carriedWeight fs).size ≤ 3+2*W :=
  ⟨(Nat.size_le_size (table_bound fs cs)).trans ok.width,
   (BitYArithmetic.size_mul _ _).trans (Nat.add_le_add (show Nat.size 4≤3 by decide) ok.total)⟩

variable {X : ℕ → Type} {w : Cost X}

theorem preCost_rate (h : Rate 0 w) : Rate 0 (fun N x=>preCost N (w N x)) := by
  have c := Rate.c (X:=X)
  have s : Rate (X:=X) 0 (fun N _ => (4*N).size) :=
    ((c 3).add Rate.bits).mono (Filter.Eventually.of_forall fun N _ => BitYArithmetic.size_mul 4 N)
  have p := (h.left (power_rate h)).add (h.left (product_rate h))
  exact (((p.add (BitYClassLabel.root_rate s)).add ((c 200).left Rate.bits)).add
    ((c 38).left h)).add (c 950)

theorem numeratorCost_rate (h : Rate 0 w) : Rate 0 (fun N x=>numeratorCost (w N x)) :=
  ((h.left (power_rate h)).add (h.left (product_rate h))).add (Rate.c 500)

theorem denomCost_rate (h : Rate 0 w) : Rate 0 (fun N x=>denomCost (w N x)) :=
  ((h.left (total_rate h)).add ((Rate.c 400).left h)).add (Rate.c 500)

theorem combineCost_rate (h : Rate 0 w) : Rate 0 (fun N x=>combineCost (w N x)) :=
  (((h.left (power_rate h)).add (h.left (join_rate h))).add (h.left (product_rate h))).add (Rate.c 1000)

end BitYCarried
#print axioms BitYCarried.preflight
#print axioms BitYCarried.combine
#print axioms BitYCarried.coin_widths
