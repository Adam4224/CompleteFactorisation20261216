module

public import BitYSparseRecover

@[expose] public section

/-! Test the first two coefficients of a recovered polynomial. Empty
positions are interpreted as packed zero just as at source. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

variable {fw : Table m (List (Fin c))} {bw : Table c (List (Fin m))}
    {d v : Vector m w} {e : Vector c w}
open BitSparsePaidKrylov (observe replay dot combine step)
variable {u : Vector m w} {B : ℕ}
open BitSparsePaidScan (zero trim)
open BitSparseCorePrice.Recovery (shape Tape)
open BitSparsePaidRecover (recover Good)
open BitSparsePaidTrial (trial budget)
open BitSparsePaidCheck (check)
variable {i : Fin m} {a : Tape w}

theorem tape_tail (ha : TapeRep w a x) : TapeRep w a.tail x.right := by
  cases a with
  | nil =>
    change x=.nil at ha
    subst x
    rfl
  | cons d a =>
    obtain ⟨_,_,rfl,_,h⟩ := ha
    exact h

def headCode (w a : T) : T := .branch a (zeroPacked w) (.fst a)
def zeroHead (w a : T) : T := .fst (zeroCode w (headCode w a))
def shapeCode (w a : T) : T := guardCode (zeroHead w a) (zeroHead w (.snd a))
def shapeCost (w : ℕ) := 2*packCost w+2*zeroCost w+12

theorem zero_head {p q : T} {j k : ℕ} (ha : TapeRep w a x)
    (ew : Within p ρ (num w) j) (ea : Within q ρ x k) :
    Within (zeroHead p q) ρ
      (.bit (SparseRecoveryCodec.isZeroCode (BitSparseCorePrice.unpack
        (a.getD 0 (BitSparseCorePrice.pack 0))))) (2*j+2*k+packCost w+zeroCost w+3) := by
  have val : ∃ u, Within (headCode p q) ρ u (j+2*k+packCost w+2) ∧
      RPacked w (a.getD 0 (BitSparseCorePrice.pack 0)) u := by
    cases a with
    | nil =>
      change x=.nil at ha
      subst x
      obtain ⟨u,eu,hu⟩ := zero_packed ew
      exact ⟨_,(ea.no eu).mono (by omega),hu⟩
    | cons d a =>
      obtain ⟨_,_,rfl,h,_⟩ := ha
      exact ⟨_,(ea.yes ea.left).mono (by omega),h⟩
  obtain ⟨u,eu,hu⟩ := val
  have h := (zero_counted hu ew eu).left
  rw [(zero _).agrees] at h
  exact h.mono (by omega)

theorem shape_counted {p q : T} {j k : ℕ} (ha : TapeRep w a x)
    (ew : Within p ρ (num w) j) (ea : Within q ρ x k) :
    Within (shapeCode p q) ρ (.bit (shape a)) (4*j+4*k+shapeCost w) :=
  (guard_eval (zero_head ha ew ea) (zero_head (tape_tail ha) ew ea.snd)).mono
    (by unfold shapeCost; omega)

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.shape_counted
