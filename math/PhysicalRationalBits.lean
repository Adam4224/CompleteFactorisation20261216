module

public import PhysicalRationalAffine
public import OriginalRationalFieldExecution

@[expose] public section

/-! Astra 6.2. The main and auxiliary rational draws read actual fair
bits. Their arithmetic interval indices and exact certified prime
decision preserve the original first-success law. -/
noncomputable section
namespace PhysicalRationalBits

open OriginalRationalFieldDraw OriginalRationalFieldExecution
open PhysicalRationalAffine FifthIncoming
open MainInternalChildLoop (Tape)
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 14500
universe u

abbrev PrimeBits (M : ℕ) := Bits (3*M/4) M
abbrev OffsetBits (M : ℕ) := Bits (M/2) (3*M/4)
abbrev DrawBits (M tQ tr : ℕ) := Tape (PrimeBits M) tQ × Tape (OffsetBits M) tr

def mapTape {A B : Type u} (e : A≃B) : ∀ k,Tape A k≃Tape B k
  | 0 => Equiv.refl _
  | k+1 => e.prodCongr (mapTape e k)

def equiv (M tQ tr : ℕ) : DrawBits M tQ tr≃DrawTape M tQ tr :=
  (mapTape (changeBits (3*M/4) M) tQ).prodCongr (mapTape (changeBits (M/2) (3*M/4)) tr)

def primeWord (test : ℕ→Bool) (M : ℕ) (t : PrimeBits M) : Option ℕ :=
  (affine (3*M/4) M (NativeProbeFairBits.decode _ t)).filter test

def offsetWord (M : ℕ) (t : OffsetBits M) : Option ℕ :=
  affine (M/2) (3*M/4) (NativeProbeFairBits.decode _ t)

theorem exactTest (test : ℕ→Bool) (correct : ∀ p,test p=true ↔ p.Prime) :
    test=(fun p=>decide p.Prime) := by
  funext p
  by_cases hp : p.Prime
  · simp only [decide_eq_true hp,(correct p).mpr hp]
  · have h : ¬test p=true := fun t=>(hp ((correct p).mp t))
    rw [Bool.eq_false_iff.mpr h,decide_eq_false hp]

theorem primeWord_eq (test : ℕ→Bool) (correct : ∀ p,test p=true ↔ p.Prime)
    (M : ℕ) (t : PrimeBits M) :
    primeWord test M t=proposedPrime M (changeBits (3*M/4) M t) := by
  unfold primeWord proposedPrime primeBand
  rw [decode_affine,exactTest test correct]

theorem offsetWord_eq (M : ℕ) (t : OffsetBits M) :
    offsetWord M t=proposedOffset M (changeBits (M/2) (3*M/4) t) :=
  (decode_affine _ _ t).symm

theorem first_map {A B : Type u} (e : A≃B) (f : A→Option ℕ) (g : B→Option ℕ)
    (point : ∀ a,f a=g (e a)) (k : ℕ) (t : Tape A k) :
    first f k t=first g k (mapTape e k t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,s⟩ := t
    change first f (k+1) (a,s) = first g (k+1) (e a,mapTape e k s)
    simp only [first,point a]
    cases g (e a) with
    | none => exact ih s
    | some _ => rfl

def prime (test : ℕ→Bool) (M tQ : ℕ) (bits : Tape (PrimeBits M) tQ) : Option ℕ :=
  first (primeWord test M) tQ bits

def offset (M tr : ℕ) (bits : Tape (OffsetBits M) tr) : Option ℕ :=
  first (offsetWord M) tr bits

private theorem first_hit {A : Type u} (f : A→Option ℕ) (n : ℕ) (t : Tape A n) (q : ℕ)
    (h : first f n t=some q) : ∃ a,f a=some q := by
  induction n with
  | zero => cases h
  | succ n ih =>
    obtain ⟨a,r⟩ := t
    simp only [first] at h
    cases e : f a with
    | none => exact ih r (by rwa [e] at h)
    | some r' =>
      have q' : r'=q := by simpa only [e,Option.some.injEq] using h
      exact ⟨a,e.trans (congrArg some q')⟩

theorem prime_support (test : ℕ→Bool) (correct : ∀ p,test p=true ↔ p.Prime)
    (M tQ : ℕ) (t : Tape (PrimeBits M) tQ) (q : ℕ) (h : prime test M tQ t=some q) :
    q∈fieldPrimes M := by
  obtain ⟨a,e⟩ := first_hit (primeWord test M) tQ t q h
  rw [primeWord_eq test correct M a] at e
  exact ((primeSupport M _ _).mp e).1

def drawBits (test : ℕ→Bool) (M tQ tr : ℕ) (t : DrawBits M tQ tr) : Option (ℕ×ℕ) :=
  (prime test M tQ t.1).bind fun Q=>(offset M tr t.2).map (fun r=>(Q,r))

theorem draw_eq (test : ℕ→Bool) (correct : ∀ p,test p=true ↔ p.Prime)
    (M tQ tr : ℕ) (t : DrawBits M tQ tr) :
    drawBits test M tQ tr t=draw M tQ tr (equiv M tQ tr t) := by
  obtain ⟨qt,rt⟩ := t
  unfold drawBits prime offset draw equiv
  simp only [Equiv.prodCongr_apply,
    first_map _ _ _ (primeWord_eq test correct M) tQ qt,
    first_map _ _ _ (offsetWord_eq M) tr rt]
  rfl
theorem uniformEquiv {A B : Type*} [Fintype A] [Fintype B] (e : A≃B) (f : B→ℝ) :
    uniform (fun a=>f (e a))=uniform f := by
  unfold uniform
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e (fun a=>f (e a)) f (fun _=>rfl)

theorem draw_law (test : ℕ→Bool) (correct : ∀ p,test p=true ↔ p.Prime)
    (M tQ tr : ℕ) (f : Option (ℕ×ℕ)→ℝ) :
    uniform (fun t : DrawBits M tQ tr=>f (drawBits test M tQ tr t))=finiteMean M tQ tr f := by
  simp_rw [draw_eq test correct M tQ tr]
  exact (uniformEquiv (equiv M tQ tr) (fun u : DrawTape M tQ tr=>f (draw M tQ tr u))).trans (exactOriginal M tQ tr f)

def bitCap (M tQ tr : ℕ) : ℕ := tQ*width (3*M/4) M+tr*width (M/2) (3*M/4)

theorem bitCap_bound {M N : ℕ} (h : M≤N) :
    bitCap M (N.size^3) (N.size^2)≤N.size^4+N.size^3 := by
  have q := bit_length (3*M/4) M N h
  have r := bit_length (M/2) (3*M/4) N (by omega)
  unfold bitCap
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ q) (Nat.mul_le_mul_left _ r)).trans_eq (by ring)

end PhysicalRationalBits
