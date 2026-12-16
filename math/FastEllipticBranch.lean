module

public import FastEllipticBits
public import NumericalPrimeBands

@[expose] public section

/-! Astra 6.2. The fast branch on the printed first-valid residue blocks. -/
noncomputable section
namespace FastEllipticBranch
open FastEllipticBits GuardedEllipticTrial GuardedEllipticProbability GuardedEllipticStreaming
open GuardedCantorArithmetic
open scoped Classical

private theorem blockBounds {a : ℕ} (pos : 0<a) : a≤2^a.size ∧ 2^a.size≤2*a := by
  have sz : 0<a.size := by
    rw [Nat.lt_size,pow_zero]
    omega
  have prev : 2^(a.size-1)≤a := Nat.lt_size.mp (by omega)
  have upper : a<2^a.size := Nat.size_le.mp le_rfl
  refine ⟨upper.le,?_⟩
  calc
    2^a.size = 2^(a.size-1+1) := by congr 1; omega
    _ = 2^(a.size-1)*2 := pow_succ _ _
    _ ≤ 2*a := by omega

/-- The success probability is measured on the complete padded bit blocks. -/
def splitProbability (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w s : ℕ) : ℝ :=
  (Fintype.card (TapeWins a primeTest y w (2^a.size) s):ℝ)/((2^(a.size):ℕ):ℝ)^(3*s)

theorem probabilityBounds (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w s : ℕ) :
    0≤splitProbability a primeTest y w s ∧ splitProbability a primeTest y w s≤1 := by
  unfold splitProbability
  have denom : 0<(((2^a.size:ℕ):ℝ)^(3*s)) := by positivity
  refine ⟨by positivity,(div_le_one denom).mpr ?_⟩
  have h : Fintype.card (TapeWins a primeTest y w (2^a.size) s)≤
      Fintype.card (TripleTape (2^a.size) s) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [tripleTapeCard] at h
  exact_mod_cast h

/-- Two field counts give a split that is actually returned, on the
unconditioned bit tape of the streaming trial. At least one block is read
per coordinate (`s+1`), even when more are permitted. -/
theorem splitProbabilityFromCounts {a p q : ℕ} [NeZero a] [NeZero p] [NeZero q]
    [Fact p.Prime] [Fact q.Prime] (divides : p*q∣a) (cop : p.Coprime q)
    (primeTest : ℕ→Bool) (correct : ∀ r, primeTest r = decide r.Prime) (y w G L s : ℕ)
    (target : G≤Nat.card {t : Draw (ZMod p) // TargetGood y w t})
    (second : ∀ r : ℕ, r.Prime → L≤Nat.card {t : Draw (ZMod q) // SecondGood r t}) :
    ((G:ℝ)*L)/(8*(p:ℝ)^3*(q:ℝ)^3) ≤ splitProbability a primeTest y w (s+1) := by
  let M : ℕ := 2^a.size
  have cap : a≤M ∧ M≤2*a := blockBounds (NeZero.pos a)
  have Mp : 0<(M:ℝ) := by dsimp [M]; positivity
  have pp : 0<(p:ℝ) := by exact_mod_cast (NeZero.pos p)
  have qp : 0<(q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have raw : G*L*(a/(p*q))^3≤Nat.card (RawWins a primeTest y w) :=
    streamSuccessCount divides cop primeTest correct y w G L target second
  have count : G*L*(a/(p*q))^3*(M^s)^3 ≤
      Fintype.card (TapeWins a primeTest y w M (s+1)) := by
    rw [tapeWinsCard cap.1]
    exact Nat.mul_le_mul raw (Nat.pow_le_pow_left (occurrenceFloor a M s) 3)
  have castCount : (G:ℝ)*L*((a/(p*q):ℕ):ℝ)^3*((M:ℝ)^s)^3 ≤
      (Fintype.card (TapeWins a primeTest y w M (s+1)):ℝ) := by exact_mod_cast count
  have d : ((a/(p*q):ℕ):ℝ)=(a:ℝ)/((p:ℝ)*q) := by
    apply (eq_div_iff (mul_ne_zero pp.ne' qp.ne')).mpr
    exact_mod_cast Nat.div_mul_cancel divides
  have half : (1/2:ℝ)≤(a:ℝ)/M := by
    apply (le_div_iff₀ Mp).mpr
    have h : (M:ℝ)≤2*(a:ℝ) := by exact_mod_cast cap.2
    linarith only [h]
  have cube := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) half 3
  have scaled := mul_le_mul_of_nonneg_left cube
    (show 0≤(G:ℝ)*L/((p:ℝ)^3*(q:ℝ)^3) by positivity)
  have index : 3*(s+1)=s*3+3 := by omega
  change _≤(Fintype.card (TapeWins a primeTest y w M (s+1)):ℝ)/(M:ℝ)^(3*(s+1))
  calc
    _ = ((G:ℝ)*L/((p:ℝ)^3*(q:ℝ)^3))*(1/2:ℝ)^3 := by
      field_simp [pp.ne',qp.ne']
      norm_num
    _ ≤ ((G:ℝ)*L/((p:ℝ)^3*(q:ℝ)^3))*((a:ℝ)/M)^3 := scaled
    _ = ((G:ℝ)*L*((a/(p*q):ℕ):ℝ)^3*((M:ℝ)^s)^3)/(M:ℝ)^(3*(s+1)) := by
      rw [d,index,pow_add,pow_mul]
      field_simp [Mp.ne',pp.ne',qp.ne']
    _ ≤ _ := div_le_div_of_nonneg_right castCount (by positivity)





/-- Recheck a returned divisor against the numerical residual. -/
def verify {T : Type*} (a : ℕ) : Result T → Option ℕ
  | .factor d => if proper a d then some d else none
  | _ => none

private theorem verify_none {a : ℕ} {T : Type*} (r : Result T) :
    verify a r=none ↔ ¬Split (a:=a) r := by
  cases r with
  | ok x => simp [verify,Split]
  | invalid => simp [verify,Split]
  | factor d => by_cases h : proper a d <;> simp [verify,Split,h]

private theorem verify_factor {a d : ℕ} {T : Type*} (r : Result T) :
    verify a r=some d → proper a d := by
  cases r with
  | ok t => simp [verify]
  | invalid => simp [verify]
  | factor e =>
    by_cases h : proper a e
    · simpa [verify,h,Option.some.injEq] using (fun j : e=d => j ▸ h)
    · simp [verify,h]

def firstReturn : (h : ℕ) → (Fin h → Option ℕ) → Option ℕ
  | 0, _ => none
  | h+1, f => match f 0 with
    | none => firstReturn h (fun i => f i.succ)
    | some d => some d

private theorem first_none {h : ℕ} (f : Fin h→Option ℕ) :
    firstReturn h f=none ↔ ∀ i,f i=none := by
  induction h with
  | zero => simp [firstReturn]
  | succ h ih =>
    rw [firstReturn,Fin.forall_fin_succ]
    cases e : f 0 <;> simp [e,ih]

private theorem first_some {h d : ℕ} (f : Fin h→Option ℕ) (e : firstReturn h f=some d) :
    ∃ i,f i=some d := by
  induction h with
  | zero => simp [firstReturn] at e
  | succ h ih =>
    rw [firstReturn] at e
    cases b : f 0 with
    | none =>
      rw [b] at e
      obtain ⟨i,hi⟩ := ih _ e
      exact ⟨i.succ,hi⟩
    | some x =>
      rw [b] at e
      exact ⟨0,b.trans e⟩

abbrev BranchTape (a s h : ℕ) := Fin h → TripleTape (2^a.size) s

/-- Stop at the first verified divisor from the streaming trial. -/
def attempts (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w s h : ℕ)
    (t : BranchTape a s h) : Option ℕ :=
  firstReturn h (fun i => verify a (run (a:=a) primeTest y w (2^a.size) s (t i)))

theorem returnedFactor {a d : ℕ} [NeZero a] (primeTest : ℕ→Bool) (y w s h : ℕ)
    (t : BranchTape a s h) (e : attempts a primeTest y w s h t=some d) : proper a d := by
  obtain ⟨i,hi⟩ := first_some _ e
  exact verify_factor (run (a:=a) primeTest y w _ s (t i)) hi

private theorem attemptsNone {a : ℕ} [NeZero a] (primeTest : ℕ→Bool) (y w s h : ℕ)
    (t : BranchTape a s h) : attempts a primeTest y w s h t=none ↔
    ∀ i, ¬Split (a:=a) (run (a:=a) primeTest y w (2^a.size) s (t i)) := by
  unfold attempts
  rw [first_none]
  simp only [verify_none]

private def allMissEquiv {T : Type*} (P : T→Prop) (h : ℕ) :
    {f : Fin h→T // ∀ i, ¬P (f i)} ≃ (Fin h→{t : T // ¬P t}) where
  toFun f i := ⟨f.1 i,f.2 i⟩
  invFun f := ⟨fun i => (f i).1,fun i => (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Failed (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w s h : ℕ) :=
  {t : BranchTape a s h // attempts a primeTest y w s h t=none}

private theorem failedCard (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w s h : ℕ) :
    Fintype.card (Failed a primeTest y w s h) =
      (Fintype.card (TripleTape (2^a.size) s)-Fintype.card (TapeWins a primeTest y w (2^a.size) s))^h := by
  let P := fun t : TripleTape (2^a.size) s => Split (a:=a) (run (a:=a) primeTest y w (2^a.size) s t)
  let e : Failed a primeTest y w s h ≃ {f : BranchTape a s h // ∀ i, ¬P (f i)} :=
    Equiv.subtypeEquiv (Equiv.refl _) (attemptsNone primeTest y w s h)
  rw [Fintype.card_congr (e.trans (allMissEquiv P h)),Fintype.card_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_subtype_compl P]
  have wins_eq : Fintype.card {x // P x} = Fintype.card (TapeWins a primeTest y w (2^a.size) s) :=
    Fintype.card_congr (Equiv.refl _)
  rw [wins_eq]

def failureProbability (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w s h : ℕ) : ℝ :=
  (Fintype.card (Failed a primeTest y w s h):ℝ)/(Fintype.card (TripleTape (2^a.size) s):ℝ)^h

theorem failureProbabilityExact (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w s h : ℕ) :
    failureProbability a primeTest y w s h=(1-splitProbability a primeTest y w s)^h := by
  have cardLe : Fintype.card (TapeWins a primeTest y w (2^a.size) s)≤
      Fintype.card (TripleTape (2^a.size) s) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have pos : (Fintype.card (TripleTape (2^a.size) s):ℝ)≠0 := by
    rw [tripleTapeCard]
    positivity
  unfold failureProbability splitProbability
  rw [failedCard,Nat.cast_pow,Nat.cast_sub cardLe,←div_pow,sub_div, div_self pos]
  simp only [tripleTapeCard,Nat.cast_pow]

/-- The bounded program either returns an actual verified divisor or
exhausts the printed fair-bit attempts. This bound needs no independence
assumption about earlier calls, which are held fixed when its fresh tape
is supplied. -/
theorem amplified {a : ℕ} [NeZero a] (primeTest : ℕ→Bool) (y w s h : ℕ) {rate : ℝ}
    (nonneg : 0≤rate) (one : rate≤splitProbability a primeTest y w s) :
    failureProbability a primeTest y w s h≤Real.exp (-(h:ℝ)*rate) := by
  rw [failureProbabilityExact]
  have upper := (probabilityBounds a primeTest y w s).2
  exact (pow_le_pow_left₀ (sub_nonneg.mpr upper) (sub_le_sub_left one 1) h).trans
    (BoundedGaussian.exhaustion nonneg (one.trans upper) h)

#print axioms splitProbabilityFromCounts
#print axioms returnedFactor
#print axioms amplified

end FastEllipticBranch
end
