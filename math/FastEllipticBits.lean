module

public import GuardedEllipticStreaming
public import BoundedGaussian

@[expose] public section

/-! Astra 6.2. Exact finite fair-bit draws for the streaming elliptic trial. -/
namespace FastEllipticBits

open GuardedCantorArithmetic GuardedEllipticTrial GuardedEllipticStreaming
open scoped Classical

abbrev Blocks (M s : ℕ) := Fin s → Fin M

/-- Read up to `s` blocks, stopping at the first value below the modulus. -/
def scalar (a M : ℕ) : (s : ℕ) → Blocks M s → Option (Fin a)
  | 0, _ => none
  | s+1, t => if h : (t 0).val < a then some ⟨(t 0).val,h⟩
             else scalar a M s (fun i => t i.succ)

abbrev Fiber (a M s : ℕ) (x : Fin a) := {t : Blocks M s // scalar a M s t=some x}
abbrev Padding (a M : ℕ) := {b : Fin M // ¬b.val<a}

private theorem scalarCons (b : Fin M) (t : Blocks M s) :
    scalar a M (s+1) (Fin.cons b t) =
      if h : b.val<a then some ⟨b.val,h⟩ else scalar a M s t := by
  simp [scalar, Fin.cons_zero, Fin.cons_succ]

private def fiberSucc {a M : ℕ} (le : a≤M) (s : ℕ) (x : Fin a) :
    Fiber a M (s+1) x ≃ Blocks M s ⊕ (Padding a M × Fiber a M s x) where
  toFun z :=
    if h : (z.1 0).val<a then .inl (fun i => z.1 i.succ)
    else .inr (⟨z.1 0,h⟩,⟨fun i => z.1 i.succ, by
      simpa only [scalar,dif_neg h] using z.property⟩)
  invFun z := match z with
    | .inl t => ⟨Fin.cons (Fin.castLE le x) t,by
      rw [scalarCons]
      exact dif_pos x.isLt⟩
    | .inr ⟨b,t⟩ => ⟨Fin.cons b.1 t.1,by rw [scalarCons,dif_neg b.2,t.2]⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    by_cases h : (z.1 0).val<a
    · rw [dif_pos h]
      have found : (⟨(z.1 0).val,h⟩ : Fin a)=x := by
        apply Option.some.inj
        simpa only [scalar,dif_pos h] using z.2
      have head : Fin.castLE le x=z.1 0 := by
        apply Fin.ext
        exact congrArg (fun w : Fin a => w.val) found.symm
      change Fin.cons (Fin.castLE le x) (fun i => z.1 i.succ)=z.1
      rw [head]
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    · rw [dif_neg h]
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
  right_inv z := by
    cases z with
    | inl t => simp [Fin.cons_zero, Fin.cons_succ, x.isLt]
    | inr u => rcases u with ⟨⟨b,h⟩,⟨t,ht⟩⟩
               simp [Fin.cons_zero, Fin.cons_succ, h]

private theorem blockCard (M s : ℕ) : Fintype.card (Blocks M s)=M^s := by
  simp [Fintype.card_pi]

private def acceptedBlock {a M : ℕ} (le : a≤M) : {b : Fin M // b.val<a} ≃ Fin a where
  toFun b := ⟨b.1.val,b.2⟩
  invFun b := ⟨Fin.castLE le b,b.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem paddingCard {a M : ℕ} (le : a≤M) : Fintype.card (Padding a M)=M-a := by
  change Fintype.card {b : Fin M // ¬(fun b : Fin M => b.val<a) b}=M-a
  rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_congr (acceptedBlock le),Fintype.card_fin]

/-- The common number of tapes for each accepted output. -/
def occurrences (a M : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => M^s+(M-a)*occurrences a M s

theorem scalarFiberCard {a M s : ℕ} (le : a≤M) (x : Fin a) :
    Fintype.card (Fiber a M s x)=occurrences a M s := by
  induction s with
  | zero =>
    change Fintype.card {t : Blocks M 0 // scalar a M 0 t=some x}=0
    simp [scalar]
  | succ s ih =>
    rw [Fintype.card_congr (fiberSucc le s x),Fintype.card_sum,Fintype.card_prod,blockCard,paddingCard le,ih,occurrences]

theorem occurrenceFloor (a M s : ℕ) : M^s≤occurrences a M (s+1) := by
  rw [occurrences]
  exact Nat.le_add_right _ _





noncomputable section

abbrev TripleTape (M s : ℕ) := Blocks M s × Blocks M s × Blocks M s
abbrev Triple (a : ℕ) := Fin a × Fin a × Fin a

def triple (a M s : ℕ) (t : TripleTape M s) : Option (Triple a) := do
  let A ← scalar a M s t.1
  let x ← scalar a M s t.2.1
  let y ← scalar a M s t.2.2
  pure (A,x,y)

theorem tripleEq {a M s : ℕ} (t : TripleTape M s) (z : Triple a) :
    triple a M s t=some z ↔ scalar a M s t.1=some z.1 ∧
      scalar a M s t.2.1=some z.2.1 ∧ scalar a M s t.2.2=some z.2.2 := by
  rcases z with ⟨A,x,y⟩
  unfold triple
  cases hA : scalar a M s t.1 <;> cases hx : scalar a M s t.2.1 <;>
    cases hy : scalar a M s t.2.2 <;> simp [hA,hx,hy,Prod.mk.injEq]

abbrev TripleFiber (a M s : ℕ) (z : Triple a) := {t : TripleTape M s // triple a M s t=some z}

private def tripleFiberEquiv (a M s : ℕ) (z : Triple a) :
    TripleFiber a M s z ≃ Fiber a M s z.1 × Fiber a M s z.2.1 × Fiber a M s z.2.2 where
  toFun t :=
    let e := (tripleEq t.1 z).mp t.2
    (⟨t.1.1,e.1⟩,⟨t.1.2.1,e.2.1⟩,⟨t.1.2.2,e.2.2⟩)
  invFun u :=
    ⟨(u.1.1,u.2.1.1,u.2.2.1),(tripleEq _ _).mpr ⟨u.1.2,u.2.1.2,u.2.2.2⟩⟩
  left_inv t := by rcases t with ⟨⟨_,_,_⟩,_⟩; rfl
  right_inv u := by rcases u with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩; rfl

theorem tripleFiberCard {a M s : ℕ} (le : a≤M) (z : Triple a) :
    Fintype.card (TripleFiber a M s z)=(occurrences a M s)^3 := by
  rw [Fintype.card_congr (tripleFiberEquiv a M s z)]
  simp only [Fintype.card_prod,scalarFiberCard le, pow_succ,pow_zero,one_mul]
  exact (mul_assoc _ _ _).symm

theorem tripleTapeCard (M s : ℕ) : Fintype.card (TripleTape M s)=M^(3*s) := by
  simp only [Fintype.card_prod,blockCard]
  rw [show 3*s=s*3 by omega,pow_mul]
  ring

def residueEquiv (a : ℕ) [NeZero a] : Fin a ≃ ZMod a where
  toFun x := x.val
  invFun x := ⟨x.val,x.val_lt⟩
  left_inv x := Fin.ext (by
    change ((x.val : ZMod a).val)=x.val
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt])
  right_inv := ZMod.natCast_zmod_val

def drawEquiv (a : ℕ) [NeZero a] : Triple a ≃ Draw (ZMod a) where
  toFun z := ⟨residueEquiv a z.1,residueEquiv a z.2.1,residueEquiv a z.2.2⟩
  invFun z := ((residueEquiv a).symm z.A,(residueEquiv a).symm z.x,(residueEquiv a).symm z.y)
  left_inv z := by simp
  right_inv z := by cases z; simp

/-- Run exactly the streaming trial when all three scalars were read.
A scalar exhausts its own cap before any use of its missing value. -/
def run {a : ℕ} [NeZero a] (primeTest : ℕ→Bool) (y w M s : ℕ)
    (t : TripleTape M s) : Result (GuardedEllipticArithmetic.RawPoint (ZMod a)) :=
  match triple a M s t with
  | none => .invalid
  | some z => trialStream primeTest y w (drawEquiv a z)

def Split {a : ℕ} {T : Type*} (r : Result T) : Prop :=
  ∃ d, proper a d ∧ r=.factor d

abbrev TapeWins (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w M s : ℕ) :=
  {t : TripleTape M s // Split (a:=a) (run (a:=a) primeTest y w M s t)}

abbrev RawWins (a : ℕ) (primeTest : ℕ→Bool) (y w : ℕ) :=
  {z : Draw (ZMod a) // Split (a:=a) (trialStream primeTest y w z)}

private abbrev GoodTriple (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w : ℕ) :=
  {z : Triple a // Split (a:=a) (trialStream primeTest y w (drawEquiv a z))}

private theorem runWins {a : ℕ} [NeZero a] (primeTest : ℕ→Bool) (y w M s : ℕ) (t : TripleTape M s) :
    Split (a:=a) (run (a:=a) primeTest y w M s t) ↔
      ∃ z : GoodTriple a primeTest y w, triple a M s t=some z.1 := by
  unfold run
  cases e : triple a M s t with
  | none => simp [Split]
  | some z =>
    constructor
    · exact fun h => ⟨⟨z,h⟩,rfl⟩
    · rintro ⟨u,hu⟩
      cases (Option.some.inj hu)
      exact u.2

private def partition (a : ℕ) [NeZero a] (primeTest : ℕ→Bool) (y w M s : ℕ) :
    (Σ z : GoodTriple a primeTest y w, TripleFiber a M s z.1) ≃ TapeWins a primeTest y w M s := by
  let f : (Σ z : GoodTriple a primeTest y w, TripleFiber a M s z.1) → TapeWins a primeTest y w M s :=
    fun z => ⟨z.2.1,(runWins primeTest y w M s z.2.1).mpr ⟨z.1,z.2.2⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨z,t⟩ ⟨u,v⟩ h
    have same : t.1=v.1 := congrArg Subtype.val h
    have label : z=u := Subtype.ext (Option.some.inj (t.2.symm.trans (same ▸ v.2)))
    subst u
    cases Subtype.ext same
    rfl
  · intro t
    obtain ⟨z,h⟩ := (runWins primeTest y w M s t.1).mp t.2
    exact ⟨⟨z,⟨t.1,h⟩⟩,rfl⟩

theorem tapeWinsCard {a : ℕ} [NeZero a] (le : a≤M) (s : ℕ) (primeTest : ℕ→Bool) (y w : ℕ) :
    Fintype.card (TapeWins a primeTest y w M s) =
      Nat.card (RawWins a primeTest y w)*(occurrences a M s)^3 := by
  rw [←Fintype.card_congr (partition a primeTest y w M s),Fintype.card_sigma]
  simp only [tripleFiberCard le,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  rw [←Nat.card_eq_fintype_card]
  exact Nat.card_congr ((drawEquiv a).subtypeEquiv (fun _ => Iff.rfl))

#print axioms scalarFiberCard
#print axioms tapeWinsCard

end

end FastEllipticBits
