module

public import BitTapeOrderHalf
public import BitTapeOrderEuclid

@[expose] public section

/-! Center a coefficient by the exact shift, remainder and subtraction
used in the Hensel clock. Both original signed words survive the call. -/
namespace BitTape.Order.Center
open BitTape.Order.Add (Port term term_length bank)

inductive Work where
  | half | negativeHalf | shifted | residue
  deriving DecidableEq

instance : Fintype Work where
  elems := {.half,.negativeHalf,.shifted,.residue}
  complete i := by cases i <;> simp

abbrev Wide := Port ⊕ Work

private def store (a d o h j s r : List Cell) : Store Wide Cell
  | .inl i => bank a d o i
  | .inr .half => h
  | .inr .negativeHalf => j
  | .inr .shifted => s
  | .inr .residue => r

private theorem fill (a d o : List Cell) : store a d o [] [] [] []=Block.fill Work (bank a d o) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def halfLink (neg : Bool) : Link Bool Wide where
  toSlot
    | false => some (.inl .y)
    | true => some (.inr (if neg then .negativeHalf else .half))
  fromSlot
    | .inl .y => some false
    | .inr .negativeHalf => if neg then some true else none
    | .inr .half => if neg then none else some true
    | _ => none
  forward := by rintro (_|_) j h <;> cases h <;> cases neg <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases neg <;> cases h <;> rfl

def half (neg : Bool) := (halfLink neg).subcall (Half.block neg)

def shiftLink : Link Port Wide where
  toSlot
    | .x => some (.inl .x)
    | .y => some (.inr .half)
    | .out => some (.inr .shifted)
  fromSlot
    | .inl .x => some .x
    | .inr .half => some .y
    | .inr .shifted => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def remLink : Link Port Wide where
  toSlot
    | .x => some (.inr .shifted)
    | .y => some (.inl .y)
    | .out => some (.inr .residue)
  fromSlot
    | .inr .shifted => some .x
    | .inl .y => some .y
    | .inr .residue => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def sumLink : Link Port Wide where
  toSlot
    | .x => some (.inr .residue)
    | .y => some (.inr .negativeHalf)
    | .out => some (.inl .out)
  fromSlot
    | .inr .residue => some .x
    | .inr .negativeHalf => some .y
    | .inl .out => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def shift := shiftLink.subcall Add.block
def reduce := remLink.subcall Rem.block
def sum := sumLink.subcall Add.block
def erase (i : Work) := Block.clear (Sum.inr i : Wide)
def clean := (erase .half).seq ((erase .negativeHalf).seq ((erase .shifted).seq (erase .residue)))

private theorem cleanup (x y out h j s r : List Cell) :
    clean.Exec (store x y out h j s r) (store x y out [] [] [] [])
      (h.length+j.length+s.length+r.length+11) := by
  have h₁ : (erase .half).Exec (store x y out h j s r) (store x y out [] j s r) (h.length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have h₂ : (erase .negativeHalf).Exec (store x y out [] j s r) (store x y out [] [] s r) (j.length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have h₃ : (erase .shifted).Exec (store x y out [] [] s r) (store x y out [] [] [] r) (s.length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have h₄ : (erase .residue).Exec (store x y out [] [] [] r) (store x y out [] [] [] []) (r.length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  exact (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by omega)

def inner := (half false).seq ((half true).seq (shift.seq (reduce.seq (sum.seq clean))))
def block : Block Port := Mod.Mount.hide inner

def price (a b : ℕ) : ℕ := Euclid.price (a+b+1) b+40*(a+b+3)

private theorem sum_width (a b : ℤ) : (a+b).natAbs.size≤a.natAbs.size+b.natAbs.size+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have pa : 2^a.natAbs.size≤2^(a.natAbs.size+b.natAbs.size) := by gcongr; omega
  have pb : 2^b.natAbs.size≤2^(a.natAbs.size+b.natAbs.size) := by gcongr; omega
  have xa := Nat.lt_size_self a.natAbs
  have xb := Nat.lt_size_self b.natAbs
  have f := Int.natAbs_add_le a b
  omega

theorem exec {d a : ℤ} (pos : 0<d) :
    block.Exec (bank (term a) (term d) []) (bank (term a) (term d) (term (HenselCertificate.center d a)))
      (price a.natAbs.size d.natAbs.size) := by
  let x := term a
  let y := term d
  let h := Half.result false d
  let j := Half.result true d
  let s := a+h
  let r := s%d
  let out := term (r+j)
  have a₁ : (half false).Exec (store x y [] [] [] [] [])
      (store x y [] (term h) [] [] []) (Half.price d.natAbs.size) := by
    apply (halfLink false).subrun (Half.exec pos false)
    · rintro (_|_) <;> rfl
    · rintro (_|_) <;> rfl
    · rintro (i|i) e <;> cases i <;> first | rfl | cases e
  have a₂ : (half true).Exec (store x y [] (term h) [] [] [])
      (store x y [] (term h) (term j) [] []) (Half.price d.natAbs.size) := by
    apply (halfLink true).subrun (Half.exec pos true)
    · rintro (_|_) <;> rfl
    · rintro (_|_) <;> rfl
    · rintro (i|i) e <;> cases i <;> first | rfl | cases e
  have a₃ : shift.Exec (store x y [] (term h) (term j) [] [])
      (store x y [] (term h) (term j) (term s) []) (Add.price a.natAbs.size h.natAbs.size) := by
    apply shiftLink.subrun (Add.exec a h)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) e <;> cases i <;> first | rfl | cases e
  have a₄ : reduce.Exec (store x y [] (term h) (term j) (term s) [])
      (store x y [] (term h) (term j) (term s) (term r)) (Rem.price s.natAbs.size d.natAbs.size) := by
    apply remLink.subrun (Rem.exec (a:=s) pos)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) e <;> cases i <;> first | rfl | cases e
  have a₅ : sum.Exec (store x y [] (term h) (term j) (term s) (term r))
      (store x y out (term h) (term j) (term s) (term r)) (Add.price r.natAbs.size j.natAbs.size) := by
    apply sumLink.subrun (Add.exec r j)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) e <;> cases i <;> first | rfl | cases e
  have z := cleanup x y out (term h) (term j) (term s) (term r)
  have outEq : out=term (HenselCertificate.center d a) := by
    change term ((a+Half.result false d)%d+Half.result true d)=_
    rw [Half.positive_value pos,Half.negative_value pos,HenselCertificate.center,sub_eq_add_neg]
  have run := a₁.seq (a₂.seq (a₃.seq (a₄.seq (a₅.seq z))))
  rw [outEq] at run
  have hLen : h.natAbs.size≤d.natAbs.size := Half.width false
  have jLen : j.natAbs.size≤d.natAbs.size := Half.width true
  have sLen : s.natAbs.size≤a.natAbs.size+d.natAbs.size+1 := (sum_width a h).trans (by omega)
  have rLen : r.natAbs.size≤d.natAbs.size := by
    apply Nat.size_le_size
    have nonneg : 0≤r := Int.emod_nonneg _ pos.ne'
    have lt : r<d := Int.emod_lt_of_pos _ pos
    omega
  have bound : Rem.price s.natAbs.size d.natAbs.size≤Euclid.price (a.natAbs.size+d.natAbs.size+1) d.natAbs.size := by
    unfold Rem.price Euclid.price Trunc.price Mod.Rem.price
    gcongr
  apply Mod.Mount.hide_exec (P:=inner)
  rw [←fill,←fill]
  refine run.mono ?_
  simp only [price,Half.price,Add.price,term_length]
  omega

theorem clock_bound (A : ℕ) (a d : ℤ) :
    price a.natAbs.size d.natAbs.size≤12*BitPublicLiftClock.divideTicks A a d := by
  unfold price Euclid.price Trunc.price Mod.Rem.price BitPublicLiftClock.divideTicks BitPublicOrderClock.width
  ring_nf
  omega

theorem paid (A : ℕ) {q a : ℤ} (pos : 0<q) :
    block.Exec (bank (term a) (term q) []) (bank (term a) (term q) (term (HenselCertificate.center q a)))
      (12*BitPublicLiftClock.divideTicks A a q) :=
  (exec pos).mono (clock_bound A a q)

end BitTape.Order.Center
#print axioms BitTape.Order.Center.paid
