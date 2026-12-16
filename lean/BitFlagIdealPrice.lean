module

public import BitFlagIdeal
public import BitFlagEntryPrice

@[expose] public section

/-! Astra 6.2. The ideal emitter charges every divisibility test and
every reached extended Euclidean slope calculation before row parity. -/
namespace BitFlagIdealPrice
open BitSparsePaidFold BitFlagLists BitFlagLocalCosts
open BitFlagIdeal (Label)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem atom_length (bad : ℤ) (a : Atom) (xs : SmallPart.Factors) :
    (LiteralPublicFlags.atomEntries bad a xs).length≤xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons pe tl ih =>
    obtain ⟨p,e⟩ := pe
    simp only [LiteralPublicFlags.atomEntries]
    split <;> simp only [List.length_cons] at * <;> omega

def factorCap (A w : ℕ) := 16*(A+1)*(2*w+3)^2+BitFlagAtom.inverseBill A w+2*BitFlagAtom.wordBill A w+7

theorem factor (A : ℕ) (bad : ℤ) (a : Atom) (pe : ℕ×ℕ) (w : ℕ) (hb : bad.natAbs.size≤w)
    (hp : pe.1.size≤w) (he : pe.2.size≤w) (hx : a.point.1.size≤w) (hy : a.point.2.size≤w) :
    BitFlagIdeal.atomBill A bad a pe≤factorCap A w := by
  have bound : BitFlagIdeal.entryWidth a pe≤w := max_le (max_le hp he) (max_le hx hy)
  have test : BitPublicLiftClock.divideTicks A bad (pe.1:ℤ)≤16*(A+1)*(2*w+3)^2 := by
    unfold BitPublicLiftClock.divideTicks BitPublicOrderClock.width
    apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
    simp only [Int.natAbs_natCast]; omega
  have inv := bit_inverse_mono (A:=A) le_rfl bound
  have copy := bit_word_mono (A:=A) le_rfl bound
  dsimp only [BitFlagIdeal.atomBill, factorCap]; omega

def AtomRoom (a : Atom) (n w : ℕ) :=
  a.algebraic.length≤n ∧ a.point.1.size≤w ∧ a.point.2.size≤w ∧ ∀pe∈a.algebraic,pe.1.size≤w ∧ pe.2.size≤w

theorem atom (A : ℕ) (bad : ℤ) (a : Atom) (n w : ℕ) (hb : bad.natAbs.size≤w) (room : AtomRoom a n w) :
    (BitFlagIdeal.atom A bad a a.algebraic).work≤n*factorCap A w+1 := by
  obtain ⟨len,hx,hy,all⟩ := room
  have bound := sum_bound a.algebraic (v:=factorCap A w) (fun pe mem=>factor A bad a pe w hb (all pe mem).1 (all pe mem).2 hx hy)
  exact (BitFlagIdeal.atom A bad a a.algebraic).fits.trans (Nat.add_le_add_right (bound.trans (Nat.mul_le_mul_right _ len)) 1)

theorem word (A : ℕ) (bad : ℤ) (xs : Word) (n w : ℕ) (hb : bad.natAbs.size≤w) (len : xs.length≤n)
    (room : ∀a∈xs,AtomRoom a n w) : (BitFlagIdeal.word A bad xs).work≤BitFlagEntryPrice.wordPrice n n (n*factorCap A w+1) := by
  have body := flatten_live (fun a : Atom=>BitFlagIdeal.atom A bad a a.algebraic) xs n (n*factorCap A w+1)
    (fun a mem=>(atom_length bad a _).trans (room a mem).1) (fun a mem=>atom A bad a n w hb (room a mem))
  exact body.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)

theorem word_len (bad : ℤ) (xs : Word) (n w : ℕ) (len : xs.length≤n) (room : ∀a∈xs,AtomRoom a n w) :
    (LiteralPublicFlags.idealEntries bad xs).length≤n*n :=
  join_length _ _ _ _ len (fun a mem=>(atom_length bad a _).trans (room a mem).1)

theorem weighted (A : ℕ) (bad : ℤ) (r : (ℕ×ℕ)×Word) (n w : ℕ) (hb : bad.natAbs.size≤w)
    (hm : r.1.2.size≤w) (len : r.2.length≤n) (room : ∀a∈r.2,AtomRoom a n w) :
    (BitFlagIdeal.weighted A bad r).2≤BitFlagEntryPrice.wordPrice n n (n*factorCap A w+1)+
      ((n*n)*(BitFlagAtom.wordBill A w+4)+1) := by
  let p := BitFlagIdeal.word A bad r.2
  let f := fun x : Label=>(x.1,(r.1.2:ZMod 2)*x.2)
  have l : p.value.length≤n*n := (congrArg List.length p.agrees).le.trans (word_len bad r.2 n w len room)
  have q := mapped (fun x:Label=>charge (f x) (BitFlagAtom.wordBill A r.1.2.size)) p.value (n*n) (BitFlagAtom.wordBill A w) l
    (fun _ _=>bit_word_mono le_rfl hm)
  exact Nat.add_le_add (word A bad r.2 n w hb len room) q

end BitFlagIdealPrice
set_option linter.hashCommand false in
#print axioms BitFlagIdealPrice.weighted
