module

public import BitTapeOrderEuclid

@[expose] public section

/-! A proper positive divisor divides exactly when the canonical
truncating remainder has empty magnitude. -/
namespace BitTape.Order.Divisible
open BitTape.Order.Add (Port term term_length bank)
open Euclid (Wide Work store fill)
open BitTape.Mod.Mount (hide hide_exec)

def strip := Control.one (I:=Wide) (fun _ i => if i=(Sum.inr Work.r) then .pop else .stay)
def test := Control.one (I:=Wide) (fun v i =>
  if i=(Sum.inl Port.out) then .push (.bit (v (.inr .r)).isNone) else .stay)

def inner := Euclid.trunc.seq (strip.seq (test.seq Euclid.cleanup))
def block : Block Port := hide inner

def price (a b : ℕ) := Trunc.price a b+a+b+20

private theorem zero_digit (a : ℤ) :
    (Rect.nat a.natAbs).head?.isNone=decide (a=0) := by
  by_cases z : a=0
  · subst a; rfl
  · cases e : Rect.nat a.natAbs with
    | nil =>
      have h := congrArg List.length e
      simp [Rect.nat] at h
      have s := Nat.size_pos.mpr (Int.natAbs_pos.mpr z)
      omega
    | cons c cs => simp [z]

theorem exec {q a : ℤ} (pos : 0<q) :
    block.Exec (bank (term a) (term q) [])
      (bank (term a) (term q) [.bit (decide (q∣a))]) (price a.natAbs.size q.natAbs.size) := by
  let x := term a
  let y := term q
  let u := Trunc.quotient a q
  let v := Trunc.remainder a q
  let a₁ := term u
  let b₁ := Rect.nat v.natAbs
  let b₂ := term v
  let status : List Cell := [.bit (decide (q∣a))]
  have start := Euclid.trunc_exec (a:=a) pos
  have cut : strip.Exec (store x y [] a₁ b₂ [] []) (store x y [] a₁ b₁ [] []) 1 := by
    apply Control.exec
    rintro (i|i) <;> cases i <;> rfl
  have out : test.Exec (store x y [] a₁ b₁ [] []) (store x y status a₁ b₁ [] []) 1 := by
    apply Control.exec
    rintro (i|i)
    · cases i with
      | out =>
        change [.bit b₁.head?.isNone]=status
        have exact : decide (v=0)=decide (q∣a) := by
          by_cases h : q∣a
          · simp [h,(Trunc.divides pos).mp h,v]
          · have z := mt (Trunc.divides (a:=a) pos).mpr h
            simp [z,h,v]
        rw [zero_digit,exact]
      | _ => rfl
    · cases i <;> rfl
  have clear := Euclid.cleanup_exec x y status a₁ b₁ []
  apply hide_exec (P:=inner)
  rw [←fill,←fill]
  refine (start.seq (cut.seq (out.seq clear))).mono ?_
  have uLen := Trunc.quotient_width a q
  have vLen := Trunc.remainder_width (a:=a) pos
  simp only [price,a₁,b₁,u,v,term_length,Rect.nat,Rect.bits_length,BitXHeap.encode_length,List.length_nil]
  omega

theorem paid (A : ℕ) {q a : ℤ} (pos : 0<q) :
    block.Exec (bank (term a) (term q) []) (bank (term a) (term q) [.bit (decide (q∣a))])
      (4*BitPublicLiftClock.divideTicks A a q) := by
  refine (exec pos).mono ?_
  exact (show price a.natAbs.size q.natAbs.size≤Euclid.price a.natAbs.size q.natAbs.size by
    unfold price Euclid.price; omega).trans (Euclid.clock_bound A a q)

end BitTape.Order.Divisible
#print axioms BitTape.Order.Divisible.paid
