module

public import BitTapeOrderAddEnds

@[expose] public section

/-! Signed coefficient addition at linear tape cost. The bound includes
the paired scan, both input rewinds, normalization and all clearing. -/
namespace BitTape.Order.Add
open BitXHeap (encode value)

def price (a b : ℕ) : ℕ := 4*(a+b)+9

private theorem ready {m : Buffers} {c : Choice} {v : List Cell} (h : m c=v) :
    replace m c v=m := by
  funext i
  by_cases e : i=c
  · subst i
    simp [replace,h]
  · simp [replace,e]

private theorem reverse_bits (s : List Bool) : bits s.reverse=(bits s).reverse := by simp [bits]

private theorem present (n : ℕ) : (Rect.nat n).head?.isSome = decide (n≠0) := by
  by_cases h : n=0
  · subst n
    rfl
  · cases e : Rect.nat n with
    | nil =>
      have p := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
      have len := congrArg List.length e
      simp [Rect.nat] at len
      omega
    | cons c cs => simp [h]

theorem runs (a b : ℤ) :
    Runs rule .start (setup (term a) (term b) []) .done (setup (term a) (term b) (term (a+b)))
      (price a.natAbs.size b.natAbs.size) := by
  let xs := encode a.natAbs.size a.natAbs
  let ys := encode b.natAbs.size b.natAbs
  let w := max xs.length ys.length
  let sa := Rect.Signed.sign a
  let sb := Rect.Signed.sign b
  let rawSum := raw w xs ys initial
  let u := mode sa sb rawSum.last
  let v := pick rawSum u.select
  let m := after rawSum blank
  let digits := (bits (Rect.stripHigh v.reverse)).reverse
  have h₀ : Runs rule .start (setup (term a) (term b) []) (.scan sa sb initial)
      (setup (bits xs) (bits ys) []) 1 := by
    exact Runs.one rfl (fun i => by rcases i with i|i <;> cases i <;> rfl)
  have h₁ := scan_run sa sb initial w xs ys [] [] blank rfl
  simp only [List.append_nil] at h₁
  have h₂ := restore_x u [] [] (bits xs).reverse (bits ys).reverse m
  have h₃ := restore_y u (bits xs) [] (bits ys).reverse m
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,bits_len] at h₂ h₃
  have h₄ := emit_run u true v.reverse (bits xs) (bits ys) [] m
  simp only [List.length_reverse,List.append_nil,ite_true] at h₄
  have mv : m u.select=bits v.reverse := by
    simp [m,after,v,blank,reverse_bits]
  rw [ready mv] at h₄
  have ws := raw_width w xs ys initial
  change rawSum.add.length=w ∧ rawSum.xy.length=w ∧ rawSum.yx.length=w at ws
  have pick_length (c : Choice) : (pick rawSum c).length ≤ w+1 := by
    cases c <;> simp [pick,ws.1,ws.2.1,ws.2.2]
  have wm : ∀ c,(replace m u.select [] c).length ≤ w+1 := by
    intro c
    by_cases e : c=u.select
    · subst c; simp [replace]
    · simpa [replace,e,m,after,blank] using pick_length c
  have h₅ := clear_run u (bits xs) (bits ys) digits (replace m u.select []) (w+1) wm
  have h₆ := publish_run u (bits xs) (bits ys) digits
  have eqx : value xs=a.natAbs := BitXHeap.value_encode (Nat.lt_size_self _)
  have eqy : value ys=b.natAbs := BitXHeap.value_encode (Nat.lt_size_self _)
  have chosen := selected_value xs ys (Nat.le_max_left _ _) (Nat.le_max_right _ _) sa sb
  have eq : ofMag u.resultNeg (value v)=a+b := by
    change ofMag u.resultNeg (value v)=ofMag sa (value xs)+ofMag sb (value ys) at chosen
    rw [eqx,eqy,mag_signed,mag_signed] at chosen
    exact chosen
  have abs : value v=(a+b).natAbs := by rw [←eq,abs_mag]
  have output : digits=Rect.nat (a+b).natAbs := by
    have enc : digits=bits (Rect.trim v) := by simp [digits,Rect.trim,bits]
    rw [enc,Rect.trim_eq,abs]
    rfl
  have sign : (if digits.head?.isSome then u.resultNeg else false)=Rect.Signed.sign (a+b) := by
    have eqSign := sign_mag u.resultNeg (value v)
    rw [eq,abs] at eqSign
    rw [output,present,eqSign]
    by_cases h : (a+b).natAbs=0 <;> simp [h]
  rw [sign] at h₆
  have total := (((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅).trans h₆
  rw [output] at total
  refine total.mono ?_
  have xLen : xs.length=a.natAbs.size := BitXHeap.encode_length _ _
  have yLen : ys.length=b.natAbs.size := BitXHeap.encode_length _ _
  have fit : w≤xs.length+ys.length := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have len : v.length≤w+1 := pick_length _
  unfold price
  omega

def block : Block Port where
  Aux := Work
  PC := PC
  rule := rule
  start := .start
  done := .done
  stopped := stopped

theorem exec (a b : ℤ) :
    block.Exec (bank (term a) (term b) []) (bank (term a) (term b) (term (a+b)))
      (price a.natAbs.size b.natAbs.size) := by
  change Runs rule .start (Block.fill Work (bank (term a) (term b) [])) .done
    (Block.fill Work (bank (term a) (term b) (term (a+b)))) _
  rw [←fill,←fill]
  exact runs a b

theorem price_le (clock : ℕ) (a b : ℤ) :
    2*price a.natAbs.size b.natAbs.size≤BitPublicOrderClock.addTicks clock a b := by
  unfold price BitPublicOrderClock.addTicks BitPublicOrderClock.width
  ring_nf
  omega

theorem paid (clock : ℕ) (a b : ℤ) :
    block.Paid (bank (term a) (term b) []) (bank (term a) (term b) (term (a+b)))
      (BitPublicOrderClock.addTicks clock a b) := by
  intro p stream
  exact (((exec a b).toMachine block.stopped p stream).mono (price_le clock a b)).halts (by simp [compile,enter])

end BitTape.Order.Add
#print axioms BitTape.Order.Add.paid
