module

public import BitTapeLookupTickets

@[expose] public section

/-! Collapse the separate scan charges to a uniform polynomial per
input record, retaining zero-record termination. -/
namespace BitTape.Lookup

theorem price_le (w b q n : ℕ) : price w b q n ≤ 50*(q+n+1)*(w+b+2)^2 := by
  let M := q+n+1
  let W := w+b+2
  have width : w ≤ W := by dsimp [W]; omega
  have positive : 0 < M := by dsimp [M]; omega
  have wOne : 1 ≤ W := by dsimp [W]; omega
  have qle : q ≤ M := by dsimp [M]; omega
  have s : q*(2*w+3) ≤ M*(2*W) := Nat.mul_le_mul qle (by dsimp [W]; omega)
  have t : q*(w+b+3) ≤ M*(2*W) := Nat.mul_le_mul qle (by dsimp [W]; omega)
  have a : sortRequests w q ≤ W*(3*(M*(2*W))+3)+1 := by
    unfold sortRequests
    gcongr
  have c : sortReplies w b q ≤ W*(3*(M*(2*W))+3)+1 := by
    unfold sortReplies
    gcongr
  have join : M*(10*(w+b)+30) ≤ M*(20*W) := Nat.mul_le_mul_left M (by dsimp [W]; omega)
  have Wsq : W ≤ W^2 := by nlinarith
  have mul := Nat.mul_le_mul_left M Wsq
  have grown := Wsq.trans (Nat.le_mul_of_pos_left (W^2) positive)
  have one := wOne.trans grown
  change sortRequests w q+M*(10*(w+b)+30)+sortReplies w b q+q*(2*w+3)+5 ≤ 50*M*W^2
  nlinarith

end BitTape.Lookup
#print axioms BitTape.Lookup.price_le
