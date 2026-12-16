module

public import BitYGuardPay
public import BitYLastRate

@[expose] public section

/-! The guard has zero logarithmic coefficient on all returned reduced
classes. A guard hit makes the entire remaining slot obligation vacuous. -/
namespace BitYLast.Private
open BitXCode BitYCost BitYResume BitYBackend Filter
noncomputable section
variable {k N B : ℕ} (q : Request k N)

def Entry (B : ℕ) :=
  ∃ x y t w i j l, Within draw (loaded q) x i ∧ Within caps (configured q x) y j ∧
    Call x (.bits q.bits) (.pair t w) l ∧
    ((t=.nil ∧ i+j+l≤B) ∨ ∃ a u m, t=.pair u .nil ∧ Represents a u ∧
      Slots q x y u w a m ∧ i+j+l+m≤B)

theorem price_of_entry (h : Entry q B) : Price q (B + BitYGuarded.allCost N + 1100) := by
  obtain ⟨x,y,t,w,i,j,l,d,c,call,rest⟩ := h
  rcases rest with ⟨rfl,b⟩|⟨a,u,m,rfl,rep,run,b⟩
  · have start : First q x y l := ⟨_,_,_,call,Or.inl ⟨rfl,le_rfl⟩⟩
    obtain ⟨z,hz⟩ := first_paid q start
    exact ⟨x,y,z,i,j,_,d,c,hz,by omega⟩
  · have start := started q call (pay_guard q rep run)
    obtain ⟨z,hz⟩ := first_paid q start
    exact ⟨x,y,z,i,j,_,d,c,hz,by omega⟩

theorem prices (h : Prices k Entry) : Prices k Price := by
  obtain ⟨a,f,lt,rate,each⟩ := h
  have r := rate.add (BitYGuarded.cost_rate.widen rate.sign)
  refine ⟨a,_,lt,r.add ((Rate.c 1100).widen rate.sign),?_⟩
  filter_upwards [each] with n h
  exact fun u => price_of_entry u (h u)

end
end BitYLast.Private
#print axioms BitYLast.Private.prices
