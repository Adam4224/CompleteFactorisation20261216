module

public import BitYPacketCalls

@[expose] public section

/-! Compose the same compiler-generated control flow over an arbitrary
number of auxiliary packets. Nothing depends on which tapes succeed. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

def Reads (p ρ : T) (i : ℕ) := ∃ v, Within p ρ v i ∧ Reply v

theorem Reads.mono {p ρ : T} {i j : ℕ} (r : Reads p ρ i) (le : i ≤ j) :
    Reads p ρ j := by
  obtain ⟨_,h,v⟩ := r
  exact ⟨_,h.mono le,v⟩

def Combines (p ρ : T) (k : ℕ) : Prop :=
  ∀ t x, Tags x → ∃ y, Within p (lastFrame p x (.bits t) ρ) y k ∧ Tags y

theorem route {a b c ρ : T} {i j k : ℕ}
    (r : Reads a ρ i)
    (reader : ∀ z w, Reads c (frame b c (.pair (.tag 1) z) (.bits w) ρ) j)
    (join : ∀ z w, Combines b (frame b c (.pair (.tag 1) z) (.bits w) ρ) k) :
    Reads (shell a b c) ρ (i+j+k+1500) := by
  obtain ⟨u,h,rfl|⟨y,w,rfl,tags⟩⟩ := r
  · exact ⟨_,(empty (b:=b) (c:=c) h).mono (by omega),.inl rfl⟩
  cases y with
  | nil =>
    exact ⟨_,(haltNil (b:=b) (c:=c) h).mono (by omega),.inr ⟨_,w,rfl,.inl rfl⟩⟩
  | pair d z =>
    change d = .tag 0 ∨ d = .tag 1 ∨ d = .tag 2 at tags
    rcases tags with rfl|rfl|rfl
    · exact ⟨_,(halt (b:=b) (c:=c) h).mono (by omega),.inr ⟨_,w,rfl,.inl rfl⟩⟩
    · obtain ⟨v,q,rfl|⟨x,t,rfl,tag⟩⟩ := reader z w
      · exact ⟨_,(short h q).mono (by omega),.inl rfl⟩
      obtain ⟨y,cost,out⟩ := join z w t x tag
      exact ⟨_,full h q cost,.inr ⟨_,t,rfl,out⟩⟩
    · exact ⟨_,(found (b:=b) (c:=c) h).mono (by omega),.inr ⟨_,w,rfl,.inr (.inr rfl)⟩⟩

end
end BitYReaders
#print axioms BitYReaders.route
