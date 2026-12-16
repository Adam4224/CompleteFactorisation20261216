module

public import BitTapeObserveEval
public import FairStoppedSuffix
public import BitYVisits

@[expose] public section

/-! A finite reader with a bounded tree evaluation never needs a
random prefix longer than ten times its visit budget plus one. -/
namespace BitTape.Observe
open BitXCode (T)
open BitYCost (Within Call)
open FairStoppedSuffix (Reader)
variable {A : Type} {p h : T} {a : A} {r : Reader A} {w t : List Bool} {c : ℕ}
set_option maxHeartbeats 1500000

theorem trace (e : r.read w=some (a,t)) :
    ∃ u : List Bool,w=u++t ∧ r.read u=some (a,[]) ∧
      ∀ v : List Bool,v <+: u → v.length < u.length → r.read v=none := by
  induction r generalizing w with
  | done b =>
    simp only [Reader.read,Option.some.injEq,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    exact ⟨[],rfl,rfl,by simp⟩
  | draw l r il ir =>
    cases w with
    | nil => cases e
    | cons b w =>
      cases b
      · obtain ⟨u,rfl,g,f⟩ := il e
        refine ⟨false::u,rfl,g,?_⟩
        rintro (_|⟨b,v⟩) ⟨s,h⟩ len
        · rfl
        · simp at h
          obtain ⟨rfl,t⟩ := h
          exact f v ⟨s,t⟩ (by simpa using len)
      · obtain ⟨u,rfl,g,f⟩ := ir e
        refine ⟨true::u,rfl,g,?_⟩
        rintro (_|⟨b,v⟩) ⟨s,h⟩ len
        · rfl
        · simp at h
          obtain ⟨rfl,t⟩ := h
          exact f v ⟨s,t⟩ (by simpa using len)

def Parses (r : Reader A) (p h : T) (c : ℕ) :=
  ∀ w : List Bool, ∃ y, Within p (.pair (.pair h (.bits w)) (.pair p .nil)) y c ∧
    (y=.nil ↔ r.read w=none)

theorem limit (prog : Parses r p h c) (ret : r.read w=some (a,[])) : w.length≤10*c+1 := by
  obtain ⟨u,e,_,no⟩ := trace ret
  rw [List.append_nil] at e
  subst u
  by_contra! bad
  let v := w.take (10*c+1)
  have nil := no v (List.take_prefix _ _) (by simp [v];omega)
  obtain ⟨x,f,e⟩ := prog w
  obtain ⟨y,g,j⟩ := prog v
  obtain ⟨i,le,ev⟩ := g
  have h' : Near (10*i+1) (.bits v) (.bits w) :=
    (words (w:=v) (t:=w) (d:=10*c+1) (by simp [v])).le (by omega)
  obtain ⟨z,b,hz⟩ := observe (r:=1) ev (.same p _) (((Near.same h _).mk h').mk (.same _ _))
  have s := j.mpr nil
  subst y
  have eq := hz.empty (by omega)
  subst z
  have hh := BitYVisits.unique (BitYVisits.reached f.value) (BitYVisits.reached b.value)
  have := e.mp hh.1
  rw [ret] at this
  contradiction

end BitTape.Observe
#print axioms BitTape.Observe.limit
