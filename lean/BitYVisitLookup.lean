module

public import BitYPrivateCaps
public import BitYPreAuto

@[expose] public section

namespace BitYVisit
open BitXCode BitYCost
open BitXCode (index)
open MainPrivateScreenScan (Counts bumpVisit)
set_option maxRecDepth 12000
set_option maxHeartbeats 2700000
variable {t ρ x y : T} {i j : Fin 5} {c : Counts} {W K : ℕ}
def fields (f : Fin 5 → ℕ) :=
  T.pair (num (f 0)) (.pair (num (f 1)) (.pair (num (f 2)) (.pair (num (f 3)) (num (f 4)))))

def select : T :=
  .branch .arg T.outer.fst
    (.branch T.arg.fst (.branch T.arg.snd.fst T.outer.snd.snd.snd.snd T.outer.snd.snd.fst)
      (.branch T.arg.snd T.outer.snd.fst T.outer.snd.snd.snd.fst))

def reader (f : Fin 5 → ℕ) := T.pair select (fields f)

def Reads (f : Fin 5 → ℕ) (t : T) (K : ℕ) :=
  ∀ i : Fin 5, Call t (num i.val) (num (f i)) K

theorem read (f : Fin 5 → ℕ) : Reads f (reader f) 40 := by
  intro i
  apply Call.body
  fin_cases i
  · have p := within_eval% select at (T.pair (num 0) (reader f)) using []
    exact p.mono (by decide)
  · have p := within_eval% select at (T.pair (num 1) (reader f)) using []
    exact p.mono (by decide)
  · have p := within_eval% select at (T.pair (num 2) (reader f)) using []
    exact p.mono (by decide)
  · have p := within_eval% select at (T.pair (num 3) (reader f)) using []
    exact p.mono (by decide)
  · have p := within_eval% select at (T.pair (num 4) (reader f)) using []
    exact p.mono (by decide)

abbrev CountR : Rel Counts := fun q =>
  more (Arrow (RF 5) (fun _ => RN) q.visits) (more (RN q.launches) (more (RN q.rows) (fun _ => True)))

def updated (c : Counts) (i : Fin 5) (t : T) := T.pair (reader (bumpVisit c i).visits) t.right

theorem repr (h : CountR c t) : CountR (bumpVisit c i) (updated c i t) := by
  refine ⟨?_,h.2⟩
  intro j _ e
  cases e
  exact ⟨_,(read (bumpVisit c i).visits j).value,rfl⟩

theorem reads_of (h : CountR c t) : ∃ K, Reads c.visits t.left K := by
  have e (i : Fin 5) : ∃ k, Call t.left (num i.val) (num (c.visits i)) k := by
    obtain ⟨_,⟨b,z,eq,p⟩,rfl⟩ := h.1 i _ rfl
    obtain ⟨n,hc⟩ := BitXHeap.Tree.counted p
    exact ⟨n,_,_,eq,exact_cost hc⟩
  choose k hk using e
  exact ⟨Finset.univ.sup k,fun i => (hk i).mono (Finset.le_sup (f:=k) (Finset.mem_univ i))⟩
end BitYVisit
#print axioms BitYVisit.read
