module

public import BitTapeStatusRetry

@[expose] public section

/-! Binary retry of compiled random blocks. The status tape is public.
No store, word width, deadline or random starting position occurs in
the finite control or its transition table. -/
noncomputable section
namespace BitTape.Status.Program
open MeasureTheory BitZFair
open scoped ENNReal
variable {I : Type} (B : Draw.Block I) (i : I)
abbrev Board := I ⊕ B.Aux
abbrev Core := Control (Board B) Cell B.PC
abbrev PC := BinaryWatch.PC (Board B) (Core B ⊕ Bool)
abbrev Stack := BinaryWatch.Stack (Board B)
abbrev body : Machine (Board B) Cell (Core B) := Draw.compile B.rule B.done
def machine := Status.machine (body B) (.inl i) (.inl B.start)
def entry : PC B := .inl (Watch.run (.inl (.inl B.start)))
def exit : PC B := .inl (Watch.done (.inr true))

def bank (m : Store I Cell) (n : ℕ) : Store (Stack B) Cell :=
  BinaryWatch.initial (Block.fill B.Aux m) (n+1)
def launch (m : Store I Cell) (n p : ℕ) : State (Stack B) Cell (PC B) :=
  ⟨entry B,mount (bank B m n),p⟩
def result (s : Store I Cell) (n p : ℕ) : State (Stack B) Cell (PC B) :=
  ⟨exit B,mount (bank B s n),p⟩
def source (m : Store I Cell) := enter B.start (Block.fill B.Aux m) 0
def target (s : Store I Cell) (xs : List Bool) := enter B.done (Block.fill B.Aux s) xs.length
def accepts (m : Store I Cell) (n : ℕ) := win (body B) (.inl i) (source B m) n
def publicPort (j : I) : Stack B := port (.inl j)

theorem finite [Fintype I] : Finite (Stack B) ∧ Finite (PC B) := by
  classical
  let _ : Finite (Core B) := B.finite.2
  let _ : Fintype (Core B) := Fintype.ofFinite _
  have f := BinaryWatch.finite (I:=Board B) (Q:=Core B ⊕ Bool)
  exact ⟨f.1,f.2.1⟩

theorem public_bank (m : Store I Cell) (n : ℕ) (j : I) :
    bank B m n (publicPort B j) = m j := rfl

theorem launch_eq (m : Store I Cell) (n p : ℕ) :
    launch B m n p = initial (source B m) n p := by
  unfold launch bank
  rw [BinaryWatch.initial_mount]
  rfl

theorem result_eq (s : Store I Cell) (xs : List Bool) (n p : ℕ) :
    result B s n (p+xs.length) = output (target B s xs) n p := by
  unfold result bank
  rw [BinaryWatch.initial_mount]
  rfl

variable {m s : Store I Cell} {xs : List Bool} {a n : ℕ} {w : Stream}

theorem paid (h : B.Exec m s xs a) (c : Draw.Covers w 0 xs) :
    (body B).Halts w (source B m) (target B s xs) (2*a) := by
  have v := h.paid 0 w c
  rw [Nat.zero_add] at v
  exact v

theorem accepts_iff (h : B.Exec m s xs a) (c : Draw.Covers w 0 xs) (le : 2*a≤n) :
    w ∈ accepts B i m n ↔ (s i).head?=some (.bit true) := by
  rw [accepts,win_of_halts _ _ (paid B h c) le]
  change (load (s i)).head=some (.bit true) ↔ _
  rw [load_head]

theorem chance {E : Set Stream}
    (h : ∀ w∈E, ∃ s xs a, B.Exec m s xs a ∧ Draw.Covers w 0 xs ∧
        2*a≤n ∧ (s i).head?=some (.bit true)) :
    law.real E ≤ law.real (accepts B i m n) := by
  refine measureReal_mono ?_
  intro w hw
  obtain ⟨s,xs,a,e,c,le,yes⟩ := h w hw
  exact (accepts_iff B i e c le).mpr yes

theorem identify {y : State (Board B) Cell (Core B)}
    (hit : (body B).Halts w (source B m) y n)
    (yes : (y.tapes (.inl i)).head=some (.bit true))
    (h : B.Exec m s xs a) (c : Draw.Covers w 0 xs) :
    (s i).head?=some (.bit true) ∧ y=target B s xs := by
  obtain ⟨stop,t,_,eq,_⟩ := hit
  change (body B).after (source B m) t w=y at eq
  have e := (paid B h c).final (u:=t) (by rw [eq];exact stop)
  rw [eq] at e
  rw [e] at yes
  change (load (s i)).head=some (.bit true) at yes
  rw [load_head] at yes
  exact ⟨yes,e⟩

variable (m : Store I Cell) (n : ℕ) {q : ℝ} (pos : 0<q) (ok : q≤law.real (accepts B i m n))
include pos ok

theorem summary (p : ℕ) :
    let R := machine B i
    let init := launch B m n p
    law (R.terminates init)=1 ∧ R.expected init ≠ ∞ ∧
      (R.expected init).toReal ≤
        (26*((body B).meanCap (source B m) n).toReal+8*(n+1).size+29)/q := by
  rw [launch_eq]
  exact Status.summary (body B) (.inl i) (source B m) n rfl pos ok p

theorem success_ae
    (total : ∀ w, ∃ s xs a, B.Exec m s xs a ∧ Draw.Covers w 0 xs) (p : ℕ) :
    ∀ᵐ w ∂law, ∃ b≥p, ∃ s xs a, B.Exec m s xs a ∧ Draw.Covers (Fair.drop b w) 0 xs ∧
      (s i).head?=some (.bit true) ∧
      ∃ d, (machine B i).Halts w (launch B m n p) (result B s n (b+xs.length)) d := by
  filter_upwards [Status.success_ae (body B) (.inl i) (source B m) n rfl pos ok p] with w h
  obtain ⟨b,bp,y,hit,yes,d,r⟩ := h
  obtain ⟨s,xs,a,e,c⟩ := total (Fair.drop b w)
  obtain ⟨ok',eq⟩ := identify B i hit yes e c
  refine ⟨b,bp,s,xs,a,e,c,ok',d,?_⟩
  rw [launch_eq,result_eq,←eq]
  exact r

theorem fresh (p : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    law ((machine B i).returnsTail (launch B m n p) (fun _ => Set.univ) S)=law S := by
  rw [launch_eq]
  exact Status.fresh (body B) (.inl i) (source B m) n rfl pos ok p hs

end BitTape.Status.Program
#print axioms BitTape.Status.Program.success_ae
#print axioms BitTape.Status.Program.summary
