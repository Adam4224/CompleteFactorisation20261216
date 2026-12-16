module

public import BitTapeOrderTripleLayer
public import BitTapeOrderSeed

@[expose] public section

/-! Materialize the three candidate words for exactly one seed call.
They share a fixed bank which is cleared before any next candidate. -/
namespace BitTape.Order.Triples
open LiteralPublicOrder BitPublicLiftClock PublicSquareSeedCounter
open BitTape.Order.Stream (L word record)
open Counter (counter)
open BitPublicOrderClock (Run)

def triple {α : Type} (w y b : α) : Level→α
  | .w => w
  | .y => y
  | .b => b

def candidateStore (m : Store Wide Cell) (f : Level→L) : Store Wide Cell
  | .inr (.candidate i) => f i
  | p => m p

def resultStore (m : Store Wide Cell) (v : L) : Store Wide Cell
  | .inl .out => v
  | p => m p

def rawWord (d i : ℕ) := word (PublicSquareSeedCounter.digits d i)

theorem rawWord_length (d i : ℕ) : (rawWord d i).length≤3*d := by
  induction d generalizing i with
  | zero => simp [rawWord,PublicSquareSeedCounter.digits]
  | succ d ih =>
    change (record (i%2:ℕ) ++ rawWord d (i/2)).length≤3*(d+1)
    rw [List.length_append]
    have adj : (record (i%2:ℕ)).length≤3 := by
      have h : i%2=0 ∨ i%2=1 := by omega
      rcases h with h|h <;> rw [h] <;> decide
    have tail := ih (i/2)
    omega

def readLink (l : Level) : Link Counter.Read.Stack Wide where
  toSlot
    | .raw => some (raw l)
    | .out => some (candidate l)
    | _ => none
  fromSlot
    | .inr (.raw j) => if j=l then some .raw else none
    | .inr (.candidate j) => if j=l then some .out else none
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> simp [raw,candidate]
  backward := by
    rintro (i|i) j h
    · cases i <;> cases h
    · cases i with
      | raw k =>
        by_cases e : k=l
        · subst k; simp at h; subst j; rfl
        · simp [e] at h
      | candidate k =>
        by_cases e : k=l
        · subst k; simp at h; subst j; rfl
        · simp [e] at h
      | _ => cases h

def read (l : Level) := (readLink l).call Counter.Read.rule .scan .done Counter.Read.stopped

theorem read_exec (m : Store Wide Cell) (f : Level→L) (l : Level) {d i : ℕ}
    (hr : m (raw l)=counter d i) (hb : f l=[]) :
    (read l).Exec (candidateStore m f) (candidateStore m (Function.update f l (rawWord d i))) (Counter.Read.price d) := by
  change m (.inr (.raw l))=counter d i at hr
  apply (readLink l).invoke Counter.Read.stopped (Counter.Read.runs d i)
  · intro i; cases i <;> simp [readLink,Link.get,Counter.Read.store,raw,candidate,candidateStore,hr,hb]
  · intro i; cases i <;> simp [readLink,Link.get,Counter.Read.store,raw,candidate,candidateStore,hr,rawWord]
  · rintro (i|i) e
    · rfl
    · cases i with
      | candidate j =>
        by_cases g : j=l
        · simp [readLink,g] at e
        · simp [candidateStore,Function.update_of_ne g]
      | _ => rfl

def seedLink : Link Seed.Port Wide where
  toSlot
    | .low => some (.inl .low)
    | .target => some (.inl .target)
    | .fuel => some (.inl .fuel)
    | .w => some (candidate .w)
    | .y => some (candidate .y)
    | .b => some (candidate .b)
    | .out => some out
  fromSlot
    | .inl .low => some .low
    | .inl .target => some .target
    | .inl .fuel => some .fuel
    | .inl .out => some .out
    | .inr (.candidate .w) => some .w
    | .inr (.candidate .y) => some .y
    | .inr (.candidate .b) => some .b
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|i) j h
    · cases i <;> cases h <;> rfl
    · cases i with
      | candidate k => cases k <;> cases h <;> rfl
      | _ => cases h

def mounted (P : Block Seed.Port) := seedLink.subcall P

private theorem seed_exec {P : Block Seed.Port} {m : Store Wide Cell} {l target w y b : Word}
    {t n : ℕ} {r : Option Word} (h : P.Exec (Seed.setup l target t w y b none) (Seed.setup l target t w y b r) n)
    (lo : m (.inl .low)=word l) (tg : m (.inl .target)=word target) (count : m (.inl .fuel)=Lift.fuel t)
    (empty : m out=[]) :
    let f := triple (word w) (word y) (word b)
    (mounted P).Exec (candidateStore m f) (candidateStore (resultStore m (Seed.result r)) f) n := by
  intro f
  change m (.inl .out)=[] at empty
  apply seedLink.subrun h
  · intro i; cases i <;> simp [f,seedLink,Link.get,Seed.setup,Seed.result,candidateStore,triple,candidate,out,lo,tg,count,empty]
  · intro i; cases i <;> simp [f,seedLink,Link.get,Seed.setup,resultStore,candidateStore,triple,candidate,out,lo,tg,count]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

def clearCandidateLevel (l : Level) := Block.clear (candidate l)
def cleanup := (clearCandidateLevel .w).seq ((clearCandidateLevel .y).seq (clearCandidateLevel .b))

private theorem cleanup_exec (m : Store Wide Cell) (w y b : L) :
    cleanup.Exec (candidateStore m (triple w y b)) (candidateStore m (triple [] [] []))
      (w.length+y.length+b.length+8) := by
  have a : (clearCandidateLevel .w).Exec (candidateStore m (triple w y b)) (candidateStore m (triple [] y b)) (w.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (i|i) h
      · rfl
      · cases i with
        | candidate i => cases i <;> first | rfl | exact (h rfl).elim
        | _ => rfl)
  have c : (clearCandidateLevel .y).Exec (candidateStore m (triple [] y b)) (candidateStore m (triple [] [] b)) (y.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (i|i) h
      · rfl
      · cases i with
        | candidate i => cases i <;> first | rfl | exact (h rfl).elim
        | _ => rfl)
  have d : (clearCandidateLevel .b).Exec (candidateStore m (triple [] [] b)) (candidateStore m (triple [] [] [])) (b.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (i|i) h
      · rfl
      · cases i with
        | candidate i => cases i <;> first | rfl | exact (h rfl).elim
        | _ => rfl)
  exact (a.seq (c.seq d)).mono (by omega)

def one (P : Block Seed.Port) := (read .w).seq ((read .y).seq ((read .b).seq ((mounted P).seq cleanup)))

structure Correct (P : Block Seed.Port) (l target : Word) (t d C : ℕ)
    (test : Word→Word→Word→Run (Option Word)) : Prop where
  exec : ∀ w y b : Word, w.length=d → y.length=d → b.length=d →
    P.Exec (Seed.setup l target t w y b none) (Seed.setup l target t w y b (test w y b).1) (C*(test w y b).2)
  present : ∀ w y b : Word, w.length=d → y.length=d → b.length=d →
    ∀ r,(test w y b).1=some r → Seed.result (some r)≠[]

theorem one_exec {P : Block Seed.Port} {m : Store Wide Cell} {l target : Word}
    {t d C w y b : ℕ} {test : Word→Word→Word→Run (Option Word)}
    (h : Correct P l target t d C test)
    (lo : m (.inl .low)=word l) (tg : m (.inl .target)=word target) (count : m (.inl .fuel)=Lift.fuel t)
    (blank : ∀ j,m (candidate j)=[]) (empty : m out=[])
    (hw : m (raw .w)=counter d w) (hy : m (raw .y)=counter d y) (hb : m (raw .b)=counter d b) :
    let run := test (PublicSquareSeedCounter.digits d w) (PublicSquareSeedCounter.digits d y) (PublicSquareSeedCounter.digits d b)
    (one P).Exec m (resultStore m (Seed.result run.1)) (C*run.2+21*d+18) := by
  intro run
  let mw := rawWord d w
  let my := rawWord d y
  let mb := rawWord d b
  have f₁ : Function.update (triple [] [] []) .w mw=triple mw [] [] := by funext i; cases i <;> rfl
  have f₂ : Function.update (triple mw [] []) .y my=triple mw my [] := by funext i; cases i <;> rfl
  have f₃ : Function.update (triple mw my []) .b mb=triple mw my mb := by funext i; cases i <;> rfl
  have h₁ := read_exec m (triple [] [] []) .w hw rfl
  have h₂ := read_exec m (triple mw [] []) .y hy rfl
  have h₃ := read_exec m (triple mw my []) .b hb rfl
  rw [f₁] at h₁
  rw [f₂] at h₂
  rw [f₃] at h₃
  have live := h.exec (PublicSquareSeedCounter.digits d w) (PublicSquareSeedCounter.digits d y) (PublicSquareSeedCounter.digits d b) (PublicSquareSeedCounter.digits_length ..) (PublicSquareSeedCounter.digits_length ..) (PublicSquareSeedCounter.digits_length ..)
  have haveSeed := seed_exec live lo tg count empty
  dsimp only at haveSeed
  have done := cleanup_exec (resultStore m (Seed.result run.1)) mw my mb
  have startEq (s : Store Wide Cell) (e : ∀j,s (candidate j)=[]) :
      candidateStore s (triple [] [] [])=s := by
    funext p
    rcases p with p|p
    · rfl
    · cases p with
      | candidate j => cases j <;> exact (e _).symm
      | _ => rfl
  rw [startEq m blank] at h₁
  have emptyResult (j : Level) : resultStore m (Seed.result run.1) (candidate j)=[] := blank j
  rw [startEq _ emptyResult] at done
  have htotal := h₁.seq (h₂.seq (h₃.seq (haveSeed.seq done)))
  refine htotal.mono ?_
  have w₁ := rawWord_length d w
  have w₂ := rawWord_length d y
  have w₃ := rawWord_length d b
  simp only [Counter.Read.price,mw,my,mb,run]
  omega

end BitTape.Order.Triples
