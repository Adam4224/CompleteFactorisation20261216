module

public import BitYReconstructSort

@[expose] public section

/-! Internally, a rational entry retains its key's ordering code with
its value. The stable comparison reads those cached codes. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open FifthSignedSourceWord (RationalKey)
open LiteralPublicRational (Entry code sorted)
open BitPublicBackendClock (keyWidths)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def keyTree : RationalKey → T
  | .sign => .pair (.tag 0) .nil
  | .prime p => .pair (.tag 1) (num p)
  | .denominator j => .pair (.tag 2) (num j)

def entryTree (e : Entry) : T :=
  .pair (num (code e.1)) (.pair (keyTree e.1) (integer e.2))

abbrev REntry : Rel Entry := fun e t=>t=entryTree e

def entryComparator : T := .pair (.lam (.app (.app leCode (.fst (.fst .outer))) (.fst .arg))) .nil

def sortEntries (P : T) : T :=
  .app (.mk (.literal sortListBody) (.literal .nil)) (.mk P (.literal entryComparator))

def entryWidth (P : T) : T :=
  .app sizeCode (.fst P)

theorem key_widths_le (xs : List Entry) (e : Entry) (mem : e∈xs) :
    (code e.1).size≤keyWidths xs := by
  have fold (ys : List Entry) (z : ℕ) : z≤ys.foldl (fun a b=>max a (code b.1).size) z := by
    induction ys generalizing z with
    | nil => rfl
    | cons a ps ih => exact (le_max_left _ _).trans (ih _)
  have each (ys : List Entry) (z : ℕ) (h : e∈ys) :
      (code e.1).size≤ys.foldl (fun a b=>max a (code b.1).size) z := by
    induction ys generalizing z with
    | nil => cases h
    | cons a ys ih =>
      rcases List.mem_cons.mp h with rfl|hm
      · exact (le_max_right _ _).trans (fold ys _)
      · exact ih _ hm
  exact each xs 1 mem

theorem entry_repr (xs : List Entry) : RL REntry xs (listTree entryTree xs) :=
  list_repr (R:=REntry) (enc:=entryTree) (fun _=>rfl) xs

theorem entry_exact {xs : List Entry} {x : T} (h : RL REntry xs x) : x=listTree entryTree xs := by
  induction xs generalizing x with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨v,t,rfl,hv,ht⟩ := h
    rw [show v=entryTree a from hv,ih ht]
    rfl

theorem entry_comparator (W : ℕ) :
    Sort.Checks (fun a t=>REntry a t ∧ (code a.1).size≤W)
      (fun a b=>decide (code a.1≤code b.1)) entryComparator (40*W+70) := by
  intro a v ha b u hb
  rcases ha with ⟨rfl,hwa⟩
  rcases hb with ⟨rfl,hwb⟩
  let test : T := .app (.app leCode (.fst (.fst .outer))) (.fst .arg)
  let cap := push (entryTree a) (.lam test) .nil
  let env := push (entryTree b) test cap
  have ha' : Within (.fst (.fst .outer)) env (num (code a.1)) 5 := Within.outer.left.left
  have hb' : Within (.fst .arg) env (num (code b.1)) 3 := Within.arg.left
  have run := le_apply ha' hb'
  have size := (min_le_left (code a.1).size (code b.1).size).trans hwa
  exact ⟨.pair test cap,.body (Within.lam.mono (by omega)),.body (run.mono (by omega))⟩

theorem presorted_repr (W : ℕ) (xs : List Entry) (h : ∀ e∈xs,(code e.1).size≤W) :
    RL (fun a t=>REntry a t ∧ (code a.1).size≤W) xs (listTree entryTree xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact ⟨entryTree a,listTree entryTree xs,rfl,⟨rfl,h a List.mem_cons_self⟩,
      ih (fun e he=>h e (List.mem_cons_of_mem _ he))⟩

theorem strip_entries {W : ℕ} {xs : List Entry} {x : T}
    (h : RL (fun a t=>REntry a t ∧ (code a.1).size≤W) xs x) : RL REntry xs x := by
  induction xs generalizing x with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨v,t,rfl,hv,ht⟩ := h
    exact ⟨v,t,rfl,hv.1,ih ht⟩

theorem sort_entries_counted {P ρ : T} {xs : List Entry} {i B W : ℕ}
    (h : Within P ρ (listTree entryTree xs) i) (len : xs.length.size≤B) (keys : keyWidths xs≤W) :
    Within (sortEntries P) ρ (listTree entryTree (sorted xs))
      (i+Sort.sortFee B (40*W+70) xs.length.size xs.length+6) := by
  have rel := presorted_repr W xs (fun e mem=>(key_widths_le xs e mem).trans keys)
  obtain ⟨x,progress,rep⟩ := Sort.sort_visits (entry_comparator W) rel .nil xs.length.size
    (Nat.lt_size_self _).le len
  have hx := entry_exact (strip_entries rep)
  subst x
  exact (Within.app (Within.mk Within.literal Within.literal) (Within.mk h Within.literal) progress).mono (by omega)

end BitYReconstruct
