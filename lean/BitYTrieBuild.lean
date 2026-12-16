module

public import BitYTrieCounted

@[expose] public section

/-! Single-pass construction from lists. Repeated pushes share every
subtree off the insertion path. -/
namespace BitYTrie
open BitXCode BitXHeap.Tree
universe u
variable {α : Type u} {R : Rel α}

def buildBody : T :=
  let xs := T.fst .arg
  let a := T.snd .arg
  .branch xs a (.app .self (.mk (.snd xs) (.app (.lam pushBody) (.mk a (.fst xs)))))

def fromListCode : T := .lam (.app (.lam buildBody) (.mk .arg (.literal empty)))

theorem build_counted {xs : List α} {t : T} (ht : RL R xs t) {a : Array α} {x : T}
    (hx : RA R a x) (cap : T) :
    ∃ y c, Counted buildBody (.pair (.pair t x) (.pair buildBody cap)) y c ∧
      RA R (a.toList ++ xs).toArray y ∧
      c ≤ xs.length * (56 * (a.size + xs.length).size + 64) + 7 := by
  induction xs generalizing t a x with
  | nil =>
    change t = .nil at ht
    subst t
    rw [List.append_nil,Array.toArray_toList]
    exact ⟨x,_,.no (.fst (.fst .env)) (.snd (.fst .env)),hx,by simp⟩
  | cons b bs ih =>
    obtain ⟨v,w,rfl,hv,hw⟩ := ht
    obtain ⟨c,hc,ec⟩ := push_counted x a.size v _ hx.size
    obtain ⟨y,d,ed,hy,hd⟩ := ih hw (hx.push hv)
    rw [Array.toList_push,List.append_assoc,List.singleton_append] at hy
    refine ⟨y,_,.yes (.fst (.fst .env)) (.app (.snd .env) (.mk (.snd (.fst (.fst .env)))
      (.app .lam (.mk (.snd (.fst .env)) (.fst (.fst (.fst .env)))) ec)) ed),hy,?_⟩
    rw [List.length_cons,add_mul,one_mul]
    rw [Array.size_push,show a.size+1+bs.length = a.size+(bs.length+1) by omega] at hd
    have := Nat.size_le_size (by omega : a.size ≤ a.size+(bs.length+1))
    omega

theorem from_list_counted {xs : List α} {t e ρ : T} {m : ℕ}
    (ht : RL R xs t) (et : Counted e ρ t m) :
    ∃ y c, Counted (.app fromListCode e) ρ y c ∧ RA R xs.toArray y ∧
      c ≤ m + xs.length * (56 * xs.length.size + 64) + 15 := by
  obtain ⟨y,c,ec,hy,hc⟩ := build_counted ht (ra_empty R) _
  refine ⟨y,_,.app .lam et (.app .lam (.mk (.fst .env) .literal) ec),hy,?_⟩
  simp only [Array.size_empty,Nat.zero_add] at hc
  omega

theorem list_toArray (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => RA R)) (@List.toArray α) fromListCode ρ := by
  apply Realizes.lam
  intro xs t ht
  obtain ⟨y,c,ec,hy,_⟩ := build_counted ht (ra_empty R) _
  exact ⟨y,.app .lam (.mk .arg .literal) ec.value,hy⟩

theorem array_mk (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => RA R)) (@Array.mk α) fromListCode ρ := list_toArray R ρ

end BitYTrie

set_option linter.hashCommand false in
#print axioms BitYTrie.from_list_counted
