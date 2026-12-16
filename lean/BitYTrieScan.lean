module

public import BitYTrieBuild

@[expose] public section

/-! Recover the list in index order, scanning from high to low. No
sorting of trie leaves or search for a next occupied address is needed. -/
namespace BitYTrie
open BitXCode BitXHeap.Tree
universe u
variable {α : Type u} {R : Rel α}

theorem pred_counted (ρ : T) (n : ℕ) :
    ∃ c ≤ 15*n.size + 4, Counted predBody (.pair (num n) (.pair predBody ρ)) (num (n-1)) c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases num_cases n with rfl | ⟨k,pos,rfl⟩ | ⟨k,rfl⟩
    · change ∃ c ≤ 4, Counted predBody (.pair .nil (.pair predBody ρ)) .nil c
      exact ⟨4,le_rfl,.no (i := 2) (j := 1) (.fst .env) .literal⟩
    · obtain ⟨c,hc,ec⟩ := ih k (by omega)
      have sz : (2*k).size = k.size+1 := by
        simpa only [Nat.bit_false] using Nat.size_bit (b := false) (n := k)
          (by rw [Nat.bit_false]; exact (Nat.mul_pos (by decide : 0<2) pos).ne')
      rw [show 2*k-1=2*(k-1)+1 by omega,num_odd,num_even k pos,sz]
      refine ⟨_,?_,.yes (.fst .env) (.no (.fst (.fst .env))
        (.mk .literal (.app (.snd .env) (.snd (.fst .env)) ec)))⟩
      omega
    · have sz := Nat.size_pos.mpr (by omega : 0<2*k+1)
      rw [Nat.add_sub_cancel,num_odd]
      by_cases pos : 0 < k
      · rw [num_even k pos,num_pos pos]
        refine ⟨_,?_,.yes (.fst .env) (.yes (.fst (.fst .env))
          (.yes (.snd (.fst .env)) (.mk .literal (.snd (.fst .env)))))⟩
        omega
      · have eq : k = 0 := by omega
        subst k
        rw [Nat.mul_zero,num_zero]
        refine ⟨_,?_,.yes (.fst .env) (.yes (.fst (.fst .env))
          (.no (.snd (.fst .env)) .literal))⟩
        decide

def scanStep : T :=
  let head := T.fst (.app (.lam getBody) (.mk (index 2) .arg))
  .app (.snd .outer) (.mk .arg (.mk head (.snd (index 1))))

def scanBody : T := .branch (.fst .arg) (.snd .arg)
  (.app (.lam scanStep) (.app predCode (.fst .arg)))

def toListCode : T :=
  .lam (.app (.lam scanBody) (.mk (.fst .arg) (.literal .nil)))

theorem scan_counted {a : Array α} {x : T} (hx : RA R a x)
    (n : ℕ) (hn : n ≤ a.size) {ys : List α} {t : T} (ht : RL R ys t) (cap : T) :
    ∃ y c, Counted scanBody (.pair (.pair (num n) t) (.pair scanBody (.pair x cap))) y c ∧
      RL R (a.toList.take n ++ ys) y ∧ c ≤ n*(37*a.size.size+59)+7 := by
  induction n generalizing ys t with
  | zero =>
    rw [num_zero,List.take_zero,List.nil_append]
    exact ⟨t,_,.no (.fst (.fst .env)) (.snd (.fst .env)),ht,by simp⟩
  | succ i ih =>
    have hi : i < a.size := hn
    have hr : RL R (a[i] :: ys) (.pair (read x.right i).left t) :=
      ⟨_,_,rfl,hx.get hi,ht⟩
    obtain ⟨y,d,ed,hy,hd⟩ := ih hi.le hr
    have hlen : i < a.toList.length := hi
    rw [List.take_succ_eq_append_getElem hlen,List.append_assoc,List.singleton_append]
    let ρ := T.pair (.pair (num (i+1)) t) (.pair scanBody (.pair x cap))
    obtain ⟨c,hc,ec⟩ := pred_counted ρ (i+1)
    rw [Nat.add_sub_cancel] at ec
    have hpos : ∃ u v, num (i+1) = .pair u v := ⟨_,_,num_pos (Nat.succ_pos _)⟩
    obtain ⟨u,v,hv⟩ := hpos
    have test : Counted (.fst .arg) ρ (.pair u v) 3 := by
      rw [←hv]
      exact .fst (.fst .env)
    refine ⟨y,_,.yes test (.app .lam (.app .lam (.fst (.fst .env)) ec)
      (.app (.snd (.snd (.snd .env))) (.mk (.fst .env) (.mk
        (.fst (.app .lam (.mk (frame_counted 2 x rfl) (.fst .env)) (get_counted x i _)))
        (.snd (frame_counted 1 (.pair (num (i+1)) t) rfl)))) ed)),hy,?_⟩
    rw [add_mul,one_mul]
    have := Nat.size_le_size hn
    have := Nat.size_le_size hi.le
    omega

theorem to_list_counted {a : Array α} {x e ρ : T} {m : ℕ}
    (hx : RA R a x) (ex : Counted e ρ x m) :
    ∃ y c, Counted (.app toListCode e) ρ y c ∧ RL R a.toList y ∧
      c ≤ m + a.size * (37 * a.size.size + 59) + 16 := by
  obtain ⟨y,c,ec,hy,hc⟩ := scan_counted hx a.size le_rfl (ys := []) (t := .nil) rfl _
  rw [List.append_nil,List.take_of_length_le (by exact le_rfl)] at hy
  rw [←hx.size] at ec
  refine ⟨y,_,.app .lam ex (.app .lam (.mk (.fst (.fst .env)) .literal) ec),hy,?_⟩
  omega

theorem array_toList (R : Rel α) (ρ : T) :
    Realizes (Arrow (RA R) (fun _ => RL R)) (@Array.toList α) toListCode ρ := by
  apply Realizes.lam
  intro a x hx
  obtain ⟨y,c,ec,hy,_⟩ := scan_counted hx a.size le_rfl (ys := []) (t := .nil) rfl _
  rw [List.append_nil,List.take_of_length_le (by exact le_rfl)] at hy
  rw [←hx.size] at ec
  exact ⟨y,.app .lam (.mk (.fst .arg) .literal) ec.value,hy⟩

end BitYTrie

set_option linter.hashCommand false in
#print axioms BitYTrie.to_list_counted
