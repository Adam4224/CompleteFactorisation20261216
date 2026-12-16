module

public import BitYTrieScan

@[expose] public section

/-! Tabulation visits exactly the required indices. A separate charge
for each callback allows their sum to be bounded by aggregate work. -/
namespace BitYTrie
open BitXCode BitXHeap.Tree
universe u
variable {α : Type u} {R : Rel α} {n : ℕ} {f : Fin n → α} {fn : T} {C : ℕ → ℕ}

def Tabulated (R : Rel α) (f : Fin n → α) (fn : T) (C : ℕ → ℕ) : Prop :=
  ∀ i : Fin n, ∃ y b cap c, fn = .pair b cap ∧
    Counted b (.pair (num i.val) fn) y c ∧ R (f i) y ∧ c ≤ C i.val

theorem tabulated (h : Arrow (RF n) (fun _ => R) f fn) :
    ∃ C, Tabulated R f fn C := by
  have hc : ∀ i : Fin n, ∃ c y b cap, fn = .pair b cap ∧
      Counted b (.pair (num i.val) fn) y c ∧ R (f i) y := by
    intro i
    obtain ⟨y,⟨b,cap,e,ev⟩,hy⟩ := h i (num i.val) rfl
    obtain ⟨c,ec⟩ := counted ev
    exact ⟨c,y,b,cap,e,ec,hy⟩
  choose d hd using hc
  refine ⟨fun i => if hi : i < n then d ⟨i,hi⟩ else 0,?_⟩
  intro i
  obtain ⟨y,b,cap,e,ec,hy⟩ := hd i
  exact ⟨y,b,cap,d i,e,ec,hy,by simp only [dite_eq_left i.isLt]; exact le_rfl⟩

def generateStep : T :=
  .app (.snd .outer) (.mk .arg (.mk (.app (index 2) .arg) (.snd (index 1))))

def generateBody : T := .branch (.fst .arg) (.snd .arg)
  (.app (.lam generateStep) (.app predCode (.fst .arg)))

def generateCall : T := .app (.lam generateBody) (.mk (index 1) (.literal .nil))

def listOfFnCode : T := .lam (.lam generateCall)
def arrayOfFnCode : T := .lam (.lam (.app fromListCode generateCall))

theorem generate_counted (hf : Tabulated R f fn C)
    (m : ℕ) (hm : m ≤ n) {ys : List α} {t : T} (ht : RL R ys t) (cap : T) :
    ∃ y c, Counted generateBody (.pair (.pair (num m) t) (.pair generateBody (.pair fn cap))) y c ∧
      RL R ((List.ofFn f).take m ++ ys) y ∧
      c ≤ (∑ i ∈ Finset.range m, C i) + m*(15*n.size+40)+7 := by
  induction m generalizing ys t with
  | zero =>
    rw [num_zero,List.take_zero,List.nil_append]
    exact ⟨t,_,.no (.fst (.fst .env)) (.snd (.fst .env)),ht,by simp⟩
  | succ i ih =>
    have hi : i < n := hm
    obtain ⟨z,b,cap',q,eq,ez,hz,hq⟩ := hf ⟨i,hi⟩
    subst fn
    have hr : RL R (f ⟨i,hi⟩ :: ys) (.pair z t) := ⟨_,_,rfl,hz,ht⟩
    obtain ⟨y,d,ed,hy,hd⟩ := ih hi.le hr
    have hlen : i < (List.ofFn f).length := by simpa only [List.length_ofFn] using hi
    rw [List.take_succ_eq_append_getElem hlen,List.append_assoc,List.singleton_append,
      List.getElem_ofFn]
    let ρ := T.pair (.pair (num (i+1)) t) (.pair generateBody (.pair (.pair b cap') cap))
    obtain ⟨c,hc,ec⟩ := pred_counted ρ (i+1)
    rw [Nat.add_sub_cancel] at ec
    have hpos : ∃ u v, num (i+1) = .pair u v := ⟨_,_,num_pos (Nat.succ_pos _)⟩
    obtain ⟨u,v,hv⟩ := hpos
    have test : Counted (.fst .arg) ρ (.pair u v) 3 := by
      rw [←hv]
      exact .fst (.fst .env)
    refine ⟨y,_,.yes test (.app .lam (.app .lam (.fst (.fst .env)) ec)
      (.app (.snd (.snd (.snd .env))) (.mk (.fst .env) (.mk
        (.app (frame_counted 2 (.pair b cap') rfl) (.fst .env) ez)
        (.snd (frame_counted 1 (.pair (num (i+1)) t) rfl)))) ed)),hy,?_⟩
    rw [Finset.sum_range_succ,add_mul,one_mul]
    have := Nat.size_le_size hm
    change q ≤ C i at hq
    omega

theorem generate_call (hf : Tabulated R f fn C) (z ρ : T) :
    ∃ y c, Counted generateCall (.pair fn (.pair z (.pair (num n) ρ))) y c ∧
      RL R (List.ofFn f) y ∧ c ≤ (∑ i ∈ Finset.range n, C i) + n*(15*n.size+40)+15 := by
  obtain ⟨y,c,ec,hy,hc⟩ := generate_counted hf n le_rfl (ys := []) (t := .nil) rfl _
  rw [List.append_nil,List.take_of_length_le (by rw [List.length_ofFn])] at hy
  refine ⟨y,_,.app .lam (.mk (frame_counted 1 (num n) rfl) .literal) ec,hy,?_⟩
  omega

theorem list_ofFn (R : Rel α) (ρ : T) :
    Realizes (Arrow RN (fun n => Arrow (Arrow (RF n) (fun _ => R)) (fun _ => RL R)))
      (fun (n : ℕ) (f : Fin n → α) => List.ofFn f) listOfFnCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro f fn hf
  obtain ⟨C,b⟩ := tabulated hf
  obtain ⟨y,c,ec,hy,_⟩ := generate_call b _ _
  exact ⟨y,ec.value,hy⟩

theorem array_ofFn_counted (hf : Tabulated R f fn C) {a b ρ : T} {p q : ℕ}
    (ha : Counted a ρ (num n) p) (hb : Counted b ρ fn q) :
    ∃ y c, Counted (.app (.app arrayOfFnCode a) b) ρ y c ∧ RA R (Array.ofFn f) y ∧
      c ≤ p + q + (∑ i ∈ Finset.range n, C i) + n*(71*n.size+104)+34 := by
  obtain ⟨y,c,ec,hy,hc⟩ := generate_call hf _ _
  obtain ⟨z,d,ed,hz,hd⟩ := from_list_counted hy ec
  rw [←Array.toList_ofFn,Array.toArray_toList] at hz
  rw [List.length_ofFn] at hd
  refine ⟨z,_,.app (.app .lam ha .lam) hb ed,hz,?_⟩
  rw [show n*(71*n.size+104) = n*(15*n.size+40)+n*(56*n.size+64) by ring]
  omega

theorem array_ofFn (R : Rel α) (ρ : T) :
    Realizes (Arrow RN (fun n => Arrow (Arrow (RF n) (fun _ => R)) (fun _ => RA R)))
      (fun (n : ℕ) (f : Fin n → α) => Array.ofFn f) arrayOfFnCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro f fn hf
  obtain ⟨C,b⟩ := tabulated hf
  obtain ⟨y,c,ec,hy,_⟩ := generate_call b _ _
  obtain ⟨z,d,ed,hz,_⟩ := from_list_counted hy ec
  rw [←Array.toList_ofFn,Array.toArray_toList] at hz
  exact ⟨z,ed.value,hz⟩

end BitYTrie
