module

public import BitYMetadataSigned

@[expose] public section

/-! Finite integer vectors. Each element of a tabulation is computed
once. Lookup walks only the reached prefix. -/
namespace BitYMetadata
open BitXCode BitYCost BitYFeasible
variable {S U : Type} {w d f : S → ℕ} {e : S → T} {e' : U → T} {xs ys : S → List ℤ}

def vector : List ℤ → T
  | [] => .nil
  | a :: t => .pair (integer a) (vector t)

theorem vector_rel (x : List ℤ) : RL RI x (vector x) := by
  induction x with
  | nil => rfl
  | cons a t ih => exact ⟨_,_,rfl,rfl,ih⟩

theorem vector_eq {x : List ℤ} {t : T} (h : RL RI x t) : t = vector x := by
  induction x generalizing t with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨v,y,rfl,rfl,hy⟩ := h
    rw [vector,ih hy]

def fits (xs : List ℤ) (W : ℕ) := ∀ a ∈ xs, a.natAbs.size ≤ W

structure Vec (e : S → T) (w : S → ℕ) (xs : S → List ℤ) : Prop where
  length : Small w (fun s => (xs s).length)
  width : ∃ B, Small w B ∧ ∀ s, fits (xs s) (B s)
  fast : Fast e w (fun s => vector (xs s))

theorem Vec.bind (v : Vec e w xs) (r : U → S)
    (q : Fast e' (fun u => w (r u)) (fun u => e (r u))) :
    Vec e' (fun u => w (r u)) (fun u => xs (r u)) := by
  obtain ⟨B,sb,hb⟩ := v.width
  exact ⟨v.length.pull r,⟨_,sb.pull r,fun u => hb (r u)⟩,Fast.bind r q v.fast⟩

theorem Vec.eq (h : Vec e w xs) (eq : ∀ s, xs s = ys s) : Vec e w ys := funext eq ▸ h

def nthBody : T :=
  let t := T.fst .arg
  let i := T.snd .arg
  .branch t (.literal (integer 0))
    (.branch i (.fst t) (.app .self (.mk (.snd t) (.app predCode i))))

theorem nth_counted (xs : List ℤ) (i : ℕ) (cap : T) :
    Within nthBody (.pair (.pair (vector xs) (num i)) (.pair nthBody cap))
      (integer (xs.getD i 0)) (xs.length*(15*i.size+25)+12) := by
  induction xs generalizing i with
  | nil =>
    rw [List.getD_nil]
    exact (Within.no Within.arg.left .literal).mono (by omega)
  | cons a t ih =>
    rw [vector,List.length_cons,Nat.succ_mul]
    cases i with
    | zero =>
      rw [num_zero,List.getD_cons_zero]
      exact (Within.yes Within.arg.left
        (.no Within.arg.right Within.arg.left.left)).mono (by omega)
    | succ i =>
      let ρ := T.pair (.pair (.pair (integer a) (vector t)) (num (i+1))) (.pair nthBody cap)
      have idx : BitXHeap.Tree.Counted (.snd .arg) ρ (num (i+1)) 3 := .snd (.fst .env)
      obtain ⟨c,hc,ec⟩ := BitYArithmetic.pred_counted idx
      rw [Nat.add_sub_cancel] at ec
      rw [List.getD_cons_succ]
      have m : t.length*(15*i.size+25) ≤ t.length*(15*(i+1).size+25) := by
        have := Nat.size_le_size (show i ≤ i+1 by omega)
        gcongr
      refine (Within.yes Within.arg.left ((exact_cost idx).positive (Nat.succ_pos i)
        (Within.app .self (Within.arg.left.right.mk (exact_cost ec)) (ih i)))).mono ?_
      omega

theorem fits_get {l : List ℤ} {W : ℕ} (h : fits l W) (i : ℕ) :
    (l.getD i 0).natAbs.size ≤ W := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem Vec.get (h : Vec e w xs) (idx : Num e w f) :
    Signed e w (fun s => (xs s).getD (f s) 0) := by
  obtain ⟨B,sb,hb⟩ := h.width
  refine ⟨sb.mono (fun s => fits_get (hb s) _),?_⟩
  obtain ⟨p,_,hp,ep⟩ := h.fast
  obtain ⟨q,_,hq,eq⟩ := idx.fast
  have fee := (h.length.mul (((Small.const 15).mul idx.width).add (.const 25))).add (.const 12)
  refine ⟨.app (.lam nthBody) (.mk p q),_,(hp.add hq |>.add fee).add (.const 3),?_⟩
  intro s c
  exact (Within.app .lam ((ep s c).mk (eq s c)) (nth_counted _ _ _)).mono (by omega)

theorem Vec.sum (h : Vec e w xs) : Signed e w (fun s => (xs s).sum) := by
  obtain ⟨B,sb,hb⟩ := h.width
  refine ⟨(sb.add h.length).mono (fun s =>
    (BitYBird.sum_counted (vector_rel _) le_rfl (hb s) .nil).2),?_⟩
  obtain ⟨p,_,hp,ep⟩ := h.fast
  have fee := (h.length.mul (((Small.const 121).mul (sb.add (sb.add h.length))).add
    (.const 137))).add (.const 4)
  refine ⟨.app (.lam BitYBird.sumBody) p,_,(hp.add fee).add (.const 2),?_⟩
  intro s c
  refine (Within.app .lam (ep s c) (BitYBird.sum_counted (vector_rel _) le_rfl (hb s) _).1).mono ?_
  unfold BitYBird.sumStep
  omega

def elemInput (e : S → T) (d : S → ℕ) (u : Index d) := T.pair (e u.1) (num u.2.val)

theorem elemBase (e : S → T) (d w : S → ℕ) :
    Fast (elemInput e d) (fun u => w u.1) (fun u => e u.1) :=
  Fast.left (y:=fun u => num u.2.val) Fast.input

theorem elemI (e : S → T) (h : Small w d) :
    Num (elemInput e d) (fun u => w u.1) (fun u => u.2.val) :=
  Num.of_small ((h.pull (fun u : Index d => u.1)).mono fun u => u.2.isLt.le)
    (Fast.right (x:=fun u => e u.1) Fast.input)

theorem Vec.ofFn {F : ∀ s, Fin (d s) → ℤ} (len : Num e w d) (dim : Small w d)
    (entries : Signed (elemInput e d) (fun u => w u.1) (fun u => F u.1 u.2)) :
    Vec e w (fun s => List.ofFn (F s)) := by
  obtain ⟨a,ha⟩ := entries.width
  refine ⟨dim.mono (by simp),⟨_,((Small.scale (w:=w)).add (.const 2)).pow a,?_⟩,?_⟩
  · intro s v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ha ⟨s,i⟩
  obtain ⟨p,_,⟨m,hp⟩,ep⟩ := entries.fast
  obtain ⟨q,_,hq,eq⟩ := len.fast
  have k := (((Small.scale (w:=w)).add (.const 2)).pow m).add (.const 9)
  have fee := ((dim.mul k).add (dim.mul (((Small.const 15).mul dim.bits).add (.const 40)))).add (.const 15)
  let body := T.app (.lam p) (.mk (.fst .outer) .arg)
  refine ⟨.app (.app BitYTrie.listOfFnCode q) (.lam body),_,(hq.add fee).add (.const 5),?_⟩
  intro s c
  let env := T.pair (e s) c
  have cb : BitYTrie.Tabulated RI (F s) (.pair body env) (fun _ => (w s+2)^m+9) := by
    intro i
    let ctx := T.pair (num i.val) (.pair body env)
    have u : Within body ctx (integer (F s i)) ((w s+2)^m+9) := by
      have z := hp ⟨s,i⟩
      exact (Within.app .lam (Within.outer.left.mk Within.arg) (ep ⟨s,i⟩ (.pair p ctx))).mono
        (by dsimp only at *; omega)
    obtain ⟨j,hj,ej⟩ := u
    exact ⟨_,body,env,j,rfl,ej,rfl,hj⟩
  obtain ⟨y,j,ej,hy,hj⟩ := BitYTrie.generate_call cb BitYTrie.generateCall
    (.pair (.lam BitYTrie.generateCall) env)
  rw [vector_eq hy] at ej
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at hj
  exact (Within.app (Within.app .lam (eq s c) .lam) .lam (exact_cost ej)).mono (by omega)

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.Vec.ofFn
