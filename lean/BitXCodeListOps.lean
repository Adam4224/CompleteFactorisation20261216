module

public import BitXCodeFinsetImage
public import BitXCodeListGet
public import BitXCodeListSort

@[expose] public section

/-!
List primitives with proof arguments, dependent comparisons or multiple
list cursors. Each loop consumes one input cell per active list and calls
the supplied closure only on a reached pair or element.
-/
namespace BitXCode
set_option autoImplicit false
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

def pmapBody : T :=
  let xs := T.fst .arg
  let fn := T.snd .arg
  .branch xs (.literal .nil) (.mk
    (.app (.app fn (.fst xs)) (.literal .nil))
    (.app .self (.mk (.snd xs) fn)))

def pmapCode : T :=
  .lam (.lam (.lam (.app (.lam pmapBody) (.mk (index 1) (index 2)))))

theorem pmap_eval {R : Rel α} {S : Rel β} {p : α → Prop} {f : (a : α) → p a → β}
    {fn : T} (hf : Arrow R (fun a => Arrow (Erased (p a)) (fun _ => S)) f fn)
    {xs : List α} {x : T} (hx : RL R xs x) (h : ∀ a ∈ xs, p a) (cap : T) :
    ∃ y, Eval pmapBody (.pair (.pair x fn) (.pair pmapBody cap)) y ∧
      RL S (List.pmap f xs h) y := by
  induction xs generalizing x with
  | nil =>
    change x = .nil at hx
    subst x
    exact ⟨_,.no (Eval.left .arg) .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    obtain ⟨v,ev,hv⟩ := hf a u hu
    obtain ⟨y,ey,hy⟩ := hv (h a List.mem_cons_self) .nil rfl
    obtain ⟨z,ez,hz⟩ := ih ht (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.pmap_cons]
    exact ⟨_,.yes (Eval.left .arg) (.mk
      (ey.run (ev.run (Eval.right .arg) (Eval.left (Eval.left .arg))) .literal)
      (.app .self (.mk (Eval.right (Eval.left .arg)) (Eval.right .arg)) ez)),
      y,z,rfl,hy,hz⟩

theorem list_pmap (R : Rel α) (S : Rel β) (p : α → Prop) (ρ : T) :
    Realizes (Arrow (Arrow R (fun a => Arrow (Erased (p a)) (fun _ => S))) (fun _ =>
      Arrow (RL R) (fun xs => Arrow (Erased (∀ a ∈ xs, p a)) (fun _ => RL S))))
      (@List.pmap α β p) pmapCode ρ := by
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  intro h _ _
  obtain ⟨y,ey,hy⟩ := pmap_eval hf hx h _
  exact ⟨y,.app .lam (.mk (lookup_frame 1 x rfl) (lookup_frame 2 fn rfl)) ey,hy⟩

def zipBody : T :=
  let xs := T.fst .arg
  let ys := T.fst (.snd .arg)
  let fn := T.snd (.snd .arg)
  let val := T.app (.app fn (.fst xs)) (.fst ys)
  let next := T.app .self (.mk (.snd xs) (.mk (.snd ys) fn))
  .branch xs (.literal .nil) (.branch ys (.literal .nil) (.mk val next))

def zipCode : T :=
  .lam (.lam (.lam (.app (.lam zipBody) (.mk (index 1) (.mk .arg (index 2))))))

theorem zip_eval {R : Rel α} {S : Rel β} {Q : Rel γ} {f : α → β → γ} {fn : T}
    (hf : Arrow R (fun _ => Arrow S (fun _ => Q)) f fn)
    {xs : List α} {ys : List β} {x y : T} (hx : RL R xs x) (hy : RL S ys y) (cap : T) :
    ∃ z, Eval zipBody (.pair (.pair x (.pair y fn)) (.pair zipBody cap)) z ∧
      RL Q (List.zipWith f xs ys) z := by
  induction xs generalizing ys x y with
  | nil =>
    change x = .nil at hx
    subst x
    exact ⟨_,.no (Eval.left .arg) .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    cases ys with
    | nil =>
      change y = .nil at hy
      subst y
      exact ⟨_,.yes (Eval.left .arg) (.no (Eval.left (Eval.right .arg)) .literal),rfl⟩
    | cons b ys =>
      obtain ⟨v,r,rfl,hv,hr⟩ := hy
      obtain ⟨g,eg,hg⟩ := hf a u hu
      obtain ⟨z,ez,hz⟩ := hg b v hv
      obtain ⟨w,ew,hw⟩ := ih ht hr
      exact ⟨_,.yes (Eval.left .arg) (.yes (Eval.left (Eval.right .arg))
        (.mk (ez.run (eg.run (Eval.right (Eval.right .arg)) (Eval.left (Eval.left .arg)))
            (Eval.left (Eval.left (Eval.right .arg))))
          (.app .self (.mk (Eval.right (Eval.left .arg))
            (.mk (Eval.right (Eval.left (Eval.right .arg))) (Eval.right (Eval.right .arg)))) ew))),
        z,w,rfl,hz,hw⟩

theorem list_zipWith (R : Rel α) (S : Rel β) (Q : Rel γ) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => Arrow S (fun _ => Q))) (fun _ =>
      Arrow (RL R) (fun _ => Arrow (RL S) (fun _ => RL Q)))) (@List.zipWith α β γ) zipCode ρ := by
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  intro ys y hy
  obtain ⟨z,ez,hz⟩ := zip_eval hf hx hy _
  exact ⟨z,.app .lam (.mk (lookup_frame 1 x rfl) (.mk .arg (lookup_frame 2 fn rfl))) ez,hz⟩

theorem list_zip (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => Arrow (RL S) (fun _ => RL (RP R S))))
      (@List.zip α β) (.app zipCode pairCode) ρ :=
  (list_zipWith R S (RP R S) ρ).app (prod_mk _ _ _)

abbrev RDecRel (R : Rel α) (p : α → α → Prop) :=
  Arrow R (fun a => Arrow R (fun b => RD (p a b)))

def destutterBody : T :=
  let x := T.fst .arg
  let xs := T.fst (.snd .arg)
  let cmp := T.snd (.snd .arg)
  let y := T.fst xs
  let tail := T.mk (.snd xs) cmp
  .branch xs (.mk x (.literal .nil))
    (.branch (.app (.app cmp x) y) (.app .self (.mk x tail))
      (.mk x (.app .self (.mk y tail))))

def destutterCode' : T :=
  .lam (.lam (.lam (.app (.lam destutterBody) (.mk (index 1) (.mk .arg (index 2))))))

def destutterCode : T :=
  .lam (.lam (.branch .arg (.literal .nil)
    (.app (.lam destutterBody) (.mk (.fst .arg) (.mk (.snd .arg) (index 1))))))

theorem destutter_eval {R : Rel α} {p : α → α → Prop} [d : DecidableRel p] {cmp : T}
    (h : RDecRel R p d cmp) {a : α} {xs : List α} {x t : T} (ha : R a x)
    (ht : RL R xs t) (cap : T) :
    ∃ z, Eval destutterBody (.pair (.pair x (.pair t cmp)) (.pair destutterBody cap)) z ∧
      RL R (List.destutter' p a xs) z := by
  induction xs generalizing a x t with
  | nil =>
    change t = .nil at ht
    subst t
    rw [List.destutter']
    exact ⟨_,.no (Eval.left (Eval.right .arg)) (.mk (Eval.left .arg) .literal),_,_,rfl,ha,rfl⟩
  | cons b xs ih =>
    obtain ⟨y,v,rfl,hb,hv⟩ := ht
    obtain ⟨g,eg,hg⟩ := h a x ha
    obtain ⟨_,e,rfl⟩ := hg b y hb
    rw [List.destutter']
    by_cases eq : p a b
    · rw [decide_eq_true eq] at e
      rw [ite_eq_left eq]
      obtain ⟨z,ez,hz⟩ := ih hb hv
      exact ⟨_,.yes (Eval.left (Eval.right .arg))
        (.yes (e.run (eg.run (Eval.right (Eval.right .arg)) (Eval.left .arg))
            (Eval.left (Eval.left (Eval.right .arg))))
          (.mk (Eval.left .arg) (.app .self (.mk (Eval.left (Eval.left (Eval.right .arg)))
            (.mk (Eval.right (Eval.left (Eval.right .arg))) (Eval.right (Eval.right .arg)))) ez))),
        _,_,rfl,ha,hz⟩
    · rw [decide_eq_false eq] at e
      rw [ite_eq_right eq]
      obtain ⟨z,ez,hz⟩ := ih ha hv
      exact ⟨z,.yes (Eval.left (Eval.right .arg))
        (.no (e.run (eg.run (Eval.right (Eval.right .arg)) (Eval.left .arg))
            (Eval.left (Eval.left (Eval.right .arg))))
          (.app .self (.mk (Eval.left .arg)
            (.mk (Eval.right (Eval.left (Eval.right .arg))) (Eval.right (Eval.right .arg)))) ez)),hz⟩

theorem list_destutter' (R : Rel α) (p : α → α → Prop) (ρ : T) :
    Realizes (Arrow (RDecRel R p) (fun _ => Arrow R (fun _ =>
      Arrow (RL R) (fun _ => RL R)))) (@List.destutter' α p) destutterCode' ρ := by
  apply Realizes.lam
  intro d cmp h
  apply Realizes.lam
  intro a x ha
  apply Realizes.lam
  intro xs t ht
  obtain ⟨z,ez,hz⟩ := destutter_eval (d := d) h ha ht _
  exact ⟨z,.app .lam (.mk (lookup_frame 1 x rfl) (.mk .arg (lookup_frame 2 cmp rfl))) ez,hz⟩

theorem list_destutter (R : Rel α) (p : α → α → Prop) (ρ : T) :
    Realizes (Arrow (RDecRel R p) (fun _ => Arrow (RL R) (fun _ => RL R)))
      (@List.destutter α p) destutterCode ρ := by
  apply Realizes.lam
  intro d cmp h
  apply Realizes.lam
  intro xs t ht
  cases xs with
  | nil =>
    change t = .nil at ht
    subst t
    exact ⟨_,.no .arg .literal,rfl⟩
  | cons a xs =>
    obtain ⟨x,v,rfl,ha,hv⟩ := ht
    obtain ⟨z,ez,hz⟩ := destutter_eval (d := d) h ha hv _
    exact ⟨z,.yes .arg (.app .lam (.mk (Eval.left .arg) (.mk (Eval.right .arg)
      (lookup_frame 1 cmp rfl))) ez),hz⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.list_destutter
set_option linter.hashCommand false in
#print axioms BitXCode.list_pmap
